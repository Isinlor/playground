#!/bin/bash
# Real Orodlin server for the bot and the checks: PHP 5.6 + MariaDB, nothing outside DIR is touched.
#   setup.sh start SOURCE DIR [http port] [database port]   SOURCE = the game's zip file or its unpacked folder
#   setup.sh stop  DIR
# Packages (Ubuntu): add-apt-repository ppa:ondrej/php
#   apt-get install --no-install-recommends php5.6-cli php5.6-mysql php5.6-mbstring php5.6-xml mariadb-server unzip
set -euo pipefail
usage() { sed -n 2,6p "$0"; exit 1; }
[ $# -ge 2 ] || usage
if [ "$1" = stop ]; then
    DIR=$(cd "$2" && pwd)
    for f in php.pid db.pid; do [ -f "$DIR/$f" ] && kill "$(cat "$DIR/$f")" && rm -f "$DIR/$f" || true; done
    exit
fi
[ "$1" = start ] && [ $# -ge 3 ] || usage
SOURCE=$(realpath "$2"); mkdir -p "$3"; DIR=$(cd "$3" && pwd); HTTP=${4:-8189}; DBPORT=${5:-13406}; SOCK=$DIR/db.sock
HERE=$(cd "$(dirname "$0")" && pwd)
PATH=$PATH:/usr/sbin
for c in php5.6 mariadbd mariadb-install-db mariadb; do command -v $c >/dev/null || { echo "missing: $c"; usage; }; done
sql() { mariadb --no-defaults --default-character-set=utf8 -uroot -S "$SOCK" "$@"; }

if [ ! -d "$DIR/game" ]; then
    if [ -d "$SOURCE" ]; then cp -r "$SOURCE" "$DIR/game.tmp"
    else mkdir -p "$DIR/unzip"; unzip -q "$SOURCE" -d "$DIR/unzip"; mv "$DIR"/unzip/*/ "$DIR/game.tmp"; rmdir "$DIR/unzip"; fi
    mv "$DIR/game.tmp" "$DIR/game"
fi
mkdir -p "$DIR"/{sess,log,cache/adodb,cache/smarty,avatars}
# Only the surroundings change, never a rule: settings file, a memcache that remembers nothing, no git calls.
sed -e "s|^\(log_file\|our_logs_file\|multi_suspects_log_file\|change_name_log_file\)=.*|\1=$DIR/log/\1|" \
    -e "s/^host=\(localhost\|127\.0\.0\.1:[0-9]*\)/host=127.0.0.1:$DBPORT/" -e 's|^database=.*|database=orodlin|' -e 's|^user=vagrant|user=orodlin|' \
    -e 's|^password=$|password=orodlin|' -e "s|^url=http.*|url=http://127.0.0.1/|" -e 's|^hash_algo=.*|hash_algo=1|' -e 's|^bcrypt_cost=.*|bcrypt_cost=4|' \
    -e "s|^avatars_root=.*|avatars_root=$DIR/avatars|" -e "s|^static_root=.*|static_root=$DIR/game/static|" -e "s|^font_root=.*|font_root=$DIR/game/fonts|" \
    -e "s|/data/cache|$DIR/cache|" "$DIR/game/etc/orodlin.conf" > "$DIR/orodlin.conf"
cp "$DIR/orodlin.conf" "$DIR/game/etc/orodlin.conf"
cat > "$DIR/game/phpapp/class/memcache.php" <<'PHP'
<?php
class Memcache { function pconnect() { return true; } function get() { return false; } function set() { return true; } }
PHP
cat > "$DIR/game/phpapp/class/quickgit.php" <<'PHP'
<?php
class QuickGit { public function output() { return 'local'; } public function show() { echo 'local'; } }
PHP

NEW=; [ -d "$DIR/dbdata/mysql" ] || { NEW=1; mariadb-install-db --no-defaults --user="$(id -un)" --datadir="$DIR/dbdata" --auth-root-authentication-method=normal > "$DIR/dbinit.log" 2>&1; }
mariadbd --no-defaults --user="$(id -un)" --datadir="$DIR/dbdata" --socket="$SOCK" --pid-file="$DIR/db.pid" --bind-address=127.0.0.1 \
    --port="$DBPORT" --sql-mode="" --innodb-flush-log-at-trx-commit=0 --character-set-server=utf8 --collation-server=utf8_general_ci > "$DIR/db.log" 2>&1 &
for _ in $(seq 600); do sql -e "select 1" >/dev/null 2>&1 && break; sleep .1; done
# Nobody may attack in the first five minutes after a reset hour, so the server's clock starts at 1 in the morning (next reset hour: 8).
H=$(( (25 - 10#$(date -u +%H)) % 24 )); [ $H -gt 12 ] && ZONE=Etc/GMT+$((24 - H)) || ZONE=Etc/GMT-$H
PHP=(php5.6 -d session.save_path="$DIR/sess" -d date.timezone=$ZONE -d short_open_tag=1 -d memory_limit=256M)
if [ -n "$NEW" ]; then
    sql -e "create database orodlin character set utf8; create user orodlin@127.0.0.1 identified by 'orodlin'; create user orodlin@localhost identified by 'orodlin';
            grant all on orodlin.* to orodlin@127.0.0.1; grant all on orodlin.* to orodlin@localhost"
    for i in $(seq 0 11); do sql --force orodlin < "$DIR/game/db/migrations/$i.sql" 2>> "$DIR/dbinit.log" || true; done
    # What install/resetall.php does to the world at the start of an era: nobody has beaten the Guardian yet.
    sql orodlin -e "update settings set value='' where setting in ('item','player','tribe'); update settings set value='1' where setting='day'"
    "${PHP[@]}" "$HERE/newplayers.php" "$DIR/game" main h1 h2 >> "$DIR/dbinit.log"
fi
cd "$DIR/game/phpapp/entry"
PHP_CLI_SERVER_WORKERS=4 "${PHP[@]}" -S 127.0.0.1:"$HTTP" -t "$DIR/game/phpapp/entry" index.php > "$DIR/php.log" 2>&1 &
echo $! > "$DIR/php.pid"
for _ in $(seq 300); do curl --noproxy '*' -so /dev/null "http://127.0.0.1:$HTTP/index.php" && break; sleep .1; done
echo "export ORODLIN_URL=http://127.0.0.1:$HTTP ORODLIN_SOCKET=$SOCK ORODLIN_DIR=$DIR"
