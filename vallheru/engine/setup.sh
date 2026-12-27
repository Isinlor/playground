#!/bin/bash
# Real Vallheru server for validate.py and glitch.py: PHP 5.6 + MariaDB, nothing outside DIR is touched.
#   setup.sh start DIR [http port] [database port]     first call also downloads and installs the game into DIR
#   setup.sh stop  DIR
# Packages (Ubuntu): add-apt-repository ppa:ondrej/php
#   apt-get install --no-install-recommends php5.6-cli php5.6-mysql php5.6-mbstring php5.6-xml mariadb-server
set -euo pipefail
REPO=${VALLHERU_REPO:-https://github.com/Isinlor/vallheru-engine}
COMMIT=2b708b14491768aeca040d92ad48b2c1feecf675   # 2012-08-18, the last design with a reachable Guardian

[ $# -ge 2 ] || { sed -n 2,6p "$0"; exit 1; }
mkdir -p "$2"; DIR=$(cd "$2" && pwd); HTTP=${3:-8089}; DBPORT=${4:-33306}; SOCK=$DIR/db.sock

if [ "$1" = stop ]; then
    for f in php.pid db.pid; do [ -f "$DIR/$f" ] && kill "$(cat "$DIR/$f")" && rm -f "$DIR/$f" || true; done
    exit
fi
for c in php5.6 mariadbd mariadb-install-db mariadb git; do
    command -v $c >/dev/null || PATH=$PATH:/usr/sbin command -v $c >/dev/null || { echo "missing: $c"; sed -n 5,6p "$0"; exit 1; }
done
PATH=$PATH:/usr/sbin
sql() { mariadb --no-defaults --default-character-set=utf8 -uroot -S "$SOCK" "$@"; }

if [ ! -d "$DIR/game" ]; then
    git clone --quiet "$REPO" "$DIR/game.tmp"
    git -C "$DIR/game.tmp" checkout --quiet $COMMIT
    mv "$DIR/game.tmp" "$DIR/game"
fi
mkdir -p "$DIR/game/templates_c" "$DIR/game/cache" "$DIR/sess"
cat > "$DIR/game/includes/config.php" <<PHP
<?php
require_once('adodb/adodb.inc.php');
\$ADODB_CACHE_DIR = './cache/';
\$db = NewADOConnection('mysqli');
\$db -> Connect("127.0.0.1:$DBPORT", "vall", "vall", "vall");
\$db -> Execute("SET NAMES utf8");
\$ADODB_FETCH_MODE = ADODB_FETCH_ASSOC;
\$gamename = "Test"; \$gamemail = "noreply@example.invalid"; \$gameadress = "http://127.0.0.1:$HTTP";
\$adminname = "admin"; \$adminmail = "admin@example.invalid";
\$city1 = "Altara"; \$city1a = "Altarze"; \$city1b = "Altary"; \$city2 = "Ardulith";
\$pllimit = 50; \$lang = "pl";
?>
PHP

NEW=; [ -d "$DIR/dbdata/mysql" ] || { NEW=1; mariadb-install-db --no-defaults --user="$(id -un)" --datadir="$DIR/dbdata" --auth-root-authentication-method=normal > "$DIR/dbinit.log" 2>&1; }
mariadbd --no-defaults --user="$(id -un)" --datadir="$DIR/dbdata" --socket="$SOCK" --pid-file="$DIR/db.pid" --bind-address=127.0.0.1 \
    --port="$DBPORT" --sql-mode="" --innodb-flush-log-at-trx-commit=0 --character-set-server=utf8 --collation-server=utf8_general_ci > "$DIR/db.log" 2>&1 &
for _ in $(seq 600); do sql -e "select 1" >/dev/null 2>&1 && break; sleep .1; done
if [ -n "$NEW" ]; then
    sql -e "create database vall character set utf8; create user vall@127.0.0.1 identified by 'vall'; create user vall@localhost identified by 'vall';
            grant all on vall.* to vall@127.0.0.1; grant all on vall.* to vall@localhost"
    sql --force vall < "$DIR/game/install/db/mysql.sql" 2>> "$DIR/dbinit.log"
    sql --force vall < "$DIR/game/install/db/update.sql" 2>> "$DIR/dbinit.log" || true   # parts of it are in mysql.sql already
    for u in adm main h1 h2; do
        sql vall -e "insert into players (user,email,pass,refs,ip) values ('$u','$u@x.invalid',md5('test'),0,'127.0.0.1')"
    done
    sql vall -e "insert ignore into settings (setting,value) values ('maps','20'),('item','')"
fi
PHP_CLI_SERVER_WORKERS=4 php5.6 -d session.save_path="$DIR/sess" -d date.timezone=Europe/Warsaw \
    -S 127.0.0.1:"$HTTP" -t "$DIR/game" > "$DIR/php.log" 2>&1 &
echo $! > "$DIR/php.pid"
for _ in $(seq 300); do curl --noproxy '*' -so /dev/null "http://127.0.0.1:$HTTP/index.php" && break; sleep .1; done
echo "export VALLHERU_URL=http://127.0.0.1:$HTTP VALLHERU_SOCKET=$SOCK"
