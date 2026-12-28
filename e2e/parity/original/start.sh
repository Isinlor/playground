#!/bin/bash
# Uruchamia w kontenerze bazę, PHP i serwer WWW oryginalnej gry.
mkdir -p /data/cache/{adodb,smarty/compile,smarty/cache} /data/{groups,tribes,avatars}
chmod -R 777 /data
cat > /etc/mysql/conf.d/orodlin.cnf <<'CNF'
[mysqld]
skip-name-resolve
bind-address=0.0.0.0
character-set-server=utf8
key_buffer_size=64M
CNF
memcached -u nobody -m 64 -d
(mysqld_safe > /dev/null 2>&1 &)
for _ in $(seq 60); do mysqladmin ping > /dev/null 2>&1 && break; sleep 0.5; done
if ! mysql -e 'use orodlin' 2> /dev/null; then
  mysql -e 'create database orodlin default character set utf8 collate utf8_polish_ci; grant all on *.* to root@"%"'
  migrations=/var/lib/orodlin/db/migrations
  mysql orodlin < $migrations/0.sql
  for version in $(ls $migrations | sed 's/.sql//' | sort -n); do
    [ "$version" -gt "$(mysql orodlin -Ne 'select max(version) from database_schema')" ] || continue
    mysql orodlin < "$migrations/$version.sql"
    mysql orodlin -e "insert into database_schema values($version)"
  done
fi
sed -i 's#^listen = .*#listen = 127.0.0.1:9000#; s/^pm.max_children.*/pm.max_children = 8/; s/^;catch_workers_output.*/catch_workers_output = yes/' /etc/php5/fpm/pool.d/www.conf
php5-fpm
exec nginx -c /etc/nginx/orodlin.conf -g 'daemon off;'
