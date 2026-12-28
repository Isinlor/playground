FROM ubuntu:14.04
ENV DEBIAN_FRONTEND=noninteractive
RUN rm -f /etc/apt/sources.list.d/*esm* && apt-get update -qq && apt-get install -y -qq php5-cli php5-cgi php5-fpm nginx-light php5-mysql php5-gd php5-memcache php5-memcached php5-curl php5-json php5-intl memcached mysql-server-5.5 language-pack-pl language-pack-en > /tmp/apt.log 2>&1 || (tail -20 /tmp/apt.log; exit 1)
RUN locale-gen pl_PL.UTF-8 en_US.UTF-8 && php -v && php -m | tr '\n' ' ' && mysqld --version
