#!/bin/bash
# Stawia oryginalną grę w kontenerze bez dostępu do internetu i wypisuje jej adres.
# Użycie: original/up.sh <katalog rozpakowanej gry PHP> [nazwa kontenera]
set -euo pipefail
game=$(realpath "${1:?podaj katalog rozpakowanej gry PHP}")
name=${2:-orodlin-original}
here=$(dirname "$(realpath "$0")")
docker image inspect orodlin-original > /dev/null 2>&1 || docker build -q -t orodlin-original "$here"
docker network inspect orodlin-original > /dev/null 2>&1 || docker network create --internal orodlin-original > /dev/null 2>&1 || true
docker rm -f "$name" > /dev/null 2>&1 || true
docker run -d --name "$name" --network orodlin-original -v "$game:/var/lib/orodlin:ro" \
  -v "$here/orodlin.conf:/etc/orodlin/orodlin.conf:ro" -v "$here/nginx.conf:/etc/nginx/orodlin.conf:ro" \
  -v "$here/start.sh:/start.sh:ro" orodlin-original /start.sh > /dev/null
address=$(docker inspect -f '{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}' "$name")
for _ in $(seq 120); do docker exec "$name" pgrep nginx > /dev/null 2>&1 && break; sleep 1; done
echo "$address"
