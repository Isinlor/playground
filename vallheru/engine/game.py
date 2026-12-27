"""Minimal client for a local Vallheru server: HTTP requests as a player, SQL to set up a situation."""
import http.cookiejar
import os
import re
import subprocess
import threading
import urllib.parse
import urllib.request

URL = os.environ.get("VALLHERU_URL", "http://127.0.0.1:8089")
SOCKET = os.environ.get("VALLHERU_SOCKET", "")
SQL = ["mariadb", "--no-defaults", "--default-character-set=utf8", "-uroot", "-N", "-B", "vall"]


def sql(query):
    """Run statements and return the rows of all SELECTs as lists of strings."""
    out = subprocess.run(SQL + ["-S", SOCKET, "-e", query], capture_output=True, text=True)
    if out.returncode:
        raise RuntimeError(out.stderr.strip() + "\n" + query)
    return [line.split("\t") for line in out.stdout.splitlines()]


class Player:
    def __init__(self, pid):
        self.id = pid
        self.email = sql(f"select email from players where id={pid}")[0][0]
        self.login()

    def login(self):
        """A new session; also clears the 'ressurect' flag left by a cheat-death potion."""
        self.http = urllib.request.build_opener(
            urllib.request.ProxyHandler({}), urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))
        page = self.post("updates.php", email=self.email, **{"pass": "test"})
        if "logout.php" not in page:
            raise RuntimeError(f"login failed for player {self.id}")

    def _open(self, request):
        with self.http.open(request, timeout=60) as r:
            return r.read().decode("utf-8", "replace")

    def get(self, path):
        return self._open(f"{URL}/{path}")

    def post(self, path, **data):
        return self._open(urllib.request.Request(f"{URL}/{path}", urllib.parse.urlencode(data).encode()))

    def set(self, **cols):
        sql("update players set " + ",".join(f"`{k}`='{v}'" for k, v in cols.items()) + f" where id={self.id}")

    def read(self, *cols):
        row = sql("select " + ",".join(f"`{c}`" for c in cols) + f" from players where id={self.id}")[0]
        return [float(v) if re.fullmatch(r"-?\d+(\.\d+)?", v) else v for v in row]


def message(page):
    """Visible text of a page, for error reports."""
    return re.sub(r"\s+", " ", re.sub(r"<[^>]*>", " ", page)).strip()


def in_parallel(players, n, job):
    """Run job(player, i) n times, one thread per player; return the results."""
    results, lock, todo = [], threading.Lock(), iter(range(n))

    def work(p):
        while True:
            with lock:
                i = next(todo, None)
            if i is None:
                return
            r = job(p, i)
            with lock:
                results.append(r)

    threads = [threading.Thread(target=work, args=(p,)) for p in players]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    if len(results) != n:
        raise RuntimeError("a worker failed")
    return results
