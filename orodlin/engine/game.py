"""Minimal client for a local Orodlin server: HTTP requests as a player, SQL to set up a situation."""
import http.cookiejar
import os
import re
import subprocess
import urllib.parse
import urllib.request

URL = os.environ.get("ORODLIN_URL", "http://127.0.0.1:8189")
SOCKET = os.environ.get("ORODLIN_SOCKET", "")
SQL = ["mariadb", "--no-defaults", "--default-character-set=utf8", "-uroot", "-N", "-B", "orodlin"]
HEADERS = [("Accept-Language", "pl"), ("User-Agent", "orodlin-bot")]


def sql(query):
    """Run statements and return the rows of all SELECTs as lists of strings."""
    out = subprocess.run(SQL + ["-S", SOCKET, "-e", query], capture_output=True, text=True)
    if out.returncode:
        raise RuntimeError(out.stderr.strip() + "\n" + query)
    return [line.split("\t") for line in out.stdout.splitlines()]


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a):
        return None


class Player:
    def __init__(self, pid):
        self.id, self.clicks = pid, 0
        self.email = sql(f"select email from players where id={pid}")[0][0]
        self.login()

    def login(self):
        self.http = urllib.request.build_opener(
            urllib.request.ProxyHandler({}), NoRedirect(), urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar()))
        # The game counts logins per address and believes this header.
        self.http.addheaders = HEADERS + [("X-Forwarded-For", f"10.1.{self.id % 250}.{int.from_bytes(os.urandom(1), 'big') or 1}")]
        page = self.post("stats.php", email=self.email, **{"pass": "test"})
        if "logout.php" not in page and "quest" not in page:
            raise RuntimeError(f"login failed for player {self.id}: {message(page)[:200]}")

    def _open(self, path, data=None):
        for _ in range(6):                                   # the game redirects to its configured address, without a port
            self.clicks += 1
            request = urllib.request.Request(f"{URL}/{path}", data)
            try:
                with self.http.open(request, timeout=60) as r:
                    return r.read().decode("utf-8", "replace")
            except urllib.error.HTTPError as e:
                if e.code not in (301, 302, 303):
                    raise RuntimeError(f"{path}: {e.code} {message(e.read().decode('utf-8', 'replace'))[:300]}")
                path, data = re.sub(r"^https?://[^/]*/", "", e.headers["Location"]).lstrip("/"), None
        raise RuntimeError(f"too many redirects: {path}")

    def get(self, path):
        return self._open(path)

    def post(self, path, **data):
        return self._open(path, urllib.parse.urlencode(data).encode())

    def set(self, **cols):
        sql("update players set " + ",".join(f"`{k}`='{v}'" for k, v in cols.items()) + f" where id={self.id}")

    def read(self, *cols):
        row = sql("select " + ",".join(f"`{c}`" for c in cols) + f" from players where id={self.id}")[0]
        out = [float(v) if re.fullmatch(r"-?\d+(\.\d+)?", v) else v for v in row]
        return out if len(out) > 1 else out[0]

    def create(self, race, cls, deity="gulgard"):
        """The steps a new player takes: decline the tutorial, then gender, race, class, god and home town."""
        self.get("quest.php?action=end")
        self.post("card.php?action=gender", gender="M")
        for action, choice in (("race", race), ("class", cls), ("deity", deity), ("place", "meredith")):
            page = self.get(f"card.php?action={action}&step=mark&select={choice}")
        got = self.read("rasa", "klasa", "deity", "gender", "max_energy")
        if "" in got:
            raise RuntimeError(f"character not created: {got} {message(page)[:300]}")
        return got


def message(page):
    """Visible text of a page's own content, without the menus around it."""
    page = re.sub(r"(?s)<(script|style)[^>]*>.*?</\1>", " ", page)
    text = re.sub(r"\s+", " ", re.sub(r"<[^>]*>", " ", page)).strip()
    text = text.split("Tutorial dla nowych graczy. Pierwsze kroki w krainie? Zapraszamy!")[-1]
    return text.split("Pokaż/ukryj opisy")[0].strip()
