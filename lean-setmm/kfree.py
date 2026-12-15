"""Free occurrences of a set variable in a statement written in lean.mm's
syntax: free ( t , x ) tells whether the set variable x occurs free in the
token string t, given the binders that occur in the development
( ` ( x e. A |-> B ) ` , ` ( x e. A , y e. B |-> C ) ` , quantifiers, class
abstractions, restricted iota, indexed unions and intersections, ` LamL ` ,
` PiL ` , ` X_ ` )."""

WQUANT = {"A.", "E.", "E!", "E*"}
CQUANT = {"LamL", "PiL", "U_", "|^|_", "X_"}
QUANT = WQUANT | CQUANT | {"iota_"}
CONN = {"/\\", "\\/", "->", "<->", "-/\\", "\\/_"}
OPEN = ("(", "{", "<.")
CLOSE = (")", "}", ">.")


def _match(t, i):
    """index of the token closing the group opened at i"""
    d = 0
    for j in range(i, len(t)):
        if t[j] in OPEN:
            d += 1
        elif t[j] in CLOSE:
            d -= 1
            if d == 0:
                return j
    raise ValueError("unbalanced")


def _term_end(t, i):
    """index of the last token of the class term starting at i"""
    return _match(t, i) if t[i] in OPEN else i


def _group_end(t, i):
    """index of the token closing the innermost group that contains position i ( len ( t ) at top level )"""
    d = 0
    for j in range(i, len(t)):
        if t[j] in OPEN:
            d += 1
        elif t[j] in CLOSE:
            if d == 0:
                return j
            d -= 1
    return len(t)


def _group_start(t, i):
    """index of the token opening the innermost group that contains position i ( -1 at top level )"""
    d = 0
    for j in range(i - 1, -1, -1):
        if t[j] in CLOSE:
            d += 1
        elif t[j] in OPEN:
            if d == 0:
                return j
            d -= 1
    return -1


def _wff_end(t, a):
    """the end of the scope of a quantifier whose body starts at a : the first binary connective at depth 0 , or the group's end"""
    d = 0
    for j in range(a, len(t)):
        if t[j] in OPEN:
            d += 1
        elif t[j] in CLOSE:
            if d == 0:
                return j
            d -= 1
        elif d == 0 and t[j] in CONN:
            return j
    return len(t)


def _arrow(t, i):
    """the index of the |-> at depth 0 in the group containing position i , or None"""
    a, b = _group_start(t, i), _group_end(t, i)
    if a < 0 or t[a] != "(":
        return None
    d = 0
    for m in range(a + 1, b):
        if t[m] in OPEN:
            d += 1
        elif t[m] in CLOSE:
            d -= 1
        elif t[m] == "|->" and d == 0:
            return m
    return None


def _binder(t, i):
    """the scope [a, b) of the binder at position i , or None when x at i is not a binder"""
    prev = t[i - 1] if i > 0 else None
    nxt = t[i + 1] if i + 1 < len(t) else None
    if prev in QUANT:
        a = _term_end(t, i + 2) + 1 if nxt == "e." else i + 1
        if prev in CQUANT:
            return (a, _term_end(t, a) + 1)
        if prev in WQUANT:
            return (a, _wff_end(t, a))
        return (a, _group_end(t, a))
    if prev in ("(", ",") and nxt == "e.":
        m = _arrow(t, i)
        if m is not None:
            return (m + 1, _group_end(t, m))
        return None
    if prev == "{" and nxt in ("e.", "|"):
        a = _term_end(t, i + 2) + 1 if nxt == "e." else i + 1
        return (a, _match(t, i - 1))
    return None


def free(s, x):
    t = s.split()
    ranges = []
    binders = set()
    for i, tok in enumerate(t):
        if tok == x:
            r = _binder(t, i)
            if r is not None:
                ranges.append(r)
                binders.add(i)
    for i, tok in enumerate(t):
        if tok == x and i not in binders and not any(a <= i < b for a, b in ranges):
            return True
    return False
