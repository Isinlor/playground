"""Variants of generator modules: a module's source with checked text
replacements, loaded as a new module ( registered in sys.modules under its
new name, so that other variants can import it ).  The module's own
` del kh.L[:] ` runs when it loads, so variants are loaded at import time,
before the loading part starts collecting its theorems."""
import sys
import types


def variant(src, new, reps):
    """src : the module's name ; new : the variant's name ; reps : ( old , new , count ) triples , or
    ( start , end , new ) with start a list : the text from the start marker up to the end marker is replaced"""
    t = open("%s.py" % src).read()
    for r in reps:
        if isinstance(r[0], list):
            (s,), e, b = r
            assert t.count(s) == 1 and t.count(e) == 1, (src, s[:80], e[:80])
            i, j = t.index(s), t.index(e)
            assert i < j, (src, s[:80])
            t = t[:i] + b + t[j:]
            continue
        a, b, n = r
        k = t.count(a)
        assert k == n, (src, a[:120], k, n)
        t = t.replace(a, b)
    m = types.ModuleType(new)
    m.__file__ = "%s.py" % src
    sys.modules[new] = m
    exec(compile(t, "<%s from %s>" % (new, src), "exec"), m.__dict__)
    return m
