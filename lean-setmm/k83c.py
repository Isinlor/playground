#!/usr/bin/env python3
"""Step 4d (k83, third part): kontrees, ` kontree ` with the tree named:
at a fields valuation ` B ` of an auxiliary constructor ` J ` at ` U ` , the
body of Step 4c's constructor value at ` B ` ( ` FCx ` at ` B ` , which
` kmcbtree ` identifies with the tree whose conversion ` kontree ` computes)
is a coherent tree of ` J ` 's former and converts into the constructor's
recorded value at the valuation's conversion.  The proof is ` kontree ` 's
(k68c's generator, run with the strong conclusion).  Writes k83c.msrc."""
import inspect
import kh
import k68c
from k43g import FCx
del kh.L[:]

FCB = "( %s ` B )" % FCx
KONTSB = lambda t: "( %s e. %s /\\ ( %s = %s /\\ %s = %s ) )" % (t, k68c.COt, k68c.RF(t), k68c.Os("J"), k68c.KTO(t), k68c.KONTV)
KONTS_C = KONTSB(FCB)
KONTS_H = k68c.KONT_H

_OLD_P = 'p = P("kontree", "v1: at a fields valuation of an auxiliary constructor of a block without parameters, a coherent tree of the constructor\'s former converts into the constructor\'s recorded value at the valuation\'s conversion.")'
_NEW_P = 'p = P("kontrees", "v1: at a fields valuation of an auxiliary constructor of a block without parameters, the body of the constructor\'s value is a coherent tree of the constructor\'s former and converts into the constructor\'s recorded value at the valuation\'s conversion.")'
_OLD_T = '''    rsc = p.st("rspcev", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (T0, KONTB("t"), KONTB(T0)))], "( ( %s e. %s /\\\\ %s ) -> %s )" % (T0, COt, KONTB(T0), KONT_C))
    fin = cy.st("syl2anc", [tC, cy.st("jca", [rf, kv3], KONTB(T0)), rsc], KONT_C)
    im = p.st("ex", [fin], "( %s -> ( %s -> %s ) )" % (cg.H, PHf(G1), KONT_C))
    rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c.H, G1, MBX, PHf(G1), KONT_C))
    c.st("mpd", [tg1, rl], KONT_C)
'''
_NEW_T = '''    C2 = conj_split(PHf(G1))[1]
    fc0 = cy.st("simp2d", [ph], C2)
    assert C2.startswith("( -. %s -> %s = " % (PRs, FCB)) and C2.endswith(" )")
    C2b = C2[len("( -. %s -> " % PRs):-2]
    fc1 = cy.st("mpd", [L(npr, "-. %s" % PRs), fc0], C2b)
    fc2, C2c = rw(p, cy, fc1, C2b, L(shz, "%s = Z" % SHB), SHB, "Z")
    fc3, C2d = rw(p, cy, fc2, C2c, laL(ch), LABb, LAB2)
    assert C2d == "%s = %s" % (FCB, T0), C2d[:300]
    k0 = cy.st("jca", [tC, cy.st("jca", [rf, kv3], KONTB(T0))], KONTSB(T0))
    fin, FS = rw(p, cy, k0, KONTSB(T0), cy.st("eqcomd", [fc3], "%s = %s" % (T0, FCB)), T0, FCB)
    assert FS == KONTS_C
    im = p.st("ex", [fin], "( %s -> ( %s -> %s ) )" % (cg.H, PHf(G1), KONTS_C))
    rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c.H, G1, MBX, PHf(G1), KONTS_C))
    c.st("mpd", [tg1, rl], KONTS_C)
'''
_src = inspect.getsource(k68c.gen_kontree)
assert _src.count(_OLD_P) == 1 and _src.count(_OLD_T) == 1
_src = _src.replace(_OLD_P, _NEW_P).replace(_OLD_T, _NEW_T).replace("def gen_kontree():", "def gen_kontrees():")
_ns = dict(k68c.__dict__)
_ns.update(FCB=FCB, KONTSB=KONTSB, KONTS_C=KONTS_C)
exec(compile(_src, "k83c_kontrees", "exec"), _ns)
gen_kontrees = _ns["gen_kontrees"]


if __name__ == "__main__":
    gen_kontrees()
    open("k83c.msrc", "w").write("\n".join(kh.L) + "\n")
