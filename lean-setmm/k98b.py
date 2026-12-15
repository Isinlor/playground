#!/usr/bin/env python3
"""v2 (k98, second part): the onto direction's constructor trees with the
tree named and the converted fields' reachability exported (as k83c's
` kontrees ` and k84a's ` kontrees2 ` for v1).  kontreesa: at a fields
valuation ` H ` of an auxiliary constructor ` J ` at ` U ` whose former has
no Step 4b container, the body of Step 4c's constructor value at ` H `
( ` FCx ` at ` H ` ) is a coherent tree of ` J ` 's former, ` KTw ` sends it
to the recorded constructor's pair at the converted valuation, and the
converted valuation rebased onto the argument's value is reached through
the recorded constructor's fields ( ` ktwin1as ` ).  kontreesb: the same for
a former with a Step 4b container, with k92o's tree value and the
converted label's membership in the container's labels ( ` ktwin1bs ` ).
The proofs are k93d's ` kontreea ` and k92o's ` kontreeb ` , run with the
larger conclusions.  Writes k98b.msrc."""
import inspect
import kh
from kasm import tinst
import k43g
import k92l
import k92o
import k93d
from k13b import trep
from k65b import ZN
from k98a import ZHQ, LBQ, case_as, case_bs
del kh.L[:]

FCH = "( %s ` H )" % k43g.FCx
ZHH = trep(ZHQ, ZN, "H")
assert ZN in ZHQ
ZHA = tinst(ZHH, k92l.SUBm("J"))
ZHB = tinst(ZHH, k92l.SUBmB("J"))
assert ZN in LBQ
LBB = tinst(trep(LBQ, ZN, "H"), k92l.SUBmB("J"))
KONTSA = lambda t: "( %s e. %s /\\ %s )" % (t, k93d.COt, k93d.KONTAB(t))
KONTSA_C = "( %s /\\ %s )" % (KONTSA(FCH), ZHA)
KONTSB = lambda t: "( %s e. %s /\\ %s )" % (t, k92o.COt, k92o.KONTB(t))
KONTSB_C = "( %s /\\ ( %s /\\ %s ) )" % (KONTSB(FCH), ZHB, LBB)
KONTSA_H, KONTSB_H = k93d.KONTA_H, k92o.KONT_H

_FIN = '''    C2 = conj_split(PHf(G1))[1]
    fc0 = cy.st("simp2d", [ph], C2)
    assert C2.startswith("( -. %s -> %s = " % (PRs, FCH)) and C2.endswith(" )"), C2[:300]
    C2b = C2[len("( -. %s -> " % PRs):-2]
    fc1 = cy.st("mpd", [L(npr, "-. %s" % PRs), fc0], C2b)
    fc2, C2c = rw(p, cy, fc1, C2b, L(shz, "%s = Z" % SHB), SHB, "Z")
    fc3, C2d = rw(p, cy, fc2, C2c, laL(ch), LABb, LAB2)
    assert C2d == "%s = %s" % (FCH, T0), C2d[:300]
    k0 = cy.st("jca", [tC, cy.st("jca", [rf, kv3], @KB@(T0))], @KS@(T0))
    fin0, FS = rw(p, cy, k0, @KS@(T0), cy.st("eqcomd", [fc3], "%s = %s" % (T0, FCH)), T0, FCH)
    assert FS == @KS@(FCH)
    zb, ZB1 = rw(p, cy, zhz, ZHz, zlz, ZNz, "H")
    zj, ZB2 = rw(p, cy, zb, ZB1, L(jj, "%s = J" % J1), J1, "J")
    assert ZB2 == @ZH@, ZB2[:300]
    fin = cy.st("jca", [fin0, zj], @KC@)
    im = p.st("ex", [fin], "( %s -> ( %s -> %s ) )" % (cg.H, PHf(G1), @KC@))
    rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c.H, G1, MBX, PHf(G1), @KC@))
    c.st("mpd", [tg1, rl], @KC@)
'''

# kontreesa
_sa = inspect.getsource(k93d.gen_kontreea)
_Pa = 'p = P("kontreea", "v2: at a fields valuation of an auxiliary constructor of a block without parameters whose former has no Step 4b container, a coherent tree of the former converts under ` KTw ` into the recorded constructor\'s value at the converted valuation.")'
_Pan = 'p = P("kontreesa", "v2: at a fields valuation of an auxiliary constructor of a block without parameters whose former has no Step 4b container, the body of the constructor\'s value is a coherent tree of the former, converts under ` KTw ` into the recorded constructor\'s value at the converted valuation, which is reached through the recorded constructor\'s fields.")'
_Ca = "    ra, _kaz, VAz = case_a(G0, TF, cy, [cy.H], noK1, nO1)\n"
_Can = "    ra, _kaz, VAz, zhz, ZHz = case_as(G0, TF, cy, [cy.H], noK1, nO1)\n"
_Ea = '''    rsc = p.st("rspcev", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (T0, KONTAB("t"), KONTAB(T0)))], "( ( %s e. %s /\\\\ %s ) -> %s )" % (T0, COt, KONTAB(T0), KONTA_C))
    fin = cy.st("syl2anc", [tC, cy.st("jca", [rf, kv3], KONTAB(T0)), rsc], KONTA_C)
    im = p.st("ex", [fin], "( %s -> ( %s -> %s ) )" % (cg.H, PHf(G1), KONTA_C))
    rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c.H, G1, MBX, PHf(G1), KONTA_C))
    c.st("mpd", [tg1, rl], KONTA_C)
'''
_Ean = _FIN.replace("@KB@", "KONTAB").replace("@KS@", "KONTSA").replace("@ZH@", "ZHA").replace("@KC@", "KONTSA_C")
assert _sa.count(_Pa) == 1 and _sa.count(_Ca) == 1 and _sa.count(_Ea) == 1
_sa = _sa.replace(_Pa, _Pan).replace(_Ca, _Can).replace(_Ea, _Ean).replace("def gen_kontreea():", "def gen_kontreesa():")
_nsa = dict(k93d.__dict__)
_nsa.update(case_as=case_as, FCH=FCH, KONTSA=KONTSA, KONTSA_C=KONTSA_C, ZHA=ZHA)
exec(compile(_sa, "k98b_kontreesa", "exec"), _nsa)
gen_kontreesa = _nsa["gen_kontreesa"]

# kontreesb
_sb = inspect.getsource(k92o.gen_kontreeb)
_Pb = 'p = P("kontreeb", "v2: at a fields valuation of an auxiliary constructor of a block without parameters whose former has a Step 4b container, a coherent tree of the former converts under ` KTw ` into the tree with the recorded constructor\'s label at the converted valuation and the images of the valuation\'s values at the fields targeting the former.")'
_Pbn = 'p = P("kontreesb", "v2: at a fields valuation of an auxiliary constructor of a block without parameters whose former has a Step 4b container, the body of the constructor\'s value is a coherent tree of the former, converts under ` KTw ` into the tree with the recorded constructor\'s label at the converted valuation and the images of the valuation\'s values at the fields targeting the former, and the converted valuation is reached through the recorded constructor\'s fields.")'
_Cb = "    rb, _kbz, VBz = case_b(G0, TF, cy, [cy.H], oK1, nO1)\n"
_Cbn = "    rb, _kbz, VBz, zhz, ZHz, lbq, LBQz = case_bs(G0, TF, cy, [cy.H], oK1, nO1)\n"
_Eb = '''    rsc = p.st("rspcev", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (T0, KONTB("t"), KONTB(T0)))], "( ( %s e. %s /\\\\ %s ) -> %s )" % (T0, COt, KONTB(T0), KONT_C))
    fin = cy.st("syl2anc", [tC, cy.st("jca", [rf, kv3], KONTB(T0)), rsc], KONT_C)
    im = p.st("ex", [fin], "( %s -> ( %s -> %s ) )" % (cg.H, PHf(G1), KONT_C))
    rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c.H, G1, MBX, PHf(G1), KONT_C))
    c.st("mpd", [tg1, rl], KONT_C)
'''
_FINA = '''    assert ZB2 == @ZH@, ZB2[:300]
    fin = cy.st("jca", [fin0, zj], @KC@)
'''
_FINB = '''    assert ZB2 == ZHB, ZB2[:300]
    lb1, LB1 = rw(p, cy, lbq, LBQz, zlz, ZNz, "H")
    lbj, LB2 = rw(p, cy, lb1, LB1, L(jj, "%s = J" % J1), J1, "J")
    assert LB2 == LBB, LB2[:300]
    fin = cy.st("jca", [fin0, cy.st("jca", [zj, lbj], "( %s /\\\\ %s )" % (ZHB, LBB))], KONTSB_C)
'''
assert _FIN.count(_FINA) == 1
_Ebn = _FIN.replace(_FINA, _FINB).replace("@KB@", "KONTB").replace("@KS@", "KONTSB").replace("@KC@", "KONTSB_C")
assert _sb.count(_Pb) == 1 and _sb.count(_Cb) == 1 and _sb.count(_Eb) == 1
_sb = _sb.replace(_Pb, _Pbn).replace(_Cb, _Cbn).replace(_Eb, _Ebn).replace("def gen_kontreeb():", "def gen_kontreesb():")
_nsb = dict(k92o.__dict__)
_nsb.update(case_bs=case_bs, FCH=FCH, KONTSB=KONTSB, KONTSB_C=KONTSB_C, ZHB=ZHB, LBB=LBB)
exec(compile(_sb, "k98b_kontreesb", "exec"), _nsb)
gen_kontreesb = _nsb["gen_kontreesb"]


if __name__ == "__main__":
    gen_kontreesa()
    gen_kontreesb()
    open("k98b.msrc", "w").write("\n".join(kh.L) + "\n")
