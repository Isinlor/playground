#!/usr/bin/env python3
"""Step 4d (k84, first part): the converted fields of an auxiliary
constructor's tree as a valuation of the recorded constructor's fields.
ktoin1s: ` ktoin1 ` with its intermediate fact ` ZHYP ` added to the
conclusion (the converted fields' valuation, rebased onto the argument's
value, is reached through the recorded constructor's fields: ` kxtcnvr ` ).
kontrees2: ` kontrees ` with the same fact at the fields' valuation ` B `
(the tree's conversion goes through ` ktoin1s ` ; ` kmzlw ` reads ` B ` off
the tree).  Both proofs are the original generators', run with the larger
conclusions.  Writes k84a.msrc."""
import inspect
import kh
from kasm import tinst
import k65c
import k66b
import k68c
import k83c
from k30o import conj_split
del kh.L[:]

KTOIN1_C3 = "( %s /\\ %s )" % (k65c.KTOIN1_C2, k65c.ZHYP)

# ktoin1s
_s1 = inspect.getsource(k65c.gen_ktoin1)
_P1 = 'p = P("ktoin1", "v1: ` KTo ` of a tree of an auxiliary constructor whose auxiliary children convert into the templates\' values is the pair of the recorded constructor and the converted fields, and lies in the template\'s value of its former.")'
_P1n = 'p = P("ktoin1s", "v1: ` KTo ` of a tree of an auxiliary constructor whose auxiliary children convert into the templates\' values is the pair of the recorded constructor and the converted fields, lies in the template\'s value of its former, and the converted fields are reached through the recorded constructor\'s fields.")'
_E1 = '    c.st("jca", [ktv, kin], KTOIN1_C2)\n'
_E1n = '    c.st("jca", [c.st("jca", [ktv, kin], KTOIN1_C2), zH], KTOIN1_C3)\n'
assert _s1.count(_P1) == 1 and _s1.count(_E1) == 1
_s1 = _s1.replace(_P1, _P1n).replace(_E1, _E1n).replace("def gen_ktoin1():", "def gen_ktoin1s():")
_ns1 = dict(k65c.__dict__)
_ns1["KTOIN1_C3"] = KTOIN1_C3
exec(compile(_s1, "k84a_ktoin1s", "exec"), _ns1)
gen_ktoin1s = _ns1["gen_ktoin1s"]

# tree_ktos: tree_kto through ktoin1s
_s2 = inspect.getsource(k66b.tree_kto)
_A2 = '''    KZ = tinst(KTOIN1_C2, MAPz)
    KY = KZ.replace(LZ, LL)
    assert KY == "( %s = %s /\\\\ %s e. %s )" % (KTO(T0), tinst(KTOV, MAP), KTO(T0), KIC(O1))
    kz_ = kasm.apply(p, cx, "ktoin1", Hs, KZ, fz)
'''
_A2n = '''    KZ = tinst(KTOIN1_C3, MAPz)
    KY = KZ.replace(LZ, LL)
    assert KY == "( ( %s = %s /\\\\ %s e. %s ) /\\\\ %s )" % (KTO(T0), tinst(KTOV, MAP), KTO(T0), KIC(O1), tinst(ZHYP, MAPz).replace(LZ, LL))
    kz_ = kasm.apply(p, cx, "ktoin1s", Hs, KZ, fz)
'''
assert _s2.count(_A2) == 1
_s2 = _s2.replace(_A2, _A2n).replace("def tree_kto(", "def tree_ktos(")
_ns2 = dict(k66b.__dict__)
_ns2.update(KTOIN1_C3=KTOIN1_C3, ZHYP=k65c.ZHYP)
exec(compile(_s2, "k84a_tree_ktos", "exec"), _ns2)
tree_ktos = _ns2["tree_ktos"]

# kontrees2
ZHB = tinst(k65c.ZHYP.replace(k65c.ZN, "B"), k66b.SUBm("J"))
assert k65c.ZN in k65c.ZHYP and "B" not in k65c.ZHYP.split()
KONTS2_C = "( %s /\\ %s )" % (k83c.KONTS_C, ZHB)
_s3 = k83c._src
_P3 = 'p = P("kontrees", "v1: at a fields valuation of an auxiliary constructor of a block without parameters, the body of the constructor\'s value is a coherent tree of the constructor\'s former and converts into the constructor\'s recorded value at the valuation\'s conversion.")'
_P3n = 'p = P("kontrees2", "v1: at a fields valuation of an auxiliary constructor of a block without parameters, the body of the constructor\'s value is a coherent tree of the constructor\'s former and converts into the constructor\'s recorded value at the valuation\'s conversion, which is reached through the recorded constructor\'s fields.")'
_T3 = "    ky, KY, fx, MAP = tree_kto(G0, cy, ch, LAB2, G1, labs, memb)\n"
_T3n = "    ky3, KY3, fx, MAP = tree_ktos(G0, cy, ch, LAB2, G1, labs, memb)\n    KY, ZHt = conj_split(KY3)\n    ky = cy.st(\"simpld\", [ky3], KY)\n    zht = cy.st(\"simprd\", [ky3], ZHt)\n"
_F3 = '''    k0 = cy.st("jca", [tC, cy.st("jca", [rf, kv3], KONTB(T0))], KONTSB(T0))
    fin, FS = rw(p, cy, k0, KONTSB(T0), cy.st("eqcomd", [fc3], "%s = %s" % (T0, FCB)), T0, FCB)
    assert FS == KONTS_C
'''
_F3n = '''    k0 = cy.st("jca", [tC, cy.st("jca", [rf, kv3], KONTB(T0))], KONTSB(T0))
    fin0, FS = rw(p, cy, k0, KONTSB(T0), cy.st("eqcomd", [fc3], "%s = %s" % (T0, FCB)), T0, FCB)
    assert FS == KONTS_C
    zb, ZB1 = rw(p, cy, zht, ZHt, zl, ZN1, "B")
    zj, ZB2 = rw(p, cy, zb, ZB1, L(jj, "%s = J" % J1), J1, "J")
    assert ZB2 == ZHB, ZB2[:300]
    fin = cy.st("jca", [fin0, zj], KONTS2_C)
'''
assert _s3.count(_P3) == 1 and _s3.count(_T3) == 1 and _s3.count(_F3) == 1
_R3 = """    im = p.st("ex", [fin], "( %s -> ( %s -> %s ) )" % (cg.H, PHf(G1), KONTS_C))
    rl = p.st("rexlimdva", [im], "( %s -> ( E. %s e. %s %s -> %s ) )" % (c.H, G1, MBX, PHf(G1), KONTS_C))
    c.st("mpd", [tg1, rl], KONTS_C)
"""
assert _s3.count(_R3) == 1
_s3 = _s3.replace(_P3, _P3n).replace(_T3, _T3n).replace(_F3, _F3n).replace(_R3, _R3.replace("KONTS_C", "KONTS2_C")).replace("def gen_kontrees():", "def gen_kontrees2():")
_ns3 = dict(k83c._ns)
_ns3.update(tree_ktos=tree_ktos, conj_split=conj_split, ZHB=ZHB, KONTS2_C=KONTS2_C, ZN=k65c.ZN)
exec(compile(_s3, "k84a_kontrees2", "exec"), _ns3)
gen_kontrees2 = _ns3["gen_kontrees2"]


if __name__ == "__main__":
    gen_ktoin1s()
    gen_kontrees2()
    open("k84a.msrc", "w").write("\n".join(kh.L) + "\n")
