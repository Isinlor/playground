#!/usr/bin/env python3
"""v2 (k98, first part): ` KTw ` 's into direction at one tree with the
converted fields' reachability exported, toward the constructor fact ` HC `
(as k84a's ` ktoin1s ` for v1).  ktwin1as: k92k's ` ktwin1a ` (a former
without a Step 4b container) with its intermediate fact added to the
conclusion: the fields' valuation converted by ` GQ ` and rebased onto the
argument's value is reached through the recorded constructor's fields at
` U ` ( ` kxtcnvr ` ).  ktwin1bs: the same for k92j's ` ktwin1b ` (a former
with a Step 4b container), with also the converted label's membership in
the container's labels at the witness.  Both proofs are the original generators', run
with the larger conclusions; ` case_as ` and ` case_bs ` are k92l's
` case_a ` and ` case_b ` through them.  Writes k98a.msrc."""
import inspect
import kh
import k92j
import k92k
import k92l
del kh.L[:]

ZHQ = "%s e. %s" % (k92j.RBQ, k92j.XTO(k92j.fJ, "U"))
assert k92k.RBQ == k92j.RBQ
KTWIN1AS = "( %s /\\ %s )" % (k92k.KTWIN1A, ZHQ)
LBQ = "%s e. %s" % (k92j.LBO, k92j.LBE)
KTWIN1BS = "( %s /\\ ( %s /\\ %s ) )" % (k92j.KTWIN1B, ZHQ, LBQ)

# ktwin1as
_sa = inspect.getsource(k92k.gen_ktwin1a)
_Pa = 'p = P("ktwin1a", "v2: ` KTw ` of a tree of an auxiliary constructor copying a constructor of a recorded Step 4a block, whose former has no Step 4b container and no field targeting it, and whose auxiliary children convert into the templates\' values, is the pair of the recorded constructor and the converted fields, and lies in the template\'s value of its former.")'
_Pan = 'p = P("ktwin1as", "v2: ` KTw ` of a tree of an auxiliary constructor copying a constructor of a recorded Step 4a block, whose former has no Step 4b container and no field targeting it, and whose auxiliary children convert into the templates\' values, is the pair of the recorded constructor and the converted fields, lies in the template\'s value of its former, and the converted fields are reached through the recorded constructor\'s fields.")'
_Ea = '    c.st("jca", [kv, c.st("eqeltrd", [kv, c.st("eleqtrrd", [pvk, kk], "%s e. %s" % (PV, KITP))], "%s e. %s" % (k92b.KTW(XF), KITP))], KTWIN1A)\n'
_Ean = '    c.st("jca", [c.st("jca", [kv, c.st("eqeltrd", [kv, c.st("eleqtrrd", [pvk, kk], "%s e. %s" % (PV, KITP))], "%s e. %s" % (k92b.KTW(XF), KITP))], KTWIN1A), rbq], KTWIN1AS)\n'
assert _sa.count(_Pa) == 1 and _sa.count(_Ea) == 1
_sa = _sa.replace(_Pa, _Pan).replace(_Ea, _Ean).replace("def gen_ktwin1a():", "def gen_ktwin1as():")
_nsa = dict(k92k.__dict__)
_nsa["KTWIN1AS"] = KTWIN1AS
exec(compile(_sa, "k98a_ktwin1as", "exec"), _nsa)
gen_ktwin1as = _nsa["gen_ktwin1as"]

# ktwin1bs
_sb = inspect.getsource(k92j.gen_ktwin1b)
_Pb = 'p = P("ktwin1b", "v2: ` KTw ` of a tree of an auxiliary constructor copying a constructor of a Step 4b container, whose auxiliary children convert into the templates\' values, is the tree with the recorded constructor\'s label and the converted children, and lies in the template\'s value of its former.")'
_Pbn = 'p = P("ktwin1bs", "v2: ` KTw ` of a tree of an auxiliary constructor copying a constructor of a Step 4b container, whose auxiliary children convert into the templates\' values, is the tree with the recorded constructor\'s label and the converted children, lies in the template\'s value of its former, and the converted fields are reached through the recorded constructor\'s fields.")'
_Eb = '    c.st("jca", [kv, c.st("eqeltrd", [kv, tvk], "%s e. %s" % (k92b.KTW(XF), KITP))], KTWIN1B)\n'
_Ebn = '    c.st("jca", [c.st("jca", [kv, c.st("eqeltrd", [kv, tvk], "%s e. %s" % (k92b.KTW(XF), KITP))], KTWIN1B), c.st("jca", [rbq, lbo], "( %s /\\\\ %s )" % (ZHQ, LBQ))], KTWIN1BS)\n'
assert _sb.count(_Pb) == 1 and _sb.count(_Eb) == 1
_sb = _sb.replace(_Pb, _Pbn).replace(_Eb, _Ebn).replace("def gen_ktwin1b():", "def gen_ktwin1bs():")
_nsb = dict(k92j.__dict__)
_nsb.update(KTWIN1BS=KTWIN1BS, ZHQ=ZHQ, LBQ=LBQ)
exec(compile(_sb, "k98a_ktwin1bs", "exec"), _nsb)
gen_ktwin1bs = _nsb["gen_ktwin1bs"]

# case_as , case_bs : k92l's case_a , case_b through the strong lemmas
_ca = inspect.getsource(k92l.case_a)
_Ca = '''    KAZ = tinst(KTWIN1A, MAPz)
    ra = kasm.apply(p, ca, "ktwin1a", HA, KAZ, fa)
    VA = KAZ[len("( %s = " % KTW(TZ)):-len(" /\\\\ %s )" % KINZ)]
    assert KAZ == "( %s = %s /\\\\ %s )" % (KTW(TZ), VA, KINZ)
    return ra, KAZ, VA
'''
_Can = '''    KAZ = tinst(KTWIN1A, MAPz)
    ZZ = tinst(ZHQ, MAPz)
    ra3 = kasm.apply(p, ca, "ktwin1as", HA, "( %s /\\\\ %s )" % (KAZ, ZZ), fa)
    ra = ca.st("simpld", [ra3], KAZ)
    zz = ca.st("simprd", [ra3], ZZ)
    VA = KAZ[len("( %s = " % KTW(TZ)):-len(" /\\\\ %s )" % KINZ)]
    assert KAZ == "( %s = %s /\\\\ %s )" % (KTW(TZ), VA, KINZ)
    return ra, KAZ, VA, zz, ZZ
'''
assert _ca.count(_Ca) == 1
_ca = _ca.replace(_Ca, _Can).replace("def case_a(", "def case_as(")
_cb = inspect.getsource(k92l.case_b)
_Cb = '''    KBZ = tinst(KTWIN1B, MAPBz)
    rb = kasm.apply(p, cb, "ktwin1b", HB, KBZ, fb)
    VB = KBZ[len("( %s = " % KTW(TZ)):-len(" /\\\\ %s )" % KINZ)]
    assert KBZ == "( %s = %s /\\\\ %s )" % (KTW(TZ), VB, KINZ)
    return rb, KBZ, VB
'''
_Cbn = '''    KBZ = tinst(KTWIN1B, MAPBz)
    ZZ, LL3 = tinst(ZHQ, MAPBz), tinst(LBQ, MAPBz)
    ZL3 = "( %s /\\\\ %s )" % (ZZ, LL3)
    rb3 = kasm.apply(p, cb, "ktwin1bs", HB, "( %s /\\\\ %s )" % (KBZ, ZL3), fb)
    rb = cb.st("simpld", [rb3], KBZ)
    zl = cb.st("simprd", [rb3], ZL3)
    zz = cb.st("simpld", [zl], ZZ)
    ll = cb.st("simprd", [zl], LL3)
    VB = KBZ[len("( %s = " % KTW(TZ)):-len(" /\\\\ %s )" % KINZ)]
    assert KBZ == "( %s = %s /\\\\ %s )" % (KTW(TZ), VB, KINZ)
    return rb, KBZ, VB, zz, ZZ, ll, LL3
'''
assert _cb.count(_Cb) == 1
_cb = _cb.replace(_Cb, _Cbn).replace("def case_b(", "def case_bs(")
_nsc = dict(k92l.__dict__)
_nsc.update(ZHQ=ZHQ, LBQ=LBQ)
exec(compile(_ca, "k98a_case_as", "exec"), _nsc)
exec(compile(_cb, "k98a_case_bs", "exec"), _nsc)
case_as, case_bs = _nsc["case_as"], _nsc["case_bs"]


if __name__ == "__main__":
    gen_ktwin1as()
    gen_ktwin1bs()
    open("k98a.msrc", "w").write("\n".join(kh.L) + "\n")
