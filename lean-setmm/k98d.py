#!/usr/bin/env python3
"""v2 (k98, fourth part): kctvb, the restored value of an auxiliary
constructor at its converted fields when the occurrence's recorded block
` E ` is a Step 4b block (k98c's ` kctvw ` with ` KVcb ` in place of
` KVc ` ).  When the old model ` U ` gives the recorded constructor the
value ` KVcb ` at the witness ` W ` , the template's value applied to the
converted fields rebased onto the argument's value (reached through the
recorded constructor's fields) is the body of the constructor's value at
that valuation, the tree with the label ` LAB ` and the children ` CHV `
( ` kvcbval ` , ` kfcbfd ` , ` kcuapp ` ), since the sort is not zero at the
levels ` L ` .  The proof is k98c's, with the constructor's value and its
body changed.  Writes k98d.msrc."""
import inspect
import kh
from kasm import tinst, tsub, leaves
from k44m import grp
from k24a import VCB, VCBbody, FCb
from k24o import KFCB_H
import k98c
del kh.L[:]

D2, D3, FD, AW = k98c.D2, k98c.D3, k98c.FD, k98c.AW
UKVB = "( U ` %s ) = %s" % (k98c.RCN, VCB("E", "O", "W", "U"))
MFC = {"D": "E", "J": "O", "S": "L", "T": "W"}
_old = leaves(k98c.KCTV_H)
assert k98c.UKV in _old and "W" not in " ".join(_old).split()


def _swap(t):
    if isinstance(t, str):
        return UKVB if t == k98c.UKV else t
    return tuple(_swap(x) for x in t)


_extra = ["W e. %s" % D3] + [l for l in leaves(tinst(KFCB_H, MFC)) if l not in _old]
KCTVB_H = (_swap(k98c.KCTV_H), grp(_extra))
BODc = FCb("E", "O", "L", "W")
_FCB0 = "( z e. %s |-> " % D2
assert BODc.startswith(_FCB0) and BODc.endswith(" )")
IFZb = lambda z: tsub(BODc[len(_FCB0):-2], {"z": z})
_IF0 = "if ( %s , (/) , " % k98c.PRd
assert IFZb("z").startswith(_IF0) and IFZb("z").endswith(" )")
TRb = lambda z: IFZb(z)[len(_IF0):-2]
assert IFZb("z") == "%s%s )" % (_IF0, TRb("z")) and TRb("z").startswith("( <. O , ")
KCTVB_C = "%s = %s" % (AW(k98c.KVS, k98c.fJ, k98c.RBC), TRb(k98c.RBC))

_src = inspect.getsource(k98c.gen_kctvw).split("\n")


def _seg(lines, first, last):
    """indices of the lines from the one starting with first to the next one starting with last"""
    a = [i for i, l in enumerate(lines) if l.startswith(first)]
    assert len(a) == 1, first
    b = [i for i, l in enumerate(lines) if l.startswith(last) and i >= a[0]]
    return a[0], b[0]


_S4 = '''    VCB_ = VCB("E", "O", "W", "U")
    VCL = "( %s ` L )" % VCB_
    BODs = FCb("E", "O", "s", "W")
    BODc = FCb("E", "O", "L", "W")
    CUs = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , U >. >. >. >. )" % (CTY, PF, BODs, R0)
    KCuX = "( ( KCu ` %s ) ` <. %s , <. %s , <. L , <. %s , U >. >. >. >. )" % (CTY, PF, BODc, R0)
    VCM = "( s e. %s |-> %s )" % (D1, CUs)
    assert VCBbody("E", "O", "W", "U") == VCM, VCM[:300]
    V4 = "( ( E e. _V /\\\\ O e. _V ) /\\\\ ( W e. _V /\\\\ U e. _V ) )"
    v4 = c.st("jca", [c.st("jca", [g("E e. _V"), c.st("elexd", [oO], "O e. _V")], "( E e. _V /\\\\ O e. _V )"),
                      c.st("jca", [c.st("elexd", [g("W e. %s" % D3)], "W e. _V"), c.st("elexd", [sU], "U e. _V")], "( W e. _V /\\\\ U e. _V )")], V4)
    kv = c.st("syl", [v4, p.st("kvcbval", [], "( %s -> %s = %s )" % (V4, VCB_, VCM))], "%s = %s" % (VCB_, VCM))
    kv2 = c.st("syl", [sL, p.st("fvmpt", [p.st("!cong", [], "( s = L -> %s = %s )" % (CUs, KCuX)), p.st("eqid", [], "%s = %s" % (VCM, VCM)), p.st("fvex", [], "%s e. _V" % KCuX)],
                                        "( L e. %s -> ( %s ` L ) = %s )" % (D1, VCM, KCuX))], "( %s ` L ) = %s" % (VCM, KCuX))
    vcl = c.st("eqtrd", [c.st("fveq1d", [kv], "%s = ( %s ` L )" % (VCL, VCM)), kv2], "%s = %s" % (VCL, KCuX))
    url = c.st("eqtrd", [c.st("fveq1d", [g(UKVB)], "( ( U ` %s ) ` L ) = %s" % (RCN, VCL)), vcl], "( ( U ` %s ) ` L ) = %s" % (RCN, KCuX))'''
_S8 = '''    IFZ = IFZb
    assert BODc == "( z e. %s |-> %s )" % (D2, IFZ("z"))
    bfd = kasm.apply(p, c, "kfcbfd", tinst(KFCB_H, MFC), "%s e. %s" % (BODc, FD), {})'''
_S9 = '''    ifx = p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("ovex", [], "%s e. _V" % TRb(RBC))], "%s e. _V" % IFZ(RBC))
    bv = c.st("syl", [rbD, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (RBC, IFZ("z"), IFZ(RBC))), p.st("eqid", [], "%s = %s" % (BODc, BODc)), ifx],
                                        "( %s e. %s -> ( %s ` %s ) = %s )" % (RBC, D2, BODc, RBC, IFZ(RBC)))], "( %s ` %s ) = %s" % (BODc, RBC, IFZ(RBC)))
    bf = c.st("iffalsed", [g("-. %s" % PRd)], "%s = %s" % (IFZ(RBC), TRb(RBC)))
    R1 = AW(KVS, fJ, RBC)
    f1 = c.st("eqtrd", [c.st("eqtrd", [a3, kcm], "%s = %s" % (R1, AW(KCuX, "( %s +o %s )" % (PE, fJ), RBC))), x3], "%s = %s" % (R1, AW(KCuX, PF, RBC)))
    f2 = c.st("eqtrd", [c.st("eqtrd", [f1, ka5], "%s = ( %s ` %s )" % (R1, BODc, RBC)), bv], "%s = %s" % (R1, IFZ(RBC)))
    c.st("eqtrd", [f2, bf], KCTVB_C)'''
for _first, _last, _new in (("    ifx = ", '    c.st("eqtrd", [f3, t4], KCTV_C)', _S9), ("    IFZ = lambda z:", "    bfd = ", _S8), ("    VCL = ", "    url = ", _S4)):
    _a, _b = _seg(_src, _first, _last)
    _src[_a:_b + 1] = _new.split("\n")
_src = "\n".join(_src)
_P = 'p = P("kctvw", "v2: the restored value of an auxiliary constructor, its template\'s value, applied to the converted fields rebased onto the argument\'s value is the recorded constructor\'s pair of its index and the converted fields.")'
_Pn = 'p = P("kctvb", "v2: the restored value of an auxiliary constructor whose occurrence\'s recorded block is a Step 4b block, its template\'s value, applied to the converted fields rebased onto the argument\'s value is the tree of the recorded constructor at that valuation.")'
assert _src.count(_P) == 1 and _src.count("    c = Ctx(p, KCTV_H)\n") == 1
_src = _src.replace(_P, _Pn).replace("    c = Ctx(p, KCTV_H)\n", "    c = Ctx(p, KCTVB_H)\n").replace("def gen_kctvw():", "def gen_kctvb():")
_ns = dict(k98c.__dict__)
_ns.update(VCB=VCB, VCBbody=VCBbody, FCb=FCb, KFCB_H=KFCB_H, MFC=MFC, UKVB=UKVB, KCTVB_H=KCTVB_H, KCTVB_C=KCTVB_C, IFZb=IFZb, TRb=TRb, tinst=tinst)
exec(compile(_src, "k98d_kctvb", "exec"), _ns)
gen_kctvb = _ns["gen_kctvb"]


if __name__ == "__main__":
    gen_kctvb()
    open("k98d.msrc", "w").write("\n".join(kh.L) + "\n")
