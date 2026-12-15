#!/usr/bin/env python3
"""Step 4c, M5 (k44, twenty-second part): the parameters, motives and minor
premises of the recursor types of a mutual block do not depend on the
former.  ` kmrtgrc ` : the recursor type of former ` E ` with its body
after those binders replaced by ` Y ` is the telescope of the parameters,
the chain of the motives and the chain of the minor premises ending in
` Y ` , and its first binder types are that telescope's ( k44b's ` kmtel `
without the constructor's fields ); ` kmalle ` : a valuation of those
binders of the owner's recursor type is one of every former's, so the
per-former facts ` ALLE ` of ` kmiovr ` follow from the ones without it,
` ALLEp ` , and that valuation's membership at the owner.
Writes k44v.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, RC
from k16c import XTl
from k16d import kxtdm_inst, kps_le_n
from k41h import Pp, NF, Mm, B0
import k41e
from k41f import RTGm, NRm, KMRTGSH_H, KMRTGSH_C, R1, SQ, HM, GM
from k41g import MTF, MNRF
import k44b
import k44f
import k44s
from k44b import SPM
from karith import Arith

Qq = k41e.Qq
SQH, SQG = SQ(HM, NF), SQ(GM, Mm)
TELp = lambda Y: RC(k44b.A1z, Pp, RC(SQH, NF, RC(SQG, Mm, Y)))
KMRTGRC_H = (KMRTGSH_H, "Y e. KEx")
KMRTGRC_C = "( %s = %s /\\ A. k e. %s %s = %s )" % (TELp("Y"), RC(RTGm, SPM, "Y"), SPM, DM(TELp("Y"), "k"), DM(RTGm, "k"))
assert "Y" not in tstr(KMRTGSH_H).split()


def _src_kmrtgrc():
    src = inspect.getsource(k44b.gen_kmtel)
    src = src.replace("def gen_kmtel():", "def gen_kmrtgrc():", 1)
    a = src[src.index('    p = P("kmtel",'):src.index("\n    c = Ctx(p, KMTEL_H)")]
    src = src.replace(a, '    p = P("kmrtgrc", "The recursor type of former ` E ` of a mutual block with its body after the parameters, the motives and the minor premises '
                         'replaced by ` Y ` is the telescope of those binders ending in ` Y ` , with the same first binder types.")', 1)
    R = [
        ("    c = Ctx(p, KMTEL_H)", "    c = Ctx(p, KMRTGRC_H)"),
        ('    sP, sM, sN, gc, jM, sY = g("%s e. _om" % Pp), g("%s e. _om" % Mm), g("%s e. _om" % NF), g(GC), g("J e. %s" % Mm), g("Y e. KEx")',
         '    sP, sM, sN, sY = g("%s e. _om" % Pp), g("%s e. _om" % Mm), g("%s e. _om" % NF), g("Y e. KEx")'),
        ('    TB = lambda x: tinst(x, {"E": OJ})', '    TB = lambda x: x'),
    ]
    for old, new in R:
        assert src.count(old) == 1, old[:80]
        src = src.replace(old, new, 1)
    i0 = src.index("    gcj = rsp_at(p, c, \"j'\", \"J\", Mm, GCo, gc, jM)")
    i1 = src.index("    A.labs[QJ] = sQ")
    src = src[:i0] + '''    kexss = lambda lab, e: c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), lab], "%s e. LW" % e)
    x3K = sY
    x3L = kexss(x3K, "Y")
''' + src[i1:]
    i0 = src.index("    kpX3b, _ = rw(")
    src = src[:i0] + '''    tq = c.st("eqcomd", [teq], "%s = %s" % (EE, TEL("Y")))
    tdm, _ = rw(p, c, dmE, "A. k e. %s %s = %s" % (SPM, DM(EE, "k"), DM(RT, "k")), tq, EE, TEL("Y"))
    c.st("jca", [teq, tdm], KMRTGRC_C)
    p.done()
'''
    for bad in ("kmlfsp_at(", "g(GC)", "jM", "sF", "LFJ", "TLOUT"):
        assert bad not in src, bad
    return src


def gen_kmrtgrc():
    ns = dict(vars(k44b))
    ns.update(P=P, KMRTGRC_H=KMRTGRC_H, KMRTGRC_C=KMRTGRC_C, RT=RTGm, X3=lambda Y: Y, TEL=TELp, QJ=Qq)
    exec(_src_kmrtgrc(), ns)
    ns["gen_kmrtgrc"]()


# ------------------------------------------------------------------ kmalle
ED = k44s.ED
RTGe = lambda e: tsub(tinst(RTGm, {"H": MTF, "G": MNRF}), {"E": e})
HXe = lambda e: "H e. %s" % XTl(RTGe(e), SPM, R0, "s", "U")
assert HXe("E") in ED
EDp = [l for l in ED if l != HXe("E")]
for _l in EDp:
    assert "H" not in _l.split()
PSIpg = lambda e: k44s.grp([tsub(l, {"E": e}) for l in EDp])
PSIp = lambda e: tstr(PSIpg(e))
ALLEp = "A. f' e. %s %s" % (NF, PSIp("f'"))
TB = k44f.TB
OJ = k44f.OJ
KMALLE_H = ((ALLEp, HXe(OJ)), (TB(KMRTGSH_H), ("s e. %s" % D1, "U e. %s" % D3)))
GV = "g'"
assert GV not in tstr(KMALLE_H).split()
TBe = lambda x, e: tinst(tinst(x, {"E": e}), {"H": MTF, "G": MNRF})
NRe = lambda e: TBe(NRm, e)
assert KPS(RTGe("E"), NRe("E")) in ED and "%s e. KEx" % RTGe("E") in ED


def pick(tok, n=1):
    import string
    cands = [x for x in list(string.ascii_lowercase) + [x + "'" for x in string.ascii_lowercase] if x not in tok]
    return cands[:n]


def gen_kmalle():
    p = P("kmalle", "A valuation of the parameters, the motives and the minor premises of the recursor type of the owner of constructor ` J ` of a mutual block "
          "is one of every former's recursor type, so the per-former facts with that valuation follow from the ones without it.")
    c = Ctx(p, KMALLE_H)
    g = c.get
    sS, sU = g("s e. %s" % D1), g("U e. %s" % D3)
    sP, sM, sN, sQ = g("%s e. _om" % Pp), g("%s e. _om" % Mm), g("%s e. _om" % NF), g("%s e. _om" % TBe(Qq, OJ))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    b0K = c.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    RTo, NRo = RTGe(OJ), NRe(OJ)
    kr = kasm.apply(p, c, "kmrtgsh", TB(KMRTGSH_H), TB(KMRTGSH_C), {})
    r1 = c.st("simp1d", [kr], TB(R1))
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RTo), c.st("simprd", [r1], KPS(RTo, NRo))
    A = Arith(p, c, {Pp: sP, NF: sN, Mm: sM, TBe(Qq, OJ): sQ})
    spm = A.mem(SPM)
    kpRS = kps_le_n(p, c, RTo, SPM, NRo, None, None, A.le(SPM, NRo), kpRT)
    TELb = TBe(TELp(B0), OJ)
    assert TELb == TBe(TELp(B0), GV)
    DMQ = lambda X, Y_: "A. k e. %s %s = %s" % (SPM, DM(X, "k"), DM(Y_, "k"))
    rco = kasm.apply(p, c, "kmrtgrc", tinst(TBe(KMRTGRC_H, OJ), {"Y": B0}), tsub(TBe(KMRTGRC_C, OJ), {"Y": B0}), {"%s e. KEx" % B0: b0K})
    dmo = c.st("simprd", [rco], DMQ(TELb, RTo))

    def pf(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        gN = c2.get("%s e. %s" % (GV, NF))
        ps = rsp_at(p, c2, "f'", GV, NF, PSIp, L(g(ALLEp), ALLEp), gN)
        fx = k44s.split_conj(p, c2, ps, PSIpg(GV))
        RTg, NRg = RTGe(GV), NRe(GV)
        rcg = kasm.apply(p, c2, "kmrtgrc", tinst(TBe(KMRTGRC_H, GV), {"Y": B0}), tsub(TBe(KMRTGRC_C, GV), {"Y": B0}), dict(fx, **{"%s e. KEx" % B0: L(b0K, "%s e. KEx" % B0)}))
        dmg = c2.st("simprd", [rcg], DMQ(TELb, RTg))
        kv = pick(set(tstr(c2.t).split()) | set(TELb.split()))[0]

        def pk(c3):
            ch3 = ch + [c3.H]
            kS = c3.get("%s e. %s" % (kv, SPM))
            DMb = lambda X, Y_: lambda k: "%s = %s" % (DM(X, k), DM(Y_, k))
            a = rsp_at(p, c3, "k", kv, SPM, DMb(TELb, RTo), up(p, dmo, DMQ(TELb, RTo), ch3), kS)
            b = rsp_at(p, c3, "k", kv, SPM, DMb(TELb, RTg), up(p, dmg, DMQ(TELb, RTg), [c2.H, c3.H]), kS)
            return c3.st("eqtr3d", [a, b], "%s = %s" % (DM(RTo, kv), DM(RTg, kv)))
        dmq = ral_intro(p, c2, "k", kv, SPM, lambda k: "%s = %s" % (DM(RTo, k), DM(RTg, k)), pk)
        A2 = Arith(p, c2, {Pp: L(sP, "%s e. _om" % Pp), NF: L(sN, "%s e. _om" % NF), Mm: L(sM, "%s e. _om" % Mm), TBe(Qq, GV): fx["%s e. _om" % TBe(Qq, GV)]})
        kpSg = kps_le_n(p, c2, RTg, SPM, NRg, None, None, A2.le(SPM, NRg), fx[KPS(RTg, NRg)])
        xq = kxtdm_inst(p, c2, RTo, L(rtK, "%s e. KEx" % RTo), RTg, fx["%s e. KEx" % RTg], SPM, L(spm, "%s e. _om" % SPM), L(kpRS, KPS(RTo, SPM)), kpSg, dmq,
                        R0, L(r0, "%s e. %s" % (R0, D2)), s="s", sl=L(sS, "s e. %s" % D1), t="U", tl=L(sU, "U e. %s" % D3))
        fx[HXe(GV)] = c2.st("eleqtrd", [L(g(HXe(OJ)), HXe(OJ)), xq], HXe(GV))
        return kasm.build(p, c2, k44s.PSIg(GV), fx)
    ral_intro(p, c, "f'", GV, NF, k44s.PSI, pf)
    p.done()


if __name__ == "__main__":
    gen_kmrtgrc()
    gen_kmalle()
    open("k44v.msrc", "w").write("\n".join(kh.L) + "\n")
