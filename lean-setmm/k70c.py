#!/usr/bin/env python3
"""Step 4d (k70, third part): kontyp, the typing of an original constructor
of a nested block in the model (v1).  The original constructor ` J ` has the
declared type ` X ` (its fields per ` CN1 ` , ` CN2 ` , its result type the
auxiliary constructor's).  Its value at the level valuation ` S ` is the
curried function over ` X ` 's fields whose body at a valuation ` h ` is the
auxiliary constructor's body ` FCx ` at ` h ` converted by ` GI ` (the
preimage map of k69b) and rebased onto ` Z ` .  It lies in ` X ` 's value:
` kcutyp ` , with ` kxtcnvr ` (per field ` kontcfa ` , ` kontcfn ` ) making the
converted valuation one of the auxiliary constructor's, ` kmvcbfc ` for the
body there and ` kcodom ` for the result type's value, which with no
parameters and indices is the same at both valuations.  kfvlwd: a function
from valuations to ` LW ` has its values in ` LW ` everywhere.  Writes
k70c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, up, trep, rw, eq_sub
from k13c import rsp_at, ral_intro
from k15b import R0
from k15d import KIg
from k24a import KXT
from k40c import G3, g3_at
from k40g import KFCB_H
from k42c import BJ, CJ, Pp
from k42d import fJ, PRs, Mm, XTh
from k42m import Bj
from k40f import PF
from k57a import leaves_of
from k63a import D1, D2, D3
from k64b import RB, XTL, KXTCNVR_H, KXTCNVR_C
from k65b import AUX
from k43g import KVCB_H, FC, FCx, IFz, IFh, XTC, OJ, Qq
import k42n
from k69a import VNI
from k69b import GI, CVI, PFQ, FX, KONTOF_C, xtsh_l, pj_at, PJL0
from k69d import KONTO_H
from k68b import VNP
from k70a import KMVCBFC_C, KCODOM_H, KCODOM_C, VNIo
from k70b import KONTC_CTX, KONTCFA_H, KONTCFN_H, XQ
del kh.L[:]

FD = "( LW ^m %s )" % D2
KFVLWD_C = "( F e. %s -> ( F ` A ) e. LW )" % FD
KONTC0 = KONTC_CTX[:2]
_C0 = set(leaves_of(KONTC0))
KVEX = [l for l in leaves_of(KVCB_H) if l not in _C0 and l not in k42n.PJL]
CODX = "( ( KBd ` X ) ` %s ) = %s" % (fJ, Bj)
KONTYP_H = (KONTC0, (tuple(KVEX[:3]), tuple(KVEX[3:])), CODX)
HB = "p'"
WH = lambda h: RB(CVI(fJ, h), fJ, "Z")
FCN = "( %s e. %s |-> ( %s ` %s ) )" % (HB, D2, FCx, WH(HB))
KONTYP_C = "( ( KCu ` X ) ` <. %s , <. %s , <. S , <. Z , U >. >. >. >. ) e. %s" % (fJ, FCN, KIg("X", "Z", "U"))
assert len(KVEX) == 6
assert not set([HB, "e", "r", "q"]) & set(FCN.split()) - set([HB])


def gen_kfvlwd():
    p = P("kfvlwd", "A function from valuations to ` LW ` has its values in ` LW ` at every set.")
    c = Ctx(p, "F e. %s" % FD)
    fm = c.st("syl", [c.get("F e. %s" % FD), p.st("elmapi", [], "( F e. %s -> F : %s --> LW )" % (FD, D2))], "F : %s --> LW" % D2)
    ca = Ctx(p, (c.t, "A e. %s" % D2))
    t1 = ca.st("ffvelcdmd", [up(p, fm, "F : %s --> LW" % D2, [c.H, ca.H]), ca.get("A e. %s" % D2)], "( F ` A ) e. LW")
    cn = Ctx(p, (c.t, "-. A e. %s" % D2))
    fdm = cn.st("syl", [up(p, fm, "F : %s --> LW" % D2, [c.H, cn.H]), p.st("fdm", [], "( F : %s --> LW -> dom F = %s )" % (D2, D2))], "dom F = %s" % D2)
    nd = cn.st("mtbird", [cn.get("-. A e. %s" % D2), cn.st("eleq2d", [fdm], "( A e. dom F <-> A e. %s )" % D2)], "-. A e. dom F")
    f0 = cn.st("syl", [nd, p.st("ndmfv", [], "( -. A e. dom F -> ( F ` A ) = (/) )")], "( F ` A ) = (/)")
    t2 = cn.st("eqeltrd", [f0, cn.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( F ` A ) e. LW")
    p.st("pm2.61dan", [t1, t2], KFVLWD_C)
    p.done()


def gen_kontyp():
    p = P("kontyp", "v1: the value of an original constructor of a nested block, the auxiliary constructor's body at its fields converted by ` KTo ` 's inverse, lies in the value of its declared type.")
    c = Ctx(p, KONTYP_H)
    g = c.get
    sS, sT, sU, sZ, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("Z e. %s" % D2), g("J e. %s" % Mm)
    fO, bK, kpb = g3_at(p, c, "J", jM, g(G3))
    xK, kpx = g("X e. KEx"), g(KPS("X", fJ))
    pj = pj_at(p, c, set(PJL0))
    cK = pj["%s e. KEx" % CJ]
    vnp = g(VNP)
    # no parameters: Z is the base, BJ is CJ, and the binders are the fields
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    ZXP = "Z e. %s" % KXT(CJ, Pp, "S", R0, "U")
    zX0, ZX0 = rw(p, c, pj[ZXP], ZXP, vnp, Pp, "(/)")
    X0 = KXT(CJ, "(/)", "S", R0, "U")
    zx0 = c.st("syl2anc", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), cK,
                           p.st("kxt0r", [], "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx ) -> %s = { %s } )" % (D1, R0, D2, D3, CJ, X0, R0))], "%s = { %s }" % (X0, R0))
    zr = c.st("syl", [c.st("eleqtrd", [zX0, zx0], "Z e. { %s }" % R0), p.st("elsni", [], "( Z e. { %s } -> Z = %s )" % (R0, R0))], "Z = %s" % R0)
    BJ0 = "( ( KBd ` %s ) ` (/) )" % CJ
    bj = c.st("eqtrd", [c.st("fveq2d", [vnp], "%s = %s" % (BJ, BJ0)), c.st("syl", [cK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (CJ, BJ0, CJ))], "%s = %s" % (BJ0, CJ))], "%s = %s" % (BJ, CJ))
    pf = c.st("eqtrd", [c.st("oveq1d", [vnp], "%s = ( (/) +o %s )" % (PF, fJ)), c.st("syl", [fO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (fJ, fJ, fJ))], "( (/) +o %s ) = %s" % (fJ, fJ))],
               "%s = %s" % (PF, fJ))
    # the owner has no indices
    OWNb = "A. o e. dom ( 2nd ` ( 2nd ` D ) ) ( 2nd ` ( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` D ) ) ` o ) ) ) ) e. dom ( 1st ` D )"
    oD = rsp_at(p, c, "o", "J", Mm, lambda o: "( 2nd ` ( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` D ) ) ` %s ) ) ) ) e. dom ( 1st ` D )" % o, g(OWNb), jM)
    assert OJ == "( 2nd ` ( 2nd ` ( 2nd ` ( ( 2nd ` ( 2nd ` D ) ) ` J ) ) ) )"
    vno = rsp_at(p, c, "e", OJ, "dom ( 1st ` D )", lambda e: "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % e, g(VNI), oD)
    assert VNIo == "( 2nd ` ( 2nd ` ( ( 1st ` D ) ` %s ) ) ) = (/)" % OJ
    # the auxiliary constructor's binders' valuations
    XH = XTh(fJ, "U")
    x1, X1 = eq_sub(p, c, bj, BJ, CJ, XH)
    x2, X2 = eq_sub(p, c, zr, "Z", R0, X1)
    x3, X3 = eq_sub(p, c, c.st("eqcomd", [pf], "%s = %s" % (fJ, PF)), fJ, PF, X2)
    assert X3 == XTC, X3[:200]
    xte = c.st("eqtrd", [c.st("eqtrd", [x1, x2], "%s = %s" % (XH, X2)), x3], "%s = %s" % (XH, XTC))
    # the body at every valuation of X 's fields
    qv = [v for v in ("a'", "b'", "d'", "f'", "g'", "h'") if v not in set(c.H.split()) and v not in set(FCN.split())][0]
    mC = {"S": "S", "L": "S", "R": "Z", "Q": "Z", "T": "U", "U": "U", "E": BJ, "F": "X", "N": fJ, "Z": qv, "G": GI}
    HYPRi = tinst(KXTCNVR_H[2][1], mC)
    BODY = lambda k: tinst(HYPRi[len("A. k e. %s " % fJ):], {"k": k})
    assert HYPRi == "A. k e. %s %s" % (fJ, BODY("k"))
    KBQ = lambda q: "( %s ` %s ) e. %s" % (FCN, q, KIg("( ( KBd ` X ) ` %s )" % fJ, q, "U"))

    def body(cq):
        L = lambda lab, st: up(p, lab, st, [c.H, cq.H])
        qX = cq.get("%s e. %s" % (qv, XQ))
        mQ = {"Q": qv}

        def pt(ct):
            cd = Ctx(p, (ct.t, "%s e. %s" % (tinst(CVI(FX, PFQ(FX)), mQ), D2)))
            ca = Ctx(p, (cd.t, AUX(FX)))
            cn = Ctx(p, (cd.t, "-. %s" % AUX(FX)))
            ra = kasm.apply(p, ca, "kontcfa", tinst(KONTCFA_H, mQ), tinst(KONTOF_C, mQ), {})
            rn = kasm.apply(p, cn, "kontcfn", tinst(KONTCFN_H, mQ), tinst(KONTOF_C, mQ), {})
            r = p.st("pm2.61dan", [ra, rn], "( %s -> %s )" % (cd.H, tinst(KONTOF_C, mQ)))
            return p.st("ex", [r], "( %s -> ( %s e. %s -> %s ) )" % (ct.H, tinst(CVI(FX, PFQ(FX)), mQ), D2, tinst(KONTOF_C, mQ)))
        assert BODY(FX) == "( %s e. %s -> %s )" % (tinst(CVI(FX, PFQ(FX)), mQ), D2, tinst(KONTOF_C, mQ))
        hyr = ral_intro(p, cq, "k", FX, fJ, BODY, pt)
        kx = kasm.apply(p, cq, "kxtcnvr", tinst(KXTCNVR_H, mC), tinst(KXTCNVR_C, mC),
                        {"%s e. KEx" % BJ: L(bK, "%s e. KEx" % BJ), KPS(BJ, fJ): L(kpb, KPS(BJ, fJ)), "%s e. _om" % fJ: L(fO, "%s e. _om" % fJ), HYPRi: hyr,
                         "X e. KEx": L(xK, "X e. KEx"), KPS("X", fJ): L(kpx, KPS("X", fJ))})
        W = WH(qv)
        XTW = "%s e. %s" % (W, XTh(fJ, "U"))
        assert tinst(KXTCNVR_C, mC) == XTW and XTh(fJ, "U") == XTL(BJ, fJ, "S", "Z", "U")
        # the converted valuation is one of the auxiliary constructor's
        wC = cq.st("eleqtrd", [kx, L(xte, "%s = %s" % (XTh(fJ, "U"), XTC))], "%s e. %s" % (W, XTC))
        # the auxiliary constructor's body there, in the result type's value
        fcb = kasm.apply(p, cq, "kmvcbfc", KVCB_H, KMVCBFC_C, dict((k_, L(v_, k_)) for k_, v_ in pj.items()))
        fw = rsp_at(p, cq, "q", W, XTC, lambda q: "( %s ` %s ) e. %s" % (FCx, q, KIg(Bj, q, "U")), fcb, wC)
        qs = xtsh_l(p, cq, "X", L(xK, "X e. KEx"), "Z", L(sZ, "Z e. %s" % D2), fJ, L(fO, "%s e. _om" % fJ), L(kpx, KPS("X", fJ)), "S", L(sS, "S e. %s" % D1), "U", L(sU, "U e. %s" % D3), qv, qX)
        qD = cq.st("simpld", [qs], "%s e. %s" % (qv, D2))
        ws = xtsh_l(p, cq, BJ, L(bK, "%s e. KEx" % BJ), "Z", L(sZ, "Z e. %s" % D2), fJ, L(fO, "%s e. _om" % fJ), L(kpb, KPS(BJ, fJ)), "S", L(sS, "S e. %s" % D1), "U", L(sU, "U e. %s" % D3), W, kx)
        wD = cq.st("simpld", [ws], "%s e. %s" % (W, D2))
        fcd = dict((k_, L(v_, k_)) for k_, v_ in pj.items())
        fcd.update({"%s = (/)" % Pp: L(vnp, "%s = (/)" % Pp), VNIo: L(vno, VNIo)})
        kw = kasm.apply(p, cq, "kcodom", tinst(KCODOM_H, {"H": W}), tinst(KCODOM_C, {"H": W}), dict(fcd, **{"%s e. %s" % (W, D2): wD}))
        kq = kasm.apply(p, cq, "kcodom", tinst(KCODOM_H, {"H": qv}), tinst(KCODOM_C, {"H": qv}), dict(fcd, **{"%s e. %s" % (qv, D2): qD}))
        REC = KCODOM_C.split(" = ", 1)[1]
        assert tinst(KCODOM_C, {"H": W}) == "%s = %s" % (KIg(Bj, W, "U"), REC)
        kk = cq.st("eqtr4d", [kw, kq], "%s = %s" % (KIg(Bj, W, "U"), KIg(Bj, qv, "U")))
        cx = cq.st("syl", [L(g(CODX), CODX), p.st("!cong", [], "( %s -> %s = %s )" % (CODX, KIg("( ( KBd ` X ) ` %s )" % fJ, qv, "U"), KIg(Bj, qv, "U")))],
                   "%s = %s" % (KIg("( ( KBd ` X ) ` %s )" % fJ, qv, "U"), KIg(Bj, qv, "U")))
        fwx = cq.st("eleqtrrd", [cq.st("eleqtrd", [fw, kk], "( %s ` %s ) e. %s" % (FCx, W, KIg(Bj, qv, "U"))), cx], "( %s ` %s ) e. %s" % (FCx, W, KIg("( ( KBd ` X ) ` %s )" % fJ, qv, "U")))
        fv = cq.st("syl", [qD, p.st("fvmpt", [p.st("!cong", [], "( %s = %s -> ( %s ` %s ) = ( %s ` %s ) )" % (HB, qv, FCx, WH(HB), FCx, W)), p.st("eqid", [], "%s = %s" % (FCN, FCN)),
                                             p.st("fvex", [], "( %s ` %s ) e. _V" % (FCx, W))], "( %s e. %s -> ( %s ` %s ) = ( %s ` %s ) )" % (qv, D2, FCN, qv, FCx, W))],
                   "( %s ` %s ) = ( %s ` %s )" % (FCN, qv, FCx, W))
        return cq.st("eqeltrd", [fv, fwx], KBQ(qv))
    allq = ral_intro(p, c, "q", qv, XQ, KBQ, body)
    # the body is a function from valuations to LW
    fcD = kasm.apply(p, c, "kmfcbfd", KFCB_H, "%s e. %s" % (FC, FD), dict(pj))
    fcx = p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (IFz, IFh))], "%s = %s" % (FC, FCx))
    fcxD = c.st("eqeltrrd", [c.st("a1i", [fcx], "%s = %s" % (FC, FCx)), fcD], "%s e. %s" % (FCx, FD))
    ch = Ctx(p, (c.t, "%s e. %s" % (HB, D2)))
    fl = ch.st("syl", [up(p, fcxD, "%s e. %s" % (FCx, FD), [c.H, ch.H]), p.st("kfvlwd", [], "( %s e. %s -> ( %s ` %s ) e. LW )" % (FCx, FD, FCx, WH(HB)))], "( %s ` %s ) e. LW" % (FCx, WH(HB)))
    fm = p.st("fmptd", [fl, p.st("eqid", [], "%s = %s" % (FCN, FCN))], "( %s -> %s : %s --> LW )" % (c.H, FCN, D2))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                        p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, FCN, FD, FCN, D2))], "( %s e. %s <-> %s : %s --> LW )" % (FCN, FD, FCN, D2))
    fnD = c.st("mpbird", [fm, c.st("a1i", [em], "( %s e. %s <-> %s : %s --> LW )" % (FCN, FD, FCN, D2))], "%s e. %s" % (FCN, FD))
    # kcutyp
    KCB = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> ( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. ) e. %s )" % (
        KPS(e, fJ), KXT(e, fJ, "S", r, "U"), FCN, KIg("( ( KBd ` %s ) ` %s )" % (e, fJ), "q", "U"), e, fJ, FCN, r, KIg(e, r, "U"))
    k = p.st("kcutyp", [], "( %s e. _om -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (fJ, D1, D3, FCN, FD, D2, KCB("e", "r")))
    allr = c.st("sylc", [fO, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), fnD], "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FCN, FD)), k],
                "A. e e. KEx A. r e. %s %s" % (D2, KCB("e", "r")))
    r2s = p.st("rspc2v", [p.st("!cong", [], "( e = X -> ( %s <-> %s ) )" % (KCB("e", "r"), KCB("X", "r"))), p.st("!cong", [], "( r = Z -> ( %s <-> %s ) )" % (KCB("X", "r"), KCB("X", "Z")))],
               "( ( X e. KEx /\\ Z e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, KCB("e", "r"), KCB("X", "Z")))
    b = c.st("sylc", [c.st("jca", [xK, sZ], "( X e. KEx /\\ Z e. %s )" % D2), allr, r2s], KCB("X", "Z"))
    AQ = "A. q e. %s %s" % (XQ, KBQ("q"))
    c.st("mpd", [c.st("jca", [kpx, allq], "( %s /\\ %s )" % (KPS("X", fJ), AQ)), b], KONTYP_C)
    p.done()


if __name__ == "__main__":
    gen_kfvlwd()
    gen_kontyp()
    open("k70c.msrc", "w").write("\n".join(kh.L) + "\n")
