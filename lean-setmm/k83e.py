#!/usr/bin/env python3
"""Step 4d (k83, fifth part): khci, the first part of a minor premise's
constructor fact ` HC ` (v1): at a valuation ` e ` of the minor premise
` ( W ` J ) ` of constructor ` J ` at Step 4c's model ` U ` , the fields'
values ` FV ( e ) ` , rebased onto ` R0 ` , are a valuation of the
constructor's fields ( ` kxtsplit ` , ` kxtrl ` with the fields lifted over
the motives and the earlier minor premises and not lifted ( ` kliftz ` ),
` kxtinsl ` for the shifted levels), so the constructor's value applied to
them is the body ` FCx ` there ( ` kawext ` , ` kcuapp ` ), a coherent tree of
the owner, which is the owner's value at ` U ` ( ` kmvcbfc ` , ` kcodom ` ,
` kaxu ` ).  Writes k83e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, FD, KPS, up, rw, eq_sub
from k13c import ral_intro, rsp_at, AW
from k15b import R0
from k16a import DM, LIFT, INSL
from k15d import KIg
from k40a import MVC as VCB, MVCbody as VCBbody
from k41h import NF, Mm, Ie, Ks, Os
from k16c import xtsh_l, XTl
import k78c
from k42d import PRs
from k44b import USp
from k44m import grp
from k64b import RB
from k66b import WTt, COt
from k79g import SGs
from k40d import WTH
import k43g
from k43g import KVCB_H, FCx, FC, IFz, IFh, XTC, OJ, CJ, fJ, Pp, Qq, owner_facts
from k42m import Bj
import k70a
import k80f
from k83d import KLIFTZ_H, KLIFTZ_C
del kh.L[:]

om = lambda x: "%s e. _om" % x
PF = "( %s +o %s )" % (Pp, fJ)
HH = "( %s +o G )" % fJ
WJ = "( W ` J )"
CPJ = INSL(CJ, USp)
KK = "( %s +o J )" % NF
XTW = lambda a: "( ( KXt ` %s ) ` <. %s , <. s , <. %s , U >. >. >. )" % (WJ, HH, a)
XTF = lambda e_, n, lv, r: "( ( KXt ` %s ) ` <. %s , <. %s , <. %s , U >. >. >. )" % (e_, n, lv, r)
FV = lambda e: "( w e. _om |-> ( %s ` ( ( KSb ` <. %s , %s >. ) +o w ) ) )" % (e, HH, fJ)
FVp = lambda e: "( p1 e. _om |-> ( %s ` ( ( KSb ` <. %s , %s >. ) +o p1 ) ) )" % (e, HH, fJ)
RBF = lambda e: RB(FVp(e), fJ, R0)
KUS = "( ( U ` %s ) ` S )" % Ks("J")
AXO = "( ( ( U ` %s ) ` S ) i^i LW )" % Ie(OJ)
HCIb = lambda e: "( %s e. %s /\\ %s = ( %s ` %s ) /\\ ( %s ` %s ) e. %s )" % (RBF(e), XTC, AW(KUS, fJ, FV(e)), FCx, RBF(e), FCx, RBF(e), AXO)
KHCI_C = "A. a e. %s A. e e. %s %s" % (D2, XTW("a"), HCIb("e"))
DMA = "A. k e. %s %s = %s" % (fJ, DM(WJ, "k"), DM(LIFT(CPJ, KK, "(/)"), "k"))
CLS = "A. c e. %s ( %s e. KEx /\\ ( ( KCl ` %s ) ` c ) = 1o )" % (fJ, DM(CPJ, "c"), DM(CPJ, "c"))
VNP = "%s = (/)" % Pp
VNIo = "%s = (/)" % Qq
UK = "( U ` %s ) = %s" % (Ks("J"), VCB("D", "J", "T", "U"))
EXTRA_I = (("s e. %s" % D1, "S = %s" % SGs, om(NF)), (VNP, VNIo, "-. %s" % PRs), (UK, ("%s e. KEx" % WJ, KPS(WJ, HH), "( ( KBd ` %s ) ` %s ) e. KEx" % (WJ, fJ)), (om("G"), DMA, CLS)))
KHCI_H = (KVCB_H, EXTRA_I)
_L46 = leaves(__import__("k80e").KRMH_H)
assert DMA == _L46[46] and CLS == _L46[26]


def gen_khci():
    p = P("khci", "v1: at a valuation of a minor premise's binders at Step 4c's model, the fields' values rebased are a valuation of the constructor's fields, and the constructor's value applied to them is its body there, a value of its owner.")
    c = Ctx(p, KHCI_H)
    g = c.get
    used = set(c.H.split()) | set(KHCI_C.split())
    AV = [v for v in ("d1", "f1", "g1", "q0", "r1") if v not in used][0]
    EV = [v for v in ("e0", "e1", "s1") if v not in used][0]
    OV = [v for v in ("m0", "t0", "k0", "l0") if v not in used][0]
    sS, sT, sU, sD, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("J e. %s" % Mm)
    ss, nfO, gO = g("s e. %s" % D1), g(om(NF)), g(om("G"))
    of = owner_facts(p, c)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    mO = g(om(Mm))
    jO = c.st("syl2anc", [jM, mO, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    kO = c.st("syl2anc", [nfO, jO, p.st("nnacl", [], "( ( %s e. _om /\\ J e. _om ) -> %s e. _om )" % (NF, KK))], om(KK))
    g3 = k43g.g3_at(p, c, "J", jM, g(k43g.G3))
    fO = g3[0]
    vnp = g(VNP)
    pf = c.st("eqtrd", [c.st("oveq1d", [vnp], "%s = ( (/) +o %s )" % (PF, fJ)), c.st("syl", [fO, p.st("nna0r", [], "( %s e. _om -> ( (/) +o %s ) = %s )" % (fJ, fJ, fJ))], "( (/) +o %s ) = %s" % (fJ, fJ))], "%s = %s" % (PF, fJ))
    hO = c.st("syl2anc", [fO, gO, p.st("nnacl", [], "( ( %s e. _om /\\ G e. _om ) -> %s e. _om )" % (fJ, HH))], om(HH))
    # the constructor's type: an expression with fJ Pi binders, and its level instance
    cK = g("%s e. KEx" % CJ)
    kpc0 = g(KPS(CJ, PF))
    kpc, KPC = rw(p, c, kpc0, KPS(CJ, PF), pf, PF, fJ)
    assert KPC == KPS(CJ, fJ)
    usp = c.st("a1i", [p.st("kmexus", [], "%s e. ( ( KLv ` _om ) ^m _om )" % USp)], "%s e. ( ( KLv ` _om ) ^m _om )" % USp)
    DMI = "A. k e. %s %s = %s" % (fJ, DM(CPJ, "k"), INSL(DM(CJ, "k"), USp))
    BDI = "%s = %s" % ("( ( KBd ` %s ) ` %s )" % (CPJ, fJ), INSL("( ( KBd ` %s ) ` %s )" % (CJ, fJ), USp))
    KD = "( %s e. KEx /\\ %s /\\ ( %s /\\ %s ) )" % (CPJ, KPS(CPJ, fJ), DMI, BDI)
    kd = c.st("syl2anc", [c.st("3jca", [cK, fO, kpc], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, fJ, KPS(CJ, fJ))), usp,
                          p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. ( ( KLv ` _om ) ^m _om ) ) -> %s )" % (CJ, fJ, KPS(CJ, fJ), USp, KD))], KD)
    cpK, kpp = c.st("simp1d", [kd], "%s e. KEx" % CPJ), c.st("simp2d", [kd], KPS(CPJ, fJ))
    # lifting the level instance by zero
    kz = kasm.apply(p, c, "kliftz", tinst(KLIFTZ_H, {"A": CPJ, "K": "(/)"}), tinst(KLIFTZ_C, {"A": CPJ, "K": "(/)"}),
                    {"%s e. KEx" % CPJ: cpK, "(/) e. _om": c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")})
    L0 = LIFT(CPJ, "(/)", "(/)")
    DME = "A. k e. %s %s = %s" % (fJ, DM(CPJ, "k"), DM(L0, "k"))
    DME0 = "A. k e. %s %s = %s" % (fJ, DM(CPJ, "k"), DM(CPJ, "k"))
    dme0 = c.st("a1i", [p.st("rgenw", [p.st("eqid", [], "%s = %s" % (DM(CPJ, "k"), DM(CPJ, "k")))], DME0)], DME0)
    bi = c.st("syl", [kz, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (L0, CPJ, DME, DME0))], "( %s <-> %s )" % (DME, DME0))
    dme = c.st("mpbird", [dme0, bi], DME)
    # the constructor's value at S
    jV, tV, uV = c.st("elexd", [jM], "J e. _V"), c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sU], "U e. _V")
    VC, VCb = VCB("D", "J", "T", "U"), VCBbody("D", "J", "T", "U")
    vcb = c.st("syl2anc", [c.st("jca", [sD, jV], "( D e. _V /\\ J e. _V )"), c.st("jca", [tV, uV], "( T e. _V /\\ U e. _V )"),
                           p.st("kmvcval", [], "( ( ( D e. _V /\\ J e. _V ) /\\ ( T e. _V /\\ U e. _V ) ) -> %s = %s )" % (VC, VCb))], "%s = %s" % (VC, VCb))
    CUU = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (CJ, PF, FC, R0)
    CUx = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (CJ, PF, FCx, R0)
    body_s = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , U >. >. >. >. )" % (CJ, PF, k43g.FCb("D", "J", "s", "T"), R0)
    assert VCb == "( s e. %s |-> %s )" % (D1, body_s)
    # the value's bound variable renamed, away from the level valuation s
    body_s1 = tsub(body_s, {"s": "s1"})
    VCb1 = "( s1 e. %s |-> %s )" % (D1, body_s1)
    assert body_s.split().count("s") >= 1 and "s1" not in body_s.split()
    cb1 = p.st("cbvmptv", [p.st("!cong", [], "( s = s1 -> %s = %s )" % (body_s, body_s1))], "%s = %s" % (VCb, VCb1))
    v1 = c.st("fveq1d", [c.st("eqtrd", [vcb, c.st("a1i", [cb1], "%s = %s" % (VCb, VCb1))], "%s = %s" % (VC, VCb1))], "( %s ` S ) = ( %s ` S )" % (VC, VCb1))
    v2 = c.st("syl", [sS, p.st("fvmpt", [p.st("!cong", [], "( s1 = S -> %s = %s )" % (body_s1, CUU)), p.st("eqid", [], "%s = %s" % (VCb1, VCb1)), p.st("fvex", [], "%s e. _V" % CUU)],
                                         "( S e. %s -> ( %s ` S ) = %s )" % (D1, VCb1, CUU))], "( %s ` S ) = %s" % (VCb1, CUU))
    fcx = p.st("cbvmptv", [p.st("!cong", [], "( z = h -> %s = %s )" % (IFz, IFh))], "%s = %s" % (FC, FCx))
    v3 = c.st("a1i", [p.st("ax-mp", [fcx, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FC, FCx, CUU, CUx))], "%s = %s" % (CUU, CUx))], "%s = %s" % (CUU, CUx))
    vS = c.st("eqtrd", [c.st("eqtrd", [v1, v2], "( %s ` S ) = %s" % (VC, CUU)), v3], "( %s ` S ) = %s" % (VC, CUx))
    kus = c.st("eqtrd", [c.st("fveq1d", [g(UK)], "%s = ( %s ` S )" % (KUS, VC)), vS], "%s = %s" % (KUS, CUx))
    fcD0 = kasm.apply(p, c, "kmfcbfd", k43g.KFCB_H, "%s e. %s" % (FC, FD), {})
    fcD = c.st("eqeltrrd", [c.st("a1i", [fcx], "%s = %s" % (FC, FCx)), fcD0], "%s e. %s" % (FCx, FD))
    # the level valuation of the instance is S
    SJ = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp
    SGb = SGs[len("( n e. _om |-> "):-2]
    sj = p.st("cbvmptv", [p.st("!cong", [], "( n = j -> %s = %s )" % (SGb, tinst(SGb, {"n": "j"})))], "%s = %s" % (SGs, SJ))
    ssj = c.st("eqtrd", [g("S = %s" % SGs), c.st("a1i", [sj], "%s = %s" % (SGs, SJ))], "S = %s" % SJ)
    XI = "%s = %s" % (XTF(CPJ, fJ, "s", R0), XTF(CJ, fJ, SJ, R0))
    xi = c.st("syl3anc", [c.st("3jca", [ss, r0, sU], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [cK, fO, kpc], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, fJ, KPS(CJ, fJ))), usp,
                          p.st("kxtinsl", [], "( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. ( ( KLv ` _om ) ^m _om ) ) -> %s )" % (D1, R0, D2, D3, CJ, fJ, KPS(CJ, fJ), USp, XI))], XI)
    xi2, XI2 = rw(p, c, xi, XI, c.st("eqcomd", [ssj], "%s = S" % SJ), SJ, "S")
    xtc, XTCe = eq_sub(p, c, pf, PF, fJ, XTC)
    assert XTCe == XTF(CJ, fJ, "S", R0)
    xeq = c.st("eqtr4d", [xi2, xtc], "%s = %s" % (XTF(CPJ, fJ, "s", R0), XTC))
    # owner facts for kaxu
    oN = rsp_at(p, c, "o", "J", Mm, lambda o: "%s e. %s" % (Os(o), NF), g(k43g.OWN), jM)
    MX = {"E": OJ}
    axf = {"%s e. %s" % (OJ, NF): oN, k43g.UIVo: of[k43g.UIVo], "%s e. KEx" % k43g.Aa: of["%s e. KEx" % k43g.Aa], "%s e. _om" % Qq: of["%s e. _om" % Qq]}
    ax = kasm.apply(p, c, "kaxu", tinst(k80f.KAXU_H, MX), tinst(k80f.KAXU_C, MX), axf)
    UOS = "( ( U ` %s ) ` S )" % Ie(OJ)
    REC0 = k70a.REC0
    assert tinst(k80f.KAXU_C, MX) == "%s = %s" % (UOS, REC0)
    # the owner's trees lie in LW
    CO0, WT0 = k70a.CO0, tinst(WTt, {"Z": R0})
    assert tinst(COt, {"Z": R0}) == CO0
    H1 = "( ( S e. %s /\\ T e. %s /\\ D e. _V ) /\\ %s e. %s )" % (D1, D3, R0, D2)
    cos = c.st("syl", [c.st("jca", [c.st("3jca", [sS, sT, sD], "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)), r0], H1), p.st("kmcoss", [], "( %s -> %s C_ %s )" % (H1, CO0, WT0))], "%s C_ %s" % (CO0, WT0))
    wtl = kasm.apply(p, c, "kmwtlw", tinst(WTH, {"Z": R0}), "%s e. LW" % WT0, {"%s e. %s" % (R0, D2): r0})
    mv = kasm.apply(p, c, "kmvcbfc", KVCB_H, k70a.KMVCBFC_C, {})
    assert k70a.KMVCBFC_C == "A. q e. %s ( %s ` q ) e. %s" % (XTC, FCx, KIg(Bj, "q", "U"))
    # the constructor's body, its LamL binder renamed apart from kcuapp's variables
    toks = FCx.split()
    li = toks.index("LamL")
    assert toks.count("LamL") == 1 and toks[li + 1] == "y" and toks[li + 2] == "e." and "y1" not in toks
    OP_, CL_ = ("(", "<.", "{"), (")", ">.", "}")

    def term_end(ts, j):
        if ts[j] not in OP_:
            return j + 1
        d = 0
        for k in range(j, len(ts)):
            d += (ts[k] in OP_) - (ts[k] in CL_)
            if d == 0:
                return k + 1
        raise ValueError("unbalanced")
    aE = term_end(toks, li + 3)
    d = 0
    bE = len(toks)
    for k in range(li, len(toks)):
        d += (toks[k] in OP_) - (toks[k] in CL_)
        if d < 0:
            bE = k
            break
    assert "y" not in toks[:li] and "y" not in toks[bE:]
    LA_, LB_ = " ".join(toks[li + 3:aE]), " ".join(toks[aE:bE])
    assert "y" not in LA_.split()
    Tm = " ".join(toks[li:bE])
    assert Tm == "LamL y e. %s %s" % (LA_, LB_)
    LB1 = tinst(LB_, {"y": "y1"})
    Tm1 = "LamL y1 e. %s %s" % (LA_, LB1)
    FCy = tinst(FCx, {"y": "y1"})
    IFy = FCy[len("( h e. %s |-> " % D2):-2]
    assert FCy == "( h e. %s |-> %s )" % (D2, IFy) and IFh.replace(Tm, Tm1) == IFy
    t1 = p.st("cbvlamlv", [p.st("!cong", [], "( y = y1 -> %s = %s )" % (LB_, LB1))], "%s = %s" % (Tm, Tm1))
    t2 = p.st("ax-mp", [t1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (Tm, Tm1, IFh, IFy))], "%s = %s" % (IFh, IFy))
    fcy = p.st("mpteq2i", [t2], "%s = %s" % (FCx, FCy))
    fcyD = c.st("eqeltrd", [c.st("a1i", [p.st("eqcomi", [fcy], "%s = %s" % (FCy, FCx))], "%s = %s" % (FCy, FCx)), fcD], "%s e. %s" % (FCy, FD))
    CUy = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (CJ, PF, FCy, R0)
    cuy, CUy2 = eq_sub(p, c, c.st("a1i", [fcy], "%s = %s" % (FCx, FCy)), FCx, FCy, CUx)
    assert CUy2 == CUy
    # kcuapp at the constructor's type
    pfO = c.st("eqeltrd", [pf, fO], om(PF))
    XT3 = lambda e_, r: "( ( KXt ` %s ) ` <. %s , <. S , <. %s , U >. >. >. )" % (e_, PF, r)
    CUer = lambda e_, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , U >. >. >. >. )" % (e_, PF, FCy, r)
    QB = lambda e_, r: "A. q e. %s %s = ( %s ` q )" % (XT3(e_, r), AW(CUer(e_, r), PF, "q"), FCy)
    RBb = lambda e_: lambda r: "( %s -> %s )" % (KPS(e_, PF), QB(e_, r))
    EBb = lambda e_: "A. r e. %s %s" % (D2, RBb(e_)("r"))
    KCA = "( %s -> ( ( ( S e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx %s ) )" % (om(PF), D1, D3, FCy, FD, EBb("e"))
    ka = c.st("sylc", [pfO, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), fcyD], "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FCy, FD)), p.st("kcuapp", [], KCA)],
              "A. e e. KEx %s" % EBb("e"))
    ka2 = rsp_at(p, c, "e", CJ, "KEx", EBb, ka, cK)
    ka3 = rsp_at(p, c, "r", R0, D2, RBb(CJ), ka2, r0)
    assert XT3(CJ, R0) == XTC and CUer(CJ, R0) == CUy
    ka4 = c.st("mpd", [kpc0, ka3], QB(CJ, R0))
    # facts used at every valuation
    wK, kpwH = g("%s e. KEx" % WJ), g(KPS(WJ, HH))
    kpw = c.st("sylc", [c.st("syl2anc", [fO, gO, p.st("nnaword1", [], "( ( %s e. _om /\\ G e. _om ) -> %s C_ %s )" % (fJ, fJ, HH))], "%s C_ %s" % (fJ, HH)), kpwH,
                        p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (fJ, HH, KPS(WJ, HH), KPS(WJ, fJ)))], KPS(WJ, fJ))
    KSBT = "( KSb ` <. %s , %s >. )" % (HH, fJ)
    ksb = c.st("syl2anc", [fO, gO, p.st("ksbadd", [], "( ( %s e. _om /\\ G e. _om ) -> %s = G )" % (fJ, KSBT))], "%s = G" % KSBT)
    p0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KXS_H = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), (("E e. KEx", "( ( KBd ` E ) ` N ) e. KEx"), ("N e. _om", "K e. _om"), KPS("E", "( N +o K )")),
             "X e. ( ( KXt ` E ) ` <. ( N +o K ) , <. S , <. R , T >. >. >. )")
    KXS_C = "( ( w e. _om |-> ( X ` ( K +o w ) ) ) e. ( ( KXt ` E ) ` <. N , <. S , <. R , T >. >. >. ) /\\ X e. ( ( KXt ` ( ( KBd ` E ) ` N ) ) ` <. K , <. S , <. ( w e. _om |-> ( X ` ( K +o w ) ) ) , T >. >. >. ) )"

    def pa(c2):
        aD = c2.get("%s e. %s" % (AV, D2))

        def pe(c3):
            ch = [c.H, c2.H, c3.H]
            L = lambda lab, st: up(p, lab, st, ch)
            aD3 = up(p, aD, "%s e. %s" % (AV, D2), [c2.H, c3.H])
            eX = c3.get("%s e. %s" % (EV, XTW(AV)))
            m = {"S": "s", "R": AV, "T": "U", "E": WJ, "N": fJ, "K": "G", "X": EV}
            sp = kasm.apply(p, c3, "kxtsplit", tinst(KXS_H, m), tinst(KXS_C, m), {"%s e. %s" % (AV, D2): aD3, om(fJ): L(fO, om(fJ)), "%s e. %s" % (EV, XTW(AV)): eX})
            SPL = "( w e. _om |-> ( %s ` ( G +o w ) ) )" % EV
            XW = "( ( KXt ` %s ) ` <. %s , <. s , <. %s , U >. >. >. )" % (WJ, fJ, AV)
            sp1 = c3.st("simpld", [sp], "%s e. %s" % (SPL, XW))
            kb = L(ksb, "%s = G" % KSBT)
            q1, FV1 = eq_sub(p, c3, kb, KSBT, "G", FVp(EV))
            assert FV1 == "( p1 e. _om |-> ( %s ` ( G +o p1 ) ) )" % EV
            cb = p.st("cbvmptv", [p.st("!cong", [], "( p1 = w -> ( %s ` ( G +o p1 ) ) = ( %s ` ( G +o w ) ) )" % (EV, EV))], "%s = %s" % (FV1, SPL))
            fvq = c3.st("eqtrd", [q1, c3.st("a1i", [cb], "%s = %s" % (FV1, SPL))], "%s = %s" % (FVp(EV), SPL))
            fvX = c3.st("eqeltrd", [fvq, sp1], "%s e. %s" % (FVp(EV), XW))
            q2, FV2 = eq_sub(p, c3, kb, KSBT, "G", FV(EV))
            assert FV2 == SPL
            fvXw = c3.st("eqeltrd", [q2, sp1], "%s e. %s" % (FV(EV), XW))
            # the fields as a valuation of the constructor's fields
            mr = {"R": AV, "Q": R0, "F": fJ, "Z": FVp(EV), "A": WJ, "C": CPJ, "K": KK, "E": CPJ, "L": "(/)"}
            HR, CR = tinst(k78c.KXTRL_H, mr), tinst(k78c.KXTRL_C, mr)
            assert DMA in kasm.leaves(HR) and CLS in kasm.leaves(HR) and DME in kasm.leaves(HR)
            fr = {"%s e. %s" % (R0, D2): L(r0, "%s e. %s" % (R0, D2)), om(fJ): L(fO, om(fJ)), "%s e. %s" % (FVp(EV), XW): fvX, "%s e. %s" % (AV, D2): aD3, KPS(WJ, fJ): L(kpw, KPS(WJ, fJ)),
                  "%s e. KEx" % CPJ: L(cpK, "%s e. KEx" % CPJ), KPS(CPJ, fJ): L(kpp, KPS(CPJ, fJ)), DME: L(dme, DME), om(KK): L(kO, om(KK)), "(/) e. _om": L(p0, "(/) e. _om")}
            rl = kasm.apply(p, c3, "kxtrl", HR, CR, fr)
            assert CR == "%s e. %s" % (RBF(EV), XTF(CPJ, fJ, "s", R0))
            rbX = c3.st("eleqtrd", [rl, L(xeq, "%s = %s" % (XTF(CPJ, fJ, "s", R0), XTC))], "%s e. %s" % (RBF(EV), XTC))
            assert XTl(CJ, PF, R0, "S", "U") == XTC and XTl(WJ, fJ, AV, "s", "U") == XW
            rbD = c3.st("simpld", [xtsh_l(p, c3, CJ, L(cK, "%s e. KEx" % CJ), PF, L(pfO, om(PF)), L(kpc0, KPS(CJ, PF)), RBF(EV), rbX, R=R0, Rl=L(r0, "%s e. %s" % (R0, D2)), s_="S", t="U")],
                        "%s e. %s" % (RBF(EV), D2))
            fvD = c3.st("simpld", [xtsh_l(p, c3, WJ, L(wK, "%s e. KEx" % WJ), fJ, L(fO, om(fJ)), L(kpw, KPS(WJ, fJ)), FV(EV), fvXw, R=AV, Rl=aD3, s_="s", t="U")],
                        "%s e. %s" % (FV(EV), D2))
            # the fields' values agree with the rebased valuation's below fJ
            fvv = p.st("cbvmptv", [p.st("!cong", [], "( p1 = w -> ( %s ` ( %s +o p1 ) ) = ( %s ` ( %s +o w ) ) )" % (EV, KSBT, EV, KSBT))], "%s = %s" % (FVp(EV), FV(EV)))
            IFU = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, FVp(EV), u, R0, u, fJ)
            assert RBF(EV) == "( u e. _om |-> %s )" % IFU("u")
            AGb = lambda o: "( %s ` %s ) = ( %s ` %s )" % (FV(EV), o, RBF(EV), o)

            def po(c4):
                ch4 = ch + [c4.H]
                oF = c4.get("%s e. %s" % (OV, fJ))
                oO = c4.st("syl2anc", [oF, up(p, fO, om(fJ), ch4), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (OV, fJ, fJ, OV))], om(OV))
                ifx = p.st("ifex", [p.st("fvex", [], "( %s ` %s ) e. _V" % (FVp(EV), OV)), p.st("fvex", [], "( %s ` ( KSb ` <. %s , %s >. ) ) e. _V" % (R0, OV, fJ))], "%s e. _V" % IFU(OV))
                fvr = c4.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( u = %s -> %s = %s )" % (OV, IFU("u"), IFU(OV))), p.st("eqid", [], "%s = %s" % (RBF(EV), RBF(EV))), ifx],
                                                     "( %s e. _om -> ( %s ` %s ) = %s )" % (OV, RBF(EV), OV, IFU(OV)))], "( %s ` %s ) = %s" % (RBF(EV), OV, IFU(OV)))
                it = c4.st("syl", [oF, p.st("iftrue", [], "( %s e. %s -> %s = ( %s ` %s ) )" % (OV, fJ, IFU(OV), FVp(EV), OV))], "%s = ( %s ` %s )" % (IFU(OV), FVp(EV), OV))
                r1 = c4.st("eqtrd", [fvr, it], "( %s ` %s ) = ( %s ` %s )" % (RBF(EV), OV, FVp(EV), OV))
                r2 = c4.st("a1i", [p.st("fveq1i", [fvv], "( %s ` %s ) = ( %s ` %s )" % (FVp(EV), OV, FV(EV), OV))], "( %s ` %s ) = ( %s ` %s )" % (FVp(EV), OV, FV(EV), OV))
                return c4.st("eqcomd", [c4.st("eqtrd", [r1, r2], "( %s ` %s ) = ( %s ` %s )" % (RBF(EV), OV, FV(EV), OV))], AGb(OV))
            ag = ral_intro(p, c3, "o", OV, fJ, AGb, po)
            # the constructor's value applied to the fields
            BA = lambda a: "A. b e. %s ( A. o e. %s ( b ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , b >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (D2, fJ, RBF(EV), a, fJ, a, fJ, RBF(EV))
            BB = lambda b: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> ( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. ) )" % (fJ, b, RBF(EV), KUS, fJ, b, KUS, fJ, RBF(EV))
            KX = "( %s -> ( %s e. %s -> A. a e. _V %s ) )" % (om(fJ), RBF(EV), D2, BA("a"))
            kx = c3.st("sylc", [L(fO, om(fJ)), rbD, p.st("kawext", [], KX)], "A. a e. _V %s" % BA("a"))
            k1 = rsp_at(p, c3, "a", KUS, "_V", BA, kx, c3.st("a1i", [p.st("fvex", [], "%s e. _V" % KUS)], "%s e. _V" % KUS))
            k2 = rsp_at(p, c3, "b", FV(EV), D2, BB, k1, fvD)
            e1 = c3.st("mpd", [ag, k2], "%s = %s" % (AW(KUS, fJ, FV(EV)), AW(KUS, fJ, RBF(EV))))
            e2, E2 = eq_sub(p, c3, L(kus, "%s = %s" % (KUS, CUx)), KUS, CUx, AW(KUS, fJ, RBF(EV)))
            e3, E3 = eq_sub(p, c3, L(cuy, "%s = %s" % (CUx, CUy)), CUx, CUy, E2)
            assert E3 == AW(CUy, fJ, RBF(EV))
            x1 = c3.st("opeq1d", [L(pf, "%s = %s" % (PF, fJ))], "<. %s , %s >. = <. %s , %s >." % (PF, RBF(EV), fJ, RBF(EV)))
            x2 = c3.st("opeq2d", [x1], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (CUy, PF, RBF(EV), CUy, fJ, RBF(EV)))
            e4 = c3.st("fveq2d", [x2], "%s = %s" % (AW(CUy, PF, RBF(EV)), E3))
            e5 = rsp_at(p, c3, "q", RBF(EV), XTC, lambda q: "%s = ( %s ` %s )" % (AW(CUy, PF, q), FCy, q), L(ka4, QB(CJ, R0)), rbX)
            e6 = c3.st("a1i", [p.st("fveq1i", [p.st("eqcomi", [fcy], "%s = %s" % (FCy, FCx))], "( %s ` %s ) = ( %s ` %s )" % (FCy, RBF(EV), FCx, RBF(EV)))], "( %s ` %s ) = ( %s ` %s )" % (FCy, RBF(EV), FCx, RBF(EV)))
            f1 = c3.st("eqtrd", [c3.st("eqtrd", [e1, e2], "%s = %s" % (AW(KUS, fJ, FV(EV)), E2)), e3], "%s = %s" % (AW(KUS, fJ, FV(EV)), E3))
            f2 = c3.st("eqtrd", [f1, c3.st("eqcomd", [e4], "%s = %s" % (E3, AW(CUy, PF, RBF(EV))))], "%s = %s" % (AW(KUS, fJ, FV(EV)), AW(CUy, PF, RBF(EV))))
            f3 = c3.st("eqtrd", [c3.st("eqtrd", [f2, e5], "%s = ( %s ` %s )" % (AW(KUS, fJ, FV(EV)), FCy, RBF(EV))), e6], "%s = ( %s ` %s )" % (AW(KUS, fJ, FV(EV)), FCx, RBF(EV)))
            # the body is a tree of the owner
            FB = "( %s ` %s )" % (FCx, RBF(EV))
            fb = rsp_at(p, c3, "q", RBF(EV), XTC, lambda q: "( %s ` %s ) e. %s" % (FCx, q, KIg(Bj, q, "U")), L(mv, k70a.KMVCBFC_C), rbX)
            mH = {"H": RBF(EV)}
            cd = kasm.apply(p, c3, "kcodom", tinst(k70a.KCODOM_H, mH), tinst(k70a.KCODOM_C, mH), {"%s e. %s" % (RBF(EV), D2): rbD})
            assert tinst(k70a.KCODOM_C, mH) == "%s = %s" % (KIg(Bj, RBF(EV), "U"), REC0)
            inR = c3.st("eleqtrd", [fb, cd], "%s e. %s" % (FB, REC0))
            inU = c3.st("eleqtrrd", [inR, L(ax, "%s = %s" % (UOS, REC0))], "%s e. %s" % (FB, UOS))
            inC = c3.st("syl", [inR, p.st("elrabi", [], "( %s e. %s -> %s e. %s )" % (FB, REC0, FB, CO0))], "%s e. %s" % (FB, CO0))
            inW = c3.st("sseldd", [L(cos, "%s C_ %s" % (CO0, WT0)), inC], "%s e. %s" % (FB, WT0))
            inL = c3.st("syl2anc", [L(wtl, "%s e. LW" % WT0), inW, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (WT0, FB, WT0, FB))], "%s e. LW" % FB)
            inA = c3.st("elind", [inU, inL], "%s e. %s" % (FB, AXO))
            return c3.st("3jca", [rbX, f3, inA], HCIb(EV))
        return ral_intro(p, c2, "e", EV, XTW(AV), HCIb, pe)
    ral_intro(p, c, "a", AV, D2, lambda a: "A. e e. %s %s" % (XTW(a), HCIb("e")), pa)
    p.done()


if __name__ == "__main__":
    gen_khci()
    open("k83e.msrc", "w").write("\n".join(kh.L) + "\n")
