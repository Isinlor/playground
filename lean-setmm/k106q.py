#!/usr/bin/env python3
"""v3 (k106, seventeenth part): k79f's ` kfldtg ` and k79g's ` kfldv ` with
parameters.  A recursive field whose type is a former constant applied to
the parameters' bound variables (k106b's ` RFTb ` lifted past the motives
and minor premises) has no binders, its lifted type is that spine, an
expression, and its target is the former the constant names (kfldtgp:
` kliftba ` , ` kbasp ` , ` knpival ` , ` knapval ` ).  The value of its
variable at a rule valuation reached at ` V ` lies in the former's value
applied to the parameters' valuation ` Z ` (kfldvp: ` kxtfld ` , ` kpfsh ` ,
kfapb, the name ` ( B ` K ) ` version of k106c's ` kfapzn ` ).
Writes k106q.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from karith import Arith
from k13b import KPS, up, eq_sub, rw
from k13c import AW, rsp_at
from k16a import DM
from k24a import KXT
from k63a import D1, D2, D3
from k72a import NFM, KLO
from k41h import NF, Mm, Fs, Pp, USp
from k44b import LFJ
from kasm import tinst
from k79a import TG0, C0, LT, NY, M0
from k106a import KB
from k105b import SGs, KIv, SH, ZP
import ksmoke as SM
del kh.L[:]

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
MI = {"E": "I"}
LTI, NYI, C0I, TGI = [tinst(x, MI) for x in (LT, NY, C0, TG0)]
NB = "( B ` K )"
CST = "<. 2o , <. %s , %s >. >." % (NB, USp)
KS = "( KSb ` <. %s , I >. )" % fJ
KP = "( %s +o I )" % NFM
PRE = "( KTg ` <. D , ( 1st ` ( 2nd ` ( %s KSp " % C0I
SUF = " ) ) ) >. )"
assert TGI.startswith(PRE) and TGI.endswith(SUF)
NQI = TGI[len(PRE):-len(SUF)]
NYb = lambda n: "-. ( 1st ` ( ( KBd ` %s ) ` %s ) ) = 5o" % (LTI, n)
NQb = lambda q: "-. ( 1st ` ( %s KSp %s ) ) = 3o" % (C0I, q)
assert NYI == "|^| { n e. _om | %s }" % NYb("n")
assert NQI == "|^| { q e. _om | %s }" % NQb("q")
KFLDTGP_H = (("%s = %s" % (DM(LFJ, "I"), KB(CST, Pp, KP)), "%s e. _om" % NB), ("%s e. _om" % fJ, "I e. %s" % fJ), (om(Pp), om(NF), om(Mm)))
KFLDTGP_C = "( %s = (/) /\\ %s e. KEx /\\ %s = ( KTg ` <. D , %s >. ) )" % (NYI, LTI, TGI, NB)

AXB = lambda X: "( KAw ` <. ( ( %s ` %s ) ` S ) , <. %s , Z >. >. )" % (X, NB, Pp)
KFAPB_H = (("s e. %s" % D1, "S = %s" % SGs), ("X e. %s" % D3, "R e. %s" % D2), (ZP, ("Q e. _om", SH("R", "Q"))))
KFAPB_C = "%s = %s" % (KIv(KB(CST, Pp, "Q"), "R", "X"), AXB("X"))

M0I = tinst(M0, MI)
KS1 = "( KSb ` <. %s , suc I >. )" % fJ
NLr = "( %s +o %s )" % (NFM, fJ)
XTw = KXT("E", NLr, "s", "Z", "V")
KFLDVP_H = ((("s e. %s" % D1, "S = %s" % SGs, "V e. %s" % D3), ("E e. KEx", KPS("E", NLr), (om(NF), om(Mm), om(fJ)))),
            (("%s = %s" % (DM("E", KP), KB(CST, Pp, KP)), "w0 e. %s" % XTw, "I e. %s" % fJ), ZP))
KFLDVP_C = "( ( KI ` %s ) ` <. s , <. w0 , V >. >. ) e. ( %s i^i LW )" % (M0I, AXB("V"))


def usv(p):
    return p.st("elexi", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. _V" % USp)


def gen_kfapb():
    p = P("kfapb", "With parameters, a constant named ` ( B ` K ) ` applied to the parameters' bound variables takes, at a valuation whose shift by the start is the parameters' "
          "valuation ` Z ` , the constant's value applied to ` Z ` .")
    c = Ctx(p, KFAPB_H)
    g = c.get
    sD, xD, rD = g("s e. %s" % D1), g("X e. %s" % D3), g("R e. %s" % D2)
    pO, zD, qO, sh = g(ZP[0]), g(ZP[1]), g("Q e. _om"), g(SH("R", "Q"))
    V3 = "( s e. %s /\\ R e. %s /\\ X e. %s )" % (D1, D2, D3)
    v3 = c.st("3jca", [sD, rD, xD], V3)
    SHF = "( w e. _om |-> ( R ` ( Q +o w ) ) )"
    K2 = lambda i, r: "%s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( %s ` ( %s +o w ) ) ) >. >. )" % (KIv(KB(CST, Pp, i), r, "X"), KIv(CST, r, "X"), Pp, r, i)
    SX = "( s e. %s /\\ X e. %s )" % (D1, D3)
    ALL = "A. i e. _om A. r e. %s %s" % (D2, K2("i", "r"))
    kb = c.st("mpd", [c.st("jca", [sD, xD], SX), c.st("syl", [pO, p.st("kiba", [p.st("opex", [], "%s e. _V" % CST)], "( %s e. _om -> ( %s -> %s ) )" % (Pp, SX, ALL))], "( %s -> %s )" % (SX, ALL))], ALL)
    k2a = rsp_at(p, c, "i", "Q", "_om", lambda i: "A. r e. %s %s" % (D2, K2(i, "r")), kb, qO)
    k2 = rsp_at(p, c, "r", "R", D2, lambda r: K2("Q", r), k2a, rD)
    k3 = c.st("syl", [v3, p.st("kict", [p.st("fvex", [], "%s e. _V" % NB), usv(p)], "( %s -> %s = ( ( X ` %s ) ` %s ) )" % (V3, KIv(CST, "R", "X"), NB, SGs))],
              "%s = ( ( X ` %s ) ` %s )" % (KIv(CST, "R", "X"), NB, SGs))
    k4 = c.st("fveq2d", [c.st("eqcomd", [g("S = %s" % SGs)], "%s = S" % SGs)], "( ( X ` %s ) ` %s ) = ( ( X ` %s ) ` S )" % (NB, SGs, NB))
    XS = "( ( X ` %s ) ` S )" % NB
    k34 = c.st("eqtrd", [k3, k4], "%s = %s" % (KIv(CST, "R", "X"), XS))
    k5 = c.st("fveq2d", [c.st("opeq1d", [k34], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (KIv(CST, "R", "X"), Pp, SHF, XS, Pp, SHF))],
              "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (KIv(CST, "R", "X"), Pp, SHF, XS, Pp, SHF))
    co = Ctx(p, (c.t, "o e. %s" % Pp))
    ch = [c.H, co.H]
    oO = co.st("syl2anc", [co.get("o e. %s" % Pp), up(p, pO, ZP[0], ch), p.st("elnn", [], "( ( o e. %s /\\ %s e. _om ) -> o e. _om )" % (Pp, Pp))], "o e. _om")
    f1 = co.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( w = o -> ( R ` ( Q +o w ) ) = ( R ` ( Q +o o ) ) )"), p.st("eqid", [], "%s = %s" % (SHF, SHF)), p.st("fvex", [], "( R ` ( Q +o o ) ) e. _V")],
                                   "( o e. _om -> ( %s ` o ) = ( R ` ( Q +o o ) ) )" % SHF)], "( %s ` o ) = ( R ` ( Q +o o ) )" % SHF)
    f2 = rsp_at(p, co, "w", "o", "_om", lambda w: "( R ` ( Q +o %s ) ) = ( Z ` %s )" % (w, w), up(p, sh, SH("R", "Q"), ch), oO)
    AGo = "A. o e. %s ( %s ` o ) = ( Z ` o )" % (Pp, SHF)
    ag = p.st("ralrimiva", [co.st("eqtrd", [f1, f2], "( %s ` o ) = ( Z ` o )" % SHF)], "( %s -> %s )" % (c.H, AGo))
    shD = c.st("syl2anc", [rD, qO, p.st("kshncl", [], "( ( R e. %s /\\ Q e. _om ) -> %s e. %s )" % (D2, SHF, D2))], "%s e. %s" % (SHF, D2))
    KWb = lambda a, b: "( KAw ` <. %s , <. %s , %s >. >. )" % (a, Pp, b)
    EXT = "A. a e. _V A. b e. %s ( A. o e. %s ( b ` o ) = ( Z ` o ) -> %s = %s )" % (D2, Pp, KWb("a", "b"), KWb("a", "Z"))
    ke = c.st("mpd", [zD, c.st("syl", [pO, p.st("kawext", [], "( %s e. _om -> ( Z e. %s -> %s ) )" % (Pp, D2, EXT))], "( Z e. %s -> %s )" % (D2, EXT))], EXT)
    ke1 = rsp_at(p, c, "a", XS, "_V", lambda a: "A. b e. %s ( A. o e. %s ( b ` o ) = ( Z ` o ) -> %s = %s )" % (D2, Pp, KWb(a, "b"), KWb(a, "Z")), ke, c.st("a1i", [p.st("fvex", [], "%s e. _V" % XS)], "%s e. _V" % XS))
    ke2 = rsp_at(p, c, "b", SHF, D2, lambda b: "( A. o e. %s ( %s ` o ) = ( Z ` o ) -> %s = %s )" % (Pp, b, KWb(XS, b), KWb(XS, "Z")), ke1, shD)
    k6 = c.st("mpd", [ag, ke2], "%s = %s" % (KWb(XS, SHF), KWb(XS, "Z")))
    c.st("3eqtrd", [k2, k5, k6], KFAPB_C)
    p.done()


def gen_kfldtgp():
    p = P("kfldtgp", "v3: a recursive field whose type is a former constant applied to the parameters has no binders, its lifted type is that spine, an expression, and its target is the "
          "former the constant names.")
    c = Ctx(p, KFLDTGP_H)
    g = c.get
    ev = SM.Ev(p, None, None)
    n25, n35, n23 = ev.neq(2, 5), ev.neq(3, 5), ev.neq(2, 3)
    dmE, nO, fO, iF, pO = g(KFLDTGP_H[0][0]), g("%s e. _om" % NB), g(om(fJ)), g("I e. %s" % fJ), g(om(Pp))
    nfO, mO = g(om(NF)), g(om(Mm))
    ksg = c.st("syl2anc", [fO, iF, p.st("ksbkg", [], "( ( %s e. _om /\\ I e. %s ) -> ( %s e. _om /\\ ( I +o %s ) = %s ) )" % (fJ, fJ, KS, KS, fJ))], "( %s e. _om /\\ ( I +o %s ) = %s )" % (KS, KS, fJ))
    ksO = c.st("simpld", [ksg], om(KS))
    iO = c.st("syl2anc", [iF, fO, p.st("elnn", [], "( ( I e. %s /\\ %s e. _om ) -> I e. _om )" % (fJ, fJ))], "I e. _om")
    A = Arith(p, c, {NF: nfO, Mm: mO, "I": iO, KS: ksO})
    kpO = A.mem(KP)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    usV = usv(p)
    bV = p.st("fvex", [], "%s e. _V" % NB)
    ckV = p.st("opex", [], "%s e. _V" % CST)
    l1, L1 = eq_sub(p, c, dmE, DM(LFJ, "I"), KB(CST, Pp, KP), LTI)
    # the lift of the spine
    LH = "( ( KLift ` %s ) ` <. %s , (/) >. ) = %s" % (CST, KS, CST)
    lh = c.st("syl2anc", [ksO, z0, p.st("kliftcp", [bV, usV], "( ( %s e. _om /\\ (/) e. _om ) -> %s )" % (KS, LH))], LH)
    HY = "( %s e. _om /\\ (/) e. _om /\\ %s )" % (KS, LH)
    LB_ = lambda s2: "( (/) C_ %s -> ( ( KLift ` %s ) ` <. %s , (/) >. ) = %s )" % (s2, KB(CST, Pp, s2), KS, KB(CST, Pp, "( %s +o %s )" % (KS, s2)))
    ALL = "A. s e. _om %s" % LB_("s")
    al = c.st("mpd", [c.st("3jca", [ksO, z0, lh], HY), c.st("syl", [pO, p.st("kliftba", [ckV], "( %s e. _om -> ( %s -> %s ) )" % (Pp, HY, ALL))], "( %s -> %s )" % (HY, ALL))], ALL)
    SB0 = "( %s +o %s )" % (KS, KP)
    BKc = KB(CST, Pp, SB0)
    l2 = c.st("mpd", [c.st("a1i", [p.st("0ss", [], "(/) C_ %s" % KP)], "(/) C_ %s" % KP), rsp_at(p, c, "s", KP, "_om", LB_, al, kpO)], "%s = %s" % (L1, BKc))
    lte = c.st("eqtrd", [l1, l2], "%s = %s" % (LTI, BKc))
    sb0O = A.mem(SB0)
    cK = c.st("syl2anc", [nO, c.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO)), p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (NB, USp, KLO, CST))], "%s e. KEx" % CST)
    bkK = c.st("syl3anc", [cK, pO, sb0O, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) -> %s e. KEx )" % (CST, Pp, SB0, BKc))], "%s e. KEx" % BKc)
    ltK = c.st("eqeltrd", [lte, bkK], "%s e. KEx" % LTI)
    c0e = c.st("eqtrd", [c.st("syl", [ltK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (LTI, C0I, LTI))], "%s = %s" % (C0I, LTI)), lte], "%s = %s" % (C0I, BKc))
    # the spine: an application at each of its first P positions, the constant after P steps
    SPB = lambda s_: "( A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KSp %s ) = %s )" % (Pp, KB(CST, Pp, s_), KB(CST, Pp, s_), Pp, CST)
    SPA = "A. s e. _om %s" % SPB("s")
    spa = c.st("syl", [pO, p.st("kbasp", [ckV], "( %s e. _om -> %s )" % (Pp, SPA))], SPA)
    spb = rsp_at(p, c, "s", SB0, "_om", SPB, spa, sb0O)
    spa1 = c.st("simpld", [spb], "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Pp, BKc))
    spa2 = c.st("simprd", [spb], "( %s KSp %s ) = %s" % (BKc, Pp, CST))
    o1 = p.st("op1st", [p.st("elexi", [p.st("2on", [], "2o e. On")], "2o e. _V"), p.st("opex", [], "<. %s , %s >. e. _V" % (NB, USp))], "( 1st ` %s ) = 2o" % CST)
    # no binders
    NF5 = "-. ( 1st ` %s ) = 5o" % BKc
    cz = Ctx(p, (c.t, "%s = (/)" % Pp))
    Lz = lambda lab, st: up(p, lab, st, [c.H, cz.H])
    zb1, ZB = eq_sub(p, cz, cz.get("%s = (/)" % Pp), Pp, "(/)", BKc)
    zb2 = cz.st("syl", [Lz(sb0O, om(SB0)), p.st("kba0", [ckV], "( %s e. _om -> %s = %s )" % (SB0, ZB, CST))], "%s = %s" % (ZB, CST))
    zf = cz.st("eqtrd", [cz.st("fveq2d", [cz.st("eqtrd", [zb1, zb2], "%s = %s" % (BKc, CST))], "( 1st ` %s ) = ( 1st ` %s )" % (BKc, CST)), cz.st("a1i", [o1], "( 1st ` %s ) = 2o" % CST)], "( 1st ` %s ) = 2o" % BKc)
    g1 = cz.st("mtbird", [cz.st("a1i", [n25], "-. 2o = 5o"), cz.st("eqeq1d", [zf], "( ( 1st ` %s ) = 5o <-> 2o = 5o )" % BKc)], NF5)
    i1 = p.st("ex", [g1], "( %s -> ( %s = (/) -> %s ) )" % (c.H, Pp, NF5))
    cn = Ctx(p, (c.t, "(/) e. %s" % Pp))
    Ln = lambda lab, st: up(p, lab, st, [c.H, cn.H])
    sp0b = p.st("ksp0", [p.st("fvex", [], "%s e. _V" % BKc)], "( %s KSp (/) ) = %s" % (BKc, BKc))
    nb1 = rsp_at(p, cn, "o", "(/)", Pp, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (BKc, o), Ln(spa1, "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Pp, BKc)), cn.get("(/) e. %s" % Pp))
    nb2 = cn.st("eqtr3d", [cn.st("a1i", [p.st("fveq2i", [sp0b], "( 1st ` ( %s KSp (/) ) ) = ( 1st ` %s )" % (BKc, BKc))], "( 1st ` ( %s KSp (/) ) ) = ( 1st ` %s )" % (BKc, BKc)), nb1], "( 1st ` %s ) = 3o" % BKc)
    g2 = cn.st("mtbird", [cn.st("a1i", [n35], "-. 3o = 5o"), cn.st("eqeq1d", [nb2], "( ( 1st ` %s ) = 5o <-> 3o = 5o )" % BKc)], NF5)
    i2 = p.st("ex", [g2], "( %s -> ( (/) e. %s -> %s ) )" % (c.H, Pp, NF5))
    pOn = c.st("syl", [pO, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Pp, Pp))], "%s e. On" % Pp)
    el = c.st("syl", [pOn, p.st("on0eqel", [], "( %s e. On -> ( %s = (/) \\/ (/) e. %s ) )" % (Pp, Pp, Pp))], "( %s = (/) \\/ (/) e. %s )" % (Pp, Pp))
    nf5b = c.st("mpd", [el, c.st("jaod", [i1, i2], "( ( %s = (/) \\/ (/) e. %s ) -> %s )" % (Pp, Pp, NF5))], NF5)
    nf5c, _ = rw(p, c, nf5b, NF5, c.st("eqcomd", [c0e], "%s = %s" % (BKc, C0I)), BKc, C0I)
    assert C0I == "( ( KBd ` %s ) ` (/) )" % LTI
    ny = c.st("syl3anc", [z0, nf5c, c.st("a1i", [p.st("ral0", [], "A. k e. (/) ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o" % LTI)], "A. k e. (/) ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o" % LTI),
                          p.st("knpival", [], "( ( (/) e. _om /\\ %s /\\ A. k e. (/) ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) -> %s = (/) )" % (NYb("(/)"), LTI, NYI))], "%s = (/)" % NYI)
    # the name heading the spine
    SPP = "( %s KSp %s )" % (BKc, Pp)
    f3 = c.st("eqtrd", [c.st("fveq2d", [spa2], "( 1st ` %s ) = ( 1st ` %s )" % (SPP, CST)), c.st("a1i", [o1], "( 1st ` %s ) = 2o" % CST)], "( 1st ` %s ) = 2o" % SPP)
    nf3 = c.st("mtbird", [c.st("a1i", [n23], "-. 2o = 3o"), c.st("eqeq1d", [f3], "( ( 1st ` %s ) = 3o <-> 2o = 3o )" % SPP)], "-. ( 1st ` %s ) = 3o" % SPP)
    ce = c.st("eqcomd", [c0e], "%s = %s" % (BKc, C0I))
    nf3c, NF3C = rw(p, c, nf3, "-. ( 1st ` %s ) = 3o" % SPP, ce, BKc, C0I)
    spa1c, SPA1C = rw(p, c, spa1, "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Pp, BKc), ce, BKc, C0I)
    nq = c.st("syl3anc", [pO, nf3c, spa1c, p.st("knapval", [], "( ( %s e. _om /\\ %s /\\ %s ) -> %s = %s )" % (Pp, NF3C, SPA1C, NQI, Pp))], "%s = %s" % (NQI, Pp))
    # the target
    t1, T1 = eq_sub(p, c, nq, NQI, Pp, TGI)
    t2, T2 = eq_sub(p, c, c0e, C0I, BKc, T1)
    t3, T3 = eq_sub(p, c, spa2, SPP, CST, T2)
    assert T3 == "( KTg ` <. D , ( 1st ` ( 2nd ` %s ) ) >. )" % CST
    nm = c.st("a1i", [p.st("eqtri", [p.st("fveq2i", [p.st("op2nd", [p.st("elexi", [p.st("2on", [], "2o e. On")], "2o e. _V"), p.st("opex", [], "<. %s , %s >. e. _V" % (NB, USp))], "( 2nd ` %s ) = <. %s , %s >." % (CST, NB, USp))],
                                                  "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (CST, NB, USp)),
                                     p.st("op1st", [bV, usV], "( 1st ` <. %s , %s >. ) = %s" % (NB, USp, NB))], "( 1st ` ( 2nd ` %s ) ) = %s" % (CST, NB))], "( 1st ` ( 2nd ` %s ) ) = %s" % (CST, NB))
    t4, T4 = eq_sub(p, c, nm, "( 1st ` ( 2nd ` %s ) )" % CST, NB, T3)
    tg = c.st("eqtrd", [c.st("3eqtrd", [t1, t2, t3], "%s = %s" % (TGI, T3)), t4], "%s = %s" % (TGI, T4))
    c.st("3jca", [ny, ltK, tg], KFLDTGP_C)
    p.done()


def gen_kfldvp():
    p = P("kfldvp", "v3: the value at a rule valuation of the variable of a field whose type is a former constant applied to the parameters lies in that former's value applied to the "
          "parameters' valuation.")
    c = Ctx(p, KFLDVP_H)
    g = c.get
    sS, vD, eK, kpE, nfO, mmO, fO = g("s e. %s" % D1), g("V e. %s" % D3), g("E e. KEx"), g(KPS("E", NLr)), g(om(NF)), g(om(Mm)), g(om(fJ))
    wX, iF, b0D = g("w0 e. %s" % XTw), g("I e. %s" % fJ), g(ZP[1])
    dmE = g("%s = %s" % (DM("E", KP), KB(CST, Pp, KP)))
    A = Arith(p, c, {NF: nfO, Mm: mmO, fJ: fO})
    nlO = A.mem(NLr)
    CTX = "( s e. %s /\\ Z e. %s /\\ V e. %s )" % (D1, D2, D3)
    ctx = c.st("3jca", [sS, b0D, vD], CTX)
    EK3 = "( E e. KEx /\\ %s e. _om /\\ %s )" % (NLr, KPS("E", NLr))
    ek3 = c.st("3jca", [eK, nlO, kpE], EK3)
    SHR = "( w0 e. %s /\\ A. v e. _om ( w0 ` ( %s +o v ) ) = ( Z ` v ) )" % (D2, NLr)
    shr = c.st("syl21anc", [ctx, ek3, wX, p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ w0 e. %s ) -> %s )" % (CTX, EK3, XTw, SHR))], SHR)
    w0D = c.st("simpld", [shr], "w0 e. %s" % D2)
    WSHv = "A. v e. _om ( w0 ` ( %s +o v ) ) = ( Z ` v )" % NLr
    WSH = "A. w e. _om ( w0 ` ( %s +o w ) ) = ( Z ` w )" % NLr
    wsh = c.st("sylib", [c.st("simprd", [shr], WSHv), p.st("cbvralvw", [p.st("!cong", [], "( v = w -> ( ( w0 ` ( %s +o v ) ) = ( Z ` v ) <-> ( w0 ` ( %s +o w ) ) = ( Z ` w ) ) )" % (NLr, NLr))],
                                                          "( %s <-> %s )" % (WSHv, WSH))], WSH)
    # the variable's value
    ks = c.st("syl2anc", [fO, iF, p.st("ksbreg", [], "( ( %s e. _om /\\ I e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = I ) )" % (fJ, fJ, KS1, fJ, fJ, KS1))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = I )" % (KS1, fJ, fJ, KS1))
    ksO = c.st("syl2anc", [c.st("simpld", [ks], "%s e. %s" % (KS1, fJ)), fO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KS1, fJ, fJ, KS1))], om(KS1))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    KIw = lambda e, r: "( ( KI ` %s ) ` <. s , <. %s , V >. >. )" % (e, r)
    DV = "( (/) +o %s )" % KS1
    HB = "<. (/) , %s >." % DV
    assert M0I == "( ( KBa ` <. %s , (/) >. ) ` (/) )" % HB
    BOD = lambda i, r: "%s = %s" % (KIw("( ( KBa ` <. %s , (/) >. ) ` %s )" % (HB, i), r), AW(KIw(HB, r), "(/)", "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r, i)))
    kb = p.st("kiba", [p.st("opex", [], "%s e. _V" % HB)], "( (/) e. _om -> ( ( s e. %s /\\ V e. %s ) -> A. i e. _om A. r e. %s %s ) )" % (D1, D3, D2, BOD("i", "r")))
    kb1 = c.st("sylc", [z0, c.st("jca", [sS, vD], "( s e. %s /\\ V e. %s )" % (D1, D3)), kb], "A. i e. _om A. r e. %s %s" % (D2, BOD("i", "r")))
    kb2 = rsp_at(p, c, "r", "w0", D2, lambda r: BOD("(/)", r), rsp_at(p, c, "i", "(/)", "_om", lambda i: "A. r e. %s %s" % (D2, BOD(i, "r")), kb1, z0), w0D)
    W0s = "( w e. _om |-> ( w0 ` ( (/) +o w ) ) )"
    w0s = c.st("syl2anc", [w0D, z0, p.st("kshncl", [], "( ( w0 e. %s /\\ (/) e. _om ) -> %s e. %s )" % (D2, W0s, D2))], "%s e. %s" % (W0s, D2))
    a0 = c.st("syl2anc", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KIw(HB, "w0"))], "%s e. _V" % KIw(HB, "w0")), w0s, p.st("kaw0", [], "( ( %s e. _V /\\ %s e. %s ) -> %s = %s )" % (KIw(HB, "w0"), W0s, D2, AW(KIw(HB, "w0"), "(/)", W0s), KIw(HB, "w0")))],
              "%s = %s" % (AW(KIw(HB, "w0"), "(/)", W0s), KIw(HB, "w0")))
    bt = c.st("syl", [c.st("3jca", [sS, w0D, vD], "( s e. %s /\\ w0 e. %s /\\ V e. %s )" % (D1, D2, D3)), p.st("kibt", [p.st("ovex", [], "%s e. _V" % DV)], "( ( s e. %s /\\ w0 e. %s /\\ V e. %s ) -> %s = ( w0 ` %s ) )" % (D1, D2, D3, KIw(HB, "w0"), DV))],
              "%s = ( w0 ` %s )" % (KIw(HB, "w0"), DV))
    dv = c.st("fveq2d", [c.st("syl", [ksO, p.st("nna0r", [], "( %s e. _om -> %s = %s )" % (KS1, DV, KS1))], "%s = %s" % (DV, KS1))], "( w0 ` %s ) = ( w0 ` %s )" % (DV, KS1))
    val = c.st("eqtrd", [c.st("3eqtrd", [kb2, a0, bt], "%s = ( w0 ` %s )" % (KIw(M0I, "w0"), DV)), dv], "%s = ( w0 ` %s )" % (KIw(M0I, "w0"), KS1))
    # the field's binder
    iO = c.st("syl2anc", [iF, fO, p.st("elnn", [], "( ( I e. %s /\\ %s e. _om ) -> I e. _om )" % (fJ, fJ))], "I e. _om")
    A2 = Arith(p, c, {NF: nfO, Mm: mmO, "I": iO, KS1: ksO})
    kpN = c.st("mpbid", [iF, c.st("syl3anc", [iO, fO, A.mem(NFM), p.st("nnaord", [], "( ( I e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( I e. %s <-> %s e. %s ) )" % (fJ, NFM, fJ, KP, NLr))],
                                    "( I e. %s <-> %s e. %s )" % (fJ, KP, NLr))], "%s e. %s" % (KP, NLr))
    PFX = "( v e. _om |-> ( w0 ` ( ( KSb ` <. %s , %s >. ) +o v ) ) )" % (NLr, KP)
    KFH = "( ( %s /\\ %s /\\ ( w0 e. %s /\\ %s e. %s ) ) -> ( w0 ` ( KSb ` <. %s , suc %s >. ) ) e. ( ( KI ` %s ) ` <. s , <. %s , V >. >. ) )" % (CTX, EK3, XTw, KP, NLr, NLr, KP, DM("E", KP), PFX)
    kf = c.st("syl3anc", [ctx, ek3, c.st("jca", [wX, kpN], "( w0 e. %s /\\ %s e. %s )" % (XTw, KP, NLr)), p.st("kxtfld", [], KFH)],
              "( w0 ` ( KSb ` <. %s , suc %s >. ) ) e. ( ( KI ` %s ) ` <. s , <. %s , V >. >. )" % (NLr, KP, DM("E", KP), PFX))
    inv = c.st("syl2anc", [fO, iF, p.st("ksbinvg", [], "( ( %s e. _om /\\ I e. %s ) -> ( suc I +o %s ) = %s )" % (fJ, fJ, KS1, fJ))], "( suc I +o %s ) = %s" % (KS1, fJ))
    SK = "( suc %s +o %s )" % (KP, KS1)
    n1 = c.st("oveq2d", [c.st("eqcomd", [inv], "%s = ( suc I +o %s )" % (fJ, KS1))], "%s = ( %s +o ( suc I +o %s ) )" % (NLr, NFM, KS1))
    n2 = c.st("eqtrd", [n1, A2.eq("( %s +o ( suc I +o %s ) )" % (NFM, KS1), SK)], "%s = %s" % (NLr, SK))
    m1, M1 = eq_sub(p, c, n2, NLr, SK, "( KSb ` <. %s , suc %s >. )" % (NLr, KP))
    m2 = c.st("syl2anc", [A2.mem("suc %s" % KP), ksO, p.st("ksbadd", [], "( ( suc %s e. _om /\\ %s e. _om ) -> %s = %s )" % (KP, KS1, M1, KS1))], "%s = %s" % (M1, KS1))
    pos = c.st("eqtrd", [m1, m2], "( KSb ` <. %s , suc %s >. ) = %s" % (NLr, KP, KS1))
    kf2, KF2 = eq_sub(p, c, pos, "( KSb ` <. %s , suc %s >. )" % (NLr, KP), KS1, "( w0 ` ( KSb ` <. %s , suc %s >. ) )" % (NLr, KP))
    TY = "( ( KI ` %s ) ` <. s , <. %s , V >. >. )" % (DM("E", KP), PFX)
    t1, T1 = eq_sub(p, c, dmE, DM("E", KP), KB(CST, Pp, KP), TY)
    # the prefix at the field's binder shifts to Z ( kpfsh ) , so the spine's value is the former's value at Z ( kfapb )
    PST = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( Z ` w ) )" % (PFX, D2, PFX, KP)
    pst = c.st("syl22anc", [w0D, nlO, kpN, wsh, p.st("kpfsh", [], "( ( ( w0 e. %s /\\ %s e. _om ) /\\ ( %s e. %s /\\ %s ) ) -> %s )" % (D2, NLr, KP, NLr, WSH, PST))], PST)
    m = {"R": PFX, "X": "V", "Q": KP}
    Hk, Ck = tinst(KFAPB_H, m), tinst(KFAPB_C, m)
    assert Ck == "%s = %s" % (T1, AXB("V")), Ck[:300]
    kfa = kasm.apply(p, c, "kfapb", Hk, Ck, {"%s e. %s" % (PFX, D2): c.st("simpld", [pst], "%s e. %s" % (PFX, D2)), SH(PFX, KP): c.st("simprd", [pst], SH(PFX, KP)), om(KP): A2.mem(KP)})
    ty = c.st("eqtrd", [t1, kfa], "%s = %s" % (TY, AXB("V")))
    inT = c.st("eleqtrd", [c.st("eqeltrrd", [kf2, kf], "%s e. %s" % (KF2, TY)), ty], "%s e. %s" % (KF2, AXB("V")))
    assert KF2 == "( w0 ` %s )" % KS1
    inL = c.st("syl", [w0D, p.st("kfvlw", [], "( w0 e. %s -> %s e. LW )" % (D2, KF2))], "%s e. LW" % KF2)
    inI = c.st("elind", [inT, inL], "%s e. ( %s i^i LW )" % (KF2, AXB("V")))
    c.st("eqeltrd", [val, inI], KFLDVP_C)
    p.done()


if __name__ == "__main__":
    gen_kfapb()
    gen_kfldtgp()
    gen_kfldvp()
    open("k106q.msrc", "w").write("\n".join(kh.L) + "\n")
