#!/usr/bin/env python3
"""Step 4a (k20, fifth part): the extended environment has a model
( kindex ) and is scoped ( kindscp ).  Writes k20e.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import KPS, rw, up
from k13c import ral_intro, rsp_at
from k16b import HD_t, GC, GCo, Cs, Fs, Ks, Bs, Pp, Qq, Mm, As, Is, NN
from k19a import NM, PM
from kasm import tsub, tinst, apply
from k19c import KNMR_H, KNMRL_H
import k20c as K20
import k20d as K20D
from k20c import CV
del kh.L[:]

Y_ = K20.Y_
EXT = K20.EXT
KINDX_H = (("T KMod E", "E e. KScp", ("%s e. %s" % (Y_, PM), K20D.FRESH)), ((HD_t[0], GC, "R e. _om"), (K20.SHI, K20.G3, K20.SHJ), K20.CLH),
           ((K20.NMAd, K20.NMJd, K20.UNIFd), (K20.NMCG, K20.SEMS)))
KINDX = "E. t t KMod %s" % EXT


def gen_kindex():
    p = P("kindex", "An environment with a model, extended by an inductive declaration with fresh names that meets the semantic hypotheses, has a model.")
    c = Ctx(p, KINDX_H)
    tD = K20.tD_of(p, c)
    ex = apply(p, c, "kindu", K20D.KINDU_H, K20D.KINDU, {"T e. %s" % D3: tD})
    c2 = Ctx(p, (c.t, "u e. %s" % D3))
    c3 = Ctx(p, (c2.t, K20D.BODYU("u")))
    km = apply(p, c3, "kindmod", tinst(K20.KIND_H, {"U": "u"}), "u KMod %s" % EXT, {})
    e = c3.st("syl", [km, p.st("spcev", [p.st("vex", [], "u e. _V"), p.st("!cong", [], "( t = u -> ( t KMod %s <-> u KMod %s ) )" % (EXT, EXT))], "( u KMod %s -> %s )" % (EXT, KINDX))], KINDX)
    r = p.st("rexlimdva", [p.st("ex", [e], "( %s -> ( %s -> %s ) )" % (c2.H, K20D.BODYU("u"), KINDX))], "( %s -> ( %s -> %s ) )" % (c.H, K20D.KINDU, KINDX))
    c.st("mpd", [ex, r], KINDX)
    p.done()



CV1, Z1, Z0 = K20D.CV1, K20D.Z1, K20D.Z0
Z3 = "( _om X. { %s } )" % Z1


def gen_kz3():
    p = P("kz3", "The assignment giving every constant the empty family.")
    a = p.st("fconst6", [p.st("lw0", [], "(/) e. LW")], "%s : %s --> LW" % (Z1, D1))
    eg = p.st("elmap", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D1)], "( %s e. %s <-> %s : %s --> LW )" % (Z1, CV1, Z1, D1))
    z1 = p.st("mpbir", [a, eg], "%s e. %s" % (Z1, CV1))
    b = p.st("fconst6", [z1], "%s : _om --> %s" % (Z3, CV1))
    eg2 = p.st("elmap", [p.st("ovex", [], "%s e. _V" % CV1), p.st("omex", [], "_om e. _V")], "( %s e. %s <-> %s : _om --> %s )" % (Z3, D3, Z3, CV1))
    p.st("mpbir", [b, eg2], "%s e. %s" % (Z3, D3))
    p.done()


XI1, XI2, RLj = K20.XI1, K20.XI2, K20.RLj
KRT = "( KRt ` D )"
A1 = "( ( 1st ` E ) u. %s )" % XI1
B1 = "( ( 2nd ` E ) u. %s )" % XI2
DM1 = "dom ( 1st ` %s )" % EXT
YP, YI, RNK, MPK = K20D.YP, K20D.YI, K20D.RNK, K20D.MPK
YPR = "( %s u. { R } )" % YP
SCN = lambda E, X: "E. h e. ~P _om ( h C_ dom ( 1st ` %s ) /\\ ( ( KNm ` %s ) ` h ) = 1o )" % (E, X)
INV1 = lambda E: "A. p e. _om A. q e. _om A. r e. KEx ( <. p , <. q , r >. >. e. ( 1st ` %s ) -> %s )" % (E, SCN(E, "r"))
G3 = lambda E, a, b, r: "( %s /\\ %s /\\ %s )" % (SCN(E, a), SCN(E, b), SCN(E, r))
INV2 = lambda E: "A. q e. _om A. a e. KEx A. b e. KEx A. r e. KEx ( <. q , <. a , <. b , r >. >. >. e. ( 2nd ` %s ) -> %s )" % (E, G3(E, "a", "b", "r"))
KSCP_H = (("E e. KScp", "%s e. %s" % (Y_, PM)), ((HD_t[0], GC, "R e. _om"), (K20.SHI, K20.SHJ)), (K20.NMAd, K20.NMCG))
NMH_ = lambda M: ("%s e. %s" % (M, PM), (NM(As, M), "A. j' e. %s %s" % (Mm, NM(Cs("j'"), M))), ("%s e. %s" % (Is, M), "A. j' e. %s %s e. %s" % (Mm, Ks("j'"), M)))


def gen_kindscp():
    p = P("kindscp", "An environment extended by an inductive declaration whose types mention only declared names, the type former and the constructors is scoped.")
    c = Ctx(p, KSCP_H)
    g = c.get
    yP, sI, sR, sA, sD = g("%s e. %s" % (Y_, PM)), g("%s e. _om" % Is), g("R e. _om"), g("%s e. KEx" % As), g("D e. _V")
    G2 = lambda j: "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (Ks(j), KPS(Cs(j), "( %s +o %s )" % (Pp, Fs(j))), Qq, Bs(j))
    kom = ral_intro(p, c, "j", CV, Mm, lambda j: "%s e. _om" % Ks(j),
                    lambda c2: c2.st("simp1d", [c2.st("simprd", [rsp_at(p, c2, "j'", CV, Mm, GCo, c2.get(GC), c2.get("%s e. %s" % (CV, Mm)))], G2(CV))], "%s e. _om" % Ks(CV)))
    yo = c.st("syl", [yP, p.st("elpwi", [], "( %s e. %s -> %s C_ _om )" % (Y_, PM, Y_))], "%s C_ _om" % Y_)
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    z3 = c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))
    dy = K20D.yp_basic(p, c, kom, sI, yo)
    dn = K20D.yp_names(p, c, dy, sA, yP, z0, rsub={"M": YP, "S": Z0, "T": Z3}, extra={"%s e. %s" % (Z3, D3): z3})
    # the names with the recursor's
    rs = c.st("syl", [sR, p.st("snssi", [], "( R e. _om -> { R } C_ _om )")], "{ R } C_ _om")
    yrs = c.st("sylib", [c.st("jca", [dy["ypsub"], rs], "( %s C_ _om /\\ { R } C_ _om )" % YP), p.st("unss", [], "( ( %s C_ _om /\\ { R } C_ _om ) <-> %s C_ _om )" % (YP, YPR))], "%s C_ _om" % YPR)
    ep = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("elpw2g", [], "( _om e. _V -> ( %s e. ~P _om <-> %s C_ _om ) )" % (YPR, YPR))], "( %s e. ~P _om <-> %s C_ _om )" % (YPR, YPR))
    yrP = c.st("mpbird", [yrs, c.st("a1i", [ep], "( %s e. ~P _om <-> %s C_ _om )" % (YPR, YPR))], "%s e. %s" % (YPR, PM))
    ypr = c.st("a1i", [p.st("ssun1", [], "%s C_ %s" % (YP, YPR))], "%s C_ %s" % (YP, YPR))
    rr = c.st("syl", [c.st("elexd", [sR], "R e. _V"), p.st("snidg", [], "( R e. _V -> R e. { R } )")], "R e. { R }")
    rYR = c.st("syl", [rr, p.st("elun2", [], "( R e. { R } -> R e. %s )" % YPR)], "R e. %s" % YPR)
    iYR = c.st("syl", [dy["iyp"], p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (Is, YP, Is, YPR))], "%s e. %s" % (Is, YPR))
    KYA = "A. j' e. %s %s e. %s" % (Mm, Ks("j'"), YP)

    def pkr(c2):
        k1 = rsp_at(p, c2, "j'", CV, Mm, lambda j: "%s e. %s" % (Ks(j), YP), up(p, dy["kyp"], KYA, [c.H, c2.H]), c2.get("%s e. %s" % (CV, Mm)))
        return c2.st("syl", [k1, p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (Ks(CV), YP, Ks(CV), YPR))], "%s e. %s" % (Ks(CV), YPR))
    kYR = ral_intro(p, c, "j'", CV, Mm, lambda j: "%s e. %s" % (Ks(j), YPR), pkr)
    ss = lambda X, Xl, nl: K20D.knmss_at(p, c, X, Xl, dy["ypP"], yrP, ypr, nl, Y=YP, M=YPR)
    nAR = ss(As, sA, dn["nmA"])
    NCA = "A. j' e. %s %s" % (Mm, NM(Cs("j'"), YP))

    def pcr(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        mM = c2.get("%s e. %s" % (CV, Mm))
        gcj = rsp_at(p, c2, "j'", CV, Mm, GCo, c2.get(GC), mM)
        cK = c2.st("simpld", [c2.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(CV), Fs(CV)))], "%s e. KEx" % Cs(CV))
        n1 = rsp_at(p, c2, "j'", CV, Mm, lambda j: NM(Cs(j), YP), L(dn["nmC"], NCA), mM)
        return K20D.knmss_at(p, c2, Cs(CV), cK, L(dy["ypP"], "%s e. %s" % (YP, PM)), L(yrP, "%s e. %s" % (YPR, PM)), L(ypr, "%s C_ %s" % (YP, YPR)), n1, Y=YP, M=YPR)
    nCR = ral_intro(p, c, "j'", CV, Mm, lambda j: NM(Cs(j), YPR), pcr)
    rk3 = apply(p, c, "krtkps", tinst(HD_t, {"S": Z0, "T": Z3}), K20D.RTK3, {"%s e. %s" % (Z0, D1): z0, "%s e. %s" % (Z3, D3): z3})
    rtK = c.st("simp1d", [rk3], "%s e. KEx" % KRT)
    nRR = ss(KRT, rtK, dn["nmR"])
    # the names are declared in the extended environment
    x1V = p.st("unex", [p.st("prex", [], "{ <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. } e. _V" % (Is, As, KRT)),
                        p.st("rnex", [p.st("mptex", [p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % Mm)], "%s e. _V" % XI1.split("ran ", 1)[1][:-2])], "%s e. _V" % ("ran " + XI1.split("ran ", 1)[1][:-2]))],
                 "%s e. _V" % XI1)
    x2V = p.st("rnex", [p.st("mptex", [p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % Mm)], "%s e. _V" % XI2[4:])], "%s e. _V" % XI2)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1)
    o1 = p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXT, A1))
    o2 = p.st("op2nd", [a1V, b1V], "( 2nd ` %s ) = %s" % (EXT, B1))

    def in_dom(c_, n, nVl, rest, ent_in_x1):
        """( H -> n e. DM1 ) from ( H -> <. n , rest >. e. XI1 )"""
        ent = "<. %s , %s >." % (n, rest)
        a = c_.st("syl", [ent_in_x1, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, XI1, ent, A1))], "%s e. %s" % (ent, A1))
        b = c_.st("eleqtrrd", [a, c_.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXT, A1))], "%s e. ( 1st ` %s )" % (ent, EXT))
        im = c_.st("opeldmd", [nVl, c_.st("a1i", [p.st("opex", [], "%s e. _V" % rest)], "%s e. _V" % rest)], "( %s e. ( 1st ` %s ) -> %s e. %s )" % (ent, EXT, n, DM1))
        return c_.st("mpd", [b, im], "%s e. %s" % (n, DM1))
    PR = "{ <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. }" % (Is, As, KRT)
    RN1 = "ran ( j e. %s |-> <. %s , <. L , %s >. >. )" % (Mm, Ks("j"), Cs("j"))
    assert XI1 == "( %s u. %s )" % (PR, RN1)
    E1, E2 = "<. %s , <. L , %s >. >." % (Is, As), "<. R , <. M , %s >. >." % KRT
    p1 = c.st("a1i", [p.st("ax-mp", [p.st("prid1", [p.st("opex", [], "%s e. _V" % E1)], "%s e. %s" % (E1, PR)),
                                    p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (E1, PR, E1, XI1))], "%s e. %s" % (E1, XI1))], "%s e. %s" % (E1, XI1))
    p2 = c.st("a1i", [p.st("ax-mp", [p.st("prid2", [p.st("opex", [], "%s e. _V" % E2)], "%s e. %s" % (E2, PR)),
                                    p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (E2, PR, E2, XI1))], "%s e. %s" % (E2, XI1))], "%s e. %s" % (E2, XI1))
    iD = in_dom(c, Is, c.st("a1i", [p.st("fvex", [], "%s e. _V" % Is)], "%s e. _V" % Is), "<. L , %s >." % As, p1)
    rD = in_dom(c, "R", c.st("elexd", [sR], "R e. _V"), "<. M , %s >." % KRT, p2)
    EJ = lambda j: "<. %s , <. L , %s >. >." % (Ks(j), Cs(j))

    def pkd(c2):
        mM = c2.get("%s e. %s" % (CV, Mm))
        ent = EJ(CV)
        er = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ent), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (RN1[4:], RN1[4:]))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ent, ent, RN1, Mm, ent, EJ("j")))],
                   "( %s e. %s <-> E. j e. %s %s = %s )" % (ent, RN1, Mm, ent, EJ("j")))
        ex = c2.st("sylancl", [mM, p.st("eqid", [], "%s = %s" % (ent, ent)), p.st("rspcev", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ent, EJ("j"), ent, ent))], "( ( %s e. %s /\\ %s = %s ) -> E. j e. %s %s = %s )" % (CV, Mm, ent, ent, Mm, ent, EJ("j")))],
                   "E. j e. %s %s = %s" % (Mm, ent, EJ("j")))
        rn = c2.st("mpbird", [ex, c2.st("a1i", [er], "( %s e. %s <-> E. j e. %s %s = %s )" % (ent, RN1, Mm, ent, EJ("j")))], "%s e. %s" % (ent, RN1))
        x1 = c2.st("syl", [rn, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, RN1, ent, XI1))], "%s e. %s" % (ent, XI1))
        return in_dom(c2, Ks(CV), c2.st("a1i", [p.st("fvex", [], "%s e. _V" % Ks(CV))], "%s e. _V" % Ks(CV)), "<. L , %s >." % Cs(CV), x1)
    kD = ral_intro(p, c, "r'", CV, Mm, lambda r: "%s e. %s" % (Ks(r), DM1), pkd)
    e1E = p.st("sseqtrri", [p.st("ssun1", [], "( 1st ` E ) C_ %s" % A1), o1], "( 1st ` E ) C_ ( 1st ` %s )" % EXT)
    dmE = c.st("a1i", [p.st("ax-mp", [e1E, p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> %s C_ %s )" % (EXT, Y_, DM1))], "%s C_ %s" % (Y_, DM1))], "%s C_ %s" % (Y_, DM1))
    rnD = c.st("syl", [kD, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MPK, MPK))], "( A. r' e. %s %s e. %s -> %s C_ %s )" % (Mm, Ks("r'"), DM1, RNK, DM1))], "%s C_ %s" % (RNK, DM1))
    sI_ = c.st("syl", [iD, p.st("snssi", [], "( %s e. %s -> { %s } C_ %s )" % (Is, DM1, Is, DM1))], "{ %s } C_ %s" % (Is, DM1))
    sR_ = c.st("syl", [rD, p.st("snssi", [], "( R e. %s -> { R } C_ %s )" % (DM1, DM1))], "{ R } C_ %s" % DM1)
    us = lambda A_, B_, la, lb: c.st("sylib", [c.st("jca", [la, lb], "( %s C_ %s /\\ %s C_ %s )" % (A_, DM1, B_, DM1)), p.st("unss", [], "( ( %s C_ %s /\\ %s C_ %s ) <-> ( %s u. %s ) C_ %s )" % (A_, DM1, B_, DM1, A_, B_, DM1))],
                                     "( %s u. %s ) C_ %s" % (A_, B_, DM1))
    yiD = us(Y_, "{ %s }" % Is, dmE, sI_)
    ypD = us(YI, RNK, yiD, rnD)
    yrD = us(YP, "{ R }", ypD, sR_)

    def scn(c_, X, nml, ch):
        BOD = lambda h: "( %s C_ %s /\\ ( ( KNm ` %s ) ` %s ) = 1o )" % (h, DM1, X, h)
        return c_.st("syl2anc", [up(p, yrP, "%s e. %s" % (YPR, PM), ch), c_.st("jca", [up(p, yrD, "%s C_ %s" % (YPR, DM1), ch), nml], BOD(YPR)),
                                 p.st("rspcev", [p.st("!cong", [], "( h = %s -> ( %s <-> %s ) )" % (YPR, BOD("h"), BOD(YPR)))], "( ( %s e. %s /\\ %s ) -> %s )" % (YPR, PM, BOD(YPR), SCN(EXT, X)))], SCN(EXT, X))
    kscp = c.st("syl", [g("E e. KScp"), p.st("kscpi", [], "( E e. KScp -> ( %s /\\ %s ) )" % (INV1("E"), INV2("E")))], "( %s /\\ %s )" % (INV1("E"), INV2("E")))
    mono = lambda c_, X, lab, ch: c_.st("syl2anc", [up(p, dmE, "%s C_ %s" % (Y_, DM1), ch), lab, p.st("knmmono", [], "( ( %s C_ %s /\\ %s ) -> %s )" % (Y_, DM1, SCN("E", X), SCN(EXT, X)))], SCN(EXT, X))

    def rsp_same(c_, var, dom, body, lab, inl):
        r = c_.st("syl", [lab, p.st("rsp", [], "( A. %s e. %s %s -> ( %s e. %s -> %s ) )" % (var, dom, body, var, dom, body))], "( %s e. %s -> %s )" % (var, dom, body))
        return c_.st("mpd", [inl, r], body)
    # the constant entries
    ENT = "<. p , <. q , r >. >."
    cq = Ctx(p, (c.t, ("p e. _om", "q e. _om", "r e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. ( 1st ` %s )" % (ENT, EXT)))
    chi = [c.H, cq.H, ci.H]
    ea = ci.st("eleqtrd", [ci.get("%s e. ( 1st ` %s )" % (ENT, EXT)), ci.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXT, A1))], "%s e. %s" % (ENT, A1))
    un = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` E ) \\/ %s e. %s ) )" % (ENT, A1, ENT, ENT, XI1))], "( %s e. ( 1st ` E ) \\/ %s e. %s )" % (ENT, ENT, XI1))
    GL = SCN(EXT, "r")
    co = Ctx(p, (ci.t, "%s e. ( 1st ` E )" % ENT))
    cho = chi + [co.H]
    i1 = co.st("simpld", [up(p, kscp, "( %s /\\ %s )" % (INV1("E"), INV2("E")), cho)], INV1("E"))
    B1p = lambda x: "A. q e. _om A. r e. KEx ( <. %s , <. q , r >. >. e. ( 1st ` E ) -> %s )" % (x, SCN("E", "r"))
    i2 = rsp_same(co, "p", "_om", B1p("p"), i1, co.get("p e. _om"))
    i3 = rsp_same(co, "q", "_om", "A. r e. KEx ( %s e. ( 1st ` E ) -> %s )" % (ENT, SCN("E", "r")), i2, co.get("q e. _om"))
    i4 = rsp_same(co, "r", "KEx", "( %s e. ( 1st ` E ) -> %s )" % (ENT, SCN("E", "r")), i3, co.get("r e. KEx"))
    gO = mono(co, "r", co.st("mpd", [co.get("%s e. ( 1st ` E )" % ENT), i4], SCN("E", "r")), cho)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT, XI1)))
    chn = chi + [cn.H]
    u2 = cn.st("sylib", [cn.get("%s e. %s" % (ENT, XI1)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENT, XI1, ENT, PR, ENT, RN1))], "( %s e. %s \\/ %s e. %s )" % (ENT, PR, ENT, RN1))
    cp_ = Ctx(p, (cn.t, "%s e. %s" % (ENT, PR)))
    pr = cp_.st("sylib", [cp_.get("%s e. %s" % (ENT, PR)), p.st("elpr", [p.st("opex", [], "%s e. _V" % ENT)], "( %s e. %s <-> ( %s = %s \\/ %s = %s ) )" % (ENT, PR, ENT, E1, ENT, E2))], "( %s = %s \\/ %s = %s )" % (ENT, E1, ENT, E2))
    cases = []
    for (Ei, n, LL, y, nml) in ((E1, Is, "L", As, nAR), (E2, "R", "M", KRT, nRR)):
        ce = Ctx(p, (cp_.t, "%s = %s" % (ENT, Ei)))
        ch = chn + [cp_.H, ce.H]
        eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, Ei)), ["p", "q", "r"], [n, LL, y])
        gy = scn(ce, y, up(p, nml, NM(y, YPR), ch), ch)
        gg = K20.subst_goal(p, ce, gy, lambda r_: SCN(EXT, r_), ["r"], [y], [eqs[2]])
        cases.append(p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cp_.H, ENT, Ei, GL)))
    gP = p.st("mpjaod", [cases[0], cases[1], pr], "( %s -> %s )" % (cp_.H, GL))
    cr = Ctx(p, (cn.t, "%s e. %s" % (ENT, RN1)))
    el2 = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ENT), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (RN1[4:], RN1[4:]))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENT, ENT, RN1, Mm, ENT, EJ("j")))],
                "( %s e. %s <-> E. j e. %s %s = %s )" % (ENT, RN1, Mm, ENT, EJ("j")))
    cvx = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENT, EJ("j"), ENT, EJ(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENT, EJ("j"), CV, Mm, ENT, EJ(CV)))
    exr = cr.st("sylib", [cr.st("sylib", [cr.get("%s e. %s" % (ENT, RN1)), el2], "E. j e. %s %s = %s" % (Mm, ENT, EJ("j"))), cvx], "E. %s e. %s %s = %s" % (CV, Mm, ENT, EJ(CV)))
    cm = Ctx(p, (cr.t, "%s e. %s" % (CV, Mm)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENT, EJ(CV))))
    ch = chn + [cr.H, cm.H, ce.H]
    eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, EJ(CV))), ["p", "q", "r"], [Ks(CV), "L", Cs(CV)])
    nc = rsp_at(p, ce, "j'", CV, Mm, lambda j: NM(Cs(j), YPR), up(p, nCR, "A. j' e. %s %s" % (Mm, NM(Cs("j'"), YPR)), ch), ce.get("%s e. %s" % (CV, Mm)))
    gg = K20.subst_goal(p, ce, scn(ce, Cs(CV), nc, ch), lambda r_: SCN(EXT, r_), ["r"], [Cs(CV)], [eqs[2]])
    gR = cr.st("mpd", [exr, p.st("rexlimdva", [p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENT, EJ(CV), GL))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cr.H, CV, Mm, ENT, EJ(CV), GL))], GL)
    gN = cn.st("mpjaod", [p.st("ex", [gP], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT, PR, GL)), p.st("ex", [gR], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT, RN1, GL)), u2], GL)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 1st ` E ) -> %s ) )" % (ci.H, ENT, GL)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT, XI1, GL)), un], GL)
    inv1 = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (cq.H, ENT, EXT, GL))], "( %s -> %s )" % (c.H, INV1(EXT)))
    # the definitional equalities
    ENT2 = "<. q , <. a , <. b , r >. >. >."
    cq3 = Ctx(p, (c.t, ("q e. _om", "a e. KEx", "b e. KEx")))
    cq = Ctx(p, (cq3.t, "r e. KEx"))
    ci = Ctx(p, (cq.t, "%s e. ( 2nd ` %s )" % (ENT2, EXT)))
    chi = [c.H, cq3.H, cq.H, ci.H]
    G2L = G3(EXT, "a", "b", "r")
    eb = ci.st("eleqtrd", [ci.get("%s e. ( 2nd ` %s )" % (ENT2, EXT)), ci.st("a1i", [o2], "( 2nd ` %s ) = %s" % (EXT, B1))], "%s e. %s" % (ENT2, B1))
    un = ci.st("sylib", [eb, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` E ) \\/ %s e. %s ) )" % (ENT2, B1, ENT2, ENT2, XI2))], "( %s e. ( 2nd ` E ) \\/ %s e. %s )" % (ENT2, ENT2, XI2))
    co = Ctx(p, (ci.t, "%s e. ( 2nd ` E )" % ENT2))
    cho = chi + [co.H]
    j1 = co.st("simprd", [up(p, kscp, "( %s /\\ %s )" % (INV1("E"), INV2("E")), cho)], INV2("E"))
    IMP = "( %s e. ( 2nd ` E ) -> %s )" % (ENT2, G3("E", "a", "b", "r"))
    j2 = rsp_same(co, "q", "_om", "A. a e. KEx A. b e. KEx A. r e. KEx %s" % IMP, j1, co.get("q e. _om"))
    j3 = rsp_same(co, "a", "KEx", "A. b e. KEx A. r e. KEx %s" % IMP, j2, co.get("a e. KEx"))
    j4 = rsp_same(co, "b", "KEx", "A. r e. KEx %s" % IMP, j3, co.get("b e. KEx"))
    j5 = rsp_same(co, "r", "KEx", IMP, j4, co.get("r e. KEx"))
    o3 = co.st("mpd", [co.get("%s e. ( 2nd ` E )" % ENT2), j5], G3("E", "a", "b", "r"))
    gO = co.st("3jca", [mono(co, x, co.st(r_, [o3], SCN("E", x)), cho) for (x, r_) in (("a", "simp1d"), ("b", "simp2d"), ("r", "simp3d"))], G2L)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT2, XI2)))
    EJ2 = lambda j: "<. M , <. %s , <. ( D KRh %s ) , ( D KRy %s ) >. >. >." % (RLj(j), j, j)
    el2 = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ENT2), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (XI2[4:], XI2[4:]))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENT2, ENT2, XI2, Mm, ENT2, EJ2("j")))],
                "( %s e. %s <-> E. j e. %s %s = %s )" % (ENT2, XI2, Mm, ENT2, EJ2("j")))
    cvx = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENT2, EJ2("j"), ENT2, EJ2(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENT2, EJ2("j"), CV, Mm, ENT2, EJ2(CV)))
    exr = cn.st("sylib", [cn.st("sylib", [cn.get("%s e. %s" % (ENT2, XI2)), el2], "E. j e. %s %s = %s" % (Mm, ENT2, EJ2("j"))), cvx], "E. %s e. %s %s = %s" % (CV, Mm, ENT2, EJ2(CV)))
    cm = Ctx(p, (cn.t, "%s e. %s" % (CV, Mm)))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENT2, EJ2(CV))))
    ch = chi + [cn.H, cm.H, ce.H]
    eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT2, EJ2(CV))), ["q", "a", "b", "r"], ["M", RLj(CV), "( D KRh %s )" % CV, "( D KRy %s )" % CV])
    fct = {"%s e. %s" % (Z0, D1): up(p, z0, "%s e. %s" % (Z0, D1), ch), "%s e. %s" % (Z3, D3): up(p, z3, "%s e. %s" % (Z3, D3), ch), "%s e. %s" % (YPR, PM): up(p, yrP, "%s e. %s" % (YPR, PM), ch),
           NM(As, YPR): up(p, nAR, NM(As, YPR), ch), "A. j' e. %s %s" % (Mm, NM(Cs("j'"), YPR)): up(p, nCR, "A. j' e. %s %s" % (Mm, NM(Cs("j'"), YPR)), ch),
           "%s e. %s" % (Is, YPR): up(p, iYR, "%s e. %s" % (Is, YPR), ch), "A. j' e. %s %s e. %s" % (Mm, Ks("j'"), YPR): up(p, kYR, "A. j' e. %s %s e. %s" % (Mm, Ks("j'"), YPR), ch),
           "R e. %s" % YPR: up(p, rYR, "R e. %s" % YPR, ch)}
    sb = {"J": CV, "M": YPR, "S": Z0, "T": Z3}
    nl = apply(p, ce, "knmrl", tinst(KNMRL_H, sb), NM(RLj(CV), YPR), fct)
    nh = apply(p, ce, "knmrh", tinst(KNMR_H, sb), NM("( D KRh %s )" % CV, YPR), fct)
    ny = apply(p, ce, "knmry", tinst(KNMR_H, sb), NM("( D KRy %s )" % CV, YPR), fct)
    VALS = [RLj(CV), "( D KRh %s )" % CV, "( D KRy %s )" % CV]
    g3 = ce.st("3jca", [scn(ce, VALS[0], nl, ch), scn(ce, VALS[1], nh, ch), scn(ce, VALS[2], ny, ch)], G3(EXT, *VALS))
    gg = K20.subst_goal(p, ce, g3, lambda a_, b_, r_: G3(EXT, a_, b_, r_), ["a", "b", "r"], VALS, eqs[1:])
    gN = cn.st("mpd", [exr, p.st("rexlimdva", [p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENT2, EJ2(CV), G2L))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cn.H, CV, Mm, ENT2, EJ2(CV), G2L))], G2L)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 2nd ` E ) -> %s ) )" % (ci.H, ENT2, G2L)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT2, XI2, G2L)), un], G2L)
    BODY2 = "( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EXT, G2L)
    r1 = p.st("ralrimiva", [p.st("ex", [gI], "( %s -> %s )" % (cq.H, BODY2))], "( %s -> A. r e. KEx %s )" % (cq3.H, BODY2))
    inv2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, INV2(EXT)))
    c.st("syl2anc", [c.st("a1i", [p.st("opex", [], "%s e. _V" % EXT)], "%s e. _V" % EXT), c.st("jca", [inv1, inv2], "( %s /\\ %s )" % (INV1(EXT), INV2(EXT))),
                     p.st("kscpii", [], "( ( %s e. _V /\\ ( %s /\\ %s ) ) -> %s e. KScp )" % (EXT, INV1(EXT), INV2(EXT), EXT))], "%s e. KScp" % EXT)
    p.done()


if __name__ == "__main__":
    gen_kindex()
    gen_kz3()
    gen_kindscp()
    open("k20e.msrc", "w").write("\n".join(kh.L) + "\n")
