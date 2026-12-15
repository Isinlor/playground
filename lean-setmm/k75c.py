#!/usr/bin/env python3
"""Step 4d (k75, third part): the facts ` krcvn2 ` needs about the minor
premise of one constructor ` J ` of a nested block in v1 ( kpcj ).  With
` kmnrz ` 's description: a field outside the auxiliary fields ` X ` has the
same domain values at the auxiliary model ` U ` and the constant values
` V ` at valuations agreeing below it (its domain is closed there and its
names lie in ` Y ` , where ` U ` and ` V ` agree; ` kiliftag ` , ` kinmo ` ;
A1); an auxiliary field's domain is its target's constant, which ` KTo `
maps from ` U ` into ` V ` ( HM1 ; A2); the induction hypothesis of the
recursive field ` A +o r ` applies the motive of its target at
` ( W ` c ) ` , ` ( P ` c ) ` , ` ( Q ` c ) ` (B1, PQ, IHR); the body applies the
owner's motive to the constructor's value at the fields (CD); the counts
(G2).  kiliftag: a lifted term closed at its cut point takes the same
value at valuations agreeing below it.  Writes k75c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from karith import Arith
from k13b import KPS, up, eq_sub, rw
from k13c import rsp_at, ral_intro
from k16a import DM, BD, LIFT
from k63a import D1, D2, D3
from k64a import KTO
from k41h import Pp, NF, Cs, Fs, Ks, Os, Qe, USp, Cp, MNRk, MOFF, SB, BA, Ie
from k72c import AX, HM1, SGs
from k73a import A1, A2, B1, G2, KPSo
from k73b import PQ, IHR, CD, HC
from k74b import REN
from k75b import KMNRZ_H, KMNRZ_C, CK, TGr, IHz, RESz, ICp, ZN2, ZN3, ZN4, RFT, RFTb
del kh.L[:]

KIg = lambda e, r, X, s="S": "( ( KI ` %s ) ` <. %s , <. %s , %s >. >. )" % (e, s, r, X)
RPv = lambda r: "( v e. _om |-> ( %s ` if ( v e. K , v , ( N +o v ) ) ) )" % r
KILIFTAG_H = (("A e. KEx", "N e. _om", "K e. _om"), ("( ( KCl ` A ) ` K ) = 1o", "A. y e. K ( R ` y ) = ( Q ` y )"), ("S e. %s" % D1, ("R e. %s" % D2, "Q e. %s" % D2), "T e. %s" % D3))
LA = LIFT("A", "N", "K")
KILIFTAG_C = "%s = %s" % (KIg(LA, "R", "T"), KIg(LA, "Q", "T"))

J = "J"
F = Fs(J)
E = MNRk(J)
HH = "( %s +o R )" % F
mJ = dict(REN, E=E, H=HH, F=F, X="X", W="W", P="P", Q="Q", O=Os(J), K=Ks(J), J="J")
PCt = tinst((G2, (A1, A2, B1), ((PQ, IHR), (CD, HC), "O e. %s" % NF)), mJ)
KIa = lambda e, r, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, r, X)
C3X = "A. c e. X A. l e. %s ( c e. l -> l e. X )" % F
CLS = "A. c e. %s ( %s e. KEx /\\ ( ( KCl ` %s ) ` c ) = 1o )" % (F, DM(Cp(J), "c"), DM(Cp(J), "c"))
NMS = "A. c e. ( %s \\ X ) ( ( KNm ` %s ) ` Y ) = 1o" % (F, DM(Cp(J), "c"))
TNM = "A. e e. R ( B ` e ) = %s" % Ie(TGr("e"))
CLX = "A. e e. R ( ( A +o e ) e. X <-> -. %s e. N )" % TGr("e")
HMR = "A. e e. R %s" % HM1(TGr("e"))
KSc = "( KSb ` <. c , %s >. )" % F
WPQ = "A. c e. ( %s \\ %s ) ( ( W ` c ) = ( A +o %s ) /\\ ( Q ` c ) = %s /\\ ( P ` c ) = ( J +o %s ) )" % (HH, F, KSc, TGr(KSc), MOFF("( Q ` c )"))
MODL = (("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), ("V e. %s" % D3, "Y e. ~P _om", "A. o e. Y ( U ` o ) = ( V ` o )"))
KPCJ_H = (tinst(KMNRZ_H, {"M": "R"}), (MODL, (("X C_ %s" % F, C3X, "A. k e. X -. k e. A"), (CLX, HMR, TNM)), (CLS, NMS)), ((WPQ, PCt[2][1][1]), "%s e. %s" % (Os(J), NF)))
KPCJ_C = tstr(PCt)


def gen_kiliftag():
    p = P("kiliftag", "A lifted term closed at its cut point takes the same value at valuations agreeing below the cut point.")
    c = Ctx(p, KILIFTAG_H)
    g = c.get
    aK, nO, kO, sD, tD = g("A e. KEx"), g("N e. _om"), g("K e. _om"), g("S e. %s" % D1), g("T e. %s" % D3)
    V3 = lambda r: "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, r, D2, D3)

    def lift(r):
        rD = g("%s e. %s" % (r, D2))
        return c.st("syl3anc", [aK, c.st("jca", [nO, kO], "( N e. _om /\\ K e. _om )"), c.st("3jca", [sD, rD, tD], V3(r)),
                                p.st("kilift", [], "( ( A e. KEx /\\ ( N e. _om /\\ K e. _om ) /\\ %s ) -> %s = %s )" % (V3(r), KIg(LA, r, "T"), KIg("A", RPv(r), "T")))],
                    "%s = %s" % (KIg(LA, r, "T"), KIg("A", RPv(r), "T")))

    def rpd(r):
        rD = g("%s e. %s" % (r, D2))
        cv = Ctx(p, (c.t, "v e. _om"))
        L = lambda lab, st: up(p, lab, st, [c.H, cv.H])
        vO = cv.get("v e. _om")
        IFv = "if ( v e. K , v , ( N +o v ) )"
        ifO = cv.st("ifcld", [vO, cv.st("syl2anc", [L(nO, "N e. _om"), vO, p.st("nnacl", [], "( ( N e. _om /\\ v e. _om ) -> ( N +o v ) e. _om )")], "( N +o v ) e. _om")], "%s e. _om" % IFv)
        rf = cv.st("syl", [L(rD, "%s e. %s" % (r, D2)), p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (r, D2, r))], "%s : _om --> LW" % r)
        val = cv.st("ffvelcdmd", [rf, ifO], "( %s ` %s ) e. LW" % (r, IFv))
        fm = c.st("fmptd", [val, p.st("eqid", [], "%s = %s" % (RPv(r), RPv(r)))], "%s : _om --> LW" % RPv(r))
        em = p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (RPv(r), D2, RPv(r)))
        em2 = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), em], "( %s e. %s <-> %s : _om --> LW )" % (RPv(r), D2, RPv(r)))
        return c.st("mpbird", [fm, c.st("a1i", [em2], "( %s e. %s <-> %s : _om --> LW )" % (RPv(r), D2, RPv(r)))], "%s e. %s" % (RPv(r), D2))

    co = Ctx(p, (c.t, "o e. K"))
    Lo = lambda lab, st: up(p, lab, st, [c.H, co.H])
    oK = co.get("o e. K")
    oO = co.st("syl2anc", [oK, Lo(kO, "K e. _om"), p.st("elnn", [], "( ( o e. K /\\ K e. _om ) -> o e. _om )")], "o e. _om")

    def ev(r):
        IFo = "if ( o e. K , o , ( N +o o ) )"
        V_ = "( %s ` %s )" % (r, IFo)
        e1 = co.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (RPv(r), RPv(r))), p.st("!cong", [], "( v = o -> ( %s ` if ( v e. K , v , ( N +o v ) ) ) = %s )" % (r, V_)), oO,
                               co.st("a1i", [p.st("fvex", [], "%s e. _V" % V_)], "%s e. _V" % V_)], "( %s ` o ) = %s" % (RPv(r), V_))
        e2 = co.st("fveq2d", [co.st("iftrued", [oK], "%s = o" % IFo)], "%s = ( %s ` o )" % (V_, r))
        return co.st("eqtrd", [e1, e2], "( %s ` o ) = ( %s ` o )" % (RPv(r), r))
    ag = rsp_at(p, co, "y", "o", "K", lambda y: "( R ` %s ) = ( Q ` %s )" % (y, y), co.get("A. y e. K ( R ` y ) = ( Q ` y )"), oK)
    ago = co.st("3eqtr4d", [ag, ev("R"), ev("Q")], "( %s ` o ) = ( %s ` o )" % (RPv("R"), RPv("Q")))
    agr = p.st("ralrimiva", [ago], "( %s -> A. o e. K ( %s ` o ) = ( %s ` o ) )" % (c.H, RPv("R"), RPv("Q")))
    CL = "( ( A e. KEx /\\ S e. %s /\\ T e. %s ) /\\ ( K e. _om /\\ %s e. %s /\\ %s e. %s ) /\\ ( ( ( KCl ` A ) ` K ) = 1o /\\ A. o e. K ( %s ` o ) = ( %s ` o ) ) )" % (D1, D3, RPv("R"), D2, RPv("Q"), D2, RPv("R"), RPv("Q"))
    cl = c.st("syl3anc", [c.st("3jca", [aK, sD, tD], "( A e. KEx /\\ S e. %s /\\ T e. %s )" % (D1, D3)), c.st("3jca", [kO, rpd("R"), rpd("Q")], "( K e. _om /\\ %s e. %s /\\ %s e. %s )" % (RPv("R"), D2, RPv("Q"), D2)),
                          c.st("jca", [g("( ( KCl ` A ) ` K ) = 1o"), agr], "( ( ( KCl ` A ) ` K ) = 1o /\\ A. o e. K ( %s ` o ) = ( %s ` o ) )" % (RPv("R"), RPv("Q"))),
                          p.st("kiclo", [], "( %s -> %s = %s )" % (CL, KIg("A", RPv("R"), "T"), KIg("A", RPv("Q"), "T")))], "%s = %s" % (KIg("A", RPv("R"), "T"), KIg("A", RPv("Q"), "T")))
    c.st("3eqtr4d", [cl, lift("R"), lift("Q")], KILIFTAG_C)
    p.done()


def gen_kpcj():
    p = P("kpcj", "v1: the facts about the minor premise of constructor ` J ` that the conversion of minor premises ( krcvn2 ) needs, from its description ( kmnrz ) and the models' agreement off the auxiliary names.")
    c = Ctx(p, KPCJ_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    for v in ("t1", "g0", "h0", "u1"):
        assert v not in c.H.split(), v
    sJ, sF, sN, aO, rO = g("J e. _om"), g(om(F)), g(om(NF)), g("A e. _om"), g("R e. _om")
    arF = g("( A +o R ) = %s" % F)
    sD, uD, vD, sS = g("s e. %s" % D1), g("U e. %s" % D3), g("V e. %s" % D3), g("S = %s" % SGs)
    KLO = "( ( KLv ` _om ) ^m _om )"
    usV = p.st("elexi", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. _V" % USp)
    exss = c.st("a1i", [p.st("kexss", [], "KEx C_ LW")], "KEx C_ LW")
    nacl = lambda cc, la, a, lb, b: cc.st("syl2anc", [la, lb, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) e. _om )" % (a, b, a, b))], "( %s +o %s ) e. _om" % (a, b))
    mR = {"M": "R"}
    ZN1R, ZN2R, ZN3R, ZN4R = [tinst(z, mR) for z in (KMNRZ_C.split(" /\\ ( ")[0][2:], ZN2, ZN3, ZN4)]
    kz = kasm.apply(p, c, "kmnrz", tinst(KMNRZ_H, mR), tinst(KMNRZ_C, mR), {})
    z1 = c.st("simp1d", [kz], ZN1R)
    z23 = c.st("simp2d", [kz], "( %s /\\ %s )" % (ZN2R, ZN3R))
    z2, z3 = c.st("simpld", [z23], ZN2R), c.st("simprd", [z23], ZN3R)
    z4 = c.st("simp3d", [kz], ZN4R)
    eK = c.st("simpld", [z1], "%s e. KEx" % E)
    kpH = c.st("simprd", [z1], KPS(E, HH))
    KPSoJ = tinst(KPSo, mJ)
    kpo = c.st("sylib", [kpH, p.st("cbvralvw", [p.st("!cong", [], "( k = o -> ( ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` o ) ) = 5o ) )" % (E, E))], "( %s <-> %s )" % (KPS(E, HH), KPSoJ))], KPSoJ)
    hO = nacl(c, sF, F, rO, "R")
    fH = c.st("syl2anc", [sF, rO, p.st("nnaword1", [], "( ( %s e. _om /\\ R e. _om ) -> %s C_ %s )" % (F, F, HH))], "%s C_ %s" % (F, HH))
    NJ = "( %s +o J )" % NF
    njO = nacl(c, sN, NF, sJ, "J")
    RFTR = tinst(RFT, mR)
    RFb = lambda e: tinst(RFTb(e), mR)

    def elnn(cc, a, al, b, bl):
        return cc.st("syl2anc", [al, bl, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (a, b, b, a))], om(a))

    def recf(cc, ch, e_, eR):
        """facts of the recursive field A +o e_ for e_ e. R"""
        L = lambda lab, st: up(p, lab, st, ch)
        rf = rsp_at(p, cc, "e", e_, "R", RFb, L(g(RFTR), RFTR), eR)
        bO = cc.st("simp1d", [rf], "( B ` %s ) e. _om" % e_)
        dce = cc.st("simp2d", [rf], "%s = %s" % (DM(Cp(J), "( A +o %s )" % e_), CK(e_)))
        r3 = cc.st("simp3d", [rf], "( %s e. %s /\\ %s = (/) )" % (TGr(e_), NF, Qe(TGr(e_))))
        tgN = cc.st("simpld", [r3], "%s e. %s" % (TGr(e_), NF))
        nm = rsp_at(p, cc, "e", e_, "R", lambda e: "( B ` %s ) = %s" % (e, Ie(TGr(e))), L(g(TNM), TNM), eR)
        return bO, dce, tgN, nm

    def fdom(cc, ch, k, kF, kO, e_, eR, keq):
        """DM ( E , k ) = CK ( e_ ) and, for X in U V , A. a e. D2 KIa ( DM ( E , k ) , a , X ) = ( ( X ` Ie ( TGr e_ ) ) ` S ) ; keq : ( A +o e_ ) = k"""
        L = lambda lab, st: up(p, lab, st, ch)
        bO, dce, tgN, nm = recf(cc, ch, e_, eR)
        dck, _ = rw(p, cc, dce, "%s = %s" % (DM(Cp(J), "( A +o %s )" % e_), CK(e_)), keq, "( A +o %s )" % e_, k)
        z2k = rsp_at(p, cc, "k", k, F, lambda kk: "%s = %s" % (DM(E, kk), LIFT(DM(Cp(J), kk), NJ, kk)), L(z2, ZN2R), kF)
        l1, LK = eq_sub(p, cc, dck, DM(Cp(J), k), CK(e_), LIFT(DM(Cp(J), k), NJ, k))
        bV = p.st("fvex", [], "( B ` %s ) e. _V" % e_)
        l2 = cc.st("syl2anc", [L(njO, om(NJ)), kO, p.st("kliftcp", [bV, usV], "( ( %s e. _om /\\ %s e. _om ) -> %s = %s )" % (NJ, k, LK, CK(e_)))], "%s = %s" % (LK, CK(e_)))
        de = cc.st("3eqtrd", [z2k, l1, l2], "%s = %s" % (DM(E, k), CK(e_)))
        IT = Ie(TGr(e_))
        assert "g0" not in cc.H.split()

        def dall(X, Xl):
            R4 = "( ( %s ` %s ) ` S )" % (X, IT)

            def pv(cq):
                Lq = lambda lab, st: up(p, lab, st, [cc.H, cq.H])
                gD = cq.get("g0 e. %s" % D2)
                V3 = "( s e. %s /\\ g0 e. %s /\\ %s e. %s )" % (D1, D2, X, D3)
                R2 = "( ( %s ` ( B ` %s ) ) ` %s )" % (X, e_, SGs)
                k1 = cq.st("syl", [cq.st("3jca", [Lq(L(sD, "s e. %s" % D1), "s e. %s" % D1), gD, Lq(Xl, "%s e. %s" % (X, D3))], V3), p.st("kict", [bV, usV], "( %s -> %s = %s )" % (V3, KIa(CK(e_), "g0", X), R2))], "%s = %s" % (KIa(CK(e_), "g0", X), R2))
                k2, R3 = eq_sub(p, cq, Lq(nm, "( B ` %s ) = %s" % (e_, IT)), "( B ` %s )" % e_, IT, R2)
                k3, R5 = eq_sub(p, cq, cq.st("eqcomd", [Lq(L(sS, "S = %s" % SGs), "S = %s" % SGs)], "%s = S" % SGs), SGs, "S", R3)
                assert R5 == R4
                k0, _ = eq_sub(p, cq, Lq(de, "%s = %s" % (DM(E, k), CK(e_))), DM(E, k), CK(e_), KIa(DM(E, k), "g0", X))
                return cq.st("eqtrd", [k0, cq.st("3eqtrd", [k1, k2, k3], "%s = %s" % (KIa(CK(e_), "g0", X), R4))], "%s = %s" % (KIa(DM(E, k), "g0", X), R4))
            return ral_intro(p, cc, "a", "g0", D2, lambda av: "%s = %s" % (KIa(DM(E, k), av, X), R4), pv)
        return de, tgN, dall("U", L(uD, "U e. %s" % D3)), dall("V", L(vD, "V e. %s" % D3)), IT

    def ihf(cc, ch):
        """for t1 e. ( HH \\ F ) : r1 = KSb <. t1 , F >. , r1 e. R , F +o r1 = t1 , the values of W P Q"""
        L = lambda lab, st: up(p, lab, st, ch)
        tH = cc.get("t1 e. ( %s \\ %s )" % (HH, F))
        t1H = cc.st("syl", [tH, p.st("eldifi", [], "( t1 e. ( %s \\ %s ) -> t1 e. %s )" % (HH, F, HH))], "t1 e. %s" % HH)
        tnF = cc.st("syl", [tH, p.st("eldifn", [], "( t1 e. ( %s \\ %s ) -> -. t1 e. %s )" % (HH, F, F))], "-. t1 e. %s" % F)
        tO = elnn(cc, "t1", t1H, HH, L(hO, om(HH)))
        r1 = "( KSb ` <. t1 , %s >. )" % F
        kg = cc.st("syl3anc", [L(sF, om(F)), tO, tnF, p.st("ksbge", [], "( ( %s e. _om /\\ t1 e. _om /\\ -. t1 e. %s ) -> ( %s e. _om /\\ ( %s +o %s ) = t1 ) )" % (F, F, r1, F, r1))], "( %s e. _om /\\ ( %s +o %s ) = t1 )" % (r1, F, r1))
        r1O = cc.st("simpld", [kg], om(r1))
        fr = cc.st("simprd", [kg], "( %s +o %s ) = t1" % (F, r1))
        r1R = cc.st("mpbird", [cc.st("eqeltrd", [fr, t1H], "( %s +o %s ) e. %s" % (F, r1, HH)), cc.st("syl3anc", [r1O, L(rO, "R e. _om"), L(sF, om(F)), p.st("nnaord", [], "( ( %s e. _om /\\ R e. _om /\\ %s e. _om ) -> ( %s e. R <-> ( %s +o %s ) e. %s ) )" % (r1, F, r1, F, r1, HH))],
                                                                              "( %s e. R <-> ( %s +o %s ) e. %s )" % (r1, F, r1, HH))], "%s e. R" % r1)
        WPQb = lambda cv: "( ( W ` %s ) = ( A +o ( KSb ` <. %s , %s >. ) ) /\\ ( Q ` %s ) = %s /\\ ( P ` %s ) = ( J +o %s ) )" % (cv, cv, F, cv, TGr("( KSb ` <. %s , %s >. )" % (cv, F)), cv, MOFF("( Q ` %s )" % cv))
        wpq = rsp_at(p, cc, "c", "t1", "( %s \\ %s )" % (HH, F), WPQb, L(g(WPQ), WPQ), tH)
        wE = cc.st("simp1d", [wpq], "( W ` t1 ) = ( A +o %s )" % r1)
        qE = cc.st("simp2d", [wpq], "( Q ` t1 ) = %s" % TGr(r1))
        pE = cc.st("simp3d", [wpq], "( P ` t1 ) = ( J +o %s )" % MOFF("( Q ` t1 )"))
        arO = nacl(cc, L(aO, "A e. _om"), "A", r1O, r1)
        arF2 = cc.st("eleqtrd", [cc.st("mpbid", [r1R, cc.st("syl3anc", [r1O, L(rO, "R e. _om"), L(aO, "A e. _om"), p.st("nnaord", [], "( ( %s e. _om /\\ R e. _om /\\ A e. _om ) -> ( %s e. R <-> ( A +o %s ) e. ( A +o R ) ) )" % (r1, r1, r1))],
                                                                         "( %s e. R <-> ( A +o %s ) e. ( A +o R ) )" % (r1, r1))], "( A +o %s ) e. ( A +o R )" % r1), L(arF, "( A +o R ) = %s" % F)], "( A +o %s ) e. %s" % (r1, F))
        return dict(tO=tO, r1=r1, r1O=r1O, fr=fr, r1R=r1R, wE=wE, qE=qE, pE=pE, arO=arO, arF=arF2, tH=tH)

    # A1
    A1J, A2J, B1J = PCt[1]
    PQJ, IHRJ = PCt[2][0]
    CDJ = PCt[2][1][0]

    def pre(s_, q):
        assert s_.startswith(q), (s_[:200], q[:200])
        return s_[len(q):]
    A1c = lambda cv: "A. a e. %s A. b e. %s ( A. y e. %s ( a ` y ) = ( b ` y ) -> %s = %s )" % (D2, D2, cv, KIa(DM(E, cv), "a", "U"), KIa(DM(E, cv), "b", "V"))
    assert A1J == "A. c e. ( %s \\ X ) %s" % (F, A1c("c"))

    def pa1(c2):
        A1a = lambda av: "A. b e. %s ( A. y e. t1 ( %s ` y ) = ( b ` y ) -> %s = %s )" % (D2, av, KIa(DM(E, "t1"), av, "U"), KIa(DM(E, "t1"), "b", "V"))

        def pg(c3):
            A1b = lambda bv: "( A. y e. t1 ( g0 ` y ) = ( %s ` y ) -> %s = %s )" % (bv, KIa(DM(E, "t1"), "g0", "U"), KIa(DM(E, "t1"), bv, "V"))

            def ph(c4):
                AG = "A. y e. t1 ( g0 ` y ) = ( h0 ` y )"
                c5 = Ctx(p, (c4.t, AG))
                ch = [c.H, c2.H, c3.H, c4.H, c5.H]
                L = lambda lab, st: up(p, lab, st, ch)
                tX = c5.get("t1 e. ( %s \\ X )" % F)
                tF = c5.st("syl", [tX, p.st("eldifi", [], "( t1 e. ( %s \\ X ) -> t1 e. %s )" % (F, F))], "t1 e. %s" % F)
                tO = elnn(c5, "t1", tF, F, L(sF, om(F)))
                X0 = DM(Cp(J), "t1")
                LX = LIFT(X0, NJ, "t1")
                z2t = rsp_at(p, c5, "k", "t1", F, lambda kk: "%s = %s" % (DM(E, kk), LIFT(DM(Cp(J), kk), NJ, kk)), L(z2, ZN2R), tF)
                cl = rsp_at(p, c5, "c", "t1", F, lambda cv: "( %s e. KEx /\\ ( ( KCl ` %s ) ` %s ) = 1o )" % (DM(Cp(J), cv), DM(Cp(J), cv), cv), L(g(CLS), CLS), tF)
                x0K = c5.st("simpld", [cl], "%s e. KEx" % X0)
                nm = rsp_at(p, c5, "c", "t1", "( %s \\ X )" % F, lambda cv: "( ( KNm ` %s ) ` Y ) = 1o" % DM(Cp(J), cv), L(g(NMS), NMS), tX)
                mag = {"A": X0, "N": NJ, "K": "t1", "R": "g0", "Q": "h0", "S": "s", "T": "U"}
                ag = kasm.apply(p, c5, "kiliftag", tinst(KILIFTAG_H, mag), tinst(KILIFTAG_C, mag),
                                {"%s e. KEx" % X0: x0K, om(NJ): L(njO, om(NJ)), "t1 e. _om": tO, "( ( KCl ` %s ) ` t1 ) = 1o" % X0: c5.st("simprd", [cl], "( ( KCl ` %s ) ` t1 ) = 1o" % X0)})
                lxK = c5.st("syl3anc", [x0K, L(njO, om(NJ)), tO, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ t1 e. _om ) -> %s e. KEx )" % (X0, NJ, LX))], "%s e. KEx" % LX)
                yP = c5.get("Y e. ~P _om")
                nml = c5.st("eqtrd", [c5.st("syl2anc", [c5.st("jca", [x0K, L(njO, om(NJ))], "( %s e. KEx /\\ %s e. _om )" % (X0, NJ)), c5.st("jca", [yP, tO], "( Y e. ~P _om /\\ t1 e. _om )"),
                                                        p.st("knmlift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( Y e. ~P _om /\\ t1 e. _om ) ) -> ( ( KNm ` %s ) ` Y ) = ( ( KNm ` %s ) ` Y ) )" % (X0, NJ, LX, X0))],
                                            "( ( KNm ` %s ) ` Y ) = ( ( KNm ` %s ) ` Y )" % (LX, X0)), nm], "( ( KNm ` %s ) ` Y ) = 1o" % LX)
                mnm = {"A": LX, "N": "Y", "S": "s", "R": "h0", "T": "U", "U": "V"}
                KINMO_H = (("A e. KEx", "N e. ~P _om", "( ( KNm ` A ) ` N ) = 1o"), ("S e. %s" % D1, "R e. %s" % D2), (("T e. %s" % D3, "U e. %s" % D3), "A. o e. N ( T ` o ) = ( U ` o )"))
                KINMO_C = "%s = %s" % (KIg("A", "R", "T"), KIg("A", "R", "U"))
                nmo = kasm.apply(p, c5, "kinmo", tinst(KINMO_H, mnm), tinst(KINMO_C, mnm), {"%s e. KEx" % LX: lxK, "( ( KNm ` %s ) ` Y ) = 1o" % LX: nml})
                e0, _ = eq_sub(p, c5, z2t, DM(E, "t1"), LX, KIa(DM(E, "t1"), "g0", "U"))
                e9, _ = eq_sub(p, c5, z2t, DM(E, "t1"), LX, KIa(DM(E, "t1"), "h0", "V"))
                r = c5.st("eqtr4d", [c5.st("3eqtrd", [e0, ag, nmo], "%s = %s" % (KIa(DM(E, "t1"), "g0", "U"), KIa(LX, "h0", "V"))), e9], "%s = %s" % (KIa(DM(E, "t1"), "g0", "U"), KIa(DM(E, "t1"), "h0", "V")))
                return p.st("ex", [r], "( %s -> %s )" % (c4.H, A1b("h0")))
            return ral_intro(p, c3, "b", "h0", D2, A1b, ph)
        return ral_intro(p, c2, "a", "g0", D2, A1a, pg)
    a1 = ral_intro(p, c, "c", "t1", "( %s \\ X )" % F, A1c, pa1)

    # A2
    DA = lambda k, X, av: "A. a e. %s %s = %s" % (D2, KIa(DM(E, k), "a", X), av)
    A2c = lambda cv: "A. a e. %s A. b e. %s A. x e. ( %s i^i LW ) %s e. ( %s i^i LW )" % (D2, D2, KIa(DM(E, cv), "a", "U"), KTO("x"), KIa(DM(E, cv), "b", "V"))
    assert A2J == "A. c e. X %s" % A2c("c")

    def pa2(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        tX = c2.get("t1 e. X")
        tF = c2.st("sseldd", [c2.get("X C_ %s" % F), tX], "t1 e. %s" % F)
        tO = elnn(c2, "t1", tF, F, L2(sF, om(F)))
        tnA = rsp_at(p, c2, "k", "t1", "X", lambda k: "-. %s e. A" % k, c2.get("A. k e. X -. k e. A"), tX)
        e1 = "( KSb ` <. t1 , A >. )"
        kg = c2.st("syl3anc", [L2(aO, "A e. _om"), tO, tnA, p.st("ksbge", [], "( ( A e. _om /\\ t1 e. _om /\\ -. t1 e. A ) -> ( %s e. _om /\\ ( A +o %s ) = t1 ) )" % (e1, e1))], "( %s e. _om /\\ ( A +o %s ) = t1 )" % (e1, e1))
        e1O, ae = c2.st("simpld", [kg], om(e1)), c2.st("simprd", [kg], "( A +o %s ) = t1" % e1)
        e1R = c2.st("mpbird", [c2.st("eleqtrd", [c2.st("eqeltrd", [ae, tF], "( A +o %s ) e. %s" % (e1, F)), c2.st("eqcomd", [L2(arF, "( A +o R ) = %s" % F)], "%s = ( A +o R )" % F)], "( A +o %s ) e. ( A +o R )" % e1),
                               c2.st("syl3anc", [e1O, L2(rO, "R e. _om"), L2(aO, "A e. _om"), p.st("nnaord", [], "( ( %s e. _om /\\ R e. _om /\\ A e. _om ) -> ( %s e. R <-> ( A +o %s ) e. ( A +o R ) ) )" % (e1, e1, e1))],
                                       "( %s e. R <-> ( A +o %s ) e. ( A +o R ) )" % (e1, e1))], "%s e. R" % e1)
        de, tgN, dU, dV, IT = fdom(c2, ch2, "t1", tF, tO, e1, e1R, ae)
        TG1 = TGr(e1)
        clx = rsp_at(p, c2, "e", e1, "R", lambda e: "( ( A +o %s ) e. X <-> -. %s e. N )" % (e, TGr(e)), L2(g(CLX), CLX), e1R)
        nN = c2.st("mpbid", [c2.st("eqeltrd", [ae, tX], "( A +o %s ) e. X" % e1), clx], "-. %s e. N" % TG1)
        hm = rsp_at(p, c2, "e", e1, "R", lambda e: HM1(TGr(e)), L2(g(HMR), HMR), e1R)
        HMA = "A. h' e. %s %s e. %s" % (AX("U", TG1), KTO("h'"), AX("V", TG1))
        hma = c2.st("mpd", [nN, hm], HMA)
        A2a = lambda av: "A. b e. %s A. x e. ( %s i^i LW ) %s e. ( %s i^i LW )" % (D2, KIa(DM(E, "t1"), av, "U"), KTO("x"), KIa(DM(E, "t1"), "b", "V"))

        def pg(c3):
            A2b = lambda bv: "A. x e. ( %s i^i LW ) %s e. ( %s i^i LW )" % (KIa(DM(E, "t1"), "g0", "U"), KTO("x"), KIa(DM(E, "t1"), bv, "V"))

            def ph(c4):
                ch4 = [c2.H, c3.H, c4.H]
                L4 = lambda lab, st: up(p, lab, st, ch4)
                RU, RV = "( ( U ` %s ) ` S )" % IT, "( ( V ` %s ) ` S )" % IT
                du = rsp_at(p, c4, "a", "g0", D2, lambda av: "%s = %s" % (KIa(DM(E, "t1"), av, "U"), RU), L4(dU, DA("t1", "U", RU)), c4.get("g0 e. %s" % D2))
                dv = rsp_at(p, c4, "a", "h0", D2, lambda av: "%s = %s" % (KIa(DM(E, "t1"), av, "V"), RV), L4(dV, DA("t1", "V", RV)), c4.get("h0 e. %s" % D2))
                iu = c4.st("ineq1d", [du], "( %s i^i LW ) = %s" % (KIa(DM(E, "t1"), "g0", "U"), AX("U", TG1)))
                iv = c4.st("ineq1d", [dv], "( %s i^i LW ) = %s" % (KIa(DM(E, "t1"), "h0", "V"), AX("V", TG1)))
                A2x = lambda xv: "%s e. ( %s i^i LW )" % (KTO(xv), KIa(DM(E, "t1"), "h0", "V"))

                def pu(c5):
                    L5 = lambda lab, st: up(p, lab, st, [c4.H, c5.H])
                    uI = c5.st("eleqtrd", [c5.get("u1 e. ( %s i^i LW )" % KIa(DM(E, "t1"), "g0", "U")), L5(iu, "( %s i^i LW ) = %s" % (KIa(DM(E, "t1"), "g0", "U"), AX("U", TG1)))], "u1 e. %s" % AX("U", TG1))
                    kt = rsp_at(p, c5, "h'", "u1", AX("U", TG1), lambda hv: "%s e. %s" % (KTO(hv), AX("V", TG1)), L5(L4(hma, HMA), HMA), uI)
                    return c5.st("eleqtrrd", [kt, L5(iv, "( %s i^i LW ) = %s" % (KIa(DM(E, "t1"), "h0", "V"), AX("V", TG1)))], A2x("u1"))
                return ral_intro(p, c4, "x", "u1", "( %s i^i LW )" % KIa(DM(E, "t1"), "g0", "U"), A2x, pu)
            return ral_intro(p, c3, "b", "h0", D2, A2b, ph)
        return ral_intro(p, c2, "a", "g0", D2, A2a, pg)
    a2 = ral_intro(p, c, "c", "t1", "X", A2c, pa2)

    # B1, PQ, IHR: the induction hypotheses
    APP = lambda a_, k: "( ( %s ` ( %s +o ( P ` %s ) ) ) \" { ( %s ` ( KSb ` <. %s , suc ( W ` %s ) >. ) ) } )" % (a_, k, k, a_, k, k)
    B1c = lambda cv: "( ( W ` %s ) e. %s /\\ ( P ` %s ) e. _om /\\ A. a e. %s ( %s = %s /\\ %s = %s ) )" % (cv, F, cv, D2, KIa(DM(E, cv), "a", "U"), APP("a", cv), KIa(DM(E, cv), "a", "V"), APP("a", cv))
    HF = "( %s \\ %s )" % (HH, F)
    assert B1J == "A. c e. %s %s" % (HF, B1c("c"))

    def pb1(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        d = ihf(c2, ch2)
        r1, tO, r1O = d["r1"], d["tO"], d["r1O"]
        wF = c2.st("eqeltrd", [d["wE"], d["arF"]], "( W ` t1 ) e. %s" % F)
        bO, dce, tgN, nm = recf(c2, ch2, r1, d["r1R"])
        TG1 = TGr(r1)
        pq, _ = rw(p, c2, d["pE"], "( P ` t1 ) = ( J +o %s )" % MOFF("( Q ` t1 )"), d["qE"], "( Q ` t1 )", TG1)
        KRG = "( ( KSb ` <. %s , suc %s >. ) e. %s /\\ ( KSb ` <. %s , suc ( KSb ` <. %s , suc %s >. ) >. ) = %s )" % (NF, TG1, NF, NF, NF, TG1, TG1)
        mfN = c2.st("simpld", [c2.st("syl2anc", [L2(sN, om(NF)), tgN, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (NF, TG1, NF, KRG))], KRG)], "%s e. %s" % (MOFF(TG1), NF))
        mfO = elnn(c2, MOFF(TG1), mfN, NF, L2(sN, om(NF)))
        jmO = nacl(c2, L2(sJ, "J e. _om"), "J", mfO, MOFF(TG1))
        pO = c2.st("eqeltrd", [pq, jmO], "( P ` t1 ) e. _om")
        z3r = rsp_at(p, c2, "r", r1, "R", lambda rv: "%s = %s" % (DM(E, "( %s +o %s )" % (F, rv)), IHz(rv)), L2(z3, ZN3R), d["r1R"])
        dt, _ = rw(p, c2, z3r, "%s = %s" % (DM(E, "( %s +o %s )" % (F, r1)), IHz(r1)), d["fr"], "( %s +o %s )" % (F, r1), "t1")
        assert _ == "%s = %s" % (DM(E, "t1"), IHz(r1))
        IA = "( ( ( %s +o %s ) +o J ) +o %s )" % (r1, F, MOFF(TG1))
        AE = "( A +o %s )" % r1
        SG = SB(F, "suc %s" % AE)
        IB = "( %s +o %s )" % (r1, SG)
        # IA = ( t1 +o ( P ` t1 ) )
        ar = Arith(p, c2, {r1: r1O, F: L2(sF, om(F)), "J": L2(sJ, "J e. _om"), MOFF(TG1): mfO})
        JM = "( J +o %s )" % MOFF(TG1)
        q1 = ar.eq(IA, "( ( %s +o %s ) +o %s )" % (F, r1, JM))
        q2 = c2.st("oveq1d", [d["fr"]], "( ( %s +o %s ) +o %s ) = ( t1 +o %s )" % (F, r1, JM, JM))
        q3 = c2.st("oveq2d", [c2.st("eqcomd", [pq], "%s = ( P ` t1 )" % JM)], "( t1 +o %s ) = ( t1 +o ( P ` t1 ) )" % JM)
        iaE = c2.st("3eqtrd", [q1, q2, q3], "%s = ( t1 +o ( P ` t1 ) )" % IA)
        # IB = KSb <. t1 , suc ( W ` t1 ) >.
        SAE = "suc %s" % AE
        KRS = "( ( KSb ` <. %s , %s >. ) e. %s /\\ ( KSb ` <. %s , suc ( KSb ` <. %s , %s >. ) >. ) = %s )" % (F, SAE, F, F, F, SAE, AE)
        sgF = c2.st("simpld", [c2.st("syl2anc", [L2(sF, om(F)), d["arF"], p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (F, AE, F, KRS))], KRS)], "%s e. %s" % (SG, F))
        sgO = elnn(c2, SG, sgF, F, L2(sF, om(F)))
        inv = c2.st("syl2anc", [L2(sF, om(F)), d["arF"], p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s +o %s ) = %s )" % (F, AE, F, SAE, SG, F))], "( %s +o %s ) = %s" % (SAE, SG, F))
        ar2 = Arith(p, c2, {r1: r1O, "A": L2(aO, "A e. _om"), SG: sgO})
        RS_ = "( %s +o %s )" % (SAE, IB)
        w1 = ar2.eq("( ( %s +o %s ) +o %s )" % (SAE, SG, r1), RS_)
        tE = c2.st("3eqtrd", [c2.st("eqcomd", [d["fr"]], "t1 = ( %s +o %s )" % (F, r1)), c2.st("oveq1d", [c2.st("eqcomd", [inv], "%s = ( %s +o %s )" % (F, SAE, SG))], "( %s +o %s ) = ( ( %s +o %s ) +o %s )" % (F, r1, SAE, SG, r1)), w1], "t1 = %s" % RS_)
        saO = c2.st("syl", [d["arO"], p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (AE, SAE))], om(SAE))
        ibO = nacl(c2, r1O, r1, sgO, SG)
        kb = c2.st("syl2anc", [saO, ibO, p.st("ksbadd", [], "( ( %s e. _om /\\ %s e. _om ) -> ( KSb ` <. %s , %s >. ) = %s )" % (SAE, IB, RS_, SAE, IB))], "( KSb ` <. %s , %s >. ) = %s" % (RS_, SAE, IB))
        kt = c2.st("eqtrd", [c2.st("fveq2d", [c2.st("opeq1d", [tE], "<. t1 , %s >. = <. %s , %s >." % (SAE, RS_, SAE))], "( KSb ` <. t1 , %s >. ) = ( KSb ` <. %s , %s >. )" % (SAE, RS_, SAE)), kb], "( KSb ` <. t1 , %s >. ) = %s" % (SAE, IB))
        kw, _ = eq_sub(p, c2, d["wE"], "( W ` t1 )", AE, "( KSb ` <. t1 , suc ( W ` t1 ) >. )")
        ibE = c2.st("eqtr2d", [kw, kt], "%s = ( KSb ` <. t1 , suc ( W ` t1 ) >. )" % IB)
        V3 = lambda X: "( s e. %s /\\ g0 e. %s /\\ %s e. %s )" % (D1, D2, X, D3)
        HDa, FLb = "<. (/) , %s >." % IA, "<. (/) , %s >." % IB

        def pg(c3):
            L3 = lambda lab, st: up(p, lab, st, [c2.H, c3.H])
            gD = c3.get("g0 e. %s" % D2)
            ap = c3.st("imaeq12d", [c3.st("fveq2d", [L3(iaE, "%s = ( t1 +o ( P ` t1 ) )" % IA)], "( g0 ` %s ) = ( g0 ` ( t1 +o ( P ` t1 ) ) )" % IA),
                                    c3.st("sneqd", [c3.st("fveq2d", [L3(ibE, "%s = ( KSb ` <. t1 , suc ( W ` t1 ) >. )" % IB)], "( g0 ` %s ) = ( g0 ` ( KSb ` <. t1 , suc ( W ` t1 ) >. ) )" % IB)],
                                            "{ ( g0 ` %s ) } = { ( g0 ` ( KSb ` <. t1 , suc ( W ` t1 ) >. ) ) }" % IB)], "( ( g0 ` %s ) \" { ( g0 ` %s ) } ) = %s" % (IA, IB, APP("g0", "t1")))

            def one(X, Xl):
                v3 = c3.st("3jca", [L3(L2(sD, "s e. %s" % D1), "s e. %s" % D1), gD, L3(L2(Xl, "%s e. %s" % (X, D3)), "%s e. %s" % (X, D3))], V3(X))
                IM = "( %s \" { %s } )" % (KIa(HDa, "g0", X), KIa(FLb, "g0", X))
                k1 = c3.st("syl", [v3, p.st("kiat", [p.st("opex", [], "%s e. _V" % HDa), p.st("opex", [], "%s e. _V" % FLb)], "( %s -> %s = %s )" % (V3(X), KIa(IHz(r1), "g0", X), IM))], "%s = %s" % (KIa(IHz(r1), "g0", X), IM))
                k2 = c3.st("syl", [v3, p.st("kibt", [p.st("ovex", [], "%s e. _V" % IA)], "( %s -> %s = ( g0 ` %s ) )" % (V3(X), KIa(HDa, "g0", X), IA))], "%s = ( g0 ` %s )" % (KIa(HDa, "g0", X), IA))
                k3 = c3.st("syl", [v3, p.st("kibt", [p.st("ovex", [], "%s e. _V" % IB)], "( %s -> %s = ( g0 ` %s ) )" % (V3(X), KIa(FLb, "g0", X), IB))], "%s = ( g0 ` %s )" % (KIa(FLb, "g0", X), IB))
                k4 = c3.st("imaeq12d", [k2, c3.st("sneqd", [k3], "{ %s } = { ( g0 ` %s ) }" % (KIa(FLb, "g0", X), IB))], "%s = ( ( g0 ` %s ) \" { ( g0 ` %s ) } )" % (IM, IA, IB))
                k0, _ = eq_sub(p, c3, L3(dt, "%s = %s" % (DM(E, "t1"), IHz(r1))), DM(E, "t1"), IHz(r1), KIa(DM(E, "t1"), "g0", X))
                return c3.st("eqtrd", [c3.st("3eqtrd", [k0, k1, k4], "%s = ( ( g0 ` %s ) \" { ( g0 ` %s ) } )" % (KIa(DM(E, "t1"), "g0", X), IA, IB)), ap], "%s = %s" % (KIa(DM(E, "t1"), "g0", X), APP("g0", "t1")))
            return c3.st("jca", [one("U", uD), one("V", vD)], "( %s = %s /\\ %s = %s )" % (KIa(DM(E, "t1"), "g0", "U"), APP("g0", "t1"), KIa(DM(E, "t1"), "g0", "V"), APP("g0", "t1")))
        al = ral_intro(p, c2, "a", "g0", D2, lambda av: "( %s = %s /\\ %s = %s )" % (KIa(DM(E, "t1"), av, "U"), APP(av, "t1"), KIa(DM(E, "t1"), av, "V"), APP(av, "t1")), pg)
        return c2.st("3jca", [wF, pO, al], B1c("t1"))
    b1 = ral_intro(p, c, "c", "t1", HF, B1c, pb1)

    PQc = lambda cv: "( ( Q ` %s ) e. %s /\\ ( P ` %s ) = ( J +o %s ) )" % (cv, NF, cv, MOFF("( Q ` %s )" % cv))
    assert PQJ == "A. c e. %s %s" % (HF, PQc("c"))

    def ppq(c2):
        ch2 = [c.H, c2.H]
        d = ihf(c2, ch2)
        bO, dce, tgN, nm = recf(c2, ch2, d["r1"], d["r1R"])
        qN = c2.st("eqeltrd", [d["qE"], tgN], "( Q ` t1 ) e. %s" % NF)
        return c2.st("jca", [qN, d["pE"]], PQc("t1"))
    pqa = ral_intro(p, c, "c", "t1", HF, PQc, ppq)

    DMk_ = lambda k: DM(E, k)
    IHRc = lambda cv: ("( ( ( W ` %s ) e. X -> ( -. ( Q ` %s ) e. N /\\ A. a e. %s %s = ( ( U ` %s ) ` S ) ) ) /\\ ( -. ( W ` %s ) e. X -> ( Q ` %s ) e. N ) )"
                       % (cv, cv, D2, KIa(DMk_("( W ` %s )" % cv), "a", "U"), Ie("( Q ` %s )" % cv), cv, cv))
    assert IHRJ == "A. c e. %s %s" % (HF, IHRc("c"))

    def pih(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        d = ihf(c2, ch2)
        r1 = d["r1"]
        AE = "( A +o %s )" % r1
        de, tgN, dU, dV, IT = fdom(c2, ch2, AE, d["arF"], d["arO"], r1, d["r1R"], c2.st("eqidd", [], "%s = %s" % (AE, AE)))
        RU = "( ( U ` %s ) ` S )" % IT
        dw, DW = rw(p, c2, dU, DA(AE, "U", RU), c2.st("eqcomd", [d["wE"]], "%s = ( W ` t1 )" % AE), AE, "( W ` t1 )")
        dq, DQ = rw(p, c2, dw, DW, c2.st("eqcomd", [d["qE"]], "%s = ( Q ` t1 )" % TGr(r1)), TGr(r1), "( Q ` t1 )")
        clx = rsp_at(p, c2, "e", r1, "R", lambda e: "( ( A +o %s ) e. X <-> -. %s e. N )" % (e, TGr(e)), L2(g(CLX), CLX), d["r1R"])
        b1_, B1s = rw(p, c2, clx, "( %s e. X <-> -. %s e. N )" % (AE, TGr(r1)), c2.st("eqcomd", [d["wE"]], "%s = ( W ` t1 )" % AE), AE, "( W ` t1 )")
        b2_, _ = rw(p, c2, b1_, B1s, c2.st("eqcomd", [d["qE"]], "%s = ( Q ` t1 )" % TGr(r1)), TGr(r1), "( Q ` t1 )")
        BI = "( ( W ` t1 ) e. X <-> -. ( Q ` t1 ) e. N )"
        assert _ == BI
        i1 = c2.st("jcad", [c2.st("biimpd", [b2_], "( ( W ` t1 ) e. X -> -. ( Q ` t1 ) e. N )"), c2.st("a1d", [dq], "( ( W ` t1 ) e. X -> %s )" % DQ)],
                   "( ( W ` t1 ) e. X -> ( -. ( Q ` t1 ) e. N /\\ %s ) )" % DQ)
        i2 = c2.st("biimpd", [c2.st("con1bid", [c2.st("bicomd", [b2_], "( -. ( Q ` t1 ) e. N <-> ( W ` t1 ) e. X )")], "( -. ( W ` t1 ) e. X <-> ( Q ` t1 ) e. N )")], "( -. ( W ` t1 ) e. X -> ( Q ` t1 ) e. N )")
        return c2.st("jca", [i1, i2], IHRc("t1"))
    iha = ral_intro(p, c, "c", "t1", HF, IHRc, pih)

    # CD
    POS = "( %s +o ( J +o %s ) )" % (HH, MOFF(Os(J)))
    SHn = lambda av: "( w e. _om |-> ( %s ` ( ( KSb ` <. %s , %s >. ) +o w ) ) )" % (av, HH, F)
    CDb = lambda av, X: "%s = ( ( %s ` %s ) \" { ( KAw ` <. ( ( %s ` %s ) ` S ) , <. %s , %s >. >. ) } )" % (KIa(BD(E, HH), av, X), av, POS, X, Ks(J), F, SHn(av))
    CDc = lambda av: "( %s /\\ %s )" % (CDb(av, "U"), CDb(av, "V"))
    assert CDJ == "A. a e. %s %s" % (D2, CDc("a")), (CDJ[:300], CDc("a")[:300])
    RESR = tinst(RESz, mR)
    I4 = "( ( ( %s +o J ) +o R ) +o %s )" % (F, MOFF(Os(J)))
    HD4 = "<. (/) , %s >." % I4
    BAR = BA(ICp, "R", F)
    assert RESR == "<. 3o , <. %s , %s >. >." % (HD4, BAR)
    moO = g(om(MOFF(Os(J))))
    i4e = Arith(p, c, {F: sF, "J": sJ, "R": rO, MOFF(Os(J)): moO}).eq(I4, POS)
    kh_ = c.st("syl2anc", [sF, rO, p.st("ksbadd", [], "( ( %s e. _om /\\ R e. _om ) -> ( KSb ` <. %s , %s >. ) = R )" % (F, HH, F))], "( KSb ` <. %s , %s >. ) = R" % (HH, F))
    kVs = p.st("fvex", [], "%s e. _V" % Ks(J))

    def pcd(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        gD = c2.get("g0 e. %s" % D2)

        def one(X, Xl):
            V3 = "( s e. %s /\\ g0 e. %s /\\ %s e. %s )" % (D1, D2, X, D3)
            v3 = c2.st("3jca", [L2(sD, "s e. %s" % D1), gD, L2(Xl, "%s e. %s" % (X, D3))], V3)
            k0, _ = eq_sub(p, c2, L2(z4, ZN4R), BD(E, HH), RESR, KIa(BD(E, HH), "g0", X))
            IM = "( %s \" { %s } )" % (KIa(HD4, "g0", X), KIa(BAR, "g0", X))
            k1 = c2.st("syl", [v3, p.st("kiat", [p.st("opex", [], "%s e. _V" % HD4), p.st("fvex", [], "%s e. _V" % BAR)], "( %s -> %s = %s )" % (V3, KIa(RESR, "g0", X), IM))], "%s = %s" % (KIa(RESR, "g0", X), IM))
            k2 = c2.st("syl", [v3, p.st("kibt", [p.st("ovex", [], "%s e. _V" % I4)], "( %s -> %s = ( g0 ` %s ) )" % (V3, KIa(HD4, "g0", X), I4))], "%s = ( g0 ` %s )" % (KIa(HD4, "g0", X), I4))
            WR = "( w e. _om |-> ( g0 ` ( R +o w ) ) )"
            KBA = lambda i, r: "A. i e. _om A. r e. %s %s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( r ` ( i +o w ) ) ) >. >. )" % (D2, KIg("( ( KBa ` <. %s , %s >. ) ` i )" % (ICp, F), "r", X, "s"), KIg(ICp, "r", X, "s"), F)
            KBAi = "A. r e. %s %s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( r ` ( R +o w ) ) ) >. >. )" % (D2, KIg(BAR, "r", X, "s"), KIg(ICp, "r", X, "s"), F)
            kb0 = c2.st("sylc", [L2(sF, om(F)), c2.st("jca", [L2(sD, "s e. %s" % D1), L2(Xl, "%s e. %s" % (X, D3))], "( s e. %s /\\ %s e. %s )" % (D1, X, D3)),
                                    p.st("kiba", [p.st("opex", [], "%s e. _V" % ICp)], "( %s e. _om -> ( ( s e. %s /\\ %s e. %s ) -> %s ) )" % (F, D1, X, D3, KBA("i", "r")))], KBA("i", "r"))
            kb1 = rsp_at(p, c2, "i", "R", "_om", lambda iv: "A. r e. %s %s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( r ` ( %s +o w ) ) ) >. >. )" % (D2, KIg("( ( KBa ` <. %s , %s >. ) ` %s )" % (ICp, F, iv), "r", X, "s"), KIg(ICp, "r", X, "s"), F, iv), kb0, L2(rO, "R e. _om"))
            assert KIg("( ( KBa ` <. %s , %s >. ) ` R )" % (ICp, F), "r", X, "s") == KIg(BAR, "r", X, "s")
            kb2 = rsp_at(p, c2, "r", "g0", D2, lambda rv: "%s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( %s ` ( R +o w ) ) ) >. >. )" % (KIg(BAR, rv, X, "s"), KIg(ICp, rv, X, "s"), F, rv), kb1, gD)
            R2 = "( ( %s ` %s ) ` %s )" % (X, Ks(J), SGs)
            kc = c2.st("syl", [v3, p.st("kict", [kVs, usV], "( %s -> %s = %s )" % (V3, KIa(ICp, "g0", X), R2))], "%s = %s" % (KIa(ICp, "g0", X), R2))
            kc2, R3 = eq_sub(p, c2, c2.st("eqcomd", [L2(sS, "S = %s" % SGs)], "%s = S" % SGs), SGs, "S", R2)
            KA0 = "( KAw ` <. %s , <. %s , %s >. >. )" % (KIa(ICp, "g0", X), F, WR)
            ka1, KA1 = eq_sub(p, c2, c2.st("eqtrd", [kc, kc2], "%s = %s" % (KIa(ICp, "g0", X), R3)), KIa(ICp, "g0", X), R3, KA0)
            ka2, KA2 = eq_sub(p, c2, c2.st("eqcomd", [L2(kh_, "( KSb ` <. %s , %s >. ) = R" % (HH, F))], "R = ( KSb ` <. %s , %s >. )" % (HH, F)), "R", "( KSb ` <. %s , %s >. )" % (HH, F), KA1)
            k3 = c2.st("3eqtrd", [kb2, ka1, ka2], "%s = %s" % (KIa(BAR, "g0", X), KA2))
            k4 = c2.st("imaeq12d", [c2.st("eqtrd", [k2, c2.st("fveq2d", [L2(i4e, "%s = %s" % (I4, POS))], "( g0 ` %s ) = ( g0 ` %s )" % (I4, POS))], "%s = ( g0 ` %s )" % (KIa(HD4, "g0", X), POS)),
                                    c2.st("sneqd", [k3], "{ %s } = { %s }" % (KIa(BAR, "g0", X), KA2))], "%s = ( ( g0 ` %s ) \" { %s } )" % (IM, POS, KA2))
            res = c2.st("3eqtrd", [k0, k1, k4], CDb("g0", X))
            return res
        return c2.st("jca", [one("U", uD), one("V", vD)], CDc("g0"))
    cd = ral_intro(p, c, "a", "g0", D2, CDc, pcd)
    leaves = {"%s e. KEx" % E: eK, "%s e. _om" % HH: hO, KPSoJ: kpo, "%s C_ %s" % (F, HH): fH, A1J: a1, A2J: a2, B1J: b1, PQJ: pqa, IHRJ: iha, CDJ: cd}
    kasm.build(p, c, PCt, leaves)
    p.done()


if __name__ == "__main__":
    gen_kiliftag()
    gen_kpcj()
    open("k75c.msrc", "w").write("\n".join(kh.L) + "\n")
