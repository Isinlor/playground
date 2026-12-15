#!/usr/bin/env python3
"""v3 (k106, fourth part): kpcjwp, k96c's ` kpcjw ` with parameters: the
facts ` krcvn2wp ` needs about the minor premise of constructor ` J ` , from
its description ( kmnrzp ).  A field outside the auxiliary fields has the
same domain values at ` U ` and ` V ` at valuations agreeing below it that
hold the parameters' valuation ` Z ` past the motives (its domain after the
parameters is closed after the fields before it and the parameters,
kiliftagp; its names lie in ` Y ` ; A1); an auxiliary field's domain is
its target's constant applied to the parameters (kliftba), whose value at
such valuations is the former's value applied to ` Z ` (kfapzn), which
` KTw ` maps from ` U ` into ` V ` (HM1; A2, IHR); the body applies the
owner's motive to the constructor applied to ` Z ` and the fields (CD).
Writes k106d.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from karith import Arith
from k13b import KPS, up, eq_sub, rw
from k13c import rsp_at, ral_intro
from k16a import DM, BD, LIFT
from k63a import D1, D2, D3
from k41h import Pp, NF, Cs, Fs, Ks, Os, Qe, USp, Cp, MNRk, MOFF, SB, BA, Ie
from k41h import CSs
from k105b import AX, AXA, HM1, SGs, SH
from k105c import B1, G2, KPSo
from k105d import A1, A2, PQ, IHR, CD, HC, JN, SHA as SHI
from k105f import REN
from k106b import KMNRZ_H, KMNRZ_C, CK, TGr, IHz, RESz, ICp, ZN2, ZN3, ZN4, RFT, RFTb, CpP
from k106a import KB
from k106c import KILIFTAGP_H, KILIFTAGP_C, KFAPZN_H, KFAPZN_C
del kh.L[:]

KTW = k92b.KTW

KIg = lambda e, r, X, s="S": "( ( KI ` %s ) ` <. %s , <. %s , %s >. >. )" % (e, s, r, X)
RPv = lambda r: "( v e. _om |-> ( %s ` if ( v e. K , v , ( N +o v ) ) ) )" % r
KILIFTAG_H = (("A e. KEx", "N e. _om", "K e. _om"), ("( ( KCl ` A ) ` K ) = 1o", "A. y e. K ( R ` y ) = ( Q ` y )"), ("S e. %s" % D1, ("R e. %s" % D2, "Q e. %s" % D2), "T e. %s" % D3))
LA = LIFT("A", "N", "K")
KILIFTAG_C = "%s = %s" % (KIg(LA, "R", "T"), KIg(LA, "Q", "T"))

J = "J"
F = Fs(J)
E = MNRk(J)
HH = "( %s +o R )" % F
mJ = dict(REN, E=E, H=HH, F=F, X="X", W="W", P="P", Q="Q", O=Os(J), C=Ks(J), J="J")
PCt = tinst((G2, (A1, A2, B1), ((PQ, IHR), (CD, HC), "O e. %s" % NF)), mJ)
KIa = lambda e, r, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, r, X)
C3X = "A. c e. X A. l e. %s ( c e. l -> l e. X )" % F
CLS = "A. c e. %s ( %s e. KEx /\\ ( ( KCl ` %s ) ` ( c +o %s ) ) = 1o )" % (F, DM(CpP, "c"), DM(CpP, "c"), Pp)
NMS = "A. c e. ( %s \\ X ) ( ( KNm ` %s ) ` Y ) = 1o" % (F, DM(CpP, "c"))
TNM = "A. e e. R ( B ` e ) = %s" % Ie(TGr("e"))
CLX = "A. e e. R ( ( A +o e ) e. X <-> -. %s e. N )" % TGr("e")
HMR = "A. e e. R %s" % HM1(TGr("e"))
KSc = "( KSb ` <. c , %s >. )" % F
WPQ = "A. c e. ( %s \\ %s ) ( ( W ` c ) = ( A +o %s ) /\\ ( Q ` c ) = %s /\\ ( P ` c ) = ( J +o %s ) )" % (HH, F, KSc, TGr(KSc), MOFF("( Q ` c )"))
MODL = (("s e. %s" % D1, "S = %s" % SGs, "U e. %s" % D3), ("V e. %s" % D3, "Y e. ~P _om", "A. o e. Y ( U ` o ) = ( V ` o )"), "Z e. %s" % D2)
KPCJ_H = (tinst(KMNRZ_H, {"M": "R"}), (MODL, (("X C_ %s" % F, C3X, "A. k e. X -. k e. A"), (CLX, HMR, TNM)), (CLS, NMS)), ((WPQ, PCt[2][1][1]), "%s e. %s" % (Os(J), NF)))
KPCJ_C = tstr(PCt)


def gen_kpcjwp():
    p = P("kpcjwp", "v2: the facts about the minor premise of constructor ` J ` that the conversion of minor premises ( krcvn2 ) needs, from its description ( kmnrz ) and the models' agreement off the auxiliary names.")
    c = Ctx(p, KPCJ_H)
    g = c.get
    om = lambda x: "%s e. _om" % x
    for v in ("t1", "g0", "h0", "u1", "v1"):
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
    ppO, zD2 = g("%s e. _om" % Pp), g("Z e. %s" % D2)
    kz = kasm.apply(p, c, "kmnrzp", tinst(KMNRZ_H, mR), tinst(KMNRZ_C, mR), {})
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
        dce = cc.st("simp2d", [rf], "%s = %s" % (DM(CpP, "( A +o %s )" % e_), KB(CK(e_), Pp, "( A +o %s )" % e_)))
        r3 = cc.st("simp3d", [rf], "( %s e. %s /\\ %s = (/) )" % (TGr(e_), NF, Qe(TGr(e_))))
        tgN = cc.st("simpld", [r3], "%s e. %s" % (TGr(e_), NF))
        nm = rsp_at(p, cc, "e", e_, "R", lambda e: "( B ` %s ) = %s" % (e, Ie(TGr(e))), L(g(TNM), TNM), eR)
        return bO, dce, tgN, nm

    def lift_spine(cc, ch, e_, N, Nl, K, Kl, s_, sl, ks):
        """( cc.H -> LIFT ( KB ( CK ( e_ ) , P , s_ ) , N , K ) = KB ( CK ( e_ ) , P , N +o s_ ) ) from K C_ s_"""
        L = lambda lab, st: up(p, lab, st, ch)
        CKe = CK(e_)
        bV = p.st("fvex", [], "( B ` %s ) e. _V" % e_)
        LH = "( ( KLift ` %s ) ` <. %s , %s >. ) = %s" % (CKe, N, K, CKe)
        lh = cc.st("syl2anc", [Nl, Kl, p.st("kliftcp", [bV, usV], "( ( %s e. _om /\\ %s e. _om ) -> %s )" % (N, K, LH))], LH)
        HY = "( %s e. _om /\\ %s e. _om /\\ %s )" % (N, K, LH)
        LB_ = lambda s2: "( %s C_ %s -> ( ( KLift ` %s ) ` <. %s , %s >. ) = %s )" % (K, s2, KB(CKe, Pp, s2), N, K, KB(CKe, Pp, "( %s +o %s )" % (N, s2)))
        ALL = "A. s e. _om %s" % LB_("s")
        al = cc.st("mpd", [cc.st("3jca", [Nl, Kl, lh], HY), cc.st("syl", [L(ppO, om(Pp)), p.st("kliftba", [p.st("opex", [], "%s e. _V" % CKe)], "( %s e. _om -> ( %s -> %s ) )" % (Pp, HY, ALL))], "( %s -> %s )" % (HY, ALL))], ALL)
        r = rsp_at(p, cc, "s", s_, "_om", LB_, al, sl)
        return cc.st("mpd", [ks, r], "( ( KLift ` %s ) ` <. %s , %s >. ) = %s" % (KB(CKe, Pp, s_), N, K, KB(CKe, Pp, "( %s +o %s )" % (N, s_))))

    def shi_to_sh(cc, lab, a, k, kl, jl, nfl):
        """( cc.H -> SH ( a , NJ +o k ) ) from ( cc.H -> SHI ( a , k ) )"""
        NJK = "( %s +o %s )" % (NJ, k)
        jnl = cc.st("syl2anc", [jl, nfl, p.st("nnacl", [], "( ( J e. _om /\\ %s e. _om ) -> %s e. _om )" % (NF, JN))], "%s e. _om" % JN)
        e1 = cc.st("syl2anc", [kl, jnl, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o %s ) )" % (k, JN, k, JN, JN, k))], "( %s +o %s ) = ( %s +o %s )" % (k, JN, JN, k))
        e2 = cc.st("syl2anc", [jl, nfl, p.st("nnacom", [], "( ( J e. _om /\\ %s e. _om ) -> %s = %s )" % (NF, JN, NJ))], "%s = %s" % (JN, NJ))
        e = cc.st("eqtrd", [e1, cc.st("oveq1d", [e2], "( %s +o %s ) = %s" % (JN, k, NJK))], "( %s +o %s ) = %s" % (k, JN, NJK))
        r, ph = rw(p, cc, lab, SHI(a, k), e, "( %s +o %s )" % (k, JN), NJK)
        assert ph == SH(a, NJK), ph
        return r

    def fdom(cc, ch, k, kF, kO, e_, eR, keq):
        """DM ( E , k ) = KB ( CKT , P , NJ +o k ) (the target's constant applied to the parameters) and, for X in U V ,
        A. a e. D2 ( SHI ( a , k ) -> KIa ( DM ( E , k ) , a , X ) = AXA ( X , TGr e_ ) ) ; keq : ( A +o e_ ) = k"""
        L = lambda lab, st: up(p, lab, st, ch)
        bO, dce, tgN, nm = recf(cc, ch, e_, eR)
        AE_ = "( A +o %s )" % e_
        dck, _ = rw(p, cc, dce, "%s = %s" % (DM(CpP, AE_), KB(CK(e_), Pp, AE_)), keq, AE_, k)
        z2k = rsp_at(p, cc, "k", k, F, lambda kk: "%s = %s" % (DM(E, kk), LIFT(DM(CpP, kk), NJ, kk)), L(z2, ZN2R), kF)
        l1, LK = eq_sub(p, cc, dck, DM(CpP, k), KB(CK(e_), Pp, k), LIFT(DM(CpP, k), NJ, k))
        NJK = "( %s +o %s )" % (NJ, k)
        l2 = lift_spine(cc, ch, e_, NJ, L(njO, om(NJ)), k, kO, k, kO, cc.st("a1i", [p.st("ssid", [], "%s C_ %s" % (k, k))], "%s C_ %s" % (k, k)))
        IT = Ie(TGr(e_))
        TG_ = TGr(e_)
        CKT = "<. 2o , <. %s , %s >. >." % (IT, USp)
        de0 = cc.st("3eqtrd", [z2k, l1, l2], "%s = %s" % (DM(E, k), KB(CK(e_), Pp, NJK)))
        de1, _ = eq_sub(p, cc, nm, "( B ` %s )" % e_, IT, KB(CK(e_), Pp, NJK))
        de = cc.st("eqtrd", [de0, de1], "%s = %s" % (DM(E, k), KB(CKT, Pp, NJK)))
        njkO = nacl(cc, L(njO, om(NJ)), NJ, kO, k)
        assert "g0" not in cc.H.split()

        def dall(X, Xl):
            R4 = AXA(X, TG_)
            SHIg = SHI("g0", k)

            def pv(cq):
                cs = Ctx(p, (cq.t, SHIg))
                chs = [cc.H, cq.H, cs.H]
                Ls = lambda lab, st: up(p, lab, st, chs)
                gD = cs.get("g0 e. %s" % D2)
                shz = shi_to_sh(cs, cs.get(SHIg), "g0", k, Ls(kO, om(k)), Ls(L(sJ, "J e. _om"), "J e. _om"), Ls(L(sN, om(NF)), om(NF)))
                m = {"Y": "( ( 1st ` D ) ` %s )" % TG_, "R": "g0", "X": X, "K": NJK}
                Hk, Ck = tinst(KFAPZN_H, m), tinst(KFAPZN_C, m)
                assert Ck == "%s = %s" % (KIa(KB(CKT, Pp, NJK), "g0", X), R4), Ck[:300]
                facts = {"s e. %s" % D1: Ls(L(sD, "s e. %s" % D1), "s e. %s" % D1), "S = %s" % SGs: Ls(L(sS, "S = %s" % SGs), "S = %s" % SGs), "%s e. %s" % (X, D3): Ls(Xl, "%s e. %s" % (X, D3)),
                         "g0 e. %s" % D2: gD, "%s e. _om" % Pp: Ls(L(ppO, om(Pp)), om(Pp)), "Z e. %s" % D2: Ls(L(zD2, "Z e. %s" % D2), "Z e. %s" % D2), "%s e. _om" % NJK: Ls(njkO, om(NJK)), SH("g0", NJK): shz}
                kf = kasm.apply(p, cs, "kfapzn", Hk, Ck, facts)
                k0, _ = eq_sub(p, cs, Ls(de, "%s = %s" % (DM(E, k), KB(CKT, Pp, NJK))), DM(E, k), KB(CKT, Pp, NJK), KIa(DM(E, k), "g0", X))
                r = cs.st("eqtrd", [k0, kf], "%s = %s" % (KIa(DM(E, k), "g0", X), R4))
                return p.st("ex", [r], "( %s -> ( %s -> %s = %s ) )" % (cq.H, SHIg, KIa(DM(E, k), "g0", X), R4))
            return ral_intro(p, cc, "a", "g0", D2, lambda av: "( %s -> %s = %s )" % (SHI(av, k), KIa(DM(E, k), av, X), R4), pv)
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
    A1c = lambda cv: "A. a e. %s A. b e. %s ( ( A. y e. %s ( a ` y ) = ( b ` y ) /\\ %s /\\ %s ) -> %s = %s )" % (D2, D2, cv, SHI("a", cv), SHI("b", cv), KIa(DM(E, cv), "a", "U"), KIa(DM(E, cv), "b", "V"))
    assert A1J == "A. c e. ( %s \\ X ) %s" % (F, A1c("c")), A1J[:300]
    PAGf = lambda a_, b_, k: "A. w e. %s ( %s ` ( ( %s +o %s ) +o w ) ) = ( %s ` ( ( %s +o %s ) +o w ) )" % (Pp, a_, k, NJ, b_, k, NJ)

    def pag(cc, ch, a_, b_, k, kl, sa, sb):
        """( cc.H -> PAGf ( a_ , b_ , k ) ) from SHI ( a_ , k ) and SHI ( b_ , k )"""
        assert "v1" not in cc.H.split()
        jn = cc.st("syl2anc", [up(p, sN, om(NF), ch), up(p, sJ, "J e. _om", ch), p.st("nnacom", [], "( ( %s e. _om /\\ J e. _om ) -> %s = %s )" % (NF, NJ, JN))], "%s = %s" % (NJ, JN))
        kj = cc.st("oveq2d", [jn], "( %s +o %s ) = ( %s +o %s )" % (k, NJ, k, JN))

        def pv(cv):
            Lv = lambda lab, st: up(p, lab, st, [cc.H, cv.H])
            vP = cv.get("v1 e. %s" % Pp)
            vO = cv.st("syl2anc", [vP, up(p, ppO, om(Pp), ch + [cv.H]), p.st("elnn", [], "( ( v1 e. %s /\\ %s e. _om ) -> v1 e. _om )" % (Pp, Pp))], "v1 e. _om")
            kv = cv.st("oveq1d", [Lv(kj, "( %s +o %s ) = ( %s +o %s )" % (k, NJ, k, JN))], "( ( %s +o %s ) +o v1 ) = ( ( %s +o %s ) +o v1 )" % (k, NJ, k, JN))

            def side(r_, sl):
                e1 = cv.st("fveq2d", [kv], "( %s ` ( ( %s +o %s ) +o v1 ) ) = ( %s ` ( ( %s +o %s ) +o v1 ) )" % (r_, k, NJ, r_, k, JN))
                e2 = rsp_at(p, cv, "w", "v1", "_om", lambda w: "( %s ` ( ( %s +o %s ) +o %s ) ) = ( Z ` %s )" % (r_, k, JN, w, w), Lv(sl, SHI(r_, k)), vO)
                return cv.st("eqtrd", [e1, e2], "( %s ` ( ( %s +o %s ) +o v1 ) ) = ( Z ` v1 )" % (r_, k, NJ))
            return cv.st("eqtr4d", [side(a_, sa), side(b_, sb)], "( %s ` ( ( %s +o %s ) +o v1 ) ) = ( %s ` ( ( %s +o %s ) +o v1 ) )" % (a_, k, NJ, b_, k, NJ))
        return ral_intro(p, cc, "w", "v1", Pp, lambda w: "( %s ` ( ( %s +o %s ) +o %s ) ) = ( %s ` ( ( %s +o %s ) +o %s ) )" % (a_, k, NJ, w, b_, k, NJ, w), pv)

    def pa1(c2):
        A1a = lambda av: "A. b e. %s ( ( A. y e. t1 ( %s ` y ) = ( b ` y ) /\\ %s /\\ %s ) -> %s = %s )" % (D2, av, SHI(av, "t1"), SHI("b", "t1"), KIa(DM(E, "t1"), av, "U"), KIa(DM(E, "t1"), "b", "V"))

        def pg(c3):
            A1b = lambda bv: "( ( A. y e. t1 ( g0 ` y ) = ( %s ` y ) /\\ %s /\\ %s ) -> %s = %s )" % (bv, SHI("g0", "t1"), SHI(bv, "t1"), KIa(DM(E, "t1"), "g0", "U"), KIa(DM(E, "t1"), bv, "V"))

            def ph(c4):
                AG = "A. y e. t1 ( g0 ` y ) = ( h0 ` y )"
                c5 = Ctx(p, (c4.t, (AG, SHI("g0", "t1"), SHI("h0", "t1"))))
                ch = [c.H, c2.H, c3.H, c4.H, c5.H]
                L = lambda lab, st: up(p, lab, st, ch)
                tX = c5.get("t1 e. ( %s \\ X )" % F)
                tF = c5.st("syl", [tX, p.st("eldifi", [], "( t1 e. ( %s \\ X ) -> t1 e. %s )" % (F, F))], "t1 e. %s" % F)
                tO = elnn(c5, "t1", tF, F, L(sF, om(F)))
                X0 = DM(CpP, "t1")
                LX = LIFT(X0, NJ, "t1")
                z2t = rsp_at(p, c5, "k", "t1", F, lambda kk: "%s = %s" % (DM(E, kk), LIFT(DM(CpP, kk), NJ, kk)), L(z2, ZN2R), tF)
                cl = rsp_at(p, c5, "c", "t1", F, lambda cv: "( %s e. KEx /\\ ( ( KCl ` %s ) ` ( %s +o %s ) ) = 1o )" % (DM(CpP, cv), DM(CpP, cv), cv, Pp), L(g(CLS), CLS), tF)
                x0K = c5.st("simpld", [cl], "%s e. KEx" % X0)
                nm = rsp_at(p, c5, "c", "t1", "( %s \\ X )" % F, lambda cv: "( ( KNm ` %s ) ` Y ) = 1o" % DM(CpP, cv), L(g(NMS), NMS), tX)
                pg_ = pag(c5, ch, "g0", "h0", "t1", tO, c5.get(SHI("g0", "t1")), c5.get(SHI("h0", "t1")))
                mag = {"A": X0, "N": NJ, "K": "t1", "M": Pp, "R": "g0", "Q": "h0", "S": "s", "T": "U"}
                ag = kasm.apply(p, c5, "kiliftagp", tinst(KILIFTAGP_H, mag), tinst(KILIFTAGP_C, mag),
                                {"%s e. KEx" % X0: x0K, om(NJ): L(njO, om(NJ)), "t1 e. _om": tO, "( ( KCl ` %s ) ` ( t1 +o %s ) ) = 1o" % (X0, Pp): c5.st("simprd", [cl], "( ( KCl ` %s ) ` ( t1 +o %s ) ) = 1o" % (X0, Pp)),
                                 om(Pp): L(ppO, om(Pp)), AG: c5.get(AG), PAGf("g0", "h0", "t1"): pg_})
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
    DA = lambda k, X, av: "A. a e. %s ( %s -> %s = %s )" % (D2, SHI("a", k), KIa(DM(E, k), "a", X), av)
    A2c = lambda cv: "A. a e. %s A. b e. %s ( ( %s /\\ %s ) -> A. x e. ( %s i^i LW ) %s e. ( %s i^i LW ) )" % (D2, D2, SHI("a", cv), SHI("b", cv), KIa(DM(E, cv), "a", "U"), KTW("x"), KIa(DM(E, cv), "b", "V"))
    assert A2J == "A. c e. X %s" % A2c("c"), A2J[:300]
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
        HMA = "A. h' e. %s %s e. %s" % (AX("U", TG1), KTW("h'"), AX("V", TG1))
        hma = c2.st("mpd", [nN, hm], HMA)
        A2a = lambda av: "A. b e. %s ( ( %s /\\ %s ) -> A. x e. ( %s i^i LW ) %s e. ( %s i^i LW ) )" % (D2, SHI(av, "t1"), SHI("b", "t1"), KIa(DM(E, "t1"), av, "U"), KTW("x"), KIa(DM(E, "t1"), "b", "V"))

        def pg(c3):
            A2x0 = lambda bv: "A. x e. ( %s i^i LW ) %s e. ( %s i^i LW )" % (KIa(DM(E, "t1"), "g0", "U"), KTW("x"), KIa(DM(E, "t1"), bv, "V"))
            A2b = lambda bv: "( ( %s /\\ %s ) -> %s )" % (SHI("g0", "t1"), SHI(bv, "t1"), A2x0(bv))

            def ph(c4):
                c4s = Ctx(p, (c4.t, (SHI("g0", "t1"), SHI("h0", "t1"))))
                ch4 = [c2.H, c3.H, c4.H, c4s.H]
                L4 = lambda lab, st: up(p, lab, st, ch4)
                RU, RV = AXA("U", TG1), AXA("V", TG1)
                du0 = rsp_at(p, c4s, "a", "g0", D2, lambda av: "( %s -> %s = %s )" % (SHI(av, "t1"), KIa(DM(E, "t1"), av, "U"), RU), L4(dU, DA("t1", "U", RU)), c4s.get("g0 e. %s" % D2))
                du = c4s.st("mpd", [c4s.get(SHI("g0", "t1")), du0], "%s = %s" % (KIa(DM(E, "t1"), "g0", "U"), RU))
                dv0 = rsp_at(p, c4s, "a", "h0", D2, lambda av: "( %s -> %s = %s )" % (SHI(av, "t1"), KIa(DM(E, "t1"), av, "V"), RV), L4(dV, DA("t1", "V", RV)), c4s.get("h0 e. %s" % D2))
                dv = c4s.st("mpd", [c4s.get(SHI("h0", "t1")), dv0], "%s = %s" % (KIa(DM(E, "t1"), "h0", "V"), RV))
                iu = c4s.st("ineq1d", [du], "( %s i^i LW ) = %s" % (KIa(DM(E, "t1"), "g0", "U"), AX("U", TG1)))
                iv = c4s.st("ineq1d", [dv], "( %s i^i LW ) = %s" % (KIa(DM(E, "t1"), "h0", "V"), AX("V", TG1)))
                A2x = lambda xv: "%s e. ( %s i^i LW )" % (KTW(xv), KIa(DM(E, "t1"), "h0", "V"))

                def pu(c5):
                    L5 = lambda lab, st: up(p, lab, st, [c4s.H, c5.H])
                    uI = c5.st("eleqtrd", [c5.get("u1 e. ( %s i^i LW )" % KIa(DM(E, "t1"), "g0", "U")), L5(iu, "( %s i^i LW ) = %s" % (KIa(DM(E, "t1"), "g0", "U"), AX("U", TG1)))], "u1 e. %s" % AX("U", TG1))
                    kt = rsp_at(p, c5, "h'", "u1", AX("U", TG1), lambda hv: "%s e. %s" % (KTW(hv), AX("V", TG1)), L5(L4(hma, HMA), HMA), uI)
                    return c5.st("eleqtrrd", [kt, L5(iv, "( %s i^i LW ) = %s" % (KIa(DM(E, "t1"), "h0", "V"), AX("V", TG1)))], A2x("u1"))
                ax = ral_intro(p, c4s, "x", "u1", "( %s i^i LW )" % KIa(DM(E, "t1"), "g0", "U"), A2x, pu)
                return p.st("ex", [ax], "( %s -> %s )" % (c4.H, A2b("h0")))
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
    IHRc = lambda cv: ("( ( ( W ` %s ) e. X -> ( -. ( Q ` %s ) e. N /\\ A. a e. %s ( %s -> %s = %s ) ) ) /\\ ( -. ( W ` %s ) e. X -> ( Q ` %s ) e. N ) )"
                       % (cv, cv, D2, SHI("a", "( W ` %s )" % cv), KIa(DMk_("( W ` %s )" % cv), "a", "U"), AXA("U", "( Q ` %s )" % cv), cv, cv))
    assert IHRJ == "A. c e. %s %s" % (HF, IHRc("c"))

    def pih(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        d = ihf(c2, ch2)
        r1 = d["r1"]
        AE = "( A +o %s )" % r1
        de, tgN, dU, dV, IT = fdom(c2, ch2, AE, d["arF"], d["arO"], r1, d["r1R"], c2.st("eqidd", [], "%s = %s" % (AE, AE)))
        RU = AXA("U", TGr(r1))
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
    CTZJ = lambda X: "( KAw ` <. ( ( %s ` %s ) ` S ) , <. %s , Z >. >. )" % (X, Ks(J), Pp)
    CDb = lambda av, X: "%s = ( ( %s ` %s ) \" { ( KAw ` <. %s , <. %s , %s >. >. ) } )" % (KIa(BD(E, HH), av, X), av, POS, CTZJ(X), F, SHn(av))
    CDc = lambda av: "( %s /\\ %s )" % (CDb(av, "U"), CDb(av, "V"))
    SHZHJ = lambda av: "A. w e. _om ( %s ` ( ( %s +o %s ) +o w ) ) = ( Z ` w )" % (av, HH, JN)
    CDi = lambda av: "( %s -> %s )" % (SHZHJ(av), CDc(av))
    assert CDJ == "A. a e. %s %s" % (D2, CDi("a")), (CDJ[:300], CDi("a")[:300])
    RESR = tinst(RESz, mR)
    I4 = "( ( ( %s +o J ) +o R ) +o %s )" % (F, MOFF(Os(J)))
    HD4 = "<. (/) , %s >." % I4
    BASER = "( ( ( %s +o J ) +o %s ) +o R )" % (F, NF)
    INNER = BA(ICp, BASER, Pp)
    BAR = BA(INNER, "R", F)
    assert RESR == "<. 3o , <. %s , %s >. >." % (HD4, BAR), RESR[:400]
    moO = g(om(MOFF(Os(J))))
    i4e = Arith(p, c, {F: sF, "J": sJ, "R": rO, MOFF(Os(J)): moO}).eq(I4, POS)
    bse = Arith(p, c, {F: sF, "J": sJ, "R": rO, NF: sN}).eq("( %s +o %s )" % (HH, JN), BASER)
    baseO = Arith(p, c, {F: sF, "J": sJ, "R": rO, NF: sN}).mem(BASER)
    kh_ = c.st("syl2anc", [sF, rO, p.st("ksbadd", [], "( ( %s e. _om /\\ R e. _om ) -> ( KSb ` <. %s , %s >. ) = R )" % (F, HH, F))], "( KSb ` <. %s , %s >. ) = R" % (HH, F))

    def pcd(c2):
        cs = Ctx(p, (c2.t, SHZHJ("g0")))
        ch2 = [c.H, c2.H, cs.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        gD = cs.get("g0 e. %s" % D2)
        shb, SHB_ = rw(p, cs, cs.get(SHZHJ("g0")), SHZHJ("g0"), L2(bse, "( %s +o %s ) = %s" % (HH, JN, BASER)), "( %s +o %s )" % (HH, JN), BASER)
        assert SHB_ == SH("g0", BASER)

        def one(X, Xl):
            V3 = "( s e. %s /\\ g0 e. %s /\\ %s e. %s )" % (D1, D2, X, D3)
            v3 = cs.st("3jca", [L2(sD, "s e. %s" % D1), gD, L2(Xl, "%s e. %s" % (X, D3))], V3)
            k0, _ = eq_sub(p, cs, L2(z4, ZN4R), BD(E, HH), RESR, KIa(BD(E, HH), "g0", X))
            IM = "( %s \" { %s } )" % (KIa(HD4, "g0", X), KIa(BAR, "g0", X))
            k1 = cs.st("syl", [v3, p.st("kiat", [p.st("opex", [], "%s e. _V" % HD4), p.st("fvex", [], "%s e. _V" % BAR)], "( %s -> %s = %s )" % (V3, KIa(RESR, "g0", X), IM))], "%s = %s" % (KIa(RESR, "g0", X), IM))
            k2 = cs.st("syl", [v3, p.st("kibt", [p.st("ovex", [], "%s e. _V" % I4)], "( %s -> %s = ( g0 ` %s ) )" % (V3, KIa(HD4, "g0", X), I4))], "%s = ( g0 ` %s )" % (KIa(HD4, "g0", X), I4))
            WR = "( w e. _om |-> ( g0 ` ( R +o w ) ) )"
            KBA = "A. i e. _om A. r e. %s %s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( r ` ( i +o w ) ) ) >. >. )" % (D2, KIg("( ( KBa ` <. %s , %s >. ) ` i )" % (INNER, F), "r", X, "s"), KIg(INNER, "r", X, "s"), F)
            kb0 = cs.st("sylc", [L2(sF, om(F)), cs.st("jca", [L2(sD, "s e. %s" % D1), L2(Xl, "%s e. %s" % (X, D3))], "( s e. %s /\\ %s e. %s )" % (D1, X, D3)),
                                    p.st("kiba", [p.st("fvex", [], "%s e. _V" % INNER)], "( %s e. _om -> ( ( s e. %s /\\ %s e. %s ) -> %s ) )" % (F, D1, X, D3, KBA))], KBA)
            kb1 = rsp_at(p, cs, "i", "R", "_om", lambda iv: "A. r e. %s %s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( r ` ( %s +o w ) ) ) >. >. )" % (D2, KIg("( ( KBa ` <. %s , %s >. ) ` %s )" % (INNER, F, iv), "r", X, "s"), KIg(INNER, "r", X, "s"), F, iv), kb0, L2(rO, "R e. _om"))
            kb2 = rsp_at(p, cs, "r", "g0", D2, lambda rv: "%s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( %s ` ( R +o w ) ) ) >. >. )" % (KIg(BAR, rv, X, "s"), KIg(INNER, rv, X, "s"), F, rv), kb1, gD)
            m = {"Y": "( %s ` J )" % CSs, "R": "g0", "X": X, "K": BASER}
            Hk, Ck = tinst(KFAPZN_H, m), tinst(KFAPZN_C, m)
            assert Ck == "%s = %s" % (KIa(INNER, "g0", X), CTZJ(X)), Ck[:300]
            facts = {"s e. %s" % D1: L2(sD, "s e. %s" % D1), "S = %s" % SGs: L2(sS, "S = %s" % SGs), "%s e. %s" % (X, D3): L2(Xl, "%s e. %s" % (X, D3)), "g0 e. %s" % D2: gD,
                     "%s e. _om" % Pp: L2(ppO, om(Pp)), "Z e. %s" % D2: L2(zD2, "Z e. %s" % D2), "%s e. _om" % BASER: L2(baseO, om(BASER)), SH("g0", BASER): shb}
            kf = kasm.apply(p, cs, "kfapzn", Hk, Ck, facts)
            KA0 = "( KAw ` <. %s , <. %s , %s >. >. )" % (KIa(INNER, "g0", X), F, WR)
            ka1, KA1 = eq_sub(p, cs, kf, KIa(INNER, "g0", X), CTZJ(X), KA0)
            ka2, KA2 = eq_sub(p, cs, cs.st("eqcomd", [L2(kh_, "( KSb ` <. %s , %s >. ) = R" % (HH, F))], "R = ( KSb ` <. %s , %s >. )" % (HH, F)), "R", "( KSb ` <. %s , %s >. )" % (HH, F), KA1)
            k3 = cs.st("3eqtrd", [kb2, ka1, ka2], "%s = %s" % (KIa(BAR, "g0", X), KA2))
            k4 = cs.st("imaeq12d", [cs.st("eqtrd", [k2, cs.st("fveq2d", [L2(i4e, "%s = %s" % (I4, POS))], "( g0 ` %s ) = ( g0 ` %s )" % (I4, POS))], "%s = ( g0 ` %s )" % (KIa(HD4, "g0", X), POS)),
                                    cs.st("sneqd", [k3], "{ %s } = { %s }" % (KIa(BAR, "g0", X), KA2))], "%s = ( ( g0 ` %s ) \" { %s } )" % (IM, POS, KA2))
            return cs.st("3eqtrd", [k0, k1, k4], CDb("g0", X))
        r = cs.st("jca", [one("U", uD), one("V", vD)], CDc("g0"))
        return p.st("ex", [r], "( %s -> %s )" % (c2.H, CDi("g0")))
    cd = ral_intro(p, c, "a", "g0", D2, CDi, pcd)
    leaves = {"%s e. KEx" % E: eK, "%s e. _om" % HH: hO, KPSoJ: kpo, "%s C_ %s" % (F, HH): fH, A1J: a1, A2J: a2, B1J: b1, PQJ: pqa, IHRJ: iha, CDJ: cd}
    kasm.build(p, c, PCt, leaves)
    p.done()


if __name__ == "__main__":
    gen_kpcjwp()
    open("k106d.msrc", "w").write("\n".join(kh.L) + "\n")
