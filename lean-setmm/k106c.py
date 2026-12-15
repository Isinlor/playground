#!/usr/bin/env python3
"""v3 (k106, third part): two helpers for the minor premises' facts with
parameters.  kiliftagp: a lifted term ` LIFT ( A , N , K ) ` whose term is
closed at ` K +o M ` (the fields before it and ` M ` parameters) takes the
same value at valuations agreeing below ` K ` and at the parameters'
positions ` ( K +o N ) +o w ` , ` w e. M ` (k75c's ` kiliftag ` ,
` kilift ` , ` kiclo ` ).  kfapzn: k105e's ` kfapz ` for any constant
` <. 2o , <. ( 1st ` Y ) , us >. >. ` (a constructor's as well as a
former's).  Writes k106c.msrc."""
import kh
from kh import P
from kind import Ctx
from karith import Arith
from k13b import up
from k13c import rsp_at
from k63a import D1, D2, D3
from k41h import USp, Pp
from k72a import KB, KLO
from k105b import SGs, KIv, SH, ZP
del kh.L[:]

NMY = "( 1st ` Y )"
ICn = "<. 2o , <. %s , %s >. >." % (NMY, USp)
KFAPZN_H = (("s e. %s" % D1, "S = %s" % SGs), ("X e. %s" % D3, "R e. %s" % D2), (ZP, ("K e. _om", SH("R", "K"))))
KFAPZN_C = "%s = ( KAw ` <. ( ( X ` %s ) ` S ) , <. %s , Z >. >. )" % (KIv(KB(ICn, Pp, "K"), "R", "X"), NMY, Pp)

KIg = lambda e, r, X, s="S": "( ( KI ` %s ) ` <. %s , <. %s , %s >. >. )" % (e, s, r, X)
RPv = lambda r: "( v e. _om |-> ( %s ` if ( v e. K , v , ( N +o v ) ) ) )" % r
LA = "( ( KLift ` A ) ` <. N , K >. )"
PAG = "A. w e. M ( R ` ( ( K +o N ) +o w ) ) = ( Q ` ( ( K +o N ) +o w ) )"
KILIFTAGP_H = (("A e. KEx", "N e. _om", "K e. _om"), (("( ( KCl ` A ) ` ( K +o M ) ) = 1o", "M e. _om"), ("A. y e. K ( R ` y ) = ( Q ` y )", PAG)), ("S e. %s" % D1, ("R e. %s" % D2, "Q e. %s" % D2), "T e. %s" % D3))
KILIFTAGP_C = "%s = %s" % (KIg(LA, "R", "T"), KIg(LA, "Q", "T"))


def gen_kiliftagp():
    p = P("kiliftagp", "A lifted term closed after its cut point and ` M ` more positions takes the same value at valuations agreeing below the cut point and at those ` M ` positions after the lift.")
    c = Ctx(p, KILIFTAGP_H)
    g = c.get
    aK, nO, kO, mO, sD, tD = g("A e. KEx"), g("N e. _om"), g("K e. _om"), g("M e. _om"), g("S e. %s" % D1), g("T e. %s" % D3)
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

    KM = "( K +o M )"
    kmO = c.st("syl2anc", [kO, mO, p.st("nnacl", [], "( ( K e. _om /\\ M e. _om ) -> %s e. _om )" % KM)], "%s e. _om" % KM)
    co = Ctx(p, (c.t, "o e. %s" % KM))
    Lo = lambda lab, st: up(p, lab, st, [c.H, co.H])
    oKM = co.get("o e. %s" % KM)
    oO = co.st("syl2anc", [oKM, Lo(kmO, "%s e. _om" % KM), p.st("elnn", [], "( ( o e. %s /\\ %s e. _om ) -> o e. _om )" % (KM, KM))], "o e. _om")
    IFo = "if ( o e. K , o , ( N +o o ) )"

    def ev(cc, r, oOl):
        V_ = "( %s ` %s )" % (r, IFo)
        return cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (RPv(r), RPv(r))), p.st("!cong", [], "( v = o -> ( %s ` if ( v e. K , v , ( N +o v ) ) ) = %s )" % (r, V_)), oOl,
                                 cc.st("a1i", [p.st("fvex", [], "%s e. _V" % V_)], "%s e. _V" % V_)], "( %s ` o ) = %s" % (RPv(r), V_))
    GOAL = "( %s ` o ) = ( %s ` o )" % (RPv("R"), RPv("Q"))
    # o below the cut point
    c1 = Ctx(p, (co.t, "o e. K"))
    L1 = lambda lab, st: up(p, lab, st, [co.H, c1.H])
    L1c = lambda lab, st: up(p, lab, st, [c.H, co.H, c1.H])
    oK = c1.get("o e. K")
    ag = rsp_at(p, c1, "y", "o", "K", lambda y: "( R ` %s ) = ( Q ` %s )" % (y, y), L1c(g("A. y e. K ( R ` y ) = ( Q ` y )"), "A. y e. K ( R ` y ) = ( Q ` y )"), oK)
    ift = c1.st("iftrued", [oK], "%s = o" % IFo)
    eR = c1.st("eqtrd", [ev(c1, "R", L1(oO, "o e. _om")), c1.st("fveq2d", [ift], "( R ` %s ) = ( R ` o )" % IFo)], "( %s ` o ) = ( R ` o )" % RPv("R"))
    eQ = c1.st("eqtrd", [ev(c1, "Q", L1(oO, "o e. _om")), c1.st("fveq2d", [ift], "( Q ` %s ) = ( Q ` o )" % IFo)], "( %s ` o ) = ( Q ` o )" % RPv("Q"))
    r1 = c1.st("3eqtr4d", [ag, eR, eQ], GOAL)
    # o among the M positions after the cut point
    c2 = Ctx(p, (co.t, "-. o e. K"))
    L2 = lambda lab, st: up(p, lab, st, [co.H, c2.H])
    L2c = lambda lab, st: up(p, lab, st, [c.H, co.H, c2.H])
    noK = c2.get("-. o e. K")
    WW = "( KSb ` <. o , K >. )"
    kg = c2.st("syl3anc", [L2c(kO, "K e. _om"), L2(oO, "o e. _om"), noK, p.st("ksbge", [], "( ( K e. _om /\\ o e. _om /\\ -. o e. K ) -> ( %s e. _om /\\ ( K +o %s ) = o ) )" % (WW, WW))],
               "( %s e. _om /\\ ( K +o %s ) = o )" % (WW, WW))
    wO, kw = c2.st("simpld", [kg], "%s e. _om" % WW), c2.st("simprd", [kg], "( K +o %s ) = o" % WW)
    wM = c2.st("mpbird", [c2.st("eqeltrd", [kw, L2(oKM, "o e. %s" % KM)], "( K +o %s ) e. %s" % (WW, KM)),
                          c2.st("syl3anc", [wO, L2c(mO, "M e. _om"), L2c(kO, "K e. _om"), p.st("nnaord", [], "( ( %s e. _om /\\ M e. _om /\\ K e. _om ) -> ( %s e. M <-> ( K +o %s ) e. %s ) )" % (WW, WW, WW, KM))],
                                  "( %s e. M <-> ( K +o %s ) e. %s )" % (WW, WW, KM))], "%s e. M" % WW)
    pa = rsp_at(p, c2, "w", WW, "M", lambda w: "( R ` ( ( K +o N ) +o %s ) ) = ( Q ` ( ( K +o N ) +o %s ) )" % (w, w), L2c(g(PAG), PAG), wM)
    POS = "( ( K +o N ) +o %s )" % WW
    ar = Arith(p, c2, {"K": L2c(kO, "K e. _om"), "N": L2c(nO, "N e. _om"), WW: wO})
    a1 = ar.eq("( N +o ( K +o %s ) )" % WW, POS)
    no = c2.st("oveq2d", [kw], "( N +o ( K +o %s ) ) = ( N +o o )" % WW)
    po = c2.st("eqtr3d", [a1, no], "%s = ( N +o o )" % POS)
    iff = c2.st("iffalsed", [noK], "%s = ( N +o o )" % IFo)

    def side(r):
        return c2.st("eqtrd", [ev(c2, r, L2(oO, "o e. _om")), c2.st("fveq2d", [c2.st("eqtr4d", [iff, po], "%s = %s" % (IFo, POS))], "( %s ` %s ) = ( %s ` %s )" % (r, IFo, r, POS))],
                     "( %s ` o ) = ( %s ` %s )" % (RPv(r), r, POS))
    r2 = c2.st("3eqtr4d", [pa, side("R"), side("Q")], GOAL)
    ago = p.st("pm2.61dan", [r1, r2], "( %s -> %s )" % (co.H, GOAL))
    agr = p.st("ralrimiva", [ago], "( %s -> A. o e. %s %s )" % (c.H, KM, GOAL))
    CL = "( ( A e. KEx /\\ S e. %s /\\ T e. %s ) /\\ ( %s e. _om /\\ %s e. %s /\\ %s e. %s ) /\\ ( ( ( KCl ` A ) ` %s ) = 1o /\\ A. o e. %s %s ) )" % (D1, D3, KM, RPv("R"), D2, RPv("Q"), D2, KM, KM, GOAL)
    cl = c.st("syl3anc", [c.st("3jca", [aK, sD, tD], "( A e. KEx /\\ S e. %s /\\ T e. %s )" % (D1, D3)), c.st("3jca", [kmO, rpd("R"), rpd("Q")], "( %s e. _om /\\ %s e. %s /\\ %s e. %s )" % (KM, RPv("R"), D2, RPv("Q"), D2)),
                          c.st("jca", [g("( ( KCl ` A ) ` %s ) = 1o" % KM), agr], "( ( ( KCl ` A ) ` %s ) = 1o /\\ A. o e. %s %s )" % (KM, KM, GOAL)),
                          p.st("kiclo", [], "( %s -> %s = %s )" % (CL, KIg("A", RPv("R"), "T"), KIg("A", RPv("Q"), "T")))], "%s = %s" % (KIg("A", RPv("R"), "T"), KIg("A", RPv("Q"), "T")))
    c.st("3eqtr4d", [cl, lift("R"), lift("Q")], KILIFTAGP_C)
    p.done()


def gen_kfapzn():
    p = P("kfapzn", "With parameters, a constant applied to the parameters' bound variables takes, at a valuation whose shift by the start is the parameters' valuation ` Z ` , the constant's value applied to ` Z ` .")
    c = Ctx(p, KFAPZN_H)
    g = c.get
    sD, xD, rD = g("s e. %s" % D1), g("X e. %s" % D3), g("R e. %s" % D2)
    pO, zD, kO, sh = g(ZP[0]), g(ZP[1]), g("K e. _om"), g(SH("R", "K"))
    IC = ICn
    V3 = "( s e. %s /\\ R e. %s /\\ X e. %s )" % (D1, D2, D3)
    v3 = c.st("3jca", [sD, rD, xD], V3)
    SHF = "( w e. _om |-> ( R ` ( K +o w ) ) )"
    K2 = lambda i, r: "%s = ( KAw ` <. %s , <. %s , ( w e. _om |-> ( %s ` ( %s +o w ) ) ) >. >. )" % (KIv(KB(IC, Pp, i), r, "X"), KIv(IC, r, "X"), Pp, r, i)
    SX = "( s e. %s /\\ X e. %s )" % (D1, D3)
    ALL = "A. i e. _om A. r e. %s %s" % (D2, K2("i", "r"))
    kb = c.st("mpd", [c.st("jca", [sD, xD], SX), c.st("syl", [pO, p.st("kiba", [p.st("opex", [], "%s e. _V" % IC)], "( %s e. _om -> ( %s -> %s ) )" % (Pp, SX, ALL))], "( %s -> %s )" % (SX, ALL))], ALL)
    k2a = rsp_at(p, c, "i", "K", "_om", lambda i: "A. r e. %s %s" % (D2, K2(i, "r")), kb, kO)
    k2 = rsp_at(p, c, "r", "R", D2, lambda r: K2("K", r), k2a, rD)
    usV = p.st("elexi", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. _V" % USp)
    k3 = c.st("syl", [v3, p.st("kict", [p.st("fvex", [], "%s e. _V" % NMY), usV], "( %s -> %s = ( ( X ` %s ) ` %s ) )" % (V3, KIv(IC, "R", "X"), NMY, SGs))],
              "%s = ( ( X ` %s ) ` %s )" % (KIv(IC, "R", "X"), NMY, SGs))
    k4 = c.st("fveq2d", [c.st("eqcomd", [g("S = %s" % SGs)], "%s = S" % SGs)], "( ( X ` %s ) ` %s ) = ( ( X ` %s ) ` S )" % (NMY, SGs, NMY))
    XS = "( ( X ` %s ) ` S )" % NMY
    k34 = c.st("eqtrd", [k3, k4], "%s = %s" % (KIv(IC, "R", "X"), XS))
    k5 = c.st("fveq2d", [c.st("opeq1d", [k34], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (KIv(IC, "R", "X"), Pp, SHF, XS, Pp, SHF))],
              "( KAw ` <. %s , <. %s , %s >. >. ) = ( KAw ` <. %s , <. %s , %s >. >. )" % (KIv(IC, "R", "X"), Pp, SHF, XS, Pp, SHF))
    co = Ctx(p, (c.t, "o e. %s" % Pp))
    ch = [c.H, co.H]
    oO = co.st("syl2anc", [co.get("o e. %s" % Pp), up(p, pO, ZP[0], ch), p.st("elnn", [], "( ( o e. %s /\\ %s e. _om ) -> o e. _om )" % (Pp, Pp))], "o e. _om")
    f1 = co.st("syl", [oO, p.st("fvmpt", [p.st("!cong", [], "( w = o -> ( R ` ( K +o w ) ) = ( R ` ( K +o o ) ) )"), p.st("eqid", [], "%s = %s" % (SHF, SHF)), p.st("fvex", [], "( R ` ( K +o o ) ) e. _V")],
                                   "( o e. _om -> ( %s ` o ) = ( R ` ( K +o o ) ) )" % SHF)], "( %s ` o ) = ( R ` ( K +o o ) )" % SHF)
    f2 = rsp_at(p, co, "w", "o", "_om", lambda w: "( R ` ( K +o %s ) ) = ( Z ` %s )" % (w, w), up(p, sh, SH("R", "K"), ch), oO)
    AGo = "A. o e. %s ( %s ` o ) = ( Z ` o )" % (Pp, SHF)
    ag = p.st("ralrimiva", [co.st("eqtrd", [f1, f2], "( %s ` o ) = ( Z ` o )" % SHF)], "( %s -> %s )" % (c.H, AGo))
    shD = c.st("syl2anc", [rD, kO, p.st("kshncl", [], "( ( R e. %s /\\ K e. _om ) -> %s e. %s )" % (D2, SHF, D2))], "%s e. %s" % (SHF, D2))
    KWb = lambda a, b: "( KAw ` <. %s , <. %s , %s >. >. )" % (a, Pp, b)
    EXT = "A. a e. _V A. b e. %s ( A. o e. %s ( b ` o ) = ( Z ` o ) -> %s = %s )" % (D2, Pp, KWb("a", "b"), KWb("a", "Z"))
    ke = c.st("mpd", [zD, c.st("syl", [pO, p.st("kawext", [], "( %s e. _om -> ( Z e. %s -> %s ) )" % (Pp, D2, EXT))], "( Z e. %s -> %s )" % (D2, EXT))], EXT)
    ke1 = rsp_at(p, c, "a", XS, "_V", lambda a: "A. b e. %s ( A. o e. %s ( b ` o ) = ( Z ` o ) -> %s = %s )" % (D2, Pp, KWb(a, "b"), KWb(a, "Z")), ke, c.st("a1i", [p.st("fvex", [], "%s e. _V" % XS)], "%s e. _V" % XS))
    ke2 = rsp_at(p, c, "b", SHF, D2, lambda b: "( A. o e. %s ( %s ` o ) = ( Z ` o ) -> %s = %s )" % (Pp, b, KWb(XS, b), KWb(XS, "Z")), ke1, shD)
    k6 = c.st("mpd", [ag, ke2], "%s = %s" % (KWb(XS, SHF), KWb(XS, "Z")))
    c.st("3eqtrd", [k2, k5, k6], KFAPZN_C)
    p.done()


if __name__ == "__main__":
    gen_kiliftagp()
    gen_kfapzn()
    open("k106c.msrc", "w").write("\n".join(kh.L) + "\n")
