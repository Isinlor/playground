#!/usr/bin/env python3
"""Step 4b (k24, twelfth part): branches.  ` lamlinv ` : an element of
` LamL x e. A B ` is the pair of its components; ` kxtio ` : an element of
the iterated lambda of ` 1o ` over ` N ` binders is the tuple of the
valuation the ` iota ` picks; ` kvyxt ` : a branch of a label is a
recursive position paired with the tuple of the valuation ` KVy ` , which
is reached through the binders of that position's domain.
Writes k24l.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, KPS, up
from k13c import rsp_at
from k15b import R0
from k15c import lw1o
from k24a import ONE, KCU, KXT, SH, KSB, DM, UT, LB, RP, NY, VQ, BR, VY, VYbody
from k24b import Aa, Pp, Qq, Mm, Co, fo, NN, G3, G3R, KBR_H, one_fd, br_common, br_at, labs


def gen_lamlinv():
    hyp = "( x = ( 1st ` Y ) -> B = C )"
    p = P("lamlinv", "An element of ` LamL x e. A B ` is the pair of its components.", hyps=["lamlinv.1 |- " + hyp])
    LM = "LamL x e. A B"
    IU = "U_ x e. A ( { x } X. B )"
    GI = "( Y = <. ( 1st ` Y ) , ( 2nd ` Y ) >. /\\ ( ( 1st ` Y ) e. A /\\ ( 2nd ` Y ) e. C ) )"
    PT = "( Y = <. x , y >. /\\ ( x e. A /\\ y e. B ) )"
    s1 = p.st("df-laml", [], "%s = %s" % (LM, IU))
    s2 = p.st("eleq2i", [s1], "( Y e. %s <-> Y e. %s )" % (LM, IU))
    s3 = p.st("eliunxp", [], "( Y e. %s <-> E. x E. y %s )" % (IU, PT))
    vx, vy = p.st("vex", [], "x e. _V"), p.st("vex", [], "y e. _V")
    o1, o2 = p.st("op1st", [vx, vy], "( 1st ` <. x , y >. ) = x"), p.st("op2nd", [vx, vy], "( 2nd ` <. x , y >. ) = y")
    E = "Y = <. x , y >."
    f1 = p.st("eqtrdi", [p.st("fveq2", [], "( %s -> ( 1st ` Y ) = ( 1st ` <. x , y >. ) )" % E), o1], "( %s -> ( 1st ` Y ) = x )" % E)
    f2 = p.st("eqtrdi", [p.st("fveq2", [], "( %s -> ( 2nd ` Y ) = ( 2nd ` <. x , y >. ) )" % E), o2], "( %s -> ( 2nd ` Y ) = y )" % E)
    op = p.st("opeq12d", [f1, f2], "( %s -> <. ( 1st ` Y ) , ( 2nd ` Y ) >. = <. x , y >. )" % E)
    yeq = p.st("eqtr4d", [p.st("id", [], "( %s -> %s )" % (E, E)), op], "( %s -> Y = <. ( 1st ` Y ) , ( 2nd ` Y ) >. )" % E)
    bc = p.st("syl", [p.st("eqcomd", [f1], "( %s -> x = ( 1st ` Y ) )" % E), "lamlinv.1"], "( %s -> B = C )" % E)
    a1 = p.st("eleq1d", [f1], "( %s -> ( ( 1st ` Y ) e. A <-> x e. A ) )" % E)
    a2 = p.st("eleq12d", [f2, p.st("eqcomd", [bc], "( %s -> C = B )" % E)], "( %s -> ( ( 2nd ` Y ) e. C <-> y e. B ) )" % E)
    a3 = p.st("anbi12d", [a1, a2], "( %s -> ( ( ( 1st ` Y ) e. A /\\ ( 2nd ` Y ) e. C ) <-> ( x e. A /\\ y e. B ) ) )" % E)
    a4 = p.st("biimpar", [a3], "( %s -> ( ( 1st ` Y ) e. A /\\ ( 2nd ` Y ) e. C ) )" % PT)
    a5 = p.st("jca", [p.st("adantr", [yeq], "( %s -> Y = <. ( 1st ` Y ) , ( 2nd ` Y ) >. )" % PT), a4], "( %s -> %s )" % (PT, GI))
    a6 = p.st("exlimivv", [a5], "( E. x E. y %s -> %s )" % (PT, GI))
    a7 = p.st("sylbi", [s3, a6], "( Y e. %s -> %s )" % (IU, GI))
    p.st("sylbi", [s2, a7], "( Y e. %s -> %s )" % (LM, GI))
    p.done()


XTio = KXT("E", "N", "S", "R", "T")
PHio = lambda q: "B = ( %s KTu N )" % q
IO = "( iota_ q e. %s %s )" % (XTio, PHio("q"))
KXTIO_H = (("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "N")), "B e. %s" % KCU("E", "N", ONE, "S", "R", "T"))
KXTIO_C = "( %s e. %s /\\ %s )" % (IO, XTio, PHio(IO))


def gen_kxtio():
    p = P("kxtio", "An element of the iterated lambda of ` 1o ` over ` N ` binders is the tuple of the valuation the ` iota ` picks, which is reached through the binders.")
    c = Ctx(p, KXTIO_H)
    g = c.get
    sS, sR, sT, eK, nN, kp, bC = g("S e. %s" % D1), g("R e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("N e. _om"), g(KPS("E", "N")), g("B e. %s" % KCU("E", "N", ONE, "S", "R", "T"))
    f0 = p.st("fmpti", [p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("a1i", [lw1o(p)], "( h e. %s -> 1o e. LW )" % D2)], "%s : %s --> LW" % (ONE, D2))
    m0 = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                        p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, ONE, FD, ONE, D2))],
              "( %s e. %s <-> %s : %s --> LW )" % (ONE, FD, ONE, D2))
    ofd = c.st("a1i", [p.st("mpbir", [f0, m0], "%s e. %s" % (ONE, FD))], "%s e. %s" % (ONE, FD))
    c2 = Ctx(p, (c.t, "q e. %s" % D2))
    fv1 = c2.st("syl", [c2.get("q e. %s" % D2), p.st("fvmpt", [p.st("!cong", [], "( h = q -> 1o = 1o )"), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                                   "( q e. %s -> ( %s ` q ) = 1o )" % (D2, ONE))], "( %s ` q ) = 1o" % ONE)
    ss1 = c2.st("eqsstrd", [fv1, c2.st("a1i", [p.st("ssid", [], "1o C_ 1o")], "1o C_ 1o")], "( %s ` q ) C_ 1o" % ONE)
    al1 = p.st("ralrimiva", [ss1], "( %s -> A. q e. %s ( %s ` q ) C_ 1o )" % (c.H, D2, ONE))
    BODY = lambda e, r: "( %s -> A. z e. %s E. q e. %s ( z = ( q KTu N ) /\\ (/) e. ( %s ` q ) ) )" % (KPS(e, "N"), KCU(e, "N", ONE, "S", r, "T"), KXT(e, "N", "S", r, "T"), ONE)
    CT = "( ( S e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o ) )" % (D1, D3, ONE, FD, D2, ONE)
    ki = p.st("kcuinv", [], "( N e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (CT, D2, BODY("e", "r")))
    ct = c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), c.st("jca", [ofd, al1], "( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o )" % (ONE, FD, D2, ONE))], CT)
    al = c.st("sylc", [nN, ct, ki], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (BODY("e", "r"), BODY("E", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (BODY("E", "r"), BODY("E", "R")))],
               "( ( E e. KEx /\\ R e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, BODY("e", "r"), BODY("E", "R")))
    b1 = c.st("sylc", [c.st("jca", [eK, sR], "( E e. KEx /\\ R e. %s )" % D2), al, r2], BODY("E", "R"))
    b2 = c.st("mpd", [kp, b1], "A. z e. %s E. q e. %s ( z = ( q KTu N ) /\\ (/) e. ( %s ` q ) )" % (KCU("E", "N", ONE, "S", "R", "T"), XTio, ONE))
    PHz = lambda z: "E. q e. %s ( %s = ( q KTu N ) /\\ (/) e. ( %s ` q ) )" % (XTio, z, ONE)
    ex1 = rsp_at(p, c, "z", "B", KCU("E", "N", ONE, "S", "R", "T"), PHz, b2, bC)
    ex2 = c.st("syl", [ex1, p.st("reximi", [p.st("simpl", [], "( ( %s /\\ (/) e. ( %s ` q ) ) -> %s )" % (PHio("q"), ONE, PHio("q")))], "( %s -> E. q e. %s %s )" % (PHz("B"), XTio, PHio("q")))],
               "E. q e. %s %s" % (XTio, PHio("q")))
    # uniqueness
    c3 = Ctx(p, (c.t, ("q e. %s" % XTio, "w e. %s" % XTio)))
    c4 = Ctx(p, (c3.t, (PHio("q"), PHio("w"))))
    ch4 = [c.H, c3.H, c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    tq = c4.st("eqtr3d", [c4.get(PHio("q")), c4.get(PHio("w"))], "( q KTu N ) = ( w KTu N )")
    tj = c4.st("syl", [c4.st("jca", [c4.st("a1i", [p.st("pm3.2i", [p.st("vex", [], "q e. _V"), p.st("vex", [], "w e. _V")], "( q e. _V /\\ w e. _V )")], "( q e. _V /\\ w e. _V )"), L4(nN, "N e. _om")],
                                     "( ( q e. _V /\\ w e. _V ) /\\ N e. _om )"),
                       p.st("ktuinj", [], "( ( ( q e. _V /\\ w e. _V ) /\\ N e. _om ) -> ( ( q KTu N ) = ( w KTu N ) -> A. k e. N ( q ` k ) = ( w ` k ) ) )")],
               "( ( q KTu N ) = ( w KTu N ) -> A. k e. N ( q ` k ) = ( w ` k ) )")
    ag = c4.st("mpd", [tq, tj], "A. k e. N ( q ` k ) = ( w ` k )")
    cbv = p.st("cbvralvw", [p.st("!cong", [], "( k = j -> ( ( q ` k ) = ( w ` k ) <-> ( q ` j ) = ( w ` j ) ) )")], "( A. k e. N ( q ` k ) = ( w ` k ) <-> A. j e. N ( q ` j ) = ( w ` j ) )")
    ag2 = c4.st("sylib", [ag, cbv], "A. j e. N ( q ` j ) = ( w ` j )")
    H0 = "( ( S e. %s /\\ R e. %s /\\ T e. %s ) /\\ ( E e. KEx /\\ E e. KEx /\\ N e. _om ) /\\ ( %s /\\ %s ) )" % (D1, D2, D3, KPS("E", "N"), KPS("E", "N"))
    KX = "( ( %s /\\ ( q e. %s /\\ w e. %s /\\ A. j e. N ( q ` j ) = ( w ` j ) ) ) -> q = w )" % (H0, XTio, XTio)
    kpl = L4(kp, KPS("E", "N"))
    eKl = L4(eK, "E e. KEx")
    kx = c4.st("syl2anc", [c4.st("3jca", [c4.st("3jca", [L4(sS, "S e. %s" % D1), L4(sR, "R e. %s" % D2), L4(sT, "T e. %s" % D3)], "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)),
                                         c4.st("3jca", [eKl, eKl, L4(nN, "N e. _om")], "( E e. KEx /\\ E e. KEx /\\ N e. _om )"),
                                         c4.st("jca", [kpl, kpl], "( %s /\\ %s )" % (KPS("E", "N"), KPS("E", "N")))], H0),
                           c4.st("3jca", [up(p, c3.get("q e. %s" % XTio), "q e. %s" % XTio, [c3.H, c4.H]), up(p, c3.get("w e. %s" % XTio), "w e. %s" % XTio, [c3.H, c4.H]), ag2],
                                 "( q e. %s /\\ w e. %s /\\ A. j e. N ( q ` j ) = ( w ` j ) )" % (XTio, XTio)),
                           p.st("kxteq", [], KX)], "q = w")
    u1 = p.st("ex", [kx], "( %s -> ( ( %s /\\ %s ) -> q = w ) )" % (c3.H, PHio("q"), PHio("w")))
    u2 = p.st("ralrimivva", [u1], "( %s -> A. q e. %s A. w e. %s ( ( %s /\\ %s ) -> q = w ) )" % (c.H, XTio, XTio, PHio("q"), PHio("w")))
    eu = c.st("sylibr", [c.st("jca", [ex2, u2], "( E. q e. %s %s /\\ A. q e. %s A. w e. %s ( ( %s /\\ %s ) -> q = w ) )" % (XTio, PHio("q"), XTio, XTio, PHio("q"), PHio("w"))),
                         p.st("reu4", [p.st("!cong", [], "( q = w -> ( %s <-> %s ) )" % (PHio("q"), PHio("w")))],
                              "( E! q e. %s %s <-> ( E. q e. %s %s /\\ A. q e. %s A. w e. %s ( ( %s /\\ %s ) -> q = w ) ) )" % (XTio, PHio("q"), XTio, PHio("q"), XTio, XTio, PHio("q"), PHio("w")))],
              "E! q e. %s %s" % (XTio, PHio("q")))
    GL = lambda v: "( %s e. %s /\\ %s )" % (v, XTio, PHio(v))
    ex3 = c.st("sylib", [ex2, p.st("cbvrexvw", [p.st("!cong", [], "( q = w -> ( %s <-> %s ) )" % (PHio("q"), PHio("w")))], "( E. q e. %s %s <-> E. w e. %s %s )" % (XTio, PHio("q"), XTio, PHio("w")))],
               "E. w e. %s %s" % (XTio, PHio("w")))
    c5 = Ctx(p, ((c.t, "w e. %s" % XTio), PHio("w")))
    ch5 = [c.H, tstr((c.t, "w e. %s" % XTio)), c5.H]
    L5 = lambda lab, st: up(p, lab, st, ch5)
    wX = c5.get("w e. %s" % XTio)
    r2a = p.st("riota2", [p.st("!cong", [], "( q = w -> ( %s <-> %s ) )" % (PHio("q"), PHio("w")))], "( ( w e. %s /\\ E! q e. %s %s ) -> ( %s <-> %s = w ) )" % (XTio, XTio, PHio("q"), PHio("w"), IO))
    bw = c5.st("syl2anc", [wX, L5(eu, "E! q e. %s %s" % (XTio, PHio("q"))), r2a], "( %s <-> %s = w )" % (PHio("w"), IO))
    vw = c5.st("mpbid", [c5.get(PHio("w")), bw], "%s = w" % IO)
    bi = c5.st("syl", [vw, p.st("!cong", [], "( %s = w -> ( %s <-> %s ) )" % (IO, GL(IO), GL("w")))], "( %s <-> %s )" % (GL(IO), GL("w")))
    gw = c5.st("mpbird", [c5.st("jca", [wX, c5.get(PHio("w"))], GL("w")), bi], GL(IO))
    rl = p.st("rexlimdva", [p.st("ex", [gw], "( ( %s /\\ w e. %s ) -> ( %s -> %s ) )" % (c.H, XTio, PHio("w"), GL(IO)))], "( %s -> ( E. w e. %s %s -> %s ) )" % (c.H, XTio, PHio("w"), GL(IO)))
    c.st("mpd", [ex3, rl], GL(IO))
    p.done()


def gen_ksbkg():
    p = P("ksbkg", "The number of positions from position ` A ` on in ` N ` .")
    PH = lambda o: "( %s e. _om /\\ ( %s +o %s ) = N )" % (KSB("N", o), o, KSB("N", o))
    c = Ctx(p, ("N e. _om", "A e. N"))
    c1 = Ctx(p, "N e. _om")
    c2 = Ctx(p, (c1.t, "o e. N"))
    k = c2.st("ksbk", [], PH("o"))
    al = p.st("ralrimiva", [k], "( N e. _om -> A. o e. N %s )" % PH("o"))
    rsp_at(p, c, "o", "A", "N", PH, c.st("syl", [c.get("N e. _om"), al], "A. o e. N %s" % PH("o")), c.get("A e. N"))
    p.done()


# ------------------------------------------------------------------ kvyxt
X1 = "( 1st ` X )"
K1 = "( 1st ` Y )"
DMy = DM("D", X1, K1)
NYy = NY(DMy)
VQX = VQ("D", "S", "T", "Z", "X")
SHy = SH(VQX, KSB(fo(X1), K1))
UTt = UT("D", "T")
XTy = KXT(DMy, NYy, "S", SHy, UTt)
VYy = VY("D", "S", "T", "Z", "<. X , Y >.")
KVYXT_H = (KBR_H, "Y e. ( %s \" { X } )" % BR("D", "S", "T", "Z"))
KVYXT_C = "( ( Y = <. %s , ( 2nd ` Y ) >. /\\ %s e. %s ) /\\ ( %s e. %s /\\ ( 2nd ` Y ) = ( %s KTu %s ) ) )" % (K1, K1, RP("D", X1), VYy, XTy, VYy, NYy)


def gen_kvyxt():
    p = P("kvyxt", "A branch of a label is a recursive position paired with the tuple of the valuation ` KVy ` , which is reached through the binders of that position's domain.")
    c = Ctx(p, KVYXT_H)
    g = c.get
    com = br_common(p, c)
    L = labs(com)
    yB = g("Y e. ( %s \" { X } )" % BR("D", "S", "T", "Z"))
    from k24b import INNER
    IN = INNER("X")
    yI = c.st("eleqtrd", [yB, L["bim"]], "Y e. %s" % IN)
    INb = lambda k: KCU(DM("D", X1, k), NY(DM("D", X1, k)), ONE, "S", SH(VQX, KSB(fo(X1), k)), UTt)
    assert IN == "LamL k e. %s %s" % (RP("D", X1), INb("k"))
    li = c.st("syl", [yI, p.st("lamlinv", [p.st("!cong", [], "( k = %s -> %s = %s )" % (K1, INb("k"), INb(K1)))],
                                "( Y e. %s -> ( Y = <. %s , ( 2nd ` Y ) >. /\\ ( %s e. %s /\\ ( 2nd ` Y ) e. %s ) ) )" % (IN, K1, K1, RP("D", X1), INb(K1)))],
              "( Y = <. %s , ( 2nd ` Y ) >. /\\ ( %s e. %s /\\ ( 2nd ` Y ) e. %s ) )" % (K1, K1, RP("D", X1), INb(K1)))
    yeq = c.st("simpld", [li], "Y = <. %s , ( 2nd ` Y ) >." % K1)
    kR = c.st("simprld", [li], "%s e. %s" % (K1, RP("D", X1)))
    tC = c.st("simprrd", [li], "( 2nd ` Y ) e. %s" % INb(K1))
    b = br_at(p, c, L, K1, kR, sbk="ksbkg")
    io = c.st("syl3anc", [c.st("3jca", [L["sS"], b["shd"], L["ut"]], "( S e. %s /\\ %s e. %s /\\ %s e. %s )" % (D1, SHy, D2, UTt, D3)),
                          c.st("3jca", [b["dK"], b["nY"], b["kpd"]], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DMy, NYy, KPS(DMy, NYy, "j"))), tC,
                          p.st("kxtio", [], "( ( ( S e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( 2nd ` Y ) e. %s ) -> ( %s e. %s /\\ ( 2nd ` Y ) = ( %s KTu %s ) ) )" % (
                              D1, SHy, D2, UTt, D3, DMy, NYy, KPS(DMy, NYy, "j"), INb(K1), "( iota_ q e. %s ( 2nd ` Y ) = ( q KTu %s ) )" % (XTy, NYy), XTy, "( iota_ q e. %s ( 2nd ` Y ) = ( q KTu %s ) )" % (XTy, NYy), NYy))],
              "( %s e. %s /\\ ( 2nd ` Y ) = ( %s KTu %s ) )" % ("( iota_ q e. %s ( 2nd ` Y ) = ( q KTu %s ) )" % (XTy, NYy), XTy, "( iota_ q e. %s ( 2nd ` Y ) = ( q KTu %s ) )" % (XTy, NYy), NYy))
    IOy = "( iota_ q e. %s ( 2nd ` Y ) = ( q KTu %s ) )" % (XTy, NYy)
    # the value of KVy at <. X , Y >.
    PR = "<. X , Y >."
    xV, yV = c.st("elexd", [g("X e. %s" % LB("D", "S", "T", "Z"))], "X e. _V"), c.st("elexd", [yB], "Y e. _V")
    vb = VYbody("D", "S", "T", "Z", PR)
    vyv = c.st("syl", [c.st("jca", [c.st("jca", [g("D e. _V"), c.st("elexd", [L["sS"]], "S e. _V")], "( D e. _V /\\ S e. _V )"),
                                    c.st("3jca", [c.st("elexd", [g("T e. %s" % D3)], "T e. _V"), c.st("elexd", [L["sZ"]], "Z e. _V"), c.st("a1i", [p.st("opex", [], "%s e. _V" % PR)], "%s e. _V" % PR)],
                                         "( T e. _V /\\ Z e. _V /\\ %s e. _V )" % PR)], "( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) )" % PR),
                      p.st("kvyval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Z e. _V /\\ %s e. _V ) ) -> %s = %s )" % (PR, VYy, vb))], "%s = %s" % (VYy, vb))
    o1 = c.st("syl2anc", [xV, yV, p.st("op1stg", [], "( ( X e. _V /\\ Y e. _V ) -> ( 1st ` %s ) = X )" % PR)], "( 1st ` %s ) = X" % PR)
    o2 = c.st("syl2anc", [xV, yV, p.st("op2ndg", [], "( ( X e. _V /\\ Y e. _V ) -> ( 2nd ` %s ) = Y )" % PR)], "( 2nd ` %s ) = Y" % PR)
    vb1 = vb.replace("( 1st ` %s )" % PR, "X")
    e1 = c.st("syl", [o1, p.st("!cong", [], "( ( 1st ` %s ) = X -> %s = %s )" % (PR, vb, vb1))], "%s = %s" % (vb, vb1))
    vb2 = vb1.replace("( 2nd ` %s )" % PR, "Y")
    assert vb2 == IOy, (vb2, IOy)
    e2 = c.st("syl", [o2, p.st("!cong", [], "( ( 2nd ` %s ) = Y -> %s = %s )" % (PR, vb1, vb2))], "%s = %s" % (vb1, vb2))
    vy = c.st("eqtrd", [c.st("eqtrd", [vyv, e1], "%s = %s" % (VYy, vb1)), e2], "%s = %s" % (VYy, IOy))
    GL = lambda v: "( %s e. %s /\\ ( 2nd ` Y ) = ( %s KTu %s ) )" % (v, XTy, v, NYy)
    g2 = c.st("mpbird", [io, c.st("syl", [vy, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (VYy, IOy, GL(VYy), GL(IOy)))], "( %s <-> %s )" % (GL(VYy), GL(IOy)))], GL(VYy))
    c.st("jca", [c.st("jca", [yeq, kR], "( Y = <. %s , ( 2nd ` Y ) >. /\\ %s e. %s )" % (K1, K1, RP("D", X1))), g2], KVYXT_C)
    p.done()


if __name__ == "__main__":
    gen_lamlinv()
    gen_kxtio()
    gen_ksbkg()
    gen_kvyxt()
    open("k24l.msrc", "w").write("\n".join(kh.L) + "\n")
    print("wrote k24l.msrc")
