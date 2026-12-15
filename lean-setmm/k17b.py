#!/usr/bin/env python3
"""Step 4a (k17, the iota rules, second part): iterated lambdas over
expressions that differ only after their first ` N ` binder types, with
bodies agreeing on the reached valuations, are equal ( kcurc ); at a
valuation of the recursor's telescope whose major premise is a constructor
value, the body of the recursor's value is the minor premise of that
constructor applied to its fields ( kvrio , and its closed form kvriof
with the typing of kvrpt ).
Writes k17b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up
from k13c import XT, CU, AW, AT, TInd, Pi, ral_intro, rsp_at, xt0, cu0
from k16a import BD, DM, LIFT, INSL, RC, UL, PARt, exl
from k15b import R0


# ------------------------------------------------------------------ kcurc
def gen_kcurc():
    p = P("kcurc", "Iterated lambdas over two expressions that agree on their first ` N ` binder types, with bodies agreeing on the valuations reached through those binders, are equal.")
    ctx_t = (("S e. %s" % D1, "T e. %s" % D3), ("G e. %s" % FD, "H e. %s" % FD), ("Y e. KEx", "Z e. KEx"))
    AG = lambda e, r, N: "A. q e. %s ( G ` q ) = ( H ` q )" % XT(e, N, r)
    concl = lambda e, r, N: "( %s -> %s = %s )" % (AG(e, r, N), CU(RC(e, N, "Y"), N, "G", r), CU(RC(e, N, "Z"), N, "H", r))
    ti = TInd(p, ctx_t, lambda e, r, N: KPS(e, N), concl)
    c = ti.base_ctx()
    sE, sR = c.get("e e. KEx"), c.get("r e. %s" % D2)
    c1 = Ctx(p, (c.t, AG("e", "r", "(/)")))
    ch = [c.H, c1.H]
    L = lambda lab, st: up(p, lab, st, ch)
    xc = xt0(p, c, "e", sE, "r", sR)
    rin = c1.st("eleqtrrd", [c1.st("a1i", [p.st("snid", [p.st("vex", [], "r e. _V")], "r e. { r }")], "r e. { r }"), L(xc, "%s = { r }" % XT("e", "(/)", "r"))], "r e. %s" % XT("e", "(/)", "r"))
    gr = rsp_at(p, c1, "q", "r", XT("e", "(/)", "r"), lambda q: "( G ` %s ) = ( H ` %s )" % (q, q), c1.get(AG("e", "r", "(/)")), rin)

    def side(X_, F_):
        xK = c1.get("%s e. KEx" % X_)
        xL = c1.st("sselid", [p.st("kexss", [], "KEx C_ LW"), xK], "%s e. LW" % X_)
        k0 = c1.st("syl2anc", [xL, L(sE, "e e. KEx"), p.st("krc0", [], "( ( %s e. LW /\\ e e. KEx ) -> %s = %s )" % (X_, RC("e", "(/)", X_), X_))], "%s = %s" % (RC("e", "(/)", X_), X_))
        e1 = c1.st("fveq1d", [c1.st("fveq2d", [k0], "( KCu ` %s ) = ( KCu ` %s )" % (RC("e", "(/)", X_), X_))], "%s = %s" % (CU(RC("e", "(/)", X_), "(/)", F_, "r"), CU(X_, "(/)", F_, "r")))
        e2 = cu0(p, c1, X_, xK, F_, "r", L(sR, "r e. %s" % D2))
        return c1.st("eqtrd", [e1, e2], "%s = ( %s ` r )" % (CU(RC("e", "(/)", X_), "(/)", F_, "r"), F_))
    sy, sz = side("Y", "G"), side("Z", "H")
    b1 = c1.st("eqtr4d", [c1.st("eqtrd", [sy, gr], "%s = ( H ` r )" % CU(RC("e", "(/)", "Y"), "(/)", "G", "r")), sz], "%s = %s" % (CU(RC("e", "(/)", "Y"), "(/)", "G", "r"), CU(RC("e", "(/)", "Z"), "(/)", "H", "r")))
    b2 = ti.base_close(p.st("ex", [b1], "( %s -> %s )" % (c.H, concl("e", "r", "(/)"))))
    # step
    c = ti.step_ctx()
    pi = Pi(ti, c)
    sR = c.get("r e. %s" % D2)
    pi.Rlabs = {"r": sR}
    c1 = Ctx(p, (c.t, AG("e", "r", "suc n")))
    ch = [c.H, c1.H]
    L = lambda lab, st: up(p, lab, st, ch)
    xeq, IU = pi.xeq("r", sR)
    DOM = pi.DOM("r")
    RK = "( r KCons y )"
    SRT = "( S e. %s /\\ r e. %s /\\ T e. %s )" % (D1, D2, D3)

    out = {}
    for X_, F_ in (("Y", "G"), ("Z", "H")):
        xK = c.get("%s e. KEx" % X_)
        xL = c.st("sselid", [p.st("kexss", [], "KEx C_ LW"), xK], "%s e. LW" % X_)
        k1, R1 = pi.krceq(X_, xL)
        RB = RC(pi.B1, "n", X_)
        e1 = c.st("fveq1d", [c.st("fveq2d", [k1], "( KCu ` %s ) = ( KCu ` %s )" % (RC("e", "suc n", X_), R1))], "%s = %s" % (CU(RC("e", "suc n", X_), "suc n", F_, "r"), CU(R1, "suc n", F_, "r")))
        LAM = "LamL y e. %s %s" % (DOM, CU(RB, "n", F_, RK))
        a = c.st("jca", [pi.sN, c.st("jca", [pi.srt("r", sR), c.get("%s e. %s" % (F_, FD))], "( %s /\\ %s e. %s )" % (SRT, F_, FD))], "( n e. _om /\\ ( %s /\\ %s e. %s ) )" % (SRT, F_, FD))
        ks = p.st("kcusuc", [pi.vA, p.st("fvex", [], "%s e. _V" % RB)], "( ( n e. _om /\\ ( %s /\\ %s e. %s ) ) -> %s = %s )" % (SRT, F_, FD, CU(R1, "suc n", F_, "r"), LAM))
        e2 = c.st("syl", [a, ks], "%s = %s" % (CU(R1, "suc n", F_, "r"), LAM))
        UU = "U_ y e. %s ( { y } X. %s )" % (DOM, CU(RB, "n", F_, RK))
        e3 = c.st("a1i", [p.st("df-laml", [], "%s = %s" % (LAM, UU))], "%s = %s" % (LAM, UU))
        out[X_] = (c.st("eqtrd", [c.st("eqtrd", [e1, e2], "%s = %s" % (CU(RC("e", "suc n", X_), "suc n", F_, "r"), LAM)), e3], "%s = %s" % (CU(RC("e", "suc n", X_), "suc n", F_, "r"), UU)), UU, RB)
    # pointwise through the IH
    c2 = Ctx(p, (c1.t, "y e. %s" % DOM))
    ch2 = ch + [c2.H]
    yD = c2.get("y e. %s" % DOM)
    rk, yL = pi.rkcons(c2, ch2, "r", up(p, sR, "r e. %s" % D2, ch2), yD)
    ihl = pi.ih(c2, ch2, RK, rk, [])
    XB = XT(pi.B1, "n", RK)
    ss = c2.st("sseqtrrd", [c2.st("syl", [yD, p.st("ssiun2", [], "( y e. %s -> %s C_ %s )" % (DOM, XB, IU))], "%s C_ %s" % (XB, IU)), up(p, xeq, "%s = %s" % (XT("e", "suc n", "r"), IU), ch2)], "%s C_ %s" % (XB, XT("e", "suc n", "r")))
    agB = c2.st("mpd", [up(p, c1.get(AG("e", "r", "suc n")), AG("e", "r", "suc n"), [c1.H, c2.H]), c2.st("syl", [ss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (XB, XT("e", "suc n", "r"), AG("e", "r", "suc n"), AG(pi.B1, RK, "n")))],
                                                                                                         "( %s -> %s )" % (AG("e", "r", "suc n"), AG(pi.B1, RK, "n")))], AG(pi.B1, RK, "n"))
    RBY, RBZ = out["Y"][2], out["Z"][2]
    eqi = c2.st("mpd", [agB, ihl], "%s = %s" % (CU(RBY, "n", "G", RK), CU(RBZ, "n", "H", RK)))
    xp = c2.st("xpeq2d", [eqi], "( { y } X. %s ) = ( { y } X. %s )" % (CU(RBY, "n", "G", RK), CU(RBZ, "n", "H", RK)))
    iu = p.st("iuneq2dv", [xp], "( %s -> %s = %s )" % (c1.H, out["Y"][1], out["Z"][1]))
    g = c1.st("eqtr4d", [c1.st("eqtrd", [L(out["Y"][0], "%s = %s" % (CU(RC("e", "suc n", "Y"), "suc n", "G", "r"), out["Y"][1])), iu], "%s = %s" % (CU(RC("e", "suc n", "Y"), "suc n", "G", "r"), out["Z"][1])),
                          L(out["Z"][0], "%s = %s" % (CU(RC("e", "suc n", "Z"), "suc n", "H", "r"), out["Z"][1]))], "%s = %s" % (CU(RC("e", "suc n", "Y"), "suc n", "G", "r"), CU(RC("e", "suc n", "Z"), "suc n", "H", "r")))
    fin = ti.finish(b2, ti.step_close(p.st("ex", [g], "( %s -> %s )" % (c.H, concl("e", "r", "suc n")))))
    # instance
    cf = Ctx(p, (ctx_t, (("E e. KEx", "N e. _om", KPS("E", "N")), "R e. %s" % D2, AG("E", "R", "N"))))
    al = cf.st("mpd", [cf.get(tstr(ctx_t)), cf.st("syl", [cf.get("N e. _om"), fin], ti.PH("N"))], ti.ALL("N", "e", "r"))
    B = lambda e, r: ti.body(e, r, "N")
    r2 = cf.st("sylc", [cf.st("jca", [cf.get("E e. KEx"), cf.get("R e. %s" % D2)], "( E e. KEx /\\ R e. %s )" % D2), al,
                        p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (B("e", "r"), B("E", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (B("E", "r"), B("E", "R")))],
                             "( ( E e. KEx /\\ R e. %s ) -> ( %s -> %s ) )" % (D2, ti.ALL("N", "e", "r"), B("E", "R")))], B("E", "R"))
    r3 = cf.st("mpd", [cf.get(KPS("E", "N")), r2], concl("E", "R", "N"))
    cf.st("mpd", [cf.get(AG("E", "R", "N")), r3], "%s = %s" % (CU(RC("E", "N", "Y"), "N", "G", "R"), CU(RC("E", "N", "Z"), "N", "H", "R")))
    p.done()


# ------------------------------------------------------------------ kvrio
import k16d as V
from k16d import KVRPT_H, FRx, GGx, WITx, PGw, IMG, X0, VTd, VT, MINa, PRP, FSz, FSZ, ZZ, MO, kvrpt_head, kvrpt_imx
from k16b import Mm, Qq, Fs, RTp, NR, LG, As, NN
from k16c import XTl, KIl
from k15b import FSbody
from k16d import SGp

JX = "<. J , X >."
BODJ = trep(FSbody("D", SGp, "T", ZZ)[len("LamL o e. %s " % Mm):], "o", "J")
KVRIO_H = (KVRPT_H, ("J e. %s" % Mm, "X e. %s" % BODJ, "%s = if ( %s , (/) , %s )" % (X0, PRP, JX)))
ATJ = AT(MINa("J"), Fs("J"), "X")


def gen_kvrio():
    p = P("kvrio", "At a valuation reached through the recursor's binders whose major premise is the value of constructor ` J ` with fields ` X ` , the body of the recursor's value is the minor premise of ` J ` applied to ` X ` .")
    c = Ctx(p, KVRIO_H)
    ns = kvrpt_head(p, c)
    allw, TGT, fsv, FB, UU, Bm, zT, zD, hle, moc, sQ, sU, sS, sP, sM, r0, f, x0I, bveq = [ns[k_] for k_ in ("allw", "TGT", "fsv", "FB", "UU", "Bm", "zT", "zD", "hle", "moc", "sQ", "sU", "sS", "sP", "sM", "r0", "f", "x0I", "bveq")]
    jM, xB, x0e = c.get("J e. %s" % Mm), c.get("X e. %s" % BODJ), c.get("%s = if ( %s , (/) , %s )" % (X0, PRP, JX))
    assert Bm("J") == BODJ
    # < J , X > e. FS ( ZZ )
    jV = c.st("elexd", [jM], "J e. _V")
    jsn = c.st("syl", [jV, p.st("snidg", [], "( J e. _V -> J e. { J } )")], "J e. { J }")
    jx1 = c.st("opelxpd", [jsn, xB], "%s e. ( { J } X. %s )" % (JX, BODJ))
    jx2 = c.st("syl2anc", [jM, jx1, p.st("rspcev", [p.st("!cong", [], "( o = J -> ( %s e. ( { o } X. %s ) <-> %s e. ( { J } X. %s ) ) )" % (JX, Bm("o"), JX, BODJ))],
                                          "( ( J e. %s /\\ %s e. ( { J } X. %s ) ) -> E. o e. %s %s e. ( { o } X. %s ) )" % (Mm, JX, BODJ, Mm, JX, Bm("o")))], "E. o e. %s %s e. ( { o } X. %s )" % (Mm, JX, Bm("o")))
    jx3 = c.st("sylibr", [jx2, p.st("eliun", [], "( %s e. %s <-> E. o e. %s %s e. ( { o } X. %s ) )" % (JX, UU, Mm, JX, Bm("o")))], "%s e. %s" % (JX, UU))
    jxF = c.st("eleqtrrd", [c.st("eleqtrrd", [jx3, c.st("a1i", [p.st("df-laml", [], "%s = %s" % (FB, UU))], "%s = %s" % (FB, UU))], "%s e. %s" % (JX, FB)), fsv], "%s e. %s" % (JX, FSZ))
    # the minor premise applied to X lies in IMG ( X0 )
    tj = rsp_at(p, c, "w", JX, FSZ, TGT, allw, jxF)
    o1 = c.st("syl2anc", [jV, c.st("elexd", [xB], "X e. _V"), p.st("op1stg", [], "( ( J e. _V /\\ X e. _V ) -> ( 1st ` %s ) = J )" % JX)], "( 1st ` %s ) = J" % JX)
    o2 = c.st("syl2anc", [jV, c.st("elexd", [xB], "X e. _V"), p.st("op2ndg", [], "( ( J e. _V /\\ X e. _V ) -> ( 2nd ` %s ) = X )" % JX)], "( 2nd ` %s ) = X" % JX)
    q1, t1 = eq_sub(p, c, o1, "( 1st ` %s )" % JX, "J", PGw(JX))
    q2, t2 = eq_sub(p, c, o2, "( 2nd ` %s )" % JX, "X", t1)
    assert t2 == ATJ, (t2, ATJ)
    pgj = c.st("eqtrd", [q1, q2], "%s = %s" % (PGw(JX), ATJ))
    IMX = IMG(X0)
    tj2, _ = rw(p, c, tj, TGT(JX), c.st("eqcomd", [x0e], "if ( %s , (/) , %s ) = %s" % (PRP, JX, X0)), "if ( %s , (/) , %s )" % (PRP, JX), X0)
    aI = c.st("eqeltrrd", [pgj, tj2], "%s e. %s" % (ATJ, IMX))
    mL = c.st("elin2d", [moc], "%s e. LW" % MO)
    awL = c.st("syl3anc", [sQ, zD, mL, p.st("kawlw", [], "( ( %s e. _om /\\ %s e. %s /\\ %s e. LW ) -> %s e. LW )" % (Qq, ZZ, D2, MO, AW(MO, Qq, ZZ)))], "%s e. LW" % AW(MO, Qq, ZZ))
    imL = c.st("syl", [awL, p.st("kuima", [], "( %s e. LW -> %s e. LW )" % (AW(MO, Qq, ZZ), IMX))], "%s e. LW" % IMX)
    aL = c.st("syl2anc", [imL, aI, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (IMX, ATJ, IMX, ATJ))], "%s e. LW" % ATJ)
    # z' e. D2
    xX = c.get("z' e. %s" % XTl(RTp, NR, R0, "S", "U"))
    nr = c.st("syl2anc", [sP, c.st("syl", [V.nnacl_l(p, c, Mm, sM, "suc %s" % Qq, c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)),
                                           p.st("peano2", [], "( ( %s +o suc %s ) e. _om -> suc ( %s +o suc %s ) e. _om )" % (Mm, Qq, Mm, Qq))], "suc ( %s +o suc %s ) e. _om" % (Mm, Qq)),
                          p.st("nnacl", [], "( ( %s e. _om /\\ suc ( %s +o suc %s ) e. _om ) -> %s e. _om )" % (V.Pp, Mm, Qq, NR))], "%s e. _om" % NR)
    xD = c.st("simpld", [V.xtshr_g(p, c, RTp, f["rtK"], NR, nr, f["kpRT"], R0, r0, "z'", xX, "S", sS, "U", sU)], "z' e. %s" % D2)
    IFG = "if ( %s e. LW , %s , (/) )" % (GGx, GGx)
    GGd = VTd["GG"]
    IFGd = "if ( %s e. LW , %s , (/) )" % (GGd, GGd)
    assert FRx == "( x' e. %s |-> %s )" % (D2, IFGd)
    GOAL = "( %s ` z' ) = %s" % (FRx, ATJ)

    def from_gg(cc, chain, ggl):
        """( cc.H -> GOAL ) from ( cc.H -> GG = ATJ )"""
        L_ = lambda lab, st: up(p, lab, st, chain)
        ggL = cc.st("eqeltrd", [ggl, L_(aL, "%s e. LW" % ATJ)], "%s e. LW" % GGx)
        ifL = cc.st("ifcld", [ggL, cc.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "%s e. LW" % IFG)
        fv1 = cc.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (FRx, FRx)), p.st("!cong", [], "( x' = z' -> %s = %s )" % (IFGd, IFG)), L_(xD, "z' e. %s" % D2), ifL], "( %s ` z' ) = %s" % (FRx, IFG))
        return cc.st("eqtrd", [cc.st("eqtrd", [fv1, cc.st("iftrued", [ggL], "%s = %s" % (IFG, GGx))], "( %s ` z' ) = %s" % (FRx, GGx)), ggl], GOAL)
    # the type case
    cn = Ctx(p, (c.t, "-. %s" % PRP))
    chn = [c.H, cn.H]
    npr = cn.get("-. %s" % PRP)
    x0j = cn.st("eqtrd", [up(p, x0e, "%s = if ( %s , (/) , %s )" % (X0, PRP, JX), chn), cn.st("iffalsed", [npr], "if ( %s , (/) , %s ) = %s" % (PRP, JX, JX))], "%s = %s" % (X0, JX))
    wn = cn.st("eqtrd", [cn.st("iffalsed", [npr], "%s = { %s }" % (WITx, X0)), cn.st("sneqd", [x0j], "{ %s } = { %s }" % (X0, JX))], "%s = { %s }" % (WITx, JX))
    gn1 = cn.st("iuneq1d", [wn], "%s = U_ w' e. { %s } %s" % (GGx, JX, PGw("w'")))
    gn2 = cn.st("a1i", [p.st("iunxsn", [p.st("opex", [], "%s e. _V" % JX), p.st("!cong", [], "( w' = %s -> %s = %s )" % (JX, PGw("w'"), PGw(JX)))], "U_ w' e. { %s } %s = %s" % (JX, PGw("w'"), PGw(JX)))], "U_ w' e. { %s } %s = %s" % (JX, PGw("w'"), PGw(JX)))
    ggn = cn.st("eqtrd", [cn.st("eqtrd", [gn1, gn2], "%s = %s" % (GGx, PGw(JX))), up(p, pgj, "%s = %s" % (PGw(JX), ATJ), chn)], "%s = %s" % (GGx, ATJ))
    gN = from_gg(cn, chn, ggn)
    # the Prop case, large elimination
    cp = Ctx(p, (c.t, PRP))
    pr = cp.get(PRP)
    cl = Ctx(p, (cp.t, "-. %s = (/)" % LG))
    chl = [c.H, cp.H, cl.H]
    ss0 = cl.st("mpd", [cl.st("jca", [up(p, pr, PRP, [cp.H, cl.H]), cl.get("-. %s = (/)" % LG)], "( %s /\\ -. %s = (/) )" % (PRP, LG)), up(p, hle, V.HLE, chl)],
                "A. z e. %s A. a e. %s A. b e. %s a = b" % (XTl(As, NN, R0, SGp, "T"), FSz("z"), FSz("z")))
    ss1 = rsp_at(p, cl, "z", ZZ, XTl(As, NN, R0, SGp, "T"), lambda z: "A. a e. %s A. b e. %s a = b" % (FSz(z), FSz(z)), ss0, up(p, zT, "%s e. %s" % (ZZ, XTl(As, NN, R0, SGp, "T")), chl))
    jxl = up(p, jxF, "%s e. %s" % (JX, FSZ), chl)

    def pca(c3):
        s1 = rsp_at(p, c3, "a", "c", FSZ, lambda a: "A. b e. %s %s = b" % (FSZ, a), up(p, ss1, "A. a e. %s A. b e. %s a = b" % (FSZ, FSZ), [cl.H, c3.H]), c3.get("c e. %s" % FSZ))
        return rsp_at(p, c3, "b", JX, FSZ, lambda b: "c = %s" % b, s1, up(p, jxl, "%s e. %s" % (JX, FSZ), [cl.H, c3.H]))
    alla = ral_intro(p, cl, "c", "c", FSZ, lambda x: "%s = %s" % (x, JX), pca)
    nz = cl.st("ne0d", [jxl], "%s =/= (/)" % FSZ)
    sn = cl.st("mpbird", [alla, cl.st("syl", [nz, p.st("eqsn", [], "( %s =/= (/) -> ( %s = { %s } <-> A. c e. %s c = %s ) )" % (FSZ, FSZ, JX, FSZ, JX))], "( %s = { %s } <-> A. c e. %s c = %s )" % (FSZ, JX, FSZ, JX))], "%s = { %s }" % (FSZ, JX))
    wl = cl.st("eqtrd", [cl.st("iftrued", [up(p, pr, PRP, [cp.H, cl.H])], "%s = %s" % (WITx, FSZ)), sn], "%s = { %s }" % (WITx, JX))
    gl1 = cl.st("iuneq1d", [wl], "%s = U_ w' e. { %s } %s" % (GGx, JX, PGw("w'")))
    ggl = cl.st("eqtrd", [cl.st("eqtrd", [gl1, cl.st("a1i", [p.st("iunxsn", [p.st("opex", [], "%s e. _V" % JX), p.st("!cong", [], "( w' = %s -> %s = %s )" % (JX, PGw("w'"), PGw(JX)))], "U_ w' e. { %s } %s = %s" % (JX, PGw("w'"), PGw(JX)))], "U_ w' e. { %s } %s = %s" % (JX, PGw("w'"), PGw(JX)))],
                                         "%s = %s" % (GGx, PGw(JX))), up(p, pgj, "%s = %s" % (PGw(JX), ATJ), chl)], "%s = %s" % (GGx, ATJ))
    gL = from_gg(cl, chl, ggl)
    # the Prop case, small elimination: both values lie in IMG ( X0 ) C_ 1o
    cz = Ctx(p, (cp.t, "%s = (/)" % LG))
    chz = [c.H, cp.H, cz.H]
    Lz = lambda lab, st: up(p, lab, st, chz)
    im = kvrpt_imx(p, ns, cz, Lz)
    i1 = im["i1"]
    H0 = tstr(KVRPT_H)
    kp = cz.st("syl", [cz.get(H0), p.st("kvrpt", [], "( %s -> ( %s ` z' ) e. %s )" % (H0, FRx, KIl(BD(RTp, NR), "z'", "S", "U")))], "( %s ` z' ) e. %s" % (FRx, KIl(BD(RTp, NR), "z'", "S", "U")))
    kp2 = cz.st("eleqtrd", [kp, Lz(bveq, "%s = %s" % (KIl(BD(RTp, NR), "z'", "S", "U"), IMX))], "( %s ` z' ) e. %s" % (FRx, IMX))
    f0 = cz.st("sylib", [cz.st("sseldd", [i1, kp2], "( %s ` z' ) e. 1o" % FRx), p.st("el1o", [], "( ( %s ` z' ) e. 1o <-> ( %s ` z' ) = (/) )" % (FRx, FRx))], "( %s ` z' ) = (/)" % FRx)
    a0 = cz.st("sylib", [cz.st("sseldd", [i1, Lz(aI, "%s e. %s" % (ATJ, IMX))], "%s e. 1o" % ATJ), p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (ATJ, ATJ))], "%s = (/)" % ATJ)
    gZ = cz.st("eqtr4d", [f0, a0], GOAL)
    gP = p.st("pm2.61dan", [gZ, gL], "( %s -> %s )" % (cp.H, GOAL))
    p.st("pm2.61dan", [gP, gN], "( %s -> %s )" % (c.H, GOAL))
    p.done()


SEMH = V.SEMH
KVRIOF_H = ((V.HD_t, "U e. %s" % D3), SEMH, "J e. %s" % Mm)
XTZ = XTl(RTp, NR, R0, "S", "U")
IOB = lambda z: "( ( X e. %s /\\ %s = if ( %s , (/) , %s ) ) -> ( ( %s ` %s ) = %s /\\ ( %s ` %s ) e. %s ) )" % (
    trep(BODJ, "z'", z), trep(X0, "z'", z), PRP, JX, FRx, z, trep(ATJ, "z'", z), FRx, z, trep(IMG(X0), "z'", z))
KVRIOF = "A. z' e. %s %s" % (XTZ, IOB("z'"))


def gen_kvriof():
    p = P("kvriof", "Closed form of kvrio for every valuation reached through the recursor's binders, with the typing of kvrpt.")
    c = Ctx(p, KVRIOF_H)

    def pz(c2):
        c3 = Ctx(p, (c2.t, ("X e. %s" % BODJ, "%s = if ( %s , (/) , %s )" % (X0, PRP, JX))))
        labs = [c3.get(x) for x in V.leaves(KVRIO_H)]
        h = V.conj_build_l(p, c3, KVRIO_H, labs)
        g1 = c3.st("syl", [h, p.st("kvrio", [], "( %s -> ( %s ` z' ) = %s )" % (tstr(KVRIO_H), FRx, ATJ))], "( %s ` z' ) = %s" % (FRx, ATJ))
        hp = c3.get(tstr(KVRPT_H)) if tstr(KVRPT_H) in c3.paths else V.conj_build_l(p, c3, KVRPT_H, [c3.get(x) for x in V.leaves(KVRPT_H)])
        kp = c3.st("syl", [hp, p.st("kvrpt", [], "( %s -> ( %s ` z' ) e. %s )" % (tstr(KVRPT_H), FRx, KIl(V.BD(RTp, NR), "z'", "S", "U")))], "( %s ` z' ) e. %s" % (FRx, KIl(V.BD(RTp, NR), "z'", "S", "U")))
        hv = V.conj_build_l(p, c3, V.VRD_H, [c3.get(x) for x in V.leaves(V.VRD_H)])
        d4 = c3.st("syl", [hv, p.st("kvrd4", [], "( %s -> %s )" % (tstr(V.VRD_H), V.D4C))], V.D4C)
        bveq = c3.st("simprd", [d4], "%s = %s" % (KIl(V.BD(RTp, NR), "z'", "S", "U"), IMG(X0)))
        g2 = c3.st("eleqtrd", [kp, bveq], "( %s ` z' ) e. %s" % (FRx, IMG(X0)))
        return p.st("ex", [c3.st("jca", [g1, g2], "( ( %s ` z' ) = %s /\\ ( %s ` z' ) e. %s )" % (FRx, ATJ, FRx, IMG(X0)))], "( %s -> %s )" % (c2.H, IOB("z'")))
    ral_intro(p, c, "z'", "z'", XTZ, IOB, pz)
    p.done()


if __name__ == "__main__":
    gen_kcurc()
    gen_kvrio()
    gen_kvriof()
    open("k17b.msrc", "w").write("\n".join(kh.L) + "\n")
