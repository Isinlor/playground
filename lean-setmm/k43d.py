#!/usr/bin/env python3
"""Step 4c, M4 (k43, fourth part): the value of the body of the recursor of
former ` E ` of a mutual block at a valuation reached through the recursor
type's binders lies in the recursor type's body there ( kmvrbpt , from
k28o's kvrbpt): the union over the coherent trees with root former ` E `
and the major premise's indices ( Prop: all of them, a subsingleton under
large elimination, or values in ` 1o ` under small elimination; Type: the
major premise itself) lies in the motive of ` E ` at the indices and the
major premise.  Writes k43d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D2, KPS, up, rw
from k13c import AW, ral_intro, rsp_at
from k15b import R0
from k16a import BD
from k16c import XTl, KIl
from k16d import xtshr_g
from k41h import Pp, NF, Mm
from k41e import As, Qq, NN
from k41f import RTGm, NRm, KMRTGSH_H, KMRTGSH_C, R1
import k42a
import k43a
from k43b import (KMVRBPT_H, ctx_facts, HLEb, SG, PR, ZZ, X0, MOE, IMG, TGT, RECz, CYf, CYZ, VZ, TB, VRDb_H)
from k43c import X0C, IFIb, FVz, fi_facts, IMX, KIMX_H, LG
from karith import Arith

RTG2 = TB(RTGm)
BBz, WITBz = VZ["BB"], VZ["WITB"]
assert BBz == 'U_ t" e. %s %s' % (WITBz, RECz('t"'))
assert WITBz == "if ( %s , %s , { %s } )" % (PR, CYZ, X0)
assert IFIb == FVz(ZZ)
VX = k42a.mvrb_terms("D", "s", "E", "T", "U")
FRBx, BBx = VX["FRB"], VX["BB"]
assert FRBx == "( x' e. %s |-> if ( %s e. LW , %s , (/) ) )" % (D2, BBx, BBx)
KMVRBPT_C = "( %s ` z' ) e. %s" % (FRBx, KIl(BD(RTG2, NRm), "z'", "s", "U"))


def gen_kmvrbpt():
    p = P("kmvrbpt", "The value of the body of the recursor of former ` E ` of a mutual block at a valuation reached through the "
          "recursor type's binders lies in the recursor type's body there.")
    c = Ctx(p, KMVRBPT_H)
    g = c.get
    f = ctx_facts(p, c)
    sS, sP, sQ, sM, sU, sN = f["sS"], f["sP"], f["sQ"], f["sM"], f["sU"], f["sN"]
    zD, r0 = f["zD"], f["r0"]
    kr = kasm.apply(p, c, "kmrtgsh", TB(KMRTGSH_H), TB(KMRTGSH_C), {})
    r1 = c.st("simp1d", [kr], TB(R1))
    rtK, kpRT = c.st("simpld", [r1], "%s e. KEx" % RTG2), c.st("simprd", [r1], KPS(RTG2, NRm))
    d4 = kasm.apply(p, c, "kmvgd4", VRDb_H, TB(k43a.D4C), {})
    bveq = c.st("simprd", [d4], "%s = %s" % (KIl(BD(RTG2, NRm), "z'", "s", "U"), IMG(X0)))
    x0 = kasm.apply(p, c, "kmvrbx0", KMVRBPT_H, X0C, {})
    x0I = c.st("elin1d", [x0], "%s e. %s" % (X0, IFIb))
    zT = fi_facts(p, c)["zT"]
    allw = kasm.apply(p, c, "kmvrbcy", KMVRBPT_H, "A. n e. %s %s" % (CYZ, TGT("n")), {})
    GOAL = "%s e. %s" % (BBz, IMG(X0))
    IMXs = IMG(X0)
    assert IMXs == IMX
    # the type case
    cn = Ctx(p, (c.t, "-. %s" % PR))
    chn = [c.H, cn.H]
    Ln = lambda lab, st: up(p, lab, st, chn)
    npr = cn.get("-. %s" % PR)
    wn = cn.st("iffalsed", [npr], "%s = { %s }" % (WITBz, X0))
    x0F = cn.st("eleqtrd", [Ln(x0I, "%s e. %s" % (X0, IFIb)), cn.st("iffalsed", [npr], "%s = %s" % (IFIb, CYZ))], "%s e. %s" % (X0, CYZ))
    gn1 = cn.st("iuneq1d", [wn], '%s = U_ t" e. { %s } %s' % (BBz, X0, RECz('t"')))
    gn2 = cn.st("a1i", [p.st("iunxsn", [p.st("fvex", [], "%s e. _V" % X0), p.st("!cong", [], '( t" = %s -> %s = %s )' % (X0, RECz('t"'), RECz(X0)))], 'U_ t" e. { %s } %s = %s' % (X0, RECz('t"'), RECz(X0)))], 'U_ t" e. { %s } %s = %s' % (X0, RECz('t"'), RECz(X0)))
    tn = rsp_at(p, cn, "n", X0, CYZ, TGT, Ln(allw, "A. n e. %s %s" % (CYZ, TGT("n"))), x0F)
    tn2, _ = rw(p, cn, tn, TGT(X0), cn.st("iffalsed", [npr], "if ( %s , (/) , %s ) = %s" % (PR, X0, X0)), "if ( %s , (/) , %s )" % (PR, X0), X0)
    gN = cn.st("eqeltrd", [cn.st("eqtrd", [gn1, gn2], "%s = %s" % (BBz, RECz(X0))), tn2], GOAL)
    # the Prop case
    cp = Ctx(p, (c.t, PR))
    chp = [c.H, cp.H]
    Lp = lambda lab, st: up(p, lab, st, chp)
    pr = cp.get(PR)
    wp = cp.st("iftrued", [pr], "%s = %s" % (WITBz, CYZ))
    IF2 = "if ( %s = (/) , (/) , 1o )" % CYZ
    x0p = cp.st("eleqtrd", [Lp(x0I, "%s e. %s" % (X0, IFIb)), cp.st("iftrued", [pr], "%s = %s" % (IFIb, IF2))], "%s e. %s" % (X0, IF2))
    ce = Ctx(p, (cp.t, "%s = (/)" % CYZ))
    e0 = ce.st("eleqtrd", [up(p, x0p, "%s e. %s" % (X0, IF2), [cp.H, ce.H]), ce.st("iftrued", [ce.get("%s = (/)" % CYZ)], "%s = (/)" % IF2)], "%s e. (/)" % X0)
    ne = p.st("pm2.65da", [e0, ce.st("a1i", [p.st("noel", [], "-. %s e. (/)" % X0)], "-. %s e. (/)" % X0)], "( %s -> -. %s = (/) )" % (cp.H, CYZ))
    x01 = cp.st("eleqtrd", [x0p, cp.st("iffalsed", [ne], "%s = 1o" % IF2)], "%s e. 1o" % X0)
    x00 = cp.st("sylib", [x01, p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (X0, X0))], "%s = (/)" % X0)
    TX = lambda w: "%s e. %s" % (RECz(w), IMXs)

    def px(c2):
        t1 = rsp_at(p, c2, "n", "l", CYZ, TGT, up(p, allw, "A. n e. %s %s" % (CYZ, TGT("n")), [c.H, cp.H, c2.H]), c2.get("l e. %s" % CYZ))
        q = c2.st("eqtr4d", [c2.st("iftrued", [up(p, pr, PR, [cp.H, c2.H])], "if ( %s , (/) , l ) = (/)" % PR), up(p, x00, "%s = (/)" % X0, [cp.H, c2.H])], "if ( %s , (/) , l ) = %s" % (PR, X0))
        return rw(p, c2, t1, TGT("l"), q, "if ( %s , (/) , l )" % PR, X0)[0]
    allx = ral_intro(p, cp, "n", "l", CYZ, TX, px)
    nz = cp.st("neqned", [ne], "%s =/= (/)" % CYZ)
    exa = cp.st("sylib", [nz, p.st("n0", [], "( %s =/= (/) <-> E. d d e. %s )" % (CYZ, CYZ))], "E. d d e. %s" % CYZ)
    # large elimination: a subsingleton
    cl = Ctx(p, (cp.t, "-. %s = (/)" % LG))
    chl = [c.H, cp.H, cl.H]
    hle = g(HLEb)
    XZT = XTl(As, NN, R0, SG, "T")
    ss0 = cl.st("mpd", [cl.st("jca", [up(p, pr, PR, [cp.H, cl.H]), cl.get("-. %s = (/)" % LG)], "( %s /\\ -. %s = (/) )" % (PR, LG)), up(p, hle, HLEb, chl)],
                "A. z e. %s A. a e. %s A. b e. %s a = b" % (XZT, CYf("z"), CYf("z")))
    ss1 = rsp_at(p, cl, "z", ZZ, XZT, lambda z: "A. a e. %s A. b e. %s a = b" % (CYf(z), CYf(z)), ss0, up(p, zT, "%s e. %s" % (ZZ, XZT), chl))
    cla = Ctx(p, (cl.t, "d e. %s" % CYZ))
    aF = cla.get("d e. %s" % CYZ)

    def pca(c3):
        s1 = rsp_at(p, c3, "a", "c", CYZ, lambda a: "A. b e. %s %s = b" % (CYZ, a), up(p, ss1, "A. a e. %s A. b e. %s a = b" % (CYZ, CYZ), [cl.H, cla.H, c3.H]), c3.get("c e. %s" % CYZ))
        return rsp_at(p, c3, "b", "d", CYZ, lambda b: "c = %s" % b, s1, up(p, aF, "d e. %s" % CYZ, [cla.H, c3.H]))
    alla = ral_intro(p, cla, "c", "c", CYZ, lambda x: "%s = d" % x, pca)
    sn = cla.st("mpbird", [alla, cla.st("syl", [up(p, nz, "%s =/= (/)" % CYZ, [cp.H, cl.H, cla.H]), p.st("eqsn", [], "( %s =/= (/) -> ( %s = { d } <-> A. c e. %s c = d ) )" % (CYZ, CYZ, CYZ))], "( %s = { d } <-> A. c e. %s c = d )" % (CYZ, CYZ))], "%s = { d }" % CYZ)
    gl1 = cla.st("eqtrd", [cla.st("iuneq1d", [up(p, wp, "%s = %s" % (WITBz, CYZ), [cp.H, cl.H, cla.H])], '%s = U_ t" e. %s %s' % (BBz, CYZ, RECz('t"'))), cla.st("iuneq1d", [sn], 'U_ t" e. %s %s = U_ t" e. { d } %s' % (CYZ, RECz('t"'), RECz('t"')))],
                      '%s = U_ t" e. { d } %s' % (BBz, RECz('t"')))
    gl2 = cla.st("a1i", [p.st("iunxsn", [p.st("vex", [], "d e. _V"), p.st("!cong", [], '( t" = d -> %s = %s )' % (RECz('t"'), RECz("d")))], 'U_ t" e. { d } %s = %s' % (RECz('t"'), RECz("d")))], 'U_ t" e. { d } %s = %s' % (RECz('t"'), RECz("d")))
    ta = rsp_at(p, cla, "n", "d", CYZ, TX, up(p, allx, "A. n e. %s %s" % (CYZ, TX("n")), [cp.H, cl.H, cla.H]), aF)
    gla = cla.st("eqeltrd", [cla.st("eqtrd", [gl1, gl2], "%s = %s" % (BBz, RECz("d"))), ta], GOAL)
    gL = cl.st("mpd", [up(p, exa, "E. d d e. %s" % CYZ, [cp.H, cl.H]), p.st("exlimdv", [p.st("ex", [gla], "( %s -> ( d e. %s -> %s ) )" % (cl.H, CYZ, GOAL))], "( %s -> ( E. d d e. %s -> %s ) )" % (cl.H, CYZ, GOAL))], GOAL)
    # small elimination: the motive lands in Prop
    cz = Ctx(p, (cp.t, "%s = (/)" % LG))
    i1 = kasm.apply(p, cz, "kmvrbimx", KIMX_H, "%s C_ 1o" % IMXs, {})
    czw = Ctx(p, (cz.t, 't" e. %s' % CYZ))
    tw = rsp_at(p, czw, "n", 't"', CYZ, TX, up(p, allx, "A. n e. %s %s" % (CYZ, TX("n")), [cp.H, cz.H, czw.H]), czw.get('t" e. %s' % CYZ))
    tw0 = czw.st("sylib", [czw.st("sseldd", [up(p, i1, "%s C_ 1o" % IMXs, [cz.H, czw.H]), tw], "%s e. 1o" % RECz('t"')), p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (RECz('t"'), RECz('t"')))], "%s = (/)" % RECz('t"'))
    gz1 = cz.st("eqtrd", [cz.st("eqtrd", [cz.st("iuneq1d", [up(p, wp, "%s = %s" % (WITBz, CYZ), [cp.H, cz.H])], '%s = U_ t" e. %s %s' % (BBz, CYZ, RECz('t"'))), p.st("iuneq2dv", [tw0], '( %s -> U_ t" e. %s %s = U_ t" e. %s (/) )' % (cz.H, CYZ, RECz('t"'), CYZ))],
                                  '%s = U_ t" e. %s (/)' % (BBz, CYZ)), cz.st("a1i", [p.st("iun0", [], 'U_ t" e. %s (/) = (/)' % CYZ)], 'U_ t" e. %s (/) = (/)' % CYZ)], "%s = (/)" % BBz)
    cza = Ctx(p, (cz.t, "d e. %s" % CYZ))
    ta2 = rsp_at(p, cza, "n", "d", CYZ, TX, up(p, allx, "A. n e. %s %s" % (CYZ, TX("n")), [cp.H, cz.H, cza.H]), cza.get("d e. %s" % CYZ))
    ta0 = cza.st("sylib", [cza.st("sseldd", [up(p, i1, "%s C_ 1o" % IMXs, [cz.H, cza.H]), ta2], "%s e. 1o" % RECz("d")), p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (RECz("d"), RECz("d")))], "%s = (/)" % RECz("d"))
    e0a = cza.st("eqeltrrd", [ta0, ta2], "(/) e. %s" % IMXs)
    e0z = cz.st("mpd", [up(p, exa, "E. d d e. %s" % CYZ, [cp.H, cz.H]), p.st("exlimdv", [p.st("ex", [e0a], "( %s -> ( d e. %s -> (/) e. %s ) )" % (cz.H, CYZ, IMXs))], "( %s -> ( E. d d e. %s -> (/) e. %s ) )" % (cz.H, CYZ, IMXs))], "(/) e. %s" % IMXs)
    gZ = cz.st("eqeltrd", [gz1, e0z], GOAL)
    gP = p.st("pm2.61dan", [gZ, gL], "( %s -> %s )" % (cp.H, GOAL))
    gg = p.st("pm2.61dan", [gP, gN], "( %s -> %s )" % (c.H, GOAL))
    # the value
    moc = rsp_at(p, c, "e", "E", NF, lambda e: TB(k43a.MOC(e)), f["alle"], g("E e. %s" % NF))
    mL = c.st("elin2d", [moc], "%s e. LW" % MOE)
    awL = c.st("syl3anc", [sQ, zD, mL, p.st("kawlw", [], "( ( %s e. _om /\\ %s e. %s /\\ %s e. LW ) -> %s e. LW )" % (Qq, ZZ, D2, MOE, AW(MOE, Qq, ZZ)))], "%s e. LW" % AW(MOE, Qq, ZZ))
    imL = c.st("syl", [awL, p.st("kuima", [], "( %s e. LW -> %s e. LW )" % (AW(MOE, Qq, ZZ), IMXs))], "%s e. LW" % IMXs)
    ggL = c.st("syl2anc", [imL, gg, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (IMXs, BBz, IMXs, BBz))], "%s e. LW" % BBz)
    A = Arith(p, c, {Pp: sP, Qq: sQ, Mm: sM, NF: sN})
    nrom = A.mem(NRm)
    xD = c.st("simpld", [xtshr_g(p, c, RTG2, rtK, NRm, nrom, kpRT, R0, r0, "z'", g("z' e. %s" % XTl(RTG2, NRm, R0, "s", "U")), "s", sS, "U", sU)], "z' e. %s" % D2)
    IFG = "if ( %s e. LW , %s , (/) )" % (BBz, BBz)
    IFGd = "if ( %s e. LW , %s , (/) )" % (BBx, BBx)
    ifL = c.st("ifcld", [ggL, c.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "%s e. LW" % IFG)
    fv1 = c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (FRBx, FRBx)), p.st("!cong", [], "( x' = z' -> %s = %s )" % (IFGd, IFG)), xD, ifL], "( %s ` z' ) = %s" % (FRBx, IFG))
    fv2 = c.st("eqtrd", [fv1, c.st("iftrued", [ggL], "%s = %s" % (IFG, BBz))], "( %s ` z' ) = %s" % (FRBx, BBz))
    c.st("eleqtrrd", [c.st("eqeltrd", [fv2, gg], "( %s ` z' ) e. %s" % (FRBx, IMXs)), bveq], KMVRBPT_C)
    p.done()


if __name__ == "__main__":
    gen_kmvrbpt()
    open("k43d.msrc", "w").write("\n".join(kh.L) + "\n")
