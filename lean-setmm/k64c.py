#!/usr/bin/env python3
"""Step 4d (k64, third part): the value of a recorded constructor's field
instantiated at the occurrence (v1: one parameter).  kfldins: the value of
` A = KInst ( KInsL ( B ) Y ) <. D , K >. ` (field ` B ` at the levels ` Y ` ,
its parameter, at depth ` K ` , instantiated by ` D ` ) at a valuation ` X `
whose shift by ` K ` is ` Z ` is the value of ` B ` at the instantiated levels
and at ` X ` 's first ` K ` values rebased onto ` ( Z KCons [[ D ]] ) ` (the
form of ` kxtcnvr ` 's ` WR ` ).  kliftsh: a field lifted past the earlier
fields has the value of the unlifted one at the shift.
Writes k64c.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import up
from k13c import rsp_at
from k63a import D1, D2, D3
from k64b import RB
del kh.L[:]

LVS = "( ( KLv ` _om ) ^m _om )"
KINS = "( ( KInst ` ( ( KInsL ` B ) ` Y ) ) ` <. D , K >. )"
DV = "( ( KI ` D ) ` <. S , <. Z , U >. >. )"
QQ = "( Z KCons %s )" % DV
RBX = RB("X", "K", QQ)
SD = "( j e. _om |-> ( ( KEv ` ( Y ` j ) ) ` S ) )"
SHH = "A. w e. _om ( X ` ( K +o w ) ) = ( Z ` w )"
KFLDINS_H = (("A = %s" % KINS, "B e. KEx", "D e. KEx"), ("Y e. %s" % LVS, "K e. _om", "S e. %s" % D1), (("X e. %s" % D2, "U e. %s" % D3), ("Z e. %s" % D2, SHH)))
KFLDINS_C = "( ( KI ` A ) ` <. S , <. X , U >. >. ) = ( ( KI ` B ) ` <. %s , <. %s , U >. >. )" % (SD, RBX)


def shift_is_z(p, c, chain_to):
    """( c.H -> ( v e. _om |-> ( X ` ( K +o v ) ) ) = Z ) from the shift hypothesis and Z e. D2"""
    cv = Ctx(p, (c.t, "v e. _om"))
    sh = rsp_at(p, cv, "w", "v", "_om", lambda w: "( X ` ( K +o %s ) ) = ( Z ` %s )" % (w, w), chain_to(cv, SHH), cv.get("v e. _om"))
    pm = p.st("mpteq2dva", [sh], "( %s -> ( v e. _om |-> ( X ` ( K +o v ) ) ) = ( v e. _om |-> ( Z ` v ) ) )" % c.H)
    zf = c.st("ffnd", [c.st("syl", [chain_to(c, "Z e. %s" % D2), p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW")], "Z Fn _om")
    z5 = c.st("sylib", [zf, p.st("dffn5", [], "( Z Fn _om <-> Z = ( v e. _om |-> ( Z ` v ) ) )")], "Z = ( v e. _om |-> ( Z ` v ) )")
    return c.st("eqtr4d", [pm, z5], "( v e. _om |-> ( X ` ( K +o v ) ) ) = Z")


def gen_kfldins():
    p = P("kfldins", "v1: the value of a field of the recorded constructor at the occurrence's levels with its parameter instantiated at depth ` K ` is the field's value at the instantiated levels and the valuation rebased onto the argument's value.")
    c = Ctx(p, KFLDINS_H)
    g = c.get
    aE, bK, dK, yL, kO, sS, xD, uD, zD = (g("A = %s" % KINS), g("B e. KEx"), g("D e. KEx"), g("Y e. %s" % LVS), g("K e. _om"), g("S e. %s" % D1),
                                          g("X e. %s" % D2), g("U e. %s" % D3), g("Z e. %s" % D2))
    ordk = c.st("syl", [kO, p.st("nnord", [], "( K e. _om -> Ord K )")], "Ord K")
    ISL = "( ( KInsL ` B ) ` Y )"
    isl = c.st("syl2anc", [bK, yL, p.st("kinslex", [], "( ( B e. KEx /\\ Y e. %s ) -> %s e. KEx )" % (LVS, ISL))], "%s e. KEx" % ISL)
    SXU = "( S e. %s /\\ X e. %s /\\ U e. %s )" % (D1, D2, D3)
    sxu = c.st("3jca", [sS, xD, uD], SXU)
    LV = "( ( KI ` ( ( KLift ` D ) ` <. K , (/) >. ) ) ` <. S , <. X , U >. >. )"
    XV = lambda lv: "( v e. _om |-> if ( v e. K , ( X ` v ) , if ( v = K , %s , ( X ` U. v ) ) ) )" % lv
    k1 = c.st("syl3anc", [isl, c.st("jca", [dK, kO], "( D e. KEx /\\ K e. _om )"), sxu,
                          p.st("kiinst", [], "( ( %s e. KEx /\\ ( D e. KEx /\\ K e. _om ) /\\ %s ) -> ( ( KI ` %s ) ` <. S , <. X , U >. >. ) = ( ( KI ` %s ) ` <. S , <. %s , U >. >. ) )" % (ISL, SXU, KINS, ISL, XV(LV)))],
              "( ( KI ` %s ) ` <. S , <. X , U >. >. ) = ( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (KINS, ISL, XV(LV)))
    # the instantiated argument's value is [[ D ]] at Z
    LIV = "( v e. _om |-> ( X ` if ( v e. (/) , v , ( K +o v ) ) ) )"
    k2 = c.st("syl3anc", [dK, c.st("jca", [kO, c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( K e. _om /\\ (/) e. _om )"), sxu,
                          p.st("kilift", [], "( ( D e. KEx /\\ ( K e. _om /\\ (/) e. _om ) /\\ %s ) -> %s = ( ( KI ` D ) ` <. S , <. %s , U >. >. ) )" % (SXU, LV, LIV))],
              "%s = ( ( KI ` D ) ` <. S , <. %s , U >. >. )" % (LV, LIV))
    if1 = p.st("ax-mp", [p.st("noel", [], "-. v e. (/)"), p.st("iffalse", [], "( -. v e. (/) -> if ( v e. (/) , v , ( K +o v ) ) = ( K +o v ) )")], "if ( v e. (/) , v , ( K +o v ) ) = ( K +o v )")
    mq = p.st("mpteq2ia", [p.st("a1i", [p.st("fveq2i", [if1], "( X ` if ( v e. (/) , v , ( K +o v ) ) ) = ( X ` ( K +o v ) )")], "( v e. _om -> ( X ` if ( v e. (/) , v , ( K +o v ) ) ) = ( X ` ( K +o v ) ) )")],
              "%s = ( v e. _om |-> ( X ` ( K +o v ) ) )" % LIV)
    lz = c.st("eqtrd", [c.st("a1i", [mq], "%s = ( v e. _om |-> ( X ` ( K +o v ) ) )" % LIV), shift_is_z(p, c, lambda cx, st: up(p, g(st), st, [c.H, cx.H]) if cx is not c else g(st))], "%s = Z" % LIV)
    lvd = c.st("eqtrd", [k2, c.st("syl", [lz, p.st("!cong", [], "( %s = Z -> ( ( KI ` D ) ` <. S , <. %s , U >. >. ) = %s )" % (LIV, LIV, DV))], "( ( KI ` D ) ` <. S , <. %s , U >. >. ) = %s" % (LIV, DV))],
                "%s = %s" % (LV, DV))
    xv = c.st("syl", [lvd, p.st("!cong", [], "( %s = %s -> %s = %s )" % (LV, DV, XV(LV), XV(DV)))], "%s = %s" % (XV(LV), XV(DV)))
    # XV ( DV ) is the rebased valuation
    dvl = c.st("syl2anc", [dK, c.st("3jca", [sS, zD, uD], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( D e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (D1, D2, D3, DV))], "%s e. LW" % DV)
    RHSv = lambda v: "( %s ` ( KSb ` <. %s , K >. ) )" % (QQ, v)
    IN = "if ( v = K , %s , ( X ` U. v ) )" % DV
    cv = Ctx(p, (c.t, "v e. _om"))
    cn = Ctx(p, (cv.t, "-. v e. K"))
    L = lambda lab, st: up(p, lab, st, [c.H, cv.H, cn.H])
    vO = up(p, cv.get("v e. _om"), "v e. _om", [cv.H, cn.H])
    # v = K
    ce = Ctx(p, (cn.t, "v = K"))
    Le = lambda lab, st: up(p, lab, st, [c.H, cv.H, cn.H, ce.H])
    ve = ce.get("v = K")
    kk1 = ce.st("syl", [Le(kO, "K e. _om"), p.st("nna0", [], "( K e. _om -> ( K +o (/) ) = K )")], "( K +o (/) ) = K")
    kk2 = ce.st("fveq2d", [ce.st("opeq1d", [kk1], "<. ( K +o (/) ) , K >. = <. K , K >.")], "( KSb ` <. ( K +o (/) ) , K >. ) = ( KSb ` <. K , K >. )")
    kk3 = ce.st("syl2anc", [Le(kO, "K e. _om"), ce.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("ksbadd", [], "( ( K e. _om /\\ (/) e. _om ) -> ( KSb ` <. ( K +o (/) ) , K >. ) = (/) )")],
                "( KSb ` <. ( K +o (/) ) , K >. ) = (/)")
    kk = ce.st("eqtr3d", [kk2, kk3], "( KSb ` <. K , K >. ) = (/)")
    r0 = ce.st("eqtrd", [ce.st("fveq2d", [ce.st("fveq2d", [ce.st("opeq1d", [ve], "<. v , K >. = <. K , K >.")], "( KSb ` <. v , K >. ) = ( KSb ` <. K , K >. )")], "%s = %s" % (RHSv("v"), RHSv("K"))),
                         ce.st("fveq2d", [kk], "%s = ( %s ` (/) )" % (RHSv("K"), QQ))], "%s = ( %s ` (/) )" % (RHSv("v"), QQ))
    r1 = ce.st("syl2anc", [Le(zD, "Z e. %s" % D2), Le(dvl, "%s e. LW" % DV), p.st("kconsv0", [], "( ( Z e. %s /\\ %s e. LW ) -> ( %s ` (/) ) = %s )" % (D2, DV, QQ, DV))], "( %s ` (/) ) = %s" % (QQ, DV))
    ee = ce.st("eqtr4d", [ce.st("iftrued", [ve], "%s = %s" % (IN, DV)), ce.st("eqtrd", [r0, r1], "%s = %s" % (RHSv("v"), DV))], "%s = %s" % (IN, RHSv("v")))
    # v =/= K: v = suc x with K +o W = x
    cf = Ctx(p, (cn.t, "-. v = K"))
    chf = [c.H, cv.H, cn.H, cf.H]
    Lf = lambda lab, st: up(p, lab, st, chf)
    nve = cf.get("-. v = K")
    ordv = cf.st("syl", [up(p, vO, "v e. _om", [cn.H, cf.H]), p.st("nnord", [], "( v e. _om -> Ord v )")], "Ord v")
    kss = cf.st("mpbird", [up(p, cn.get("-. v e. K"), "-. v e. K", [cn.H, cf.H]), cf.st("syl2anc", [Lf(ordk, "Ord K"), ordv, p.st("ordtri1", [], "( ( Ord K /\\ Ord v ) -> ( K C_ v <-> -. v e. K ) )")],
                                                                                              "( K C_ v <-> -. v e. K )")], "K C_ v")
    kne = cf.st("necomd", [cf.st("neqned", [nve], "v =/= K")], "K =/= v")
    kv = cf.st("mpbird", [cf.st("jca", [kss, kne], "( K C_ v /\\ K =/= v )"), cf.st("syl2anc", [Lf(ordk, "Ord K"), ordv, p.st("ordelssne", [], "( ( Ord K /\\ Ord v ) -> ( K e. v <-> ( K C_ v /\\ K =/= v ) ) )")],
                                                                                   "( K e. v <-> ( K C_ v /\\ K =/= v ) )")], "K e. v")
    vn0 = cf.st("syl", [kv, p.st("ne0i", [], "( K e. v -> v =/= (/) )")], "v =/= (/)")
    exs = cf.st("syl2anc", [up(p, vO, "v e. _om", [cn.H, cf.H]), vn0, p.st("nnsuc", [], "( ( v e. _om /\\ v =/= (/) ) -> E. x e. _om v = suc x )")], "E. x e. _om v = suc x")
    cx = Ctx(p, (cf.t, "x e. _om"))
    cs = Ctx(p, (cx.t, "v = suc x"))
    chs = chf + [cx.H, cs.H]
    Ls = lambda lab, st: up(p, lab, st, chs)
    Lsf = lambda lab, st: up(p, lab, st, [cf.H, cx.H, cs.H])
    xO = up(p, cx.get("x e. _om"), "x e. _om", [cx.H, cs.H])
    vs = cs.get("v = suc x")
    # -. x e. K , from K e. suc x
    kvs = cs.st("eleqtrd", [Lsf(kv, "K e. v"), vs], "K e. suc x")
    kon = cs.st("syl", [Ls(kO, "K e. _om"), p.st("nnon", [], "( K e. _om -> K e. On )")], "K e. On")
    ordx = cs.st("syl", [xO, p.st("nnord", [], "( x e. _om -> Ord x )")], "Ord x")
    kx = cs.st("mpbird", [kvs, cs.st("syl2anc", [kon, ordx, p.st("ordsssuc", [], "( ( K e. On /\\ Ord x ) -> ( K C_ x <-> K e. suc x ) )")], "( K C_ x <-> K e. suc x )")], "K C_ x")
    nxk = cs.st("mpbid", [kx, cs.st("syl2anc", [Ls(ordk, "Ord K"), ordx, p.st("ordtri1", [], "( ( Ord K /\\ Ord x ) -> ( K C_ x <-> -. x e. K ) )")], "( K C_ x <-> -. x e. K )")], "-. x e. K")
    W = "( KSb ` <. x , K >. )"
    kg = cs.st("syl3anc", [Ls(kO, "K e. _om"), xO, nxk, p.st("ksbge", [], "( ( K e. _om /\\ x e. _om /\\ -. x e. K ) -> ( %s e. _om /\\ ( K +o %s ) = x ) )" % (W, W))],
               "( %s e. _om /\\ ( K +o %s ) = x )" % (W, W))
    wO = cs.st("simpld", [kg], "%s e. _om" % W)
    kwx = cs.st("simprd", [kg], "( K +o %s ) = x" % W)
    ux = cs.st("eqtrd", [cs.st("unieqd", [vs], "U. v = U. suc x"), cs.st("syl", [cs.st("syl", [xO, p.st("nnon", [], "( x e. _om -> x e. On )")], "x e. On"), p.st("onunisuc", [], "( x e. On -> U. suc x = x )")], "U. suc x = x")],
               "U. v = x")
    sw = rsp_at(p, cs, "w", W, "_om", lambda w: "( X ` ( K +o %s ) ) = ( Z ` %s )" % (w, w), Ls(g(SHH), SHH), wO)
    lhs = cs.st("eqtrd", [cs.st("eqtrd", [cs.st("fveq2d", [ux], "( X ` U. v ) = ( X ` x )"), cs.st("fveq2d", [cs.st("eqcomd", [kwx], "x = ( K +o %s )" % W)], "( X ` x ) = ( X ` ( K +o %s ) )" % W)],
                                    "( X ` U. v ) = ( X ` ( K +o %s ) )" % W), sw], "( X ` U. v ) = ( Z ` %s )" % W)
    sWO = cs.st("syl", [wO, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (W, W))], "suc %s e. _om" % W)
    vk = cs.st("eqtr4d", [cs.st("eqtrd", [vs, cs.st("suceqd", [cs.st("eqcomd", [kwx], "x = ( K +o %s )" % W)], "suc x = suc ( K +o %s )" % W)], "v = suc ( K +o %s )" % W),
                          cs.st("syl2anc", [Ls(kO, "K e. _om"), wO, p.st("nnasuc", [], "( ( K e. _om /\\ %s e. _om ) -> ( K +o suc %s ) = suc ( K +o %s ) )" % (W, W, W))], "( K +o suc %s ) = suc ( K +o %s )" % (W, W))],
               "v = ( K +o suc %s )" % W)
    ks = cs.st("eqtrd", [cs.st("fveq2d", [cs.st("opeq1d", [vk], "<. v , K >. = <. ( K +o suc %s ) , K >." % W)], "( KSb ` <. v , K >. ) = ( KSb ` <. ( K +o suc %s ) , K >. )" % W),
                         cs.st("syl2anc", [Ls(kO, "K e. _om"), sWO, p.st("ksbadd", [], "( ( K e. _om /\\ suc %s e. _om ) -> ( KSb ` <. ( K +o suc %s ) , K >. ) = suc %s )" % (W, W, W))],
                               "( KSb ` <. ( K +o suc %s ) , K >. ) = suc %s" % (W, W))], "( KSb ` <. v , K >. ) = suc %s" % W)
    rhs = cs.st("eqtrd", [cs.st("fveq2d", [ks], "%s = ( %s ` suc %s )" % (RHSv("v"), QQ, W)),
                          cs.st("syl3anc", [Ls(zD, "Z e. %s" % D2), Ls(dvl, "%s e. LW" % DV), wO, p.st("kconsvs", [], "( ( Z e. %s /\\ %s e. LW /\\ %s e. _om ) -> ( %s ` suc %s ) = ( Z ` %s ) )" % (D2, DV, W, QQ, W, W))],
                                "( %s ` suc %s ) = ( Z ` %s )" % (QQ, W, W))], "%s = ( Z ` %s )" % (RHSv("v"), W))
    ef0 = cs.st("eqtr4d", [cs.st("eqtrd", [cs.st("iffalsed", [Lsf(nve, "-. v = K")], "%s = ( X ` U. v )" % IN), lhs], "%s = ( Z ` %s )" % (IN, W)), rhs], "%s = %s" % (IN, RHSv("v")))
    rl = p.st("rexlimdva", [p.st("ex", [ef0], "( %s -> ( v = suc x -> %s = %s ) )" % (cx.H, IN, RHSv("v")))], "( %s -> ( E. x e. _om v = suc x -> %s = %s ) )" % (cf.H, IN, RHSv("v")))
    ef = cf.st("mpd", [exs, rl], "%s = %s" % (IN, RHSv("v")))
    ecase = p.st("pm2.61dan", [ee, ef], "( %s -> %s = %s )" % (cn.H, IN, RHSv("v")))
    IFL = "if ( v e. K , ( X ` v ) , %s )" % IN
    IFR = "if ( v e. K , ( X ` v ) , %s )" % RHSv("v")
    ie = p.st("ifeq2da", [ecase], "( %s -> %s = %s )" % (cv.H, IFL, IFR))
    mq2 = p.st("mpteq2dva", [ie], "( %s -> %s = ( v e. _om |-> %s ) )" % (c.H, XV(DV), IFR))
    cbu = p.st("cbvmptv", [p.st("!cong", [], "( u = v -> if ( u e. K , ( X ` u ) , %s ) = %s )" % (RHSv("u"), IFR))], "%s = ( v e. _om |-> %s )" % (RBX, IFR))
    rbq = c.st("eqtr4d", [mq2, c.st("a1i", [cbu], "%s = ( v e. _om |-> %s )" % (RBX, IFR))], "%s = %s" % (XV(DV), RBX))
    qd = c.st("syl2anc", [zD, dvl, p.st("kconscl", [], "( ( Z e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, DV, QQ, D2))], "%s e. %s" % (QQ, D2))
    rbd = c.st("syl2anc", [c.st("jca", [xD, qd], "( X e. %s /\\ %s e. %s )" % (D2, QQ, D2)), kO, p.st("krbd2", [], "( ( ( X e. %s /\\ %s e. %s ) /\\ K e. _om ) -> %s e. %s )" % (D2, QQ, D2, RBX, D2))], "%s e. %s" % (RBX, D2))
    SRU = "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, RBX, D2, D3)
    k3 = c.st("syl3anc", [bK, yL, c.st("3jca", [sS, rbd, uD], SRU),
                          p.st("kiinsl", [], "( ( B e. KEx /\\ Y e. %s /\\ %s ) -> ( ( KI ` %s ) ` <. S , <. %s , U >. >. ) = ( ( KI ` B ) ` <. %s , <. %s , U >. >. ) )" % (LVS, SRU, ISL, RBX, SD, RBX))],
              "( ( KI ` %s ) ` <. S , <. %s , U >. >. ) = ( ( KI ` B ) ` <. %s , <. %s , U >. >. )" % (ISL, RBX, SD, RBX))
    a1 = c.st("syl", [aE, p.st("!cong", [], "( A = %s -> ( ( KI ` A ) ` <. S , <. X , U >. >. ) = ( ( KI ` %s ) ` <. S , <. X , U >. >. ) )" % (KINS, KINS))],
              "( ( KI ` A ) ` <. S , <. X , U >. >. ) = ( ( KI ` %s ) ` <. S , <. X , U >. >. )" % KINS)
    VA = lambda x: "( ( KI ` %s ) ` <. S , <. %s , U >. >. )" % (ISL, x)
    a2 = c.st("syl", [xv, p.st("!cong", [], "( %s = %s -> %s = %s )" % (XV(LV), XV(DV), VA(XV(LV)), VA(XV(DV))))], "%s = %s" % (VA(XV(LV)), VA(XV(DV))))
    a3 = c.st("syl", [rbq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (XV(DV), RBX, VA(XV(DV)), VA(RBX)))], "%s = %s" % (VA(XV(DV)), VA(RBX)))
    t1 = c.st("eqtrd", [a1, k1], "( ( KI ` A ) ` <. S , <. X , U >. >. ) = %s" % VA(XV(LV)))
    t2 = c.st("eqtrd", [c.st("eqtrd", [t1, a2], "( ( KI ` A ) ` <. S , <. X , U >. >. ) = %s" % VA(XV(DV))), a3], "( ( KI ` A ) ` <. S , <. X , U >. >. ) = %s" % VA(RBX))
    c.st("eqtrd", [t2, k3], KFLDINS_C)
    p.done()


KLIFTSH_H = (("A e. KEx", "K e. _om", "S e. %s" % D1), (("X e. %s" % D2, "U e. %s" % D3), ("Z e. %s" % D2, SHH)))
KLIFTSH_C = "( ( KI ` ( ( KLift ` A ) ` <. K , (/) >. ) ) ` <. S , <. X , U >. >. ) = ( ( KI ` A ) ` <. S , <. Z , U >. >. )"


def gen_kliftsh():
    p = P("kliftsh", "An expression lifted past ` K ` binders has, at a valuation whose shift by ` K ` is ` Z ` , the expression's value at ` Z ` .")
    c = Ctx(p, KLIFTSH_H)
    g = c.get
    aK, kO, sS, xD, uD = g("A e. KEx"), g("K e. _om"), g("S e. %s" % D1), g("X e. %s" % D2), g("U e. %s" % D3)
    SXU = "( S e. %s /\\ X e. %s /\\ U e. %s )" % (D1, D2, D3)
    LIV = "( v e. _om |-> ( X ` if ( v e. (/) , v , ( K +o v ) ) ) )"
    k2 = c.st("syl3anc", [aK, c.st("jca", [kO, c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")], "( K e. _om /\\ (/) e. _om )"), c.st("3jca", [sS, xD, uD], SXU),
                          p.st("kilift", [], "( ( A e. KEx /\\ ( K e. _om /\\ (/) e. _om ) /\\ %s ) -> ( ( KI ` ( ( KLift ` A ) ` <. K , (/) >. ) ) ` <. S , <. X , U >. >. ) = ( ( KI ` A ) ` <. S , <. %s , U >. >. ) )" % (SXU, LIV))],
              "( ( KI ` ( ( KLift ` A ) ` <. K , (/) >. ) ) ` <. S , <. X , U >. >. ) = ( ( KI ` A ) ` <. S , <. %s , U >. >. )" % LIV)
    if1 = p.st("ax-mp", [p.st("noel", [], "-. v e. (/)"), p.st("iffalse", [], "( -. v e. (/) -> if ( v e. (/) , v , ( K +o v ) ) = ( K +o v ) )")], "if ( v e. (/) , v , ( K +o v ) ) = ( K +o v )")
    mq = p.st("mpteq2ia", [p.st("a1i", [p.st("fveq2i", [if1], "( X ` if ( v e. (/) , v , ( K +o v ) ) ) = ( X ` ( K +o v ) )")], "( v e. _om -> ( X ` if ( v e. (/) , v , ( K +o v ) ) ) = ( X ` ( K +o v ) ) )")],
              "%s = ( v e. _om |-> ( X ` ( K +o v ) ) )" % LIV)
    lz = c.st("eqtrd", [c.st("a1i", [mq], "%s = ( v e. _om |-> ( X ` ( K +o v ) ) )" % LIV), shift_is_z(p, c, lambda cx, st: up(p, g(st), st, [c.H, cx.H]) if cx is not c else g(st))], "%s = Z" % LIV)
    c.st("eqtrd", [k2, c.st("syl", [lz, p.st("!cong", [], "( %s = Z -> ( ( KI ` A ) ` <. S , <. %s , U >. >. ) = ( ( KI ` A ) ` <. S , <. Z , U >. >. ) )" % (LIV, LIV))],
                            "( ( KI ` A ) ` <. S , <. %s , U >. >. ) = ( ( KI ` A ) ` <. S , <. Z , U >. >. )" % LIV)], KLIFTSH_C)
    p.done()


def gen_ktueqrb():
    p = P("ktueqrb", "A rebased valuation has the same first ` N ` values, so the same tuple of them.")
    c = Ctx(p, ("V e. _V", "Q e. _V", "N e. _om"))
    g = c.get
    R = RB("V", "N", "Q")
    BODY = lambda k: "( %s ` %s ) = ( V ` %s )" % (R, k, k)

    def pk(ck):
        kN = ck.get("k e. N")
        kO = ck.st("syl2anc", [kN, up(p, g("N e. _om"), "N e. _om", [c.H, ck.H]), p.st("elnn", [], "( ( k e. N /\\ N e. _om ) -> k e. _om )")], "k e. _om")
        IFk = "if ( k e. N , ( V ` k ) , ( Q ` ( KSb ` <. k , N >. ) ) )"
        fv = ck.st("syl2anc", [kO, ck.st("a1i", [p.st("ifex", [p.st("fvex", [], "( V ` k ) e. _V"), p.st("fvex", [], "( Q ` ( KSb ` <. k , N >. ) ) e. _V")], "%s e. _V" % IFk)], "%s e. _V" % IFk),
                               p.st("fvmptg", [p.st("!cong", [], "( u = k -> if ( u e. N , ( V ` u ) , ( Q ` ( KSb ` <. u , N >. ) ) ) = %s )" % IFk), p.st("eqid", [], "%s = %s" % (R, R))],
                                    "( ( k e. _om /\\ %s e. _V ) -> ( %s ` k ) = %s )" % (IFk, R, IFk))], "( %s ` k ) = %s" % (R, IFk))
        return ck.st("eqtrd", [fv, ck.st("iftrued", [kN], "%s = ( V ` k )" % IFk)], BODY("k"))
    from k13c import ral_intro
    al = ral_intro(p, c, "k", "k", "N", BODY, pk)
    HH = "( ( ( %s e. _V /\\ V e. _V ) /\\ N e. _om ) /\\ A. k e. N %s )" % (R, BODY("k"))
    hh = c.st("jca", [c.st("jca", [c.st("jca", [c.st("a1i", [kh.mptex(p, R)], "%s e. _V" % R), g("V e. _V")], "( %s e. _V /\\ V e. _V )" % R), g("N e. _om")],
                               "( ( %s e. _V /\\ V e. _V ) /\\ N e. _om )" % R), al], HH)
    c.st("syl", [hh, p.st("ktueq", [], "( %s -> ( %s KTu N ) = ( V KTu N ) )" % (HH, R))], "( %s KTu N ) = ( V KTu N )" % R)
    p.done()


if __name__ == "__main__":
    gen_kfldins()
    gen_kliftsh()
    gen_ktueqrb()
    open("k64c.msrc", "w").write("\n".join(kh.L) + "\n")
