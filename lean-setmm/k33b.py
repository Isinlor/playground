#!/usr/bin/env python3
"""Step 4b (k33, the environment step), second part: the existence of the
model of an environment extended by a declaration with recursive fields.
The assignment is built in three stages, each from the previous one: the
type former's value ` KVib ` from the old assignment ` T ` ( ` U0 ` ), the
constructors' values ` KVcb ` at ` U0 ` ( ` U1 ` , ` kindu1r ` ), and the
recursor's value ` KVrb ` at ` U1 ` ( ` UU ` ); the values computed at an
earlier stage equal those at the final assignment because they depend only
on the names the declaration's types mention ( ` kvcbnm ` , ` kvrbnm ` ,
with the constructor types' names among the old names and the type
former's, ` knmcsr ` ).  The semantic hypotheses that mention the assignment
are stated for every assignment that agrees with ` T ` on the old names and
gives the type former its value ( ` HSEM ` ); the one that gives the
constructors their values follows from the construction.  Then
` kindur ` (the assignment exists) and ` kindexr ` (the extended environment
has a model).  Writes k33b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import DM
from k16b import HD_t, GC, GCo, Cs, Fs, Ks, Bs, Pp, Qq, Mm, As, Is, NN
from k16c import KIl
from k19a import NM, PM, knmtel_at, NTELR, NMD
from k20a import NMS
import k20c as K20
import k20d as K20D
import k24a
import k24d
import k28a
import k28m
import k28o
import k28p
import k30o
import k32a
import k32b
import k33a
from k33a import L0, LJ, LS, LSJ, CJ, LV, CVJ, split_tree, _norm
from k30y import pick
del kh.L[:]

grp = k30o.grp
W_ = K20D.W_
CV1, Z0 = K20D.CV1, K20D.Z0
INJ = K20D.INJ
VCB, VRB = k24a.VCB, k28a.VRB
VIBt = k24a.VIB("D", "T")
Y_ = "dom ( 1st ` E )"
YI = "( Y u. { %s } )" % Is
MPK = "( r' e. %s |-> %s )" % (Mm, Ks("r'"))
RNK = "ran %s" % MPK
YP = "( %s u. %s )" % (YI, RNK)
AGRx = lambda u: "A. o e. Y ( T ` o ) = ( %s ` o )" % u
UIVx = lambda u: "( %s ` %s ) = %s" % (u, Is, VIBt)
UKx = lambda u, j: "( %s ` %s ) = %s" % (u, Ks(j), VCB("D", j, "T", u))
KVCALLx = lambda u: "A. j e. %s %s" % (Mm, UKx(u, "j"))
URx = lambda u: "( %s ` R ) = %s" % (u, VRB("D", "T", u))
assert k28m.UK == UKx("U", "J")

# ------------------------------------------------------------------ the context
UKZ = _norm("A. z e. %s %s" % (k28o.XPz, k28o.PJZb(k28m.UK, "z")))
XPZN = _norm(k28o.XPz)
assert UKZ == "A. z e. %s A. m e. %s %s" % (XPZN, Mm, UKx("U", "m")) and UKZ in LS
L0X = [l for l in L0 if "U" not in l.split()]
assert set(L0) - set(L0X) == {"U e. %s" % D3, UIVx("U"), AGRx("U"), URx("U")}
LJX = [l for l in LJ if "U" not in l.split()]
assert set(LJ) - set(LJX) == {UKx("U", "J")}
LS0 = [l for l in LS if "U" not in l.split()]
LSU = [l for l in LS if "U" in l.split() and l != UKZ]
FRESHR = ["-. R e. Y", "A. j e. %s -. %s e. Y" % (Mm, Ks("j")), "-. %s = R" % Is,
          "A. j e. %s ( -. %s = %s /\\ -. %s = R )" % (Mm, Ks("j"), Is, Ks("j")), INJ]
NJj = lambda j: "( %s +o %s )" % (Pp, Fs(j))
NMCR = "A. j e. %s %s" % (Mm, NMS(Cs("j"), NJj("j"), YI))
PERJX = "A. %s e. %s %s" % (CVJ, Mm, CJ(LJX, CVJ))
SEMTB = lambda z: tstr(grp([tsub(l, {"S": z}) for l in LS0]))
SEMT = "A. %s e. %s %s" % (LV, D1, SEMTB(LV))
HBt = lambda u, z: grp([tsub(l, {"S": z, "U": u}) for l in LSU] + ["A. j e. %s %s" % (Mm, tsub(CJ(LSJ, "j"), {"S": z, "U": u}))])
HB = lambda u, z: tstr(HBt(u, z))
GV = "g'"
HSB = lambda u: "( ( %s /\\ %s ) -> A. %s e. %s %s )" % (AGRx(u), UIVx(u), LV, D1, HB(u, LV))
HSEM = "A. %s e. %s %s" % (GV, D3, HSB(GV))
KINDUR_L = ["T e. %s" % D3] + L0X + [PERJX, NMCR] + FRESHR + [SEMT, HSEM]
KINDUR_H = grp(KINDUR_L)
NV = "n"
BODYUR = lambda u: "( %s /\\ ( %s /\\ %s ) /\\ %s )" % (AGRx(u), UIVx(u), KVCALLx(u), URx(u))
KINDUR = "E. %s e. %s %s" % (NV, D3, BODYUR(NV))
assert NV not in tstr(KINDUR_H).split() and GV not in tstr(k33a.KINDR_H).split()
KINDXR_L = ["T KMod E", "E e. KScp"] + [tsub(l, {"Y": Y_}) for l in KINDUR_L[1:]]
KINDXR_H = grp(KINDXR_L)
KINDXR = "E. l l KMod %s" % k33a.EXTR
assert "l" not in tstr(KINDXR_H).split() and "l" not in k33a.EXTR.split()


# ------------------------------------------------------------------ changing an assignment at one name
UUv = lambda nv, V, X, R: "( %s e. _om |-> if ( %s = %s , %s , ( %s ` %s ) ) )" % (nv, nv, R, W_(X), V, nv)


def KUPDv(nv, yv):
    F = UUv(nv, "V", "X", "R")
    return "( %s e. %s /\\ ( %s ` R ) = %s /\\ A. %s e. _om ( -. %s = R -> ( %s ` %s ) = ( V ` %s ) ) )" % (F, D3, F, W_("X"), yv, yv, F, yv, yv)


def gen_kupdv(name, nv, yv):
    p = P(name, "Changing an assignment at one name: the result is an assignment, with the new value there and the old values elsewhere.")
    c = Ctx(p, ("V e. %s" % D3, "R e. _om"))
    F = UUv(nv, "V", "X", "R")
    body = lambda v: "if ( %s = R , %s , ( V ` %s ) )" % (v, W_("X"), v)
    wl = p.st("kwlw", [], "%s e. %s" % (W_("X"), CV1))

    def pv(c2):
        return c2.st("syl2anc", [c2.st("a1i", [wl], "%s e. %s" % (W_("X"), CV1)), K20D.tval(p, c2, c2.get("V e. %s" % D3), nv, c2.get("%s e. _om" % nv), "V"),
                                 p.st("ifcl", [], "( ( %s e. %s /\\ ( V ` %s ) e. %s ) -> %s e. %s )" % (W_("X"), CV1, nv, CV1, body(nv), CV1))], "%s e. %s" % (body(nv), CV1))
    d3 = K20D.d3_of(p, c, F, nv, body, pv)
    wV = p.st("elexi", [wl], "%s e. _V" % W_("X"))
    fvx = lambda x: K20D.fv_mpt(p, nv, F, body, x, p.st("ifex", [wV, p.st("fvex", [], "( V ` %s ) e. _V" % x)], "%s e. _V" % body(x)))
    rR = c.st("syl", [c.get("R e. _om"), fvx("R")], "( %s ` R ) = %s" % (F, body("R")))
    rR2 = c.st("eqtrd", [rR, c.st("a1i", [p.st("ax-mp", [p.st("eqid", [], "R = R"), p.st("iftrue", [], "( R = R -> %s = %s )" % (body("R"), W_("X")))], "%s = %s" % (body("R"), W_("X")))], "%s = %s" % (body("R"), W_("X")))],
                "( %s ` R ) = %s" % (F, W_("X")))
    cb = Ctx(p, (c.t, "%s e. _om" % yv))
    cn = Ctx(p, (cb.t, "-. %s = R" % yv))
    e1 = cn.st("syl", [cn.get("%s e. _om" % yv), fvx(yv)], "( %s ` %s ) = %s" % (F, yv, body(yv)))
    e2 = cn.st("syl", [cn.get("-. %s = R" % yv), p.st("iffalse", [], "( -. %s = R -> %s = ( V ` %s ) )" % (yv, body(yv), yv))], "%s = ( V ` %s )" % (body(yv), yv))
    e3 = cn.st("eqtrd", [e1, e2], "( %s ` %s ) = ( V ` %s )" % (F, yv, yv))
    r = p.st("ralrimiva", [p.st("ex", [e3], "( %s -> ( -. %s = R -> ( %s ` %s ) = ( V ` %s ) ) )" % (cb.H, yv, F, yv, yv))],
             "( %s -> A. %s e. _om ( -. %s = R -> ( %s ` %s ) = ( V ` %s ) ) )" % (c.H, yv, yv, F, yv, yv))
    c.st("3jca", [d3, rR2, r], KUPDv(nv, yv))
    p.done()


# ------------------------------------------------------------------ the constructors' values
EXKr = lambda x: "E. b' e. %s %s = %s" % (Mm, x, Ks("b'"))
IOTr = lambda x: "( iota_ b' e. %s %s = %s )" % (Mm, x, Ks("b'"))
VCBV = lambda j: VCB("D", j, "T", "V")
IF1R = lambda x: "if ( %s , %s , ( V ` %s ) )" % (EXKr(x), W_(VCBV(IOTr(x))), x)
U1RV = "( d' e. _om |-> %s )" % IF1R("d'")
KU1R_H = (("V e. %s" % D3, "Y e. %s" % PM), ("A. j e. %s %s e. _om" % (Mm, Ks("j")), "A. j e. %s -. %s e. Y" % (Mm, Ks("j"))), INJ)
KU1RC = lambda j: "( %s ` %s ) = %s" % (U1RV, Ks(j), W_(VCBV(j)))
KU1R = "( %s e. %s /\\ A. j e. %s %s /\\ A. o e. Y ( %s ` o ) = ( V ` o ) )" % (U1RV, D3, Mm, KU1RC("j"), U1RV)
CVu = "m'"


def gen_kindu1r():
    p = P("kindu1r", "The assignment that gives the constructors of a declaration with recursive fields the values of ` KVcb ` at ` V ` (made total) and keeps the values of ` V ` elsewhere.")
    c = Ctx(p, KU1R_H)
    g = c.get
    wl = lambda X: p.st("kwlw", [], "%s e. %s" % (W_(X), CV1))
    wv = lambda X: p.st("elexi", [wl(X)], "%s e. _V" % W_(X))
    vx_ = lambda x: p.st("ifex", [wv(VCBV(IOTr(x))), p.st("fvex", [], "( V ` %s ) e. _V" % x)], "%s e. _V" % IF1R(x))
    fvx = lambda x: K20D.fv_mpt(p, "d'", U1RV, IF1R, x, vx_(x))

    def pv(c2):
        x = "d'"
        return c2.st("syl2anc", [c2.st("a1i", [wl(VCBV(IOTr(x)))], "%s e. %s" % (W_(VCBV(IOTr(x))), CV1)), K20D.tval(p, c2, c2.get("V e. %s" % D3), x, c2.get("d' e. _om"), "V"),
                                 p.st("ifcl", [], "( ( %s e. %s /\\ ( V ` %s ) e. %s ) -> %s e. %s )" % (W_(VCBV(IOTr(x))), CV1, x, CV1, IF1R(x), CV1))], "%s e. %s" % (IF1R(x), CV1))
    d3 = K20D.d3_of(p, c, U1RV, "d'", IF1R, pv)

    def pc(c2):
        mM = c2.get("%s e. %s" % (CVu, Mm))
        kw = rsp_at(p, c2, "j", CVu, Mm, lambda j: "%s e. _om" % Ks(j), c2.get("A. j e. %s %s e. _om" % (Mm, Ks("j"))), mM)
        K0 = Ks(CVu)
        f1 = c2.st("syl", [kw, fvx(K0)], "( %s ` %s ) = %s" % (U1RV, K0, IF1R(K0)))
        ex = c2.st("sylancl", [mM, p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("rspcev", [p.st("!cong", [], "( b' = %s -> ( %s = %s <-> %s = %s ) )" % (CVu, K0, Ks("b'"), K0, K0))],
                                                                         "( ( %s e. %s /\\ %s = %s ) -> %s )" % (CVu, Mm, K0, K0, EXKr(K0)))], EXKr(K0))
        f3 = c2.st("syl", [ex, p.st("iftrue", [], "( %s -> %s = %s )" % (EXKr(K0), IF1R(K0), W_(VCBV(IOTr(K0)))))], "%s = %s" % (IF1R(K0), W_(VCBV(IOTr(K0)))))
        cb = Ctx(p, (c2.t, "b' e. %s" % Mm))
        bM = cb.get("b' e. %s" % Mm)
        inj = rsp_at(p, cb, "k", "b'", Mm, lambda k: "( %s = %s -> %s = %s )" % (K0, Ks(k), CVu, k),
                     rsp_at(p, cb, "j", CVu, Mm, lambda j: "A. k e. %s ( %s = %s -> %s = k )" % (Mm, Ks(j), Ks("k"), j), cb.get(INJ), up(p, mM, "%s e. %s" % (CVu, Mm), [c2.H, cb.H])), bM)
        fw = cb.st("imbitrdi", [inj, p.st("eqcom", [], "( %s = b' <-> b' = %s )" % (CVu, CVu))], "( %s = %s -> b' = %s )" % (K0, Ks("b'"), CVu))
        bw0 = p.st("mpbiri", [p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("!cong", [], "( b' = %s -> ( %s = %s <-> %s = %s ) )" % (CVu, K0, Ks("b'"), K0, K0))], "( b' = %s -> %s = %s )" % (CVu, K0, Ks("b'")))
        bi = cb.st("impbid", [fw, cb.st("a1i", [bw0], "( b' = %s -> %s = %s )" % (CVu, K0, Ks("b'")))], "( %s = %s <-> b' = %s )" % (K0, Ks("b'"), CVu))
        io = p.st("riota5", [mM, bi], "( %s -> %s = %s )" % (c2.H, IOTr(K0), CVu))
        f4 = c2.st("syl", [io, p.st("!cong", [], "( %s = %s -> %s = %s )" % (IOTr(K0), CVu, W_(VCBV(IOTr(K0))), W_(VCBV(CVu))))], "%s = %s" % (W_(VCBV(IOTr(K0))), W_(VCBV(CVu))))
        return c2.st("eqtrd", [c2.st("eqtrd", [f1, f3], "( %s ` %s ) = %s" % (U1RV, K0, W_(VCBV(IOTr(K0))))), f4], KU1RC(CVu))
    rc = ral_intro(p, c, "j", CVu, Mm, KU1RC, pc)

    def po(c2):
        oY = c2.get("o e. Y")
        yo = c2.st("syl", [c2.get("Y e. %s" % PM), p.st("elpwi", [], "( Y e. %s -> Y C_ _om )" % PM)], "Y C_ _om")
        oo = c2.st("sseldd", [yo, oY], "o e. _om")

        def pb(c3):
            nk = rsp_at(p, c3, "j", "b'", Mm, lambda j: "-. %s e. Y" % Ks(j), c3.get("A. j e. %s -. %s e. Y" % (Mm, Ks("j"))), c3.get("b' e. %s" % Mm))
            return c3.st("neneqd", [c3.st("syl2anc", [up(p, oY, "o e. Y", [c2.H, c3.H]), nk, p.st("nelne2", [], "( ( o e. Y /\\ -. %s e. Y ) -> o =/= %s )" % (Ks("b'"), Ks("b'")))], "o =/= %s" % Ks("b'"))], "-. o = %s" % Ks("b'"))
        rb = ral_intro(p, c2, "b'", "b'", Mm, lambda b: "-. o = %s" % Ks(b), pb)
        nx = c2.st("sylib", [rb, p.st("ralnex", [], "( A. b' e. %s -. o = %s <-> -. %s )" % (Mm, Ks("b'"), EXKr("o")))], "-. %s" % EXKr("o"))
        f1 = c2.st("syl", [oo, fvx("o")], "( %s ` o ) = %s" % (U1RV, IF1R("o")))
        f3 = c2.st("syl", [nx, p.st("iffalse", [], "( -. %s -> %s = ( V ` o ) )" % (EXKr("o"), IF1R("o")))], "%s = ( V ` o )" % IF1R("o"))
        return c2.st("eqtrd", [f1, f3], "( %s ` o ) = ( V ` o )" % U1RV)
    ro = ral_intro(p, c, "o", "o", "Y", lambda o: "( %s ` %s ) = ( V ` %s )" % (U1RV, o, o), po)
    c.st("3jca", [d3, rc, ro], KU1R)
    p.done()


# ------------------------------------------------------------------ the constants of a constructor's type
NJ = NJj("J")
BJ = Bs("J")
SPNJ, SPHJ = K20.SPNj("J"), K20.SPHj("J")
NMGD = "A. o e. %s %s" % (NN, NM("( %s KAg o )" % BJ, "Y"))
NMCX = NMS(Cs("J"), NJ, "X")
KNMCSR_H = ((HD_t[0], "J e. %s" % Mm, GCo("J")), (SPNJ, SPHJ), (("Y e. %s" % PM, "X e. %s" % PM, "M e. %s" % PM), ("Y C_ M", "X C_ M", "%s e. M" % Is), (NMCX, NMGD)))
KNMCSR = NM(Cs("J"), "M")


def gen_knmcsr():
    from k14b import bd_pi
    from k16d import kps_le_n
    p = P("knmcsr", "The constants of a constructor's type are in ` M ` if those of its binder domains and of the index arguments of its result type are, and the type former's name is.")
    c = Ctx(p, KNMCSR_H)
    g = c.get
    gc = g(GCo("J"))
    G2 = "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (Ks("J"), KPS(Cs("J"), NJ), Qq, BJ)
    assert GCo("J") == "( ( %s e. KEx /\\ %s e. _om ) /\\ %s )" % (Cs("J"), Fs("J"), G2)
    g1 = c.st("simpld", [gc], "( %s e. KEx /\\ %s e. _om )" % (Cs("J"), Fs("J")))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs("J")), c.st("simprd", [g1], "%s e. _om" % Fs("J"))
    kpC = c.st("simp2d", [c.st("simprd", [gc], G2)], KPS(Cs("J"), NJ))
    sP, sQ = g("%s e. _om" % Pp), g("%s e. _om" % Qq)
    Ml = g("M e. %s" % PM)
    nJ = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Fs("J"), NJ))], "%s e. _om" % NJ)
    nn = c.st("syl2anc", [sP, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    tel = knmtel_at(p, c, Cs("J"), sC, NJ, nJ, kpC, "M", Ml)

    def pdm(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        wN = c2.get("w' e. %s" % NJ)
        nmX = rsp_at(p, c2, "k", "w'", NJ, lambda k: NM(DM(Cs("J"), k), "X"), c2.get(NMCX), wN)
        wo = c2.st("syl2anc", [wN, L(nJ, "%s e. _om" % NJ), p.st("elnn", [], "( ( w' e. %s /\\ %s e. _om ) -> w' e. _om )" % (NJ, NJ))], "w' e. _om")
        sw = c2.st("sylc", [c2.st("syl", [L(nJ, "%s e. _om" % NJ), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (NJ, NJ))], "Ord %s" % NJ), wN,
                            p.st("ordsucss", [], "( Ord %s -> ( w' e. %s -> suc w' C_ %s ) )" % (NJ, NJ, NJ))], "suc w' C_ %s" % NJ)
        kps1 = kps_le_n(p, c2, Cs("J"), "suc w'", NJ, None, None, sw, L(kpC, KPS(Cs("J"), NJ)))
        bp = bd_pi(p, c2, Cs("J"), L(sC, "%s e. KEx" % Cs("J")), "w'", wo, kps1)
        assert bp["A"] == DM(Cs("J"), "w'")
        return K20D.knmss_at(p, c2, DM(Cs("J"), "w'"), bp["aK"], c2.get("X e. %s" % PM), c2.get("M e. %s" % PM), c2.get("X C_ M"), nmX, Y="X")
    adm = ral_intro(p, c, "o", "w'", NJ, lambda o: NMD(Cs("J"), "M", o), pdm)
    bK = c.st("syl3anc", [sC, nJ, kpC, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs("J"), NJ, KPS(Cs("J"), NJ), BJ))], "%s e. KEx" % BJ)
    spn = g(SPNJ)
    assert SPNJ == K20D.SPA_(BJ, NN)
    sp = K20D.knmsp_at(p, c, BJ, bK, NN, nn, spn, "M", Ml)
    LVt = "( i e. _om |-> <. 4o , i >. )"
    HDt = "<. 2o , <. %s , %s >. >." % (Is, LVt)
    assert SPHJ == "( %s KSp %s ) = %s" % (BJ, NN, HDt)
    lvV = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % LVt)
    from k19a import NMv
    hd0 = c.st("syl", [Ml, p.st("knmcv", [p.st("fvex", [], "%s e. _V" % Is), lvV], "( M e. %s -> %s = if ( %s e. M , 1o , (/) ) )" % (PM, NMv(HDt, "M"), Is))], "%s = if ( %s e. M , 1o , (/) )" % (NMv(HDt, "M"), Is))
    hd1 = c.st("eqtrd", [hd0, c.st("syl", [g("%s e. M" % Is), p.st("iftrue", [], "( %s e. M -> if ( %s e. M , 1o , (/) ) = 1o )" % (Is, Is))], "if ( %s e. M , 1o , (/) ) = 1o" % Is)], NM(HDt, "M"))
    from k19a import nm_eq
    hd = c.st("mpbird", [hd1, nm_eq(p, c, g(SPHJ), "( %s KSp %s )" % (BJ, NN), HDt, "M")], NM("( %s KSp %s )" % (BJ, NN), "M"))
    kx = c.st("syl3anc", [bK, nn, spn, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (BJ, NN, SPNJ, BJ, NN, NN, BJ))],
              "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (BJ, NN, NN, BJ))
    agK = c.st("simprd", [kx], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, BJ))
    AGo = lambda o: "( %s KAg %s )" % (BJ, o)

    def parg(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        wN = c2.get("w' e. %s" % NN)
        nY = rsp_at(p, c2, "o", "w'", NN, lambda o: NM(AGo(o), "Y"), c2.get(NMGD), wN)
        aK = rsp_at(p, c2, "o", "w'", NN, lambda o: "%s e. KEx" % AGo(o), L(agK, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, BJ)), wN)
        return K20D.knmss_at(p, c2, AGo("w'"), aK, c2.get("Y e. %s" % PM), c2.get("M e. %s" % PM), c2.get("Y C_ M"), nY)
    aM = ral_intro(p, c, "o", "w'", NN, lambda o: NM(AGo(o), "M"), parg)
    body = c.st("mpbird", [c.st("jca", [aM, hd], K20D.NSPR(BJ, "M", NN)), sp], NM(BJ, "M"))
    c.st("mpbird", [c.st("jca", [adm, body], NTELR(Cs("J"), "M", NJ)), tel], KNMCSR)
    p.done()


# ------------------------------------------------------------------ the shape of the recursive fields with more names
import k24n
import k30y
from k24a import RP, NY
from k24a import DM as DMa
SPKA = k30y.SPKA
G3R = k30y.G3R
assert G3R in L0 and SPKA in L0
KSPKM_H = (("Y e. %s" % PM, "M e. %s" % PM, "Y C_ M"), ("%s e. _om" % Pp, "%s e. _om" % Qq), (G3R, SPKA))
KSPKM = tsub(SPKA, {"Y": "M"})


def spk_parts(a, b, Y):
    BKs = tsub(k24n.BK(b), {"J": a})
    NYs = tsub(k24n.NYK(b), {"J": a})
    A_ = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NN, BKs)
    B_ = "( %s KSp %s ) = %s" % (BKs, NN, k24n.IC)
    C_ = "A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( ( %s +o %s ) +o w ) >." % (Pp, BKs, Qq, NYs, b)
    D_ = "A. o e. %s %s" % (NN, NM("( %s KAg o )" % BKs, Y))
    assert "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (A_, B_, C_, D_) == tsub(k24n.SPKb(b), {"J": a, "Y": Y})
    return BKs, (A_, B_, C_, D_)


def gen_kspkm():
    p = P("kspkm", "The shape condition of the recursive fields, with the constants of the index arguments in ` Y ` , holds with any larger set of names.")
    c = Ctx(p, KSPKM_H)
    toks = set(tstr(c.t).split()) | set(KSPKM.split())
    AV, BV, OV = pick(toks, 3)
    Yl, Ml, ssl = c.get("Y e. %s" % PM), c.get("M e. %s" % PM), c.get("Y C_ M")
    nn = c.st("syl2anc", [c.get("%s e. _om" % Pp), c.get("%s e. _om" % Qq), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    SPj = lambda j, Y: tsub(k30y.SPKp, {"J": j, "Y": Y})
    RFb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o )" % (DMa("D", o, k), NY(DMa("D", o, k)), NY(DMa("D", o, k)), DMa("D", o, k))
    RFo = lambda o: "A. k e. %s %s" % (RP("D", o), RFb(o, "k"))
    assert G3R == "A. o e. %s %s" % (Mm, RFo("o"))

    def pj(c2):
        ch2 = [c.H, c2.H]
        aM = c2.get("%s e. %s" % (AV, Mm))
        spa = rsp_at(p, c2, "j'", AV, Mm, lambda j: SPj(j, "Y"), up(p, c.get(SPKA), SPKA, ch2), aM)
        rfa = rsp_at(p, c2, "o", AV, Mm, RFo, up(p, c.get(G3R), G3R, ch2), aM)
        RPa = RP("D", AV)

        def pk(c3):
            ch3 = [c2.H, c3.H]
            ch13 = [c.H, c2.H, c3.H]
            kR = c3.get("%s e. %s" % (BV, RPa))
            BKs, (A_, B_, C_, D_) = spk_parts(AV, BV, "Y")
            sk = rsp_at(p, c3, "k", BV, RPa, lambda k: tsub(k24n.SPKb(k), {"J": AV}), up(p, spa, SPj(AV, "Y"), ch3), kR)
            rk = rsp_at(p, c3, "k", BV, RPa, lambda k: RFb(AV, k), up(p, rfa, RFo(AV), ch3), kR)
            ab = c3.st("simpld", [sk], "( %s /\\ %s )" % (A_, B_))
            cd = c3.st("simprd", [sk], "( %s /\\ %s )" % (C_, D_))
            spn, cw, nmY = c3.st("simpld", [ab], A_), c3.st("simpld", [cd], C_), c3.st("simprd", [cd], D_)
            dm = DMa("D", AV, BV)
            ny = NY(dm)
            dK, nyo = c3.st("simp1d", [rk], "%s e. KEx" % dm), c3.st("simp2d", [rk], "%s e. _om" % ny)
            kpj = c3.st("simp3d", [rk], "A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o" % (ny, dm))
            kpk = c3.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (dm, dm))],
                                                "( A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> %s )" % (ny, dm, KPS(dm, ny)))], KPS(dm, ny))
            assert BKs == "( ( KBd ` %s ) ` %s )" % (dm, ny)
            bK = c3.st("syl3anc", [dK, nyo, kpk, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (dm, ny, KPS(dm, ny), BKs))], "%s e. KEx" % BKs)
            kx = c3.st("syl3anc", [bK, up(p, nn, "%s e. _om" % NN, ch13), spn, p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> ( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx ) )" % (BKs, NN, A_, BKs, NN, NN, BKs))],
                       "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (BKs, NN, NN, BKs))
            agK = c3.st("simprd", [kx], "A. o e. %s ( %s KAg o ) e. KEx" % (NN, BKs))
            AGo = lambda o: "( %s KAg %s )" % (BKs, o)

            def po(c4):
                ch4 = [c3.H, c4.H]
                ch14 = [c.H, c2.H, c3.H, c4.H]
                oN = c4.get("%s e. %s" % (OV, NN))
                nY = rsp_at(p, c4, "o", OV, NN, lambda o: NM(AGo(o), "Y"), up(p, nmY, D_, ch4), oN)
                aK = rsp_at(p, c4, "o", OV, NN, lambda o: "%s e. KEx" % AGo(o), up(p, agK, "A. o e. %s ( %s KAg o ) e. KEx" % (NN, BKs), ch4), oN)
                return K20D.knmss_at(p, c4, AGo(OV), aK, up(p, Yl, "Y e. %s" % PM, ch14), up(p, Ml, "M e. %s" % PM, ch14), up(p, ssl, "Y C_ M", ch14), nY)
            nmM = ral_intro(p, c3, "o", OV, NN, lambda o: NM(AGo(o), "M"), po)
            _, (A2, B2, C2, D2_) = spk_parts(AV, BV, "M")
            return c3.st("jca", [ab, c3.st("jca", [cw, nmM], "( %s /\\ %s )" % (C2, D2_))], tsub(k24n.SPKb(BV), {"J": AV, "Y": "M"}))
        return ral_intro(p, c2, "k", BV, RPa, lambda k: tsub(k24n.SPKb(k), {"J": AV, "Y": "M"}), pk)
    ral_intro(p, c, "j'", AV, Mm, lambda j: SPj(j, "M"), pj)
    p.done()


# ------------------------------------------------------------------ helpers over the context
def mem_cv1g(p, c, X, valeq, body, typ, zv):
    """( H -> X e. CV1 ) from ( H -> X = body ) , body = ( s e. D1 |-> ( F ` A ) ) , typ(c2) giving ( c2.H -> ( X ` zv ) e. LW ) in c2 = c + zv e. D1"""
    al = ral_intro(p, c, "s", zv, D1, lambda s_: "( %s ` %s ) e. LW" % (X, s_), typ)
    assert body.startswith("( s e. %s |-> ( " % D1)
    km = p.st("kmptlw", [], "( ( %s = %s /\\ A. s e. %s ( %s ` s ) e. LW ) -> %s e. %s )" % (X, body, D1, X, X, CV1))
    return c.st("syl2anc", [valeq, al, km], "%s e. %s" % (X, CV1))


def con_factsx(p, c, cx, chain, m, YY):
    jl = cx.get("%s e. %s" % (m, Mm))
    PJ = tsub(PERJX, {"Y": YY})
    al = rsp_at(p, cx, CVJ, m, Mm, lambda j: tsub(CJ(LJX, j), {"Y": YY}), up(p, c.get(PJ), PJ, chain), jl)
    out = split_tree(p, cx, al, grp([tsub(l, {"J": m, "Y": YY}) for l in LJX]))
    out["%s e. %s" % (m, Mm)] = jl
    return out


def semt_facts(p, c, cx, chain, z, zl, YY):
    ST = tsub(SEMT, {"Y": YY})
    a = rsp_at(p, cx, LV, z, D1, lambda zz: tsub(SEMTB(zz), {"Y": YY}), up(p, c.get(ST), ST, chain), zl)
    return split_tree(p, cx, a, grp([tsub(l, {"S": z, "Y": YY}) for l in LS0]))


def hsem_facts(p, c, cx, chain, u, ul, agl, uivl, z, zl, YY, m=None, ml=None):
    """the semantic leaves at the assignment u (agreeing with T on the old names, the type former's value at I) and the level z (and the constructor m)"""
    HS = tsub(HSEM, {"Y": YY})
    h = rsp_at(p, cx, GV, u, D3, lambda uu: tsub(HSB(uu), {"Y": YY}), up(p, c.get(HS), HS, chain), ul)
    PR = "( %s /\\ %s )" % (tsub(AGRx(u), {"Y": YY}), UIVx(u))
    a = cx.st("mpd", [cx.st("jca", [agl, uivl], PR), h], "A. %s e. %s %s" % (LV, D1, tsub(HB(u, LV), {"Y": YY})))
    b = rsp_at(p, cx, LV, z, D1, lambda zz: tsub(HB(u, zz), {"Y": YY}), a, zl)
    f = split_tree(p, cx, b, tinst(HBt(u, z), {"Y": YY}))
    if m is not None:
        AJ = "A. j e. %s %s" % (Mm, tsub(CJ(LSJ, "j"), {"S": z, "U": u, "Y": YY}))
        al = rsp_at(p, cx, "j", m, Mm, lambda j: tsub(CJ(LSJ, j), {"S": z, "U": u, "Y": YY}), f[AJ], ml)
        f.update(split_tree(p, cx, al, grp([tsub(l, {"J": m, "S": z, "U": u, "Y": YY}) for l in LSJ])))
    return f


def ukz_fact(p, cx, u, kvcl, z, zv, YY):
    """the leaf giving the constructors their values, at every parameters' valuation, from KVCALL"""
    XP = tsub(XPZN, {"S": z, "U": u, "Y": YY})
    BM = "A. m e. %s %s" % (Mm, UKx(u, "m"))
    cb = cx.st("sylib", [kvcl, p.st("cbvralvw", [p.st("!cong", [], "( j = m -> ( %s <-> %s ) )" % (UKx(u, "j"), UKx(u, "m")))], "( %s <-> %s )" % (KVCALLx(u), BM))], BM)
    lab = ral_intro(p, cx, "z", zv, XP, lambda _z: BM, lambda c5: up(p, cb, BM, [cx.H, c5.H]))
    s = "A. z e. %s %s" % (XP, BM)
    assert s == tsub(UKZ, {"S": z, "U": u, "Y": YY})
    return s, lab


def nun(p, c, x, A_, B_, nA, nB):
    o_ = c.st("mpbird", [c.st("jca", [nA, nB], "( -. %s e. %s /\\ -. %s e. %s )" % (x, A_, x, B_)),
                         c.st("a1i", [p.st("ioran", [], "( -. ( %s e. %s \\/ %s e. %s ) <-> ( -. %s e. %s /\\ -. %s e. %s ) )" % (x, A_, x, B_, x, A_, x, B_))],
                              "( -. ( %s e. %s \\/ %s e. %s ) <-> ( -. %s e. %s /\\ -. %s e. %s ) )" % (x, A_, x, B_, x, A_, x, B_))], "-. ( %s e. %s \\/ %s e. %s )" % (x, A_, x, B_))
    return c.st("mtbird", [o_, c.st("a1i", [p.st("elun", [], "( %s e. ( %s u. %s ) <-> ( %s e. %s \\/ %s e. %s ) )" % (x, A_, B_, x, A_, x, B_))],
                                    "( %s e. ( %s u. %s ) <-> ( %s e. %s \\/ %s e. %s ) )" % (x, A_, B_, x, A_, x, B_))], "-. %s e. ( %s u. %s )" % (x, A_, B_))


def nsn(p, c, x, xV, a, ne):
    """( H -> -. x e. { a } ) from ( H -> -. x = a ) , xV : |- x e. _V"""
    el = p.st("ax-mp", [xV, p.st("elsng", [], "( %s e. _V -> ( %s e. { %s } <-> %s = %s ) )" % (x, x, a, x, a))], "( %s e. { %s } <-> %s = %s )" % (x, a, x, a))
    return c.st("mtbird", [ne, c.st("a1i", [el], "( %s e. { %s } <-> %s = %s )" % (x, a, x, a))], "-. %s e. { %s }" % (x, a))


# ------------------------------------------------------------------ the assignment exists
U0 = UUv("p'", "T", VIBt, Is)
U1 = tsub(U1RV, {"V": U0})
VRB1 = VRB("D", "T", U1)
UU = UUv("f'", U1, VRB1, "R")
KUP0 = tsub(KUPDv("p'", "h'"), {"V": "T", "X": VIBt, "R": Is})
KUPU = tsub(KUPDv("f'", "h'"), {"V": U1, "X": VRB1})
G2c = lambda j: "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (Ks(j), KPS(Cs(j), NJj(j)), Qq, Bs(j))


def pm_of(p, c, X, sub):
    ep = p.st("ax-mp", [p.st("omex", [], "_om e. _V"), p.st("elpw2g", [], "( _om e. _V -> ( %s e. ~P _om <-> %s C_ _om ) )" % (X, X))], "( %s e. ~P _om <-> %s C_ _om )" % (X, X))
    return c.st("mpbird", [sub, c.st("a1i", [ep], "( %s e. ~P _om <-> %s C_ _om )" % (X, X))], "%s e. %s" % (X, PM))


def un_om(p, c, A_, B_, la, lb):
    return c.st("sylib", [c.st("jca", [la, lb], "( %s C_ _om /\\ %s C_ _om )" % (A_, B_)), p.st("unss", [], "( ( %s C_ _om /\\ %s C_ _om ) <-> ( %s u. %s ) C_ _om )" % (A_, B_, A_, B_))],
                "( %s u. %s ) C_ _om" % (A_, B_))


def lj3_split(p, c3, f3, m):
    SPNm, SPHm, NMGm = tsub(SPNJ, {"J": m}), tsub(SPHJ, {"J": m}), tsub(NMGD, {"J": m})
    pre, suf = "( ( %s /\\ %s ) /\\ ( " % (SPNm, SPHm), " /\\ %s ) )" % NMGm
    ks = [k for k in f3 if k.startswith(pre) and k.endswith(suf)]
    assert len(ks) == 1, len(ks)
    mid = ks[0][len(pre):-len(suf)]
    return split_tree(p, c3, f3[ks[0]], ((SPNm, SPHm), (mid, NMGm)))


def gen_kindur():
    from k24a import VIBbody, VCBbody
    from k28a import VRBbody
    p = P("kindur", "Under the semantic hypotheses and with fresh, distinct names, there is an assignment agreeing with a given one on the old names and giving the type former, "
          "the constructors and the recursor with induction hypotheses of a declaration with recursive fields their values.")
    c = Ctx(p, KINDUR_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KINDUR.split()) | set(UU.split()) | set(YP.split()) | {"h'", "s", "o", "j", "j'", "k", "m", "z", "w'"}
    ZV, MV, WV, QV = pick(toks, 4)
    tD, yP, sD, sI, sR, sA = g("T e. %s" % D3), g("Y e. %s" % PM), g("D e. _V"), g("%s e. _om" % Is), g("R e. _om"), g("%s e. KEx" % As)
    tV = c.st("elexd", [tD], "T e. _V")
    nIY, nRY, nKY, nIR = g("-. %s e. Y" % Is), g(FRESHR[0]), g(FRESHR[1]), g(FRESHR[2])
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    yo = c.st("syl", [yP, p.st("elpwi", [], "( Y e. %s -> Y C_ _om )" % PM)], "Y C_ _om")
    K2 = lambda j: "( -. %s = %s /\\ -. %s = R )" % (Ks(j), Is, Ks(j))
    mMt = "%s e. %s" % (MV, Mm)
    nKI = ral_intro(p, c, "j", MV, Mm, lambda j: "-. %s = %s" % (Ks(j), Is),
                    lambda c2: c2.st("simpld", [rsp_at(p, c2, "j", MV, Mm, K2, c2.get(FRESHR[3]), c2.get(mMt))], "-. %s = %s" % (Ks(MV), Is)))
    nKR = ral_intro(p, c, "j", MV, Mm, lambda j: "-. %s = R" % Ks(j),
                    lambda c2: c2.st("simprd", [rsp_at(p, c2, "j", MV, Mm, K2, c2.get(FRESHR[3]), c2.get(mMt))], "-. %s = R" % Ks(MV)))
    kom = ral_intro(p, c, "j", MV, Mm, lambda j: "%s e. _om" % Ks(j),
                    lambda c2: c2.st("simp1d", [c2.st("simprd", [rsp_at(p, c2, "j'", MV, Mm, GCo, c2.get(GC), c2.get(mMt))], G2c(MV))], "%s e. _om" % Ks(MV)))
    KOM = "A. j e. %s %s e. _om" % (Mm, Ks("j"))
    # the type former's value is a family in LW
    VIBB = VIBbody("D", "T")
    vibe = c.st("syl2anc", [sD, tV, p.st("kvibval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (VIBt, VIBB))], "%s = %s" % (VIBt, VIBB))
    zD = "%s e. %s" % (ZV, D1)

    def tvi(c2):
        ch = [c.H, c2.H]
        zl = c2.get(zD)
        f = semt_facts(p, c, c2, ch, ZV, zl, "Y")
        f["T e. %s" % D3] = up(p, tD, "T e. %s" % D3, ch)
        f[zD] = zl
        CVI = "( %s ` %s ) e. %s" % (VIBt, ZV, KIl(As, R0, ZV, "T"))
        vi = kasm.apply(p, c2, "kvibtyp", tinst(k24d.KVIB_H, {"S": ZV}), CVI, f)
        return K20D.lw_of(p, c2, "( %s ` %s )" % (VIBt, ZV), As, up(p, sA, "%s e. KEx" % As, ch), ZV, zl, R0, up(p, r0, "%s e. %s" % (R0, D2), ch), "T", f["T e. %s" % D3], vi)
    vic = mem_cv1g(p, c, VIBt, vibe, VIBB, tvi, ZV)
    # stage 1: the type former
    u0 = kasm.apply(p, c, "kupdp", ("T e. %s" % D3, "%s e. _om" % Is), KUP0, {})
    U0O = "A. h' e. _om ( -. h' = %s -> ( %s ` h' ) = ( T ` h' ) )" % (Is, U0)
    assert KUP0 == "( %s e. %s /\\ ( %s ` %s ) = %s /\\ %s )" % (U0, D3, U0, Is, W_(VIBt), U0O)
    u0D = c.st("simp1d", [u0], "%s e. %s" % (U0, D3))
    u0I = c.st("simp2d", [u0], "( %s ` %s ) = %s" % (U0, Is, W_(VIBt)))
    u0O = c.st("simp3d", [u0], U0O)
    wvi = c.st("syl", [vic, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (VIBt, CV1, W_(VIBt), VIBt))], "%s = %s" % (W_(VIBt), VIBt))
    uiv0 = c.st("eqtrd", [u0I, wvi], UIVx(U0))

    def pag0(c2):
        ch = [c.H, c2.H]
        wY = c2.get("%s e. Y" % WV)
        wo = c2.st("sseldd", [up(p, yo, "Y C_ _om", ch), wY], "%s e. _om" % WV)
        nW = c2.st("neneqd", [c2.st("syl2anc", [wY, up(p, nIY, "-. %s e. Y" % Is, ch), p.st("nelne2", [], "( ( %s e. Y /\\ -. %s e. Y ) -> %s =/= %s )" % (WV, Is, WV, Is))], "%s =/= %s" % (WV, Is))],
                    "-. %s = %s" % (WV, Is))
        r = rsp_at(p, c2, "h'", WV, "_om", lambda y: "( -. %s = %s -> ( %s ` %s ) = ( T ` %s ) )" % (y, Is, U0, y, y), up(p, u0O, U0O, ch), wo)
        e = c2.st("mpd", [nW, r], "( %s ` %s ) = ( T ` %s )" % (U0, WV, WV))
        return c2.st("eqcomd", [e], "( T ` %s ) = ( %s ` %s )" % (WV, U0, WV))
    agr0 = ral_intro(p, c, "o", WV, "Y", lambda o: "( T ` %s ) = ( %s ` %s )" % (o, U0, o), pag0)
    assert AGRx(U0) == "A. o e. Y ( T ` o ) = ( %s ` o )" % U0
    # the old names and the type former's
    iv = p.st("fvex", [], "%s e. _V" % Is)
    isub = c.st("syl", [sI, p.st("snssi", [], "( %s e. _om -> { %s } C_ _om )" % (Is, Is))], "{ %s } C_ _om" % Is)
    yisub = un_om(p, c, "Y", "{ %s }" % Is, yo, isub)
    yiP = pm_of(p, c, YI, yisub)

    def pkyi(c2):
        ch = [c.H, c2.H]
        mM = c2.get(mMt)
        a = rsp_at(p, c2, "j", MV, Mm, lambda j: "-. %s e. Y" % Ks(j), up(p, nKY, FRESHR[1], ch), mM)
        b0 = rsp_at(p, c2, "j", MV, Mm, lambda j: "-. %s = %s" % (Ks(j), Is), up(p, nKI, "A. j e. %s -. %s = %s" % (Mm, Ks("j"), Is), ch), mM)
        b = nsn(p, c2, Ks(MV), p.st("fvex", [], "%s e. _V" % Ks(MV)), Is, b0)
        return nun(p, c2, Ks(MV), "Y", "{ %s }" % Is, a, b)
    nKYI = ral_intro(p, c, "j", MV, Mm, lambda j: "-. %s e. %s" % (Ks(j), YI), pkyi)
    # stage 2: the constructors
    m1 = {"V": U0, "Y": YI}
    u1 = kasm.apply(p, c, "kindu1r", tinst(KU1R_H, m1), tsub(KU1R, m1),
                    {"%s e. %s" % (U0, D3): u0D, "%s e. %s" % (YI, PM): yiP, KOM: kom, "A. j e. %s -. %s e. %s" % (Mm, Ks("j"), YI): nKYI})
    U1C = "A. j e. %s %s" % (Mm, tsub(KU1RC("j"), {"V": U0}))
    U1O = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (YI, U1, U0)
    assert tsub(KU1R, m1) == "( %s e. %s /\\ %s /\\ %s )" % (U1, D3, U1C, U1O)
    u1D, u1C, u1O = c.st("simp1d", [u1], "%s e. %s" % (U1, D3)), c.st("simp2d", [u1], U1C), c.st("simp3d", [u1], U1O)
    # stage 3: the recursor
    uu = kasm.apply(p, c, "kupdf", ("%s e. %s" % (U1, D3), "R e. _om"), KUPU, {"%s e. %s" % (U1, D3): u1D})
    UUO = "A. h' e. _om ( -. h' = R -> ( %s ` h' ) = ( %s ` h' ) )" % (UU, U1)
    assert KUPU == "( %s e. %s /\\ ( %s ` R ) = %s /\\ %s )" % (UU, D3, UU, W_(VRB1), UUO)
    uuD = c.st("simp1d", [uu], "%s e. %s" % (UU, D3))
    uuR = c.st("simp2d", [uu], "( %s ` R ) = %s" % (UU, W_(VRB1)))
    uuO = c.st("simp3d", [uu], UUO)

    def uu_u1(cx, ch, x, xl, nl):
        r = rsp_at(p, cx, "h'", x, "_om", lambda y: "( -. %s = R -> ( %s ` %s ) = ( %s ` %s ) )" % (y, UU, y, U1, y), up(p, uuO, UUO, ch), xl)
        return cx.st("mpd", [nl, r], "( %s ` %s ) = ( %s ` %s )" % (UU, x, U1, x))
    nRI = c.st("mtbird", [nIR, c.st("a1i", [p.st("eqcom", [], "( R = %s <-> %s = R )" % (Is, Is))], "( R = %s <-> %s = R )" % (Is, Is))], "-. R = %s" % Is)
    nRs = c.st("mtbird", [nRI, c.st("syl", [sR, p.st("elsng", [], "( R e. _om -> ( R e. { %s } <-> R = %s ) )" % (Is, Is))], "( R e. { %s } <-> R = %s )" % (Is, Is))], "-. R e. { %s }" % Is)
    nRYI = nun(p, c, "R", "Y", "{ %s }" % Is, nRY, nRs)

    def pagI(c2):
        ch = [c.H, c2.H]
        wY = c2.get("%s e. %s" % (WV, YI))
        wo = c2.st("sseldd", [up(p, yisub, "%s C_ _om" % YI, ch), wY], "%s e. _om" % WV)
        nW = c2.st("neneqd", [c2.st("syl2anc", [wY, up(p, nRYI, "-. R e. %s" % YI, ch), p.st("nelne2", [], "( ( %s e. %s /\\ -. R e. %s ) -> %s =/= R )" % (WV, YI, YI, WV))], "%s =/= R" % WV)], "-. %s = R" % WV)
        e1 = uu_u1(c2, ch, WV, wo, nW)
        e2 = rsp_at(p, c2, "o", WV, YI, lambda o: "( %s ` %s ) = ( %s ` %s )" % (U1, o, U0, o), up(p, u1O, U1O, ch), wY)
        return c2.st("eqcomd", [c2.st("eqtrd", [e1, e2], "( %s ` %s ) = ( %s ` %s )" % (UU, WV, U0, WV))], "( %s ` %s ) = ( %s ` %s )" % (U0, WV, UU, WV))
    agrI = ral_intro(p, c, "o", WV, YI, lambda o: "( %s ` %s ) = ( %s ` %s )" % (U0, o, UU, o), pagI)
    AGRI = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (YI, U0, UU)

    def pagr(c2):
        ch = [c.H, c2.H]
        wY = c2.get("%s e. Y" % WV)
        e1 = rsp_at(p, c2, "o", WV, "Y", lambda o: "( T ` %s ) = ( %s ` %s )" % (o, U0, o), up(p, agr0, AGRx(U0), ch), wY)
        wI = c2.st("syl", [wY, p.st("elun1", [], "( %s e. Y -> %s e. %s )" % (WV, WV, YI))], "%s e. %s" % (WV, YI))
        e2 = rsp_at(p, c2, "o", WV, YI, lambda o: "( %s ` %s ) = ( %s ` %s )" % (U0, o, UU, o), up(p, agrI, AGRI, ch), wI)
        return c2.st("eqtrd", [e1, e2], "( T ` %s ) = ( %s ` %s )" % (WV, UU, WV))
    agr = ral_intro(p, c, "o", WV, "Y", lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UU, o), pagr)
    iI = p.st("ax-mp", [iv, p.st("snidg", [], "( %s e. _V -> %s e. { %s } )" % (Is, Is, Is))], "%s e. { %s }" % (Is, Is))
    iYI = c.st("a1i", [p.st("ax-mp", [iI, p.st("elun2", [], "( %s e. { %s } -> %s e. %s )" % (Is, Is, Is, YI))], "%s e. %s" % (Is, YI))], "%s e. %s" % (Is, YI))
    e0 = rsp_at(p, c, "o", Is, YI, lambda o: "( %s ` %s ) = ( %s ` %s )" % (U0, o, UU, o), agrI, iYI)
    uiv = c.st("eqtr3d", [e0, uiv0], UIVx(UU))
    # the constructors' values

    def pkv(c3):
        ch3 = [c.H, c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        mM = c3.get(mMt)
        f3 = con_factsx(p, c, c3, ch3, MV, "Y")
        gcj = rsp_at(p, c3, "j'", MV, Mm, GCo, L3(g(GC), GC), mM)
        g1 = c3.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(MV), Fs(MV)))
        cK, sF = c3.st("simpld", [g1], "%s e. KEx" % Cs(MV)), c3.st("simprd", [g1], "%s e. _om" % Fs(MV))
        g2 = c3.st("simprd", [gcj], G2c(MV))
        kw, kpC = c3.st("simp1d", [g2], "%s e. _om" % Ks(MV)), c3.st("simp2d", [g2], KPS(Cs(MV), NJj(MV)))
        nk = rsp_at(p, c3, "j", MV, Mm, lambda j: "-. %s = R" % Ks(j), L3(nKR, "A. j e. %s -. %s = R" % (Mm, Ks("j"))), mM)
        e1 = uu_u1(c3, ch3, Ks(MV), kw, nk)
        e2 = rsp_at(p, c3, "j", MV, Mm, lambda j: tsub(KU1RC(j), {"V": U0}), L3(u1C, U1C), mM)
        VC0, VCU = VCB("D", MV, "T", U0), VCB("D", MV, "T", UU)
        assert tsub(KU1RC(MV), {"V": U0}) == "( %s ` %s ) = %s" % (U1, Ks(MV), W_(VC0))

        def tvc(c4):
            ch4 = [c.H, c3.H, c4.H]
            zl = c4.get(zD)
            f = {k: up(p, v, k, [c3.H, c4.H]) for k, v in f3.items()}
            f.update(semt_facts(p, c, c4, ch4, ZV, zl, "Y"))
            u0l, ag0, ui0 = up(p, u0D, "%s e. %s" % (U0, D3), ch4), up(p, agr0, AGRx(U0), ch4), up(p, uiv0, UIVx(U0), ch4)
            f.update(hsem_facts(p, c, c4, ch4, U0, u0l, ag0, ui0, ZV, zl, "Y", MV, f[mMt]))
            f.update({"%s e. %s" % (U0, D3): u0l, AGRx(U0): ag0, UIVx(U0): ui0, "T e. %s" % D3: up(p, tD, "T e. %s" % D3, ch4), zD: zl})
            CVC = "( %s ` %s ) e. %s" % (VC0, ZV, KIl(Cs(MV), R0, ZV, U0))
            vc = kasm.apply(p, c4, "kvcbtyp", tinst(k28p.KVCB_H, {"S": ZV, "J": MV, "U": U0}), CVC, f)
            return K20D.lw_of(p, c4, "( %s ` %s )" % (VC0, ZV), Cs(MV), up(p, cK, "%s e. KEx" % Cs(MV), [c3.H, c4.H]), ZV, zl, R0, up(p, r0, "%s e. %s" % (R0, D2), ch4), U0, u0l, vc)
        mV = c3.st("a1i", [p.st("vex", [], "%s e. _V" % MV)], "%s e. _V" % MV)
        VCB0 = VCBbody("D", MV, "T", U0)
        vcbv = c3.st("syl2anc", [c3.st("jca", [L3(sD, "D e. _V"), mV], "( D e. _V /\\ %s e. _V )" % MV),
                                 c3.st("jca", [L3(tV, "T e. _V"), c3.st("elexd", [L3(u0D, "%s e. %s" % (U0, D3))], "%s e. _V" % U0)], "( T e. _V /\\ %s e. _V )" % U0),
                                 p.st("kvcbval", [], "( ( ( D e. _V /\\ %s e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (MV, U0, VC0, VCB0))], "%s = %s" % (VC0, VCB0))
        vcc = mem_cv1g(p, c3, VC0, vcbv, VCB0, tvc, ZV)
        wc = c3.st("syl", [vcc, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (VC0, CV1, W_(VC0), VC0))], "%s = %s" % (W_(VC0), VC0))
        mn = {"J": MV, "U": U0, "V": UU, "Y": YI}
        nmc = rsp_at(p, c3, "j", MV, Mm, lambda j: NMS(Cs(j), NJj(j), YI), L3(g(NMCR), NMCR), mM)
        nj = c3.st("syl2anc", [L3(g("%s e. _om" % Pp), "%s e. _om" % Pp), sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Fs(MV), NJj(MV)))], "%s e. _om" % NJj(MV))
        vn = kasm.apply(p, c3, "kvcbnm", tinst(k32a.KVCBNM_H, mn), tsub(k32a.KVCBNM_C, mn),
                        {"%s e. _V" % MV: mV, "T e. _V": L3(tV, "T e. _V"), "%s e. %s" % (U0, D3): L3(u0D, "%s e. %s" % (U0, D3)), "%s e. %s" % (UU, D3): L3(uuD, "%s e. %s" % (UU, D3)),
                         "%s e. %s" % (YI, PM): L3(yiP, "%s e. %s" % (YI, PM)), AGRI: L3(agrI, AGRI), "%s e. KEx" % Cs(MV): cK, "%s e. _om" % NJj(MV): nj,
                         KPS(Cs(MV), NJj(MV)): kpC, NMS(Cs(MV), NJj(MV), YI): nmc})
        assert tsub(k32a.KVCBNM_C, mn) == "%s = %s" % (VC0, VCU)
        x1 = c3.st("eqtrd", [e1, e2], "( %s ` %s ) = %s" % (UU, Ks(MV), W_(VC0)))
        x2 = c3.st("eqtrd", [x1, wc], "( %s ` %s ) = %s" % (UU, Ks(MV), VC0))
        return c3.st("eqtrd", [x2, vn], UKx(UU, MV))
    kvc = ral_intro(p, c, "j", MV, Mm, lambda j: UKx(UU, j), pkv)
    # the names the declaration's types mention
    kor = c.st("sylib", [kom, p.st("cbvralvw", [p.st("!cong", [], "( j = r' -> ( %s e. _om <-> %s e. _om ) )" % (Ks("j"), Ks("r'")))], "( %s <-> A. r' e. %s %s e. _om )" % (KOM, Mm, Ks("r'")))],
               "A. r' e. %s %s e. _om" % (Mm, Ks("r'")))
    ksub = c.st("syl", [kor, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MPK, MPK))], "( A. r' e. %s %s e. _om -> %s C_ _om )" % (Mm, Ks("r'"), RNK))], "%s C_ _om" % RNK)
    ypsub = un_om(p, c, YI, RNK, yisub, ksub)
    ypP = pm_of(p, c, YP, ypsub)
    yiyp = c.st("a1i", [p.st("ssun1", [], "%s C_ %s" % (YI, YP))], "%s C_ %s" % (YI, YP))
    yyp = c.st("a1i", [p.st("sstri", [p.st("ssun1", [], "Y C_ %s" % YI), p.st("ssun1", [], "%s C_ %s" % (YI, YP))], "Y C_ %s" % YP)], "Y C_ %s" % YP)
    iyp = c.st("sseldd", [yiyp, iYI], "%s e. %s" % (Is, YP))

    def pky(c2):
        mM = c2.get(mMt)
        K0 = Ks(MV)
        er = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % K0), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPK, MPK))], "( %s e. _V -> ( %s e. %s <-> E. r' e. %s %s = %s ) )" % (K0, K0, RNK, Mm, K0, Ks("r'")))],
                   "( %s e. %s <-> E. r' e. %s %s = %s )" % (K0, RNK, Mm, K0, Ks("r'")))
        ex = c2.st("sylancl", [mM, p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("rspcev", [p.st("!cong", [], "( r' = %s -> ( %s = %s <-> %s = %s ) )" % (MV, K0, Ks("r'"), K0, K0))], "( ( %s e. %s /\\ %s = %s ) -> E. r' e. %s %s = %s )" % (MV, Mm, K0, K0, Mm, K0, Ks("r'")))],
                   "E. r' e. %s %s = %s" % (Mm, K0, Ks("r'")))
        kr = c2.st("mpbird", [ex, c2.st("a1i", [er], "( %s e. %s <-> E. r' e. %s %s = %s )" % (K0, RNK, Mm, K0, Ks("r'")))], "%s e. %s" % (K0, RNK))
        return c2.st("syl", [kr, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (K0, RNK, K0, YP))], "%s e. %s" % (K0, YP))
    kyp = ral_intro(p, c, "j'", MV, Mm, lambda j: "%s e. %s" % (Ks(j), YP), pky)

    def prk(c2):
        nk = rsp_at(p, c2, "j", MV, Mm, lambda j: "-. %s = R" % Ks(j), up(p, nKR, "A. j e. %s -. %s = R" % (Mm, Ks("j")), [c.H, c2.H]), c2.get(mMt))
        return c2.st("mtbird", [nk, c2.st("a1i", [p.st("eqcom", [], "( R = %s <-> %s = R )" % (Ks(MV), Ks(MV)))], "( R = %s <-> %s = R )" % (Ks(MV), Ks(MV)))], "-. R = %s" % Ks(MV))
    rk_ = ral_intro(p, c, "r'", MV, Mm, lambda r: "-. R = %s" % Ks(r), prk)
    nex = c.st("sylib", [rk_, p.st("ralnex", [], "( A. r' e. %s -. R = %s <-> -. E. r' e. %s R = %s )" % (Mm, Ks("r'"), Mm, Ks("r'")))], "-. E. r' e. %s R = %s" % (Mm, Ks("r'")))
    erR = c.st("syl", [c.st("elexd", [sR], "R e. _V"), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPK, MPK))], "( R e. _V -> ( R e. %s <-> E. r' e. %s R = %s ) )" % (RNK, Mm, Ks("r'")))],
               "( R e. %s <-> E. r' e. %s R = %s )" % (RNK, Mm, Ks("r'")))
    nRK = c.st("mtbird", [nex, erR], "-. R e. %s" % RNK)
    nRYP = nun(p, c, "R", YI, RNK, nRYI, nRK)

    def pagP(c2):
        ch = [c.H, c2.H]
        wY = c2.get("%s e. %s" % (WV, YP))
        wo = c2.st("sseldd", [up(p, ypsub, "%s C_ _om" % YP, ch), wY], "%s e. _om" % WV)
        nW = c2.st("neneqd", [c2.st("syl2anc", [wY, up(p, nRYP, "-. R e. %s" % YP, ch), p.st("nelne2", [], "( ( %s e. %s /\\ -. R e. %s ) -> %s =/= R )" % (WV, YP, YP, WV))], "%s =/= R" % WV)], "-. %s = R" % WV)
        return c2.st("eqcomd", [uu_u1(c2, ch, WV, wo, nW)], "( %s ` %s ) = ( %s ` %s )" % (U1, WV, UU, WV))
    agrP = ral_intro(p, c, "o", WV, YP, lambda o: "( %s ` %s ) = ( %s ` %s )" % (U1, o, UU, o), pagP)
    nAY = k33a.nm_as_y(p, c)
    nAP = K20D.knmss_at(p, c, As, sA, yP, ypP, yyp, nAY, Y="Y", M=YP)

    def pnc(c3):
        ch3 = [c.H, c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        mM = c3.get(mMt)
        f3 = con_factsx(p, c, c3, ch3, MV, "Y")
        f = lj3_split(p, c3, f3, MV)
        f[GCo(MV)] = rsp_at(p, c3, "j'", MV, Mm, GCo, L3(g(GC), GC), mM)
        f[NMS(Cs(MV), NJj(MV), YI)] = rsp_at(p, c3, "j", MV, Mm, lambda j: NMS(Cs(j), NJj(j), YI), L3(g(NMCR), NMCR), mM)
        f.update({mMt: mM, "%s e. %s" % (YI, PM): L3(yiP, "%s e. %s" % (YI, PM)), "%s e. %s" % (YP, PM): L3(ypP, "%s e. %s" % (YP, PM)), "Y C_ %s" % YP: L3(yyp, "Y C_ %s" % YP),
                  "%s C_ %s" % (YI, YP): L3(yiyp, "%s C_ %s" % (YI, YP)), "%s e. %s" % (Is, YP): L3(iyp, "%s e. %s" % (Is, YP))})
        return kasm.apply(p, c3, "knmcsr", tinst(KNMCSR_H, {"J": MV, "X": YI, "M": YP}), NM(Cs(MV), YP), f)
    nmC = ral_intro(p, c, "j'", MV, Mm, lambda j: NM(Cs(j), YP), pnc)
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    mr = {"S": Z0, "U": U1, "V": UU, "Y": YP}
    NCA = "A. j' e. %s %s" % (Mm, NM(Cs("j'"), YP))
    KYA = "A. j' e. %s %s e. %s" % (Mm, Ks("j'"), YP)
    AGRP = "A. o e. %s ( %s ` o ) = ( %s ` o )" % (YP, U1, UU)
    spkm = kasm.apply(p, c, "kspkm", tinst(KSPKM_H, {"M": YP}), tsub(KSPKM, {"M": YP}), {"%s e. %s" % (YP, PM): ypP, "Y C_ %s" % YP: yyp})
    vrn = kasm.apply(p, c, "kvrbnm", tinst(k32b.KVRBNM_H, mr), tsub(k32b.KVRBNM_C, mr),
                     {tsub(SPKA, {"Y": YP}): spkm, "%s e. %s" % (Z0, D1): z0, "%s e. %s" % (U1, D3): u1D, "%s e. %s" % (UU, D3): uuD, "%s e. %s" % (YP, PM): ypP, NM(As, YP): nAP, NCA: nmC,
                      "%s e. %s" % (Is, YP): iyp, KYA: kyp, AGRP: agrP})
    VRU = VRB("D", "T", UU)
    assert tsub(k32b.KVRBNM_C, mr) == "%s = %s" % (VRB1, VRU)
    # the recursor's value is a family in LW
    rK, _ = k33a.rtr_facts(p, c, Z0, z0, tD)
    KRTR = k33a.KRTR

    def tvr(c4):
        ch4 = [c.H, c4.H]
        zl = c4.get(zD)
        f = semt_facts(p, c, c4, ch4, ZV, zl, "Y")
        uul, agl, uil = up(p, uuD, "%s e. %s" % (UU, D3), ch4), up(p, agr, AGRx(UU), ch4), up(p, uiv, UIVx(UU), ch4)
        f.update(hsem_facts(p, c, c4, ch4, UU, uul, agl, uil, ZV, zl, "Y"))
        s, lab = ukz_fact(p, c4, UU, up(p, kvc, KVCALLx(UU), ch4), ZV, QV, "Y")
        f[s] = lab
        f.update({"%s e. %s" % (UU, D3): uul, AGRx(UU): agl, UIVx(UU): uil, "T e. %s" % D3: up(p, tD, "T e. %s" % D3, ch4), zD: zl})
        CVR = "( %s ` %s ) e. %s" % (VRU, ZV, KIl(KRTR, R0, ZV, UU))
        vr = kasm.apply(p, c4, "kvrbtyp", tinst(k28o.KVRBTYP_H, {"s": ZV, "U": UU}), CVR, f)
        return K20D.lw_of(p, c4, "( %s ` %s )" % (VRU, ZV), KRTR, up(p, rK, "%s e. KEx" % KRTR, ch4), ZV, zl, R0, up(p, r0, "%s e. %s" % (R0, D2), ch4), UU, uul, vr)
    VRBB = VRBbody("D", "T", UU)
    vrbv = c.st("syl3anc", [sD, tV, c.st("elexd", [uuD], "%s e. _V" % UU), p.st("kvrbval", [], "( ( D e. _V /\\ T e. _V /\\ %s e. _V ) -> %s = %s )" % (UU, VRU, VRBB))], "%s = %s" % (VRU, VRBB))
    vru = mem_cv1g(p, c, VRU, vrbv, VRBB, tvr, ZV)
    vr1c = c.st("eqeltrd", [vrn, vru], "%s e. %s" % (VRB1, CV1))
    wr = c.st("syl", [vr1c, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (VRB1, CV1, W_(VRB1), VRB1))], "%s = %s" % (W_(VRB1), VRB1))
    ur = c.st("eqtrd", [c.st("eqtrd", [uuR, wr], "( %s ` R ) = %s" % (UU, VRB1)), vrn], URx(UU))
    body = c.st("3jca", [agr, c.st("jca", [uiv, kvc], "( %s /\\ %s )" % (UIVx(UU), KVCALLx(UU))), ur], BODYUR(UU))
    c.st("syl2anc", [uuD, body, p.st("rspcev", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (NV, UU, BODYUR(NV), BODYUR(UU)))], "( ( %s e. %s /\\ %s ) -> %s )" % (UU, D3, BODYUR(UU), KINDUR))], KINDUR)
    p.done()


def KINDXRG():
    """kindexrg's conclusion (k60b): the model with the witness's facts"""
    return "E. %s e. %s ( %s KMod %s /\\ %s )" % (NV, D3, NV, k33a.EXTR, tsub(BODYUR(NV), {"Y": Y_}))


def gen_kindexr(name="kindexr", strong=False):
    """strong: kindexrg (k60b), the model with the witness's facts"""
    if strong:
        p = P(name, "An environment with a model, extended by a declaration with recursive fields with fresh names that meets the semantic hypotheses, has a model that agrees with the given one on the environment's names and gives the new constants their canonical values.")
    else:
        p = P(name, "An environment with a model, extended by a declaration with recursive fields with fresh names that meets the semantic hypotheses, has a model.")
    KX = KINDXRG() if strong else KINDXR
    c = Ctx(p, KINDXR_H)
    toks = set(tstr(c.t).split()) | set(KINDXR.split()) | {NV, "s", "o", "j", "z", "m"}
    ZV, MV, QV = pick(toks, 3)
    tD = c.st("syl", [c.get("T KMod E"), p.st("kmodd3", [], "( T KMod E -> T e. %s )" % D3)], "T e. %s" % D3)
    ex = kasm.apply(p, c, "kindur", tinst(KINDUR_H, {"Y": Y_}), tsub(KINDUR, {"Y": Y_}), {"T e. %s" % D3: tD})
    nD_ = "%s e. %s" % (NV, D3)
    c2 = Ctx(p, (c.t, nD_))
    BD_ = tsub(BODYUR(NV), {"Y": Y_})
    c3 = Ctx(p, (c2.t, BD_))
    AG, UI, KC, UR = tsub(AGRx(NV), {"Y": Y_}), UIVx(NV), KVCALLx(NV), URx(NV)
    bd = c3.get(BD_)
    agl = c3.st("simp1d", [bd], AG)
    ukl = c3.st("simp2d", [bd], "( %s /\\ %s )" % (UI, KC))
    uil, kcl = c3.st("simpld", [ukl], UI), c3.st("simprd", [ukl], KC)
    url = c3.st("simp3d", [bd], UR)
    nD = c3.get(nD_)
    mMt = "%s e. %s" % (MV, Mm)

    def pperj(c4):
        ch4 = [c.H, c2.H, c3.H, c4.H]
        f = con_factsx(p, c, c4, ch4, MV, Y_)
        f[UKx(NV, MV)] = rsp_at(p, c4, "j", MV, Mm, lambda j: UKx(NV, j), up(p, kcl, KC, [c3.H, c4.H]), f[mMt])
        return kasm.build(p, c4, grp([tsub(l, {"J": MV, "Y": Y_, "U": NV}) for l in LJ]), f)
    perj = ral_intro(p, c3, CVJ, MV, Mm, lambda j: tsub(CJ(LJ, j), {"Y": Y_, "U": NV}), pperj)

    def psem(c4):
        ch4 = [c.H, c2.H, c3.H, c4.H]
        zl = c4.get("%s e. %s" % (ZV, D1))
        f = semt_facts(p, c, c4, ch4, ZV, zl, Y_)
        f.update(hsem_facts(p, c, c4, ch4, NV, up(p, nD, nD_, [c3.H, c4.H]), up(p, agl, AG, [c3.H, c4.H]), up(p, uil, UI, [c3.H, c4.H]), ZV, zl, Y_))
        s, lab = ukz_fact(p, c4, NV, up(p, kcl, KC, [c3.H, c4.H]), ZV, QV, Y_)
        f[s] = lab
        sm = {"S": ZV, "Y": Y_, "U": NV}
        t = grp([tsub(l, sm) for l in LS] + ["A. %s e. %s %s" % (CVJ, Mm, tsub(CJ(LSJ, CVJ), sm))])
        assert tstr(t) == tsub(k33a.CSJ(ZV), {"Y": Y_, "U": NV})
        return kasm.build(p, c4, t, f)
    sem = ral_intro(p, c3, LV, ZV, D1, lambda z: tsub(k33a.CSJ(z), {"Y": Y_, "U": NV}), psem)
    PERJn = tsub(k33a.PERJ, {"Y": Y_, "U": NV})
    SEMn = tsub(k33a.SEMSR, {"Y": Y_, "U": NV})
    KM = tinst(k33a.KINDMR_H, {"U": NV})
    MOD = "%s KMod %s" % (NV, k33a.EXTR)
    km = kasm.apply(p, c3, "kindmodr", KM, MOD, {nD_: nD, AG: agl, UI: uil, UR: url, PERJn: perj, SEMn: sem})
    if strong:
        bj = c3.st("jca", [km, bd], "( %s /\\ %s )" % (MOD, BD_))
        e = p.st("ex", [bj], "( %s -> ( %s -> ( %s /\\ %s ) ) )" % (c2.H, BD_, MOD, BD_))
        r = p.st("reximdva", [e], "( %s -> ( %s -> %s ) )" % (c.H, tsub(KINDUR, {"Y": Y_}), KX))
        assert tsub(KINDUR, {"Y": Y_}) == "E. %s e. %s %s" % (NV, D3, BD_)
    else:
        e = c3.st("syl", [km, p.st("spcev", [p.st("vex", [], "%s e. _V" % NV), p.st("!cong", [], "( l = %s -> ( l KMod %s <-> %s ) )" % (NV, k33a.EXTR, MOD))], "( %s -> %s )" % (MOD, KINDXR))], KINDXR)
        r = p.st("rexlimdva", [p.st("ex", [e], "( %s -> ( %s -> %s ) )" % (c2.H, BD_, KINDXR))], "( %s -> ( %s -> %s ) )" % (c.H, tsub(KINDUR, {"Y": Y_}), KINDXR))
    c.st("mpd", [ex, r], KX)
    p.done()



# ------------------------------------------------------------------ the extended environment is scoped
import k16d
import k27f
import k31b
import k31c
from k20e import SCN, INV1, INV2, G3 as G3s, Z3
DE = "dom ( 1st ` E )"
XI1R, XI2R, EXTR, KRTR = k33a.XI1R, k33a.XI2R, k33a.EXTR, k33a.KRTR
RLj, RHj, RYj = k33a.RLj, k33a.RHj, k33a.RYj
YPR = "( %s u. { R } )" % YP
NEEDS = set(leaves(HD_t[0])) | {GC, "R e. _om", K20.SHI[0], k16d.NMA, "Y e. %s" % PM, G3R, SPKA} | set(leaves(k30y.KCLRTR_H))
assert {GC, "R e. _om", K20.SHI[0], k16d.NMA, "Y e. %s" % PM, G3R, SPKA} <= set(L0X)
KSCPR_L = ["E e. KScp", "Y C_ %s" % DE] + [l for l in L0X if l in NEEDS] + [PERJX, NMCR]
KSCPR_H = grp(KSCPR_L)
KSCPR = "%s e. KScp" % EXTR


def rtr_k(p, c, z, zl, Tt, tl):
    """( c.H -> KRtr D e. KEx ) through kclrtr , krtgsh , krtrg at the level valuation z and the assignment Tt"""
    m = {"S": z, "T": Tt}
    cr = kasm.apply(p, c, "kclrtr", tinst(k30y.KCLRTR_H, m), tsub(k30y.KCLRTR_C, m), {"%s e. %s" % (z, D1): zl, "%s e. %s" % (Tt, D3): tl})
    GGs = tsub(k30y.TBg(k27f.GG), m)
    gg = c.st("simpld", [cr], GGs)
    kr2 = kasm.apply(p, c, "krtgsh", tinst(k27f.HDG_t, {"G": k30y.MNRF, "S": z, "T": Tt}), tsub(k30y.TBg(k27f.KRTGSH_C), m), {GGs: gg, "%s e. %s" % (z, D1): zl, "%s e. %s" % (Tt, D3): tl})
    r1 = c.st("simp1d", [kr2], "( %s e. KEx /\\ %s )" % (k30y.RTG2, KPS(k30y.RTG2, k27f.NR)))
    rK = c.st("simpld", [r1], "%s e. KEx" % k30y.RTG2)
    kr = c.st("syl", [c.get("D e. _V"), p.st("krtrg", [], "( D e. _V -> %s = %s )" % (KRTR, k30y.RTG2))], "%s = %s" % (KRTR, k30y.RTG2))
    return c.st("eqeltrd", [kr, rK], "%s e. KEx" % KRTR)


def ypb(p, c, MV, kom, yo, sI):
    """the names YI and YP: sets of naturals, Y and the type former in them, the constructors in YP"""
    isub = c.st("syl", [sI, p.st("snssi", [], "( %s e. _om -> { %s } C_ _om )" % (Is, Is))], "{ %s } C_ _om" % Is)
    yisub = un_om(p, c, "Y", "{ %s }" % Is, yo, isub)
    yiP = pm_of(p, c, YI, yisub)
    KOM = "A. j e. %s %s e. _om" % (Mm, Ks("j"))
    kor = c.st("sylib", [kom, p.st("cbvralvw", [p.st("!cong", [], "( j = r' -> ( %s e. _om <-> %s e. _om ) )" % (Ks("j"), Ks("r'")))], "( %s <-> A. r' e. %s %s e. _om )" % (KOM, Mm, Ks("r'")))],
               "A. r' e. %s %s e. _om" % (Mm, Ks("r'")))
    ksub = c.st("syl", [kor, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MPK, MPK))], "( A. r' e. %s %s e. _om -> %s C_ _om )" % (Mm, Ks("r'"), RNK))], "%s C_ _om" % RNK)
    ypsub = un_om(p, c, YI, RNK, yisub, ksub)
    ypP = pm_of(p, c, YP, ypsub)
    yiyp = c.st("a1i", [p.st("ssun1", [], "%s C_ %s" % (YI, YP))], "%s C_ %s" % (YI, YP))
    yyp = c.st("a1i", [p.st("sstri", [p.st("ssun1", [], "Y C_ %s" % YI), p.st("ssun1", [], "%s C_ %s" % (YI, YP))], "Y C_ %s" % YP)], "Y C_ %s" % YP)
    iv = p.st("fvex", [], "%s e. _V" % Is)
    iI = p.st("ax-mp", [iv, p.st("snidg", [], "( %s e. _V -> %s e. { %s } )" % (Is, Is, Is))], "%s e. { %s }" % (Is, Is))
    iYI = c.st("a1i", [p.st("ax-mp", [iI, p.st("elun2", [], "( %s e. { %s } -> %s e. %s )" % (Is, Is, Is, YI))], "%s e. %s" % (Is, YI))], "%s e. %s" % (Is, YI))
    iyp = c.st("sseldd", [yiyp, iYI], "%s e. %s" % (Is, YP))
    mMt = "%s e. %s" % (MV, Mm)

    def pky(c2):
        mM = c2.get(mMt)
        K0 = Ks(MV)
        er = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % K0), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPK, MPK))], "( %s e. _V -> ( %s e. %s <-> E. r' e. %s %s = %s ) )" % (K0, K0, RNK, Mm, K0, Ks("r'")))],
                   "( %s e. %s <-> E. r' e. %s %s = %s )" % (K0, RNK, Mm, K0, Ks("r'")))
        ex = c2.st("sylancl", [mM, p.st("eqid", [], "%s = %s" % (K0, K0)), p.st("rspcev", [p.st("!cong", [], "( r' = %s -> ( %s = %s <-> %s = %s ) )" % (MV, K0, Ks("r'"), K0, K0))], "( ( %s e. %s /\\ %s = %s ) -> E. r' e. %s %s = %s )" % (MV, Mm, K0, K0, Mm, K0, Ks("r'")))],
                   "E. r' e. %s %s = %s" % (Mm, K0, Ks("r'")))
        kr = c2.st("mpbird", [ex, c2.st("a1i", [er], "( %s e. %s <-> E. r' e. %s %s = %s )" % (K0, RNK, Mm, K0, Ks("r'")))], "%s e. %s" % (K0, RNK))
        return c2.st("syl", [kr, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (K0, RNK, K0, YP))], "%s e. %s" % (K0, YP))
    kyp = ral_intro(p, c, "j'", MV, Mm, lambda j: "%s e. %s" % (Ks(j), YP), pky)
    return dict(yisub=yisub, yiP=yiP, ypsub=ypsub, ypP=ypP, yiyp=yiyp, yyp=yyp, iYI=iYI, iyp=iyp, kyp=kyp)


def nmc_all(p, c, MV, dy):
    """( c.H -> A. j' e. M NM ( C_j' , YP ) ) through knmcsr"""
    mMt = "%s e. %s" % (MV, Mm)

    def pnc(c3):
        ch3 = [c.H, c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        mM = c3.get(mMt)
        f3 = con_factsx(p, c, c3, ch3, MV, "Y")
        f = lj3_split(p, c3, f3, MV)
        f[GCo(MV)] = rsp_at(p, c3, "j'", MV, Mm, GCo, L3(c.get(GC), GC), mM)
        f[NMS(Cs(MV), NJj(MV), YI)] = rsp_at(p, c3, "j", MV, Mm, lambda j: NMS(Cs(j), NJj(j), YI), L3(c.get(NMCR), NMCR), mM)
        f.update({mMt: mM, "%s e. %s" % (YI, PM): L3(dy["yiP"], "%s e. %s" % (YI, PM)), "%s e. %s" % (YP, PM): L3(dy["ypP"], "%s e. %s" % (YP, PM)), "Y C_ %s" % YP: L3(dy["yyp"], "Y C_ %s" % YP),
                  "%s C_ %s" % (YI, YP): L3(dy["yiyp"], "%s C_ %s" % (YI, YP)), "%s e. %s" % (Is, YP): L3(dy["iyp"], "%s e. %s" % (Is, YP))})
        return kasm.apply(p, c3, "knmcsr", tinst(KNMCSR_H, {"J": MV, "X": YI, "M": YP}), NM(Cs(MV), YP), f)
    return ral_intro(p, c, "j'", MV, Mm, lambda j: NM(Cs(j), YP), pnc)


def gen_kindscpr():
    p = P("kindscpr", "An environment extended by a declaration with recursive fields whose types mention only declared names, the type former and the constructors is scoped.")
    c = Ctx(p, KSCPR_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(KSCPR.split()) | set(YPR.split()) | {"h", "p", "q", "r", "a", "b", "j", "o", "k", "w'", "z", "s"}
    MV, = pick(toks, 1)
    CV = MV
    yP, sI, sR, sA, sD = g("Y e. %s" % PM), g("%s e. _om" % Is), g("R e. _om"), g("%s e. KEx" % As), g("D e. _V")
    mMt = "%s e. %s" % (MV, Mm)
    kom = ral_intro(p, c, "j", MV, Mm, lambda j: "%s e. _om" % Ks(j),
                    lambda c2: c2.st("simp1d", [c2.st("simprd", [rsp_at(p, c2, "j'", MV, Mm, GCo, c2.get(GC), c2.get(mMt))], G2c(MV))], "%s e. _om" % Ks(MV)))
    yo = c.st("syl", [yP, p.st("elpwi", [], "( Y e. %s -> Y C_ _om )" % PM)], "Y C_ _om")
    z0 = c.st("a1i", [p.st("kz0", [], "%s e. %s" % (Z0, D1))], "%s e. %s" % (Z0, D1))
    z3 = c.st("a1i", [p.st("kz3", [], "%s e. %s" % (Z3, D3))], "%s e. %s" % (Z3, D3))
    dy = ypb(p, c, MV, kom, yo, sI)
    nAY = k33a.nm_as_y(p, c)
    nAP = K20D.knmss_at(p, c, As, sA, yP, dy["ypP"], dy["yyp"], nAY, Y="Y", M=YP)
    nmC = nmc_all(p, c, MV, dy)
    NCA = "A. j' e. %s %s" % (Mm, NM(Cs("j'"), YP))
    KYA = "A. j' e. %s %s e. %s" % (Mm, Ks("j'"), YP)
    mt = {"M": YP, "S": Z0, "T": Z3}
    nr = kasm.apply(p, c, "knmrtr", tinst(k31b.KNMRTR_H, mt), tsub(k31b.KNMRTR_C, mt),
                    {"%s e. %s" % (Z0, D1): z0, "%s e. %s" % (Z3, D3): z3, "%s e. %s" % (YP, PM): dy["ypP"], NM(As, YP): nAP, NCA: nmC, "%s e. %s" % (Is, YP): dy["iyp"], KYA: dy["kyp"]})
    nRG = c.st("simprd", [nr], NM(k30y.RTG2, YP))
    kr = c.st("syl", [sD, p.st("krtrg", [], "( D e. _V -> %s = %s )" % (KRTR, k30y.RTG2))], "%s = %s" % (KRTR, k30y.RTG2))
    from k19a import nm_eq
    nmR = c.st("mpbird", [nRG, nm_eq(p, c, kr, KRTR, k30y.RTG2, YP)], NM(KRTR, YP))
    rtK = rtr_k(p, c, Z0, z0, Z3, z3)
    # the names with the recursor's
    rs = c.st("syl", [sR, p.st("snssi", [], "( R e. _om -> { R } C_ _om )")], "{ R } C_ _om")
    yrs = un_om(p, c, YP, "{ R }", dy["ypsub"], rs)
    yrP = pm_of(p, c, YPR, yrs)
    ypr = c.st("a1i", [p.st("ssun1", [], "%s C_ %s" % (YP, YPR))], "%s C_ %s" % (YP, YPR))
    rr = c.st("syl", [c.st("elexd", [sR], "R e. _V"), p.st("snidg", [], "( R e. _V -> R e. { R } )")], "R e. { R }")
    rYR = c.st("syl", [rr, p.st("elun2", [], "( R e. { R } -> R e. %s )" % YPR)], "R e. %s" % YPR)
    iYR = c.st("syl", [dy["iyp"], p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (Is, YP, Is, YPR))], "%s e. %s" % (Is, YPR))

    def pkr(c2):
        k1 = rsp_at(p, c2, "j'", CV, Mm, lambda j: "%s e. %s" % (Ks(j), YP), up(p, dy["kyp"], KYA, [c.H, c2.H]), c2.get(mMt))
        return c2.st("syl", [k1, p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (Ks(CV), YP, Ks(CV), YPR))], "%s e. %s" % (Ks(CV), YPR))
    kYR = ral_intro(p, c, "j'", CV, Mm, lambda j: "%s e. %s" % (Ks(j), YPR), pkr)
    ss = lambda X, Xl, nl: K20D.knmss_at(p, c, X, Xl, dy["ypP"], yrP, ypr, nl, Y=YP, M=YPR)
    nAR = ss(As, sA, nAP)

    def pcr(c2):
        L = lambda lab, st: up(p, lab, st, [c.H, c2.H])
        mM = c2.get(mMt)
        gcj = rsp_at(p, c2, "j'", CV, Mm, GCo, c2.get(GC), mM)
        cK = c2.st("simpld", [c2.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(CV), Fs(CV)))], "%s e. KEx" % Cs(CV))
        n1 = rsp_at(p, c2, "j'", CV, Mm, lambda j: NM(Cs(j), YP), L(nmC, NCA), mM)
        return K20D.knmss_at(p, c2, Cs(CV), cK, L(dy["ypP"], "%s e. %s" % (YP, PM)), L(yrP, "%s e. %s" % (YPR, PM)), L(ypr, "%s C_ %s" % (YP, YPR)), n1, Y=YP, M=YPR)
    nCR = ral_intro(p, c, "j'", CV, Mm, lambda j: NM(Cs(j), YPR), pcr)
    nRR = ss(KRTR, rtK, nmR)
    # the names are declared in the extended environment
    PR = "{ <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. }" % (Is, As, KRTR)
    MPJ1 = "( j e. %s |-> <. %s , <. L , %s >. >. )" % (Mm, Ks("j"), Cs("j"))
    RN1 = "ran %s" % MPJ1
    assert XI1R == "( %s u. %s )" % (PR, RN1)
    MPJ2 = "( j e. %s |-> <. M , <. %s , <. %s , %s >. >. >. )" % (Mm, RLj("j"), RHj("j"), RYj("j"))
    assert XI2R == "ran %s" % MPJ2
    A1 = "( ( 1st ` E ) u. %s )" % XI1R
    B1 = "( ( 2nd ` E ) u. %s )" % XI2R
    DM1 = "dom ( 1st ` %s )" % EXTR
    mV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % Mm)
    x1V = p.st("unex", [p.st("prex", [], "%s e. _V" % PR), p.st("rnex", [p.st("mptex", [mV], "%s e. _V" % MPJ1)], "%s e. _V" % RN1)], "%s e. _V" % XI1R)
    x2V = p.st("rnex", [p.st("mptex", [mV], "%s e. _V" % MPJ2)], "%s e. _V" % XI2R)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1)
    o1 = p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXTR, A1))
    o2 = p.st("op2nd", [a1V, b1V], "( 2nd ` %s ) = %s" % (EXTR, B1))

    def in_dom(c_, n, nVl, rest, ent_in_x1):
        ent = "<. %s , %s >." % (n, rest)
        a = c_.st("syl", [ent_in_x1, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, XI1R, ent, A1))], "%s e. %s" % (ent, A1))
        b = c_.st("eleqtrrd", [a, c_.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXTR, A1))], "%s e. ( 1st ` %s )" % (ent, EXTR))
        im = c_.st("opeldmd", [nVl, c_.st("a1i", [p.st("opex", [], "%s e. _V" % rest)], "%s e. _V" % rest)], "( %s e. ( 1st ` %s ) -> %s e. %s )" % (ent, EXTR, n, DM1))
        return c_.st("mpd", [b, im], "%s e. %s" % (n, DM1))
    E1, E2 = "<. %s , <. L , %s >. >." % (Is, As), "<. R , <. M , %s >. >." % KRTR
    p1 = c.st("a1i", [p.st("ax-mp", [p.st("prid1", [p.st("opex", [], "%s e. _V" % E1)], "%s e. %s" % (E1, PR)),
                                    p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (E1, PR, E1, XI1R))], "%s e. %s" % (E1, XI1R))], "%s e. %s" % (E1, XI1R))
    p2 = c.st("a1i", [p.st("ax-mp", [p.st("prid2", [p.st("opex", [], "%s e. _V" % E2)], "%s e. %s" % (E2, PR)),
                                    p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (E2, PR, E2, XI1R))], "%s e. %s" % (E2, XI1R))], "%s e. %s" % (E2, XI1R))
    iD = in_dom(c, Is, c.st("a1i", [p.st("fvex", [], "%s e. _V" % Is)], "%s e. _V" % Is), "<. L , %s >." % As, p1)
    rD = in_dom(c, "R", c.st("elexd", [sR], "R e. _V"), "<. M , %s >." % KRTR, p2)
    EJ = lambda j: "<. %s , <. L , %s >. >." % (Ks(j), Cs(j))

    def pkd(c2):
        mM = c2.get(mMt)
        ent = EJ(CV)
        er = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ent), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPJ1, MPJ1))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ent, ent, RN1, Mm, ent, EJ("j")))],
                   "( %s e. %s <-> E. j e. %s %s = %s )" % (ent, RN1, Mm, ent, EJ("j")))
        ex = c2.st("sylancl", [mM, p.st("eqid", [], "%s = %s" % (ent, ent)), p.st("rspcev", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ent, EJ("j"), ent, ent))], "( ( %s e. %s /\\ %s = %s ) -> E. j e. %s %s = %s )" % (CV, Mm, ent, ent, Mm, ent, EJ("j")))],
                   "E. j e. %s %s = %s" % (Mm, ent, EJ("j")))
        rn = c2.st("mpbird", [ex, c2.st("a1i", [er], "( %s e. %s <-> E. j e. %s %s = %s )" % (ent, RN1, Mm, ent, EJ("j")))], "%s e. %s" % (ent, RN1))
        x1 = c2.st("syl", [rn, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, RN1, ent, XI1R))], "%s e. %s" % (ent, XI1R))
        return in_dom(c2, Ks(CV), c2.st("a1i", [p.st("fvex", [], "%s e. _V" % Ks(CV))], "%s e. _V" % Ks(CV)), "<. L , %s >." % Cs(CV), x1)
    kD = ral_intro(p, c, "r'", CV, Mm, lambda r: "%s e. %s" % (Ks(r), DM1), pkd)
    e1E = p.st("sseqtrri", [p.st("ssun1", [], "( 1st ` E ) C_ %s" % A1), o1], "( 1st ` E ) C_ ( 1st ` %s )" % EXTR)
    dmE = c.st("a1i", [p.st("ax-mp", [e1E, p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> %s C_ %s )" % (EXTR, DE, DM1))], "%s C_ %s" % (DE, DM1))], "%s C_ %s" % (DE, DM1))
    dmY = c.st("sstrd", [g("Y C_ %s" % DE), dmE], "Y C_ %s" % DM1)
    rnD = c.st("syl", [kD, p.st("rnmptss", [p.st("eqid", [], "%s = %s" % (MPK, MPK))], "( A. r' e. %s %s e. %s -> %s C_ %s )" % (Mm, Ks("r'"), DM1, RNK, DM1))], "%s C_ %s" % (RNK, DM1))
    sI_ = c.st("syl", [iD, p.st("snssi", [], "( %s e. %s -> { %s } C_ %s )" % (Is, DM1, Is, DM1))], "{ %s } C_ %s" % (Is, DM1))
    sR_ = c.st("syl", [rD, p.st("snssi", [], "( R e. %s -> { R } C_ %s )" % (DM1, DM1))], "{ R } C_ %s" % DM1)
    us = lambda A_, B_, la, lb: c.st("sylib", [c.st("jca", [la, lb], "( %s C_ %s /\\ %s C_ %s )" % (A_, DM1, B_, DM1)), p.st("unss", [], "( ( %s C_ %s /\\ %s C_ %s ) <-> ( %s u. %s ) C_ %s )" % (A_, DM1, B_, DM1, A_, B_, DM1))],
                                     "( %s u. %s ) C_ %s" % (A_, B_, DM1))
    yiD = us("Y", "{ %s }" % Is, dmY, sI_)
    ypD = us(YI, RNK, yiD, rnD)
    yrD = us(YP, "{ R }", ypD, sR_)

    def scn(c_, X, nml, ch):
        BOD = lambda h: "( %s C_ %s /\\ ( ( KNm ` %s ) ` %s ) = 1o )" % (h, DM1, X, h)
        return c_.st("syl2anc", [up(p, yrP, "%s e. %s" % (YPR, PM), ch), c_.st("jca", [up(p, yrD, "%s C_ %s" % (YPR, DM1), ch), nml], BOD(YPR)),
                                 p.st("rspcev", [p.st("!cong", [], "( h = %s -> ( %s <-> %s ) )" % (YPR, BOD("h"), BOD(YPR)))], "( ( %s e. %s /\\ %s ) -> %s )" % (YPR, PM, BOD(YPR), SCN(EXTR, X)))], SCN(EXTR, X))
    kscp = c.st("syl", [g("E e. KScp"), p.st("kscpi", [], "( E e. KScp -> ( %s /\\ %s ) )" % (INV1("E"), INV2("E")))], "( %s /\\ %s )" % (INV1("E"), INV2("E")))
    mono = lambda c_, X, lab, ch: c_.st("syl2anc", [up(p, dmE, "%s C_ %s" % (DE, DM1), ch), lab, p.st("knmmono", [], "( ( %s C_ %s /\\ %s ) -> %s )" % (DE, DM1, SCN("E", X), SCN(EXTR, X)))], SCN(EXTR, X))

    def rsp_same(c_, var, dom, body, lab, inl):
        r = c_.st("syl", [lab, p.st("rsp", [], "( A. %s e. %s %s -> ( %s e. %s -> %s ) )" % (var, dom, body, var, dom, body))], "( %s e. %s -> %s )" % (var, dom, body))
        return c_.st("mpd", [inl, r], body)
    # the constant entries
    ENT = "<. p , <. q , r >. >."
    cq = Ctx(p, (c.t, ("p e. _om", "q e. _om", "r e. KEx")))
    ci = Ctx(p, (cq.t, "%s e. ( 1st ` %s )" % (ENT, EXTR)))
    chi = [c.H, cq.H, ci.H]
    ea = ci.st("eleqtrd", [ci.get("%s e. ( 1st ` %s )" % (ENT, EXTR)), ci.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXTR, A1))], "%s e. %s" % (ENT, A1))
    un = ci.st("sylib", [ea, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 1st ` E ) \\/ %s e. %s ) )" % (ENT, A1, ENT, ENT, XI1R))], "( %s e. ( 1st ` E ) \\/ %s e. %s )" % (ENT, ENT, XI1R))
    GL = SCN(EXTR, "r")
    co = Ctx(p, (ci.t, "%s e. ( 1st ` E )" % ENT))
    cho = chi + [co.H]
    i1 = co.st("simpld", [up(p, kscp, "( %s /\\ %s )" % (INV1("E"), INV2("E")), cho)], INV1("E"))
    B1p = lambda x: "A. q e. _om A. r e. KEx ( <. %s , <. q , r >. >. e. ( 1st ` E ) -> %s )" % (x, SCN("E", "r"))
    i2 = rsp_same(co, "p", "_om", B1p("p"), i1, co.get("p e. _om"))
    i3 = rsp_same(co, "q", "_om", "A. r e. KEx ( %s e. ( 1st ` E ) -> %s )" % (ENT, SCN("E", "r")), i2, co.get("q e. _om"))
    i4 = rsp_same(co, "r", "KEx", "( %s e. ( 1st ` E ) -> %s )" % (ENT, SCN("E", "r")), i3, co.get("r e. KEx"))
    gO = mono(co, "r", co.st("mpd", [co.get("%s e. ( 1st ` E )" % ENT), i4], SCN("E", "r")), cho)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT, XI1R)))
    chn = chi + [cn.H]
    u2 = cn.st("sylib", [cn.get("%s e. %s" % (ENT, XI1R)), p.st("elun", [], "( %s e. %s <-> ( %s e. %s \\/ %s e. %s ) )" % (ENT, XI1R, ENT, PR, ENT, RN1))], "( %s e. %s \\/ %s e. %s )" % (ENT, PR, ENT, RN1))
    cp_ = Ctx(p, (cn.t, "%s e. %s" % (ENT, PR)))
    pr = cp_.st("sylib", [cp_.get("%s e. %s" % (ENT, PR)), p.st("elpr", [p.st("opex", [], "%s e. _V" % ENT)], "( %s e. %s <-> ( %s = %s \\/ %s = %s ) )" % (ENT, PR, ENT, E1, ENT, E2))], "( %s = %s \\/ %s = %s )" % (ENT, E1, ENT, E2))
    cases = []
    for (Ei, n, LL, y, nml) in ((E1, Is, "L", As, nAR), (E2, "R", "M", KRTR, nRR)):
        ce = Ctx(p, (cp_.t, "%s = %s" % (ENT, Ei)))
        ch = chn + [cp_.H, ce.H]
        eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, Ei)), ["p", "q", "r"], [n, LL, y])
        gy = scn(ce, y, up(p, nml, NM(y, YPR), ch), ch)
        gg = K20.subst_goal(p, ce, gy, lambda r_: SCN(EXTR, r_), ["r"], [y], [eqs[2]])
        cases.append(p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cp_.H, ENT, Ei, GL)))
    gP = p.st("mpjaod", [cases[0], cases[1], pr], "( %s -> %s )" % (cp_.H, GL))
    cr = Ctx(p, (cn.t, "%s e. %s" % (ENT, RN1)))
    el2 = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ENT), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPJ1, MPJ1))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENT, ENT, RN1, Mm, ENT, EJ("j")))],
                "( %s e. %s <-> E. j e. %s %s = %s )" % (ENT, RN1, Mm, ENT, EJ("j")))
    cvx = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENT, EJ("j"), ENT, EJ(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENT, EJ("j"), CV, Mm, ENT, EJ(CV)))
    exr = cr.st("sylib", [cr.st("sylib", [cr.get("%s e. %s" % (ENT, RN1)), el2], "E. j e. %s %s = %s" % (Mm, ENT, EJ("j"))), cvx], "E. %s e. %s %s = %s" % (CV, Mm, ENT, EJ(CV)))
    cm = Ctx(p, (cr.t, mMt))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENT, EJ(CV))))
    ch = chn + [cr.H, cm.H, ce.H]
    eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT, EJ(CV))), ["p", "q", "r"], [Ks(CV), "L", Cs(CV)])
    nc = rsp_at(p, ce, "j'", CV, Mm, lambda j: NM(Cs(j), YPR), up(p, nCR, "A. j' e. %s %s" % (Mm, NM(Cs("j'"), YPR)), ch), ce.get(mMt))
    gg = K20.subst_goal(p, ce, scn(ce, Cs(CV), nc, ch), lambda r_: SCN(EXTR, r_), ["r"], [Cs(CV)], [eqs[2]])
    gR = cr.st("mpd", [exr, p.st("rexlimdva", [p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENT, EJ(CV), GL))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cr.H, CV, Mm, ENT, EJ(CV), GL))], GL)
    gN = cn.st("mpjaod", [p.st("ex", [gP], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT, PR, GL)), p.st("ex", [gR], "( %s -> ( %s e. %s -> %s ) )" % (cn.H, ENT, RN1, GL)), u2], GL)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 1st ` E ) -> %s ) )" % (ci.H, ENT, GL)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT, XI1R, GL)), un], GL)
    inv1 = p.st("ralrimivvva", [p.st("ex", [gI], "( %s -> ( %s e. ( 1st ` %s ) -> %s ) )" % (cq.H, ENT, EXTR, GL))], "( %s -> %s )" % (c.H, INV1(EXTR)))
    # the definitional equalities
    ENT2 = "<. q , <. a , <. b , r >. >. >."
    cq3 = Ctx(p, (c.t, ("q e. _om", "a e. KEx", "b e. KEx")))
    cq = Ctx(p, (cq3.t, "r e. KEx"))
    ci = Ctx(p, (cq.t, "%s e. ( 2nd ` %s )" % (ENT2, EXTR)))
    chi = [c.H, cq3.H, cq.H, ci.H]
    G2L = G3s(EXTR, "a", "b", "r")
    eb = ci.st("eleqtrd", [ci.get("%s e. ( 2nd ` %s )" % (ENT2, EXTR)), ci.st("a1i", [o2], "( 2nd ` %s ) = %s" % (EXTR, B1))], "%s e. %s" % (ENT2, B1))
    un = ci.st("sylib", [eb, p.st("elun", [], "( %s e. %s <-> ( %s e. ( 2nd ` E ) \\/ %s e. %s ) )" % (ENT2, B1, ENT2, ENT2, XI2R))], "( %s e. ( 2nd ` E ) \\/ %s e. %s )" % (ENT2, ENT2, XI2R))
    co = Ctx(p, (ci.t, "%s e. ( 2nd ` E )" % ENT2))
    cho = chi + [co.H]
    j1 = co.st("simprd", [up(p, kscp, "( %s /\\ %s )" % (INV1("E"), INV2("E")), cho)], INV2("E"))
    IMP = "( %s e. ( 2nd ` E ) -> %s )" % (ENT2, G3s("E", "a", "b", "r"))
    j2 = rsp_same(co, "q", "_om", "A. a e. KEx A. b e. KEx A. r e. KEx %s" % IMP, j1, co.get("q e. _om"))
    j3 = rsp_same(co, "a", "KEx", "A. b e. KEx A. r e. KEx %s" % IMP, j2, co.get("a e. KEx"))
    j4 = rsp_same(co, "b", "KEx", "A. r e. KEx %s" % IMP, j3, co.get("b e. KEx"))
    j5 = rsp_same(co, "r", "KEx", IMP, j4, co.get("r e. KEx"))
    o3 = co.st("mpd", [co.get("%s e. ( 2nd ` E )" % ENT2), j5], G3s("E", "a", "b", "r"))
    gO = co.st("3jca", [mono(co, x, co.st(r_, [o3], SCN("E", x)), cho) for (x, r_) in (("a", "simp1d"), ("b", "simp2d"), ("r", "simp3d"))], G2L)
    cn = Ctx(p, (ci.t, "%s e. %s" % (ENT2, XI2R)))
    EJ2 = lambda j: "<. M , <. %s , <. %s , %s >. >. >." % (RLj(j), RHj(j), RYj(j))
    el2 = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ENT2), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (MPJ2, MPJ2))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ENT2, ENT2, XI2R, Mm, ENT2, EJ2("j")))],
                "( %s e. %s <-> E. j e. %s %s = %s )" % (ENT2, XI2R, Mm, ENT2, EJ2("j")))
    cvx = p.st("cbvrexvw", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ENT2, EJ2("j"), ENT2, EJ2(CV)))], "( E. j e. %s %s = %s <-> E. %s e. %s %s = %s )" % (Mm, ENT2, EJ2("j"), CV, Mm, ENT2, EJ2(CV)))
    exr = cn.st("sylib", [cn.st("sylib", [cn.get("%s e. %s" % (ENT2, XI2R)), el2], "E. j e. %s %s = %s" % (Mm, ENT2, EJ2("j"))), cvx], "E. %s e. %s %s = %s" % (CV, Mm, ENT2, EJ2(CV)))
    cm = Ctx(p, (cn.t, mMt))
    ce = Ctx(p, (cm.t, "%s = %s" % (ENT2, EJ2(CV))))
    ch = chi + [cn.H, cm.H, ce.H]
    VALS = [RLj(CV), RHj(CV), RYj(CV)]
    eqs = K20.ent_eq(p, ce, ce.get("%s = %s" % (ENT2, EJ2(CV))), ["q", "a", "b", "r"], ["M"] + VALS)
    fct = {"%s e. %s" % (Z0, D1): up(p, z0, "%s e. %s" % (Z0, D1), ch), "%s e. %s" % (Z3, D3): up(p, z3, "%s e. %s" % (Z3, D3), ch), "%s e. %s" % (YPR, PM): up(p, yrP, "%s e. %s" % (YPR, PM), ch),
           NM(As, YPR): up(p, nAR, NM(As, YPR), ch), "A. j' e. %s %s" % (Mm, NM(Cs("j'"), YPR)): up(p, nCR, "A. j' e. %s %s" % (Mm, NM(Cs("j'"), YPR)), ch),
           "%s e. %s" % (Is, YPR): up(p, iYR, "%s e. %s" % (Is, YPR), ch), "A. j' e. %s %s e. %s" % (Mm, Ks("j'"), YPR): up(p, kYR, "A. j' e. %s %s e. %s" % (Mm, Ks("j'"), YPR), ch),
           "R e. %s" % YPR: up(p, rYR, "R e. %s" % YPR, ch)}
    sb = {"J": CV, "M": YPR, "S": Z0, "T": Z3}
    nl = kasm.apply(p, ce, "knmrlr", tinst(k31c.KNMRL_H, sb), NM(VALS[0], YPR), fct)
    nh = kasm.apply(p, ce, "knmrhr", tinst(k31c.KNMRL_H, sb), NM(VALS[1], YPR), fct)
    ny = kasm.apply(p, ce, "knmryr", tinst(k31c.KNMRH_H, sb), NM(VALS[2], YPR), fct)
    g3 = ce.st("3jca", [scn(ce, VALS[0], nl, ch), scn(ce, VALS[1], nh, ch), scn(ce, VALS[2], ny, ch)], G3s(EXTR, *VALS))
    gg = K20.subst_goal(p, ce, g3, lambda a_, b_, r_: G3s(EXTR, a_, b_, r_), ["a", "b", "r"], VALS, eqs[1:])
    gN = cn.st("mpd", [exr, p.st("rexlimdva", [p.st("ex", [gg], "( %s -> ( %s = %s -> %s ) )" % (cm.H, ENT2, EJ2(CV), G2L))], "( %s -> ( E. %s e. %s %s = %s -> %s ) )" % (cn.H, CV, Mm, ENT2, EJ2(CV), G2L))], G2L)
    gI = ci.st("mpjaod", [p.st("ex", [gO], "( %s -> ( %s e. ( 2nd ` E ) -> %s ) )" % (ci.H, ENT2, G2L)), p.st("ex", [gN], "( %s -> ( %s e. %s -> %s ) )" % (ci.H, ENT2, XI2R, G2L)), un], G2L)
    BODY2 = "( %s e. ( 2nd ` %s ) -> %s )" % (ENT2, EXTR, G2L)
    r1 = p.st("ralrimiva", [p.st("ex", [gI], "( %s -> %s )" % (cq.H, BODY2))], "( %s -> A. r e. KEx %s )" % (cq3.H, BODY2))
    inv2 = p.st("ralrimivvva", [r1], "( %s -> %s )" % (c.H, INV2(EXTR)))
    c.st("syl2anc", [c.st("a1i", [p.st("opex", [], "%s e. _V" % EXTR)], "%s e. _V" % EXTR), c.st("jca", [inv1, inv2], "( %s /\\ %s )" % (INV1(EXTR), INV2(EXTR))),
                     p.st("kscpii", [], "( ( %s e. _V /\\ ( %s /\\ %s ) ) -> %s e. KScp )" % (EXTR, INV1(EXTR), INV2(EXTR), EXTR))], KSCPR)
    p.done()


if __name__ == "__main__":
    gen_kupdv("kupdp", "p'", "h'")
    gen_kupdv("kupdf", "f'", "h'")
    gen_kindu1r()
    gen_knmcsr()
    gen_kspkm()
    gen_kindur()
    gen_kindexr()
    gen_kindscpr()
    open("k33b.msrc", "w").write("\n".join(kh.L) + "\n")
