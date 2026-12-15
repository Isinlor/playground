#!/usr/bin/env python3
"""Step 4d (k88, fifth part): the invariant of the environments with nested
declarations ( ` YG ` ) for definitions and opaque declarations
( kygdef , an environment ` w ` as for ` kcledef ` : the given model updated at the new name, ` kdefmod ` ,
` kopqmod ` , agrees with the given one on the old names, ` kdefagr ` , so
it keeps the record) and at the environments with structures with the
empty record ( kygbase ).  Writes k88e.msrc."""
import kh
from kh import P, D1, D2
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub
from k13b import D3, up
from k13c import ral_intro, rsp_at
from k33a import split_tree
import k6b
import k11c
import k22a as A
import k22b as B
from k88a import REC, KRECAG_H, KRECAG_C
from k88c import YC, KBLK, H3, YG
from k88d import first_sub, yc_ev, yg_member
del kh.L[:]

EV, PGS, CLEf = A.EV, A.PGS, A.CLEf
DE = "dom ( 1st ` w )"
VC_, VK, VY, VV = "p", "u", "g", "x1"
JD = "<. 1o , <. <. (/) , (/) >. , <. %s , <. %s , %s >. >. >. >." % (VV, VV, VY)
JDER = "%s e. ( KDer ` w )" % JD
DOKB = "( -. %s e. %s /\\ %s )" % (VC_, DE, JDER)
EDg = k6b.EDEFf("w", VC_, VK, VY, VV)
EOg = k6b.EOPQf("w", VC_, VK, VY)
REST = (("%s e. _om" % VC_, "%s e. _om" % VK), ("%s e. KEx" % VY, "%s e. KEx" % VV), DOKB)
H3W = tsub(H3, {"E": "w"})
KYGDEF_L = ["w e. %s" % YC, "B e. ~P %s" % KBLK, H3W, tstr(REST)]
KYGDEF_C = "( <. %s , B >. e. %s /\\ <. %s , B >. e. %s )" % (EDg, YG, EOg, YG)
CLx = lambda x: CL(x, "(/)")
NMw = lambda x: k11c.NM("w", x)
QB = lambda w, c_, k, a, b: "( %s -> ( %s e. %s /\\ %s e. %s ) )" % (k6b.DOKf(w, c_, a, b), k6b.EDEFf(w, c_, k, a, b), PGS, k6b.EOPQf(w, c_, k, a), PGS)
QP = "A. w e. %s A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % (PGS, QB("w", "c", "k", "a", "b"))
Z0 = k6b.Z0


def build_cj(p, cc, node, labs):
    """( cc.H -> str ( node ) ) for a k6b conjunction tree from the leaves' labels"""
    if isinstance(node, str):
        return labs[node]
    kids = [build_cj(p, cc, k, labs) for k in node.kids]
    return cc.st("jca" if len(node.kids) == 2 else "3jca", kids, str(node))


def gen_kygdef():
    hl, labs = [], {}
    for x in KYGDEF_L:
        lab = "kygdef.%d" % (len(hl) + 1)
        hl.append("%s |- ( ph -> %s )" % (lab, x))
        labs[x] = lab
    p = P("kygdef", "v1: an environment in the invariant with its record, extended by a definition or an opaque declaration, is in the invariant with the same record.", hyps=hl)
    c = Ctx(p, "ph")
    f = split_tree(p, c, labs[tstr(REST)], REST)
    f.update(labs)
    y = c.st("sylib", [f["w e. %s" % YC], B.el_yc(p, "w")], "( w e. %s /\\ %s )" % (PGS, CLEf("w")))
    eP, cl = c.st("simpld", [y], "w e. %s" % PGS), c.st("simprd", [y], CLEf("w"))
    pg = c.st("sylib", [eP, B.el_pgs(p, "w")], "( w e. %s /\\ %s )" % (EV, B.PG("w")))
    eE = c.st("simpld", [pg], "w e. %s" % EV)
    sc = c.st("simpld", [c.st("simprd", [pg], B.PG("w"))], "w e. KScp")
    e1 = c.st("syl", [c.st("syl", [eE, p.st("xp1st", [], "( w e. %s -> ( 1st ` w ) e. ~P %s )" % (EV, A.EV1))], "( 1st ` w ) e. ~P %s" % A.EV1), p.st("elpwi", [], "( ( 1st ` w ) e. ~P %s -> ( 1st ` w ) C_ %s )" % (A.EV1, A.EV1))],
              "( 1st ` w ) C_ %s" % A.EV1)
    d1 = c.st("syl", [e1, p.st("dmss", [], "( ( 1st ` w ) C_ %s -> %s C_ dom %s )" % (A.EV1, DE, A.EV1))], "%s C_ dom %s" % (DE, A.EV1))
    deo = c.st("sstrd", [d1, c.st("a1i", [p.st("dmxpss", [], "dom %s C_ _om" % A.EV1)], "dom %s C_ _om" % A.EV1)], "%s C_ _om" % DE)
    # the extensions are in the invariant of KEnvF ( kenvcss's definition step )
    HYPw = "( ( w e. %s /\\ w e. KScp ) /\\ %s )" % (EV, CLEf("w"))
    hw = c.st("jca", [c.st("jca", [eE, sc], "( w e. %s /\\ w e. KScp )" % EV), cl], HYPw)
    CL2 = "( %s /\\ %s )" % (CLx(VY), CLx(VV))
    CLNM = "( %s /\\ ( %s /\\ %s ) )" % (CL2, NMw(VY), NMw(VV))
    jd = c.st("simprd", [f[DOKB]], JDER)
    nd = c.st("simpld", [f[DOKB]], "-. %s e. %s" % (VC_, DE))
    cn = c.st("syl2anc", [hw, jd, p.st("kderclo", [], "( ( %s /\\ %s ) -> %s )" % (HYPw, JDER, CLNM))], CLNM)
    dok = c.st("3jca", [nd, jd, cn], k6b.DOKf("w", VC_, VY, VV))
    q = c.st("a1i", [p.st("kenvcl", [], QP)], QP)
    BW = "A. c e. _om A. k e. _om A. a e. KEx A. b e. KEx %s" % QB("w", "c", "k", "a", "b")
    q = c.st("mpd", [eP, c.st("syl", [q, p.st("rsp", [], "( %s -> ( w e. %s -> %s ) )" % (QP, PGS, BW))], "( w e. %s -> %s )" % (PGS, BW))], BW)
    q = rsp_at(p, c, "c", VC_, "_om", lambda x: "A. k e. _om A. a e. KEx A. b e. KEx %s" % QB("w", x, "k", "a", "b"), q, f["%s e. _om" % VC_])
    q = rsp_at(p, c, "k", VK, "_om", lambda x: "A. a e. KEx A. b e. KEx %s" % QB("w", VC_, x, "a", "b"), q, f["%s e. _om" % VK])
    q = rsp_at(p, c, "a", VY, "KEx", lambda x: "A. b e. KEx %s" % QB("w", VC_, VK, x, "b"), q, f["%s e. KEx" % VY])
    q = rsp_at(p, c, "b", VV, "KEx", lambda x: QB("w", VC_, VK, VY, x), q, f["%s e. KEx" % VV])
    PQ = "( %s e. %s /\\ %s e. %s )" % (EDg, PGS, EOg, PGS)
    pq = c.st("mpd", [dok, q], PQ)
    clab = c.st("simpld", [cn], CL2)
    KC = "( %s /\\ %s )" % (CLEf(EDg), CLEf(EOg))
    kc = c.st("syl2anc", [cl, clab, p.st("kcledef", [], "( ( %s /\\ %s ) -> %s )" % (CLEf("w"), CL2, KC))], KC)
    ycs = []
    for X, r_ in ((EDg, "simpld"), (EOg, "simprd")):
        m = c.st("jca", [c.st(r_, [pq], "%s e. %s" % (X, PGS)), c.st(r_, [kc], CLEf(X))], "( %s e. %s /\\ %s )" % (X, PGS, CLEf(X)))
        ycs.append(c.st("mpbird", [m, c.st("a1i", [B.el_yc(p, X)], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (X, YC, X, PGS, CLEf(X)))], "%s e. %s" % (X, YC)))
    dds = []
    for X, ycl in zip((EDg, EOg), ycs):
        DEX = "dom ( 1st ` %s )" % X
        fs = first_sub(p, c, "w", X, yc_ev(p, c, X, ycl))
        dds.append(c.st("syl", [fs, p.st("dmss", [], "( ( 1st ` w ) C_ ( 1st ` %s ) -> %s C_ %s )" % (X, DE, DEX))], "%s C_ %s" % (DE, DEX)))
    # the model updated at the new name keeps the record
    MX = ("g1 KMod w", REC(DE, "B", "g1"))
    cx = Ctx(p, ("ph", MX))
    lc = lambda lab, x: cx.st("syl", [cx.get("ph"), lab], x)
    gk = cx.get("g1 KMod w")
    SEM = k6b.SEMVf("g1", VY, VV)
    SPRE = "A. z e. %s " % D1
    assert SEM.startswith(SPRE)
    SB = lambda z: tsub(SEM[len(SPRE):], {"z": z})
    VZ = k6b.VS("u0", Z0, "g1")

    def psem(c2):
        ch2 = [cx.H, c2.H]
        zz = c2.get("u0 e. %s" % D1)
        zd = c2.st("a1i", [p.st("simpri", [p.st("kzcl", [], "( %s e. %s /\\ %s e. %s )" % (Z0, D1, Z0, D2))], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2))
        ZZ = "( u0 e. %s /\\ %s e. %s )" % (D1, Z0, D2)
        IVb, IVa = k6b.IV(VV, VZ), k6b.IV(VY, VZ)
        R = "( %s = %s /\\ %s e. %s )" % (IVb, IVb, IVb, IVa)
        vb, va = p.st("vex", [], "%s e. _V" % VV), p.st("vex", [], "%s e. _V" % VY)
        kn = c2.st("syl3anc", [up(p, gk, "g1 KMod w", ch2), up(p, lc(jd, JDER), JDER, ch2), c2.st("jca", [zz, zd], ZZ),
                               p.st("knilsem", [vb, vb, va], "( ( g1 KMod w /\\ %s /\\ %s ) -> %s )" % (JDER, ZZ, R))], R)
        assert SB("u0") == "%s e. %s" % (IVb, IVa)
        return c2.st("simprd", [kn], SB("u0"))
    sem = ral_intro(p, cx, "z", "u0", D1, SB, psem)
    HD = k6b.HDtf("g1", "w", VC_, VK, VY, VV)
    hl_ = {"g1 KMod w": gk, "w e. KScp": lc(sc, "w e. KScp"), "%s e. _om" % VC_: lc(f["%s e. _om" % VC_], "%s e. _om" % VC_), "-. %s e. %s" % (VC_, DE): lc(nd, "-. %s e. %s" % (VC_, DE)),
           "%s e. _om" % VK: lc(f["%s e. _om" % VK], "%s e. _om" % VK), "%s e. KEx" % VY: lc(f["%s e. KEx" % VY], "%s e. KEx" % VY), "%s e. KEx" % VV: lc(f["%s e. KEx" % VV], "%s e. KEx" % VV),
           CLx(VY): lc(c.st("simpld", [clab], CLx(VY)), CLx(VY)), CLx(VV): lc(c.st("simprd", [clab], CLx(VV)), CLx(VV)), SEM: sem}
    nmab = c.st("simprd", [cn], "( %s /\\ %s )" % (NMw(VY), NMw(VV)))
    hl_[NMw(VY)] = lc(c.st("simpld", [nmab], NMw(VY)), NMw(VY))
    hl_[NMw(VV)] = lc(c.st("simprd", [nmab], NMw(VV)), NMw(VV))
    hd = build_cj(p, cx, HD, hl_)
    TPg = k6b.TPf(VC_, VV, "g1")
    vc = p.st("vex", [], "%s e. _V" % VC_)
    tpV = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % TPg)
    ag = cx.st("syl2anc", [lc(deo, "%s C_ _om" % DE), lc(nd, "-. %s e. %s" % (VC_, DE)),
                           p.st("kdefagr", [], "( ( %s C_ _om /\\ -. %s e. %s ) -> A. o e. %s ( g1 ` o ) = ( %s ` o ) )" % (DE, VC_, DE, DE, TPg))], "A. o e. %s ( g1 ` o ) = ( %s ` o )" % (DE, TPg))
    gD = cx.st("syl", [gk, p.st("kmodd3", [], "( g1 KMod w -> g1 e. %s )" % D3)], "g1 e. %s" % D3)
    exms = []
    for X, lem, dd in ((EDg, "kdefmod", dds[0]), (EOg, "kopqmod", dds[1])):
        DEX = "dom ( 1st ` %s )" % X
        km = cx.st("syl", [hd, p.st(lem, [vc], "( %s -> %s KMod %s )" % (str(HD), TPg, X))], "%s KMod %s" % (TPg, X))
        tD = cx.st("syl", [km, p.st("kmodd3", [], "( %s KMod %s -> %s e. %s )" % (TPg, X, TPg, D3))], "%s e. %s" % (TPg, D3))
        sb = {"T": "g1", "U": TPg, "Y": DE, "Z": DEX}
        fr = {"g1 e. %s" % D3: gD, "%s e. %s" % (TPg, D3): tD, "%s C_ %s" % (DE, DEX): lc(dd, "%s C_ %s" % (DE, DEX)), "A. o e. %s ( g1 ` o ) = ( %s ` o )" % (DE, TPg): ag,
              REC(DE, "B", "g1"): cx.get(REC(DE, "B", "g1"))}
        rr = kasm.apply(p, cx, "krecag", tinst(KRECAG_H, sb), tsub(KRECAG_C, sb), fr)
        EXM = "E. t0 ( t0 KMod %s /\\ %s )" % (X, REC(DEX, "B", "t0"))
        BX = lambda u: "( %s KMod %s /\\ %s )" % (u, X, REC(DEX, "B", u))
        exms.append((EXM, cx.st("syl", [cx.st("jca", [km, rr], BX(TPg)), p.st("spcev", [tpV, p.st("!cong", [], "( t0 = %s -> ( %s <-> %s ) )" % (TPg, BX("t0"), BX(TPg)))], "( %s -> %s )" % (BX(TPg), EXM))], EXM)))
    BOTH = "( %s /\\ %s )" % (exms[0][0], exms[1][0])
    both = cx.st("jca", [exms[0][1], exms[1][1]], BOTH)
    ME = tstr(MX)
    bm = c.st("mpd", [f[H3W], p.st("exlimdv", [p.st("ex", [both], "( ph -> ( %s -> %s ) )" % (ME, BOTH))], "( ph -> ( %s -> %s ) )" % (H3W, BOTH))], BOTH)
    bpl = f["B e. ~P %s" % KBLK]
    m1 = yg_member(p, c, EDg, "B", ycs[0], bpl, c.st("simpld", [bm], exms[0][0]))
    m2 = yg_member(p, c, EOg, "B", ycs[1], bpl, c.st("simprd", [bm], exms[1][0]))
    c.st("jca", [m1, m2], KYGDEF_C)
    p.done()


KYGBASE_C = "<. E , (/) >. e. %s" % YG
DEE = "dom ( 1st ` E )"


def gen_kygbase():
    p = P("kygbase", "v1: an environment with structures with the empty record is in the invariant of the environments with nested declarations.")
    c = Ctx(p, "E e. KEnvF")
    g = c.get
    yc = c.st("syl", [g("E e. KEnvF"), p.st("sseli", [p.st("kenvfss", [], "KEnvF C_ %s" % YC)], "( E e. KEnvF -> E e. %s )" % YC)], "E e. %s" % YC)
    bp = c.st("a1i", [p.st("0elpw", [], "(/) e. ~P %s" % KBLK)], "(/) e. ~P %s" % KBLK)
    mo = c.st("simprd", [c.st("syl", [g("E e. KEnvF"), p.st("kenvfind", [], "( E e. KEnvF -> ( E e. KScp /\\ E. t t KMod E ) )")], "( E e. KScp /\\ E. t t KMod E )")], "E. t t KMod E")
    m0 = c.st("sylib", [mo, p.st("cbvexvw", [p.st("!cong", [], "( t = t0 -> ( t KMod E <-> t0 KMod E ) )")], "( E. t t KMod E <-> E. t0 t0 KMod E )")], "E. t0 t0 KMod E")
    R0 = REC(DEE, "(/)", "t0")
    jr = p.st("jctr", [p.st("ral0", [], R0)], "( t0 KMod E -> ( t0 KMod E /\\ %s ) )" % R0)
    EXM = "E. t0 ( t0 KMod E /\\ %s )" % R0
    ex = c.st("syl", [m0, p.st("eximi", [jr], "( E. t0 t0 KMod E -> %s )" % EXM)], EXM)
    yg_member(p, c, "E", "(/)", yc, bp, ex)
    p.done()


if __name__ == "__main__":
    gen_kygdef()
    gen_kygbase()
    open("k88e.msrc", "w").write("\n".join(kh.L) + "\n")
