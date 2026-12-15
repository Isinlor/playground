#!/usr/bin/env python3
"""Step 4b (k31, closedness of the iota rules with recursive calls), first
part: ` kclihr ` : the right side's induction hypothesis of recursive field
` K ` of rule ` J ` is a closed expression below the rule's binders
( ` kiotex ` 's construction from the declaration's shape alone: the binder
types are the field domain lifted twice, closed by ` kcllift ` ; the body
the recursor constant at the binders applied to the spine of the lifted
field domain's body and to the field at the binders).  Writes k31a.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, trep, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, RC, LIFT, INSL
from k16b import Pp, Qq, Mm, Cs, Fs, USp, KLO
import k16d
import k18a
from k18a import node_split, kcltel_at, kclrc_at, kclba_at, kclrs_at, kclpl_at, TELR
from k18b import vx, cl_insl, cl_depth, cl_bv
import k24b
import k28d
import k28k
import k30b
import k30i
import k30o
import k30q
import k30u
import k30x
import k30y
from k30y import HDL, G3R, SPKp, RPJ, gc_facts, pick
from karith import Arith

grp = k30o.grp
J = "J"
fJ = Fs(J)
NL, SPM = k30b.NL, k30b.SPM
DMK, NE, SBK, BKq, CODR, HDK = k30o.DMK, k30o.NE, k30o.SBK, k30o.BKq, k30o.CODR, k30o.HDK
RCq, KPLq = k30q.RCq, k30q.KPLq
IHTK = k30i.IHT("K")
KCLIHR_L = HDL + [G3R, "J e. %s" % Mm, SPKp, CL(Cs(J), "(/)"), "R e. _om", "K e. %s" % fJ, "K e. %s" % RPJ]
KCLIHR_H = grp(KCLIHR_L)
KCLIHR_C = "( %s e. KEx /\\ %s )" % (IHTK, CL(IHTK, NL))


def basics3(p, c):
    """k30x's basics2 in the declaration's shape context KCLIHR_L ( S and T in the roles of s and U , R0 for W )"""
    from k24b import G3R as G3R_, DM as DM3, NY as NY3
    from k24n import SPKb
    g = c.get
    b = {}
    b["sS"], b["sT"], b["sD"] = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V")
    b["sU"] = b["sT"]
    b["sP"], b["sQ"], b["sM"], b["jM"] = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("J e. %s" % Mm)
    b["sW"] = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    b["kF"], b["kR"], b["sR"] = g("K e. %s" % fJ), g("K e. %s" % RPJ), g("R e. _om")
    gx = gc_facts(p, c, b["jM"])
    b["cK"], b["kpc"] = gx["sC"], gx["kpC"]
    b["sJ"] = k16d.elnn_l(p, c, "J", b["jM"], Mm, b["sM"])
    fv = pick(set(tstr(c.t).split()))[0]
    from k16b import GC
    g3 = k30u.g3_from_gc2(p, c, g(GC), fv)
    b["fO"], b["bK"], b["kpb"] = k24b.g3_at(p, c, "J", b["jM"], g3)
    b["sF"] = b["fO"]
    b["sK"] = k16d.elnn_l(p, c, "K", b["kF"], fJ, b["sF"])
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY3(DM3("D", o, k)), KPS(DM3("D", o, k), NY3(DM3("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (k28k.RP("D", o), G3Rb(o, "k")), g(G3R_), b["jM"])
    gK = rsp_at(p, c, "k", "K", RPJ, lambda k: G3Rb("J", k), gJ, b["kR"])
    b["dK"], b["nO"] = c.st("simp1d", [gK], "%s e. KEx" % DMK), c.st("simp2d", [gK], "%s e. _om" % NE)
    kpd = c.st("simp3d", [gK], KPS(DMK, NE, "j"))
    b["kpD"] = c.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMK, DMK))],
                                         "( %s <-> %s )" % (KPS(DMK, NE, "j"), KPS(DMK, NE)))], KPS(DMK, NE))
    b["spk"] = rsp_at(p, c, "k", "K", RPJ, lambda k: SPKb(k), g(SPKp), b["kR"])
    ksb = c.st("syl2anc", [b["sF"], b["kF"], p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))],
               "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))
    b["sB"], b["kbf"] = c.st("simpld", [ksb], "%s e. _om" % SBK), c.st("simprd", [ksb], "( K +o %s ) = %s" % (SBK, fJ))
    b["us"] = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    SBO = k30o.KSB(fJ, "suc K")
    sbr = c.st("simpld", [c.st("syl2anc", [b["sF"], b["kF"], p.st("ksbreg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = K ) )" % (fJ, fJ, SBO, fJ, fJ, SBO))],
                                     "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = K )" % (SBO, fJ, fJ, SBO))], "%s e. %s" % (SBO, fJ))
    b["sbr"] = sbr
    A0 = Arith(p, c, {Pp: b["sP"], Qq: b["sQ"], Mm: b["sM"], fJ: b["sF"], NE: b["nO"], "K": b["sK"], "J": b["sJ"], SBK: b["sB"], "R": b["sR"],
                      SBO: k16d.elnn_l(p, c, SBO, sbr, fJ, b["sF"])})
    b["A0"] = A0
    b["sm1"] = A0.mem("suc %s" % Mm)
    return b


def _tail_kclihr(p, c, v):
    from k18a import BA as BA18
    from k30e import RECt, US1, us1_klo
    g = c.get
    b = v["b"]
    A0, z0 = b["A0"], v["z0"]
    sP, sQ, sK, sF, nO = b["sP"], b["sQ"], b["sK"], b["sF"], b["nO"]
    clC = g(CL(Cs(J), "(/)"))
    CJ, BCP = Cs(J), BD(Cs(J), Pp)
    # the field's domain is closed below the parameters and the earlier fields
    gx = gc_facts(p, c, b["jM"])
    kpP = k16d.kps_le_n(p, c, CJ, Pp, "( %s +o %s )" % (Pp, fJ), None, None, A0.le(Pp, "( %s +o %s )" % (Pp, fJ)), gx["kpC"])
    clbd = c.st("syl3anc", [gx["sC"], c.st("jca", [sP, kpP], "( %s e. _om /\\ %s )" % (Pp, KPS(CJ, Pp))), clC,
                            p.st("kclbd", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ %s ) /\\ %s ) -> %s )" % (CJ, Pp, KPS(CJ, Pp), CL(CJ, "(/)"), CL(BCP, Pp)))], CL(BCP, Pp))
    tb = c.st("mpbid", [clbd, kcltel_at(p, c, BCP, b["bK"], fJ, sF, b["kpb"], Pp, sP)], TELR(BCP, Pp, fJ))
    dmb = rsp_at(p, c, "o", "K", fJ, lambda o: CL(DM(BCP, o), "( %s +o %s )" % (Pp, o)), c.st("simpld", [tb], "A. o e. %s %s" % (fJ, CL(DM(BCP, "o"), "( %s +o o )" % Pp))), b["kF"])
    assert DM(BCP, "K") == DMK
    PK = "( %s +o K )" % Pp
    pkO = A0.mem(PK)
    X0 = INSL(DMK, USp)
    cx0 = cl_insl(p, c, DMK, b["dK"], PK, pkO, dmb)
    x0K = c.st("syl2anc", [b["dK"], b["us"], p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (DMK, USp, KLO, X0))], "%s e. KEx" % X0)
    SM = "suc %s" % Mm
    X1 = LIFT(X0, SM, "K")
    D1_ = "( %s +o %s )" % (SM, PK)
    cx1 = c.st("syl3anc", [c.st("jca", [x0K, b["sm1"]], "( %s e. KEx /\\ %s e. _om )" % (X0, SM)), c.st("jca", [sK, pkO], "( K e. _om /\\ %s e. _om )" % PK), cx0,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( K e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (X0, SM, PK, CL(X0, PK), CL(X1, D1_)))], CL(X1, D1_))
    x1K = c.st("syl3anc", [x0K, b["sm1"], sK, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ K e. _om ) -> %s e. KEx )" % (X0, SM, X1))], "%s e. KEx" % X1)
    assert BKq == LIFT(X1, SBK, "(/)")
    D2_ = "( %s +o %s )" % (SBK, D1_)
    cx2 = c.st("syl3anc", [c.st("jca", [x1K, b["sB"]], "( %s e. KEx /\\ %s e. _om )" % (X1, SBK)), c.st("jca", [z0, A0.mem(D1_)], "( (/) e. _om /\\ %s e. _om )" % D1_), cx1,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (X1, SBK, D1_, CL(X1, D1_), CL(BKq, D2_)))], CL(BKq, D2_))
    MID = "( ( K +o %s ) +o %s )" % (SBK, SPM)
    e1 = A0.eq(D2_, MID)
    e2 = c.st("oveq1d", [b["kbf"]], "%s = ( %s +o %s )" % (MID, fJ, SPM))
    e3 = A0.eq("( %s +o %s )" % (fJ, SPM), NL)
    eq = c.st("eqtrd", [c.st("eqtrd", [e1, e2], "%s = ( %s +o %s )" % (D2_, fJ, SPM)), e3], "%s = %s" % (D2_, NL))
    clB = cl_depth(p, c, BKq, D2_, NL, eq, cx2)
    kN = A0.mem(NL)
    bkK, kpB, codK = v["bkK"], v["kpB"], v["codK"]
    tel = c.st("mpbid", [clB, kcltel_at(p, c, BKq, bkK, NE, nO, kpB, NL, kN)], TELR(BKq, NL, NE))
    DMS = "A. o e. %s %s" % (NE, CL(DM(BKq, "o"), "( %s +o o )" % NL))
    dms = c.st("simpld", [tel], DMS)
    NLE = "( %s +o %s )" % (NL, NE)
    CB = BD(BKq, NE)
    clCB = c.st("simprd", [tel], CL(CB, NLE))
    kNLE = A0.mem(NLE)
    # the head: the recursor constant at the binders
    reK = v["reK"]
    RI = "if ( R e. _V , R , (/) )"
    ri = p.st("elimel", [p.st("0ex", [], "(/) e. _V")], "%s e. _V" % RI)
    u1 = p.st("elexi", [us1_klo(p)], "%s e. _V" % US1)
    c1 = c.st("syl", [kNLE, p.st("kclcv", [ri, u1], "( %s e. _om -> %s = 1o )" % (NLE, k18a.CLv(RECt(RI), NLE)))], CL(RECt(RI), NLE))
    rV = c.st("elexd", [b["sR"]], "R e. _V")
    ie = c.st("syl", [rV, p.st("iftrue", [], "( R e. _V -> %s = R )" % RI)], "%s = R" % RI)
    re_ = c.st("syl", [ie, p.st("!cong", [], "( %s = R -> %s = %s )" % (RI, RECt(RI), RECt("R")))], "%s = %s" % (RECt(RI), RECt("R")))
    crec = c.st("mpbid", [c1, k18a.cl_eq(p, c, re_, RECt(RI), RECt("R"), NLE)], CL(RECt("R"), NLE))
    NEF = "( %s +o %s )" % (NE, fJ)
    assert HDK == BA18(RECt("R"), SPM, NEF)
    chd = kclba_at(p, c, RECt("R"), reK, SPM, A0.mem(SPM), NEF, A0.mem(NEF), NLE, kNLE, crec, A0.le("( %s +o %s )" % (NEF, SPM), NLE))
    crs = kclrs_at(p, c, CB, v["cbK"], Qq, sQ, v["spC"], HDK, v["hdK"], NLE, kNLE, clCB, chd)
    # the field at the binders
    SBO = k30o.KSB(fJ, "suc K")
    NK = "( %s +o %s )" % (NE, SBO)
    sbO = A0.labs[SBO]
    nra = c.st("syl3anc", [sbO, sF, nO, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (SBO, fJ, NE, SBO, fJ, NE, SBO, NE, fJ))],
               "( %s e. %s <-> %s e. ( %s +o %s ) )" % (SBO, fJ, NK, NE, fJ))
    nk1 = c.st("mpbid", [b["sbr"], nra], "%s e. ( %s +o %s )" % (NK, NE, fJ))
    nk2 = c.st("sseldd", [A0.le("( %s +o %s )" % (NE, fJ), NLE), nk1], "%s e. %s" % (NK, NLE))
    FX = "<. (/) , %s >." % NK
    FLD = k30o.FLD
    assert FLD == BA18(FX, NE, "(/)")
    cfl = kclba_at(p, c, FX, v["flK0"], NE, nO, "(/)", z0, NLE, kNLE, cl_bv(p, c, NK, NLE, nk2, kNLE), A0.le("( (/) +o %s )" % NE, NLE))
    RSC = v["RSC"]
    assert CODR == "<. 3o , <. %s , %s >. >." % (RSC, FLD)
    ccod = c.st("mpbird", [c.st("jca", [crs, cfl], "( %s /\\ %s )" % (CL(RSC, NLE), CL(FLD, NLE))), node_split(p, c, "3o", RSC, FLD, NLE, kNLE, vx(p, RSC), vx(p, FLD))], CL(CODR, NLE))
    rc = kclrc_at(p, c, BKq, bkK, NE, nO, kpB, CODR, codK, NL, kN)
    crq = c.st("mpbird", [c.st("jca", [dms, ccod], "( %s /\\ %s )" % (DMS, CL(CODR, NLE))), rc], CL(RCq, NL))
    cp = kclpl_at(p, c, RCq, v["rcK"], NE, nO, v["kpR"], NL, kN)
    cpl = c.st("mpbird", [crq, c.st("eqeq1d", [cp], "( %s <-> %s )" % (CL(KPLq, NL), CL(RCq, NL)))], CL(KPLq, NL))
    tq = v["tq"]
    cih = c.st("mpbird", [cpl, k18a.cl_eq(p, c, tq, IHTK, KPLq, NL)], CL(IHTK, NL))
    c.st("jca", [v["ihK"], cih], KCLIHR_C)


def _src_kclihr():
    src = k30x._src_kiotex()
    src = src.replace("def gen_kiotex():", "def gen_kclihr():", 1)
    old = 'p = P("kiotex", "The right side\'s induction hypothesis of a recursive field of rule ` J ` is an expression.")'
    assert old in src
    src = src.replace(old, 'p = P("kclihr", "The right side\'s induction hypothesis of recursive field ` K ` of rule ` J ` of the recursor with induction hypotheses named ` R ` is an expression closed below the rule\'s binders.")', 1)
    src = src.replace("    c = Ctx(p, KIOTX_H)", "    c = Ctx(p, KCLIHR_H)", 1)
    src = src.replace("    b = basics2(p, c)", "    b = basics3(p, c)", 1)
    old = '"S": "s", "T": "U", "R": R0'
    assert src.count(old) == 1, old
    src = src.replace(old, '"S": "S", "T": "T", "R": R0', 1)
    old = '"( s e. %s /\\\\ %s e. %s /\\\\ U e. %s )" % (D1, R0, D2, D3)'
    assert src.count(old) == 1
    src = src.replace(old, '"( S e. %s /\\\\ %s e. %s /\\\\ T e. %s )" % (D1, R0, D2, D3)', 1)
    n = src.count("<. s , <. ( _om X. { (/) } ) , U >. >.")
    assert n >= 2, n
    src = src.replace("<. s , <. ( _om X. { (/) } ) , U >. >.", "<. S , <. ( _om X. { (/) } ) , T >. >.")
    old = '    c.st("eqeltrd", [tq, pl], KIOTEX_C)\n'
    assert old in src
    src = src.replace(old, '    ihK = c.st("eqeltrd", [tq, pl], KIOTEX_C)\n    _tail_kclihr(p, c, locals())\n', 1)
    return src


def gen_kclihr():
    ns = dict(vars(k30q))
    ns.update(P=P, KCLIHR_H=KCLIHR_H, basics3=basics3, R0=R0, KPLEX=k18a.KPLEX, KIOTEX_C=k30x.KIOTEX_C, _tail_kclihr=_tail_kclihr)
    exec(_src_kclihr(), ns)
    ns["gen_kclihr"]()



# ------------------------------------------------------------------ kclxr
XS, TR, APP, X0R, SEQR = k30i.XS, k30i.TR, k30i.APP, k30i.X0R, k30i.SEQR
MINt, FK = k30i.MINt, k30i.FK
XRr = k30b.XRr
KCLXR_L = HDL + [G3R, "J e. %s" % Mm, SPKp, CL(Cs(J), "(/)"), "R e. _om"]
KCLXR_H = grp(KCLXR_L)
KCLXR_C = "( %s e. KEx /\\ %s )" % (XRr, CL(XRr, NL))


def gen_kclxr():
    from k18a import BA as BA18
    import k17a
    import k27h
    import k30k
    p = P("kclxr", "The right side's body of rule ` J ` of the recursor with induction hypotheses named ` R ` is an expression closed below the rule's binders.")
    TOK = set(tstr(KCLXR_H).split()) | set(k30i.IHTe.split()) | set(k30i.TRe.split()) | set(XRr.split()) | {"a", "m", "e"}
    tv = pick(TOK)[0]
    XC = lambda m: "( %s e. KEx /\\ %s )" % (XS(m), CL(XS(m), NL))
    IHC = lambda t: "( %s e. KEx /\\ %s )" % (k30i.IHT(t), CL(k30i.IHT(t), NL))
    IB = lambda t: "( -. %s -> %s )" % (TR(t), IHC(t))
    IQ = lambda m: "A. %s e. %s %s" % (tv, m, IB(tv))
    CT_t = (("%s e. _om" % fJ, "%s e. KEx" % MINt), ("%s e. _om" % NL, CL(X0R, NL)))
    CT = tstr(CT_t)
    PX = lambda m: "( ( %s /\\ %s ) -> %s )" % (CT, IQ(m), XC(m))
    for v_ in ("m", "a"):
        assert v_ not in set(PX("(/)").split()), v_
    fcong = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PX("m"), PX(v))) for v in ("(/)", "a", "suc a", fJ)]
    # base
    c0 = Ctx(p, (CT_t, IQ("(/)")))
    xs0 = c0.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % X0R), p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQR, SEQR))], "( %s e. _V -> %s = %s )" % (X0R, XS("(/)"), X0R))],
                              "%s = %s" % (XS("(/)"), X0R))], "%s = %s" % (XS("(/)"), X0R))
    z0 = c0.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    assert X0R == BA18(MINt, fJ, "(/)")
    x0K = c0.st("syl3anc", [c0.get("%s e. KEx" % MINt), c0.get("%s e. _om" % fJ), z0, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (MINt, fJ, X0R))], "%s e. KEx" % X0R)
    cg0 = c0.st("syl", [xs0, p.st("!cong", [], "( %s = %s -> ( %s <-> ( %s e. KEx /\\ %s ) ) )" % (XS("(/)"), X0R, XC("(/)"), X0R, CL(X0R, NL)))], "( %s <-> ( %s e. KEx /\\ %s ) )" % (XC("(/)"), X0R, CL(X0R, NL)))
    base = c0.st("mpbird", [c0.st("jca", [x0K, c0.get(CL(X0R, NL))], "( %s e. KEx /\\ %s )" % (X0R, CL(X0R, NL))), cg0], XC("(/)"))
    # step
    c = Ctx(p, (("a e. _om", PX("a")), (CT_t, IQ("suc a"))))
    g = c.get
    sa, pa = g("a e. _om"), g(PX("a"))
    iq1 = g(IQ("suc a"))
    im = p.st("ax-mp", [p.st("sssucid", [], "a C_ suc a"), p.st("ssralv", [], "( a C_ suc a -> ( %s -> %s ) )" % (IQ("suc a"), IQ("a")))], "( %s -> %s )" % (IQ("suc a"), IQ("a")))
    iqa = c.st("mpd", [iq1, c.st("a1i", [im], "( %s -> %s )" % (IQ("suc a"), IQ("a")))], IQ("a"))
    ct = c.st("jca", [c.st("jca", [g("%s e. _om" % fJ), g("%s e. KEx" % MINt)], tstr(CT_t[0])), c.st("jca", [g("%s e. _om" % NL), g(CL(X0R, NL))], tstr(CT_t[1]))], CT)
    xa = c.st("mpd", [c.st("jca", [ct, iqa], "( %s /\\ %s )" % (CT, IQ("a"))), pa], XC("a"))
    Tx = "if ( %s , %s , %s )" % (TR("a"), XS("a"), APP(XS("a"), "a"))
    xsu = c.st("syl", [sa, p.st("kxrsuc", [], "( a e. _om -> %s = %s )" % (XS("suc a"), Tx))], "%s = %s" % (XS("suc a"), Tx))
    asn = c.st("syl", [sa, p.st("sucidg", [], "( a e. _om -> a e. suc a )")], "a e. suc a")
    iba = rsp_at(p, c, tv, "a", "suc a", IB, iq1, asn)
    ca = Ctx(p, (c.t, TR("a")))
    cha = [c.H, ca.H]
    ea = ca.st("eqtrd", [up(p, xsu, "%s = %s" % (XS("suc a"), Tx), cha), ca.st("syl", [ca.get(TR("a")), p.st("iftrue", [], "( %s -> %s = %s )" % (TR("a"), Tx, XS("a")))], "%s = %s" % (Tx, XS("a")))],
                 "%s = %s" % (XS("suc a"), XS("a")))
    ga = ca.st("mpbird", [up(p, xa, XC("a"), cha), ca.st("syl", [ea, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XS("suc a"), XS("a"), XC("suc a"), XC("a")))], "( %s <-> %s )" % (XC("suc a"), XC("a")))], XC("suc a"))
    cb = Ctx(p, (c.t, "-. %s" % TR("a")))
    chb = [c.H, cb.H]
    AP = APP(XS("a"), "a")
    a_, b_ = XS("a"), k30i.IHT("a")
    assert AP == "<. 3o , <. %s , %s >. >." % (a_, b_)
    ihc = cb.st("mpd", [cb.get("-. %s" % TR("a")), up(p, iba, IB("a"), chb)], IHC("a"))
    ihK, ihC = cb.st("simpld", [ihc], "%s e. KEx" % b_), cb.st("simprd", [ihc], CL(b_, NL))
    xa2 = up(p, xa, XC("a"), chb)
    xaK, xaC = cb.st("simpld", [xa2], "%s e. KEx" % a_), cb.st("simprd", [xa2], CL(a_, NL))
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)
    lb = cb.st("simp1d", [cb.st("syl2anc", [xaK, ihK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (a_, b_, BIN))], BIN)], "%s e. KEx" % AP)
    kN = up(p, g("%s e. _om" % NL), "%s e. _om" % NL, chb)
    cap = cb.st("mpbird", [cb.st("jca", [xaC, ihC], "( %s /\\ %s )" % (CL(a_, NL), CL(b_, NL))), node_split(p, cb, "3o", a_, b_, NL, kN, vx(p, a_), vx(p, b_))], CL(AP, NL))
    eb = cb.st("eqtrd", [up(p, xsu, "%s = %s" % (XS("suc a"), Tx), chb), cb.st("syl", [cb.get("-. %s" % TR("a")), p.st("iffalse", [], "( -. %s -> %s = %s )" % (TR("a"), Tx, AP))], "%s = %s" % (Tx, AP))],
                 "%s = %s" % (XS("suc a"), AP))
    XAP = "( %s e. KEx /\\ %s )" % (AP, CL(AP, NL))
    gb = cb.st("mpbird", [cb.st("jca", [lb, cap], XAP), cb.st("syl", [eb, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XS("suc a"), AP, XC("suc a"), XAP))], "( %s <-> %s )" % (XC("suc a"), XAP))], XC("suc a"))
    xs = p.st("pm2.61dan", [ga, gb], "( %s -> %s )" % (c.H, XC("suc a")))
    s1 = p.st("ex", [xs], "( ( a e. _om /\\ %s ) -> %s )" % (PX("a"), PX("suc a")))
    stp = p.st("ex", [s1], "( a e. _om -> ( %s -> %s ) )" % (PX("a"), PX("suc a")))
    fin = p.st("finds", fcong + [base, stp], "( %s e. _om -> %s )" % (fJ, PX(fJ)))
    # at fJ
    cf = Ctx(p, KCLXR_H)
    gf = cf.get
    jM, sM, sP, sQ = gf("J e. %s" % Mm), gf("%s e. _om" % Mm), gf("%s e. _om" % Pp), gf("%s e. _om" % Qq)
    gx = gc_facts(p, cf, jM)
    sF = gx["sF"]
    jo = k16d.elnn_l(p, cf, "J", jM, Mm, sM)
    KSJ = "( KSb ` <. %s , suc J >. )" % Mm
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = J )" % (KSJ, Mm, Mm, KSJ)
    kr_ = cf.st("syl2anc", [sM, jM, p.st("ksbreg", [], "( ( %s e. _om /\\ J e. %s ) -> %s )" % (Mm, Mm, KR))], KR)
    kM = cf.st("simpld", [kr_], "%s e. %s" % (KSJ, Mm))
    kO = k16d.elnn_l(p, cf, KSJ, kM, Mm, sM)
    A = Arith(p, cf, {fJ: sF, KSJ: kO, Pp: sP, Mm: sM})
    assert FK == "( %s +o %s )" % (fJ, KSJ)
    miK = cf.st("syl", [A.mem(FK), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FK, MINt))], "%s e. KEx" % MINt)
    kN = A.mem(NL)
    fa = cf.st("syl3anc", [kO, sM, sF, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (KSJ, Mm, fJ, KSJ, Mm, fJ, KSJ, fJ, Mm))],
               "( %s e. %s <-> %s e. ( %s +o %s ) )" % (KSJ, Mm, FK, fJ, Mm))
    fk1 = cf.st("mpbid", [kM, fa], "%s e. ( %s +o %s )" % (FK, fJ, Mm))
    fk2 = cf.st("sseldd", [A.le("( %s +o %s )" % (fJ, Mm), NL), fk1], "%s e. %s" % (FK, NL))
    z0 = A.mem("(/)")
    cx0 = kclba_at(p, cf, MINt, miK, fJ, sF, "(/)", z0, NL, kN, cl_bv(p, cf, FK, NL, fk2, kN), A.le("( (/) +o %s )" % fJ, NL))
    nmq = kasm.apply(p, cf, "kiotst", k30k.KIOTST_H, k30k.KIOTST_C, {"J e. _om": jo, "%s e. KEx" % Cs("J"): gx["sC"], KPS(Cs("J"), k17a.NJc): gx["kpC"], "%s e. _om" % fJ: sF})
    fv = pick(set(tstr(cf.t).split()) | {tv} | set(tstr(KCLIHR_H).split()) | set(KCLIHR_C.split()))[0]

    def piq(c2):
        ch = [cf.H, c2.H]
        tF = c2.get("%s e. %s" % (fv, fJ))
        NOR = k27h.NOREC("J", fv)
        c3 = Ctx(p, (c2.t, "-. %s" % TR(fv)))
        ch3 = ch + [c3.H]
        L3 = lambda lab_, st: up(p, lab_, st, ch3)
        tF3 = up(p, tF, "%s e. %s" % (fv, fJ), [c2.H, c3.H])
        nm = rsp_at(p, c3, "t", fv, fJ, lambda t: "( %s <-> %s )" % (TR(t), k27h.NOREC("J", t)), L3(nmq, k30k.KIOTST_C), tF3)
        nn_ = c3.st("mtbid", [c3.get("-. %s" % TR(fv)), nm], "-. %s" % NOR)
        b3 = {"J e. _om": L3(jo, "J e. _om"), "%s e. KEx" % Cs("J"): L3(gx["sC"], "%s e. KEx" % Cs("J")), KPS(Cs("J"), k17a.NJc): L3(gx["kpC"], KPS(Cs("J"), k17a.NJc)), "%s e. _om" % fJ: L3(sF, "%s e. _om" % fJ),
              "%s e. %s" % (fv, fJ): tF3}
        kr = kasm.apply(p, c3, "knrrp", tinst(k28k.KNRRP_H, {"K": fv}), tsub(k28k.KNRRP_C, {"K": fv}), b3)
        tR = c3.st("mpd", [nn_, kr], "%s e. %s" % (fv, RPJ))
        r = kasm.apply(p, c3, "kclihr", tinst(KCLIHR_H, {"K": fv}), tsub(KCLIHR_C, {"K": fv}), {"%s e. %s" % (fv, RPJ): tR, "%s e. %s" % (fv, fJ): tF3})
        return p.st("ex", [r], "( %s -> %s )" % (c2.H, IB(fv)))
    iq = ral_intro(p, cf, tv, fv, fJ, IB, piq)
    ctf = cf.st("jca", [cf.st("jca", [sF, miK], tstr(CT_t[0])), cf.st("jca", [kN, cx0], tstr(CT_t[1]))], CT)
    cf.st("mpd", [cf.st("jca", [ctf, iq], "( %s /\\ %s )" % (CT, IQ(fJ))), cf.st("syl", [sF, fin], PX(fJ))], KCLXR_C)
    p.done()


# ------------------------------------------------------------------ kclrhr
import k30z
KCLRHR_H = grp(k30z.KCLR_L + ["R e. _om"])
RH_ = "( ( R KRhr D ) ` J )"
RL_ = "( ( R KRlr D ) ` J )"
RY_ = "( D KRyr J )"
CLE = k30z.CLE


def gen_kclrhr():
    from k18a import kplex_at
    p = P("kclrhr", "The right side of rule ` J ` of the recursor with induction hypotheses named ` R ` of a declaration with closed types is a closed expression.")
    c = Ctx(p, KCLRHR_H)
    g = c.get
    jM, sM, sP, sR, sD = g("J e. %s" % Mm), g("%s e. _om" % Mm), g("%s e. _om" % Pp), g("R e. _om"), g("D e. _V")
    gx = gc_facts(p, c, jM)
    jo = k16d.elnn_l(p, c, "J", jM, Mm, sM)
    A = Arith(p, c, {Pp: sP, Mm: sM, fJ: gx["sF"]})
    kN, z0 = A.mem(NL), A.mem("(/)")
    fx = {SPKp: rsp_at(p, c, "j'", "J", Mm, lambda j: tinst(SPKp, {"J": j}), g(k30y.SPKA), jM),
          CL(Cs(J), "(/)"): rsp_at(p, c, "j'", "J", Mm, lambda j: CL(Cs(j), "(/)"), g(k30y.CLHL[1]), jM)}
    xr = kasm.apply(p, c, "kclxr", KCLXR_H, KCLXR_C, fx)
    xK, xC = c.st("simpld", [xr], "%s e. KEx" % XRr), c.st("simprd", [xr], CL(XRr, NL))
    t = k30z.tel_at3(p, c, XRr, xK)
    ct = k30z.tel_cl3(p, c, XRr, xK, xC)
    TX = k30b.TELR(XRr)
    RHr = k30b.RHr
    assert RHr == k18a.KPL(TX, NL)
    cp = kclpl_at(p, c, TX, t["tK"], NL, kN, t["tkp"], "(/)", z0)
    cr = c.st("mpbird", [ct, c.st("eqeq1d", [cp], "( %s <-> %s )" % (CL(RHr, "(/)"), CL(TX, "(/)")))], CL(RHr, "(/)"))
    rK = kplex_at(p, c, TX, t["tK"], NL, kN, t["tkp"])
    rV = c.st("elexd", [sR], "R e. _V")
    e = c.st("syl3anc", [rV, sD, jo, p.st("krhrval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RH_, RHr))], "%s = %s" % (RH_, RHr))
    c.st("jca", [c.st("eqeltrd", [e, rK], "%s e. KEx" % RH_), c.st("mpbird", [cr, k18a.cl_eq(p, c, e, RH_, RHr, "(/)")], CL(RH_, "(/)"))], CLE(RH_))
    p.done()


# ------------------------------------------------------------------ kiotrf
KIOTRF_L = k30x.KIOT_L + [k30y.SPKA] + k30y.CLHL
KIOTRF_H = grp(KIOTRF_L)
WS = lambda e, f: k30x.KIl(e, f, "s", "U")
IOFr = lambda f: "( %s = %s /\\ %s e. %s )" % (WS(RL_, f), WS(RH_, f), WS(RL_, f), WS(RY_, f))
KIOTRF_C = "A. f e. %s %s" % (D2, IOFr("f"))


def gen_kiotrf():
    p = P("kiotrf", "Rule ` J ` of the recursor with induction hypotheses named ` R ` holds in the model at every tail: its left side and right side are closed, so their values do not depend on the tail ( kdefcl0 ), and kiotr gives the rule at the tail ` R0 ` .")
    c = Ctx(p, KIOTRF_H)
    g = c.get
    kio = kasm.apply(p, c, "kiotr", k30x.KIOT_H, k30x.KIOTR, {})
    mS = {"S": "s"}
    cl = {}
    for (lab, e, H_) in (("kclrlr", RL_, k30z.KCLRL_H), ("kclrhr", RH_, KCLRHR_H), ("kclryr", RY_, k30z.KCLRH_H)):
        x = kasm.apply(p, c, lab, tinst(H_, mS), CLE(e), {})
        cl[e] = (c.st("simpld", [x], "%s e. KEx" % e), c.st("simprd", [x], CL(e, "(/)")))
    sS, sU = g("s e. %s" % D1), g("U e. %s" % D3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    W0 = lambda e: WS(e, R0)
    v1, v2 = c.st("simpld", [kio], "%s = %s" % (W0(RL_), W0(RH_))), c.st("simprd", [kio], "%s e. %s" % (W0(RL_), W0(RY_)))
    fv = pick(set(tstr(c.t).split()) | set(KIOTRF_C.split()))[0]

    def prove(c2):
        ch = [c.H, c2.H]
        fl = c2.get("%s e. %s" % (fv, D2))
        ee = {}
        for e in (RL_, RH_, RY_):
            eK, eC = up(p, cl[e][0], "%s e. KEx" % e, ch), up(p, cl[e][1], CL(e, "(/)"), ch)
            HY = "( ( %s e. KEx /\\ s e. %s /\\ U e. %s ) /\\ ( %s e. %s /\\ %s e. %s ) /\\ %s )" % (e, D1, D3, fv, D2, R0, D2, CL(e, "(/)"))
            h = c2.st("3jca", [c2.st("3jca", [eK, up(p, sS, "s e. %s" % D1, ch), up(p, sU, "U e. %s" % D3, ch)], "( %s e. KEx /\\ s e. %s /\\ U e. %s )" % (e, D1, D3)),
                               c2.st("jca", [fl, up(p, r0, "%s e. %s" % (R0, D2), ch)], "( %s e. %s /\\ %s e. %s )" % (fv, D2, R0, D2)), eC], HY)
            ee[e] = c2.st("syl", [h, p.st("kdefcl0", [], "( %s -> %s = %s )" % (HY, WS(e, fv), W0(e)))], "%s = %s" % (WS(e, fv), W0(e)))
        a = c2.st("eqtr4d", [c2.st("eqtrd", [ee[RL_], up(p, v1, "%s = %s" % (W0(RL_), W0(RH_)), ch)], "%s = %s" % (WS(RL_, fv), W0(RH_))), ee[RH_]],
                  "%s = %s" % (WS(RL_, fv), WS(RH_, fv)))
        b = c2.st("eleqtrrd", [c2.st("eqeltrd", [ee[RL_], up(p, v2, "%s e. %s" % (W0(RL_), W0(RY_)), ch)], "%s e. %s" % (WS(RL_, fv), W0(RY_))), ee[RY_]],
                  "%s e. %s" % (WS(RL_, fv), WS(RY_, fv)))
        return c2.st("jca", [a, b], IOFr(fv))
    ral_intro(p, c, "f", fv, D2, IOFr, prove)
    p.done()

if __name__ == "__main__":
    gen_kclihr()
    gen_kclxr()
    gen_kclrhr()
    gen_kiotrf()
    open("k31a.msrc", "w").write("\n".join(kh.L) + "\n")
