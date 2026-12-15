#!/usr/bin/env python3
"""Step 4b (k31, the rule terms with recursive calls), third part: the
names of the rule terms ( k19c with the k30 terms ).  ` knmtlr ` : the
telescope of rule ` J ` ; ` knmryr ` , ` knmrlr ` : the rule's type and
left side; ` knmihr ` : the right side's induction hypothesis of a
recursive field ( ` kiotex ` 's construction ); ` knmxr ` : the right
side's body; ` knmrhr ` : the right side.  Writes k31c.msrc."""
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
from k16b import Pp, Qq, Mm, Cs, Fs, Ks, USp, KLO
import k16d
import k17a
import k19a
import k19c
from k19a import NM, NMv, PM, nm_eq, nm_split, knmtel_at, knmrc_at, knmba_at, knmrs_at, knmpl_at, NTELR
from k19b import nm_insl, nm_lift, nm_bv, nm_co
from k18b import vx, ex_bv, ex_ba
import k27f
import k28k
import k30b
import k30i
import k30o
import k30q
import k30x
import k30y
import k30z
import k31a
import k31b
from k30y import HDL, G3R, SPKp, RPJ, J, fJ, gc_facts, pick, TBg, GG, RTG2
from k31b import MS, NMHL, KNMRTR_H, KNMRTR_C
from karith import Arith

grp = k30o.grp
NL, SPM = k30b.NL, k30b.SPM
TELR = k30b.TELR
BV = k30z.BV
KNMR_L = HDL + [G3R, k30y.SPKA] + NMHL + ["J e. %s" % Mm]
KNMTLR_L = KNMR_L + ["%s e. KEx" % BV, NM(BV, "M")]
KNMTLR_H = grp(KNMTLR_L)
KNMTLR_C = NM(TELR(BV), "M")
KNMRH_H = grp(KNMR_L)
KNMRL_H = grp(KNMR_L + ["R e. M"])

_XN = {}


def xfn(p, c):
    """the facts of knmrtr in the context c (cached as k30z's xf)"""
    k = (id(p), id(c))
    if k not in _XN:
        r = kasm.apply(p, c, "knmrtr", KNMRTR_H, KNMRTR_C, {})
        _XN[k] = (p, c, {TBg(GG): c.st("simpld", [r], TBg(GG)), NM(RTG2, "M"): c.st("simprd", [r], NM(RTG2, "M"))})
    return _XN[k][2]


def tel_atn(p, c, Y, Yl):
    return k30z.tel_at3(p, c, Y, Yl, xfn)


def rtg_atn(p, c):
    return k30z.rtg_at3(p, c, xfn)


def tel_nmr(p, c, Y, Yl, nY):
    return kasm.apply(p, c, "knmtlr", tinst(KNMTLR_H, {BV: Y}), NM(TELR(Y), "M"), {"%s e. KEx" % Y: Yl, NM(Y, "M"): nY})


def _ns():
    ns = dict(vars(k19c))
    ns.update(P=P, RTp=RTG2, TEL=TELR, tel_at=tel_atn, tel_nm=tel_nmr, rtsh_at=rtg_atn, KNMTLR_H=KNMTLR_H, KNMRH_H=KNMRH_H, KNMRL_H=KNMRL_H, xfn=xfn, kasm=kasm)
    return ns


def gen_knmtlr():
    src = inspect.getsource(k19c.gen_knmtl)
    src = src.replace("def gen_knmtl():", "def gen_knmtlr():", 1)
    src = src.replace('P("knmtl", "The constants of the telescope of rule ` J ` ending', 'P("knmtlr", "The constants of the telescope of rule ` J ` of the recursor with induction hypotheses ending', 1)
    src = src.replace("    c = Ctx(p, KNMTL_H)", "    c = Ctx(p, KNMTLR_H)", 1)
    a = src.index('    kr = c.st("syl", [g("D e. _V"), p.st("krtp"')
    b = src.index("    kS = A.mem(SPM)")
    src = src[:a] + '    nrt = xfn(p, c)[NM(RTp, "M")]\n' + src[b:]
    src = src.replace('g("Y e. KEx")', 'g("%s e. KEx")' % BV).replace('"Y"', '"%s"' % BV)
    assert "krtp" not in src and "knmrt" not in src and '"Y' not in src
    ns = _ns()
    exec(src, ns)
    ns["gen_knmtlr"]()


def _src_rule(name, new, desc_old, desc_new, vals):
    src = inspect.getsource(getattr(k19c, "gen_" + name))
    src = src.replace("def gen_%s():" % name, "def gen_%s():" % new, 1)
    assert desc_old in src
    src = src.replace(desc_old, desc_new, 1)
    for a, b in vals:
        assert a in src, a
        src = src.replace(a, b)
    return src


def gen_knmryr():
    src = _src_rule("knmry", "knmryr", 'P("knmry", "The constants of the type of rule ` J ` are', 'P("knmryr", "The constants of the type of rule ` J ` of the recursor with induction hypotheses are',
                    [('p.st("kryval", [], "( ( D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RY_, RYt))', 'p.st("kryrval", [], "( ( D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RY_, RYt))'),
                     ("    c = Ctx(p, KNMR_H)", "    c = Ctx(p, KNMRH_H)")])
    ns = _ns()
    ns.update(RY_="( D KRyr J )", RYt=k30b.RYr)
    exec(src, ns)
    ns["gen_knmryr"]()


def gen_knmrlr():
    src = _src_rule("knmrl", "knmrlr", 'P("knmrl", "The constants of the left side of rule ` J ` of the recursor named', 'P("knmrlr", "The constants of the left side of rule ` J ` of the recursor with induction hypotheses named',
                    [('p.st("krlval", [], "( ( R e. _V /\\\\ D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RL_, RLt("R")))', 'p.st("krlrval", [], "( ( R e. _V /\\\\ D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RL_, RLt("R")))'),
                     ("    c = Ctx(p, KNMRL_H)", "    c = Ctx(p, KNMRL_H)")])
    ns = _ns()
    ns.update(RL_="( ( R KRlr D ) ` J )", RLt=lambda r: trep(k30b.RLr, "R", r))
    exec(src, ns)
    ns["gen_knmrlr"]()


# ------------------------------------------------------------------ knmihr
IHTK = k31a.IHTK
DMK, NE, SBK, BKq, CODR, HDK = k30o.DMK, k30o.NE, k30o.SBK, k30o.BKq, k30o.CODR, k30o.HDK
RCq, KPLq = k30q.RCq, k30q.KPLq
KNMIHR_L = HDL + [G3R, "J e. %s" % Mm, SPKp, MS, NM(Cs(J), "M"), "R e. M", "R e. _om", "K e. %s" % fJ, "K e. %s" % RPJ]
KNMIHR_H = grp(KNMIHR_L)
KNMIHR_C = "( %s e. KEx /\\ %s )" % (IHTK, NM(IHTK, "M"))


def nm_rec(p, c, R_, rM, rO, sMM):
    """( H -> NM(RECt(R), M) ) from R e. M and R e. _om"""
    from k30e import RECt, US1, us1_klo
    RI = "if ( %s e. _V , %s , (/) )" % (R_, R_)
    ri = p.st("elimel", [p.st("0ex", [], "(/) e. _V")], "%s e. _V" % RI)
    rV = c.st("elexd", [rO], "%s e. _V" % R_)
    ie = c.st("syl", [rV, p.st("iftrue", [], "( %s e. _V -> %s = %s )" % (R_, RI, R_))], "%s = %s" % (RI, R_))
    riM = c.st("eqeltrd", [ie, rM], "%s e. M" % RI)
    n1 = nm_co(p, c, RI, US1, "M", sMM, riM, cv=ri)
    re_ = c.st("syl", [ie, p.st("!cong", [], "( %s = %s -> %s = %s )" % (RI, R_, RECt(RI), RECt(R_)))], "%s = %s" % (RECt(RI), RECt(R_)))
    return c.st("mpbid", [n1, nm_eq(p, c, re_, RECt(RI), RECt(R_), "M")], NM(RECt(R_), "M"))


def _tail_knmihr(p, c, v):
    from k18a import BA as BA18
    from k30e import RECt
    g = c.get
    b = v["b"]
    A0, z0 = b["A0"], v["z0"]
    sP, sQ, sK, sF, nO = b["sP"], b["sQ"], b["sK"], b["sF"], b["nO"]
    sMM, nC = g(MS), g(NM(Cs(J), "M"))
    CJ, BCP = Cs(J), BD(Cs(J), Pp)
    gx = gc_facts(p, c, b["jM"])
    kpP = k16d.kps_le_n(p, c, CJ, Pp, "( %s +o %s )" % (Pp, fJ), None, None, A0.le(Pp, "( %s +o %s )" % (Pp, fJ)), gx["kpC"])
    nbc = c.st("simprd", [c.st("mpbid", [nC, knmtel_at(p, c, CJ, gx["sC"], Pp, sP, kpP, "M", sMM)], NTELR(CJ, "M", Pp))], NM(BCP, "M"))
    tb = c.st("mpbid", [nbc, knmtel_at(p, c, BCP, b["bK"], fJ, sF, b["kpb"], "M", sMM)], NTELR(BCP, "M", fJ))
    nD = rsp_at(p, c, "o", "K", fJ, lambda o: NM(DM(BCP, o), "M"), c.st("simpld", [tb], "A. o e. %s %s" % (fJ, NM(DM(BCP, "o"), "M"))), b["kF"])
    X0 = INSL(DMK, USp)
    nX0 = nm_insl(p, c, DMK, b["dK"], "M", sMM, nD)
    x0K = c.st("syl2anc", [b["dK"], b["us"], p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (DMK, USp, KLO, X0))], "%s e. KEx" % X0)
    SM = "suc %s" % Mm
    X1 = LIFT(X0, SM, "K")
    nX1 = nm_lift(p, c, X0, x0K, SM, b["sm1"], "K", sK, "M", sMM, nX0)
    x1K = c.st("syl3anc", [x0K, b["sm1"], sK, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ K e. _om ) -> %s e. KEx )" % (X0, SM, X1))], "%s e. KEx" % X1)
    nB = nm_lift(p, c, X1, x1K, SBK, b["sB"], "(/)", z0, "M", sMM, nX1)
    bkK, kpB, codK = v["bkK"], v["kpB"], v["codK"]
    tel = c.st("mpbid", [nB, knmtel_at(p, c, BKq, bkK, NE, nO, kpB, "M", sMM)], NTELR(BKq, "M", NE))
    DMS = "A. o e. %s %s" % (NE, NM(DM(BKq, "o"), "M"))
    dms = c.st("simpld", [tel], DMS)
    CB = BD(BKq, NE)
    nCB = c.st("simprd", [tel], NM(CB, "M"))
    nrec = nm_rec(p, c, "R", g("R e. M"), b["sR"], sMM)
    NEF = "( %s +o %s )" % (NE, fJ)
    nhd = knmba_at(p, c, RECt("R"), v["reK"], SPM, A0.mem(SPM), NEF, A0.mem(NEF), "M", sMM, nrec)
    nrs = knmrs_at(p, c, CB, v["cbK"], Qq, sQ, v["spC"], HDK, v["hdK"], "M", sMM, nCB, nhd)
    SBO = k30o.KSB(fJ, "suc K")
    NK = "( %s +o %s )" % (NE, SBO)
    FX = "<. (/) , %s >." % NK
    FLD = k30o.FLD
    nfl = knmba_at(p, c, FX, v["flK0"], NE, nO, "(/)", z0, "M", sMM, nm_bv(p, c, NK, "M", sMM))
    RSC = v["RSC"]
    ncod = c.st("mpbird", [c.st("jca", [nrs, nfl], "( %s /\\ %s )" % (NM(RSC, "M"), NM(FLD, "M"))), nm_split(p, c, "3o", RSC, FLD, "M", sMM, vx(p, RSC), vx(p, FLD))], NM(CODR, "M"))
    rc = knmrc_at(p, c, BKq, bkK, NE, nO, kpB, CODR, codK, "M", sMM)
    nrq = c.st("mpbird", [c.st("jca", [dms, ncod], "( %s /\\ %s )" % (DMS, NM(CODR, "M"))), rc], NM(RCq, "M"))
    cp = knmpl_at(p, c, RCq, v["rcK"], NE, nO, v["kpR"], "M", sMM)
    npl = c.st("mpbird", [nrq, c.st("eqeq1d", [cp], "( %s <-> %s )" % (NM(KPLq, "M"), NM(RCq, "M")))], NM(KPLq, "M"))
    nih = c.st("mpbird", [npl, nm_eq(p, c, v["tq"], IHTK, KPLq, "M")], NM(IHTK, "M"))
    c.st("jca", [v["ihK"], nih], KNMIHR_C)


def gen_knmihr():
    src = k31a._src_kclihr()
    src = src.replace("def gen_kclihr():", "def gen_knmihr():", 1)
    old = src[src.index('p = P("kclihr"'):src.index("\n", src.index('p = P("kclihr"'))]
    src = src.replace(old, 'p = P("knmihr", "The right side\'s induction hypothesis of recursive field ` K ` of rule ` J ` of the recursor with induction hypotheses named ` R ` is an expression that mentions only the names of the constructor\'s type and ` R ` .")', 1)
    src = src.replace("    c = Ctx(p, KCLIHR_H)", "    c = Ctx(p, KNMIHR_H)", 1)
    src = src.replace("    _tail_kclihr(p, c, locals())\n", "    _tail_knmihr(p, c, locals())\n", 1)
    ns = dict(vars(k30q))
    ns.update(P=P, KNMIHR_H=KNMIHR_H, basics3=k31a.basics3, R0=R0, KPLEX=k31a.k18a.KPLEX, KIOTEX_C=k30x.KIOTEX_C, _tail_knmihr=_tail_knmihr)
    exec(src, ns)
    ns["gen_knmihr"]()



# ------------------------------------------------------------------ knmxr , knmrhr
XS, TR, APP, X0R, SEQR = k30i.XS, k30i.TR, k30i.APP, k30i.X0R, k30i.SEQR
MINt, FK = k30i.MINt, k30i.FK
XRr = k30b.XRr
KNMXR_L = HDL + [G3R, "J e. %s" % Mm, SPKp, MS, NM(Cs(J), "M"), "R e. M", "R e. _om"]
KNMXR_H = grp(KNMXR_L)
KNMXR_C = "( %s e. KEx /\\ %s )" % (XRr, NM(XRr, "M"))


def gen_knmxr():
    from k18a import BA as BA18
    import k27h
    import k30k
    p = P("knmxr", "The right side's body of rule ` J ` of the recursor with induction hypotheses named ` R ` is an expression that mentions only the names of the constructor's type and ` R ` .")
    TOK = set(tstr(KNMXR_H).split()) | set(k30i.IHTe.split()) | set(k30i.TRe.split()) | set(XRr.split()) | {"a", "m", "e"}
    tv = pick(TOK)[0]
    XC = lambda m: "( %s e. KEx /\\ %s )" % (XS(m), NM(XS(m), "M"))
    IHC = lambda t: "( %s e. KEx /\\ %s )" % (k30i.IHT(t), NM(k30i.IHT(t), "M"))
    IB = lambda t: "( -. %s -> %s )" % (TR(t), IHC(t))
    IQ = lambda m: "A. %s e. %s %s" % (tv, m, IB(tv))
    CT_t = (("%s e. _om" % fJ, "%s e. KEx" % MINt), (MS, NM(X0R, "M")))
    CT = tstr(CT_t)
    PX = lambda m: "( ( %s /\\ %s ) -> %s )" % (CT, IQ(m), XC(m))
    for v_ in ("m", "a"):
        assert v_ not in set(PX("(/)").split()), v_
    fcong = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PX("m"), PX(v))) for v in ("(/)", "a", "suc a", fJ)]
    c0 = Ctx(p, (CT_t, IQ("(/)")))
    xs0 = c0.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % X0R), p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQR, SEQR))], "( %s e. _V -> %s = %s )" % (X0R, XS("(/)"), X0R))],
                              "%s = %s" % (XS("(/)"), X0R))], "%s = %s" % (XS("(/)"), X0R))
    z0 = c0.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    x0K = c0.st("syl3anc", [c0.get("%s e. KEx" % MINt), c0.get("%s e. _om" % fJ), z0, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (MINt, fJ, X0R))], "%s e. KEx" % X0R)
    cg0 = c0.st("syl", [xs0, p.st("!cong", [], "( %s = %s -> ( %s <-> ( %s e. KEx /\\ %s ) ) )" % (XS("(/)"), X0R, XC("(/)"), X0R, NM(X0R, "M")))], "( %s <-> ( %s e. KEx /\\ %s ) )" % (XC("(/)"), X0R, NM(X0R, "M")))
    base = c0.st("mpbird", [c0.st("jca", [x0K, c0.get(NM(X0R, "M"))], "( %s e. KEx /\\ %s )" % (X0R, NM(X0R, "M"))), cg0], XC("(/)"))
    c = Ctx(p, (("a e. _om", PX("a")), (CT_t, IQ("suc a"))))
    g = c.get
    sa, pa = g("a e. _om"), g(PX("a"))
    iq1 = g(IQ("suc a"))
    im = p.st("ax-mp", [p.st("sssucid", [], "a C_ suc a"), p.st("ssralv", [], "( a C_ suc a -> ( %s -> %s ) )" % (IQ("suc a"), IQ("a")))], "( %s -> %s )" % (IQ("suc a"), IQ("a")))
    iqa = c.st("mpd", [iq1, c.st("a1i", [im], "( %s -> %s )" % (IQ("suc a"), IQ("a")))], IQ("a"))
    ct = c.st("jca", [c.st("jca", [g("%s e. _om" % fJ), g("%s e. KEx" % MINt)], tstr(CT_t[0])), c.st("jca", [g(MS), g(NM(X0R, "M"))], tstr(CT_t[1]))], CT)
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
    ihc = cb.st("mpd", [cb.get("-. %s" % TR("a")), up(p, iba, IB("a"), chb)], IHC("a"))
    ihK, ihN = cb.st("simpld", [ihc], "%s e. KEx" % b_), cb.st("simprd", [ihc], NM(b_, "M"))
    xa2 = up(p, xa, XC("a"), chb)
    xaK, xaN = cb.st("simpld", [xa2], "%s e. KEx" % a_), cb.st("simprd", [xa2], NM(a_, "M"))
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)
    lb = cb.st("simp1d", [cb.st("syl2anc", [xaK, ihK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (a_, b_, BIN))], BIN)], "%s e. KEx" % AP)
    sMb = up(p, g(MS), MS, chb)
    nap = cb.st("mpbird", [cb.st("jca", [xaN, ihN], "( %s /\\ %s )" % (NM(a_, "M"), NM(b_, "M"))), nm_split(p, cb, "3o", a_, b_, "M", sMb, vx(p, a_), vx(p, b_))], NM(AP, "M"))
    eb = cb.st("eqtrd", [up(p, xsu, "%s = %s" % (XS("suc a"), Tx), chb), cb.st("syl", [cb.get("-. %s" % TR("a")), p.st("iffalse", [], "( -. %s -> %s = %s )" % (TR("a"), Tx, AP))], "%s = %s" % (Tx, AP))],
                 "%s = %s" % (XS("suc a"), AP))
    XAP = "( %s e. KEx /\\ %s )" % (AP, NM(AP, "M"))
    gb = cb.st("mpbird", [cb.st("jca", [lb, nap], XAP), cb.st("syl", [eb, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (XS("suc a"), AP, XC("suc a"), XAP))], "( %s <-> %s )" % (XC("suc a"), XAP))], XC("suc a"))
    xs = p.st("pm2.61dan", [ga, gb], "( %s -> %s )" % (c.H, XC("suc a")))
    s1 = p.st("ex", [xs], "( ( a e. _om /\\ %s ) -> %s )" % (PX("a"), PX("suc a")))
    stp = p.st("ex", [s1], "( a e. _om -> ( %s -> %s ) )" % (PX("a"), PX("suc a")))
    fin = p.st("finds", fcong + [base, stp], "( %s e. _om -> %s )" % (fJ, PX(fJ)))
    cf = Ctx(p, KNMXR_H)
    gf = cf.get
    jM, sM, sMM = gf("J e. %s" % Mm), gf("%s e. _om" % Mm), gf(MS)
    gx = gc_facts(p, cf, jM)
    sF = gx["sF"]
    jo = k16d.elnn_l(p, cf, "J", jM, Mm, sM)
    KSJ = "( KSb ` <. %s , suc J >. )" % Mm
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = J )" % (KSJ, Mm, Mm, KSJ)
    kr_ = cf.st("syl2anc", [sM, jM, p.st("ksbreg", [], "( ( %s e. _om /\\ J e. %s ) -> %s )" % (Mm, Mm, KR))], KR)
    kO = k16d.elnn_l(p, cf, KSJ, cf.st("simpld", [kr_], "%s e. %s" % (KSJ, Mm)), Mm, sM)
    A = Arith(p, cf, {fJ: sF, KSJ: kO})
    miK = cf.st("syl", [A.mem(FK), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FK, MINt))], "%s e. KEx" % MINt)
    z0 = A.mem("(/)")
    nx0 = knmba_at(p, cf, MINt, miK, fJ, sF, "(/)", z0, "M", sMM, nm_bv(p, cf, FK, "M", sMM))
    nmq = kasm.apply(p, cf, "kiotst", k30k.KIOTST_H, k30k.KIOTST_C, {"J e. _om": jo, "%s e. KEx" % Cs("J"): gx["sC"], KPS(Cs("J"), k17a.NJc): gx["kpC"], "%s e. _om" % fJ: sF})
    fv = pick(set(tstr(cf.t).split()) | {tv} | set(tstr(KNMIHR_H).split()) | set(KNMIHR_C.split()))[0]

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
        r = kasm.apply(p, c3, "knmihr", tinst(KNMIHR_H, {"K": fv}), tsub(KNMIHR_C, {"K": fv}), {"%s e. %s" % (fv, RPJ): tR, "%s e. %s" % (fv, fJ): tF3})
        return p.st("ex", [r], "( %s -> %s )" % (c2.H, IB(fv)))
    iq = ral_intro(p, cf, tv, fv, fJ, IB, piq)
    ctf = cf.st("jca", [cf.st("jca", [sF, miK], tstr(CT_t[0])), cf.st("jca", [sMM, nx0], tstr(CT_t[1]))], CT)
    cf.st("mpd", [cf.st("jca", [ctf, iq], "( %s /\\ %s )" % (CT, IQ(fJ))), cf.st("syl", [sF, fin], PX(fJ))], KNMXR_C)
    p.done()


RH_ = "( ( R KRhr D ) ` J )"


def gen_knmrhr():
    from k18a import KPL
    p = P("knmrhr", "The constants of the right side of rule ` J ` of the recursor with induction hypotheses named ` R ` are among those of the declaration's types, the type's and constructors' names and ` R ` .")
    c = Ctx(p, KNMRL_H)
    g = c.get
    jM, sM, sP, sMM, rM, sD = g("J e. %s" % Mm), g("%s e. _om" % Mm), g("%s e. _om" % Pp), g(MS), g("R e. M"), g("D e. _V")
    gx = gc_facts(p, c, jM)
    jo = k16d.elnn_l(p, c, "J", jM, Mm, sM)
    rO = c.st("sseldd", [c.st("syl", [sMM, p.st("elpwi", [], "( M e. %s -> M C_ _om )" % PM)], "M C_ _om"), rM], "R e. _om")
    A = Arith(p, c, {Pp: sP, Mm: sM, fJ: gx["sF"]})
    kN = A.mem(NL)
    fx = {SPKp: rsp_at(p, c, "j'", "J", Mm, lambda j: tinst(SPKp, {"J": j}), g(k30y.SPKA), jM),
          NM(Cs(J), "M"): rsp_at(p, c, "j'", "J", Mm, lambda j: NM(Cs(j), "M"), g(NMHL[2]), jM), "R e. _om": rO}
    xr = kasm.apply(p, c, "knmxr", KNMXR_H, KNMXR_C, fx)
    xK, xN = c.st("simpld", [xr], "%s e. KEx" % XRr), c.st("simprd", [xr], NM(XRr, "M"))
    t = tel_atn(p, c, XRr, xK)
    nt = tel_nmr(p, c, XRr, xK, xN)
    TX = TELR(XRr)
    RHr = k30b.RHr
    assert RHr == KPL(TX, NL)
    cp = knmpl_at(p, c, TX, t["tK"], NL, kN, t["tkp"], "M", sMM)
    nr = c.st("mpbird", [nt, c.st("eqeq1d", [cp], "( %s <-> %s )" % (NM(RHr, "M"), NM(TX, "M")))], NM(RHr, "M"))
    rV = c.st("elexd", [rO], "R e. _V")
    e = c.st("syl3anc", [rV, sD, jo, p.st("krhrval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RH_, RHr))], "%s = %s" % (RH_, RHr))
    c.st("mpbird", [nr, nm_eq(p, c, e, RH_, RHr, "M")], NM(RH_, "M"))
    p.done()

if __name__ == "__main__":
    gen_knmtlr()
    gen_knmryr()
    gen_knmrlr()
    gen_knmihr()
    gen_knmxr()
    gen_knmrhr()
    open("k31c.msrc", "w").write("\n".join(kh.L) + "\n")
