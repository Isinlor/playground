#!/usr/bin/env python3
"""Step 4c, M5 (k45, sixth part): the right side of rule ` J ` of a mutual
block is closed, and the rule holds at every tail ( k31a for a mutual
block).  ` kmclihr ` : the right side's induction hypothesis of a recursive
field ` K ` with target former ` E ` is an expression closed below the
rule's binders ( ` kmiotex ` 's construction from the declaration's shape:
the binder types are the field's domain lifted twice, closed by
` kcllift ` ; the body the recursor constant of ` E ` at the binders
applied to the spine of the lifted domain's body and to the field);
` kmclxr ` : the right side's body is closed (induction along the fields,
` kmclihr ` at the target of each recursive field through a fresh former
` g' ` ); ` kmclrh ` : the right side is a closed expression ( ` kmrhval ` );
` kmiotrf ` : rule ` J ` holds at every tail ( ` kmiotr ` at ` R0 ` and
` kdefcl0 ` ).  Writes k45f.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import KPS, up, trep, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, RC, LIFT, INSL
from k16d import elnn_l
import k18a
from k18a import BA, node_split, kcltel_at, kclrc_at, kclba_at, kclrs_at, kclpl_at, kplex_at, TELR
from k18b import vx, cl_depth, cl_bv
from k30e import RECt, US1, us1_klo
import k30o
from k41h import Pp, NF, Mm, Cs, USp
import k41h
import k40c
import k42d
import k42h
import k42j
import k42k
import k44a
import k44b
import k44i
import k44j
import k44m
import k44o
import k44s
import k44v
import k44w
import k44x
import k45d
import k45e
from k44b import NL, SPM, NFM, J, fJ, NJc, OJ
from k45a import cl_inslm
from k45b import pick
from k45e import KMCLR_L, rule_m, tel_atx, tel_cl, CLE
from karith import Arith

grp = k44m.grp
QE = k44w.QE
RE = k44w.RE
TGK = k44w.TGK
RPJ = k44w.RPJ
SPKp, TGF = k42d.SPKp, k42h.TGF
IHTK = k44i.IHT("K")
KMCLIHR_L = ["S e. %s" % D1, "T e. %s" % D3] + [l for l in k44w.KIOTX_L if l not in ("s e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3)] + [CL(Cs(J), "(/)")]
KMCLIHR_H = grp(KMCLIHR_L)
KMCLIHR_C = "( %s e. KEx /\\ %s )" % (IHTK, CL(IHTK, NL))
assert k44w.KIOTEX_C == "%s e. KEx" % IHTK


def _src_basics3():
    src = k44w._src_basics2()
    src = src.replace("def basics2(p, c):", "def basics3(p, c):", 1)
    old = 'b["sS"], b["sT"], b["sU"], b["sD"] = g("s e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V")'
    assert src.count(old) == 1
    return src.replace(old, 'b["sS"], b["sT"], b["sU"], b["sD"] = g("S e. %s" % D1), g("T e. %s" % D3), g("T e. %s" % D3), g("D e. _V")', 1)


def _tail_kmclihr(p, c, v):
    from k44o import DMK, NE, SBK, BKq, CODR, HDK, RCq, KPLq, FLD, NK, CB
    g = c.get
    b = v["b"]
    A0, z0 = b["A0"], v["z0"]
    sP, sQ, sK, sF, nO = b["sP"], b["sQ"], b["sK"], b["sF"], b["nO"]
    clC = g(CL(Cs(J), "(/)"))
    CJ, BCP = Cs(J), BD(Cs(J), Pp)
    # the field's domain is closed below the parameters and the earlier fields
    clbd = c.st("syl3anc", [v["cK"], c.st("jca", [sP, v["kpP"]], "( %s e. _om /\\ %s )" % (Pp, KPS(CJ, Pp))), clC,
                            p.st("kclbd", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ %s ) /\\ %s ) -> %s )" % (CJ, Pp, KPS(CJ, Pp), CL(CJ, "(/)"), CL(BCP, Pp)))], CL(BCP, Pp))
    tb = c.st("mpbid", [clbd, kcltel_at(p, c, BCP, b["bK"], fJ, sF, b["kpb"], Pp, sP)], TELR(BCP, Pp, fJ))
    dmb = rsp_at(p, c, "o", "K", fJ, lambda o: CL(DM(BCP, o), "( %s +o %s )" % (Pp, o)), c.st("simpld", [tb], "A. o e. %s %s" % (fJ, CL(DM(BCP, "o"), "( %s +o o )" % Pp))), b["kF"])
    assert DM(BCP, "K") == DMK
    PK = "( %s +o K )" % Pp
    pkO = A0.mem(PK)
    X0 = INSL(DMK, USp)
    cx0 = cl_inslm(p, c, DMK, b["dK"], PK, pkO, dmb)
    x0K = c.st("syl2anc", [b["dK"], b["us"], p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (DMK, USp, k44b.KLO, X0))], "%s e. KEx" % X0)
    SM = NFM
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
    assert CB == BD(BKq, NE)
    clCB = c.st("simprd", [tel], CL(CB, NLE))
    kNLE = A0.mem(NLE)
    # the head: the recursor constant of E at the binders
    u1 = p.st("elexi", [us1_klo(p)], "%s e. _V" % US1)
    crec = c.st("syl", [kNLE, p.st("kclcv", [p.st("fvex", [], "%s e. _V" % RE), u1], "( %s e. _om -> %s = 1o )" % (NLE, k18a.CLv(RECt(RE), NLE)))], CL(RECt(RE), NLE))
    NEF = "( %s +o %s )" % (NE, fJ)
    assert HDK == BA(RECt(RE), SPM, NEF)
    chd = kclba_at(p, c, RECt(RE), v["reK"], SPM, A0.mem(SPM), NEF, A0.mem(NEF), NLE, kNLE, crec, A0.le("( %s +o %s )" % (NEF, SPM), NLE))
    crs = kclrs_at(p, c, CB, v["cbK"], QE, sQ, v["spC"], HDK, v["hdK"], NLE, kNLE, clCB, chd)
    # the field at the binders
    SBO = k30o.KSB(fJ, "suc K")
    assert NK == "( %s +o %s )" % (NE, SBO)
    sbO = A0.labs[SBO]
    nra = c.st("syl3anc", [sbO, sF, nO, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (SBO, fJ, NE, SBO, fJ, NE, SBO, NE, fJ))],
               "( %s e. %s <-> %s e. ( %s +o %s ) )" % (SBO, fJ, NK, NE, fJ))
    nk1 = c.st("mpbid", [b["sbr"], nra], "%s e. ( %s +o %s )" % (NK, NE, fJ))
    nk2 = c.st("sseldd", [A0.le("( %s +o %s )" % (NE, fJ), NLE), nk1], "%s e. %s" % (NK, NLE))
    FX = "<. (/) , %s >." % NK
    assert FLD == BA(FX, NE, "(/)")
    cfl = kclba_at(p, c, FX, v["flK0"], NE, nO, "(/)", z0, NLE, kNLE, cl_bv(p, c, NK, NLE, nk2, kNLE), A0.le("( (/) +o %s )" % NE, NLE))
    RSC = v["RSC"]
    assert CODR == "<. 3o , <. %s , %s >. >." % (RSC, FLD)
    ccod = c.st("mpbird", [c.st("jca", [crs, cfl], "( %s /\\ %s )" % (CL(RSC, NLE), CL(FLD, NLE))), node_split(p, c, "3o", RSC, FLD, NLE, kNLE, vx(p, RSC), vx(p, FLD))], CL(CODR, NLE))
    rc = kclrc_at(p, c, BKq, bkK, NE, nO, kpB, CODR, codK, NL, kN)
    crq = c.st("mpbird", [c.st("jca", [dms, ccod], "( %s /\\ %s )" % (DMS, CL(CODR, NLE))), rc], CL(RCq, NL))
    cp = kclpl_at(p, c, RCq, v["rcK"], NE, nO, v["kpR"], NL, kN)
    cpl = c.st("mpbird", [crq, c.st("eqeq1d", [cp], "( %s <-> %s )" % (CL(KPLq, NL), CL(RCq, NL)))], CL(KPLq, NL))
    cih = c.st("mpbird", [cpl, k18a.cl_eq(p, c, v["tq"], IHTK, KPLq, NL)], CL(IHTK, NL))
    c.st("jca", [v["ihK"], cih], KMCLIHR_C)


def _src_kmclihr():
    src = k44w._src_kmiotex()
    src = src.replace("def gen_kmiotex():", "def gen_kmclihr():", 1)
    old = 'p = P("kmiotex", "The right side\'s induction hypothesis of a recursive field of rule ` J ` of a mutual block is an expression.")'
    assert src.count(old) == 1
    src = src.replace(old, 'p = P("kmclihr", "The right side\'s induction hypothesis of a recursive field ` K ` of rule ` J ` of a mutual block with target former ` E ` is an expression closed below the rule\'s binders.")', 1)
    R = [("    c = Ctx(p, KIOTX_H)", "    c = Ctx(p, KMCLIHR_H)", 1),
         ("    b = basics2(p, c)", "    b = basics3(p, c)", 1),
         ('"S": "s", "T": "U", "R": R0', '"S": "S", "T": "T", "R": R0', 1),
         ('"( s e. %s /\\\\ %s e. %s /\\\\ U e. %s )" % (D1, R0, D2, D3)', '"( S e. %s /\\\\ %s e. %s /\\\\ T e. %s )" % (D1, R0, D2, D3)', 1),
         ("<. s , <. ( _om X. { (/) } ) , U >. >.", "<. S , <. ( _om X. { (/) } ) , T >. >.", None),
         ('    c.st("eqeltrd", [tq, pl], KIOTEX_C)\n', '    ihK = c.st("eqeltrd", [tq, pl], KIOTEX_C)\n    _tail_kmclihr(p, c, locals())\n', 1)]
    for old, new, cnt in R:
        n = src.count(old)
        assert n > 0 and (cnt is None or n == cnt), (old[:80], n)
        src = src.replace(old, new)
    assert "<. s ," not in src and '"s e.' not in src
    return src


def gen_kmclihr():
    ns = dict(vars(k44o))
    ns.update(P=P, R0=R0, KPLEX=k18a.KPLEX, KMCLIHR_H=KMCLIHR_H, KIOTEX_C=k44w.KIOTEX_C, _tail_kmclihr=_tail_kmclihr)
    exec(_src_basics3(), ns)
    exec(_src_kmclihr(), ns)
    ns["gen_kmclihr"]()


# ------------------------------------------------------------------ kmclxr
XS, TR, APP, X0R, SEQR, MINt, FK = k44i.XS, k44i.TR, k44i.APP, k44i.X0R, k44i.SEQR, k44i.MINt, k44i.FK
XRm = k44i.XRm
RA = "A. e e. %s ( R ` e ) e. _om" % NF
KMCLXR_L = KMCLR_L + [RA]
KMCLXR_H = grp(KMCLXR_L)
KMCLXR_C = "( %s e. KEx /\\ %s )" % (XRm, CL(XRm, NL))


def gen_kmclxr():
    from k18a import BA as BA18
    p = P("kmclxr", "The right side's body of rule ` J ` of a mutual block with the recursors named ` R ` is an expression closed below the rule's binders.")
    TOK = set(tstr(KMCLXR_H).split()) | set(k44i.IHTe.split()) | set(k44i.TRe.split()) | set(XRm.split()) | {"a", "m", "e"}
    tv = pick(TOK)[0]
    XC = lambda m: "( %s e. KEx /\\ %s )" % (XS(m), CL(XS(m), NL))
    IHC = lambda t: "( %s e. KEx /\\ %s )" % (k44i.IHT(t), CL(k44i.IHT(t), NL))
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
    xsu = c.st("syl", [sa, p.st("kmxrsuc", [], "( a e. _om -> %s = %s )" % (XS("suc a"), Tx))], "%s = %s" % (XS("suc a"), Tx))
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
    a_, b_ = XS("a"), k44i.IHT("a")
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
    cf = Ctx(p, KMCLXR_H)
    gf = cf.get
    d = rule_m(p, cf)
    jM, sM, sP, sF, jo = d["jM"], d["sM"], d["sP"], d["sF"], d["jo"]
    KSJ = "( KSb ` <. %s , suc J >. )" % Mm
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = J )" % (KSJ, Mm, Mm, KSJ)
    kr_ = cf.st("syl2anc", [sM, jM, p.st("ksbreg", [], "( ( %s e. _om /\\ J e. %s ) -> %s )" % (Mm, Mm, KR))], KR)
    kM = cf.st("simpld", [kr_], "%s e. %s" % (KSJ, Mm))
    kO = elnn_l(p, cf, KSJ, kM, Mm, sM)
    A = d["A"]
    A.labs[KSJ] = kO
    assert FK == "( %s +o %s )" % (fJ, KSJ)
    miK = cf.st("syl", [A.mem(FK), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FK, MINt))], "%s e. KEx" % MINt)
    kN = d["kN"]
    fa = cf.st("syl3anc", [kO, sM, sF, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (KSJ, Mm, fJ, KSJ, Mm, fJ, KSJ, fJ, Mm))],
               "( %s e. %s <-> %s e. ( %s +o %s ) )" % (KSJ, Mm, FK, fJ, Mm))
    fk1 = cf.st("mpbid", [kM, fa], "%s e. ( %s +o %s )" % (FK, fJ, Mm))
    fk2 = cf.st("sseldd", [A.le("( %s +o %s )" % (fJ, Mm), NL), fk1], "%s e. %s" % (FK, NL))
    z0 = d["z0"]
    cx0 = kclba_at(p, cf, MINt, miK, fJ, sF, "(/)", z0, NL, kN, cl_bv(p, cf, FK, NL, fk2, kN), A.le("( (/) +o %s )" % fJ, NL))
    base = {"J e. _om": jo, "%s e. KEx" % Cs("J"): d["sC"], KPS(Cs("J"), NJc): d["kpC"], "%s e. _om" % fJ: sF, "%s e. _om" % NF: d["sNF"]}
    nmq = kasm.apply(p, cf, "kmiotst", k44j.KIOTST_H, k44j.KIOTST_C, base)
    g3v = pick(TOK | {tv})[0]
    base[k40c.G3] = k44s.g3_from_gc2(p, cf, gf(k45d.GC), g3v)
    base[SPKp] = rsp_at(p, cf, "j'", J, Mm, lambda j: tinst(SPKp, {"J": j}), gf(k45d.SPKA), jM)
    base[CL(Cs(J), "(/)")] = rsp_at(p, cf, "j'", J, Mm, lambda j: CL(Cs(j), "(/)"), gf(k45d.CLCA), jM)
    tgf = rsp_at(p, cf, "j'", J, Mm, lambda j: tinst(TGF, {"J": j}), gf(k45d.TGFA), jM)
    fv = pick(TOK | {tv, g3v} | set(tstr(KMCLIHR_H).split()) | set(KMCLIHR_C.split()))[0]
    GV = "g'"
    assert GV not in TOK and GV not in set(tstr(KMCLIHR_H).split())

    def piq(c2):
        ch = [cf.H, c2.H]
        tF = c2.get("%s e. %s" % (fv, fJ))
        NOR = k41h.NOREC("J", fv)
        c3 = Ctx(p, (c2.t, "-. %s" % TR(fv)))
        ch3 = ch + [c3.H]
        L3 = lambda lab_, st: up(p, lab_, st, ch3)
        nm = rsp_at(p, c3, "t", fv, fJ, lambda t: "( %s <-> %s )" % (TR(t), k41h.NOREC("J", t)), L3(nmq, k44j.KIOTST_C), up(p, tF, "%s e. %s" % (fv, fJ), [c2.H, c3.H]))
        nn_ = c3.st("mtbid", [c3.get("-. %s" % TR(fv)), nm], "-. %s" % NOR)
        b3 = {k_: L3(v_, k_) for k_, v_ in base.items()}
        b3["%s e. %s" % (fv, fJ)] = up(p, tF, "%s e. %s" % (fv, fJ), [c2.H, c3.H])
        kr = kasm.apply(p, c3, "kmnrrp", tinst(k42k.KNRRP_H, {"K": fv}), tsub(k42k.KNRRP_C, {"K": fv}), b3)
        tR = c3.st("mpd", [nn_, kr], "%s e. %s" % (fv, RPJ))
        b3["%s e. %s" % (fv, RPJ)] = tR
        TGl = k42h.TGk(fv)
        tgl = rsp_at(p, c3, "k", fv, RPJ, lambda k_: "%s e. %s" % (k42h.TGk(k_), NF), L3(tgf, TGF), tR)
        IHC_ = tsub(KMCLIHR_C, {"K": fv})
        BG = lambda e: "( %s = %s -> %s )" % (TGl, e, IHC_)

        def pg(cg):
            gN = cg.get("%s e. %s" % (GV, NF))
            ct = Ctx(p, (cg.t, "%s = %s" % (TGl, GV)))
            cht = ch3 + [cg.H, ct.H]
            gN2 = up(p, gN, "%s e. %s" % (GV, NF), [cg.H, ct.H])
            fxg = {k_: up(p, v_, k_, [c3.H, cg.H, ct.H]) for k_, v_ in b3.items()}
            fxg["%s = %s" % (TGl, GV)] = ct.get("%s = %s" % (TGl, GV))
            fxg["( R ` %s ) e. _om" % GV] = rsp_at(p, ct, "e", GV, NF, lambda e: "( R ` %s ) e. _om" % e, up(p, gf(RA), RA, cht), gN2)
            QG = tsub("%s e. _om" % QE, {"E": GV})
            fxg[QG] = ct.st("simp2d", [rsp_at(p, ct, "e", GV, NF, k45d.BDF, up(p, gf(k45d.FORM), k45d.FORM, cht), gN2)], QG)
            KH = tinst(KMCLIHR_H, {"K": fv, "E": GV})
            miss = kasm.missing(ct, KH, fxg)
            assert not miss, [m_[:200] for m_ in miss]
            rr = kasm.apply(p, ct, "kmclihr", KH, IHC_, fxg)
            return p.st("ex", [rr], "( %s -> %s )" % (cg.H, BG(GV)))
        alg = ral_intro(p, c3, GV, GV, NF, BG, pg)
        r = c3.st("mpd", [c3.st("eqidd", [], "%s = %s" % (TGl, TGl)), rsp_at(p, c3, GV, TGl, NF, BG, alg, tgl)], IHC_)
        return p.st("ex", [r], "( %s -> %s )" % (c2.H, IB(fv)))
    iq = ral_intro(p, cf, tv, fv, fJ, IB, piq)
    ctf = cf.st("jca", [cf.st("jca", [sF, miK], tstr(CT_t[0])), cf.st("jca", [kN, cx0], tstr(CT_t[1]))], CT)
    cf.st("mpd", [cf.st("jca", [ctf, iq], "( %s /\\ %s )" % (CT, IQ(fJ))), cf.st("syl", [sF, fin], PX(fJ))], KMCLXR_C)
    p.done()


# ------------------------------------------------------------------ kmclrh
KMCLRH_H = grp(KMCLR_L + ["R e. _V", RA])
RH_ = "( ( R KMrh D ) ` J )"
RHm = k44a.RHm
TELm = k45e.TELm
assert RHm == k18a.KPL(TELm(XRm), NL)


def gen_kmclrh():
    p = P("kmclrh", "The right side of rule ` J ` of a mutual block with the recursors named ` R ` and closed types is a closed expression.")
    c = Ctx(p, KMCLRH_H)
    g = c.get
    d = rule_m(p, c)
    z0, kN = d["z0"], d["kN"]
    xr = kasm.apply(p, c, "kmclxr", KMCLXR_H, KMCLXR_C, {})
    xK, xC = c.st("simpld", [xr], "%s e. KEx" % XRm), c.st("simprd", [xr], CL(XRm, NL))
    t = tel_atx(p, c, d, XRm, xK)
    ct = tel_cl(p, c, XRm, xK, xC)
    TX = TELm(XRm)
    cp = kclpl_at(p, c, TX, t["tK"], NL, kN, t["tkp"], "(/)", z0)
    cr = c.st("mpbird", [ct, c.st("eqeq1d", [cp], "( %s <-> %s )" % (CL(RHm, "(/)"), CL(TX, "(/)")))], CL(RHm, "(/)"))
    rK = kplex_at(p, c, TX, t["tK"], NL, kN, t["tkp"])
    e = c.st("syl3anc", [g("R e. _V"), g("D e. _V"), d["jo"], p.st("kmrhval", [], "( ( R e. _V /\\ D e. _V /\\ J e. _om ) -> %s = %s )" % (RH_, RHm))], "%s = %s" % (RH_, RHm))
    c.st("jca", [c.st("eqeltrd", [e, rK], "%s e. KEx" % RH_), c.st("mpbird", [cr, k18a.cl_eq(p, c, e, RH_, RHm, "(/)")], CL(RH_, "(/)"))], CLE(RH_))
    p.done()


# ------------------------------------------------------------------ kmiotrf
RL_, RY_ = k45e.RL_, k45e.RY_
_seen = set()
KMIOTRF_L = []
for _l in k44x.KIOTR_L + [tsub(l, {"S": "s"}) for l in KMCLR_L] + [RA]:
    if _l not in _seen:
        _seen.add(_l)
        KMIOTRF_L.append(_l)
KMIOTRF_H = grp(KMIOTRF_L)
WS = lambda e, f: k44x.KIl(e, f, "s", "U")
IOFm = lambda f: "( %s = %s /\\ %s e. %s )" % (WS(RL_, f), WS(RH_, f), WS(RL_, f), WS(RY_, f))
KMIOTRF_C = "A. f e. %s %s" % (D2, IOFm("f"))


def gen_kmiotrf():
    p = P("kmiotrf", "Rule ` J ` of a mutual block with the recursors named ` R ` holds in the model at every tail: its left side and right side are closed, so their values do not depend "
          "on the tail ( ` kdefcl0 ` ), and ` kmiotr ` gives the rule at the tail ` R0 ` .")
    c = Ctx(p, KMIOTRF_H)
    g = c.get
    kio = kasm.apply(p, c, "kmiotr", k44x.KIOTR_H, k44x.KIOTR, {})
    mS = {"S": "s"}
    cl = {}
    for (lab, e, H_) in (("kmclrl", RL_, k45e.KMCLRL_H), ("kmclrh", RH_, KMCLRH_H), ("kmclry", RY_, k45e.KMCLR_H)):
        x = kasm.apply(p, c, lab, tinst(H_, mS), CLE(e), {})
        cl[e] = (c.st("simpld", [x], "%s e. KEx" % e), c.st("simprd", [x], CL(e, "(/)")))
    sS, sU = g("s e. %s" % D1), g("U e. %s" % D3)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    W0 = lambda e: WS(e, R0)
    v1, v2 = c.st("simpld", [kio], "%s = %s" % (W0(RL_), W0(RH_))), c.st("simprd", [kio], "%s e. %s" % (W0(RL_), W0(RY_)))
    fv = pick(set(tstr(c.t).split()) | set(KMIOTRF_C.split()))[0]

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
        return c2.st("jca", [a, b], IOFm(fv))
    ral_intro(p, c, "f", fv, D2, IOFm, prove)
    p.done()


if __name__ == "__main__":
    gen_kmclihr()
    gen_kmclxr()
    gen_kmclrh()
    gen_kmiotrf()
    open("k45f.msrc", "w").write("\n".join(kh.L) + "\n")
