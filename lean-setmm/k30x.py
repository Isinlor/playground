#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), twenty-fourth
part: rule ` J ` at the tail ` R0 ` .  ` kiotex ` : the right side's
induction hypothesis of a recursive field is an expression ( ` kiocod ` 's
construction, ` kplex ` ); ` kxrex ` : the right side's body is an
expression (induction along the fields, ` kxrsuc ` , ` kiotst ` ,
` knrrp ` ); ` ktelg0 ` : the rule telescope ending in ` Y ` is the one
ending in ` <. (/) , (/) >. ` with its body replaced; ` kiotr ` : both
sides of rule ` J ` of the recursor named ` R ` have the same value at
` R0 ` , in the value of the rule's type ( k17d's ` kiota ` with ` kiov ` ).
Writes k30x.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, trep, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD
from k16b import Pp, Qq, Mm, NN, As, Cs, Fs
from k16c import XTl, KIl
import k16d
import k17a
import k17d
import k18a
import k24b
import k27h
import k28d
import k28k
import k28o
import k30b
import k30i
import k30k
import k30o
import k30q
import k30t
import k30u
from k30t import SG, fJ, FAG0, TYJ, HSRC, rule_basics
from karith import Arith

grp = k30o.grp
_uniq = k30q._uniq
conj_split = k30o.conj_split
SPKp = k28d.SPKp
KIOT_L = _uniq(FAG0 + [TYJ, HSRC, SPKp])
KIOT_H = grp(KIOT_L)
TOKT = set(tstr(KIOT_H).split())
RPJ = k28k.RPJ
KIOTX_L = KIOT_L + ["K e. %s" % fJ, "K e. %s" % RPJ]
KIOTX_H = grp(KIOTX_L)
IHTK = k30i.IHT("K")
KIOTEX_C = "%s e. KEx" % IHTK


def pick(tok, n=1):
    import string
    cands = [x for x in list(string.ascii_lowercase) + [x + "'" for x in string.ascii_lowercase] if x not in tok]
    return cands[:n]


def basics2(p, c):
    """k30q's basics in the context KIOTX_L"""
    from k24b import G3, G3R, DM as DM3, NY as NY3
    from k24n import SPKb
    g = c.get
    f = rule_basics(p, c)
    b = {}
    b["sS"], b["sT"], b["sU"], b["sD"] = f["sS"], f["sT"], f["sU"], f["sD"]
    b["sP"], b["sQ"], b["sM"], b["jM"] = f["sP"], f["sQ"], f["sM"], f["jM"]
    b["sW"], b["kF"], b["kR"], b["sR"] = f["r0"], g("K e. %s" % fJ), g("K e. %s" % RPJ), g("R e. _om")
    b["cK"], b["kpc"] = f["cK"], f["kpc"]
    b["sJ"] = k16d.elnn_l(p, c, "J", b["jM"], Mm, b["sM"])
    fv = pick(set(tstr(c.t).split()))[0]
    g3 = k30u.g3_from_gc2(p, c, f["gc"], fv)
    b["fO"], b["bK"], b["kpb"] = k24b.g3_at(p, c, "J", b["jM"], g3)
    b["sF"] = b["fO"]
    b["sK"] = k16d.elnn_l(p, c, "K", b["kF"], fJ, b["sF"])
    DMK, NE = k30o.DMK, k30o.NE
    G3Rb = lambda o, k: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, k), NY3(DM3("D", o, k)), KPS(DM3("D", o, k), NY3(DM3("D", o, k)), "j"))
    gJ = rsp_at(p, c, "o", "J", Mm, lambda o: "A. k e. %s %s" % (k28k.RP("D", o), G3Rb(o, "k")), g(G3R), b["jM"])
    gK = rsp_at(p, c, "k", "K", RPJ, lambda k: G3Rb("J", k), gJ, b["kR"])
    b["dK"], b["nO"] = c.st("simp1d", [gK], "%s e. KEx" % DMK), c.st("simp2d", [gK], "%s e. _om" % NE)
    kpd = c.st("simp3d", [gK], KPS(DMK, NE, "j"))
    b["kpD"] = c.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMK, DMK))],
                                         "( %s <-> %s )" % (KPS(DMK, NE, "j"), KPS(DMK, NE)))], KPS(DMK, NE))
    b["spk"] = rsp_at(p, c, "k", "K", RPJ, lambda k: SPKb(k), g(SPKp), b["kR"])
    SBK = k30o.SBK
    ksb = c.st("syl2anc", [b["sF"], b["kF"], p.st("ksbkg", [], "( ( %s e. _om /\\ K e. %s ) -> ( %s e. _om /\\ ( K +o %s ) = %s ) )" % (fJ, fJ, SBK, SBK, fJ))],
               "( %s e. _om /\\ ( K +o %s ) = %s )" % (SBK, SBK, fJ))
    b["sB"], b["kbf"] = c.st("simpld", [ksb], "%s e. _om" % SBK), c.st("simprd", [ksb], "( K +o %s ) = %s" % (SBK, fJ))
    from k16b import USp, KLO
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


def _src_kiotex():
    src = inspect.getsource(k30q.gen_kiocod)
    src = src.replace("def gen_kiocod():", "def gen_kiotex():", 1)
    a = src[src.index('    p = P("kiocod",'):src.index("\n    c = Ctx(p, KIOIH_H)")]
    src = src.replace(a, '    p = P("kiotex", "The right side\'s induction hypothesis of a recursive field of rule ` J ` is an expression.")', 1)
    src = src.replace("    c = Ctx(p, KIOIH_H)", "    c = Ctx(p, KIOTX_H)", 1)
    src = src.replace("    b = basics(p, c)", "    b = basics2(p, c)", 1)
    old = '    cK, kpc = g("%s e. KEx" % CJ), g(KPS(CJ, PF))'
    assert old in src
    src = src.replace(old, '    cK, kpc = b["cK"], b["kpc"]', 1)
    assert src.count('"R": "W"') == 1
    src = src.replace('"R": "W"', '"R": R0', 1)
    old = '"( s e. %s /\\\\ W e. %s /\\\\ U e. %s )" % (D1, D2, D3)'
    assert src.count(old) == 1, old
    src = src.replace(old, '"( s e. %s /\\\\ %s e. %s /\\\\ U e. %s )" % (D1, R0, D2, D3)', 1)
    n = src.count("<. s , <. W , U >. >.")
    assert n >= 2, n
    src = src.replace("<. s , <. W , U >. >.", "<. s , <. ( _om X. { (/) } ) , U >. >.")
    old_k = 'kag = kasm.apply(p, c, "kiagll", tinst(KIAGLL_H, mA), KAC, {'
    assert src.count(old_k) == 1
    src = src.replace(old_k, old_k + '"%s e. %s" % (R0, D2): b["sW"], ', 1)
    i = src.index('    c.st("3jca", [c.st("3jca", [bkK, kpB, codK]')
    src = src[:i] + '''    pl = c.st("syl3anc", [rcK, b["nO"], kpR, p.st("kplex", [], KPLEX(RCq, NE))], "%s e. KEx" % KPLq)
    c.st("eqeltrd", [tq, pl], KIOTEX_C)
    p.done()
'''
    return src


def gen_kiotex():
    ns = dict(vars(k30q))
    ns.update(P=P, KIOTX_H=KIOTX_H, basics2=basics2, R0=R0, KPLEX=k18a.KPLEX, KIOTEX_C=KIOTEX_C)
    exec(_src_kiotex(), ns)
    ns["gen_kiotex"]()


# ------------------------------------------------------------------ kxrex : the right side's body is an expression
XS = k30i.XS
TR = k30i.TR
APP = k30i.APP
X0R = k30i.X0R
SEQR = k30i.SEQR
MINt, FK = k30i.MINt, k30i.FK
XRr = k30b.XRr
assert XS(fJ) == XRr
KXREX_C = "%s e. KEx" % XRr


def gen_kxrex():
    p = P("kxrex", "The right side's body of rule ` J ` of the recursor with induction hypotheses is an expression.")
    tv = pick(TOKT | set(k30i.IHTe.split()) | set(k30i.TRe.split()) | set(XRr.split()) | {"a", "m", "e"})[0]
    IB = lambda t: "( -. %s -> %s e. KEx )" % (TR(t), k30i.IHT(t))
    IQ = lambda m: "A. %s e. %s %s" % (tv, m, IB(tv))
    CT_t = ("%s e. _om" % fJ, "%s e. KEx" % MINt)
    CT = tstr(CT_t)
    PX = lambda m: "( ( %s /\\ %s ) -> %s e. KEx )" % (CT, IQ(m), XS(m))
    for v_ in ("m", "a"):
        assert v_ not in set(PX("(/)").split()), v_
    fcong = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PX("m"), PX(v))) for v in ("(/)", "a", "suc a", fJ)]
    # base
    c0 = Ctx(p, (CT_t, IQ("(/)")))
    xs0 = c0.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % X0R), p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQR, SEQR))], "( %s e. _V -> %s = %s )" % (X0R, XS("(/)"), X0R))],
                              "%s = %s" % (XS("(/)"), X0R))], "%s = %s" % (XS("(/)"), X0R))
    z0 = c0.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    assert X0R == "( ( KBa ` <. %s , %s >. ) ` (/) )" % (MINt, fJ)
    x0K = c0.st("syl3anc", [c0.get("%s e. KEx" % MINt), c0.get("%s e. _om" % fJ), z0, p.st("kbaex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (MINt, fJ, X0R))], "%s e. KEx" % X0R)
    base = c0.st("eqeltrd", [xs0, x0K], "%s e. KEx" % XS("(/)"))
    # step
    c = Ctx(p, (("a e. _om", PX("a")), (CT_t, IQ("suc a"))))
    g = c.get
    sa, pa = g("a e. _om"), g(PX("a"))
    iq1 = g(IQ("suc a"))
    ssn = p.st("sssucid", [], "a C_ suc a")
    im = p.st("ax-mp", [ssn, p.st("ssralv", [], "( a C_ suc a -> ( %s -> %s ) )" % (IQ("suc a"), IQ("a")))], "( %s -> %s )" % (IQ("suc a"), IQ("a")))
    iqa = c.st("mpd", [iq1, c.st("a1i", [im], "( %s -> %s )" % (IQ("suc a"), IQ("a")))], IQ("a"))
    ct = c.st("jca", [g("%s e. _om" % fJ), g("%s e. KEx" % MINt)], CT)
    xa = c.st("mpd", [c.st("jca", [ct, iqa], "( %s /\\ %s )" % (CT, IQ("a"))), pa], "%s e. KEx" % XS("a"))
    Tx = "if ( %s , %s , %s )" % (TR("a"), XS("a"), APP(XS("a"), "a"))
    xsu = c.st("syl", [sa, p.st("kxrsuc", [], "( a e. _om -> %s = %s )" % (XS("suc a"), Tx))], "%s = %s" % (XS("suc a"), Tx))
    asn = c.st("syl", [sa, p.st("sucidg", [], "( a e. _om -> a e. suc a )")], "a e. suc a")
    iba = rsp_at(p, c, tv, "a", "suc a", IB, iq1, asn)
    ca = Ctx(p, (c.t, TR("a")))
    la = up(p, xa, "%s e. KEx" % XS("a"), [c.H, ca.H])
    cb = Ctx(p, (c.t, "-. %s" % TR("a")))
    chb = [c.H, cb.H]
    ihK = cb.st("mpd", [cb.get("-. %s" % TR("a")), up(p, iba, IB("a"), chb)], "%s e. KEx" % k30i.IHT("a"))
    AP = APP(XS("a"), "a")
    a_, b_ = XS("a"), k30i.IHT("a")
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)
    assert AP == "<. 3o , <. %s , %s >. >." % (a_, b_)
    lb = cb.st("simp1d", [cb.st("syl2anc", [up(p, xa, "%s e. KEx" % a_, chb), ihK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (a_, b_, BIN))], BIN)], "%s e. KEx" % AP)
    ifl = p.st("ifclda", [la, lb], "( %s -> %s e. KEx )" % (c.H, Tx))
    xs = c.st("eqeltrd", [xsu, ifl], "%s e. KEx" % XS("suc a"))
    s1 = p.st("ex", [xs], "( ( a e. _om /\\ %s ) -> %s )" % (PX("a"), PX("suc a")))
    stp = p.st("ex", [s1], "( a e. _om -> ( %s -> %s ) )" % (PX("a"), PX("suc a")))
    fin = p.st("finds", fcong + [base, stp], "( %s e. _om -> %s )" % (fJ, PX(fJ)))
    # at fJ
    cf = Ctx(p, KIOT_H)
    f = rule_basics(p, cf)
    jM, sM = f["jM"], f["sM"]
    jo = cf.st("syl2anc", [jM, sM, p.st("elnn", [], "( ( J e. %s /\\ %s e. _om ) -> J e. _om )" % (Mm, Mm))], "J e. _om")
    KSJ = "( KSb ` <. %s , suc J >. )" % Mm
    KR = "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = J )" % (KSJ, Mm, Mm, KSJ)
    kr_ = cf.st("syl2anc", [sM, jM, p.st("ksbreg", [], "( ( %s e. _om /\\ J e. %s ) -> %s )" % (Mm, Mm, KR))], KR)
    kO = cf.st("syl2anc", [cf.st("simpld", [kr_], "%s e. %s" % (KSJ, Mm)), sM, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KSJ, Mm, Mm, KSJ))], "%s e. _om" % KSJ)
    A = Arith(p, cf, {fJ: f["fO"], KSJ: kO})
    assert FK == "( %s +o %s )" % (fJ, KSJ)
    miK = cf.st("syl", [A.mem(FK), p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (FK, MINt))], "%s e. KEx" % MINt)
    nmq = kasm.apply(p, cf, "kiotst", k30k.KIOTST_H, k30k.KIOTST_C, {"J e. _om": jo, "%s e. KEx" % Cs("J"): f["cK"], KPS(Cs("J"), k17a.NJc): f["kpc"], "%s e. _om" % fJ: f["fO"]})
    fv = pick(set(tstr(cf.t).split()) | {tv})[0]

    def piq(c2):
        ch = [cf.H, c2.H]
        L = lambda lab_, st: up(p, lab_, st, ch)
        tF = c2.get("%s e. %s" % (fv, fJ))
        NOR = k27h.NOREC("J", fv)
        c3 = Ctx(p, (c2.t, "-. %s" % TR(fv)))
        ch3 = ch + [c3.H]
        L3 = lambda lab_, st: up(p, lab_, st, ch3)
        nm = rsp_at(p, c3, "t", fv, fJ, lambda t: "( %s <-> %s )" % (TR(t), k27h.NOREC("J", t)), L3(nmq, k30k.KIOTST_C), up(p, tF, "%s e. %s" % (fv, fJ), [c2.H, c3.H]))
        nn_ = c3.st("mtbid", [c3.get("-. %s" % TR(fv)), nm], "-. %s" % NOR)
        b3 = {"J e. _om": L3(jo, "J e. _om"), "%s e. KEx" % Cs("J"): L3(f["cK"], "%s e. KEx" % Cs("J")), KPS(Cs("J"), k17a.NJc): L3(f["kpc"], KPS(Cs("J"), k17a.NJc)), "%s e. _om" % fJ: L3(f["fO"], "%s e. _om" % fJ),
              "%s e. %s" % (fv, fJ): up(p, tF, "%s e. %s" % (fv, fJ), [c2.H, c3.H])}
        kr = kasm.apply(p, c3, "knrrp", tinst(k28k.KNRRP_H, {"K": fv}), tsub(k28k.KNRRP_C, {"K": fv}), b3)
        tR = c3.st("mpd", [nn_, kr], "%s e. %s" % (fv, RPJ))
        b3["%s e. %s" % (fv, RPJ)] = tR
        r = kasm.apply(p, c3, "kiotex", tinst(KIOTX_H, {"K": fv}), tsub(KIOTEX_C, {"K": fv}), b3)
        return p.st("ex", [r], "( %s -> %s )" % (c2.H, IB(fv)))
    iq = ral_intro(p, cf, tv, fv, fJ, IB, piq)
    ctf = cf.st("jca", [f["fO"], miK], CT)
    cf.st("mpd", [cf.st("jca", [ctf, iq], "( %s /\\ %s )" % (CT, IQ(fJ))), cf.st("syl", [f["fO"], fin], PX(fJ))], KXREX_C)
    p.done()


# ------------------------------------------------------------------ ktelg0
import k30f
import k27f
from k16a import RC
TELR, T0R, NL, SPM, X3, LFJ = k30b.TELR, k30f.T0R, k30f.NL, k30f.SPM, k30f.X3, k30f.LFJ
RTG2 = k28o.RTG2
KTELGb_H, TLOUTb = k30f.KTELGb_H, k30f.TLOUTb
KT0g = "%s = %s" % (TELR("Y"), RC(T0R, NL, "Y"))


def tel_at2(p, c, Y, Yl):
    """( H -> TLOUTb[Y] ) in a context containing the leaves of KTELGb_H"""
    KH = tinst(KTELGb_H, {"Y": Y})
    TL = tinst(TLOUTb, {"Y": Y})
    lab = kasm.apply(p, c, "ktelg", KH, TL, {"%s e. KEx" % Y: Yl})
    T1, T2, T3 = [tinst(k30f.TB(x), {"Y": Y}) for x in (k30b.TL1g, k30b.TL2g, k30b.TL3g)]
    t1, t2, t3 = c.st("simp1d", [lab], T1), c.st("simp2d", [lab], T2), c.st("simp3d", [lab], T3)
    return dict(teq=c.st("simp1d", [t1], "%s = %s" % (TELR(Y), RC(RTG2, SPM, X3(Y)))), x3K=c.st("simp2d", [t1], "%s e. KEx" % X3(Y)), kpX3=c.st("simp3d", [t1], KPS(X3(Y), fJ)),
                tK=c.st("simp1d", [t2], "%s e. KEx" % TELR(Y)), tkp=c.st("simp2d", [t2], KPS(TELR(Y), NL)), tbd=c.st("simp3d", [t2], "%s = %s" % (BD(TELR(Y), NL), Y)),
                tdm=c.st("simp1d", [t3], "A. k e. %s %s = %s" % (SPM, k16a_DM(TELR(Y), "k"), k16a_DM(RTG2, "k"))), tbs=c.st("simp2d", [t3], "%s = %s" % (BD(TELR(Y), SPM), X3(Y))),
                dmX3=c.st("simp3d", [t3], "A. k e. %s %s = %s" % (fJ, k16a_DM(X3(Y), "k"), k16a_DM(LFJ, "k"))))


def k16a_DM(e, k):
    from k16a import DM
    return DM(e, k)


def rtg_at(p, c):
    kr = kasm.apply(p, c, "krtgsh", k30f.HDGb, k30f.TB(k27f.KRTGSH_C), {})
    R1 = "( %s e. KEx /\\ %s )" % (RTG2, KPS(RTG2, k27f.NR))
    r1 = c.st("simp1d", [kr], R1)
    return dict(rtK=c.st("simpld", [r1], "%s e. KEx" % RTG2), kpRT=c.st("simprd", [r1], KPS(RTG2, k27f.NR)))


def gen_ktelg0():
    src = inspect.getsource(k17d.gen_ktel0)
    src = src.replace("def gen_ktel0():", "def gen_ktelg0():", 1)
    a = src[src.index('    p = P("ktel0",'):src.index("\n    c = Ctx(p, KTEL_H)")]
    src = src.replace(a, '    p = P("ktelg0", "The telescope of rule ` J ` of the recursor with induction hypotheses ending in ` Y ` is the one ending in ` <. (/) , (/) >. ` with its body after all the rule\'s binders replaced by ` Y ` .")', 1)
    ns = dict(vars(k17d))
    ns.update(P=P, KTEL_H=KTELGb_H, T0=T0R, TEL=TELR, RTp=RTG2, KT0=KT0g, tel_at=tel_at2, rtsh_at=rtg_at, kasm=kasm)
    exec(src, ns)
    ns["gen_ktelg0"]()


# ------------------------------------------------------------------ kiotr
import re
RLr, RHr, RYr = k30b.RLr, k30b.RHr, k30b.RYr
RL_ = "( ( R KRlr D ) ` J )"
RH_ = "( ( R KRhr D ) ` J )"
RY_ = "( D KRyr J )"
W0g = lambda e: KIl(e, R0, "s", "U")
KIOTR = "( %s = %s /\\ %s e. %s )" % (W0g(RL_), W0g(RH_), W0g(RL_), W0g(RY_))
import k30w
KIOVr = tinst(k30w.KIOV, {"W": "r'"})


def _src_kiotr():
    src = inspect.getsource(k17d.gen_kiota)
    src = src.replace("def gen_kiota():", "def gen_kiotr():", 1)
    a = src[src.index('    p = P("kiota",'):src.index("\n    c = Ctx(p, KIOTA_H)")]
    src = src.replace(a, '    p = P("kiotr", "Rule ` J ` of the recursor with induction hypotheses named ` R ` holds in the model at the tail ` R0 ` : the left side and the right side have the same value, which lies in the value of the rule\'s type.")', 1)
    src = src.replace("    c = Ctx(p, KIOTA_H)", "    c = Ctx(p, KIOT_H)", 1)
    src = re.sub(r"\bS\b", "s", src)
    i0 = src.index("    ks = ksb_om(p, c, jM, sM, jo)")
    i1 = src.index("\n", src.index("    assert KB(MINt, fJ, \"(/)\") == RBt"))
    src = src[:i0] + '    rbK = kasm.apply(p, c, "kxrex", KIOT_H, KXREX_C, {})' + src[i1:]
    old = """        KH = trep(tstr(KTEL_H), "Y", Y_)
        h = c.st("jca", [g(tstr(HD_t)), c.st("jca", [jM, Yl], "( J e. %s /\\\\ %s e. KEx )" % (Mm, Y_))], KH)
        tt["t0"] = c.st("syl", [h, p.st("ktel0", [], "( %s -> %s )" % (KH, trep(KT0, "Y", Y_)))], trep(KT0, "Y", Y_))"""
    assert old in src, "tl loop"
    src = src.replace(old, """        tt["t0"] = kasm.apply(p, c, "ktelg0", tinst(KTELGb_H, {"Y": Y_}), tsub(KT0g, {"Y": Y_}), {"%s e. KEx" % Y_: Yl})""", 1)
    old = """    kio = p.st("kiola", [], "( %s -> %s )" % (tstr(KIOG_H), KIOV))\n"""
    assert old in src, "kio"
    src = src.replace(old, "", 1)
    assert src.count("        assert c2.H == tstr(KIOG_H)\n") == 2
    src = src.replace("        assert c2.H == tstr(KIOG_H)\n", "        kv = kasm.apply(p, c2, \"kiov\", KIOV_H, KIOVr, {})\n")
    src = src.replace('v1 = c2.st("simpld", [kio], KV1)', 'v1 = c2.st("simpld", [kv], KV1)')
    src = src.replace('v1, v2 = c2.st("simpld", [kio], KV1), c2.st("simprd", [kio], KV2)', 'v1, v2 = c2.st("simpld", [kv], KV1), c2.st("simprd", [kv], KV2)')
    assert "kio]" not in src
    i0 = src.index("    lv = c.st(\"syl3anc\", [rV, sD, jo, p.st(\"krlval\"")
    i1 = src.index("    w = lambda lab, a_, b_:")
    src = src[:i0] + """    lv = c.st("syl3anc", [rV, sD, jo, p.st("krlrval", [], "( ( R e. _V /\\\\ D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RL_, RLt("R")))], "%s = %s" % (RL_, RLt("R")))
    hv = c.st("syl3anc", [rV, sD, jo, p.st("krhrval", [], "( ( R e. _V /\\\\ D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RH_, RHt))], "%s = %s" % (RH_, RHt))
    yv = c.st("syl2anc", [sD, jo, p.st("kryrval", [], "( ( D e. _V /\\\\ J e. _om ) -> %s = %s )" % (RY_, RYt))], "%s = %s" % (RY_, RYt))
""" + src[i1:]
    src = src.replace("KIOTA)", "KIOTR)")
    src = src.replace("V.ral2_inst(", "ral2_inst2(")
    old_f = '%s e. LW )" % (Y_, D1, ze, D2, D3, vv))], "%s e. LW" % vv))\n    fL, fR'
    assert src.count(old_f) == 1, "fd_e"
    src = src.replace(old_f, '%s e. LW )" % (Y_, D1, ze, D2, D3, vv))], "%s e. LW" % vv), nv=NVF)\n    fL, fR', 1)
    old_x = 'TL[YBt]["tkp"], t0["tkp"], dmY, R0, r0)'
    assert src.count(old_x) == 1
    src = src.replace(old_x, 'TL[YBt]["tkp"], t0["tkp"], dmY, R0, r0, s="s", sl=sS)')
    return src


def ral2_inst2(p, c, lem, N, Nl, ctx, ctxl, A1, A2, body, a, al, b, bl, hyps=()):
    """k16d's ral2_inst with bound variables absent from a and b"""
    toks = set(a.split()) | set(b.split()) | set(body("e", "r").split()) | set(ctx.split())
    ev, rv = pick(toks, 2)
    k = p.st(lem, list(hyps), "( %s e. _om -> ( %s -> A. %s e. %s A. %s e. %s %s ) )" % (N, ctx, ev, A1, rv, A2, body(ev, rv)))
    k1 = c.st("sylc", [Nl, ctxl, k], "A. %s e. %s A. %s e. %s %s" % (ev, A1, rv, A2, body(ev, rv)))
    return c.st("sylc", [c.st("jca", [al, bl], "( %s e. %s /\\ %s e. %s )" % (a, A1, b, A2)), k1,
                         p.st("rspc2v", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (ev, a, body(ev, rv), body(a, rv))), p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (rv, b, body(a, rv), body(a, b)))],
                              "( ( %s e. %s /\\ %s e. %s ) -> ( A. %s e. %s A. %s e. %s %s -> %s ) )" % (a, A1, b, A2, ev, A1, rv, A2, body(ev, rv), body(a, b)))], body(a, b))


def gen_kiotr():
    src = _src_kiotr()
    ns = dict(vars(k17d))
    ns.update(P=P, KIOT_H=KIOT_H, KXREX_C=KXREX_C, KTELGb_H=KTELGb_H, KT0g=KT0g, tinst=tinst, tsub=tsub, kasm=kasm, KIOV_H=k30t.KIOV_H, KIOVr=KIOVr,
              TEL=TELR, T0=T0R, RTp=RTG2, RBt=XRr, RLt=lambda r: RLr, RHt=RHr, RYt=RYr, RL_=RL_, RH_=RH_, RY_=RY_, W0=W0g,
              FB_=lambda Y: "( g e. %s |-> %s )" % (D2, KIl(Y, "g", "s", "U")), KIOTR=KIOTR, tel_at=tel_at2, KTEL_H=KTELGb_H, RV="r'", ral2_inst2=ral2_inst2, NVF=pick(TOKT | {"g", "r'"})[0])
    exec(src, ns)
    ns["gen_kiotr"]()


if __name__ == "__main__":
    gen_kiotex()
    gen_kxrex()
    gen_ktelg0()
    gen_kiotr()
    open("k30x.msrc", "w").write("\n".join(kh.L) + "\n")
