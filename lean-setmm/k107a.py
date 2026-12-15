#!/usr/bin/env python3
"""v3 (k107, first part): kreachp, k79o's ` kreach ` with ` kxtrlp ` (the bases
agreeing past the lifts instead of closed field domains): the valuation of the right side
of a rule at the auxiliary model, the induction hypotheses' values ` H `
consed onto the fields of ` K ` rebased onto the minor premise's base ` Q ` ,
is reached through the minor premise's telescope ` E ` : the fields by
` kxtrlp ` (from ` K ` 's fields reached through the rule's field telescope
` T ` ), the induction hypotheses by ` kxtseq ` (each value in the minor
premise's induction hypothesis domain, the motive at position ` ( P ` r ) `
of the base applied to the field's value, ` kyspos ` , ` krbsh ` ), then
` kxtjoin ` .  This is ` krhstr ` 's ` REACH ` .  Writes k107a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from karith import Arith
from k13b import KPS, up, rw, eq_sub
from k13c import rsp_at, ral_intro
from k16a import DM, BD
from k24a import KXT
from k63a import D1, D2, D3
from k64b import RB
from k41h import Fs
from k78a import KXTSEQ_H, KXTSEQ_C, STEP
from k106z import KXTRL_H, KXTRL_C
from k78e import KYSPOS_H, KYSPOS_C
del kh.L[:]

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
MX = {"F": fJ, "Z": "K", "A": "T", "K": "Y", "C": "C", "L": "L"}
HX = tinst(KXTRL_H, MX)
Y2 = RB("K", fJ, "Q")
assert tinst(KXTRL_C, MX) == "%s e. %s" % (Y2, KXT("E", fJ, "s", "Q", "U"))
KIw = lambda e, a: "( ( KI ` %s ) ` <. s , <. %s , U >. >. )" % (e, a)
FR = lambda r: "( %s +o %s )" % (fJ, r)
AR = lambda r: "( A +o %s )" % r
TT = lambda r: "( KSb ` <. %s , suc %s >. )" % (fJ, AR(r))
APPr = lambda a, r: "( ( %s ` ( %s +o ( P ` %s ) ) ) \" { ( %s ` ( KSb ` <. %s , suc %s >. ) ) } )" % (a, FR(r), r, a, FR(r), AR(r))
IHD = "A. r e. G A. a e. %s %s = %s" % (D2, KIw(DM("E", FR("r")), "a"), APPr("a", "r"))
IHTb = lambda r: "( H ` %s ) e. ( ( ( Q ` ( P ` %s ) ) \" { ( K ` %s ) } ) i^i LW )" % (r, r, TT(r))
IHT_ = "A. r e. G %s" % IHTb("r")
POM = "A. r e. G ( P ` r ) e. _om"
KREACH_H = (HX, (("G e. _om", "A e. _om", "( A +o G ) = %s" % fJ), (KPS("E", FR("G")), POM, IHD), IHT_))
YSq = lambda r: "( seqom ( %s , %s ) ` %s )" % (STEP, Y2, r)
KREACH_C = "%s e. %s" % (YSq("G"), KXT("E", FR("G"), "s", "Q", "U"))


def gen_kreachp():
    p = P("kreachp", "The valuation of a rule's right side at the auxiliary model, the induction hypotheses' values consed onto the fields rebased onto the minor premise's base, is reached through the minor premise's telescope.")
    c = Ctx(p, KREACH_H)
    g = c.get
    sS, uD, qD, fO, eK, kpF = g("s e. %s" % D1), g("U e. %s" % D3), g("Q e. %s" % D2), g(om(fJ)), g("E e. KEx"), g(KPS("E", fJ))
    gO, aO, agF, kpG, pom, ihd, iht = g("G e. _om"), g("A e. _om"), g("( A +o G ) = %s" % fJ), g(KPS("E", FR("G"))), g(POM), g(IHD), g(IHT_)
    y2X = kasm.apply(p, c, "kxtrlp", HX, tinst(KXTRL_C, MX), {})
    # K is a valuation
    CTX = "( s e. %s /\\ R e. %s /\\ U e. %s )" % (D1, D2, D3)
    EK3 = "( T e. KEx /\\ %s e. _om /\\ %s )" % (fJ, KPS("T", fJ))
    XK = KXT("T", fJ, "s", "R", "U")
    SHR = "( K e. %s /\\ A. v e. _om ( K ` ( %s +o v ) ) = ( R ` v ) )" % (D2, fJ)
    shr = c.st("syl21anc", [c.st("3jca", [sS, g("R e. %s" % D2), uD], CTX), c.st("3jca", [g("T e. KEx"), fO, g(KPS("T", fJ))], EK3), g("K e. %s" % XK),
                            p.st("kxtshr", [], "( ( ( %s /\\ %s ) /\\ K e. %s ) -> %s )" % (CTX, EK3, XK, SHR))], SHR)
    kD = c.st("simpld", [shr], "K e. %s" % D2)
    KB = "( %s e. %s /\\ A. w e. _om ( %s ` ( %s +o w ) ) = ( Q ` w ) /\\ A. x e. %s ( %s ` x ) = ( K ` x ) )" % (Y2, D2, Y2, fJ, fJ, Y2)
    kb = c.st("syl3anc", [kD, qD, fO, p.st("krbsh", [], "( ( K e. %s /\\ Q e. %s /\\ %s e. _om ) -> %s )" % (D2, D2, fJ, KB))], KB)
    y2D = c.st("simp1d", [kb], "%s e. %s" % (Y2, D2))
    Y2S = "A. w e. _om ( %s ` ( %s +o w ) ) = ( Q ` w )" % (Y2, fJ)
    Y2K = "A. x e. %s ( %s ` x ) = ( K ` x )" % (fJ, Y2)
    y2s, y2k = c.st("simp2d", [kb], Y2S), c.st("simp3d", [kb], Y2K)
    # the induction hypotheses' values lie in LW
    hlw = ral_intro(p, c, "r", "i1", "G", lambda r: "( H ` %s ) e. LW" % r,
                    lambda c1: c1.st("elin2d", [rsp_at(p, c1, "r", "i1", "G", IHTb, up(p, iht, IHT_, [c.H, c1.H]), c1.get("i1 e. G"))], "( H ` i1 ) e. LW"))
    HLG = "A. r e. G ( H ` r ) e. LW"
    bE = c.st("syl3anc", [eK, fO, kpF, p.st("kbdex", [], "( ( E e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (fJ, KPS("E", fJ), BD("E", fJ)))], "%s e. KEx" % BD("E", fJ))
    kpB = c.st("syl2anc", [c.st("jca", [eK, kpG], "( E e. KEx /\\ %s )" % KPS("E", FR("G"))), c.st("jca", [fO, gO], "( %s e. _om /\\ G e. _om )" % fJ),
                           p.st("kpsbd", [], "( ( ( E e. KEx /\\ %s ) /\\ ( %s e. _om /\\ G e. _om ) ) -> %s )" % (KPS("E", FR("G")), fJ, KPS(BD("E", fJ), "G")))], KPS(BD("E", fJ), "G"))
    # each value lies in its binder's domain at the valuation built so far
    HVb = lambda r: "( H ` %s ) e. ( %s i^i LW )" % (r, KIw(DM(BD("E", fJ), r), YSq(r)))

    def phv(c2):
        ch = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch)
        hG = c2.get("h0 e. G")
        gO2 = c2.get("G e. _om")
        hO = c2.st("syl2anc", [hG, gO2, p.st("elnn", [], "( ( h0 e. G /\\ G e. _om ) -> h0 e. _om )")], "h0 e. _om")
        hsub = c2.st("syl2anc", [c2.st("syl", [gO2, p.st("nnord", [], "( G e. _om -> Ord G )")], "Ord G"), hG, p.st("ordelss", [], "( ( Ord G /\\ h0 e. G ) -> h0 C_ G )")], "h0 C_ G")
        hl = c2.st("mpd", [L2(hlw, HLG), c2.st("syl", [hsub, p.st("ssralv", [], "( h0 C_ G -> ( %s -> A. r e. h0 ( H ` r ) e. LW ) )" % HLG)], "( %s -> A. r e. h0 ( H ` r ) e. LW )" % HLG)], "A. r e. h0 ( H ` r ) e. LW")
        my = {"Y": Y2, "R": "h0"}
        ky = kasm.apply(p, c2, "kyspos", tinst(KYSPOS_H, my), tinst(KYSPOS_C, my), {"%s e. %s" % (Y2, D2): L2(y2D, "%s e. %s" % (Y2, D2)), "h0 e. _om": hO, "A. r e. h0 ( H ` r ) e. LW": hl})
        YH = YSq("h0")
        ysD = c2.st("simp1d", [ky], "%s e. %s" % (YH, D2))
        YSS = "A. w e. _om ( %s ` ( h0 +o w ) ) = ( %s ` w )" % (YH, Y2)
        yss = c2.st("simp2d", [ky], YSS)
        # the binder's domain
        bc = c2.st("syl2anc", [c2.st("jca", [L2(eK, "E e. KEx"), L2(kpF, KPS("E", fJ))], "( E e. KEx /\\ %s )" % KPS("E", fJ)), c2.st("jca", [L2(fO, om(fJ)), hO], "( %s e. _om /\\ h0 e. _om )" % fJ),
                               p.st("kbdcmp", [], "( ( ( E e. KEx /\\ %s ) /\\ ( %s e. _om /\\ h0 e. _om ) ) -> ( ( KBd ` %s ) ` h0 ) = %s )" % (KPS("E", fJ), fJ, BD("E", fJ), BD("E", FR("h0"))))],
                   "( ( KBd ` %s ) ` h0 ) = %s" % (BD("E", fJ), BD("E", FR("h0"))))
        dm = c2.st("fveq2d", [c2.st("fveq2d", [bc], "( 2nd ` ( ( KBd ` %s ) ` h0 ) ) = ( 2nd ` %s )" % (BD("E", fJ), BD("E", FR("h0"))))], "%s = %s" % (DM(BD("E", fJ), "h0"), DM("E", FR("h0"))))
        k1, K1 = eq_sub(p, c2, dm, DM(BD("E", fJ), "h0"), DM("E", FR("h0")), KIw(DM(BD("E", fJ), "h0"), YH))
        id1 = rsp_at(p, c2, "r", "h0", "G", lambda r: "A. a e. %s %s = %s" % (D2, KIw(DM("E", FR(r)), "a"), APPr("a", r)), L2(ihd, IHD), hG)
        id2 = rsp_at(p, c2, "a", YH, D2, lambda a: "%s = %s" % (KIw(DM("E", FR("h0")), a), APPr(a, "h0")), id1, ysD)
        # the motive's position
        P0 = "( P ` h0 )"
        p0O = rsp_at(p, c2, "r", "h0", "G", lambda r: "( P ` %s ) e. _om" % r, L2(pom, POM), hG)
        A1 = Arith(p, c2, {fJ: L2(fO, om(fJ)), "h0": hO, P0: p0O})
        FP = "( %s +o %s )" % (fJ, P0)
        a1 = A1.eq("( %s +o %s )" % (FR("h0"), P0), "( h0 +o %s )" % FP)
        m1 = c2.st("fveq2d", [a1], "( %s ` ( %s +o %s ) ) = ( %s ` ( h0 +o %s ) )" % (YH, FR("h0"), P0, YH, FP))
        m2 = rsp_at(p, c2, "w", FP, "_om", lambda w: "( %s ` ( h0 +o %s ) ) = ( %s ` %s )" % (YH, w, Y2, w), yss, A1.mem(FP))
        m3 = rsp_at(p, c2, "w", P0, "_om", lambda w: "( %s ` ( %s +o %s ) ) = ( Q ` %s )" % (Y2, fJ, w, w), L2(y2s, Y2S), p0O)
        mot = c2.st("3eqtrd", [m1, m2, m3], "( %s ` ( %s +o %s ) ) = ( Q ` %s )" % (YH, FR("h0"), P0, P0))
        # the field's value
        ahG = c2.st("mpbid", [hG, c2.st("syl3anc", [hO, gO2, c2.get("A e. _om"), p.st("nnaord", [], "( ( h0 e. _om /\\ G e. _om /\\ A e. _om ) -> ( h0 e. G <-> %s e. ( A +o G ) ) )" % AR("h0"))],
                                         "( h0 e. G <-> %s e. ( A +o G ) )" % AR("h0"))], "%s e. ( A +o G )" % AR("h0"))
        ahF = c2.st("eleqtrd", [ahG, c2.get("( A +o G ) = %s" % fJ)], "%s e. %s" % (AR("h0"), fJ))
        T0_ = TT("h0")
        tr = c2.st("syl2anc", [L2(fO, om(fJ)), ahF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s ) )" % (fJ, AR("h0"), fJ, T0_, fJ, fJ, T0_, AR("h0")))],
                   "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = %s )" % (T0_, fJ, fJ, T0_, AR("h0")))
        tF = c2.st("simpld", [tr], "%s e. %s" % (T0_, fJ))
        tO = c2.st("syl2anc", [tF, L2(fO, om(fJ)), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (T0_, fJ, fJ, T0_))], om(T0_))
        inv = c2.st("syl2anc", [L2(fO, om(fJ)), ahF, p.st("ksbinvg", [], "( ( %s e. _om /\\ %s e. %s ) -> ( suc %s +o %s ) = %s )" % (fJ, AR("h0"), fJ, AR("h0"), T0_, fJ))], "( suc %s +o %s ) = %s" % (AR("h0"), T0_, fJ))
        A2 = Arith(p, c2, {"A": c2.get("A e. _om"), "h0": hO, T0_: tO})
        SB = "( suc %s +o ( h0 +o %s ) )" % (AR("h0"), T0_)
        n1 = c2.st("oveq1d", [c2.st("eqcomd", [inv], "%s = ( suc %s +o %s )" % (fJ, AR("h0"), T0_))], "%s = ( ( suc %s +o %s ) +o h0 )" % (FR("h0"), AR("h0"), T0_))
        n2 = c2.st("eqtrd", [n1, A2.eq("( ( suc %s +o %s ) +o h0 )" % (AR("h0"), T0_), SB)], "%s = %s" % (FR("h0"), SB))
        KSF = "( KSb ` <. %s , suc %s >. )" % (FR("h0"), AR("h0"))
        q1, Q1 = eq_sub(p, c2, n2, FR("h0"), SB, KSF)
        q2 = c2.st("syl2anc", [A2.mem("suc %s" % AR("h0")), A2.mem("( h0 +o %s )" % T0_), p.st("ksbadd", [], "( ( suc %s e. _om /\\ ( h0 +o %s ) e. _om ) -> %s = ( h0 +o %s ) )" % (AR("h0"), T0_, Q1, T0_))],
                   "%s = ( h0 +o %s )" % (Q1, T0_))
        kse = c2.st("eqtrd", [q1, q2], "%s = ( h0 +o %s )" % (KSF, T0_))
        f1 = c2.st("fveq2d", [kse], "( %s ` %s ) = ( %s ` ( h0 +o %s ) )" % (YH, KSF, YH, T0_))
        f2 = rsp_at(p, c2, "w", T0_, "_om", lambda w: "( %s ` ( h0 +o %s ) ) = ( %s ` %s )" % (YH, w, Y2, w), yss, tO)
        f3 = rsp_at(p, c2, "x", T0_, fJ, lambda x: "( %s ` %s ) = ( K ` %s )" % (Y2, x, x), L2(y2k, Y2K), tF)
        fld = c2.st("3eqtrd", [f1, f2, f3], "( %s ` %s ) = ( K ` %s )" % (YH, KSF, T0_))
        ap = c2.st("imaeq12d", [mot, c2.st("sneqd", [fld], "{ ( %s ` %s ) } = { ( K ` %s ) }" % (YH, KSF, T0_))], "%s = ( ( Q ` %s ) \" { ( K ` %s ) } )" % (APPr(YH, "h0"), P0, T0_))
        dom = c2.st("3eqtrd", [k1, id2, ap], "%s = ( ( Q ` %s ) \" { ( K ` %s ) } )" % (KIw(DM(BD("E", fJ), "h0"), YH), P0, T0_))
        ih = rsp_at(p, c2, "r", "h0", "G", IHTb, L2(iht, IHT_), hG)
        return c2.st("eleqtrrd", [ih, c2.st("ineq1d", [dom], "( %s i^i LW ) = ( ( ( Q ` %s ) \" { ( K ` %s ) } ) i^i LW )" % (KIw(DM(BD("E", fJ), "h0"), YH), P0, T0_))], HVb("h0"))
    HV = "A. r e. G %s" % HVb("r")
    hv = ral_intro(p, c, "r", "h0", "G", HVb, phv)
    ms = {"S": "s", "Q": Y2, "T": "U", "E": BD("E", fJ), "N": "G"}
    HS, CS = tinst(KXTSEQ_H, ms), tinst(KXTSEQ_C, ms)
    assert HS[1] == HV, (HS[1][:300], HV[:300])
    assert CS == "%s e. %s" % (YSq("G"), KXT(BD("E", fJ), "G", "s", Y2, "U"))
    xs = kasm.apply(p, c, "kxtseq", HS, CS, {"%s e. %s" % (Y2, D2): y2D, "%s e. KEx" % BD("E", fJ): bE, KPS(BD("E", fJ), "G"): kpB, HV: hv})
    JH = "( ( ( s e. %s /\\ Q e. %s /\\ U e. %s ) /\\ ( E e. KEx /\\ %s /\\ ( %s e. _om /\\ G e. _om ) ) ) /\\ ( %s e. %s /\\ %s e. %s ) )" % (
        D1, D2, D3, KPS("E", fJ), fJ, Y2, KXT("E", fJ, "s", "Q", "U"), YSq("G"), KXT(BD("E", fJ), "G", "s", Y2, "U"))
    jh = c.st("jca", [c.st("jca", [c.st("3jca", [sS, qD, uD], "( s e. %s /\\ Q e. %s /\\ U e. %s )" % (D1, D2, D3)),
                                   c.st("3jca", [eK, kpF, c.st("jca", [fO, gO], "( %s e. _om /\\ G e. _om )" % fJ)], "( E e. KEx /\\ %s /\\ ( %s e. _om /\\ G e. _om ) )" % (KPS("E", fJ), fJ))],
                       "( ( s e. %s /\\ Q e. %s /\\ U e. %s ) /\\ ( E e. KEx /\\ %s /\\ ( %s e. _om /\\ G e. _om ) ) )" % (D1, D2, D3, KPS("E", fJ), fJ)),
                  c.st("jca", [y2X, xs], "( %s e. %s /\\ %s e. %s )" % (Y2, KXT("E", fJ, "s", "Q", "U"), YSq("G"), KXT(BD("E", fJ), "G", "s", Y2, "U")))], JH)
    c.st("syl", [jh, p.st("kxtjoin", [], "( %s -> %s )" % (JH, KREACH_C))], KREACH_C)
    p.done()


if __name__ == "__main__":
    gen_kreachp()
    open("k107a.msrc", "w").write("\n".join(kh.L) + "\n")
