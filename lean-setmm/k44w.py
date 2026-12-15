#!/usr/bin/env python3
"""Step 4c, M5 (k44, twenty-third part): the right side of rule ` J ` of a
mutual block is an expression (k30x's ` kiotex ` , ` kxrex ` for a mutual
block).  ` kmiotex ` : the right side's induction hypothesis of a recursive
field ` K ` whose target former is ` E ` is an expression ( ` kmiocod ` 's
construction at the tail ` R0 ` , ` kplex ` ); ` kmxrex ` : the right side's
body is an expression (induction along the fields, ` kmxrsuc ` ,
` kmiotst ` , ` kmnrrp ` , with ` kmiotex ` at the target former of each
recursive field, whose facts come from ` ALLEp ` ).  The hypotheses of
` kmxrex ` , ` KIOT_H ` , are those of the rule at the owner of ` J ` without
a valuation, with the targets' membership ` TGF ` and ` ALLEp ` .
Writes k44w.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up
from k13c import ral_intro, rsp_at
from k15b import R0
from k41h import Pp, NF, Mm, Cs
import k41e
import k41h
import k40c
import k18a
import k42d
import k42h
import k42j
import k42k
import k44f
import k44i
import k44j
import k44m
import k44o
import k44r
import k44s
import k44v
from k44r import fJ, FAG0, TYJ, HSRC, rule_basics, OJ
from k44b import NJc
from k44v import ALLEp, PSIp, PSIpg, pick
from karith import Arith

grp = k44m.grp
_uniq = k44o._uniq
QE = k41e.Qq
RE = "( R ` E )"
TGK = k42h.TGk("K")
RPJ = k42j.RPJ
SPKp = k42d.SPKp
TGF = k42h.TGF
KIOTX_L = ["s e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3, "D e. _V", "%s e. _om" % Pp, "%s e. _om" % QE, "%s e. _om" % Mm, "%s e. _om" % NF, "J e. %s" % Mm,
           k40c.G3, k40c.G3R, SPKp, "%s e. _om" % RE, "%s e. KEx" % Cs("J"), KPS(Cs("J"), NJc), "K e. %s" % fJ, "K e. %s" % RPJ, "%s = E" % TGK]
KIOTX_H = grp(KIOTX_L)
KIOTEX_C = "%s e. KEx" % k44i.IHT("K")
assert k44o.Qq == QE and k44o.RE == RE and k44o.RPJ == RPJ and k44o.TGK == TGK


def _src_basics2():
    src = inspect.getsource(k44o.basics)
    R = [("def basics(p, c):", "def basics2(p, c):"),
         ('    b["sW"], b["kF"], b["kR"], b["sR"] = g("W e. %s" % D2), g("K e. %s" % fJ), g("K e. %s" % RPJ), g("%s e. _om" % RE)',
          '    b["sW"], b["kF"], b["kR"], b["sR"] = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), g("K e. %s" % fJ), g("K e. %s" % RPJ), g("%s e. _om" % RE)'),
         (', RRK: g("%s e. _om" % RRK)})', '})')]
    for old, new in R:
        assert src.count(old) == 1, old[:80]
        src = src.replace(old, new, 1)
    return src


def _src_kmiotex():
    src = inspect.getsource(k44o.gen_kmiocod)
    src = src.replace("def gen_kmiocod():", "def gen_kmiotex():", 1)
    a = src[src.index('    p = P("kmiocod",'):src.index("\n    c = Ctx(p, KIOIH_H)")]
    src = src.replace(a, '    p = P("kmiotex", "The right side\'s induction hypothesis of a recursive field of rule ` J ` of a mutual block is an expression.")', 1)
    R = [("    c = Ctx(p, KIOIH_H)", "    c = Ctx(p, KIOTX_H)", 1),
         ("    b = basics(p, c)", "    b = basics2(p, c)", 1),
         ('"R": "W"', '"R": R0', 1),
         ('"( s e. %s /\\\\ W e. %s /\\\\ U e. %s )" % (D1, D2, D3)', '"( s e. %s /\\\\ %s e. %s /\\\\ U e. %s )" % (D1, R0, D2, D3)', 1),
         ("<. s , <. W , U >. >.", "<. s , <. ( _om X. { (/) } ) , U >. >.", None)]
    for old, new, cnt in R:
        n = src.count(old)
        assert n > 0 and (cnt is None or n == cnt), (old[:80], n)
        src = src.replace(old, new)
    old_k = 'kag = kasm.apply(p, c, "kiagll", tinst(KIAGLL_H, mA), KAC, {'
    assert src.count(old_k) == 1
    src = src.replace(old_k, old_k + '"%s e. %s" % (R0, D2): b["sW"], ', 1)
    i = src.index('    c.st("3jca", [c.st("3jca", [bkK, kpB, codK]')
    src = src[:i] + '''    pl = c.st("syl3anc", [rcK, b["nO"], kpR, p.st("kplex", [], KPLEX(RCq, NE))], "%s e. KEx" % KPLq)
    c.st("eqeltrd", [tq, pl], KIOTEX_C)
    p.done()
'''
    return src


def gen_kmiotex():
    ns = dict(vars(k44o))
    ns.update(P=P, R0=R0, KPLEX=k18a.KPLEX, KIOTX_H=KIOTX_H, KIOTEX_C=KIOTEX_C)
    exec(_src_basics2(), ns)
    exec(_src_kmiotex(), ns)
    ns["gen_kmiotex"]()


# ------------------------------------------------------------------ kmxrex : the right side's body is an expression
KIOT_L = _uniq(FAG0 + [l for l in leaves(k44f.KIOZC_H) if l != k44f.RVX] + [TYJ, HSRC, SPKp, TGF, ALLEp])
KIOT_H = grp(KIOT_L)
TOKT = set(tstr(KIOT_H).split())
XS, TR, APP, X0R, SEQR, MINt, FK = k44i.XS, k44i.TR, k44i.APP, k44i.X0R, k44i.SEQR, k44i.MINt, k44i.FK
XRm = k44i.XRm
assert XS(fJ) == XRm
KXREX_C = "%s e. KEx" % XRm


def gen_kmxrex():
    p = P("kmxrex", "The right side's body of rule ` J ` of a mutual block is an expression.")
    tv = pick(TOKT | set(k44i.IHTe.split()) | set(k44i.TRe.split()) | set(XRm.split()) | {"a", "m", "e"})[0]
    IB = lambda t: "( -. %s -> %s e. KEx )" % (TR(t), k44i.IHT(t))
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
    xsu = c.st("syl", [sa, p.st("kmxrsuc", [], "( a e. _om -> %s = %s )" % (XS("suc a"), Tx))], "%s = %s" % (XS("suc a"), Tx))
    asn = c.st("syl", [sa, p.st("sucidg", [], "( a e. _om -> a e. suc a )")], "a e. suc a")
    iba = rsp_at(p, c, tv, "a", "suc a", IB, iq1, asn)
    ca = Ctx(p, (c.t, TR("a")))
    la = up(p, xa, "%s e. KEx" % XS("a"), [c.H, ca.H])
    cb = Ctx(p, (c.t, "-. %s" % TR("a")))
    chb = [c.H, cb.H]
    ihK = cb.st("mpd", [cb.get("-. %s" % TR("a")), up(p, iba, IB("a"), chb)], "%s e. KEx" % k44i.IHT("a"))
    AP = APP(XS("a"), "a")
    a_, b_ = XS("a"), k44i.IHT("a")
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
    gf = cf.get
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
    base = {"J e. _om": jo, "%s e. KEx" % Cs("J"): f["cK"], KPS(Cs("J"), NJc): f["kpc"], "%s e. _om" % fJ: f["fO"], "%s e. _om" % NF: f["sN"]}
    nmq = kasm.apply(p, cf, "kmiotst", k44j.KIOTST_H, k44j.KIOTST_C, base)
    g3v = pick(TOKT | {tv})[0]
    base[k40c.G3] = k44s.g3_from_gc2(p, cf, f["gc"], g3v)
    fv = pick(TOKT | {tv, g3v})[0]
    GV = "g'"
    assert GV not in TOKT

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
        # kmiotex at every former g' that is the field's target ( the per-former facts from ALLEp ) , then at the target itself
        TGl = k42h.TGk(fv)
        tgl = rsp_at(p, c3, "k", fv, RPJ, lambda k_: "%s e. %s" % (k42h.TGk(k_), NF), L3(gf(TGF), TGF), tR)
        IHC = tsub(KIOTEX_C, {"K": fv})
        BG = lambda e: "( %s = %s -> %s )" % (TGl, e, IHC)

        def pg(cg):
            gN = cg.get("%s e. %s" % (GV, NF))
            ct = Ctx(p, (cg.t, "%s = %s" % (TGl, GV)))
            cht = ch3 + [cg.H, ct.H]
            ps = rsp_at(p, ct, "f'", GV, NF, PSIp, up(p, gf(ALLEp), ALLEp, cht), up(p, gN, "%s e. %s" % (GV, NF), [cg.H, ct.H]))
            fxg = {k_: up(p, v_, k_, [c3.H, cg.H, ct.H]) for k_, v_ in b3.items()}
            for k_, v_ in k44s.split_conj(p, ct, ps, PSIpg(GV)).items():
                fxg[k_] = v_
            fxg["%s = %s" % (TGl, GV)] = ct.get("%s = %s" % (TGl, GV))
            KH = tinst(KIOTX_H, {"K": fv, "E": GV})
            miss = kasm.missing(ct, KH, fxg)
            assert not miss, [m_[:200] for m_ in miss]
            rr = kasm.apply(p, ct, "kmiotex", KH, IHC, fxg)
            return p.st("ex", [rr], "( %s -> %s )" % (cg.H, BG(GV)))
        alg = ral_intro(p, c3, GV, GV, NF, BG, pg)
        r = c3.st("mpd", [c3.st("eqidd", [], "%s = %s" % (TGl, TGl)), rsp_at(p, c3, GV, TGl, NF, BG, alg, tgl)], IHC)
        return p.st("ex", [r], "( %s -> %s )" % (c2.H, IB(fv)))
    iq = ral_intro(p, cf, tv, fv, fJ, IB, piq)
    ctf = cf.st("jca", [f["fO"], miK], CT)
    cf.st("mpd", [cf.st("jca", [ctf, iq], "( %s /\\ %s )" % (CT, IQ(fJ))), cf.st("syl", [f["fO"], fin], PX(fJ))], KXREX_C)
    p.done()


if __name__ == "__main__":
    gen_kmiotex()
    gen_kmxrex()
    open("k44w.msrc", "w").write("\n".join(kh.L) + "\n")
