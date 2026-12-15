#!/usr/bin/env python3
"""Step 4b (k32, the environment step), first part: values depend only on
the names their types mention.  ` kcudn ` , ` kxtdn ` : the iterated lambda
and the reached valuations are empty outside their argument domain (the
` frecs ` equation); ` kcunm2 ` , ` kxtnm2 ` : k20a's ` kcunm ` and k15d's
` kxtnm ` for arbitrary arguments; ` kseqomb ` : two ` seqom ` iterations
agree up to ` N ` when their steps agree below ` N ` ; ` kvcbnm ` : the
value of a constructor with recursive fields depends only on the names its
type mentions.  Writes k32a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, CD, WD, KPS, up, trep
from k13c import ral_intro, rsp_at
from k15b import R0
from k16d import CUl
from k15d import XTg
from k20a import NMS, AGR
from k19a import NM
from k24a import VCB, VCBbody, FCb, dpr
from k16b import Pp, Fs, Cs

XTDOM = "( _om X. %s )" % WD
CUDOM = "( _om X. ( %s X. %s ) )" % (FD, WD)


def df_body(name):
    """the class and the operation G of ` df-<name> $a |- C = frecs ( LRk , _V , G ) $. ` (k13a's definitions)"""
    import k13a
    R = {"kcu": k13a.KCU, "kxt": k13a.KXT}[name]
    return R.const, R.G()


def gen_dn(lab, name, dom, desc):
    C, G = df_body(name)
    assert G.startswith("( x e. _V , h e. _V |-> ") and G.endswith(" )")
    MPT = G[len("( x e. _V , h e. _V |-> "):-2]
    assert MPT.startswith("( p e. %s |-> " % dom), MPT[:120]
    p = P(lab, desc)
    PR = "Pred ( LRk , _V , E )"
    H0 = "( %s |` %s )" % (C, PR)
    f1 = p.st("df-%s" % name, [], "%s = frecs ( LRk , _V , %s )" % (C, G))
    f2 = p.st("frr2", [f1], "( ( ( LRk Fr _V /\\ LRk Se _V ) /\\ E e. _V ) -> ( %s ` E ) = ( E %s %s ) )" % (C, G, H0))
    f5 = p.st("pm3.2i", [p.st("lrkfr", [], "LRk Fr _V"), p.st("lrkse", [], "LRk Se _V")], "( LRk Fr _V /\\ LRk Se _V )")
    c = Ctx(p, ("E e. _V", "-. P e. %s" % dom))
    eV = c.get("E e. _V")
    e1 = c.st("sylancr", [f5, eV, f2], "( %s ` E ) = ( E %s %s )" % (C, G, H0))
    h2 = p.st("ax-mp", [f5, p.st("frr1", [f1], "( ( LRk Fr _V /\\ LRk Se _V ) -> %s Fn _V )" % C)], "%s Fn _V" % C)
    h4 = p.st("ax-mp", [h2, p.st("fnfun", [], "( %s Fn _V -> Fun %s )" % (C, C))], "Fun %s" % C)
    pv = c.st("sylancl", [eV, p.st("lrkse", [], "LRk Se _V"), p.st("setlikespec", [], "( ( E e. _V /\\ LRk Se _V ) -> %s e. _V )" % PR)], "%s e. _V" % PR)
    hv = c.st("sylancr", [h4, pv, p.st("resfunexg", [], "( ( Fun %s /\\ %s e. _V ) -> %s e. _V )" % (C, PR, H0))], "%s e. _V" % H0)
    MX = trep(MPT, "x", "E")
    MXH = trep(MX, "h", H0)
    o1 = p.st("!cong", [], "( x = E -> %s = %s )" % (MPT, MX))
    o2 = p.st("!cong", [], "( h = %s -> %s = %s )" % (H0, MX, MXH))
    o3 = p.st("eqid", [], "%s = %s" % (G, G))
    dmV = setv(p, dom)
    o4 = p.st("ovmpog", [o1, o2, o3], "( ( E e. _V /\\ %s e. _V /\\ %s e. _V ) -> ( E %s %s ) = %s )" % (H0, MXH, G, H0, MXH))
    mv = p.st("mptex", [dmV], "%s e. _V" % MXH)
    e2 = c.st("syl3anc", [eV, hv, c.st("a1i", [mv], "%s e. _V" % MXH), o4], "( E %s %s ) = %s" % (G, H0, MXH))
    e3 = c.st("eqtrd", [e1, e2], "( %s ` E ) = %s" % (C, MXH))
    ds = p.st("dmmptss", [p.st("eqid", [], "%s = %s" % (MXH, MXH))], "dom %s C_ %s" % (MXH, dom))
    nd = c.st("mtod", [c.get("-. P e. %s" % dom), c.st("a1i", [p.st("sseli", [ds], "( P e. dom %s -> P e. %s )" % (MXH, dom))], "( P e. dom %s -> P e. %s )" % (MXH, dom))], "-. P e. dom %s" % MXH)
    v0 = c.st("syl", [nd, p.st("ndmfv", [], "( -. P e. dom %s -> ( %s ` P ) = (/) )" % (MXH, MXH))], "( %s ` P ) = (/)" % MXH)
    c.st("eqtrd", [c.st("fveq1d", [e3], "( ( %s ` E ) ` P ) = ( %s ` P )" % (C, MXH)), v0], "( ( %s ` E ) ` P ) = (/)" % C)
    p.done()


def setv(p, t):
    """|- t e. _V for t built from _om , ( A ^m B ) and ( A X. B )"""
    if t == "_om":
        return p.st("omex", [], "_om e. _V")
    tk = t.split()
    assert tk[0] == "(" and tk[-1] == ")"
    d = 0
    for i, x in enumerate(tk):
        if x == "(":
            d += 1
        elif x == ")":
            d -= 1
        elif d == 1 and x in ("X.", "^m"):
            a, b = " ".join(tk[1:i]), " ".join(tk[i + 1:-1])
            if x == "^m":
                return p.st("ovex", [], "%s e. _V" % t)
            return p.st("xpex", [setv(p, a), setv(p, b)], "%s e. _V" % t)
    raise ValueError(t)


def gen_kcudn():
    gen_dn("kcudn", "kcu", CUDOM, "The iterated lambda over the binders of ` E ` is empty outside its argument domain.")


def gen_kxtdn():
    gen_dn("kxtdn", "kxt", XTDOM, "The valuations reached through the binders of ` E ` are empty outside their argument domain.")



# ------------------------------------------------------------------ kcunm2 , kxtnm2
import kasm
from k20a import KCUNM_H, KCUNM
NMSY = NMS("E", "N")
AGRTU = AGR("T", "U")
KXTNM_H = ((("S e. %s" % D1, "R e. %s" % D2), ("T e. %s" % D3, "U e. %s" % D3)), (("E e. KEx", "N e. _om", KPS("E", "N")), ("Y e. ~P _om", AGRTU, NMSY)))
KXTNM = "%s = %s" % (XTg("E", "N", "R", "T"), XTg("E", "N", "R", "U"))
KNM2_H = (("T e. %s" % D3, "U e. %s" % D3), ("Y e. ~P _om", AGRTU), (("E e. KEx", "N e. _om", KPS("E", "N")), NMSY))


def opin(p, c, parts, sets, lab):
    """from ( H -> <. a1 , <. a2 , ... >. >. e. ( S1 X. ( S2 X. ... ) ) ) get the labels of ai e. Si"""
    out = []
    cur = lab
    for i in range(len(parts) - 1):
        rp = parts[-1]
        for k in range(len(parts) - 2, i, -1):
            rp = "<. %s , %s >." % (parts[k], rp)
        rs = sets[-1]
        for k in range(len(sets) - 2, i, -1):
            rs = "( %s X. %s )" % (sets[k], rs)
        both = c.st("sylib", [cur, p.st("opelxp", [], "( <. %s , %s >. e. ( %s X. %s ) <-> ( %s e. %s /\\ %s e. %s ) )" % (parts[i], rp, sets[i], rs, parts[i], sets[i], rp, rs))],
                    "( %s e. %s /\\ %s e. %s )" % (parts[i], sets[i], rp, rs))
        out.append(c.st("simpld", [both], "%s e. %s" % (parts[i], sets[i])))
        cur = c.st("simprd", [both], "%s e. %s" % (rp, rs))
    out.append(cur)
    return out


def gen_kcunm2():
    p = P("kcunm2", "An iterated lambda over the first ` N ` binders of an expression depends only on the values of the constants that the binder domains mention, at any arguments.")
    c = Ctx(p, KNM2_H)
    g = c.get
    GD = "( S e. %s /\\ F e. %s /\\ R e. %s )" % (D1, FD, D2)
    ca = Ctx(p, (c.t, GD))
    cha = [c.H, ca.H]
    gd = ca.get(GD)
    fx = {"S e. %s" % D1: ca.st("simp1d", [gd], "S e. %s" % D1), "F e. %s" % FD: ca.st("simp2d", [gd], "F e. %s" % FD), "R e. %s" % D2: ca.st("simp3d", [gd], "R e. %s" % D2)}
    ea = kasm.apply(p, ca, "kcunm", KCUNM_H, KCUNM, fx)
    cb = Ctx(p, (c.t, "-. %s" % GD))
    PT = lambda t: "<. N , <. F , <. S , <. R , %s >. >. >. >." % t
    sets = ["_om", FD, D1, D2, D3]

    def nin(t):
        cm = Ctx(p, (cb.t, "%s e. %s" % (PT(t), CUDOM)))
        ps = opin(p, cm, ["N", "F", "S", "R", t], sets, cm.get("%s e. %s" % (PT(t), CUDOM)))
        gg = cm.st("3jca", [ps[2], ps[1], ps[3]], GD)
        r = p.st("ex", [gg], "( %s -> ( %s e. %s -> %s ) )" % (cb.H, PT(t), CUDOM, GD))
        return cb.st("mtod", [cb.get("-. %s" % GD), r], "-. %s e. %s" % (PT(t), CUDOM))
    eV = cb.st("elexd", [up(p, g("E e. KEx"), "E e. KEx", [c.H, cb.H])], "E e. _V")
    z = {}
    for t in ("T", "U"):
        z[t] = cb.st("syl2anc", [eV, nin(t), p.st("kcudn", [], "( ( E e. _V /\\ -. %s e. %s ) -> ( ( KCu ` E ) ` %s ) = (/) )" % (PT(t), CUDOM, PT(t)))], "%s = (/)" % CUl("E", "N", "F", "R", "S", t))
    eb = cb.st("eqtr4d", [z["T"], z["U"]], KCUNM)
    p.st("pm2.61dan", [ea, eb], "( %s -> %s )" % (c.H, KCUNM))
    p.done()


def gen_kxtnm2():
    p = P("kxtnm2", "Reached valuations depend only on the values of the constants mentioned by the binder domains, at any arguments.")
    c = Ctx(p, KNM2_H)
    g = c.get
    GD = "( S e. %s /\\ R e. %s )" % (D1, D2)
    ca = Ctx(p, (c.t, GD))
    gd = ca.get(GD)
    fx = {"S e. %s" % D1: ca.st("simpld", [gd], "S e. %s" % D1), "R e. %s" % D2: ca.st("simprd", [gd], "R e. %s" % D2)}
    ea = kasm.apply(p, ca, "kxtnm", KXTNM_H, KXTNM, fx)
    cb = Ctx(p, (c.t, "-. %s" % GD))
    PT = lambda t: "<. N , <. S , <. R , %s >. >. >." % t
    sets = ["_om", D1, D2, D3]

    def nin(t):
        cm = Ctx(p, (cb.t, "%s e. %s" % (PT(t), XTDOM)))
        ps = opin(p, cm, ["N", "S", "R", t], sets, cm.get("%s e. %s" % (PT(t), XTDOM)))
        gg = cm.st("jca", [ps[1], ps[2]], GD)
        r = p.st("ex", [gg], "( %s -> ( %s e. %s -> %s ) )" % (cb.H, PT(t), XTDOM, GD))
        return cb.st("mtod", [cb.get("-. %s" % GD), r], "-. %s e. %s" % (PT(t), XTDOM))
    eV = cb.st("elexd", [up(p, g("E e. KEx"), "E e. KEx", [c.H, cb.H])], "E e. _V")
    z = {}
    for t in ("T", "U"):
        z[t] = cb.st("syl2anc", [eV, nin(t), p.st("kxtdn", [], "( ( E e. _V /\\ -. %s e. %s ) -> ( ( KXt ` E ) ` %s ) = (/) )" % (PT(t), XTDOM, PT(t)))], "%s = (/)" % XTg("E", "N", "R", t))
    eb = cb.st("eqtr4d", [z["T"], z["U"]], KXTNM)
    p.st("pm2.61dan", [ea, eb], "( %s -> %s )" % (c.H, KXTNM))
    p.done()


# ------------------------------------------------------------------ kseqomb
KSEQOMB_H = (("N e. _om", "I e. _V"), "A. h' e. N A. k' e. _V ( h' F k' ) = ( h' G k' )")
SQB = lambda f, m: "( seqom ( %s , I ) ` %s )" % (f, m)
KSEQOMB_C = "%s = %s" % (SQB("F", "N"), SQB("G", "N"))


def gen_kseqomb():
    p = P("kseqomb", "Two index-aware recursions with the same start agree at ` N ` when their steps agree below ` N ` .")
    HH = tstr(KSEQOMB_H)
    AG = KSEQOMB_H[1]
    PH = lambda m: "( %s -> ( %s C_ N -> %s = %s ) )" % (HH, m, SQB("F", m), SQB("G", m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, (KSEQOMB_H, "(/) C_ N"))
    iV = c0.get("I e. _V")
    z = lambda fn: c0.st("syl", [iV, p.st("seqom0g", [p.st("eqid", [], "seqom ( %s , I ) = seqom ( %s , I )" % (fn, fn))], "( I e. _V -> %s = I )" % SQB(fn, "(/)"))], "%s = I" % SQB(fn, "(/)"))
    b0 = c0.st("eqtr4d", [z("F"), z("G")], "%s = %s" % (SQB("F", "(/)"), SQB("G", "(/)")))
    base = p.st("ex", [b0], "( %s -> ( (/) C_ N -> %s = %s ) )" % (HH, SQB("F", "(/)"), SQB("G", "(/)")))
    c = Ctx(p, (("n e. _om", PH("n")), (KSEQOMB_H, "suc n C_ N")))
    g = c.get
    sn, sN = g("n e. _om"), g("N e. _om")
    nN = c.st("syl", [g("suc n C_ N"), p.st("ax-mp", [p.st("vex", [], "n e. _V"), p.st("sucssel", [], "( n e. _V -> ( suc n C_ N -> n e. N ) )")], "( suc n C_ N -> n e. N )")], "n e. N")
    nsN = c.st("syl2anc", [c.st("syl", [sN, p.st("nnord", [], "( N e. _om -> Ord N )")], "Ord N"), nN, p.st("ordelss", [], "( ( Ord N /\\ n e. N ) -> n C_ N )")], "n C_ N")
    hh = c.st("jca", [c.st("jca", [sN, g("I e. _V")], tstr(KSEQOMB_H[0])), g(AG)], HH)
    ih = c.st("mpd", [nsN, c.st("mpd", [hh, g(PH("n"))], "( n C_ N -> %s = %s )" % (SQB("F", "n"), SQB("G", "n")))], "%s = %s" % (SQB("F", "n"), SQB("G", "n")))
    su = lambda fn: c.st("syl", [sn, p.st("seqomsuc", [p.st("eqid", [], "seqom ( %s , I ) = seqom ( %s , I )" % (fn, fn))], "( n e. _om -> %s = ( n %s %s ) )" % (SQB(fn, "suc n"), fn, SQB(fn, "n")))],
                         "%s = ( n %s %s )" % (SQB(fn, "suc n"), fn, SQB(fn, "n")))
    a1 = rsp_at(p, c, "h'", "n", "N", lambda u: "A. k' e. _V ( %s F k' ) = ( %s G k' )" % (u, u), g(AG), nN)
    a2 = rsp_at(p, c, "k'", SQB("G", "n"), "_V", lambda v: "( n F %s ) = ( n G %s )" % (v, v), a1, c.st("a1i", [p.st("fvex", [], "%s e. _V" % SQB("G", "n"))], "%s e. _V" % SQB("G", "n")))
    e1 = c.st("eqtrd", [su("F"), c.st("oveq2d", [ih], "( n F %s ) = ( n F %s )" % (SQB("F", "n"), SQB("G", "n")))], "%s = ( n F %s )" % (SQB("F", "suc n"), SQB("G", "n")))
    e2 = c.st("eqtr4d", [c.st("eqtrd", [e1, a2], "%s = ( n G %s )" % (SQB("F", "suc n"), SQB("G", "n"))), su("G")], "%s = %s" % (SQB("F", "suc n"), SQB("G", "suc n")))
    s1 = p.st("ex", [e2], "( ( n e. _om /\\ %s ) -> ( ( %s /\\ suc n C_ N ) -> %s = %s ) )" % (PH("n"), HH, SQB("F", "suc n"), SQB("G", "suc n")))
    s2 = p.st("expd", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    stp = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, stp], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, KSEQOMB_H)
    hf = cf.st("jca", [cf.st("jca", [cf.get("N e. _om"), cf.get("I e. _V")], tstr(KSEQOMB_H[0])), cf.get(AG)], HH)
    x = cf.st("mpd", [hf, cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], "( N C_ N -> %s )" % KSEQOMB_C)
    cf.st("mpi", [x, p.st("ssid", [], "N C_ N")], KSEQOMB_C)
    p.done()


# ------------------------------------------------------------------ kvcbnm
NJ_ = "( %s +o %s )" % (Pp, Fs("J"))
KVCBNM_H = ((("D e. _V", "J e. _V", "T e. _V"), ("U e. %s" % D3, "V e. %s" % D3)),
            (("Y e. ~P _om", AGR("U", "V")), ("%s e. KEx" % Cs("J"), "%s e. _om" % NJ_, KPS(Cs("J"), NJ_)), NMS(Cs("J"), NJ_)))
KVCBNM_C = "%s = %s" % (VCB("D", "J", "T", "U"), VCB("D", "J", "T", "V"))


def gen_kvcbnm():
    p = P("kvcbnm", "The value of a constructor of a declaration with recursive fields depends only on the values of the constants its type's binder domains mention.")
    c = Ctx(p, KVCBNM_H)
    g = c.get
    sD, sJ, sT, sU, sV = g("D e. _V"), g("J e. _V"), g("T e. _V"), g("U e. %s" % D3), g("V e. %s" % D3)
    dj = c.st("jca", [sD, sJ], "( D e. _V /\\ J e. _V )")

    def vb(u, ul):
        tu = c.st("jca", [sT, c.st("elexd", [ul], "%s e. _V" % u)], "( T e. _V /\\ %s e. _V )" % u)
        return c.st("syl2anc", [dj, tu, p.st("kvcbval", [], "( ( ( D e. _V /\\ J e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (u, VCB("D", "J", "T", u), VCBbody("D", "J", "T", u)))],
                    "%s = %s" % (VCB("D", "J", "T", u), VCBbody("D", "J", "T", u)))
    m = {"T": "U", "U": "V", "E": Cs("J"), "N": NJ_, "F": FCb("D", "J", "s", "T"), "R": R0, "S": "s"}
    e = kasm.apply(p, c, "kcunm2", kasm.tinst(KNM2_H, m), kasm.tsub(KCUNM, m), {})
    q = dpr("D")
    bodyt = lambda u: CUl(Cs("J"), NJ_, FCb("D", "J", "s", "T"), R0, "s", u)
    assert VCBbody("D", "J", "T", "U") == "( s e. %s |-> %s )" % (D1, bodyt("U"))
    mm = p.st("mpteq2dv", [e], "( %s -> %s = %s )" % (c.H, VCBbody("D", "J", "T", "U"), VCBbody("D", "J", "T", "V")))
    c.st("eqtr4d", [c.st("eqtrd", [vb("U", sU), mm], "%s = %s" % (VCB("D", "J", "T", "U"), VCBbody("D", "J", "T", "V"))), vb("V", sV)], KVCBNM_C)
    p.done()

if __name__ == "__main__":
    gen_kcudn()
    gen_kxtdn()
    gen_kcunm2()
    gen_kxtnm2()
    gen_kseqomb()
    gen_kvcbnm()
    open("k32a.msrc", "w").write("\n".join(kh.L) + "\n")
