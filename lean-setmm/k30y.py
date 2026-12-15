#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), twenty-fifth part:
the minor premises of the recursor with induction hypotheses are closed.
` kihs ` : k28k's ` kihk ` (the induction hypothesis of a recursive field
is an expression of ` kihex ` 's shape) from the declaration's shape alone;
` kclih ` : that induction hypothesis is closed below the fields and the
earlier induction hypotheses when the field's domain is closed;
` kclseq ` : the chain of induction hypotheses is closed when they are;
` kclmnr ` : minor premise ` J ` is closed below ` P + 1 + J ` ( k18b's
` kclmn ` ).  Writes k30y.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, trep, rw
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, RS, LIFT, INSL, SPA
from k16b import HD_t, GC, GCo, Pp, Qq, Mm, Cs, Fs, Ks, Bs, Cp, Lj, USp, KLO, kmn_at, kmn_out
import k16b
import k16d
import k18a
import k18b
from k18a import node_split, kcltel_at, kclrc_at, kclba_at, kclrs_at, TELR
from k18b import vx, cl_insl, cl_depth, cl_bv, cl_co, ex_co, ex_ba, ex_bv
import k24b
import k27a
import k27d
import k27e
import k27h as H
import k28d
import k28k
import k30o
import k30u
from karith import Arith

grp = k30o.grp
J = "J"
fJ = Fs(J)
RPJ = k28k.RPJ
SPKp = k28d.SPKp
G3R = k24b.G3R
HDL = list(leaves(HD_t))
I1 = "( suc %s +o %s )" % (Pp, J)
KF = "( %s +o %s )" % (I1, fJ)


def pick(tok, n=1):
    import string
    cands = [x for x in list(string.ascii_lowercase) + [x + "'" for x in string.ascii_lowercase] if x not in tok]
    return cands[:n]


# ------------------------------------------------------------------ kihs
KIHS_L = HDL + [G3R, "J e. %s" % Mm, SPKp, "K e. %s" % RPJ, "K e. %s" % fJ, "R e. _om", CL(H.DML(J, "K"), "( %s +o K )" % I1)]
KIHS_H = grp(KIHS_L)


def _src_kihs():
    src = inspect.getsource(k28k.gen_kihk)
    src = src.replace("def gen_kihk():", "def gen_kihs():", 1)
    a = src[src.index('    p = P("kihk"'):src.index("    c = Ctx(p, KIHK_H)")]
    src = src.replace(a, '    p = P("kihs", "The induction hypothesis of recursive field ` K ` of constructor ` J ` in a minor premise of ` df-krtr ` is an expression of ` kihex ` \'s shape, from the shape of the declaration.")\n', 1)
    src = src.replace("    c = Ctx(p, KIHK_H)", "    c = Ctx(p, KIHS_H)", 1)
    old = '    sS, sT, sU, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("J e. %s" % Mm)'
    assert old in src
    src = src.replace(old, '    sS, sT, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("J e. %s" % Mm)', 1)
    old = "    g3, g3r, mO = g(G3), g(G3R), g(\"%s e. _om\" % Mm)"
    assert old in src
    src = src.replace(old, "    g3, g3r, mO = k30u.g3_from_gc2(p, c, g(GC), pick(set(tstr(c.t).split()))[0]), g(G3R), g(\"%s e. _om\" % Mm)", 1)
    old = '    kb = kasm.apply(p, c, "kbkdom", KBKD_H, KBKD_C, {"J e. _om": sJ, '
    assert old in src
    src = src.replace(old, '    _gx = gc_facts(p, c, jM)\n    kb = kasm.apply(p, c, "kbkdom", KBKD_H, KBKD_C, {"%s e. KEx" % CJ: _gx["sC"], KPS(CJ, NJ): _gx["kpC"], "J e. _om": sJ, ', 1)
    old = '    ke = kasm.apply(p, c, "kihex", KH, KC, facts)\n'
    assert src.endswith(old + "    p.done()\n"), src[-300:]
    src = src.replace(old, old + '    _f2 = dict(facts)\n    _f2["%s e. _om" % Pp] = sP\n    _cl = kasm.apply(p, c, "kclih", tinst(KCLIH_H, mE), tsub(KCLIH_C, mE), _f2)\n    c.st("jca", [ke, _cl], KIHS_C)\n', 1)
    return src


def gc_facts(p, c, jM):
    """Cs ( J ) e. KEx , Fs ( J ) e. _om , Ks ( J ) e. _om , KPS ( Cs ( J ) , P + F ) , SPA ( Bs ( J ) , Q ) from GC"""
    gcj = rsp_at(p, c, "j'", J, Mm, GCo, c.get(GC), jM)
    NJ = "( %s +o %s )" % (Pp, fJ)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJ), SPA(Bs(J), Qq)))
    return {"gcj": gcj, "sC": c.st("simpld", [g1], "%s e. KEx" % Cs(J)), "sF": c.st("simprd", [g1], "%s e. _om" % fJ),
            "sK": c.st("simp1d", [g2], "%s e. _om" % Ks(J)), "kpC": c.st("simp2d", [g2], KPS(Cs(J), NJ)), "spB": c.st("simp3d", [g2], SPA(Bs(J), Qq))}


def gen_kihs():
    ns = dict(vars(k28k))
    ns.update({"KCLIH_H": KCLIH_H, "KCLIH_C": KCLIH_C, "KIHS_C": KIHS_C})
    ns.update({"KIHS_H": KIHS_H, "k30u": k30u, "pick": pick, "GC": GC, "tstr": tstr, "gc_facts": gc_facts, "NJ": "( %s +o %s )" % (Pp, fJ)})
    exec(_src_kihs(), ns)
    ns["gen_kihs"]()




# ------------------------------------------------------------------ kclih
E_, F_, LJ = "E", fJ, Lj(J)
DMLE = k27d.DMLE
IHE, BKE, NYE, CODE = k27d.IHE, k27d.BKE, k27d.NYE, k27d.COD
DIH = lambda r: "( %s +o %s )" % (KF, r)
KCLIH_H = (k27d.KIHEX_H, ("%s e. _om" % Pp, CL(DMLE, "( %s +o E )" % I1)))
KCLIH_C = CL(IHE, DIH("R"))
KIHS_C = "( %s /\\ %s )" % (tsub(k27d.KIHEX_C, {"E": "K", "N": k28k.NYKK}), CL(H.IHm(J, "K", "R"), DIH("R")))


def _tail_kclih(p, c, v):
    g = c.get
    from k18a import BA as BA18
    SB = H.SB
    F = F_
    sP, clD = g("%s e. _om" % Pp), g(CL(DMLE, "( %s +o E )" % I1))
    sJ, sF, sE, sR, sN, sQ, z0 = v["sJ"], v["sF"], v["sE"], v["sR"], v["sN"], v["sQ"], v["z0"]
    A = Arith(p, c, {Pp: sP, J: sJ, F: sF, "E": sE, "R": sR, "N": sN, SB(F, "E"): v["sb"], SB(F, "suc E"): v["sbo"]})
    LS = "( %s +o R )" % SB(F, "E")
    IE = "( %s +o E )" % I1
    D = DIH("R")
    cl1 = c.st("syl3anc", [c.st("jca", [v["dK"], v["lso"]], "( %s e. KEx /\\ %s e. _om )" % (DMLE, LS)), c.st("jca", [z0, A.mem(IE)], "( (/) e. _om /\\ %s e. _om )" % IE), clD,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (DMLE, LS, IE, CL(DMLE, IE), CL(BKE, "( %s +o %s )" % (LS, IE))))],
               CL(BKE, "( %s +o %s )" % (LS, IE)))
    assert BKE == LIFT(DMLE, LS, "(/)")
    MID = "( ( E +o %s ) +o ( %s +o R ) )" % (SB(F, "E"), I1)
    e1 = A.eq("( %s +o %s )" % (LS, IE), MID)
    kk = c.st("simprd", [c.st("syl2anc", [sF, v["eF"], p.st("ksbkg", [], "( ( %s e. _om /\\ E e. %s ) -> ( %s e. _om /\\ ( E +o %s ) = %s ) )" % (F, F, SB(F, "E"), SB(F, "E"), F))],
                              "( %s e. _om /\\ ( E +o %s ) = %s )" % (SB(F, "E"), SB(F, "E"), F))], "( E +o %s ) = %s" % (SB(F, "E"), F))
    e2 = c.st("oveq1d", [kk], "%s = ( %s +o ( %s +o R ) )" % (MID, F, I1))
    e3 = A.eq("( %s +o ( %s +o R ) )" % (F, I1), D)
    eq = c.st("eqtrd", [c.st("eqtrd", [e1, e2], "( %s +o %s ) = ( %s +o ( %s +o R ) )" % (LS, IE, F, I1)), e3], "( %s +o %s ) = %s" % (LS, IE, D))
    clB = cl_depth(p, c, BKE, "( %s +o %s )" % (LS, IE), D, eq, cl1)
    kD = A.mem(D)
    bkK, kpB, bdK, spB, codN = v["bkK"], v["kpB"], v["bdK"], v["spB"], v["codN"]
    CODN = v["CODN"]
    tel = c.st("mpbid", [clB, kcltel_at(p, c, BKE, bkK, "N", sN, kpB, D, kD)], TELR(BKE, D, "N"))
    dms = c.st("simpld", [tel], "A. o e. N %s" % CL(DM(BKE, "o"), "( %s +o o )" % D))
    DN = "( %s +o N )" % D
    clb = c.st("simprd", [tel], CL(BD(BKE, "N"), DN))
    kDN = A.mem(DN)
    HD = v["HD"]
    crs = kclrs_at(p, c, BD(BKE, "N"), bdK, Qq, sQ, spB, "<. (/) , %s >." % HD, v["hdK"], DN, kDN, clb, cl_bv(p, c, HD, DN, A.lt(HD, DN), kDN))
    FL, NRr = v["FL"], "( N +o R )"
    SBS = SB(F, "suc E")
    nra = c.st("syl3anc", [v["sbo"], sF, v["nr"], p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (SBS, F, NRr, SBS, F, NRr, SBS, NRr, F))],
               "( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) )" % (SBS, F, NRr, SBS, NRr, F))
    assert FL == "( %s +o %s )" % (NRr, SBS)
    fl1 = c.st("mpbid", [v["sbs"], nra], "%s e. ( %s +o %s )" % (FL, NRr, F))
    fl2 = c.st("sseldd", [A.le("( %s +o %s )" % (NRr, F), DN), fl1], "%s e. %s" % (FL, DN))
    FLX = "<. (/) , %s >." % FL
    assert v["BAN"] == BA18(FLX, "N", "(/)")
    cba = kclba_at(p, c, FLX, v["flK"], "N", sN, "(/)", z0, DN, kDN, cl_bv(p, c, FL, DN, fl2, kDN), A.le("( (/) +o N )", DN))
    RSN, BAN = v["RSN"], v["BAN"]
    ccod = c.st("mpbird", [c.st("jca", [crs, cba], "( %s /\\ %s )" % (CL(RSN, DN), CL(BAN, DN))), node_split(p, c, "3o", RSN, BAN, DN, kDN, vx(p, RSN), vx(p, BAN))], CL(CODN, DN))
    IHN = RC(BKE, "N", CODN)
    rc = kclrc_at(p, c, BKE, bkK, "N", sN, kpB, CODN, codN, D, kD)
    cn = c.st("mpbird", [c.st("jca", [dms, ccod], "( A. o e. N %s /\\ %s )" % (CL(DM(BKE, "o"), "( %s +o o )" % D), CL(CODN, DN))), rc], CL(IHN, D))
    assert trep(IHE, NYE, "N") == IHN
    ie = c.st("syl", [v["nye"], p.st("!cong", [], "( %s = N -> %s = %s )" % (NYE, IHE, IHN))], "%s = %s" % (IHE, IHN))
    c.st("mpbird", [cn, k18a.cl_eq(p, c, ie, IHE, IHN, D)], KCLIH_C)


def _src_kclih():
    src = inspect.getsource(k27d.gen_kihex)
    src = src.replace("def gen_kihex():", "def gen_kclih():", 1)
    a = src[src.index('    p = P("kihex"'):src.index("    c = Ctx(p, KIHEX_H)")]
    src = src.replace(a, '    p = P("kclih", "The induction hypothesis of a recursive field ` E ` in minor premise ` J ` of ` df-krtr ` is closed below the parameters, the motive, the earlier minor premises, the fields and the earlier induction hypotheses when the field\'s domain is closed below the binders before it.")\n', 1)
    src = src.replace("    c = Ctx(p, KIHEX_H)", "    c = Ctx(p, KCLIH_H)", 1)
    i = src.rindex("    p.done()")
    src = src[:i] + "    _tail_kclih(p, c, locals())\n" + src[i:]
    return src


def gen_kclih():
    ns = dict(vars(k27d))
    ns.update({"KCLIH_H": KCLIH_H, "_tail_kclih": _tail_kclih})
    exec(_src_kclih(), ns)
    ns["gen_kclih"]()



# ------------------------------------------------------------------ kclseq
SQF, CHF, RR, NOREC, IHm, PIN, B0, S0, SEQF = H.SQF, H.CHF, H.RR, H.NOREC, H.IHm, H.PIN, H.B0, H.S0, H.SEQF
XK = k27a.XK
MKCb = lambda e, r: "( -. %s -> ( %s e. KEx /\\ %s ) )" % (NOREC(J, e), IHm(J, e, r), CL(IHm(J, e, r), "( X +o %s )" % r))
MKC = lambda m: "A. e e. %s A. r e. _om %s" % (m, MKCb("e", "r"))
XX_t = ("X e. _om", "(/) e. X")
XX = tstr(XX_t)
PHS = lambda m: "( %s -> ( %s -> %s ) )" % (XX, MKC(m), CL(CHF(J, m), "X"))
KCLSEQ_H = (XX_t, ("N e. _om", MKC("N")))
KCLSEQ_C = CL(CHF(J, "N"), "X")
assert "X" not in IHm(J, "e", "r").split() and "X" not in SQF(J, "n").split()


def gen_kclseq():
    p = P("kclseq", "The chain of induction hypotheses of minor premise ` J ` after ` N ` fields is closed below ` X ` when each induction hypothesis is closed below ` X ` plus the number of induction hypotheses before it.")
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PHS("m"), PHS(v))) for v in ("(/)", "n", "suc n", "N")]
    MK = k27a.MK
    # base
    s0 = p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQF(J), SEQF(J)))], "( %s e. _V -> %s = %s )" % (S0, SQF(J, "(/)"), S0))
    s0b = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % S0), s0], "%s = %s" % (SQF(J, "(/)"), S0))
    o2 = p.st("op2nd", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % B0)], "( 2nd ` %s ) = %s" % (S0, B0))
    ch0 = p.st("eqtri", [p.st("fveq2i", [s0b], "%s = ( 2nd ` %s )" % (CHF(J, "(/)"), S0)), o2], "%s = %s" % (CHF(J, "(/)"), B0))
    c0 = Ctx(p, XX_t)
    cb0 = cl_bv(p, c0, "(/)", "X", c0.get("(/) e. X"), c0.get("X e. _om"))
    cc0 = c0.st("mpbird", [cb0, k18a.cl_eq(p, c0, c0.st("a1i", [ch0], "%s = %s" % (CHF(J, "(/)"), B0)), CHF(J, "(/)"), B0, "X")], CL(CHF(J, "(/)"), "X"))
    base = c0.st("a1d", [cc0], "( %s -> %s )" % (MKC("(/)"), CL(CHF(J, "(/)"), "X")))
    # step
    c = Ctx(p, (("n e. _om", PHS("n")), (XX_t, MKC("suc n"))))
    sn, mk1, sX, zX = c.get("n e. _om"), c.get(MKC("suc n")), c.get("X e. _om"), c.get("(/) e. X")
    mkn = c.st("mpd", [mk1, c.st("a1i", [p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (MKC("suc n"), MKC("n")))],
                                                    "( %s -> %s )" % (MKC("suc n"), MKC("n")))], "( %s -> %s )" % (MKC("suc n"), MKC("n")))], MKC("n"))
    ih = c.st("mpd", [mkn, c.st("mpd", [c.st("jca", [sX, zX], XX), c.get(PHS("n"))], "( %s -> %s )" % (MKC("n"), CL(CHF(J, "n"), "X")))], CL(CHF(J, "n"), "X"))
    A_, B_ = lambda e, r: "%s e. KEx" % IHm(J, e, r), lambda e, r: CL(IHm(J, e, r), "( X +o %s )" % r)
    MKb = lambda e, r: "( -. %s -> %s e. KEx )" % (NOREC(J, e), IHm(J, e, r))
    im = p.st("imim2i", [p.st("simpl", [], "( ( %s /\\ %s ) -> %s )" % (A_("e", "r"), B_("e", "r"), A_("e", "r")))], "( %s -> %s )" % (MKCb("e", "r"), MKb("e", "r")))
    r1 = p.st("ralimi", [im], "( A. r e. _om %s -> A. r e. _om %s )" % (MKCb("e", "r"), MKb("e", "r")))
    r2 = p.st("ralimi", [r1], "( %s -> %s )" % (MKC("n"), MK("n")))
    mk = c.st("syl", [mkn, r2], MK("n"))
    cl = c.st("syl2anc", [sn, mk, p.st("kseqf", [], "( ( n e. _om /\\ %s ) -> %s )" % (MK("n"), k27a.CLAIM("n")))], k27a.CLAIM("n"))
    Sn = SQF(J, "n")
    RRn, CHn = RR(J, "n"), CHF(J, "n")
    sx = c.st("simpld", [cl], "%s e. %s" % (Sn, XK))
    kpn = c.st("simprd", [cl], KPS(CHn, RRn))
    rro = c.st("syl", [sx, p.st("xp1st", [], "( %s e. %s -> %s e. _om )" % (Sn, XK, RRn))], "%s e. _om" % RRn)
    chK = c.st("syl", [sx, p.st("xp2nd", [], "( %s e. %s -> %s e. KEx )" % (Sn, XK, CHn))], "%s e. KEx" % CHn)
    St = H.STEPF(J, "n", Sn, "m'")
    fs = c.st("syl", [sn, p.st("kseqfs", [], "( n e. _om -> %s = %s )" % (SQF(J, "suc n"), St))], "%s = %s" % (SQF(J, "suc n"), St))
    CH1 = CHF(J, "suc n")
    # no induction hypothesis
    c1 = Ctx(p, (c.t, NOREC(J, "n")))
    ch1 = [c.H, c1.H]
    t1 = c1.st("syl", [c1.get(NOREC(J, "n")), p.st("iftrue", [], "( %s -> %s = %s )" % (NOREC(J, "n"), St, Sn))], "%s = %s" % (St, Sn))
    e1 = c1.st("eqtrd", [up(p, fs, "%s = %s" % (SQF(J, "suc n"), St), ch1), t1], "%s = %s" % (SQF(J, "suc n"), Sn))
    q1 = c1.st("fveq2d", [e1], "%s = %s" % (CH1, CHn))
    g1 = c1.st("mpbird", [up(p, ih, CL(CHn, "X"), ch1), k18a.cl_eq(p, c1, q1, CH1, CHn, "X")], CL(CH1, "X"))
    # an induction hypothesis
    c2 = Ctx(p, (c.t, "-. %s" % NOREC(J, "n")))
    ch2 = [c.H, c2.H]
    L = lambda lab, st: up(p, lab, st, ch2)
    nr = c2.get("-. %s" % NOREC(J, "n"))
    IHn = IHm(J, "n", RRn)
    PX = PIN(IHn)
    CH2 = RC(CHn, RRn, PX)
    NEW = "<. suc %s , %s >." % (RRn, CH2)
    t2 = c2.st("syl", [nr, p.st("iffalse", [], "( -. %s -> %s = %s )" % (NOREC(J, "n"), St, NEW))], "%s = %s" % (St, NEW))
    e2 = c2.st("eqtrd", [L(fs, "%s = %s" % (SQF(J, "suc n"), St)), t2], "%s = %s" % (SQF(J, "suc n"), NEW))
    rro2 = L(rro, "%s e. _om" % RRn)
    vR = c2.st("elexd", [c2.st("syl", [rro2, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (RRn, RRn))], "suc %s e. _om" % RRn)], "suc %s e. _V" % RRn)
    q2 = c2.st("eqtrd", [c2.st("fveq2d", [e2], "%s = ( 2nd ` %s )" % (CH1, NEW)),
                         c2.st("syl2anc", [vR, c2.st("a1i", [p.st("fvex", [], "%s e. _V" % CH2)], "%s e. _V" % CH2),
                                           p.st("op2ndg", [], "( ( suc %s e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (RRn, CH2, NEW, CH2))], "( 2nd ` %s ) = %s" % (NEW, CH2))],
              "%s = %s" % (CH1, CH2))
    nsn = c2.st("syl", [L(sn, "n e. _om"), p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n")
    al = rsp_at(p, c2, "e", "n", "suc n", lambda e: "A. r e. _om %s" % MKCb(e, "r"), L(mk1, MKC("suc n")), nsn)
    al2 = rsp_at(p, c2, "r", RRn, "_om", lambda r: MKCb("n", r), al, rro2)
    ihc = c2.st("mpd", [nr, al2], "( %s e. KEx /\\ %s )" % (IHn, CL(IHn, "( X +o %s )" % RRn)))
    ihK, ihC = c2.st("simpld", [ihc], "%s e. KEx" % IHn), c2.st("simprd", [ihc], CL(IHn, "( X +o %s )" % RRn))
    bk = c2.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (IHn, B0, IHn, B0, PX)
    pxK = c2.st("simp3d", [c2.st("syl2anc", [ihK, bk, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (IHn, B0, BIN))], BIN)], "%s e. KEx" % PX)
    sX2 = L(sX, "X e. _om")
    A = Arith(p, c2, {"X": sX2, RRn: rro2})
    XR = "( X +o %s )" % RRn
    kXR = A.mem(XR)
    SXR = "suc %s" % XR
    cb = cl_bv(p, c2, "(/)", SXR, A.lt("(/)", SXR), A.mem(SXR))
    cpx = c2.st("mpbird", [c2.st("jca", [ihC, cb], "( %s /\\ %s )" % (CL(IHn, XR), CL(B0, SXR))), node_split(p, c2, "5o", IHn, B0, XR, kXR, vx(p, IHn), vx(p, B0))], CL(PX, XR))
    chK2, kpn2 = L(chK, "%s e. KEx" % CHn), L(kpn, KPS(CHn, RRn))
    tel = c2.st("mpbid", [L(ih, CL(CHn, "X")), kcltel_at(p, c2, CHn, chK2, RRn, rro2, kpn2, "X", sX2)], TELR(CHn, "X", RRn))
    DMS = "A. o e. %s %s" % (RRn, CL(DM(CHn, "o"), "( X +o o )"))
    dms = c2.st("simpld", [tel], DMS)
    rc = kclrc_at(p, c2, CHn, chK2, RRn, rro2, kpn2, PX, pxK, "X", sX2)
    cc2 = c2.st("mpbird", [c2.st("jca", [dms, cpx], "( %s /\\ %s )" % (DMS, CL(PX, XR))), rc], CL(CH2, "X"))
    g2 = c2.st("mpbird", [cc2, k18a.cl_eq(p, c2, q2, CH1, CH2, "X")], CL(CH1, "X"))
    gg = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (c.H, CL(CH1, "X")))
    s1 = p.st("ex", [gg], "( ( n e. _om /\\ %s ) -> ( ( %s /\\ %s ) -> %s ) )" % (PHS("n"), XX, MKC("suc n"), CL(CH1, "X")))
    s2 = p.st("expd", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PHS("n"), PHS("suc n")))
    stp = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PHS("n"), PHS("suc n")))
    fin = p.st("finds", f + [base, stp], "( N e. _om -> %s )" % PHS("N"))
    cf = Ctx(p, KCLSEQ_H)
    x = cf.st("mpd", [cf.st("jca", [cf.get("X e. _om"), cf.get("(/) e. X")], XX), cf.st("syl", [cf.get("N e. _om"), fin], PHS("N"))], "( %s -> %s )" % (MKC("N"), KCLSEQ_C))
    cf.st("mpd", [cf.get(MKC("N")), x], KCLSEQ_C)
    p.done()


# ------------------------------------------------------------------ kclmnr
KCLMNR_L = HDL + [G3R, "J e. %s" % Mm, SPKp, CL(Cs(J), "(/)")]
KCLMNR_H = grp(KCLMNR_L)
KCLMNR_C = "( %s e. KEx /\\ %s )" % (H.MNRk(J), CL(H.MNRk(J), I1))


def gen_kclmnr():
    from k17c import kdminsl_at, bdex_at
    from k18a import BA as BA18
    p = P("kclmnr", "Minor premise ` J ` of the recursor with induction hypotheses is closed below ` P + 1 + J ` (the parameters, the motive and the earlier minor premises) when the constructor's type is closed.")
    c = Ctx(p, KCLMNR_H)
    g = c.get
    sP, sQ, sM, jM, clC = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("J e. %s" % Mm), g(CL(Cs(J), "(/)"))
    gx = gc_facts(p, c, jM)
    gcj, sC, sF, sK, kpC = gx["gcj"], gx["sC"], gx["sF"], gx["sK"], gx["kpC"]
    jo = k16d.elnn_l(p, c, J, jM, Mm, sM)
    NJ = "( %s +o %s )" % (Pp, fJ)
    km = kmn_at(p, c, J, jo, gcj)
    L_, F_ = Lj(J), fJ
    BL = BD(L_, F_)
    IT2 = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (BL, o, BL, o, LIFT(INSL("( %s KAg %s )" % (Bs(J), o), USp), "suc %s" % J, F_))
    O1 = "( %s e. KEx /\\ %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (L_, KPS(L_, F_), k16b.MNk(J), k16b.CODs(J))
    o1 = c.st("simp1d", [km], O1)
    ljK, kpL = c.st("simp1d", [o1], "%s e. KEx" % L_), c.st("simp2d", [o1], KPS(L_, F_))
    O2 = "( %s = %s /\\ A. o e. %s %s )" % (BL, k16b.LB(J), Qq, IT2("o"))
    sp0 = c.st("simprd", [c.st("simp2d", [km], O2)], "A. o e. %s %s" % (Qq, IT2("o")))
    A3 = lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (BL, o)
    spa = c.st("syl", [sp0, p.st("ralimi", [p.st("simpl", [], "( %s -> %s )" % (IT2("o"), A3("o")))], "( A. o e. %s %s -> %s )" % (Qq, IT2("o"), SPA(BL, Qq)))], SPA(BL, Qq))
    A = Arith(p, c, {Pp: sP, Qq: sQ, J: jo, F_: sF})
    z0 = A.mem("(/)")
    kpCP = k16d.kps_le_n(p, c, Cs(J), Pp, NJ, None, None, A.le(Pp, NJ), kpC)
    di = kdminsl_at(p, c, Cs(J), sC, Pp, sP, kpCP)
    clCp = cl_insl(p, c, Cs(J), sC, "(/)", z0, clC)
    bcK = bdex_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"])
    clbd = c.st("syl3anc", [di["K"], c.st("jca", [sP, di["kps"]], "( %s e. _om /\\ %s )" % (Pp, KPS(Cp(J), Pp))), clCp,
                            p.st("kclbd", [], "( ( %s e. KEx /\\ ( %s e. _om /\\ %s ) /\\ %s ) -> %s )" % (Cp(J), Pp, KPS(Cp(J), Pp), CL(Cp(J), "(/)"), CL(BD(Cp(J), Pp), Pp)))], CL(BD(Cp(J), Pp), Pp))
    assert L_ == LIFT(BD(Cp(J), Pp), "suc %s" % J, "(/)")
    SJP = "( suc %s +o %s )" % (J, Pp)
    cll = c.st("syl3anc", [c.st("jca", [bcK, A.mem("suc %s" % J)], "( %s e. KEx /\\ suc %s e. _om )" % (BD(Cp(J), Pp), J)), c.st("jca", [z0, sP], "( (/) e. _om /\\ %s e. _om )" % Pp), clbd,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ suc %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (BD(Cp(J), Pp), J, Pp, CL(BD(Cp(J), Pp), Pp), CL(L_, SJP)))], CL(L_, SJP))
    clL = cl_depth(p, c, L_, SJP, I1, A.eq(SJP, I1), cll)
    iL = A.mem(I1)
    tv = c.st("mpbid", [clL, kcltel_at(p, c, L_, ljK, F_, sF, kpL, I1, iL)], TELR(L_, I1, F_))
    DMS = "A. o e. %s %s" % (F_, CL(DM(L_, "o"), "( %s +o o )" % I1))
    dms = c.st("simpld", [tv], DMS)
    K = KF
    clB = c.st("simprd", [tv], CL(BL, K))
    kK = A.mem(K)
    # the induction hypotheses: expressions, closed below the fields and the earlier ones (kihs)
    tok = set(tstr(c.t).split()) | set(tstr(KIHS_H).split()) | set(KIHS_C.split())
    va, vb = pick(tok, 2)
    MKCK = lambda e, r: "( -. %s -> ( %s e. KEx /\\ %s ) )" % (H.NOREC(J, e), H.IHm(J, e, r), CL(H.IHm(J, e, r), "( %s +o %s )" % (K, r)))

    def pe(c2):
        ch2 = [c.H, c2.H]
        aF = c2.get("%s e. %s" % (va, F_))

        def pr(c3):
            ch3 = ch2 + [c3.H]
            bO = c3.get("%s e. _om" % vb)
            c4 = Ctx(p, (c3.t, "-. %s" % H.NOREC(J, va)))
            ch4 = ch3 + [c4.H]
            L4 = lambda lab, st: up(p, lab, st, ch4)
            aF4 = up(p, aF, "%s e. %s" % (va, F_), [c2.H, c3.H, c4.H])
            b4 = {"J e. _om": L4(jo, "J e. _om"), "%s e. KEx" % Cs(J): L4(sC, "%s e. KEx" % Cs(J)), KPS(Cs(J), NJ): L4(kpC, KPS(Cs(J), NJ)), "%s e. _om" % fJ: L4(sF, "%s e. _om" % fJ),
                  "%s e. %s" % (va, fJ): aF4}
            kr = kasm.apply(p, c4, "knrrp", tinst(k28k.KNRRP_H, {"K": va}), tsub(k28k.KNRRP_C, {"K": va}), b4)
            aR = c4.st("mpd", [c4.get("-. %s" % H.NOREC(J, va)), kr], "%s e. %s" % (va, RPJ))
            dma = rsp_at(p, c4, "o", va, F_, lambda o: CL(DM(L_, o), "( %s +o %s )" % (I1, o)), L4(dms, DMS), aF4)
            mI = {"K": va, "R": vb}
            fx = {"%s e. %s" % (va, RPJ): aR, "%s e. %s" % (va, fJ): aF4, "%s e. _om" % vb: up(p, bO, "%s e. _om" % vb, [c3.H, c4.H]), CL(H.DML(J, va), "( %s +o %s )" % (I1, va)): dma}
            assert H.DML(J, va) == DM(L_, va)
            ks = kasm.apply(p, c4, "kihs", tinst(KIHS_H, mI), tsub(KIHS_C, mI), fx)
            ke = c4.st("simpld", [ks], tsub(tsub(k27d.KIHEX_C, {"E": "K", "N": k28k.NYKK}), mI))
            e1 = c4.st("simp1d", [ke], "( %s e. KEx /\\ %s e. KEx /\\ %s = %s )" % (H.IHm(J, va, vb), H.BK(J, va, vb), H.NY(J, va, vb, "m'"), tsub(k28k.NYKK, mI)))
            ihK = c4.st("simp1d", [e1], "%s e. KEx" % H.IHm(J, va, vb))
            ihC = c4.st("simprd", [ks], CL(H.IHm(J, va, vb), "( %s +o %s )" % (K, vb)))
            r = c4.st("jca", [ihK, ihC], "( %s e. KEx /\\ %s )" % (H.IHm(J, va, vb), CL(H.IHm(J, va, vb), "( %s +o %s )" % (K, vb))))
            return p.st("ex", [r], "( %s -> %s )" % (c3.H, MKCK(va, vb)))
        return ral_intro(p, c2, "r", vb, "_om", lambda r: MKCK(va, r), pr)
    mkc = ral_intro(p, c, "e", va, F_, lambda e: "A. r e. _om %s" % MKCK(e, "r"), pe)
    MKCF = "A. e e. %s A. r e. _om %s" % (F_, MKCK("e", "r"))
    assert MKCF == tsub(MKC(F_), {"X": K})
    # the chain is closed (kclseq)
    CHJ, NRJ, RESJ = H.CHJ(J), H.NRJ(J), H.RESJ(J)
    mX = {"X": K, "N": F_}
    ccq = kasm.apply(p, c, "kclseq", tinst(KCLSEQ_H, mX), tsub(KCLSEQ_C, mX), {"%s e. _om" % K: kK, "(/) e. %s" % K: A.lt("(/)", K), "%s e. _om" % F_: sF, MKCF: mkc})
    assert tsub(KCLSEQ_C, mX) == CL(CHJ, K)
    # kmnr
    MKb = lambda e, r: "( -. %s -> %s e. KEx )" % (H.NOREC(J, e), H.IHm(J, e, r))
    im = p.st("imim2i", [p.st("simpl", [], "( ( %s e. KEx /\\ %s ) -> %s e. KEx )" % (H.IHm(J, "e", "r"), CL(H.IHm(J, "e", "r"), "( %s +o r )" % K), H.IHm(J, "e", "r")))],
               "( %s -> %s )" % (MKCK("e", "r"), MKb("e", "r")))
    mk = c.st("syl", [mkc, p.st("ralimi", [p.st("ralimi", [im], "( A. r e. _om %s -> A. r e. _om %s )" % (MKCK("e", "r"), MKb("e", "r")))], "( %s -> %s )" % (MKCF, k27a.MK(F_)))], k27a.MK(F_))
    fk = {"J e. _om": jo, "%s e. KEx" % Cs(J): sC, "%s e. _om" % F_: sF, "%s e. _om" % Ks(J): sK, KPS(Cs(J), NJ): kpC, SPA(Bs(J), Qq): gx["spB"], k27a.MK(F_): mk}
    kmr = kasm.apply(p, c, "kmnr", k27e.KMNR_H, k27e.KMNR_C, fk)
    RC1 = k27e.RC1
    M1 = "( %s e. _om /\\ %s e. KEx /\\ %s )" % (NRJ, CHJ, KPS(CHJ, NRJ))
    M2 = "( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % (RESJ, RC1, H.MNRk(J))
    m1, m2 = c.st("simp1d", [kmr], M1), c.st("simp2d", [kmr], M2)
    nrO, chK, kpCH = c.st("simp1d", [m1], "%s e. _om" % NRJ), c.st("simp2d", [m1], "%s e. KEx" % CHJ), c.st("simp3d", [m1], KPS(CHJ, NRJ))
    resK, rc1K = c.st("simp1d", [m2], "%s e. KEx" % RESJ), c.st("simp2d", [m2], "%s e. KEx" % RC1)
    A.labs[NRJ] = nrO
    # the chain's binder types
    tch = c.st("mpbid", [ccq, kcltel_at(p, c, CHJ, chK, NRJ, nrO, kpCH, K, kK)], TELR(CHJ, K, NRJ))
    DMC = "A. o e. %s %s" % (NRJ, CL(DM(CHJ, "o"), "( %s +o o )" % K))
    dmc = c.st("simpld", [tch], DMC)
    # the body: the motive at the codomain's arguments and at the constructor applied to the fields
    KN = "( %s +o %s )" % (K, NRJ)
    kKN = A.mem(KN)
    bLK = bdex_at(p, c, L_, ljK, F_, sF, kpL)
    X1 = LIFT(BL, NRJ, "(/)")
    x1K = c.st("syl3anc", [bLK, nrO, z0, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (BL, NRJ, X1))], "%s e. KEx" % X1)
    cx0 = c.st("syl3anc", [c.st("jca", [bLK, nrO], "( %s e. KEx /\\ %s e. _om )" % (BL, NRJ)), c.st("jca", [z0, kK], "( (/) e. _om /\\ %s e. _om )" % K), clB,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (BL, NRJ, K, CL(BL, K), CL(X1, "( %s +o %s )" % (NRJ, K))))],
               CL(X1, "( %s +o %s )" % (NRJ, K)))
    cx1 = cl_depth(p, c, X1, "( %s +o %s )" % (NRJ, K), KN, A.eq("( %s +o %s )" % (NRJ, K), KN), cx0)
    LQ = lambda x: LIFT(x, NRJ, "(/)")
    SPC = "( A. o e. %s ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s ) /\\ ( %s KSp %s ) = %s )" % (Qq, X1, X1, LQ("( %s KAg o )" % BL), X1, Qq, LQ("( %s KSp %s )" % (BL, Qq)))
    sp = c.st("simpld", [c.st("syl2anc", [c.st("jca", [nrO, z0], "( %s e. _om /\\ (/) e. _om )" % NRJ), c.st("3jca", [bLK, sQ, spa], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BL, Qq, SPA(BL, Qq))),
                                          p.st("kspls", [], "( ( ( %s e. _om /\\ (/) e. _om ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (NRJ, BL, Qq, SPA(BL, Qq), SPC))], SPC)],
                  "A. o e. %s ( ( 1st ` ( %s KSp o ) ) = 3o /\\ ( %s KAg o ) = %s )" % (Qq, X1, X1, LQ("( %s KAg o )" % BL)))
    B3 = "( 1st ` ( %s KSp o ) ) = 3o" % X1
    BG = "( %s KAg o ) = %s" % (X1, LQ("( %s KAg o )" % BL))
    spX = c.st("syl", [sp, p.st("ralimi", [p.st("simpl", [], "( ( %s /\\ %s ) -> %s )" % (B3, BG, B3))], "( A. o e. %s ( %s /\\ %s ) -> %s )" % (Qq, B3, BG, SPA(X1, Qq)))], SPA(X1, Qq))
    HDn = "( ( %s +o %s ) +o %s )" % (F_, J, NRJ)
    hd = "<. (/) , %s >." % HDn
    crs = kclrs_at(p, c, X1, x1K, Qq, sQ, spX, hd, ex_bv(p, c, HDn, A.mem(HDn)), KN, kKN, cx1, cl_bv(p, c, HDn, KN, A.lt(HDn, KN), kKN))
    ICp = "<. 2o , <. %s , %s >. >." % (Ks(J), USp)
    kcK = ex_co(p, c, Ks(J), sK)
    S1 = "suc %s" % HDn
    in1 = kclba_at(p, c, ICp, kcK, Pp, sP, S1, A.mem(S1), KN, kKN, cl_co(p, c, Ks(J), USp, KN, kKN), A.le("( %s +o %s )" % (S1, Pp), KN))
    B1 = BA18(ICp, Pp, S1)
    in2 = kclba_at(p, c, B1, ex_ba(p, c, ICp, kcK, Pp, sP, S1, A.mem(S1)), F_, sF, NRJ, nrO, KN, kKN, in1, A.le("( %s +o %s )" % (NRJ, F_), KN))
    MAJ = BA18(B1, F_, NRJ)
    RSX = RS(X1, Qq, hd)
    assert RESJ == "<. 3o , <. %s , %s >. >." % (RSX, MAJ), RESJ[:200]
    cres = c.st("mpbird", [c.st("jca", [crs, in2], "( %s /\\ %s )" % (CL(RSX, KN), CL(MAJ, KN))), node_split(p, c, "3o", RSX, MAJ, KN, kKN, vx(p, RSX), vx(p, MAJ))], CL(RESJ, KN))
    # assemble
    assert RC1 == RC(CHJ, NRJ, RESJ) and H.MNRk(J) == RC(L_, F_, RC1)
    r1 = kclrc_at(p, c, CHJ, chK, NRJ, nrO, kpCH, RESJ, resK, K, kK)
    crc1 = c.st("mpbird", [c.st("jca", [dmc, cres], "( %s /\\ %s )" % (DMC, CL(RESJ, KN))), r1], CL(RC1, K))
    r2 = kclrc_at(p, c, L_, ljK, F_, sF, kpL, RC1, rc1K, I1, iL)
    cm = c.st("mpbird", [c.st("jca", [dms, crc1], "( %s /\\ %s )" % (DMS, CL(RC1, K))), r2], CL(H.MNRk(J), I1))
    c.st("jca", [c.st("simp3d", [m2], "%s e. KEx" % H.MNRk(J)), cm], KCLMNR_C)
    p.done()


# ------------------------------------------------------------------ kclrtg , kclrtr
import k27f
GM, RTG, CHG, PITG, HDG_t, GG = k27f.GM, k27f.RTG, k27f.CHG, k27f.PITG, k27f.HDG_t, k27f.GG
As = k16b.As
CLG = "A. k e. %s %s" % (Mm, CL(GM("k"), "( suc %s +o k )" % Pp))
KCLRTG_H = (HDG_t, (CL(As, "(/)"), CLG))
KCLRTG_C = CL(RTG, "(/)")


def _rt_factsg():
    src = inspect.getsource(k16d.rt_facts)
    src = src.replace("def rt_facts(p, c):", "def rt_factsg(p, c):", 1)
    old = 'kr = c.st("syl", [g(tstr(HD_t)), p.st("krtsh", [], "( %s -> %s )" % (tstr(HD_t), RO))], RO)'
    assert old in src
    src = src.replace(old, 'kr = c.st("syl", [g(tstr(HDG_t)), p.st("krtgsh", [], "( %s -> %s )" % (tstr(HDG_t), RO))], RO)', 1)
    ns = dict(vars(k16d))
    ns.update(RTp=RTG, CH=CHG, PIT=PITG, MNkk=GM, HDG_t=HDG_t)
    exec(src, ns)
    return ns["rt_factsg"]


def _src_kclrtg():
    src = inspect.getsource(k18b.gen_kclrt)
    src = src.replace("def gen_kclrt():", "def gen_kclrtg():", 1)
    a = src[src.index('    p = P("kclrt"'):src.index("    c = Ctx(p, KCLRT_H)")]
    src = src.replace(a, '    p = P("kclrtg", "The type of a recursor with minor premises ` ( G ` k ) ` of a declaration whose type is closed is closed when each minor premise ` k ` is closed below ` P + 1 + k ` .")\n', 1)
    src = src.replace("    c = Ctx(p, KCLRT_H)", "    c = Ctx(p, KCLRTG_H)", 1)
    src = src.replace("    f = rt_facts(p, c)", "    f = rt_factsg(p, c)", 1)
    old = '    clA, clCs = g(CL(As, "(/)")), g(CLH[1])'
    assert old in src
    src = src.replace(old, '    clA, clCs = g(CL(As, "(/)")), g(CLG)', 1)
    a = src.index("        cla = rsp_at(p, c2, \"j'\", \"a\"")
    b = src.index("        return c2.st(\"mpbird\", [m, cl_eq(")
    src = src[:a] + '        m = rsp_at(p, c2, "k", "a", Mm, lambda k: CL(MNk(k), "( %s +o %s )" % (SP, k)), up(p, clCs, CLG, ch), aM)\n' + src[b:]
    a = src.index('    kr = c.st("syl", [sD, p.st("krtp"')
    src = src[:a] + "    p.done()\n"
    return src


def gen_kclrtg():
    ns = dict(vars(k18b))
    ns.update(RTp=RTG, CH=CHG, PIT=PITG, MNk=GM, KCLRTG_H=KCLRTG_H, CLG=CLG, rt_factsg=_rt_factsg())
    exec(_src_kclrtg(), ns)
    ns["gen_kclrtg"]()


MNRF = k27f.MNRF
TBg = lambda x: trep(x, "G", MNRF)
RTG2 = TBg(RTG)
SPKA = "A. j' e. %s %s" % (Mm, tinst(SPKp, {"J": "j'"}))
CLHL = list(leaves(k18b.CLH))
KCLRTR_L = HDL + [G3R, SPKA] + CLHL
KCLRTR_H = grp(KCLRTR_L)
KCLRTR_C = "( %s /\\ %s )" % (TBg(GG), CL(RTG2, "(/)"))


def gen_kclrtr():
    p = P("kclrtr", "The type of the recursor with induction hypotheses, the recursor type with minor premises ` MNRF ` , of a declaration whose type and constructor types are closed is closed, and its minor premises are expressions.")
    c = Ctx(p, KCLRTR_H)
    g = c.get
    sM = g("%s e. _om" % Mm)
    tok = set(tstr(c.t).split()) | set(tstr(KCLMNR_H).split()) | set(KCLMNR_C.split()) | set(MNRF.split())
    va = pick(tok)[0]
    MN = lambda k: "( %s ` %s )" % (MNRF, k)
    BOD = lambda k: "( %s e. KEx /\\ %s )" % (MN(k), CL(MN(k), "( suc %s +o %s )" % (Pp, k)))

    def pm(c2):
        ch = [c.H, c2.H]
        aM = c2.get("%s e. %s" % (va, Mm))
        ao = k16d.elnn_l(p, c2, va, aM, Mm, up(p, sM, "%s e. _om" % Mm, ch))
        mJ = {"J": va}
        fx = {"%s e. %s" % (va, Mm): aM,
              tinst(SPKp, mJ): rsp_at(p, c2, "j'", va, Mm, lambda j: tinst(SPKp, {"J": j}), up(p, g(SPKA), SPKA, ch), aM),
              CL(Cs(va), "(/)"): rsp_at(p, c2, "j'", va, Mm, lambda j: CL(Cs(j), "(/)"), up(p, g(CLHL[1]), CLHL[1], ch), aM)}
        km = kasm.apply(p, c2, "kclmnr", tinst(KCLMNR_H, mJ), tsub(KCLMNR_C, mJ), fx)
        fv = p.st("fvmpt", [p.st("!cong", [], "( a' = %s -> %s = %s )" % (va, H.MNRk("a'"), H.MNRk(va))), p.st("eqid", [], "%s = %s" % (MNRF, MNRF)), p.st("fvex", [], "%s e. _V" % H.MNRk(va))],
                    "( %s e. _om -> %s = %s )" % (va, MN(va), H.MNRk(va)))
        e = c2.st("syl", [ao, fv], "%s = %s" % (MN(va), H.MNRk(va)))
        mk = c2.st("eqeltrd", [e, c2.st("simpld", [km], "%s e. KEx" % H.MNRk(va))], "%s e. KEx" % MN(va))
        cm = c2.st("mpbird", [c2.st("simprd", [km], CL(H.MNRk(va), "( suc %s +o %s )" % (Pp, va))), k18a.cl_eq(p, c2, e, MN(va), H.MNRk(va), "( suc %s +o %s )" % (Pp, va))],
                   CL(MN(va), "( suc %s +o %s )" % (Pp, va)))
        return c2.st("jca", [mk, cm], BOD(va))
    al = ral_intro(p, c, "k", va, Mm, BOD, pm)
    gg = c.st("syl", [al, p.st("ralimi", [p.st("simpl", [], "( %s -> %s e. KEx )" % (BOD("k"), MN("k")))], "( A. k e. %s %s -> %s )" % (Mm, BOD("k"), TBg(GG)))], TBg(GG))
    cg = c.st("syl", [al, p.st("ralimi", [p.st("simpr", [], "( %s -> %s )" % (BOD("k"), CL(MN("k"), "( suc %s +o k )" % Pp)))], "( A. k e. %s %s -> %s )" % (Mm, BOD("k"), TBg(CLG)))], TBg(CLG))
    fx = {TBg(GG): gg, TBg(CLG): cg}
    cr = kasm.apply(p, c, "kclrtg", tinst(KCLRTG_H, {"G": MNRF}), TBg(KCLRTG_C), fx)
    c.st("jca", [gg, cr], KCLRTR_C)
    p.done()

if __name__ == "__main__":
    gen_kclih()
    gen_kihs()
    gen_kclseq()
    gen_kclmnr()
    gen_kclrtg()
    gen_kclrtr()
    open("k30y.msrc", "w").write("\n".join(kh.L) + "\n")
