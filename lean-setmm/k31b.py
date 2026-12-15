#!/usr/bin/env python3
"""Step 4b (k31, the rule terms with recursive calls), second part: the
names of the minor premises and of the recursor type with induction
hypotheses ( k19b with the k30 terms ).  ` knmih ` : the induction
hypothesis of a recursive field mentions only the names of the field's
domain; ` kihn ` : the same from the declaration's shape ( k28k's
` kihk ` ); ` knmseq ` : the chain of induction hypotheses; ` knmmnr ` :
minor premise ` J ` ; ` knmrtg ` : a recursor type with minor premises
` ( G ` k ) ` ; ` knmrtr ` : at ` MNRF ` .  Writes k31b.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, trep, rw
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, RS, LIFT, INSL, SPA
from k16b import HD_t, GC, GCo, Pp, Qq, Mm, Cs, Fs, Ks, Bs, Cp, Lj, USp, KLO, kmn_at, Is, As
import k16b
import k16d
import k19a
import k19b
from k19a import NM, NMv, PM, nm_eq, nm_split, knmtel_at, knmrc_at, knmba_at, knmrs_at, NTELR
from k19b import nm_insl, nm_lift, nm_bv, nm_co
from k18b import vx, ex_co, ex_ba, ex_bv
import k27a
import k27d
import k27e
import k27f
import k27h as H
import k28k
import k30o
import k30y
from k30y import HDL, G3R, SPKp, RPJ, J, fJ, gc_facts, pick, MNRF, TBg
from karith import Arith

grp = k30o.grp
MS = "M e. %s" % PM


# ------------------------------------------------------------------ knmih
DMLE, IHE, BKE, NYE = k27d.DMLE, k27d.IHE, k27d.BKE, k27d.NYE
KNMIH_H = (k27d.KIHEX_H, (MS, NM(DMLE, "M")))
KNMIH_C = NM(IHE, "M")


def _tail_knmih(p, c, v):
    from k18a import BA as BA18
    g = c.get
    sMM, nD = g(MS), g(NM(DMLE, "M"))
    sN, sQ, z0 = v["sN"], v["sQ"], v["z0"]
    LS = "( %s +o R )" % H.SB(fJ, "E")
    nB = nm_lift(p, c, DMLE, v["dK"], LS, v["lso"], "(/)", z0, "M", sMM, nD)
    bkK, kpB, bdK, spB, codN, CODN = v["bkK"], v["kpB"], v["bdK"], v["spB"], v["codN"], v["CODN"]
    tel = c.st("mpbid", [nB, knmtel_at(p, c, BKE, bkK, "N", sN, kpB, "M", sMM)], NTELR(BKE, "M", "N"))
    DMS = "A. o e. N %s" % NM(DM(BKE, "o"), "M")
    dms = c.st("simpld", [tel], DMS)
    nb = c.st("simprd", [tel], NM(BD(BKE, "N"), "M"))
    HD = v["HD"]
    nrs = knmrs_at(p, c, BD(BKE, "N"), bdK, Qq, sQ, spB, "<. (/) , %s >." % HD, v["hdK"], "M", sMM, nb, nm_bv(p, c, HD, "M", sMM))
    FLX = "<. (/) , %s >." % v["FL"]
    RSN, BAN = v["RSN"], v["BAN"]
    assert BAN == BA18(FLX, "N", "(/)")
    nba = knmba_at(p, c, FLX, v["flK"], "N", sN, "(/)", z0, "M", sMM, nm_bv(p, c, v["FL"], "M", sMM))
    ncod = c.st("mpbird", [c.st("jca", [nrs, nba], "( %s /\\ %s )" % (NM(RSN, "M"), NM(BAN, "M"))), nm_split(p, c, "3o", RSN, BAN, "M", sMM, vx(p, RSN), vx(p, BAN))], NM(CODN, "M"))
    IHN = RC(BKE, "N", CODN)
    rc = knmrc_at(p, c, BKE, bkK, "N", sN, kpB, CODN, codN, "M", sMM)
    nn = c.st("mpbird", [c.st("jca", [dms, ncod], "( %s /\\ %s )" % (DMS, NM(CODN, "M"))), rc], NM(IHN, "M"))
    assert trep(IHE, NYE, "N") == IHN
    ie = c.st("syl", [v["nye"], p.st("!cong", [], "( %s = N -> %s = %s )" % (NYE, IHE, IHN))], "%s = %s" % (IHE, IHN))
    c.st("mpbird", [nn, nm_eq(p, c, ie, IHE, IHN, "M")], KNMIH_C)


def gen_knmih():
    src = inspect.getsource(k27d.gen_kihex)
    src = src.replace("def gen_kihex():", "def gen_knmih():", 1)
    a = src[src.index('    p = P("kihex"'):src.index("    c = Ctx(p, KIHEX_H)")]
    src = src.replace(a, '    p = P("knmih", "The induction hypothesis of a recursive field ` E ` in minor premise ` J ` of ` df-krtr ` mentions only the names that the field\'s domain mentions.")\n', 1)
    src = src.replace("    c = Ctx(p, KIHEX_H)", "    c = Ctx(p, KNMIH_H)", 1)
    i = src.rindex("    p.done()")
    src = src[:i] + "    _tail_knmih(p, c, locals())\n" + src[i:]
    ns = dict(vars(k27d))
    ns.update({"KNMIH_H": KNMIH_H, "_tail_knmih": _tail_knmih})
    exec(src, ns)
    ns["gen_knmih"]()


# ------------------------------------------------------------------ kihn
KIHN_L = HDL + [G3R, "J e. %s" % Mm, SPKp, "K e. %s" % RPJ, "K e. %s" % fJ, "R e. _om", MS, NM(H.DML(J, "K"), "M")]
KIHN_H = grp(KIHN_L)
KIHN_C = "( %s /\\ %s )" % (tsub(k27d.KIHEX_C, {"E": "K", "N": k28k.NYKK}), NM(H.IHm(J, "K", "R"), "M"))


def gen_kihn():
    src = k30y._src_kihs()
    src = src.replace("def gen_kihs():", "def gen_kihn():", 1)
    old = src[src.index('    p = P("kihs"'):src.index("    c = Ctx(p, KIHS_H)")]
    src = src.replace(old, '    p = P("kihn", "The induction hypothesis of recursive field ` K ` of constructor ` J ` in a minor premise of ` df-krtr ` is an expression of ` kihex ` \'s shape, which mentions only the names that the field\'s domain mentions.")\n', 1)
    src = src.replace("    c = Ctx(p, KIHS_H)", "    c = Ctx(p, KIHN_H)", 1)
    old = '_cl = kasm.apply(p, c, "kclih", tinst(KCLIH_H, mE), tsub(KCLIH_C, mE), _f2)'
    assert old in src
    src = src.replace(old, '_cl = kasm.apply(p, c, "knmih", tinst(KNMIH_H, mE), tsub(KNMIH_C, mE), _f2)', 1)
    src = src.replace("c.st(\"jca\", [ke, _cl], KIHS_C)", "c.st(\"jca\", [ke, _cl], KIHN_C)", 1)
    ns = dict(vars(k28k))
    ns.update({"KIHN_H": KIHN_H, "KIHN_C": KIHN_C, "KNMIH_H": KNMIH_H, "KNMIH_C": KNMIH_C, "k30u": k30y.k30u, "pick": pick, "GC": GC, "tstr": tstr,
               "gc_facts": gc_facts, "NJ": "( %s +o %s )" % (Pp, fJ)})
    exec(src, ns)
    ns["gen_kihn"]()


# ------------------------------------------------------------------ knmseq
SQF, CHF, RR, NOREC, IHm, PIN, B0, S0, SEQF = H.SQF, H.CHF, H.RR, H.NOREC, H.IHm, H.PIN, H.B0, H.S0, H.SEQF
XK = k27a.XK
MKNb = lambda e, r: "( -. %s -> ( %s e. KEx /\\ %s ) )" % (NOREC(J, e), IHm(J, e, r), NM(IHm(J, e, r), "M"))
MKN = lambda m: "A. e e. %s A. r e. _om %s" % (m, MKNb("e", "r"))
PHN = lambda m: "( %s -> ( %s -> %s ) )" % (MS, MKN(m), NM(CHF(J, m), "M"))
KNMSEQ_H = (MS, ("N e. _om", MKN("N")))
KNMSEQ_C = NM(CHF(J, "N"), "M")
assert "M" not in IHm(J, "e", "r").split() and "M" not in SQF(J, "n").split()


def gen_knmseq():
    p = P("knmseq", "The chain of induction hypotheses of minor premise ` J ` after ` N ` fields mentions only names in ` M ` when each induction hypothesis does.")
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PHN("m"), PHN(v))) for v in ("(/)", "n", "suc n", "N")]
    MK = k27a.MK
    s0 = p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQF(J), SEQF(J)))], "( %s e. _V -> %s = %s )" % (S0, SQF(J, "(/)"), S0))
    s0b = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % S0), s0], "%s = %s" % (SQF(J, "(/)"), S0))
    o2 = p.st("op2nd", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % B0)], "( 2nd ` %s ) = %s" % (S0, B0))
    ch0 = p.st("eqtri", [p.st("fveq2i", [s0b], "%s = ( 2nd ` %s )" % (CHF(J, "(/)"), S0)), o2], "%s = %s" % (CHF(J, "(/)"), B0))
    c0 = Ctx(p, MS)
    nb0 = nm_bv(p, c0, "(/)", "M", c0.get(MS))
    nc0 = c0.st("mpbird", [nb0, nm_eq(p, c0, c0.st("a1i", [ch0], "%s = %s" % (CHF(J, "(/)"), B0)), CHF(J, "(/)"), B0, "M")], NM(CHF(J, "(/)"), "M"))
    base = c0.st("a1d", [nc0], "( %s -> %s )" % (MKN("(/)"), NM(CHF(J, "(/)"), "M")))
    c = Ctx(p, (("n e. _om", PHN("n")), (MS, MKN("suc n"))))
    sn, mk1, sMM = c.get("n e. _om"), c.get(MKN("suc n")), c.get(MS)
    mkn = c.st("mpd", [mk1, c.st("a1i", [p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (MKN("suc n"), MKN("n")))],
                                                    "( %s -> %s )" % (MKN("suc n"), MKN("n")))], "( %s -> %s )" % (MKN("suc n"), MKN("n")))], MKN("n"))
    ih = c.st("mpd", [mkn, c.st("mpd", [sMM, c.get(PHN("n"))], "( %s -> %s )" % (MKN("n"), NM(CHF(J, "n"), "M")))], NM(CHF(J, "n"), "M"))
    A_, B_ = lambda e, r: "%s e. KEx" % IHm(J, e, r), lambda e, r: NM(IHm(J, e, r), "M")
    MKb = lambda e, r: "( -. %s -> %s e. KEx )" % (NOREC(J, e), IHm(J, e, r))
    im = p.st("imim2i", [p.st("simpl", [], "( ( %s /\\ %s ) -> %s )" % (A_("e", "r"), B_("e", "r"), A_("e", "r")))], "( %s -> %s )" % (MKNb("e", "r"), MKb("e", "r")))
    r1 = p.st("ralimi", [im], "( A. r e. _om %s -> A. r e. _om %s )" % (MKNb("e", "r"), MKb("e", "r")))
    r2 = p.st("ralimi", [r1], "( %s -> %s )" % (MKN("n"), MK("n")))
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
    c1 = Ctx(p, (c.t, NOREC(J, "n")))
    ch1 = [c.H, c1.H]
    t1 = c1.st("syl", [c1.get(NOREC(J, "n")), p.st("iftrue", [], "( %s -> %s = %s )" % (NOREC(J, "n"), St, Sn))], "%s = %s" % (St, Sn))
    e1 = c1.st("eqtrd", [up(p, fs, "%s = %s" % (SQF(J, "suc n"), St), ch1), t1], "%s = %s" % (SQF(J, "suc n"), Sn))
    q1 = c1.st("fveq2d", [e1], "%s = %s" % (CH1, CHn))
    g1 = c1.st("mpbird", [up(p, ih, NM(CHn, "M"), ch1), nm_eq(p, c1, q1, CH1, CHn, "M")], NM(CH1, "M"))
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
    al = rsp_at(p, c2, "e", "n", "suc n", lambda e: "A. r e. _om %s" % MKNb(e, "r"), L(mk1, MKN("suc n")), nsn)
    al2 = rsp_at(p, c2, "r", RRn, "_om", lambda r: MKNb("n", r), al, rro2)
    ihc = c2.st("mpd", [nr, al2], "( %s e. KEx /\\ %s )" % (IHn, NM(IHn, "M")))
    ihK, ihN = c2.st("simpld", [ihc], "%s e. KEx" % IHn), c2.st("simprd", [ihc], NM(IHn, "M"))
    bk = c2.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)], "%s e. KEx" % B0)
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (IHn, B0, IHn, B0, PX)
    pxK = c2.st("simp3d", [c2.st("syl2anc", [ihK, bk, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (IHn, B0, BIN))], BIN)], "%s e. KEx" % PX)
    sM2 = L(sMM, MS)
    npx = c2.st("mpbird", [c2.st("jca", [ihN, nm_bv(p, c2, "(/)", "M", sM2)], "( %s /\\ %s )" % (NM(IHn, "M"), NM(B0, "M"))), nm_split(p, c2, "5o", IHn, B0, "M", sM2, vx(p, IHn), vx(p, B0))], NM(PX, "M"))
    chK2, kpn2 = L(chK, "%s e. KEx" % CHn), L(kpn, KPS(CHn, RRn))
    tel = c2.st("mpbid", [L(ih, NM(CHn, "M")), knmtel_at(p, c2, CHn, chK2, RRn, rro2, kpn2, "M", sM2)], NTELR(CHn, "M", RRn))
    DMS = "A. o e. %s %s" % (RRn, NM(DM(CHn, "o"), "M"))
    dms = c2.st("simpld", [tel], DMS)
    rc = knmrc_at(p, c2, CHn, chK2, RRn, rro2, kpn2, PX, pxK, "M", sM2)
    nc2 = c2.st("mpbird", [c2.st("jca", [dms, npx], "( %s /\\ %s )" % (DMS, NM(PX, "M"))), rc], NM(CH2, "M"))
    g2 = c2.st("mpbird", [nc2, nm_eq(p, c2, q2, CH1, CH2, "M")], NM(CH1, "M"))
    gg = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (c.H, NM(CH1, "M")))
    s1 = p.st("ex", [gg], "( ( n e. _om /\\ %s ) -> ( ( %s /\\ %s ) -> %s ) )" % (PHN("n"), MS, MKN("suc n"), NM(CH1, "M")))
    s2 = p.st("expd", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PHN("n"), PHN("suc n")))
    stp = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PHN("n"), PHN("suc n")))
    fin = p.st("finds", f + [base, stp], "( N e. _om -> %s )" % PHN("N"))
    cf = Ctx(p, KNMSEQ_H)
    x = cf.st("mpd", [cf.get(MS), cf.st("syl", [cf.get("N e. _om"), fin], PHN("N"))], "( %s -> %s )" % (MKN("N"), KNMSEQ_C))
    cf.st("mpd", [cf.get(MKN("N")), x], KNMSEQ_C)
    p.done()



# ------------------------------------------------------------------ knmmnr
KNMMNR_L = HDL + [G3R, "J e. %s" % Mm, SPKp, MS, NM(Cs(J), "M"), "%s e. M" % Ks(J)]
KNMMNR_H = grp(KNMMNR_L)
KNMMNR_C = "( %s e. KEx /\\ %s )" % (H.MNRk(J), NM(H.MNRk(J), "M"))


def gen_knmmnr():
    from k17c import kdminsl_at, bdex_at
    from k18a import BA as BA18
    p = P("knmmnr", "Minor premise ` J ` of the recursor with induction hypotheses is an expression that mentions only the names of the constructor's type and the constructor's name.")
    c = Ctx(p, KNMMNR_H)
    g = c.get
    sP, sQ, sM, jM, sMM, nC, kM = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("J e. %s" % Mm), g(MS), g(NM(Cs(J), "M")), g("%s e. M" % Ks(J))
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
    nCp = nm_insl(p, c, Cs(J), sC, "M", sMM, nC)
    nbd = c.st("simprd", [c.st("mpbid", [nCp, knmtel_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"], "M", sMM)], NTELR(Cp(J), "M", Pp))], NM(BD(Cp(J), Pp), "M"))
    bcK = bdex_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"])
    nL = nm_lift(p, c, BD(Cp(J), Pp), bcK, "suc %s" % J, A.mem("suc %s" % J), "(/)", z0, "M", sMM, nbd)
    assert L_ == LIFT(BD(Cp(J), Pp), "suc %s" % J, "(/)")
    tv = c.st("mpbid", [nL, knmtel_at(p, c, L_, ljK, F_, sF, kpL, "M", sMM)], NTELR(L_, "M", F_))
    DMS = "A. o e. %s %s" % (F_, NM(DM(L_, "o"), "M"))
    dms = c.st("simpld", [tv], DMS)
    nB = c.st("simprd", [tv], NM(BL, "M"))
    tok = set(tstr(c.t).split()) | set(tstr(KIHN_H).split()) | set(KIHN_C.split())
    va, vb = pick(tok, 2)
    MKCK = lambda e, r: MKNb(e, r)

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
            dma = rsp_at(p, c4, "o", va, F_, lambda o: NM(DM(L_, o), "M"), L4(dms, DMS), aF4)
            mI = {"K": va, "R": vb}
            fx = {"%s e. %s" % (va, RPJ): aR, "%s e. %s" % (va, fJ): aF4, "%s e. _om" % vb: up(p, bO, "%s e. _om" % vb, [c3.H, c4.H]), NM(H.DML(J, va), "M"): dma}
            ks = kasm.apply(p, c4, "kihn", tinst(KIHN_H, mI), tsub(KIHN_C, mI), fx)
            ke = c4.st("simpld", [ks], tsub(tsub(k27d.KIHEX_C, {"E": "K", "N": k28k.NYKK}), mI))
            e1 = c4.st("simp1d", [ke], "( %s e. KEx /\\ %s e. KEx /\\ %s = %s )" % (H.IHm(J, va, vb), H.BK(J, va, vb), H.NY(J, va, vb, "m'"), tsub(k28k.NYKK, mI)))
            ihK = c4.st("simp1d", [e1], "%s e. KEx" % H.IHm(J, va, vb))
            ihN = c4.st("simprd", [ks], NM(H.IHm(J, va, vb), "M"))
            r = c4.st("jca", [ihK, ihN], "( %s e. KEx /\\ %s )" % (H.IHm(J, va, vb), NM(H.IHm(J, va, vb), "M")))
            return p.st("ex", [r], "( %s -> %s )" % (c3.H, MKCK(va, vb)))
        return ral_intro(p, c2, "r", vb, "_om", lambda r: MKCK(va, r), pr)
    mkc = ral_intro(p, c, "e", va, F_, lambda e: "A. r e. _om %s" % MKCK(e, "r"), pe)
    MKF = MKN(F_)
    CHJ, NRJ, RESJ = H.CHJ(J), H.NRJ(J), H.RESJ(J)
    nsq = kasm.apply(p, c, "knmseq", tinst(KNMSEQ_H, {"N": F_}), tsub(KNMSEQ_C, {"N": F_}), {"%s e. _om" % F_: sF, MKF: mkc})
    MKb = lambda e, r: "( -. %s -> %s e. KEx )" % (H.NOREC(J, e), H.IHm(J, e, r))
    im = p.st("imim2i", [p.st("simpl", [], "( ( %s e. KEx /\\ %s ) -> %s e. KEx )" % (H.IHm(J, "e", "r"), NM(H.IHm(J, "e", "r"), "M"), H.IHm(J, "e", "r")))],
               "( %s -> %s )" % (MKCK("e", "r"), MKb("e", "r")))
    mk = c.st("syl", [mkc, p.st("ralimi", [p.st("ralimi", [im], "( A. r e. _om %s -> A. r e. _om %s )" % (MKCK("e", "r"), MKb("e", "r")))], "( %s -> %s )" % (MKF, k27a.MK(F_)))], k27a.MK(F_))
    fk = {"J e. _om": jo, "%s e. KEx" % Cs(J): sC, "%s e. _om" % F_: sF, "%s e. _om" % Ks(J): sK, KPS(Cs(J), NJ): kpC, SPA(Bs(J), Qq): gx["spB"], k27a.MK(F_): mk}
    kmr = kasm.apply(p, c, "kmnr", k27e.KMNR_H, k27e.KMNR_C, fk)
    RC1 = k27e.RC1
    M1 = "( %s e. _om /\\ %s e. KEx /\\ %s )" % (NRJ, CHJ, KPS(CHJ, NRJ))
    M2 = "( %s e. KEx /\\ %s e. KEx /\\ %s e. KEx )" % (RESJ, RC1, H.MNRk(J))
    m1, m2 = c.st("simp1d", [kmr], M1), c.st("simp2d", [kmr], M2)
    nrO, chK, kpCH = c.st("simp1d", [m1], "%s e. _om" % NRJ), c.st("simp2d", [m1], "%s e. KEx" % CHJ), c.st("simp3d", [m1], KPS(CHJ, NRJ))
    resK, rc1K = c.st("simp1d", [m2], "%s e. KEx" % RESJ), c.st("simp2d", [m2], "%s e. KEx" % RC1)
    A.labs[NRJ] = nrO
    tch = c.st("mpbid", [nsq, knmtel_at(p, c, CHJ, chK, NRJ, nrO, kpCH, "M", sMM)], NTELR(CHJ, "M", NRJ))
    DMC = "A. o e. %s %s" % (NRJ, NM(DM(CHJ, "o"), "M"))
    dmc = c.st("simpld", [tch], DMC)
    bLK = bdex_at(p, c, L_, ljK, F_, sF, kpL)
    X1 = LIFT(BL, NRJ, "(/)")
    x1K = c.st("syl3anc", [bLK, nrO, z0, p.st("kliftex", [], "( ( %s e. KEx /\\ %s e. _om /\\ (/) e. _om ) -> %s e. KEx )" % (BL, NRJ, X1))], "%s e. KEx" % X1)
    nX1 = nm_lift(p, c, BL, bLK, NRJ, nrO, "(/)", z0, "M", sMM, nB)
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
    crs = knmrs_at(p, c, X1, x1K, Qq, sQ, spX, hd, ex_bv(p, c, HDn, A.mem(HDn)), "M", sMM, nX1, nm_bv(p, c, HDn, "M", sMM))
    ICp = "<. 2o , <. %s , %s >. >." % (Ks(J), USp)
    kcK = ex_co(p, c, Ks(J), sK)
    S1 = "suc %s" % HDn
    in1 = knmba_at(p, c, ICp, kcK, Pp, sP, S1, A.mem(S1), "M", sMM, nm_co(p, c, Ks(J), USp, "M", sMM, kM))
    B1 = BA18(ICp, Pp, S1)
    in2 = knmba_at(p, c, B1, ex_ba(p, c, ICp, kcK, Pp, sP, S1, A.mem(S1)), F_, sF, NRJ, nrO, "M", sMM, in1)
    MAJ = BA18(B1, F_, NRJ)
    RSX = RS(X1, Qq, hd)
    assert RESJ == "<. 3o , <. %s , %s >. >." % (RSX, MAJ)
    nres = c.st("mpbird", [c.st("jca", [crs, in2], "( %s /\\ %s )" % (NM(RSX, "M"), NM(MAJ, "M"))), nm_split(p, c, "3o", RSX, MAJ, "M", sMM, vx(p, RSX), vx(p, MAJ))], NM(RESJ, "M"))
    r1 = knmrc_at(p, c, CHJ, chK, NRJ, nrO, kpCH, RESJ, resK, "M", sMM)
    nrc1 = c.st("mpbird", [c.st("jca", [dmc, nres], "( %s /\\ %s )" % (DMC, NM(RESJ, "M"))), r1], NM(RC1, "M"))
    r2 = knmrc_at(p, c, L_, ljK, F_, sF, kpL, RC1, rc1K, "M", sMM)
    nm_ = c.st("mpbird", [c.st("jca", [dms, nrc1], "( %s /\\ %s )" % (DMS, NM(RC1, "M"))), r2], NM(H.MNRk(J), "M"))
    c.st("jca", [c.st("simp3d", [m2], "%s e. KEx" % H.MNRk(J)), nm_], KNMMNR_C)
    p.done()


# ------------------------------------------------------------------ knmrtg , knmrtr
GM, RTG, CHG, PITG, HDG_t, GG = k27f.GM, k27f.RTG, k27f.CHG, k27f.PITG, k27f.HDG_t, k27f.GG
NMG = "A. k e. %s %s" % (Mm, NM(GM("k"), "M"))
KNMRTG_H = (HDG_t, (MS, (NM(As, "M"), NMG), "%s e. M" % Is))
KNMRTG_C = NM(RTG, "M")


def gen_knmrtg():
    src = inspect.getsource(k19b.gen_knmrt)
    src = src.replace("def gen_knmrt():", "def gen_knmrtg():", 1)
    a = src[src.index('    p = P("knmrt"'):src.index("    c = Ctx(p, KNMRT_H)")]
    src = src.replace(a, '    p = P("knmrtg", "The type of a recursor with minor premises ` ( G ` k ) ` mentions only the names of the declaration\'s type, the type\'s name and the names the minor premises mention.")\n', 1)
    src = src.replace("    c = Ctx(p, KNMRT_H)", "    c = Ctx(p, KNMRTG_H)", 1)
    src = src.replace("    f = rt_facts(p, c)", "    f = rt_factsg(p, c)", 1)
    old = '    sMM, nA, nCs, iM, kMs = g("M e. %s" % PM), g(NM(As, "M")), g(NMH[1][1]), g("%s e. M" % Is), g(NMH[2][1])'
    assert old in src
    src = src.replace(old, '    sMM, nA, nCs, iM = g("M e. %s" % PM), g(NM(As, "M")), g(NMG), g("%s e. M" % Is)', 1)
    a = src.index("        na = rsp_at(p, c2, \"j'\", \"a\"")
    b = src.index("        return c2.st(\"mpbird\", [m, nm_eq(")
    src = src[:a] + '        m = rsp_at(p, c2, "k", "a", Mm, lambda k: NM(MNk(k), "M"), up(p, nCs, NMG, ch), aM)\n' + src[b:]
    a = src.index('    kr = c.st("syl", [sD, p.st("krtp"')
    src = src[:a] + "    p.done()\n"
    ns = dict(vars(k19b))
    ns.update(RTp=RTG, CH=CHG, PIT=PITG, MNk=GM, KNMRTG_H=KNMRTG_H, NMG=NMG, rt_factsg=k30y._rt_factsg())
    exec(src, ns)
    ns["gen_knmrtg"]()


NMHL = list(leaves(k19b.NMH))
KNMRTR_L = HDL + [G3R, k30y.SPKA] + NMHL
KNMRTR_H = grp(KNMRTR_L)
KNMRTR_C = "( %s /\\ %s )" % (TBg(GG), NM(k30y.RTG2, "M"))


def gen_knmrtr():
    p = P("knmrtr", "The type of the recursor with induction hypotheses, the recursor type with minor premises ` MNRF ` , mentions only the names of the declaration's type and constructor types, the type's name and the constructors' names.")
    c = Ctx(p, KNMRTR_H)
    g = c.get
    sM = g("%s e. _om" % Mm)
    tok = set(tstr(c.t).split()) | set(tstr(KNMMNR_H).split()) | set(KNMMNR_C.split()) | set(MNRF.split())
    va = pick(tok)[0]
    MN = lambda k: "( %s ` %s )" % (MNRF, k)
    BOD = lambda k: "( %s e. KEx /\\ %s )" % (MN(k), NM(MN(k), "M"))

    def pm(c2):
        ch = [c.H, c2.H]
        aM = c2.get("%s e. %s" % (va, Mm))
        ao = k16d.elnn_l(p, c2, va, aM, Mm, up(p, sM, "%s e. _om" % Mm, ch))
        mJ = {"J": va}
        fx = {"%s e. %s" % (va, Mm): aM,
              tinst(SPKp, mJ): rsp_at(p, c2, "j'", va, Mm, lambda j: tinst(SPKp, {"J": j}), up(p, g(k30y.SPKA), k30y.SPKA, ch), aM),
              NM(Cs(va), "M"): rsp_at(p, c2, "j'", va, Mm, lambda j: NM(Cs(j), "M"), up(p, g(NMHL[2]), NMHL[2], ch), aM),
              "%s e. M" % Ks(va): rsp_at(p, c2, "j'", va, Mm, lambda j: "%s e. M" % Ks(j), up(p, g(NMHL[4]), NMHL[4], ch), aM)}
        km = kasm.apply(p, c2, "knmmnr", tinst(KNMMNR_H, mJ), tsub(KNMMNR_C, mJ), fx)
        fv = p.st("fvmpt", [p.st("!cong", [], "( a' = %s -> %s = %s )" % (va, H.MNRk("a'"), H.MNRk(va))), p.st("eqid", [], "%s = %s" % (MNRF, MNRF)), p.st("fvex", [], "%s e. _V" % H.MNRk(va))],
                    "( %s e. _om -> %s = %s )" % (va, MN(va), H.MNRk(va)))
        e = c2.st("syl", [ao, fv], "%s = %s" % (MN(va), H.MNRk(va)))
        mk = c2.st("eqeltrd", [e, c2.st("simpld", [km], "%s e. KEx" % H.MNRk(va))], "%s e. KEx" % MN(va))
        cm = c2.st("mpbird", [c2.st("simprd", [km], NM(H.MNRk(va), "M")), nm_eq(p, c2, e, MN(va), H.MNRk(va), "M")], NM(MN(va), "M"))
        return c2.st("jca", [mk, cm], BOD(va))
    al = ral_intro(p, c, "k", va, Mm, BOD, pm)
    gg = c.st("syl", [al, p.st("ralimi", [p.st("simpl", [], "( %s -> %s e. KEx )" % (BOD("k"), MN("k")))], "( A. k e. %s %s -> %s )" % (Mm, BOD("k"), TBg(GG)))], TBg(GG))
    cg = c.st("syl", [al, p.st("ralimi", [p.st("simpr", [], "( %s -> %s )" % (BOD("k"), NM(MN("k"), "M")))], "( A. k e. %s %s -> %s )" % (Mm, BOD("k"), TBg(NMG)))], TBg(NMG))
    cr = kasm.apply(p, c, "knmrtg", tinst(KNMRTG_H, {"G": MNRF}), TBg(KNMRTG_C), {TBg(GG): gg, TBg(NMG): cg})
    c.st("jca", [gg, cr], KNMRTR_C)
    p.done()

if __name__ == "__main__":
    gen_knmih()
    gen_kihn()
    gen_knmseq()
    gen_knmmnr()
    gen_knmrtg()
    gen_knmrtr()
    open("k31b.msrc", "w").write("\n".join(kh.L) + "\n")
