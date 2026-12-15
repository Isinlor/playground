#!/usr/bin/env python3
"""Step 4c, M5 (k45, second part): the induction hypotheses of a mutual
block's minor premises are closed (k30y's ` kclih ` , ` kihs ` , ` kclseq `
for a mutual block).  ` kmclih ` : an induction hypothesis of a recursive
field ` E ` in minor premise ` J ` of ` df-kmrt ` is closed below the
parameters, the motives, the earlier minor premises, the fields and the
earlier induction hypotheses when the field's domain is closed below the
binders before it and its target's motive offset is below ` n `
( k41c's ` kmihex ` with the closedness of each part); ` kmihs ` : the same
from the declaration's shape alone ( k42k's ` kmihk ` with the target's
facts from ` FORM ` and ` TGF ` ); ` kmclseq ` : the chain of induction
hypotheses is closed when they are.  Writes k45b.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr, CL
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, trep, rw
from k13c import ral_intro, rsp_at
from k16a import BD, DM, RC, RS, LIFT
from k18a import kcltel_at, kclrc_at, kclba_at, kclrs_at, node_split, TELR, cl_eq
from k18b import vx, cl_depth, cl_bv
import k18a
import k41b
import k41c
import k41h as H
import k42h
import k42k
from k41h import Pp, NF, Fs, SB, MOFF
from karith import Arith

J = "J"
F_ = Fs(J)
I1 = "( ( %s +o %s ) +o %s )" % (Pp, NF, J)
KF = "( %s +o %s )" % (I1, F_)
DIH = lambda r: "( %s +o %s )" % (KF, r)


def pick(tok, n=1):
    """fresh setvar names outside tok ( o' , s' and v' are not declared in set.mm )"""
    import string
    cands = [x for x in list(string.ascii_lowercase) + [x + "'" for x in string.ascii_lowercase if x not in "osv"] if x not in tok]
    return cands[:n]


# ------------------------------------------------------------------ kmclih
DMLE, IHE, BKE, NYE, MO, Qq = k41c.DMLE, k41c.IHE, k41c.BKE, k41c.NYE, k41c.MO, k41c.Qq
IE = "( %s +o E )" % I1
KCLIH_H = (k41c.KIHEX_H, ("%s e. _om" % Pp, "%s e. _om" % NF), (CL(DMLE, IE), "%s e. %s" % (MO, NF)))
KCLIH_C = CL(IHE, DIH("R"))


def _tail_kmclih(p, c, v):
    g = c.get
    F = F_
    sP, sNF, clD, moN, sMO = g("%s e. _om" % Pp), g("%s e. _om" % NF), g(CL(DMLE, IE)), g("%s e. %s" % (MO, NF)), g("%s e. _om" % MO)
    sJ, sF, sE, sR, sN, sQ, z0 = v["sJ"], v["sF"], v["sE"], v["sR"], v["sN"], v["sQ"], v["z0"]
    A = Arith(p, c, {Pp: sP, NF: sNF, J: sJ, F: sF, "E": sE, "R": sR, "N": sN, SB(F, "E"): v["sb"], SB(F, "suc E"): v["sbo"], MO: sMO})
    LS = "( %s +o R )" % SB(F, "E")
    D = DIH("R")
    cl1 = c.st("syl3anc", [c.st("jca", [v["dK"], v["lso"]], "( %s e. KEx /\\ %s e. _om )" % (DMLE, LS)), c.st("jca", [z0, A.mem(IE)], "( (/) e. _om /\\ %s e. _om )" % IE), clD,
                           p.st("kcllift", [], "( ( ( %s e. KEx /\\ %s e. _om ) /\\ ( (/) e. _om /\\ %s e. _om ) /\\ %s ) -> %s )" % (DMLE, LS, IE, CL(DMLE, IE), CL(BKE, "( %s +o %s )" % (LS, IE))))],
               CL(BKE, "( %s +o %s )" % (LS, IE)))
    assert BKE == LIFT(DMLE, LS, "(/)")
    MID = "( ( E +o %s ) +o ( %s +o R ) )" % (SB(F, "E"), I1)
    e1 = A.eq("( %s +o %s )" % (LS, IE), MID)
    kk = c.st("simprd", [c.st("syl2anc", [sF, g("E e. %s" % F), p.st("ksbkg", [], "( ( %s e. _om /\\ E e. %s ) -> ( %s e. _om /\\ ( E +o %s ) = %s ) )" % (F, F, SB(F, "E"), SB(F, "E"), F))],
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
    HD0 = "( ( ( N +o R ) +o %s ) +o J )" % F
    assert HD == "( %s +o %s )" % (HD0, MO)
    hd0 = A.mem(HD0)
    ho = c.st("mpbid", [moN, c.st("syl3anc", [sMO, sNF, hd0, p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (MO, NF, HD0, MO, NF, HD0, MO, HD0, NF))],
                                    "( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) )" % (MO, NF, HD0, MO, HD0, NF))], "%s e. ( %s +o %s )" % (HD, HD0, NF))
    hlt = c.st("sseldd", [A.le("( %s +o %s )" % (HD0, NF), DN), ho], "%s e. %s" % (HD, DN))
    crs = kclrs_at(p, c, BD(BKE, "N"), bdK, Qq, sQ, spB, "<. (/) , %s >." % HD, v["hdK"], DN, kDN, clb, cl_bv(p, c, HD, DN, hlt, kDN))
    FL, NRr = v["FL"], "( N +o R )"
    SBS = SB(F, "suc E")
    nra = c.st("syl3anc", [v["sbo"], sF, v["nr"], p.st("nnaord", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) ) )" % (SBS, F, NRr, SBS, F, NRr, SBS, NRr, F))],
               "( %s e. %s <-> ( %s +o %s ) e. ( %s +o %s ) )" % (SBS, F, NRr, SBS, NRr, F))
    assert FL == "( %s +o %s )" % (NRr, SBS)
    fl1 = c.st("mpbid", [v["sbs"], nra], "%s e. ( %s +o %s )" % (FL, NRr, F))
    fl2 = c.st("sseldd", [A.le("( %s +o %s )" % (NRr, F), DN), fl1], "%s e. %s" % (FL, DN))
    FLX = "<. (/) , %s >." % FL
    cba = kclba_at(p, c, FLX, v["flK"], "N", sN, "(/)", z0, DN, kDN, cl_bv(p, c, FL, DN, fl2, kDN), A.le("( (/) +o N )", DN))
    RSN, BAN = v["RSN"], v["BAN"]
    ccod = c.st("mpbird", [c.st("jca", [crs, cba], "( %s /\\ %s )" % (CL(RSN, DN), CL(BAN, DN))), node_split(p, c, "3o", RSN, BAN, DN, kDN, vx(p, RSN), vx(p, BAN))], CL(CODN, DN))
    IHN = RC(BKE, "N", CODN)
    rc = kclrc_at(p, c, BKE, bkK, "N", sN, kpB, CODN, codN, D, kD)
    cn = c.st("mpbird", [c.st("jca", [dms, ccod], "( A. o e. N %s /\\ %s )" % (CL(DM(BKE, "o"), "( %s +o o )" % D), CL(CODN, DN))), rc], CL(IHN, D))
    assert trep(IHE, NYE, "N") == IHN
    ie = c.st("syl", [v["nye"], p.st("!cong", [], "( %s = N -> %s = %s )" % (NYE, IHE, IHN))], "%s = %s" % (IHE, IHN))
    c.st("mpbird", [cn, cl_eq(p, c, ie, IHE, IHN, D)], KCLIH_C)


def _src_kmclih():
    src = inspect.getsource(k41c.gen_kmihex)
    src = src.replace("def gen_kmihex():", "def gen_kmclih():", 1)
    a = src[src.index('    p = P("kmihex"'):src.index("    c = Ctx(p, KIHEX_H)")]
    src = src.replace(a, '    p = P("kmclih", "The induction hypothesis of a recursive field ` E ` in minor premise ` J ` of ` df-kmrt ` is closed below the parameters, the motives, the earlier minor premises, the fields and the earlier induction hypotheses when the field\'s domain is closed below the binders before it and its target\'s motive offset is below the number of formers.")\n', 1)
    src = src.replace("    c = Ctx(p, KIHEX_H)", "    c = Ctx(p, KCLIH_H)", 1)
    i = src.rindex("    p.done()")
    src = src[:i] + "    _tail_kmclih(p, c, locals())\n" + src[i:]
    return src


def gen_kmclih():
    ns = dict(vars(k41c))
    ns.update({"KCLIH_H": KCLIH_H, "_tail_kmclih": _tail_kmclih})
    exec(_src_kmclih(), ns)
    ns["gen_kmclih"]()


# ------------------------------------------------------------------ kmihs
from k40c import G3, G3R
from k42d import SPKp
from k42c import RPJ
from k42g import NYKK
from k41h import Cs, Mm
from k44b import NJc
FORM, TGF = k42h.FORM, k42h.TGF
KIHS_L = ["S e. %s" % D1, "T e. %s" % D3, "J e. %s" % Mm, "%s e. _om" % Mm, "%s e. _om" % Pp, "%s e. _om" % NF, G3, G3R, SPKp, FORM, TGF,
          "%s e. KEx" % Cs(J), KPS(Cs(J), NJc), "K e. %s" % RPJ, "K e. %s" % F_, "R e. _om", CL(H.DML(J, "K"), "( %s +o K )" % I1)]
import k44m
KIHS_H = k44m.grp(KIHS_L)
KIHS_C = "( %s /\\ %s )" % (tsub(k41c.KIHEX_C, {"E": "K", "N": NYKK}), CL(H.IHm(J, "K", "R"), DIH("R")))


def _q_at(p, c, tgl):
    """( H -> Q ( TGk ( K ) ) e. _om ) from FORM"""
    A_, Q_ = k42h.Dq["A"], k42h.Dq["Q"]
    T_ = k42h.TGk("K")
    bd = lambda v: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (A_(v), Q_(v), KPS(A_(v), "( %s +o %s )" % (Pp, Q_(v))))
    assert Q_(T_) == k42k.Qq
    return c.st("simp2d", [rsp_at(p, c, "e", T_, NF, bd, c.get(FORM), tgl)], "%s e. _om" % Q_(T_))


def _src_kmihs():
    src = inspect.getsource(k42k.gen_kmihk)
    src = src.replace("def gen_kmihk():", "def gen_kmihs():", 1)
    a = src[src.index('    p = P("kmihk"'):src.index("    c = Ctx(p, KIHK_H)")]
    src = src.replace(a, '    p = P("kmihs", "The induction hypothesis of recursive field ` K ` of constructor ` J ` in a minor premise of ` df-kmrt ` is an expression of ` kmihex ` \'s shape and closed below the binders before it, from the shape of the block.")\n', 1)
    R = [("    c = Ctx(p, KIHK_H)", "    c = Ctx(p, KIHS_H)"),
         ('    sS, sT, sU, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("J e. %s" % Mm)', '    sS, sT, jM = g("S e. %s" % D1), g("T e. %s" % D3), g("J e. %s" % Mm)'),
         ('    tf = target_facts(p, c, "K", kR)\n    sQ, tgl = tf["%s e. _om" % Qq], tf["%s e. %s" % (TGK_, NF)]', '    tgl = tg_in(p, c, "K", kR)\n    sQ = _q_at(p, c, tgl)')]
    for old, new in R:
        assert src.count(old) == 1, old[:80]
        src = src.replace(old, new, 1)
    old = '    ke = kasm.apply(p, c, "kmihex", KH, KC, facts)\n'
    assert src.endswith(old + "    p.done()\n"), src[-300:]
    src = src.replace(old, old + '''    mnN, MNN = rw(p, c, c.st("simpld", [smk], "%s e. %s" % (MOK, NF)), "%s e. %s" % (MOK, NF), tgr, TGK_, TGNK)
    _f2 = dict(facts)
    _f2["%s e. _om" % Pp] = sP
    _f2[MNN] = mnN
    _cl = kasm.apply(p, c, "kmclih", tinst(KCLIH_H, mE), tsub(KCLIH_C, mE), _f2)
    c.st("jca", [ke, _cl], KIHS_C)
''', 1)
    return src


def gen_kmihs():
    ns = dict(vars(k42k))
    ns.update({"KCLIH_H": KCLIH_H, "KCLIH_C": KCLIH_C, "KIHS_C": KIHS_C, "KIHS_H": KIHS_H, "_q_at": _q_at, "tg_in": k42h.tg_in})
    exec(_src_kmihs(), ns)
    ns["gen_kmihs"]()


# ------------------------------------------------------------------ kmclseq
MKCb = lambda e, r: "( -. %s -> ( %s e. KEx /\\ %s ) )" % (H.NOREC(J, e), H.IHm(J, e, r), CL(H.IHm(J, e, r), "( X +o %s )" % r))
MKC = lambda m: "A. e e. %s A. r e. _om %s" % (m, MKCb("e", "r"))
XX_t = ("X e. _om", "(/) e. X")
XX = tstr(XX_t)
PHS = lambda m: "( %s -> ( %s -> %s ) )" % (XX, MKC(m), CL(H.CHF(J, m), "X"))
KCLSEQ_H = (XX_t, ("N e. _om", MKC("N")))
KCLSEQ_C = CL(H.CHF(J, "N"), "X")
assert "X" not in H.IHm(J, "e", "r").split() and "X" not in H.SQF(J, "n").split()


def _src_kmclseq():
    import k30y
    src = inspect.getsource(k30y.gen_kclseq)
    src = src.replace("def gen_kclseq():", "def gen_kmclseq():", 1)
    R = [('p = P("kclseq", "The chain of induction hypotheses of minor premise', 'p = P("kmclseq", "The chain of induction hypotheses of minor premise ` J ` of ` df-kmrt `', 1),
         ('p.st("kseqf", []', 'p.st("kmseqf", []', 1), ('p.st("kseqfs", []', 'p.st("kmseqfs", []', 1)]
    for old, new, n in R:
        assert src.count(old) == n, old[:60]
        src = src.replace(old, new)
    src = src.replace('p = P("kmclseq", "The chain of induction hypotheses of minor premise ` J ` of ` df-kmrt ` ` J ` after', 'p = P("kmclseq", "The chain of induction hypotheses of minor premise ` J ` of ` df-kmrt ` after', 1)
    assert '"kseqf' not in src
    return src


def gen_kmclseq():
    import k30y
    ns = dict(vars(k30y))
    ns.update(P=P, H=H, k27a=k41b, SQF=H.SQF, CHF=H.CHF, RR=H.RR, NOREC=H.NOREC, IHm=H.IHm, PIN=H.PIN, B0=H.B0, S0=H.S0, SEQF=H.SEQF, XK=k41b.XK,
              MKCb=MKCb, MKC=MKC, XX_t=XX_t, XX=XX, PHS=PHS, KCLSEQ_H=KCLSEQ_H, KCLSEQ_C=KCLSEQ_C)
    exec(_src_kmclseq(), ns)
    ns["gen_kmclseq"]()


if __name__ == "__main__":
    gen_kmclih()
    gen_kmihs()
    gen_kmclseq()
    open("k45b.msrc", "w").write("\n".join(kh.L) + "\n")
