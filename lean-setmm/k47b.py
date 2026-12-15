#!/usr/bin/env python3
"""Step 4c, M5 (k47, second part): the values of a mutual block's recursors
depend only on the values of the constants that the block's types mention
( k32b for a mutual block).  ` kmiasnm ` : the state of the induction
hypotheses' values in the step of the recursors' W recursion at a label of
constructor ` J ` (the fields' valuation through ` riotaeqbidv ` with
` kxtnm2 ` and ` kseqomb ` over the field values, ` kcunm2 ` at the
recursive fields' domains; the induction hypotheses' values through
` kseqomb ` and ` kcunm2 ` with ` kmihn ` 's names); ` kmvrbnm ` : the value
of the recursor of former ` E ` ( ` kmnmrtr ` for the recursor type's
names).  Writes k47b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub, leaves
from k13b import D1, D2, D3, KPS, up, trep, rw
from k13c import ral_intro, rsp_at
from k15b import R0
from k16a import BD, DM, LIFT, INSL, SPA
from k16d import kps_le_n, elnn_l, CUl
from k17c import bdex_at
from k19a import NM, PM, knmtel_at, NTELR
from k19b import nm_lift
from k20a import NMS, AGR
from k32a import KNM2_H, KCUNM, KXTNM, KSEQOMB_H, KSEQOMB_C
from k32b import split_seqom
import k40c
from k40c import G3R
from k40a import mpr
import k41b
import k41c
import k41h as H
from k41h import Pp, NF, Mm, Cs, Fs, Ks, Os, Qe, USp, Cp, Lj
from k41a import kmmn_hyp, kmmn_out, Bs
from k41f import RTGm, NRm, KMRTGSH_H, KMRTGSH_C, R1
import k41g
import k42a
import k42h
import k42k
from k42c import RPJ
from k42d import SPKp
from k42g import NYKK
import k43b
import k44f
import k44m
import k44s
import k45d
import k46a
from k44b import NJc
from k45a import KLO
from k45b import pick
from k46a import nm_inslm
from karith import Arith

grp, conj_split = k44m.grp, k44m.conj_split
J = "J"
fJ = Fs(J)
QO = Qe(Os(J))
GC, GCo, OWN, FORM = k43b.GC, k43b.GCo, k43b.OWN, k42h.FORM
TGFA, SPKA, IXA = k45d.TGFA, k45d.SPKA, k45d.IXA
SHL = ["S e. %s" % D1, "T e. %s" % D3, "D e. _V", "%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Mm, GC, OWN, FORM, G3R, TGFA, SPKA]
NMCAY = "A. j' e. %s %s" % (Mm, NM(Cs("j'"), "Y"))
KMIASNM_L = SHL + ["J e. %s" % Mm, "s e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3, "Y e. ~P _om", AGR("U", "V"), NMCAY]
KMIASNM_H = grp(KMIASNM_L)


def gterms(u):
    v = k42a.mvr_terms("D", "s", "E", "x'")
    q = mpr("D")
    HH, ZZ, MIN = v["HH"], v["ZZ"], v["MIN"]
    YJ = lambda j: "( y0 e. _om |-> ( %s ` ( suc ( KSb ` <. %s , suc %s >. ) +o y0 ) ) )" % (HH, q["M"], j)
    out = dict(k42a.mvrbg("D", "s", "T", u, ZZ, v["MOf"], MIN, YJ, "E", Jo=J))
    out["YJ"] = YJ(J)
    return out


GU, GV = gterms("U"), gterms("V")
KMIASNM_C = "%s = %s" % (GU["IAS"], GV["IAS"])
MS = "Y e. ~P _om"
KIHN_H, KIHN_C = k46a.KIHN_H, k46a.KIHN_C


def cbv_ok(p, c, lab, E, N):
    """from A. o e. N NM(DM(E, o), Y) get NMS(E, N) (bound variable k)"""
    return c.st("sylib", [lab, p.st("cbvralvw", [p.st("!cong", [], "( o = k -> ( %s <-> %s ) )" % (NM(DM(E, "o"), "Y"), NM(DM(E, "k"), "Y")))],
                                                 "( A. o e. %s %s <-> %s )" % (N, NM(DM(E, "o"), "Y"), NMS(E, N)))], NMS(E, N))


def g3r_at(p, c, k, kR, jM):
    """the shape of recursive field k of constructor J from G3R: ( DM e. KEx , NY e. _om , KPS )"""
    DM3, NY3, RP3 = k40c.DM, k40c.NY, k40c.RP
    G3Rb = lambda o, kk: "( %s e. KEx /\\ %s e. _om /\\ %s )" % (DM3("D", o, kk), NY3(DM3("D", o, kk)), KPS(DM3("D", o, kk), NY3(DM3("D", o, kk)), "j"))
    assert G3R == "A. o e. %s A. k e. %s %s" % (Mm, RP3("D", "o"), G3Rb("o", "k"))
    gJ = rsp_at(p, c, "o", J, Mm, lambda o: "A. k e. %s %s" % (RP3("D", o), G3Rb(o, "k")), c.get(G3R), jM)
    gK = rsp_at(p, c, "k", k, RPJ, lambda kk: G3Rb(J, kk), gJ, kR)
    E, N = DM3("D", J, k), NY3(DM3("D", J, k))
    dK, nO = c.st("simp1d", [gK], "%s e. KEx" % E), c.st("simp2d", [gK], "%s e. _om" % N)
    kpd = c.st("simp3d", [gK], KPS(E, N, "j"))
    kp = c.st("sylib", [kpd, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (E, E))],
                                   "( %s <-> %s )" % (KPS(E, N, "j"), KPS(E, N)))], KPS(E, N))
    return E, N, dK, nO, kp


def fld_eq(p, c3, ch3, hv, kv, hF, FU, FV, L3, dmB, DMB, jM):
    """( c3.H -> FLD(U) = FLD(V) ) at field hv, accumulated valuation kv"""
    BCP = BD(Cs(J), Pp)
    c4 = Ctx(p, (c3.t, "%s e. %s" % (hv, RPJ)))
    ch4 = ch3 + [c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    hR = c4.get("%s e. %s" % (hv, RPJ))
    E, N, dK, nO, kp = g3r_at(p, c4, hv, hR, L4(jM, "J e. %s" % Mm))
    assert E == DM(BCP, hv)
    hF4 = up(p, hF, "%s e. %s" % (hv, fJ), [c3.H, c4.H])
    nE = rsp_at(p, c4, "o", hv, fJ, lambda o: NM(DM(BCP, o), "Y"), L4(dmB, DMB), hF4)
    sY4 = c4.get(MS)
    tE = c4.st("mpbid", [nE, knmtel_at(p, c4, E, dK, N, nO, kp, "Y", sY4)], NTELR(E, "Y", N))
    nms = cbv_ok(p, c4, c4.st("simpld", [tE], "A. o e. %s %s" % (N, NM(DM(E, "o"), "Y"))), E, N)
    FQ = "( q' e. %s |-> ( f \" { <. %s , ( q' KTu %s ) >. } ) )" % (D2, hv, N)
    SG = GU["SG"]
    m = {"T": "U", "U": "V", "E": E, "N": N, "F": FQ, "R": kv, "S": SG}
    ku = kasm.apply(p, c4, "kcunm2", tinst(KNM2_H, m), tsub(KCUNM, m), {"%s e. KEx" % E: dK, "%s e. _om" % N: nO, KPS(E, N): kp, NMS(E, N): nms})
    KU, KV = CUl(E, N, FQ, kv, SG, "U"), CUl(E, N, FQ, kv, SG, "V")
    assert tsub(KCUNM, m) == "%s = %s" % (KU, KV)
    assert KU in FU and KV in FV and FU.replace(KU, KV) == FV, (FU[:300], KU[:300])
    PRs = GU["PR"]
    IU, IV = "if ( %s , (/) , %s )" % (PRs, KU), "if ( %s , (/) , %s )" % (PRs, KV)
    assert IU in FU
    ie = c4.st("syl", [ku, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KU, KV, IU, IV))], "%s = %s" % (IU, IV))
    return p.st("ifeq1da", [ie], "( %s -> %s = %s )" % (c3.H, FU, FV))


def gen_kmiasnm():
    p = P("kmiasnm", "The values of the induction hypotheses of constructor ` J ` of a mutual block in the step of the recursors' values, after the fields' valuation, "
          "depend only on the values of the constants that the block's types mention.")
    c = Ctx(p, KMIASNM_H)
    g = c.get
    sP, sNF, sM, jM, sY = g("%s e. _om" % Pp), g("%s e. _om" % NF), g("%s e. _om" % Mm), g("J e. %s" % Mm), g(MS)
    sU, sV, agr, sD = g("U e. %s" % D3), g("V e. %s" % D3), g(AGR("U", "V")), g("D e. _V")
    yPM = sY
    gcj = rsp_at(p, c, "j'", J, Mm, GCo, g(GC), jM)
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (Cs(J), fJ))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % Cs(J)), c.st("simprd", [g1], "%s e. _om" % fJ)
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (Ks(J), KPS(Cs(J), NJc), SPA(Bs(J), QO)))
    sK, kpC, spB = c.st("simp1d", [g2], "%s e. _om" % Ks(J)), c.st("simp2d", [g2], KPS(Cs(J), NJc)), c.st("simp3d", [g2], SPA(Bs(J), QO))
    jo = elnn_l(p, c, J, jM, Mm, sM)
    own = rsp_at(p, c, "o", J, Mm, lambda o: "%s e. %s" % (Os(o), NF), g(OWN), jM)
    sQ = c.st("simp2d", [rsp_at(p, c, "e", Os(J), NF, k45d.BDF, g(FORM), own)], "%s e. _om" % QO)
    NJ = NJc
    A = Arith(p, c, {Pp: sP, NF: sNF, J: jo, fJ: sF})
    z0 = A.mem("(/)")
    nC = rsp_at(p, c, "j'", J, Mm, lambda j: NM(Cs(j), "Y"), g(NMCAY), jM)
    kpP = kps_le_n(p, c, Cs(J), Pp, NJ, None, None, A.le(Pp, NJ), kpC)
    BCP = BD(Cs(J), Pp)
    nbc = c.st("simprd", [c.st("mpbid", [nC, knmtel_at(p, c, Cs(J), sC, Pp, sP, kpP, "Y", yPM)], NTELR(Cs(J), "Y", Pp))], NM(BCP, "Y"))
    fv = pick(set(tstr(c.t).split()) | set(KMIASNM_C.split()))[0]
    g3 = k44s.g3_from_gc2(p, c, g(GC), fv)
    fO, bK, kpb = k40c.g3_at(p, c, J, jM, g3)
    tb = c.st("mpbid", [nbc, knmtel_at(p, c, BCP, bK, fJ, sF, kpb, "Y", yPM)], NTELR(BCP, "Y", fJ))
    DMB = "A. o e. %s %s" % (fJ, NM(DM(BCP, "o"), "Y"))
    dmB = c.st("simpld", [tb], DMB)
    # the lifted fields' names (Lj)
    di = k44f.kdminsl_m(p, c, Cs(J), sC, Pp, sP, kpP)
    nCp = nm_inslm(p, c, Cs(J), sC, "Y", yPM, nC)
    nbd = c.st("simprd", [c.st("mpbid", [nCp, knmtel_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"], "Y", yPM)], NTELR(Cp(J), "Y", Pp))], NM(BD(Cp(J), Pp), "Y"))
    bcK = bdex_at(p, c, Cp(J), di["K"], Pp, sP, di["kps"])
    L_ = Lj(J)
    assert L_ == GU["LJ"]
    NJ2 = "( %s +o %s )" % (NF, J)
    nL = nm_lift(p, c, BD(Cp(J), Pp), bcK, NJ2, A.mem(NJ2), "(/)", z0, "Y", yPM, nbd)
    fm = {"%s e. _om" % QO: sQ, "J e. _om": jo, "%s e. KEx" % Cs(J): sC, "%s e. _om" % fJ: sF, "%s e. _om" % Ks(J): sK, KPS(Cs(J), NJc): kpC, SPA(Bs(J), QO): spB}
    km = kasm.apply(p, c, "kmmn", kmmn_hyp(J), kmmn_out(J), fm)
    o1 = c.st("simp1d", [km], conj_split(kmmn_out(J))[0])
    ljK, kpL = c.st("simpld", [o1], "%s e. KEx" % L_), c.st("simprd", [o1], KPS(L_, fJ))
    tL = c.st("mpbid", [nL, knmtel_at(p, c, L_, ljK, fJ, sF, kpL, "Y", yPM)], NTELR(L_, "Y", fJ))
    DML = "A. o e. %s %s" % (fJ, NM(DM(L_, "o"), "Y"))
    dmL = c.st("simpld", [tL], DML)
    nmsL = cbv_ok(p, c, dmL, L_, fJ)
    # (B) the fields' valuation ZL
    MZU, PZ, N1 = split_seqom(GU["ZL"])
    MZV, PZv, N1v = split_seqom(GV["ZL"])
    assert PZ == PZv and N1 == fJ == N1v
    STB = lambda f, h, k: "( %s %s %s )" % (h, f, k)
    hv, kv = "h'", "k'"
    for t_ in (hv, kv):
        assert t_ not in MZU.split() and t_ not in GU["ZL"].split()
    FLDu = lambda gg, h, k: trep(trep(gg["FLD"], "e", h), "c", k)

    def step_z(c2):
        hF = c2.get("%s e. %s" % (hv, fJ))
        ch2 = [c.H, c2.H]

        def inner(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            kV = c3.get("%s e. _V" % kv)
            ov = {}
            for gg, MZ in ((GU, MZU), (GV, MZV)):
                body = "( %s KCons %s )" % (kv, FLDu(gg, hv, kv))
                hdr = "( e e. _om , c e. _V |-> "
                assert MZ.startswith(hdr) and MZ.endswith(" )")
                inner_b = MZ[len(hdr):-2]
                h1 = p.st("!cong", [], "( e = %s -> %s = %s )" % (hv, inner_b, trep(inner_b, "e", hv)))
                h2 = p.st("!cong", [], "( c = %s -> %s = %s )" % (kv, trep(inner_b, "e", hv), body))
                o = p.st("ovmpo", [h1, h2, p.st("eqid", [], "%s = %s" % (MZ, MZ)), p.st("ovex", [], "%s e. _V" % body)], "( ( %s e. _om /\\ %s e. _V ) -> %s = %s )" % (hv, kv, STB(MZ, hv, kv), body))
                ho = elnn_l(p, c3, hv, up(p, hF, "%s e. %s" % (hv, fJ), [c2.H, c3.H]), fJ, L3(sF, "%s e. _om" % fJ))
                ov[gg is GU] = c3.st("syl2anc", [ho, kV, o], "%s = %s" % (STB(MZ, hv, kv), body))
            FU, FV = FLDu(GU, hv, kv), FLDu(GV, hv, kv)
            fe = fld_eq(p, c3, ch3, hv, kv, up(p, hF, "%s e. %s" % (hv, fJ), [c2.H, c3.H]), FU, FV, L3, dmB, DMB, jM)
            e1 = c3.st("oveq2d", [fe], "( %s KCons %s ) = ( %s KCons %s )" % (kv, FU, kv, FV))
            return c3.st("eqtr4d", [c3.st("eqtrd", [ov[True], e1], "%s = ( %s KCons %s )" % (STB(MZU, hv, kv), kv, FV)), ov[False]], "%s = %s" % (STB(MZU, hv, kv), STB(MZV, hv, kv)))
        return ral_intro(p, c2, "k'", kv, "_V", lambda k: "%s = %s" % (STB(MZU, hv, k), STB(MZV, hv, k)), inner)
    agz = ral_intro(p, c, "h'", hv, fJ, lambda h: "A. k' e. _V %s = %s" % (STB(MZU, h, "k'"), STB(MZV, h, "k'")), step_z)
    pzV = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % PZ)
    mZ = {"F": MZU, "G": MZV, "I": PZ, "N": fJ}
    zl = kasm.apply(p, c, "kseqomb", tinst(KSEQOMB_H, mZ), tsub(KSEQOMB_C, mZ), {"%s e. _om" % fJ: sF, "%s e. _V" % PZ: c.st("a1i", [pzV], "%s e. _V" % PZ),
                                                                                  tsub(KSEQOMB_H[1], mZ): agz})
    assert tsub(KSEQOMB_C, mZ) == "%s = %s" % (GU["ZL"], GV["ZL"])
    # (A) the fields' valuation FVS
    VJ = GU["YJ"]
    assert GV["YJ"] == VJ
    mX = {"T": "U", "U": "V", "E": L_, "N": fJ, "R": VJ, "S": "s"}
    kx = kasm.apply(p, c, "kxtnm2", tinst(KNM2_H, mX), tsub(KXTNM, mX), {"%s e. KEx" % L_: ljK, "%s e. _om" % fJ: sF, KPS(L_, fJ): kpL, NMS(L_, fJ): nmsL})
    from k24a import KXT
    XU, XV = KXT(L_, fJ, "s", VJ, "U"), KXT(L_, fJ, "s", VJ, "V")
    assert tsub(KXTNM, mX) == "%s = %s" % (XU, XV)
    MP = GU["MAPp"]
    assert GU["FVS"] == "( iota_ p e. %s %s = %s )" % (XU, MP, GU["ZL"]) and GV["FVS"] == "( iota_ p e. %s %s = %s )" % (XV, MP, GV["ZL"])
    bi = c.st("eqeq2d", [zl], "( %s = %s <-> %s = %s )" % (MP, GU["ZL"], MP, GV["ZL"]))
    fvs = p.st("riotaeqbidv", [kx, bi], "( %s -> %s = %s )" % (c.H, GU["FVS"], GV["FVS"]))
    # MK at fJ (kmihn), for kmseqf
    spk = rsp_at(p, c, "j'", J, Mm, lambda j: tinst(SPKp, {"J": j}), g(SPKA), jM)
    tgf = rsp_at(p, c, "j'", J, Mm, lambda j: tinst(k42h.TGF, {"J": j}), g(TGFA), jM)
    tokk = set(tstr(c.t).split()) | set(tstr(KIHN_H).split()) | set(KIHN_C.split()) | {hv, kv} | set(KMIASNM_C.split()) | {"a", "f", "g", "x'"}
    va, vb = pick(tokk, 2)
    MKb = lambda e, r: "( -. %s -> %s e. KEx )" % (H.NOREC(J, e), H.IHm(J, e, r))

    def ihn_at(cc, chc, e, eF, r, rO):
        """kmihn at field e (in RP via kmnrrp from -. NOREC in cc) and R := r"""
        L = lambda lab, st: up(p, lab, st, chc)
        b4 = {"J e. _om": L(jo, "J e. _om"), "%s e. KEx" % Cs(J): L(sC, "%s e. KEx" % Cs(J)), KPS(Cs(J), NJ): L(kpC, KPS(Cs(J), NJ)), "%s e. _om" % fJ: L(sF, "%s e. _om" % fJ),
              "%s e. %s" % (e, fJ): eF}
        kr = kasm.apply(p, cc, "kmnrrp", tinst(k42k.KNRRP_H, {"K": e}), tsub(k42k.KNRRP_C, {"K": e}), b4)
        eR = cc.st("mpd", [cc.get("-. %s" % H.NOREC(J, e)), kr], "%s e. %s" % (e, RPJ))
        dme = rsp_at(p, cc, "o", e, fJ, lambda o: NM(DM(L_, o), "Y"), L(dmL, DML), eF)
        mI = {"K": e, "R": r, "M": "Y"}
        assert H.DML(J, e) == DM(L_, e)
        fx = {"%s e. %s" % (e, RPJ): eR, "%s e. %s" % (e, fJ): eF, "%s e. _om" % r: rO, NM(H.DML(J, e), "Y"): dme, SPKp: L(spk, SPKp), k42h.TGF: L(tgf, k42h.TGF),
              k40c.G3: L(g3, k40c.G3), "%s e. KEx" % Cs(J): L(sC, "%s e. KEx" % Cs(J)), KPS(Cs(J), NJ): L(kpC, KPS(Cs(J), NJ))}
        return kasm.apply(p, cc, "kmihn", tinst(KIHN_H, mI), tsub(KIHN_C, mI), fx), mI

    def pe(c2):
        ch2 = [c.H, c2.H]
        aF = c2.get("%s e. %s" % (va, fJ))

        def pr(c3):
            ch3 = ch2 + [c3.H]
            bO = c3.get("%s e. _om" % vb)
            c4 = Ctx(p, (c3.t, "-. %s" % H.NOREC(J, va)))
            ch4 = ch3 + [c4.H]
            ks, mI = ihn_at(c4, ch4, va, up(p, aF, "%s e. %s" % (va, fJ), [c2.H, c3.H, c4.H]), vb, up(p, bO, "%s e. _om" % vb, [c3.H, c4.H]))
            KE = conj_split(tsub(KIHN_C, mI))[0]
            ke = c4.st("simpld", [ks], KE)
            e1 = c4.st("simp1d", [ke], conj_split(KE)[0])
            ihK = c4.st("simp1d", [e1], "%s e. KEx" % H.IHm(J, va, vb))
            return p.st("ex", [ihK], "( %s -> %s )" % (c3.H, MKb(va, vb)))
        return ral_intro(p, c2, "r", vb, "_om", lambda r: MKb(va, r), pr)
    mkf = ral_intro(p, c, "e", va, fJ, lambda e: "A. r e. _om %s" % MKb(e, "r"), pe)
    assert "A. e e. %s A. r e. _om %s" % (fJ, MKb("e", "r")) == k41b.MK(fJ)
    # (C) the induction hypotheses' state
    MPU, FVU, N2 = split_seqom(GU["IAS"])
    MPV, FVV, N2v = split_seqom(GV["IAS"])
    assert FVU == GU["FVS"] and FVV == GV["FVS"] and N2 == fJ
    for t_ in (hv, kv):
        assert t_ not in MPU.split()
    IAS1 = "( seqom ( %s , %s ) ` %s )" % (MPU, FVV, fJ)
    i1 = c.st("syl", [fvs, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FVU, FVV, GU["IAS"], IAS1))], "%s = %s" % (GU["IAS"], IAS1))
    IHVu = lambda gg, h, k: trep(trep(gg["IHV"], "e", h), "b", k)

    def step_i(c2):
        hF = c2.get("%s e. %s" % (hv, fJ))
        ch2 = [c.H, c2.H]

        def inner(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, st: up(p, lab, st, ch3)
            kV = c3.get("%s e. _V" % kv)
            hF3 = up(p, hF, "%s e. %s" % (hv, fJ), [c2.H, c3.H])
            ho = elnn_l(p, c3, hv, hF3, fJ, L3(sF, "%s e. _om" % fJ))
            NR_ = H.NOREC(J, hv)
            ov = {}
            for gg, MP_ in ((GU, MPU), (GV, MPV)):
                body = "if ( %s , %s , ( %s KCons %s ) )" % (NR_, kv, kv, IHVu(gg, hv, kv))
                hdr = "( e e. _om , b e. _V |-> "
                assert MP_.startswith(hdr) and MP_.endswith(" )")
                inner_b = MP_[len(hdr):-2]
                h1 = p.st("!cong", [], "( e = %s -> %s = %s )" % (hv, inner_b, trep(inner_b, "e", hv)))
                h2 = p.st("!cong", [], "( b = %s -> %s = %s )" % (kv, trep(inner_b, "e", hv), body))
                o = p.st("ovmpo", [h1, h2, p.st("eqid", [], "%s = %s" % (MP_, MP_)), p.st("ifex", [p.st("vex", [], "%s e. _V" % kv), p.st("ovex", [], "( %s KCons %s ) e. _V" % (kv, IHVu(gg, hv, kv)))], "%s e. _V" % body)],
                          "( ( %s e. _om /\\ %s e. _V ) -> %s = %s )" % (hv, kv, STB(MP_, hv, kv), body))
                ov[gg is GU] = c3.st("syl2anc", [ho, kV, o], "%s = %s" % (STB(MP_, hv, kv), body))
            c4 = Ctx(p, (c3.t, "-. %s" % NR_))
            ch4 = ch3 + [c4.H]
            L4 = lambda lab, st: up(p, lab, st, ch4)
            hF4 = up(p, hF3, "%s e. %s" % (hv, fJ), [c3.H, c4.H])
            ho4 = up(p, ho, "%s e. _om" % hv, [c3.H, c4.H])
            # the count of the earlier induction hypotheses
            SQh = k42a.SQd("D", J, hv)
            RRh = "( 1st ` %s )" % SQh
            sq = c4.st("syl3anc", [L4(sD, "D e. _V"), c4.st("elexd", [L4(jo, "J e. _om")], "J e. _V"), c4.st("elexd", [ho4], "%s e. _V" % hv),
                                   p.st("kmsqval", [], "( ( D e. _V /\\ J e. _V /\\ %s e. _V ) -> %s = %s )" % (hv, SQh, H.SQF(J, hv)))],
                       "%s = %s" % (SQh, H.SQF(J, hv)))
            r1 = c4.st("fveq2d", [sq], "%s = %s" % (RRh, H.RR(J, hv)))
            hss = c4.st("syl2anc", [c4.st("syl", [L4(sF, "%s e. _om" % fJ), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ), hF4,
                                    p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (fJ, hv, fJ, hv, fJ))], "%s C_ %s" % (hv, fJ))
            mkh = c4.st("mpd", [L4(mkf, k41b.MK(fJ)), c4.st("syl", [hss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (hv, fJ, k41b.MK(fJ), k41b.MK(hv)))], "( %s -> %s )" % (k41b.MK(fJ), k41b.MK(hv)))], k41b.MK(hv))
            cl = c4.st("syl2anc", [ho4, mkh, p.st("kmseqf", [], "( ( %s e. _om /\\ %s ) -> %s )" % (hv, k41b.MK(hv), k41b.CLAIM(hv)))], k41b.CLAIM(hv))
            sx = c4.st("simpld", [cl], "%s e. %s" % (H.SQF(J, hv), k41b.XK))
            rro = c4.st("syl", [sx, p.st("xp1st", [], "( %s e. %s -> %s e. _om )" % (H.SQF(J, hv), k41b.XK, H.RR(J, hv)))], "%s e. _om" % H.RR(J, hv))
            rhO = c4.st("eqeltrd", [r1, rro], "%s e. _om" % RRh)
            ks, mI = ihn_at(c4, ch4, hv, hF4, RRh, rhO)
            KC = conj_split(tsub(KIHN_C, mI))[0]
            ke = c4.st("simpld", [ks], KC)
            IHm_ = H.IHm(J, hv, RRh)
            NYE = H.NY(J, hv, RRh, "m'")
            NYK = tsub(NYKK, mI)
            KCp = conj_split(KC)
            assert conj_split(KCp[0]) == ["%s e. KEx" % IHm_, "%s e. KEx" % H.BK(J, hv, RRh), "%s = %s" % (NYE, NYK)], [x[:120] for x in conj_split(KCp[0])]
            e1 = c4.st("simp1d", [ke], KCp[0])
            e2 = c4.st("simp2d", [ke], KCp[1])
            ihK, nye = c4.st("simp1d", [e1], "%s e. KEx" % IHm_), c4.st("simp3d", [e1], "%s = %s" % (NYE, NYK))
            assert conj_split(KCp[1])[1] == KPS(IHm_, NYE)
            kpI = c4.st("simp2d", [e2], KPS(IHm_, NYE))
            krr = kasm.apply(p, c4, "kmnrrp", tinst(k42k.KNRRP_H, {"K": hv}), tsub(k42k.KNRRP_C, {"K": hv}),
                             {"J e. _om": L4(jo, "J e. _om"), "%s e. KEx" % Cs(J): L4(sC, "%s e. KEx" % Cs(J)), KPS(Cs(J), NJ): L4(kpC, KPS(Cs(J), NJ)), "%s e. _om" % fJ: L4(sF, "%s e. _om" % fJ),
                              "%s e. %s" % (hv, fJ): hF4})
            E_, N_, dK, nO, kp = g3r_at(p, c4, hv, c4.st("mpd", [c4.get("-. %s" % NR_), krr], "%s e. %s" % (hv, RPJ)), L4(jM, "J e. %s" % Mm))
            assert N_ == NYK, (N_[:100], NYK[:100])
            nyO = c4.st("eqeltrrd", [c4.st("eqcomd", [nye], "%s = %s" % (NYK, NYE)), nO], "%s e. _om" % NYE)
            nIH = c4.st("simprd", [ks], NM(IHm_, "Y"))
            tI = c4.st("mpbid", [nIH, knmtel_at(p, c4, IHm_, ihK, NYE, nyO, kpI, "Y", c4.get(MS))], NTELR(IHm_, "Y", NYE))
            nms = cbv_ok(p, c4, c4.st("simpld", [tI], "A. o e. %s %s" % (NYE, NM(DM(IHm_, "o"), "Y"))), IHm_, NYE)
            IHe = k42a.IHd("D", J, hv, RRh)
            IU = IHVu(GU, hv, kv)
            pre = "( ( KCu ` %s ) ` <. %s , <. " % (IHe, NYE)
            assert IU.startswith(pre), IU[:300]
            suf = " , <. s , <. %s , U >. >. >. >. )" % kv
            assert IU.endswith(suf), IU[-200:]
            FQ = IU[len(pre):-len(suf)]
            m = {"T": "U", "U": "V", "E": IHm_, "N": NYE, "F": FQ, "R": kv, "S": "s"}
            ku = kasm.apply(p, c4, "kcunm2", tinst(KNM2_H, m), tsub(KCUNM, m), {"%s e. KEx" % IHm_: ihK, "%s e. _om" % NYE: nyO, KPS(IHm_, NYE): kpI, NMS(IHm_, NYE): nms})
            ihv = c4.st("syl2anc", [c4.st("jca", [L4(sD, "D e. _V"), c4.st("elexd", [L4(jo, "J e. _om")], "J e. _V")], "( D e. _V /\\ J e. _V )"),
                                    c4.st("jca", [c4.st("elexd", [ho4], "%s e. _V" % hv), c4.st("elexd", [rhO], "%s e. _V" % RRh)], "( %s e. _V /\\ %s e. _V )" % (hv, RRh)),
                                    p.st("kmihval", [], "( ( ( D e. _V /\\ J e. _V ) /\\ ( %s e. _V /\\ %s e. _V ) ) -> %s = %s )" % (hv, RRh, IHe, IHm_))], "%s = %s" % (IHe, IHm_))
            KUe, KVe = CUl(IHe, NYE, FQ, kv, "s", "U"), CUl(IHe, NYE, FQ, kv, "s", "V")
            KUm, KVm = CUl(IHm_, NYE, FQ, kv, "s", "U"), CUl(IHm_, NYE, FQ, kv, "s", "V")
            assert IU == KUe and IHVu(GV, hv, kv) == KVe and tsub(KCUNM, m) == "%s = %s" % (KUm, KVm)
            cg = c4.st("syl", [ihv, p.st("!cong", [], "( %s = %s -> ( %s = %s <-> %s = %s ) )" % (IHe, IHm_, KUe, KVe, KUm, KVm))], "( %s = %s <-> %s = %s )" % (KUe, KVe, KUm, KVm))
            iv = c4.st("mpbird", [ku, cg], "%s = %s" % (KUe, KVe))
            kc = c4.st("oveq2d", [iv], "( %s KCons %s ) = ( %s KCons %s )" % (kv, KUe, kv, KVe))
            BU, BV = "if ( %s , %s , ( %s KCons %s ) )" % (NR_, kv, kv, KUe), "if ( %s , %s , ( %s KCons %s ) )" % (NR_, kv, kv, KVe)
            ie = p.st("ifeq2da", [kc], "( %s -> %s = %s )" % (c3.H, BU, BV))
            return c3.st("eqtr4d", [c3.st("eqtrd", [ov[True], ie], "%s = %s" % (STB(MPU, hv, kv), BV)), ov[False]], "%s = %s" % (STB(MPU, hv, kv), STB(MPV, hv, kv)))
        return ral_intro(p, c2, "k'", kv, "_V", lambda k: "%s = %s" % (STB(MPU, hv, k), STB(MPV, hv, k)), inner)
    agi = ral_intro(p, c, "h'", hv, fJ, lambda h: "A. k' e. _V %s = %s" % (STB(MPU, h, "k'"), STB(MPV, h, "k'")), step_i)
    mI2 = {"F": MPU, "G": MPV, "I": FVV, "N": fJ}
    fvV = c.st("a1i", [p.st("riotaex", [], "%s e. _V" % FVV)], "%s e. _V" % FVV)
    i2 = kasm.apply(p, c, "kseqomb", tinst(KSEQOMB_H, mI2), tsub(KSEQOMB_C, mI2), {"%s e. _om" % fJ: sF, "%s e. _V" % FVV: fvV, tsub(KSEQOMB_H[1], mI2): agi})
    assert tsub(KSEQOMB_C, mI2) == "%s = %s" % (IAS1, GV["IAS"])
    c.st("eqtrd", [i1, i2], KMIASNM_C)
    p.done()


# ------------------------------------------------------------------ kmvrbnm
NMHY = [tsub(l, {"M": "Y"}) for l in (k46a.NMAA, k46a.NMCA, k46a.ISA, k46a.KSA)]
KMVRBNM_L = SHL + [IXA, "E e. %s" % NF, MS] + NMHY + ["U e. %s" % D3, "V e. %s" % D3, AGR("U", "V")]
KMVRBNM_H = grp(KMVRBNM_L)
VRBt = lambda u: k42a.MVRB("D", "E", "T", u)
KMVRBNM_C = "%s = %s" % (VRBt("U"), VRBt("V"))
TB2 = k45d.TB2
RTG2 = TB2(RTGm)
assert RTG2 == k41g.RTG2


def gen_kmvrbnm():
    p = P("kmvrbnm", "The value of the recursor of former ` E ` of a mutual block depends only on the values of the constants that the block's types mention.")
    c = Ctx(p, KMVRBNM_H)
    g = c.get
    sD, sT, sU, sV, sY, sM, sNF, sP, eN = g("D e. _V"), g("T e. %s" % D3), g("U e. %s" % D3), g("V e. %s" % D3), g(MS), g("%s e. _om" % Mm), g("%s e. _om" % NF), g("%s e. _om" % Pp), g("E e. %s" % NF)
    tV = c.st("elexd", [sT], "T e. _V")
    eV = c.st("elexd", [eN], "E e. _V")

    def vb(u, ul):
        return c.st("syl2anc", [c.st("jca", [sD, eV], "( D e. _V /\\ E e. _V )"), c.st("jca", [tV, c.st("elexd", [ul], "%s e. _V" % u)], "( T e. _V /\\ %s e. _V )" % u),
                                p.st("kmvrbval", [], "( ( ( D e. _V /\\ E e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (u, VRBt(u), k42a.MVRBbody("D", "E", "T", u)))],
                    "%s = %s" % (VRBt(u), k42a.MVRBbody("D", "E", "T", u)))
    # the recursor type: an expression mentioning only names in Y
    kn = kasm.apply(p, c, "kmnmrtr", tinst(k46a.KMNMRTR_H, {"M": "Y"}), tsub(k46a.KMNMRTR_C, {"M": "Y"}), {})
    SHY = k45d.SHm
    sh = c.st("simpld", [kn], SHY)
    nR = c.st("simprd", [kn], NM(RTG2, "Y"))
    kr2 = kasm.apply(p, c, "kmrtgsh", TB2(KMRTGSH_H), TB2(KMRTGSH_C), {SHY: sh})
    NR = NRm
    r1 = c.st("simp1d", [kr2], TB2(R1))
    rtK, kpR = c.st("simpld", [r1], "%s e. KEx" % RTG2), c.st("simprd", [r1], KPS(RTG2, NR))
    eo = elnn_l(p, c, "E", eN, NF, sNF)
    QE = Qe("E")
    sQ = c.st("simp2d", [rsp_at(p, c, "e", "E", NF, k45d.BDF, g(FORM), eN)], "%s e. _om" % QE)
    A = Arith(p, c, {Pp: sP, NF: sNF, Mm: sM, QE: sQ})
    nrO = A.mem(NR)
    tR = c.st("mpbid", [nR, knmtel_at(p, c, RTG2, rtK, NR, nrO, kpR, "Y", sY)], NTELR(RTG2, "Y", NR))
    nmsR = cbv_ok(p, c, c.st("simpld", [tR], "A. o e. %s %s" % (NR, NM(DM(RTG2, "o"), "Y"))), RTG2, NR)
    KRT = "( D KMrt E )"
    kr = c.st("syl2anc", [sD, eo, p.st("kmrtrg", [], "( ( D e. _V /\\ E e. _om ) -> %s = %s )" % (KRT, RTG2))], "%s = %s" % (KRT, RTG2))
    krc = c.st("eqcomd", [kr], "%s = %s" % (RTG2, KRT))
    kK, _ = rw(p, c, rtK, "%s e. KEx" % RTG2, krc, RTG2, KRT)
    kpK, _ = rw(p, c, kpR, KPS(RTG2, NR), krc, RTG2, KRT)
    nmK, _ = rw(p, c, nmsR, NMS(RTG2, NR), krc, RTG2, KRT)
    VU, VV = k42a.mvrb_terms("D", "s", "E", "T", "U"), k42a.mvrb_terms("D", "s", "E", "T", "V")
    assert VU["NR"] == NR, (VU["NR"], NR)
    cs = Ctx(p, (c.t, "s e. %s" % D1))
    chs = [c.H, cs.H]
    Ls = lambda lab, st: up(p, lab, st, chs)
    sS = cs.get("s e. %s" % D1)
    SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` s ) )" % USp
    SG = VU["SG"]
    us = cs.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    sgj = cs.st("syl2anc", [sS, us, p.st("kusucl", [], "( ( s e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, USp, KLO, SGj, D1))], "%s e. %s" % (SGj, D1))
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> ( ( KEv ` ( %s ` j ) ) ` s ) = ( ( KEv ` ( %s ` j' ) ) ` s ) )" % (USp, USp))], "%s = %s" % (SGj, SG))
    sgd = cs.st("eqeltrrd", [cs.st("a1i", [ej], "%s = %s" % (SGj, SG)), sgj], "%s e. %s" % (SG, D1))
    cx = Ctx(p, (cs.t, "x' e. %s" % D2))
    chx = chs + [cx.H]
    Lx = lambda lab, st: up(p, lab, st, chx)
    xD = cx.get("x' e. %s" % D2)
    # the parameters' valuation PZ e. D2
    Y1 = "( u' e. _om |-> ( x' ` ( 1o +o u' ) ) )"
    xf = cx.st("syl", [xD, p.st("elmapi", [], "( x' e. %s -> x' : _om --> LW )" % D2)], "x' : _om --> LW")

    def py1(cv):
        uo = cv.get("u' e. _om")
        n1 = cv.st("syl2anc", [cv.st("a1i", [p.st("1onn", [], "1o e. _om")], "1o e. _om"), uo, p.st("nnacl", [], "( ( 1o e. _om /\\ u' e. _om ) -> ( 1o +o u' ) e. _om )")], "( 1o +o u' ) e. _om")
        return cv.st("ffvelcdmd", [up(p, xf, "x' : _om --> LW", [cx.H, cv.H]), n1], "( x' ` ( 1o +o u' ) ) e. LW")
    from k28k import fd2
    y1D = fd2(p, cx, "u'", "( x' ` ( 1o +o u' ) )", py1)
    ZZ = VU["ZZ"]
    MN_ = "( %s +o %s )" % (Mm, NF)
    IFq = "if ( q' e. %s , q' , ( %s +o q' ) )" % (QE, MN_)
    assert ZZ == "( q' e. _om |-> ( %s ` %s ) )" % (Y1, IFq), ZZ

    def pzz(cv):
        qo = cv.get("q' e. _om")
        Lv = lambda lab, st: up(p, lab, st, [cx.H, cv.H])
        so = cv.st("syl2anc", [Lv(Lx(A.mem(MN_), "%s e. _om" % MN_), "%s e. _om" % MN_), qo, p.st("nnacl", [], "( ( %s e. _om /\\ q' e. _om ) -> ( %s +o q' ) e. _om )" % (MN_, MN_))], "( %s +o q' ) e. _om" % MN_)
        io = cv.st("ifcld", [qo, so], "%s e. _om" % IFq)
        yf = cv.st("syl", [up(p, y1D, "%s e. %s" % (Y1, D2), [cx.H, cv.H]), p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (Y1, D2, Y1))], "%s : _om --> LW" % Y1)
        return cv.st("ffvelcdmd", [yf, io], "( %s ` %s ) e. LW" % (Y1, IFq))
    zD = fd2(p, cx, "q'", "( %s ` %s )" % (Y1, IFq), pzz)
    PZ = VU["PZ"]
    PZw = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (ZZ, QE)
    pzq = p.st("cbvmptv", [p.st("!cong", [], "( w = w0 -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o w0 ) ) )" % (ZZ, QE, ZZ, QE))], "%s = %s" % (PZw, PZ))
    pwD = cx.st("syl2anc", [zD, Lx(sQ, "%s e. _om" % QE), p.st("kshncl", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. %s )" % (ZZ, D2, QE, PZw, D2))], "%s e. %s" % (PZw, D2))
    pzD = cx.st("eqeltrrd", [cx.st("a1i", [pzq], "%s = %s" % (PZw, PZ)), pwD], "%s e. %s" % (PZ, D2))
    # the step of the W recursion
    LBX, BRX, TREES, MREL = VU["LBX"], VU["BRX"], VU["TREES"], VU["MREL"]
    assert MREL == VV["MREL"] and LBX == VV["LBX"]
    FDOM = "PiL y e. ( %s \" { a } ) %s" % (BRX, TREES)
    GDOM = "PiL i e. ( %s \" { a } ) ( %s \" { ( f \" { i } ) } )" % (BRX, MREL)
    assert VU["FST"] == "LamL a e. %s LamL f e. %s LamL g e. %s %s" % (LBX, FDOM, GDOM, VU["VAL"])
    ca = Ctx(p, (cx.t, "a e. %s" % LBX))
    cf = Ctx(p, (ca.t, "f e. %s" % FDOM))
    cg = Ctx(p, (cf.t, "g e. %s" % GDOM))
    chg = chx + [ca.H, cf.H, cg.H]
    Lg = lambda lab, st: up(p, lab, st, chg)
    aL = up(p, ca.get("a e. %s" % LBX), "a e. %s" % LBX, [ca.H, cf.H, cg.H])
    from k40a import MLB
    assert LBX == MLB("D", SG, "T", PZ)
    mL = {"S": SG, "Z": PZ, "X": "a"}
    KLC = tsub("( ( 1st ` X ) e. %s /\\ ( 2nd ` X ) e. %s )" % (Mm, k40c.LBX("( 1st ` X )")), mL)
    kb = kasm.apply(p, cg, "kmlbel", tinst(k40c.KLBEL_H, mL), KLC, {"%s e. %s" % (SG, D1): up(p, sgd, "%s e. %s" % (SG, D1), [cs.H, cx.H, ca.H, cf.H, cg.H]),
                                                                       "T e. %s" % D3: Lg(sT, "T e. %s" % D3), "%s e. %s" % (PZ, D2): up(p, pzD, "%s e. %s" % (PZ, D2), [cx.H, ca.H, cf.H, cg.H]), "a e. %s" % LBX: aL})
    jA = cg.st("simpld", [kb], "( 1st ` a ) e. %s" % Mm)
    mJ = {"J": "( 1st ` a )"}
    ia = kasm.apply(p, cg, "kmiasnm", tinst(KMIASNM_H, mJ), tsub(KMIASNM_C, mJ), {"( 1st ` a ) e. %s" % Mm: jA, "s e. %s" % D1: Lg(sS, "s e. %s" % D1),
                                                                                 NMCAY: Lg(g(NMHY[1]), NMHY[1])})
    IAU, IAV = VU["IAS"], VV["IAS"]
    assert tsub(KMIASNM_C, mJ) == "%s = %s" % (IAU, IAV)
    VAU, VAV = VU["VAL"], VV["VAL"]
    assert IAU in VAU and VAU.replace(IAU, IAV) == VAV
    va = cg.st("syl", [ia, p.st("!cong", [], "( %s = %s -> %s = %s )" % (IAU, IAV, VAU, VAV))], "%s = %s" % (VAU, VAV))
    l3 = p.st("lameq2dva", [va], "( %s -> LamL g e. %s %s = LamL g e. %s %s )" % (cf.H, GDOM, VAU, GDOM, VAV))
    L3U, L3V = "LamL g e. %s %s" % (GDOM, VAU), "LamL g e. %s %s" % (GDOM, VAV)
    l2 = p.st("lameq2dva", [l3], "( %s -> LamL f e. %s %s = LamL f e. %s %s )" % (ca.H, FDOM, L3U, FDOM, L3V))
    L2U, L2V = "LamL f e. %s %s" % (FDOM, L3U), "LamL f e. %s %s" % (FDOM, L3V)
    l1 = p.st("lameq2dva", [l2], "( %s -> LamL a e. %s %s = LamL a e. %s %s )" % (cx.H, LBX, L2U, LBX, L2V))
    FSU, FSV = VU["FST"], VV["FST"]
    assert FSU == "LamL a e. %s %s" % (LBX, L2U) and FSV == "LamL a e. %s %s" % (LBX, L2V)
    BBU, BBV = VU["BB"], VV["BB"]
    assert FSU in BBU and BBU.replace(FSU, FSV) == BBV
    bb = cx.st("syl", [l1, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FSU, FSV, BBU, BBV))], "%s = %s" % (BBU, BBV))
    IBU, IBV = "if ( %s e. LW , %s , (/) )" % (BBU, BBU), "if ( %s e. LW , %s , (/) )" % (BBV, BBV)
    ib = cx.st("syl", [bb, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BBU, BBV, IBU, IBV))], "%s = %s" % (IBU, IBV))
    FRU, FRV = VU["FRB"], VV["FRB"]
    assert FRU == "( x' e. %s |-> %s )" % (D2, IBU)
    fr = p.st("mpteq2dva", [ib], "( %s -> %s = %s )" % (cs.H, FRU, FRV))
    CU1, CU2, CV2 = CUl(KRT, NR, FRU, R0, "s", "U"), CUl(KRT, NR, FRV, R0, "s", "U"), CUl(KRT, NR, FRV, R0, "s", "V")
    e1 = cs.st("syl", [fr, p.st("!cong", [], "( %s = %s -> %s = %s )" % (FRU, FRV, CU1, CU2))], "%s = %s" % (CU1, CU2))
    mK = {"T": "U", "U": "V", "E": KRT, "N": NR, "F": FRV, "R": R0, "S": "s"}
    e2 = kasm.apply(p, cs, "kcunm2", tinst(KNM2_H, mK), tsub(KCUNM, mK), {"%s e. KEx" % KRT: Ls(kK, "%s e. KEx" % KRT), "%s e. _om" % NR: Ls(nrO, "%s e. _om" % NR),
                                                                          KPS(KRT, NR): Ls(kpK, KPS(KRT, NR)), NMS(KRT, NR): Ls(nmK, NMS(KRT, NR))})
    assert tsub(KCUNM, mK) == "%s = %s" % (CU2, CV2)
    e3 = cs.st("eqtrd", [e1, e2], "%s = %s" % (CU1, CV2))
    BU, BV = k42a.MVRBbody("D", "E", "T", "U"), k42a.MVRBbody("D", "E", "T", "V")
    assert BU == "( s e. %s |-> %s )" % (D1, CU1) and BV == "( s e. %s |-> %s )" % (D1, CV2)
    mb = p.st("mpteq2dva", [e3], "( %s -> %s = %s )" % (c.H, BU, BV))
    c.st("eqtr4d", [c.st("eqtrd", [vb("U", sU), mb], "%s = %s" % (VRBt("U"), BV)), vb("V", sV)], KMVRBNM_C)
    p.done()


if __name__ == "__main__":
    gen_kmiasnm()
    gen_kmvrbnm()
    open("k47b.msrc", "w").write("\n".join(kh.L) + "\n")
