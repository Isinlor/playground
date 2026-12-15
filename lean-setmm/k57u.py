#!/usr/bin/env python3
"""Step 4e (k57, twenty-first part): a structure's extension has a model.
knmpyd: the leading binder domains of a projection constant's type mention
only the constants of the parameters' domains and the structure.  kmods: an
environment with a model, extended by a structure declaration that passes
4a's checks for the inductive type, has fresh distinct projection names and
is not in ` Prop ` , and then by the projection constants and the eta and
reduction entries, has a model: 4a's assignment ( kindu ) updated at the
projection names ( k57s's ` kupdpj ` ) still models 4a's extension
( kmodagr ), gives the projection names the values ` KVp ` ( kvplw , kvpnm )
and the constructors theirs ( kvcnm ), so k57t's ` kmodsu ` applies.
Writes k57u.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr, CL
from k13b import KPS, up, rw
from k13c import ral_intro, rsp_at
from k15b import VC
from k16a import BD, DM, RC
from k16b import Cs, Fs, Ks, Pp, Qq, Mm, Is, As
from k19a import NM, NMD, PM, nm_eq, knmtel_at, NTELR
import k20a as K20A
import k20b as K20B
import k20c as K20
from k20c import EXT, CV
import k20d as K20D
from k20d import W_, CV1
import k20e as K20E
import k21a as K21A
import k21c as K21C
import k56a
import k57b
from k57c import C0, NF, SPS, BC, PQ
import k57d
from k57e import st0
import k57g as KG
from k57g import GQ
import k57h
from k57h import NPk, NPF, PYJ, XK, sps_ex
import k57p
import k57q
import k57r
import k57s
from k57s import KVPu, U2, INJN, NS
import k57t
from k57t import EXTS, KMODSU_H, KMODSU, UZl
from kasm import apply, build, tinst, tsub
del kh.L[:]

YP = "Y e. %s" % PM
NMDA = k57r.NMDA
KNMPYD_H = ((("D e. _V", "N e. _V"), ("%s e. _om" % Pp, "%s e. _om" % NF, "%s e. _om" % Is)),
            (("%s e. KEx" % As, KPS(As, Pp), NMDA), ("%s e. KEx" % C0, KPS(C0, NPF), CL(C0, "(/)"))),
            ("A. j e. %s ( N ` j ) e. _om" % NF, YP, "%s e. Y" % Is))
DMN = lambda b, k: NM(DM(PYJ(b), k), "Y")
KNMPYD = "A. b e. %s A. k e. %s %s" % (NF, NS, DMN("b", "k"))


def gen_knmpyd():
    p = P("knmpyd", "The leading binder domains of the type of a structure's projection constant mention only the constants of the parameters' domains and the structure.")
    c = Ctx(p, KNMPYD_H)
    g = c.get
    sP, sF = g("%s e. _om" % Pp), g("%s e. _om" % NF)
    pn = c.st("syl2anc", [sP, sF, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, NF, NPF))], "%s e. _om" % NPF)
    sp = c.st("syl", [sP, p.st("peano2", [], "( %s e. _om -> %s e. _om )" % (Pp, NS))], "%s e. _om" % NS)
    gqx = apply(p, c, "kgqex", KG.KGQEX_H, KG.KGQEX, {})
    gqc = apply(p, c, "kclgq", k57q.KCLGQ_H, k57q.KCLGQ, {})
    GK = "A. k e. %s ( %s ` k ) e. KEx" % (NPF, GQ)
    GC_ = "A. k e. %s %s" % (NPF, CL("( %s ` k )" % GQ, NS))
    cbv = lambda lab, F, T, body: c.st("sylib", [lab, p.st("cbvralvw", [p.st("!cong", [], "( a = k -> ( %s <-> %s ) )" % (body("a"), body("k")))], "( %s <-> %s )" % (F, T))], T)
    gqk = cbv(gqx, KG.KGQEX, GK, lambda v: "( %s ` %s ) e. KEx" % (GQ, v))
    gqck = cbv(gqc, k57q.KCLGQ, GC_, lambda v: CL("( %s ` %s )" % (GQ, v), NS))
    spk = sps_ex(p, c)
    _, sN = k57r.sps_nm(p, c, g("%s e. Y" % Is))
    v5 = p.st("elexi", [p.st("5on", [], "5o e. On")], "5o e. _V")

    def pb(cc):
        ch = [c.H, cc.H]
        L = lambda lab, st: up(p, lab, st, ch)
        bN = cc.get("b e. %s" % NF)
        sPc, sFc = cc.get("%s e. _om" % Pp), cc.get("%s e. _om" % NF)
        bo = cc.st("syl2anc", [bN, sFc, p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (NF, NF))], "b e. _om")
        PB = NPk("b")
        pb_ = cc.st("syl2anc", [sPc, bo, p.st("nnacl", [], "( ( %s e. _om /\\ b e. _om ) -> %s e. _om )" % (Pp, PB))], "%s e. _om" % PB)
        pbN = cc.st("mpbid", [bN, cc.st("syl3anc", [bo, sFc, sPc, p.st("nnaord", [], "( ( b e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( b e. %s <-> %s e. %s ) )" % (NF, Pp, NF, PB, NPF))],
                                        "( b e. %s <-> %s e. %s )" % (NF, PB, NPF))], "%s e. %s" % (PB, NPF))
        GQV = cc.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % GQ)], "%s e. _V" % GQ)
        MT = {"A": C0, "G": GQ, "N": NPF, "I": NS, "J": PB}
        xd = apply(p, cc, "kcltyd", tinst(k57p.KCLTYD_H, MT), tsub(k57p.KCLTYD, MT), {"%s e. _om" % NPF: L(pn, "%s e. _om" % NPF), "%s e. _V" % GQ: GQV,
                                                                                       GK: L(gqk, GK), "%s e. _om" % NS: L(sp, "%s e. _om" % NS), GC_: L(gqck, GC_), "%s e. _om" % PB: pb_, "%s e. %s" % (PB, NPF): pbN})
        XKb = XK(PB)
        xK = cc.st("simpld", [xd], "%s e. KEx" % XKb)
        spc = L(spk, "%s e. KEx" % SPS)
        ZP = "<. 5o , <. %s , %s >. >." % (SPS, XKb)
        BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (SPS, XKb, SPS, XKb, ZP)
        zK = cc.st("simp3d", [cc.st("syl2anc", [spc, xK, p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (SPS, XKb, BIN))], BIN)], "%s e. KEx" % ZP)
        RCJ = RC(As, Pp, ZP)
        assert k56a.PY("D", "N", "b") == RCJ
        MR = {"E": As, "N": Pp, "X": ZP}
        DMR = "A. k e. %s %s = %s" % (Pp, DM(RCJ, "k"), DM(As, "k"))
        BDR = "%s = %s" % (BD(RCJ, Pp), ZP)
        assert tsub(k57b.KRCDM, MR) == "( ( %s e. KEx /\\ %s ) /\\ ( %s /\\ %s ) )" % (RCJ, KPS(RCJ, Pp), DMR, BDR)
        rc = apply(p, cc, "krcdm", tinst(k57b.KRCDM_H, MR), tsub(k57b.KRCDM, MR), {"%s e. KEx" % ZP: zK})
        rr = cc.st("simprd", [rc], "( %s /\\ %s )" % (DMR, BDR))
        dmr, bdr = cc.st("simpld", [rr], DMR), cc.st("simprd", [rr], BDR)
        # the binder domain after the parameters is the structure applied to them
        SX = "<. %s , %s >." % (SPS, XKb)
        t1 = cc.st("fveq2d", [bdr], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(RCJ, Pp), ZP))
        o2 = p.st("op2nd", [v5, p.st("opex", [], "%s e. _V" % SX)], "( 2nd ` %s ) = %s" % (ZP, SX))
        t2 = cc.st("eqtrd", [t1, cc.st("a1i", [o2], "( 2nd ` %s ) = %s" % (ZP, SX))], "( 2nd ` %s ) = %s" % (BD(RCJ, Pp), SX))
        t3 = cc.st("fveq2d", [t2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` %s )" % (BD(RCJ, Pp), SX))
        o1 = cc.st("syl2anc", [cc.st("elexd", [spc], "%s e. _V" % SPS), cc.st("elexd", [xK], "%s e. _V" % XKb),
                               p.st("op1stg", [], "( ( %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = %s )" % (SPS, XKb, SX, SPS))], "( 1st ` %s ) = %s" % (SX, SPS))
        assert DM(RCJ, Pp) == "( 1st ` ( 2nd ` %s ) )" % BD(RCJ, Pp)
        dmp = cc.st("eqtrd", [t3, o1], "%s = %s" % (DM(RCJ, Pp), SPS))
        nmp = cc.st("mpbird", [L(sN, NM(SPS, "Y")), nm_eq(p, cc, dmp, DM(RCJ, Pp), SPS, "Y")], NM(DM(RCJ, Pp), "Y"))
        pv = cc.st("syl3anc", [cc.get("D e. _V"), cc.get("N e. _V"), bo, p.st("kpyval", [], "( ( D e. _V /\\ N e. _V /\\ b e. _om ) -> %s = %s )" % (PYJ("b"), RCJ))], "%s = %s" % (PYJ("b"), RCJ))
        NMA_ = NM(DM(RCJ, "a"), "Y")

        def pk(c3):
            ch3 = [cc.H, c3.H]
            aS = c3.get("a e. %s" % NS)
            el = c3.st("syl", [aS, p.st("elsuci", [], "( a e. %s -> ( a e. %s \\/ a = %s ) )" % (NS, Pp, Pp))], "( a e. %s \\/ a = %s )" % (Pp, Pp))
            # a parameter's domain
            ca = Ctx(p, (c3.t, "a e. %s" % Pp))
            chA = [cc.H, c3.H, ca.H]
            aP = ca.get("a e. %s" % Pp)
            dma = rsp_at(p, ca, "k", "a", Pp, lambda k: "%s = %s" % (DM(RCJ, k), DM(As, k)), up(p, dmr, DMR, chA), aP)
            nma = rsp_at(p, ca, "o", "a", Pp, lambda o: NM(DM(As, o), "Y"), ca.get(NMDA), aP)
            ra = ca.st("mpbird", [nma, nm_eq(p, ca, dma, DM(RCJ, "a"), DM(As, "a"), "Y")], NMA_)
            # the structure's domain
            cb = Ctx(p, (c3.t, "a = %s" % Pp))
            cg = p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (Pp, NMA_, NM(DM(RCJ, Pp), "Y")))
            rb = cb.st("mpbird", [up(p, nmp, NM(DM(RCJ, Pp), "Y"), [cc.H, c3.H, cb.H]), cb.st("syl", [cb.get("a = %s" % Pp), cg], "( %s <-> %s )" % (NMA_, NM(DM(RCJ, Pp), "Y")))], NMA_)
            gg = c3.st("mpjaodan", [ra, rb, el], NMA_)
            r, rt = rw(p, c3, gg, NMA_, c3.st("eqcomd", [up(p, pv, "%s = %s" % (PYJ("b"), RCJ), ch3)], "%s = %s" % (RCJ, PYJ("b"))), RCJ, PYJ("b"))
            assert rt == DMN("b", "a"), rt
            return r
        return ral_intro(p, cc, "k", "a", NS, lambda k: DMN("b", k), pk)
    ral_intro(p, c, "b", "b", NF, lambda b: "A. k e. %s %s" % (NS, DMN(b, "k")), pb)
    p.done()


DM1 = K20E.DM1
Y_ = K20.Y_
XI1, XI2 = K20.XI1, K20.XI2
A1, B1, KRT = K20E.A1, K20E.B1, K20E.KRT
Z0L = K21C.Z0L
NUS = "-. %s = %s" % (K21A.USx, Z0L)
FRN = "A. d' e. %s -. ( N ` d' ) e. %s" % (NF, DM1)
STRH = (("%s = 1o" % Mm, "%s = (/)" % Qq, "N e. _V"), ("A. j e. %s ( N ` j ) e. _om" % NF, INJN, FRN), ("%s e. %s" % (DM1, PM), NUS))
KMODS_H = (K21C.KINDXA_H, STRH)
KMODS = "E. t t KMod %s" % EXTS
EV_ = "e'"
YE = "dom ( 1st ` %s )" % EV_
PR = "{ <. %s , <. L , %s >. >. , <. R , <. M , %s >. >. }" % (Is, As, KRT)
RN1 = "ran ( j e. %s |-> <. %s , <. L , %s >. >. )" % (Mm, Ks("j"), Cs("j"))
EJ = lambda j: "<. %s , <. L , %s >. >." % (Ks(j), Cs(j))
assert XI1 == "( %s u. %s )" % (PR, RN1)


def ext_o1(p):
    """( 1st ` EXT ) = A1"""
    rn1 = RN1[4:]
    dV = p.st("dmex", [p.st("fvex", [], "( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) e. _V")], "%s e. _V" % Mm)
    x1V = p.st("unex", [p.st("prex", [], "%s e. _V" % PR), p.st("rnex", [p.st("mptex", [dV], "%s e. _V" % rn1)], "%s e. _V" % RN1)], "%s e. _V" % XI1)
    x2V = p.st("rnex", [p.st("mptex", [dV], "%s e. _V" % XI2[4:])], "%s e. _V" % XI2)
    a1V = p.st("unex", [p.st("fvex", [], "( 1st ` E ) e. _V"), x1V], "%s e. _V" % A1)
    b1V = p.st("unex", [p.st("fvex", [], "( 2nd ` E ) e. _V"), x2V], "%s e. _V" % B1)
    return p.st("op1st", [a1V, b1V], "( 1st ` %s ) = %s" % (EXT, A1))


def in_dm1(p, c, o1, n, nVl, rest, entl):
    """( H -> n e. DM1 ) from ( H -> <. n , rest >. e. XI1 )"""
    ent = "<. %s , %s >." % (n, rest)
    a = c.st("syl", [entl, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, XI1, ent, A1))], "%s e. %s" % (ent, A1))
    b = c.st("eleqtrrd", [a, c.st("a1i", [o1], "( 1st ` %s ) = %s" % (EXT, A1))], "%s e. ( 1st ` %s )" % (ent, EXT))
    im = c.st("opeldmd", [nVl, c.st("a1i", [p.st("opex", [], "%s e. _V" % rest)], "%s e. _V" % rest)], "( %s e. ( 1st ` %s ) -> %s e. %s )" % (ent, EXT, n, DM1))
    return c.st("mpd", [b, im], "%s e. %s" % (n, DM1))


def kdm(p, c5, o1):
    """( H -> Ks(m') e. DM1 ) with m' e. Mm in c5"""
    mM = c5.get("%s e. %s" % (CV, Mm))
    ent = EJ(CV)
    er = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % ent), p.st("elrnmpt", [p.st("eqid", [], "%s = %s" % (RN1[4:], RN1[4:]))], "( %s e. _V -> ( %s e. %s <-> E. j e. %s %s = %s ) )" % (ent, ent, RN1, Mm, ent, EJ("j")))],
               "( %s e. %s <-> E. j e. %s %s = %s )" % (ent, RN1, Mm, ent, EJ("j")))
    ex = c5.st("sylancl", [mM, p.st("eqid", [], "%s = %s" % (ent, ent)), p.st("rspcev", [p.st("!cong", [], "( j = %s -> ( %s = %s <-> %s = %s ) )" % (CV, ent, EJ("j"), ent, ent))],
                                                                         "( ( %s e. %s /\\ %s = %s ) -> E. j e. %s %s = %s )" % (CV, Mm, ent, ent, Mm, ent, EJ("j")))],
               "E. j e. %s %s = %s" % (Mm, ent, EJ("j")))
    rn = c5.st("mpbird", [ex, c5.st("a1i", [er], "( %s e. %s <-> E. j e. %s %s = %s )" % (ent, RN1, Mm, ent, EJ("j")))], "%s e. %s" % (ent, RN1))
    x1 = c5.st("syl", [rn, p.st("elun2", [], "( %s e. %s -> %s e. %s )" % (ent, RN1, ent, XI1))], "%s e. %s" % (ent, XI1))
    return in_dm1(p, c5, o1, Ks(CV), c5.st("a1i", [p.st("fvex", [], "%s e. _V" % Ks(CV))], "%s e. _V" % Ks(CV)), "<. L , %s >." % Cs(CV), x1)


KMODSG = "E. t e. %s ( t KMod %s /\\ ( %s /\\ %s /\\ %s ) )" % (D3, EXTS, tsub(K20.AGRd, {"U": "t"}), tsub(K20.UIV, {"U": "t"}), tsub(K20.KVCALL, {"U": "t"}))


def gen_kmods(name="kmods", strong=False):
    """strong: kmodsg (k60b), the model with its agreement and canonical values"""
    if strong:
        p = P(name, "An environment with a model, extended by a structure declaration that passes Lean's checks and then by the projection constants and the eta and reduction entries, has a model that agrees with the given one on the environment's names and gives the type former and the constructor their canonical values.")
    else:
        p = P(name, "An environment with a model, extended by a structure declaration that passes Lean's checks (those of the inductive type, fresh distinct projection names, a structure not in ` Prop ` ) and then by the projection constants and the eta and reduction entries, has a model.")
    KM = KMODSG if strong else KMODS
    c = Ctx(p, KMODS_H)
    g = c.get
    tD = K20.tD_of(p, c)
    sem = apply(p, c, "ksems", tinst(K21C.KSEMS_H, {"F": "E"}), K20.SEMS, {})
    ex = apply(p, c, "kindu", K20D.KINDU_H, K20D.KINDU, {"T e. %s" % D3: tD, K20.SEMS: sem})
    scp = apply(p, c, "kindscp", K20E.KSCP_H, "%s e. KScp" % EXT, {})
    f0 = st0(p, c)
    cK, kpC, kpP, kpCP, z1, sF = f0["cK"], f0["kpC"], f0["kpP"], f0["kpCP"], f0["z1"], f0["sF"]
    sP, sA, yP = g("%s e. _om" % Pp), g("%s e. KEx" % As), g("%s e. %s" % (Y_, PM))
    assert Cs("(/)") == C0 and Fs("(/)") == NF and BC == BD(C0, Pp)
    cl0 = rsp_at(p, c, "j'", "(/)", Mm, lambda j: CL(Cs(j), "(/)"), g(K20.CLH[1]), z1)
    # the universe bounds of the fields, the structure not being in Prop
    UBE = tsub(K21A.UBH, {"F": "E"})
    UBB = lambda o: "A. k e. %s E. v e. ( KLv ` _om ) ( %s e. ( KDer ` E ) /\\ %s )" % (Fs(o), K21A.JF(o, "k", "v"), K21A.LEv("v"))
    assert UBE == "A. o e. %s %s" % (Mm, UBB("o"))
    UBAE = K21C.ADMS[0]
    assert UBAE == "( %s = %s \\/ %s )" % (K21A.USx, Z0L, UBE)
    ub = c.st("sylc", [g(NUS), g(UBAE), p.st("orel1", [], "( %s -> ( %s -> %s ) )" % (NUS, UBAE, UBE))], UBE)
    ub0 = rsp_at(p, c, "o", "(/)", Mm, UBB, ub, z1)
    MZ = {"F": "E"}
    assert tsub(k57d.UBH0, MZ) == UBB("(/)")
    KZ = tsub(k57d.KUBZ, MZ)
    assert KZ == "A. s e. %s %s" % (D1, k57d.UZf("s", "T"))
    kz = apply(p, c, "kubz", tinst(k57d.KUBZ_H, MZ), KZ, {"%s e. KEx" % C0: cK, "%s e. _om" % NF: sF, KPS(C0, NPF): kpC, UBB("(/)"): ub0})
    UZA = "A. l' e. %s %s" % (D1, UZl("l'"))
    assert UZl("l'") == k57d.UZf("l'", "T")
    uza = c.st("sylib", [kz, p.st("cbvralvw", [p.st("!cong", [], "( s = l' -> ( %s <-> %s ) )" % (k57d.UZf("s", "T"), UZl("l'")))], "( %s <-> %s )" % (KZ, UZA))], UZA)
    # the constants of the parameters' and the fields' domains
    pq1 = c.st("oveq2d", [g("%s = (/)" % Qq)], "%s = ( %s +o (/) )" % (PQ, Pp))
    pq = c.st("eqtrd", [pq1, c.st("syl", [sP, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Pp, Pp, Pp))], "( %s +o (/) ) = %s" % (Pp, Pp))], "%s = %s" % (PQ, Pp))
    NMAY = tsub(k57h.NMA, {"Y": Y_})
    nmaY, nmaYt = rw(p, c, g(K20.NMAd), K20.NMAd, pq, PQ, Pp)
    assert nmaYt == NMAY, nmaYt
    NC0 = K20.NMCj("(/)")
    assert NC0 == "A. k e. %s %s" % (NPF, NM(DM(C0, "k"), Y_))
    ncg0 = rsp_at(p, c, "j", "(/)", Mm, lambda j: "( %s /\\ %s )" % (K20.NMCj(j), K20.NMGj(j)), g(K20.NMCG), z1)
    nc0 = c.st("simpld", [ncg0], NC0)
    NMBY = tsub(k57h.NMB, {"Y": Y_})
    assert NMBY == "A. k e. %s %s" % (NF, NM(DM(BC, "k"), Y_))

    def pnb(c5):
        L5 = lambda lab, st: up(p, lab, st, [c.H, c5.H])
        wN = c5.get("w' e. %s" % NF)
        sFc, sPc = L5(sF, "%s e. _om" % NF), c5.get("%s e. _om" % Pp)
        wo = c5.st("syl2anc", [wN, sFc, p.st("elnn", [], "( ( w' e. %s /\\ %s e. _om ) -> w' e. _om )" % (NF, NF))], "w' e. _om")
        PW = NPk("w'")
        HB = "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ w' e. _om ) )" % (C0, KPS(C0, Pp), Pp)
        hb = c5.st("jca", [c5.st("jca", [L5(cK, "%s e. KEx" % C0), L5(kpCP, KPS(C0, Pp))], "( %s e. KEx /\\ %s )" % (C0, KPS(C0, Pp))), c5.st("jca", [sPc, wo], "( %s e. _om /\\ w' e. _om )" % Pp)], HB)
        bde = c5.st("syl", [hb, p.st("kbdcmp", [], "( %s -> %s = %s )" % (HB, BD(BC, "w'"), BD(C0, PW)))], "%s = %s" % (BD(BC, "w'"), BD(C0, PW)))
        d2 = c5.st("fveq2d", [bde], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(BC, "w'"), BD(C0, PW)))
        dme = c5.st("fveq2d", [d2], "%s = %s" % (DM(BC, "w'"), DM(C0, PW)))
        mem = c5.st("mpbid", [wN, c5.st("syl3anc", [wo, sFc, sPc, p.st("nnaord", [], "( ( w' e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( w' e. %s <-> %s e. %s ) )" % (NF, Pp, NF, PW, NPF))],
                                         "( w' e. %s <-> %s e. %s )" % (NF, PW, NPF))], "%s e. %s" % (PW, NPF))
        nm = rsp_at(p, c5, "k", PW, NPF, lambda k: NM(DM(C0, k), Y_), L5(nc0, NC0), mem)
        return c5.st("mpbird", [nm, nm_eq(p, c5, dme, DM(BC, "w'"), DM(C0, PW), Y_)], NM(DM(BC, "w'"), Y_))
    nmbY = ral_intro(p, c, "k", "w'", NF, lambda k: NM(DM(BC, k), Y_), pnb)
    nmAs, _ = K20.nm_as(p, c)
    kpy = apply(p, c, "kpyex", k57s.KPYEX_H, k57s.KPYEX, {KPS(As, Pp): kpP, "%s e. KEx" % C0: cK, KPS(C0, NPF): kpC, CL(C0, "(/)"): cl0, "%s e. _om" % NF: sF})
    # the old names are names of 4a's extension
    o1 = ext_o1(p)
    e1E = p.st("sseqtrri", [p.st("ssun1", [], "( 1st ` E ) C_ %s" % A1), o1], "( 1st ` E ) C_ ( 1st ` %s )" % EXT)
    dmE = p.st("ax-mp", [e1E, p.st("dmss", [], "( ( 1st ` E ) C_ ( 1st ` %s ) -> %s C_ %s )" % (EXT, Y_, DM1))], "%s C_ %s" % (Y_, DM1))
    E1 = "<. %s , <. L , %s >. >." % (Is, As)
    p1 = c.st("a1i", [p.st("ax-mp", [p.st("prid1", [p.st("opex", [], "%s e. _V" % E1)], "%s e. %s" % (E1, PR)), p.st("elun1", [], "( %s e. %s -> %s e. %s )" % (E1, PR, E1, XI1))], "%s e. %s" % (E1, XI1))],
              "%s e. %s" % (E1, XI1))
    iD = in_dm1(p, c, o1, Is, c.st("a1i", [p.st("fvex", [], "%s e. _V" % Is)], "%s e. _V" % Is), "<. L , %s >." % As, p1)
    # 4a's assignment
    BU = (tsub(K20.AGRd, {"U": "u"}), (tsub(K20.UIV, {"U": "u"}), tsub(K20.KVCALL, {"U": "u"})), tsub(K20.URd, {"U": "u"}))
    assert tstr(BU) == K20D.BODYU("u")
    c2 = Ctx(p, (c.t, "u e. %s" % D3))
    c3 = Ctx(p, (c2.t, BU))
    ch3 = [c.H, c2.H, c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    km = apply(p, c3, "kindmod", tinst(K20.KIND_H, {"U": "u"}), "u KMod %s" % EXT, {K20.SEMS: L3(sem, K20.SEMS)})
    # a name for 4a's extension
    c4 = Ctx(p, (c3.t, "%s = %s" % (EV_, EXT)))
    ch4 = [c.H, c2.H, c3.H, c4.H]
    L4 = lambda lab, st: up(p, lab, st, ch4)
    eqe = c4.get("%s = %s" % (EV_, EXT))
    eqr = c4.st("eqcomd", [eqe], "%s = %s" % (EXT, EV_))

    def toE(lab, st):
        r, rt = rw(p, c4, lab, st, eqr, EXT, EV_)
        return r, rt
    dpm, dpmt = toE(L4(g("%s e. %s" % (DM1, PM)), "%s e. %s" % (DM1, PM)), "%s e. %s" % (DM1, PM))
    assert dpmt == "%s e. %s" % (YE, PM)
    frs, frst = toE(L4(g(FRN), FRN), FRN)
    MY = {"Y": YE}
    upd = apply(p, c4, "kupdpj", tinst(k57s.KUPDP_H, MY), tsub(k57s.KUPDP, MY), {dpmt: dpm, frst: frs})
    u2D = c4.st("simp1d", [upd], "%s e. %s" % (U2, D3))
    KUPA = "A. j e. %s %s" % (NF, k57s.KUPC("j"))
    upc = c4.st("simp2d", [upd], KUPA)
    AGUE = "A. o e. %s ( %s ` o ) = ( u ` o )" % (YE, U2)
    upoE = c4.st("simp3d", [upd], AGUE)
    upo, upot = rw(p, c4, upoE, AGUE, eqe, EV_, EXT)
    assert upot == "A. o e. %s ( %s ` o ) = ( u ` o )" % (DM1, U2)
    UOB = lambda o: "( %s ` %s ) = ( u ` %s )" % (U2, o, o)

    def pag(c5):
        r = rsp_at(p, c5, "o", "w'", YE, UOB, up(p, upoE, AGUE, [c4.H, c5.H]), c5.get("w' e. %s" % YE))
        return c5.st("eqcomd", [r], "( u ` w' ) = ( %s ` w' )" % U2)
    AGD_E = "A. o e. %s ( u ` o ) = ( %s ` o )" % (YE, U2)
    agd = ral_intro(p, c4, "o", "w'", YE, lambda o: "( u ` %s ) = ( %s ` %s )" % (o, U2, o), pag)
    # the updated assignment models 4a's extension
    kmE, kmEt = toE(up(p, km, "u KMod %s" % EXT, [c3.H, c4.H]), "u KMod %s" % EXT)
    scE, scEt = toE(L4(scp, "%s e. KScp" % EXT), "%s e. KScp" % EXT)
    MA = {"T": "u", "E": EV_, "U": U2}
    assert tsub(K20B.AGD, MA) == AGD_E
    ka = apply(p, c4, "kmodagr", tinst(K20B.KMODAGR_H, MA), "%s KMod %s" % (U2, EV_), {kmEt: kmE, scEt: scE, "%s e. %s" % (U2, D3): u2D, AGD_E: agd})
    kmU, kmUt = rw(p, c4, ka, "%s KMod %s" % (U2, EV_), eqe, EV_, EXT)
    assert kmUt == "%s KMod %s" % (U2, EXT)
    # the type former's value
    e1 = rsp_at(p, c4, "o", Is, DM1, UOB, upo, L4(iD, "%s e. %s" % (Is, DM1)))
    UIV2 = tsub(K20.UIV, {"U": U2})
    uiv2 = c4.st("eqtrd", [e1, c4.get(tsub(K20.UIV, {"U": "u"}))], UIV2)
    # agreement with the old model and with 4a's assignment on the old names
    AGRu = tsub(K20.AGRd, {"U": "u"})
    assert AGRu == "A. o e. %s ( T ` o ) = ( u ` o )" % Y_

    def old_dm(c5):
        wY = c5.get("w' e. %s" % Y_)
        wD = c5.st("sseldd", [c5.st("a1i", [dmE], "%s C_ %s" % (Y_, DM1)), wY], "w' e. %s" % DM1)
        return wY, rsp_at(p, c5, "o", "w'", DM1, UOB, up(p, upo, upot, [c4.H, c5.H]), wD)

    def pagr(c5):
        wY, t2 = old_dm(c5)
        t1 = rsp_at(p, c5, "o", "w'", Y_, lambda o: "( T ` %s ) = ( u ` %s )" % (o, o), c5.get(AGRu), wY)
        return c5.st("eqtr4d", [t1, t2], "( T ` w' ) = ( %s ` w' )" % U2)
    AGRT = "A. o e. %s ( T ` o ) = ( %s ` o )" % (Y_, U2)
    agrT = ral_intro(p, c4, "o", "w'", Y_, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, U2, o), pagr)

    def pagu(c5):
        _, t2 = old_dm(c5)
        return c5.st("eqcomd", [t2], "( u ` w' ) = ( %s ` w' )" % U2)
    AGRU = "A. o e. %s ( u ` o ) = ( %s ` o )" % (Y_, U2)
    agrU = ral_intro(p, c4, "o", "w'", Y_, lambda o: "( u ` %s ) = ( %s ` %s )" % (o, U2, o), pagu)
    # the constructors' values
    KVCU2 = lambda j: "( %s ` %s ) = %s" % (U2, Ks(j), VC("D", j, U2))
    KVCu = lambda j: "( u ` %s ) = %s" % (Ks(j), VC("D", j, "u"))
    KVC2 = tsub(K20.KVCALL, {"U": U2})
    assert KVC2 == "A. j e. %s %s" % (Mm, KVCU2("j"))

    def pkv(c5):
        L5 = lambda lab, st: up(p, lab, st, [c4.H, c5.H])
        mM = c5.get("%s e. %s" % (CV, Mm))
        f3 = K20.ctor_ctx(p, c4, c5, kvc=False)
        kD = kdm(p, c5, o1)
        a1 = rsp_at(p, c5, "o", Ks(CV), DM1, UOB, L5(upo, upot), kD)
        a2 = rsp_at(p, c5, "j", CV, Mm, KVCu, c5.get(tsub(K20.KVCALL, {"U": "u"})), mM)
        mo = c5.st("syl2anc", [mM, c5.get("%s e. _om" % Mm), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (CV, Mm, Mm, CV))], "%s e. _om" % CV)
        NJm = "( %s +o %s )" % (Pp, Fs(CV))
        nj = c5.st("syl2anc", [c5.get("%s e. _om" % Pp), f3["%s e. _om" % Fs(CV)], p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Fs(CV), NJm))], "%s e. _om" % NJm)
        HN = tinst(K20A.KVCNM_H, {"J": CV, "T": "u", "U": U2, "Y": Y_})
        vn = apply(p, c5, "kvcnm", HN, "%s = %s" % (VC("D", CV, "u"), VC("D", CV, U2)),
                   dict(f3, **{"%s e. _om" % CV: mo, "%s e. %s" % (U2, D3): L5(u2D, "%s e. %s" % (U2, D3)), AGRU: L5(agrU, AGRU), "%s e. _om" % NJm: nj}))
        return c5.st("eqtrd", [c5.st("eqtrd", [a1, a2], "( %s ` %s ) = %s" % (U2, Ks(CV), VC("D", CV, "u"))), vn], KVCU2(CV))
    kvc2 = ral_intro(p, c4, "j", CV, Mm, KVCU2, pkv)
    # the projections' values
    yss, ysst = toE(c4.st("a1i", [dmE], "%s C_ %s" % (Y_, DM1)), "%s C_ %s" % (Y_, DM1))
    assert ysst == "%s C_ %s" % (Y_, YE)
    nmAE = K20D.knmss_at(p, c4, As, L4(sA, "%s e. KEx" % As), L4(yP, "%s e. %s" % (Y_, PM)), dpm, yss, L4(nmAs, NM(As, Y_)), Y=Y_, M=YE)
    tel = knmtel_at(p, c4, As, L4(sA, "%s e. KEx" % As), Pp, L4(sP, "%s e. _om" % Pp), L4(kpP, KPS(As, Pp)), YE, dpm)
    nt = c4.st("mpbid", [nmAE, tel], NTELR(As, YE, Pp))
    NMDE = tsub(NMDA, MY)
    assert NMDE == "A. o e. %s %s" % (Pp, NMD(As, YE, "o"))
    nmdE = c4.st("simpld", [nt], NMDE)
    iE, iEt = toE(L4(iD, "%s e. %s" % (Is, DM1)), "%s e. %s" % (Is, DM1))
    KNE = tsub(KNMPYD, MY)
    knm = apply(p, c4, "knmpyd", tinst(KNMPYD_H, MY), KNE, {KPS(As, Pp): L4(kpP, KPS(As, Pp)), NMDE: nmdE, "%s e. KEx" % C0: L4(cK, "%s e. KEx" % C0), KPS(C0, NPF): L4(kpC, KPS(C0, NPF)),
                                                         CL(C0, "(/)"): L4(cl0, CL(C0, "(/)")), dpmt: dpm, iEt: iE, "%s e. _om" % NF: L4(sF, "%s e. _om" % NF)})
    PVU = lambda j: "( %s ` ( N ` %s ) ) = %s" % (U2, j, KVPu(j, U2))

    def ppv(c5):
        L5 = lambda lab, st: up(p, lab, st, [c4.H, c5.H])
        hN = c5.get("h' e. %s" % NF)
        a1 = rsp_at(p, c5, "j", "h'", NF, k57s.KUPC, L5(upc, KUPA), hN)
        ho = c5.st("syl2anc", [hN, L5(L4(sF, "%s e. _om" % NF), "%s e. _om" % NF), p.st("elnn", [], "( ( h' e. %s /\\ %s e. _om ) -> h' e. _om )" % (NF, NF))], "h' e. _om")
        PYB = lambda k: "( %s e. KEx /\\ %s )" % (PYJ(k), KPS(PYJ(k), NS))
        py = rsp_at(p, c5, "c'", "h'", NF, PYB, L5(L4(kpy, k57s.KPYEX), k57s.KPYEX), hN)
        PYK, PYP = "%s e. KEx" % PYJ("h'"), KPS(PYJ("h'"), NS)
        pyK, pyP = c5.st("simpld", [py], PYK), c5.st("simprd", [py], PYP)
        MK = {"K": "h'", "U": "u"}
        lw = apply(p, c5, "kvplw", tinst(k57s.KVPLW_H, MK), tsub(k57s.KVPLW, MK), {"h' e. _om": ho, PYK: pyK, PYP: pyP})
        X = KVPu("h'", "u")
        wi = c5.st("syl", [lw, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (X, CV1, W_(X), X))], "%s = %s" % (W_(X), X))
        NMK = "A. k e. %s %s" % (NS, NM(DM(PYJ("h'"), "k"), YE))
        nk = rsp_at(p, c5, "b", "h'", NF, lambda b: "A. k e. %s %s" % (NS, NM(DM(PYJ(b), "k"), YE)), L5(knm, KNE), hN)
        MV = {"K": "h'", "U": U2, "Y": YE}
        vn = apply(p, c5, "kvpnm", tinst(k57s.KVPNM_H, MV), tsub(k57s.KVPNM, MV), {"h' e. _om": ho, "%s e. %s" % (U2, D3): L5(u2D, "%s e. %s" % (U2, D3)), dpmt: L5(dpm, dpmt),
                                                                               AGD_E: L5(agd, AGD_E), NMK: nk, PYK: pyK, PYP: pyP})
        return c5.st("eqtrd", [c5.st("eqtrd", [a1, wi], "( %s ` ( N ` h' ) ) = %s" % (U2, X)), vn], PVU("h'"))
    pvu = ral_intro(p, c4, "j", "h'", NF, PVU, ppv)
    # the model of the extension
    MS = {"U": U2, "Y": Y_}
    HS = tinst(KMODSU_H, MS)
    FS = {"T e. %s" % D3: L4(tD, "T e. %s" % D3), "%s e. %s" % (U2, D3): u2D, UIV2: uiv2, UZA: L4(uza, UZA), CL(C0, "(/)"): L4(cl0, CL(C0, "(/)")),
          "A. j e. %s %s" % (NF, PVU("j")): pvu, AGRT: agrT, NMAY: L4(nmaY, NMAY), NMBY: L4(nmbY, NMBY), KVC2: kvc2, kmUt: kmU}
    ks = apply(p, c4, "kmodsu", HS, tsub(KMODSU, MS), FS)
    assert tsub(KMODSU, MS) == "%s KMod %s" % (U2, EXTS)
    if strong:
        BG = lambda t: "( %s KMod %s /\\ ( %s /\\ %s /\\ %s ) )" % (t, EXTS, tsub(K20.AGRd, {"U": t}), tsub(K20.UIV, {"U": t}), tsub(K20.KVCALL, {"U": t}))
        assert tsub(K20.AGRd, {"U": U2}) == AGRT
        bg = c4.st("jca", [ks, c4.st("3jca", [agrT, uiv2, kvc2], "( %s /\\ %s /\\ %s )" % (AGRT, UIV2, KVC2))], BG(U2))
        rx = p.st("rspcev", [p.st("!cong", [], "( t = %s -> ( %s <-> %s ) )" % (U2, BG("t"), BG(U2)))], "( ( %s e. %s /\\ %s ) -> %s )" % (U2, D3, BG(U2), KM))
        ee = c4.st("syl2anc", [u2D, bg, rx], KM)
    else:
        tV = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % U2)
        ee = c4.st("syl", [ks, p.st("spcev", [tV, p.st("!cong", [], "( t = %s -> ( t KMod %s <-> %s KMod %s ) )" % (U2, EXTS, U2, EXTS))], "( %s KMod %s -> %s )" % (U2, EXTS, KMODS))], KMODS)
    i4 = p.st("ex", [ee], "( %s -> ( %s = %s -> %s ) )" % (c3.H, EV_, EXT, KM))
    x4 = p.st("exlimdv", [i4], "( %s -> ( E. %s %s = %s -> %s ) )" % (c3.H, EV_, EV_, EXT, KM))
    isx = p.st("isseti", [p.st("opex", [], "%s e. _V" % EXT)], "E. %s %s = %s" % (EV_, EV_, EXT))
    e3 = c3.st("mpi", [isx, x4], KM)
    r = p.st("rexlimdva", [p.st("ex", [e3], "( %s -> ( %s -> %s ) )" % (c2.H, K20D.BODYU("u"), KM))], "( %s -> ( %s -> %s ) )" % (c.H, K20D.KINDU, KM))
    c.st("mpd", [ex, r], KM)
    p.done()


if __name__ == "__main__":
    gen_knmpyd()
    gen_kmods()
    open("k57u.msrc", "w").write("\n".join(kh.L) + "\n")
