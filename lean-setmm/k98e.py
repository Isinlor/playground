#!/usr/bin/env python3
"""v2 (k98, fifth part): the tree of ` kctvb ` in the form of k92o's
` KTw ` value, toward the constructor fact ` HC ` for a former with a Step 4b
container.  kchv0: at a branch ` Y ` of a label ` X ` whose recursive
position has no binders, the recursive field's value ` V ` applied to the
branch's valuation is ` V ` ( ` kvyxt ` , ` kxtsh ` , ` kaw0 ` ).  kctvbt: the
body of the recorded constructor's value at the converted fields rebased
onto the parameters is the tree with the label ` <. O , ( CV_GW KTu fJ ) >. `
(the blanked converted valuation, ` kzrw ` ), the branches
` ( SELF X. { (/) } ) ` ( ` kbrz ` at that label, which lies in the labels at
the witness), and at a branch ` <. k , (/) >. ` the image under ` Q ` of the
fields' value at ` k ` (the converted valuation's entry there, a field
targeting the own former, which is auxiliary; ` kchv0 ` ).  Writes
k98e.msrc."""
import kh
from kh import P
from kind import Ctx
import kasm
from kasm import tinst
from k13b import D1, D2, D3, up, rw, eq_sub
from k13c import ral_intro, rsp_at, AW
from k16c import xtsh_l
from k24a import KXT, SH, KSB, DM, UT, LB, RP, NY, VQ, BR, VY, LAB
from k24b import fo, KBR_H, br_common, br_at, labs, kxtsh_q
from k24l import KVYXT_H, KVYXT_C
from k41h import Os
from k42d import RPJ, PRs
from k64b import RB
from k92a import SELF
from k92c import CVG as CVW, IFC, KF, COND
from k92d import V0 as V0D
from k92d import KBRZ_H, KBRZ_C
from k92f import GQ, CVQ, gq_at
from k92h import KZRW_H, KZRW
from k40a import TGK
from k44m import grp
import k98c
from k98d import TRb
del kh.L[:]

om = lambda x: "%s e. _om" % x

# ------------------------------------------------------------------ kchv0
X1, K1 = "( 1st ` X )", "( 1st ` Y )"
DMy = DM("D", X1, K1)
DMc = DM("D", "C", K1)
VYc = VY("D", "S", "T", "Z", "<. X , Y >.")
NYC0 = "%s = (/)" % NY(DMc)
KCHV0_H = (KVYXT_H, ("%s = C" % X1, NYC0, "V e. _V"))
KCHV0_C = "%s = V" % AW("V", NY(DMc), VYc)


def gen_kchv0():
    p = P("kchv0", "A recursive field's value at a branch of a label, applied to the branch's valuation, is the value when the recursive position has no binders.")
    c = Ctx(p, KCHV0_H)
    g = c.get
    vy = kasm.apply(p, c, "kvyxt", KVYXT_H, KVYXT_C, {})
    VQX = VQ("D", "S", "T", "Z", "X")
    XTy = KXT(DMy, NY(DMy), "S", SH(VQX, KSB(fo(X1), K1)), UT("D", "T"))
    kR = c.st("simplrd", [vy], "%s e. %s" % (K1, RP("D", X1)))
    vX = c.st("simprld", [vy], "%s e. %s" % (VYc, XTy))
    com = br_common(p, c)
    L = labs(com)
    b = br_at(p, c, L, K1, kR, sbk="ksbkg")
    sh = kxtsh_q(p, c, DMy, b["dK"], SH(VQX, KSB(fo(X1), K1)), b["shd"], NY(DMy), b["nY"], b["kpd"], UT("D", "T"), L["ut"], VYc, vX, kv="j")
    vD = c.st("simpld", [sh], "%s e. %s" % (VYc, D2))
    a0 = c.st("syl2anc", [g("V e. _V"), vD, p.st("kaw0", [], "( ( V e. _V /\\ %s e. %s ) -> %s = V )" % (VYc, D2, AW("V", "(/)", VYc)))], "%s = V" % AW("V", "(/)", VYc))
    e0, A0 = eq_sub(p, c, g(NYC0), NY(DMc), "(/)", AW("V", NY(DMc), VYc))
    assert A0 == AW("V", "(/)", VYc)
    c.st("eqtrd", [e0, a0], KCHV0_C)
    p.done()


# ------------------------------------------------------------------ kctvbt
fJ, fO, QQ, RBC, BO = k98c.fJ, k98c.fO, k98c.QQ, k98c.RBC, k98c.BO
CVB = CVQ(fJ, "B")
assert RBC == RB(CVB, fJ, QQ)
CWB = CVW(fJ, "B")
LBX = "<. O , ( %s KTu %s ) >." % (CWB, fJ)
LBE = LB("E", "L", "W", QQ)
SELFJ = SELF("D", "J")
SX = "( %s X. { (/) } )" % SELFJ
OJ = Os("J")
CHQ = lambda y: "( Q ` ( B ` ( KSb ` <. %s , suc ( 1st ` %s ) >. ) ) )" % (fJ, y)
TV = "( %s LWm LamL y e. %s %s )" % (LBX, SX, CHQ("y"))
MBR = {"D": "E", "S": "L", "T": "W", "Z": QQ, "X": LBX}
V0O = "A. k e. %s %s = (/)" % (RP("E", "O"), NY(DM("E", "O", "k")))
_kbr = [l for l in kasm.leaves(tinst(KBR_H, MBR))]
KCTVBT_H = ((("S e. %s" % D1, "U e. %s" % D3, "Z e. %s" % D2), ("A e. KEx", "O e. _om", "D e. _V"), ("J e. _V", "B e. %s" % D2, om(fJ))),
            (("%s = %s" % (fO, fJ), "%s = %s" % (SELFJ, RP("E", "O")), V0O), ("%s e. KEx" % BO, k98c.KPS(BO, fO), k98c.ZHB), ("-. %s" % PRs, "-. %s e. N" % OJ)),
            grp(_kbr))
KCTVBT_C = "%s = %s" % (TRb(RBC), TV)


def gen_kctvbt():
    p = P("kctvbt", "The tree of a Step 4b constructor's value at the converted fields rebased onto the parameters has the label of the blanked converted fields, the branches at the recursive positions, and at each the image under ` Q ` of the fields' value there.")
    c = Ctx(p, KCTVBT_H)
    g = c.get
    sS, sU, sZ, aK, oO, sB, fjO = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2), g("A e. KEx"), g("O e. _om"), g("B e. %s" % D2), g(om(fJ))
    ffj, sfe, v0o = g("%s = %s" % (fO, fJ)), g("%s = %s" % (SELFJ, RP("E", "O"))), g(V0O)
    foO = c.st("eqeltrd", [ffj, fjO], om(fO))
    # the parameters' valuation
    DVA = k98c.DVA
    dvl = c.st("syl2anc", [aK, c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( A e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (D1, D2, D3, DVA))], "%s e. LW" % DVA)
    qd = c.st("syl2anc", [sZ, dvl, p.st("kconscl", [], "( ( Z e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, DVA, QQ, D2))], "%s e. %s" % (QQ, D2))
    # the rebased fields: a valuation whose shift by fO is the parameters
    xs = xtsh_l(p, c, BO, g("%s e. KEx" % BO), fO, foO, g(k98c.KPS(BO, fO)), RBC, g(k98c.ZHB), R=QQ, Rl=qd, s_="L", t="U")
    SHF = "A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v )" % (RBC, fO, QQ)
    shf = c.st("simprd", [xs], SHF)
    wv = [x for x in ("w", "n", "j", "x") if x not in c.H.split() and x not in RBC.split() and x not in QQ.split()][0]
    cv = Ctx(p, (c.t, "%s e. _om" % wv))
    sv = rsp_at(p, cv, "v", wv, "_om", lambda v: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (RBC, fO, v, QQ, v), up(p, shf, SHF, [c.H, cv.H]), cv.get("%s e. _om" % wv))
    SHR = SH(RBC, fO)
    SHW = "( %s e. _om |-> ( %s ` ( %s +o %s ) ) )" % (wv, RBC, fO, wv)
    assert SHR == "( v e. _om |-> ( %s ` ( %s +o v ) ) )" % (RBC, fO)
    cbs = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = %s -> ( %s ` ( %s +o v ) ) = ( %s ` ( %s +o %s ) ) )" % (wv, RBC, fO, RBC, fO, wv))], "%s = %s" % (SHR, SHW))], "%s = %s" % (SHR, SHW))
    QV = "( %s e. _om |-> ( %s ` %s ) )" % (wv, QQ, wv)
    m1 = c.st("eqtrd", [cbs, p.st("mpteq2dva", [sv], "( %s -> %s = %s )" % (c.H, SHW, QV))], "%s = %s" % (SHR, QV))
    qfn = c.st("syl", [c.st("syl", [qd, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (QQ, D2, QQ))], "%s : _om --> LW" % QQ),
                       p.st("ffn", [], "( %s : _om --> LW -> %s Fn _om )" % (QQ, QQ))], "%s Fn _om" % QQ)
    qm = c.st("sylib", [qfn, p.st("dffn5", [], "( %s Fn _om <-> %s = %s )" % (QQ, QQ, QV))], "%s = %s" % (QQ, QV))
    sheq = c.st("eqtr4d", [m1, qm], "%s = %s" % (SHR, QQ))
    # the label: kzrw , then the truncation
    mZ = {"V": "B", "R": QQ}
    kz = kasm.apply(p, c, "kzrw", tinst(KZRW_H, mZ), tinst(KZRW, mZ), {})
    RBW = RB(CWB, fJ, QQ)
    ZRR = "( v e. _om |-> if ( ( v e. %s /\\ %s e. %s ) , (/) , ( %s ` v ) ) )" % (fO, KSB(fO, "suc v"), RP("E", "O"), RBC)
    assert tinst(KZRW, mZ) == "%s = %s" % (ZRR, RBW)
    LABR = LAB("E", "O", RBC)
    assert LABR == "<. O , ( %s KTu %s ) >." % (ZRR, fO)
    tu = c.st("syl3anc", [c.st("a1i", [kh.mptex(p, CWB)], "%s e. _V" % CWB), c.st("elexd", [qd], "%s e. _V" % QQ), fjO,
                          p.st("ktueqrb", [], "( ( %s e. _V /\\ %s e. _V /\\ %s e. _om ) -> ( %s KTu %s ) = ( %s KTu %s ) )" % (CWB, QQ, fJ, RBW, fJ, CWB, fJ))],
              "( %s KTu %s ) = ( %s KTu %s )" % (RBW, fJ, CWB, fJ))
    l1 = c.st("oveq12d", [kz, ffj], "( %s KTu %s ) = ( %s KTu %s )" % (ZRR, fO, RBW, fJ))
    l2 = c.st("eqtrd", [l1, tu], "( %s KTu %s ) = ( %s KTu %s )" % (ZRR, fO, CWB, fJ))
    labeq = c.st("opeq2d", [l2], "%s = %s" % (LABR, LBX))
    # the tree with the label and the parameters rewritten
    T0 = TRb(RBC)
    e1, T1 = eq_sub(p, c, labeq, LABR, LBX, T0)
    e2, T2 = eq_sub(p, c, sheq, SHR, QQ, T1)
    BRS = "( %s \" { %s } )" % (BR("E", "L", "W", QQ), LBX)
    CH2 = lambda y: AW("( %s ` %s )" % (RBC, KSB(fO, "suc ( 1st ` %s )" % y)), NY(DM("E", "O", "( 1st ` %s )" % y)), VY("E", "L", "W", QQ, "<. %s , %s >." % (LBX, y)))
    assert T2 == "( %s LWm LamL y e. %s %s )" % (LBX, BRS, CH2("y")), T2[:400]
    # the branches: kbrz at the label, which lies in the labels at the witness
    ckv = "( %s KTu %s ) e. _V" % (CWB, fJ)
    o1eq = c.st("syl2anc", [c.st("elexd", [oO], "O e. _V"), c.st("a1i", [p.st("ovex", [], ckv)], ckv),
                            p.st("op1stg", [], "( ( O e. _V /\\ %s ) -> ( 1st ` %s ) = O )" % (ckv, LBX))], "( 1st ` %s ) = O" % LBX)
    O1 = "( 1st ` %s )" % LBX
    v0x, V0X = rw(p, c, v0o, V0O, c.st("eqcomd", [o1eq], "O = %s" % O1), "O", O1)
    assert V0X == tinst(V0D, MBR), V0X[:300]
    KBC = tinst(KBRZ_C, MBR)
    assert KBC == "%s = ( %s X. { (/) } )" % (BRS, RP("E", O1)), KBC[:300]
    kb = kasm.apply(p, c, "kbrz", tinst(KBRZ_H, MBR), KBC, {V0X: v0x})
    kb2, KB2 = rw(p, c, kb, KBC, o1eq, O1, "O")
    brs, KB3 = rw(p, c, kb2, KB2, c.st("eqcomd", [sfe], "%s = %s" % (RP("E", "O"), SELFJ)), RP("E", "O"), SELFJ)
    assert KB3 == "%s = %s" % (BRS, SX)
    e3, T3 = eq_sub(p, c, brs, BRS, SX, T2)
    assert T3 == "( %s LWm LamL y e. %s %s )" % (LBX, SX, CH2("y"))
    # the children: at a branch, the converted entry of a field targeting the own former
    assert "y" not in c.H.split()
    rps = c.st("syl2anc", [g("D e. _V"), g("J e. _V"), p.st("kmrpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, fJ))], "%s C_ %s" % (RPJ, fJ))
    bf = c.st("syl", [sB, p.st("elmapi", [], "( B e. %s -> B : _om --> LW )" % D2)], "B : _om --> LW")
    SCb = lambda k: "%s = %s" % (TGK("D", "J", k), OJ)
    assert SELFJ == "{ k e. %s | %s }" % (RPJ, SCb("k"))
    K1y = "( 1st ` y )"
    IY = KSB(fJ, "suc %s" % K1y)
    CHy = "( %s ` %s )" % (RBC, KSB(fO, "suc %s" % K1y))

    def pt(cy):
        ch = [c.H, cy.H]
        Ly = lambda lab, st: up(p, lab, st, ch)
        ySX = cy.get("y e. %s" % SX)
        yB = cy.st("eleqtrrd", [ySX, Ly(brs, "%s = %s" % (BRS, SX))], "y e. %s" % BRS)
        kS = cy.st("syl", [ySX, p.st("xp1st", [], "( y e. %s -> %s e. %s )" % (SX, K1y, SELFJ))], "%s e. %s" % (K1y, SELFJ))
        el = p.st("elrab", [p.st("!cong", [], "( k = %s -> ( %s <-> %s ) )" % (K1y, SCb("k"), SCb(K1y)))], "( %s e. %s <-> ( %s e. %s /\\ %s ) )" % (K1y, SELFJ, K1y, RPJ, SCb(K1y)))
        kb_ = cy.st("sylib", [kS, el], "( %s e. %s /\\ %s )" % (K1y, RPJ, SCb(K1y)))
        kR, kT = cy.st("simpld", [kb_], "%s e. %s" % (K1y, RPJ)), cy.st("simprd", [kb_], SCb(K1y))
        kE = cy.st("eleqtrd", [kS, Ly(sfe, "%s = %s" % (SELFJ, RP("E", "O")))], "%s e. %s" % (K1y, RP("E", "O")))
        ny0 = rsp_at(p, cy, "k", K1y, RP("E", "O"), lambda k: "%s = (/)" % NY(DM("E", "O", k)), Ly(v0o, V0O), kE)
        # the entry of the rebased converted fields there
        kF = cy.st("sseldd", [Ly(rps, "%s C_ %s" % (RPJ, fJ)), kR], "%s e. %s" % (K1y, fJ))
        fjy = Ly(fjO, om(fJ))
        kO = cy.st("syl2anc", [kF, fjy, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (K1y, fJ, fJ, K1y))], om(K1y))
        KR = "( %s e. %s /\\ %s = %s )" % (IY, fJ, KSB(fJ, "suc %s" % IY), K1y)
        kr = cy.st("syl2anc", [fjy, kF, p.st("ksbreg", [], "( ( %s e. _om /\\ %s e. %s ) -> %s )" % (fJ, K1y, fJ, KR))], KR)
        iF, ik = cy.st("simpld", [kr], "%s e. %s" % (IY, fJ)), cy.st("simprd", [kr], "%s = %s" % (KSB(fJ, "suc %s" % IY), K1y))
        iO = cy.st("syl2anc", [iF, fjy, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (IY, fJ, fJ, IY))], om(IY))
        c1 = cy.st("fveq2d", [cy.st("fveq2d", [cy.st("opeq1d", [Ly(ffj, "%s = %s" % (fO, fJ))], "<. %s , suc %s >. = <. %s , suc %s >." % (fO, K1y, fJ, K1y))],
                                         "%s = %s" % (KSB(fO, "suc %s" % K1y), IY))], "%s = ( %s ` %s )" % (CHy, RBC, IY))
        RBI = "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (IY, fJ, CVB, IY, QQ, IY, fJ)
        RBu = lambda u: "if ( %s e. %s , ( %s ` %s ) , ( %s ` ( KSb ` <. %s , %s >. ) ) )" % (u, fJ, CVB, u, QQ, u, fJ)
        assert RBC == "( u e. _om |-> %s )" % RBu("u") and RBu(IY) == RBI
        rbx = p.st("ifex", [p.st("fvex", [], "( %s ` %s ) e. _V" % (CVB, IY)), p.st("fvex", [], "( %s ` ( KSb ` <. %s , %s >. ) ) e. _V" % (QQ, IY, fJ))], "%s e. _V" % RBI)
        c2 = cy.st("syl", [iO, p.st("fvmpt", [p.st("!cong", [], "( u = %s -> %s = %s )" % (IY, RBu("u"), RBI)), p.st("eqid", [], "%s = %s" % (RBC, RBC)), rbx],
                                     "( %s e. _om -> ( %s ` %s ) = %s )" % (IY, RBC, IY, RBI))], "( %s ` %s ) = %s" % (RBC, IY, RBI))
        c3 = cy.st("iftrued", [iF], "%s = ( %s ` %s )" % (RBI, CVB, IY))
        GQI = "( ( %s ` %s ) ` ( B ` %s ) )" % (GQ, KSB(fJ, "suc %s" % IY), IY)
        CVi = lambda i: "if ( %s e. %s , ( ( %s ` ( KSb ` <. %s , suc %s >. ) ) ` ( B ` %s ) ) , ( B ` %s ) )" % (i, fJ, GQ, fJ, i, i, i)
        assert CVB == "( i e. _om |-> %s )" % CVi("i")
        cvx = p.st("ifex", [p.st("fvex", [], "%s e. _V" % GQI), p.st("fvex", [], "( B ` %s ) e. _V" % IY)], "%s e. _V" % CVi(IY))
        c4 = cy.st("syl", [iO, p.st("fvmpt", [p.st("!cong", [], "( i = %s -> %s = %s )" % (IY, CVi("i"), CVi(IY))), p.st("eqid", [], "%s = %s" % (CVB, CVB)), cvx],
                                     "( %s e. _om -> ( %s ` %s ) = %s )" % (IY, CVB, IY, CVi(IY)))], "( %s ` %s ) = %s" % (CVB, IY, CVi(IY)))
        c5 = cy.st("iftrued", [iF], "%s = %s" % (CVi(IY), GQI))
        GQK = "( ( %s ` %s ) ` ( B ` %s ) )" % (GQ, K1y, IY)
        c6 = cy.st("fveq1d", [cy.st("fveq2d", [ik], "( %s ` %s ) = ( %s ` %s )" % (GQ, KSB(fJ, "suc %s" % IY), GQ, K1y))], "%s = %s" % (GQI, GQK))
        # the family at a field targeting the own former, which is auxiliary
        g1 = gq_at(p, cy, K1y, kO)
        nT = cy.st("mtbird", [Ly(g("-. %s e. N" % OJ), "-. %s e. N" % OJ), cy.st("eleq1d", [kT], "( %s e. N <-> %s e. N )" % (TGK("D", "J", K1y), OJ))], "-. %s e. N" % TGK("D", "J", K1y))
        cnd = cy.st("jca", [kR, cy.st("jca", [Ly(g("-. %s" % PRs), "-. %s" % PRs), nT], "( -. %s /\\ -. %s e. N )" % (PRs, TGK("D", "J", K1y)))], COND(K1y))
        g2 = cy.st("iftrued", [cnd], "%s = %s" % (IFC(K1y), KF))
        g3 = cy.st("eqtrd", [g1, g2], "( %s ` %s ) = %s" % (GQ, K1y, KF))
        BI = "( B ` %s )" % IY
        bL = cy.st("ffvelcdmd", [Ly(bf, "B : _om --> LW"), iO], "%s e. LW" % BI)
        f1 = cy.st("fveq1d", [g3], "%s = ( %s ` %s )" % (GQK, KF, BI))
        assert KF == "( w' e. LW |-> ( Q ` w' ) )"
        f2 = cy.st("syl", [bL, p.st("fvmpt", [p.st("!cong", [], "( w' = %s -> ( Q ` w' ) = ( Q ` %s ) )" % (BI, BI)), p.st("eqid", [], "%s = %s" % (KF, KF)), p.st("fvex", [], "( Q ` %s ) e. _V" % BI)],
                                     "( %s e. LW -> ( %s ` %s ) = ( Q ` %s ) )" % (BI, KF, BI, BI))], "( %s ` %s ) = ( Q ` %s )" % (KF, BI, BI))
        QB = "( Q ` %s )" % BI
        assert QB == CHQ("y")
        ch1 = cy.st("eqtrd", [c1, c2], "%s = %s" % (CHy, RBI))
        ch2 = cy.st("eqtrd", [cy.st("eqtrd", [ch1, c3], "%s = ( %s ` %s )" % (CHy, CVB, IY)), c4], "%s = %s" % (CHy, CVi(IY)))
        ch3 = cy.st("eqtrd", [cy.st("eqtrd", [ch2, c5], "%s = %s" % (CHy, GQI)), c6], "%s = %s" % (CHy, GQK))
        ch4 = cy.st("eqtrd", [cy.st("eqtrd", [ch3, f1], "%s = ( %s ` %s )" % (CHy, KF, BI)), f2], "%s = %s" % (CHy, QB))
        # the child applied to the branch's valuation
        MC = dict(MBR, Y="y", C="O", V=CHy)
        HC0, CC0 = tinst(KCHV0_H, MC), tinst(KCHV0_C, MC)
        assert CC0 == "%s = %s" % (CH2("y"), CHy), CC0[:300]
        kc = kasm.apply(p, cy, "kchv0", HC0, CC0, {"y e. %s" % BRS: yB, "%s = O" % O1: Ly(o1eq, "%s = O" % O1),
                                                    "%s = (/)" % NY(DM("E", "O", K1y)): ny0, "%s e. _V" % CHy: cy.st("a1i", [p.st("fvex", [], "%s e. _V" % CHy)], "%s e. _V" % CHy)})
        return cy.st("eqtrd", [kc, ch4], "%s = %s" % (CH2("y"), CHQ("y")))
    al = ral_intro(p, c, "y", "y", SX, lambda y: "%s = %s" % (CH2(y), CHQ(y)), pt)
    LM2, LMQ = "LamL y e. %s %s" % (SX, CH2("y")), "LamL y e. %s %s" % (SX, CHQ("y"))
    lq = c.st("syl", [al, p.st("lamleq", [], "( A. y e. %s %s = %s -> %s = %s )" % (SX, CH2("y"), CHQ("y"), LM2, LMQ))], "%s = %s" % (LM2, LMQ))
    e4 = c.st("oveq2d", [lq], "( %s LWm %s ) = ( %s LWm %s )" % (LBX, LM2, LBX, LMQ))
    assert "( %s LWm %s )" % (LBX, LMQ) == TV
    c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [e1, e2], "%s = %s" % (T0, T2)), e3], "%s = %s" % (T0, T3)), e4], KCTVBT_C)
    p.done()


if __name__ == "__main__":
    gen_kchv0()
    gen_kctvbt()
    open("k98e.msrc", "w").write("\n".join(kh.L) + "\n")
