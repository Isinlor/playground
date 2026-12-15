#!/usr/bin/env python3
"""v2 copy of Step 4d (k84, second part): kctvw, the restored value of an auxiliary
constructor at its converted fields, the fields converted by k92f's family
` GQ ` (every auxiliary child by ` Q ` ).  The auxiliary constructor's
template is the recorded constructor ` O ` of the recorded Step 4a block
` E ` at the levels ` I ` applied to the argument ` A ` ; when the restored
model ` V0 ` gives the constructor's name the template's value and the old
model ` U ` gives the recorded constructor its value ` KVc ` , the
template's value applied to the converted fields (rebased onto the
argument's value, a valuation reached through the recorded constructor's
fields, k98a's ` ZHQ ` ) is the recorded constructor's pair
` <. O , ( CVQ KTu fJ ) >. ` ( ` kfldins ` , ` kiba ` , ` kict ` , ` kvcval ` ,
` kawcmp ` , ` kxtjoin ` , ` kcuapp ` ).  Writes k98c.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from k13b import D1, D2, D3, FD, KPS, up, rw, eq_sub
from k13c import ral_intro, rsp_at, AW
from k15b import R0
from k16a import DM
from k16c import XTl, xtsh_l
from k41h import Ks
from k42c import fJ
from k92f import CVQ as CVG
import k92j
from k13b import trep
from k64b import RB
from k64c import KFLDINS_H, KFLDINS_C
import k65b
import k65c
del kh.L[:]

KTW = k92b.KTW

om = lambda x: "%s e. _om" % x
PE = "( 1st ` ( 1st ` ( 2nd ` E ) ) )"
CREC = "( ( 2nd ` ( 2nd ` ( 2nd ` E ) ) ) ` O )"
RCN = "( 1st ` %s )" % CREC
CTY = "( 1st ` ( 2nd ` %s ) )" % CREC
fO = "( 2nd ` ( 2nd ` %s ) )" % CREC
AsE = "( 2nd ` ( 1st ` E ) )"
BO = "( ( KBd ` %s ) ` %s )" % (CTY, PE)
IDL = "( i' e. _om |-> <. 4o , i' >. )"
HC_ = "<. 2o , <. %s , %s >. >." % (RCN, IDL)
SPcE = "( ( KBa ` <. %s , %s >. ) ` (/) )" % (HC_, PE)
CTJ = "( ( KInst ` ( ( KInsL ` %s ) ` I ) ) ` <. A , (/) >. )" % SPcE
QQ, SDI, DVA, LVS = k65b.QQ, k65b.SDI, k65b.DVA, k65b.LVS
PRd = k65c.PRd
CVB = CVG(fJ, "B")
RBC = RB(CVB, fJ, QQ)
XTL = lambda e, n, lv, r: "( ( KXt ` %s ) ` <. %s , <. %s , <. %s , U >. >. >. )" % (e, n, lv, r)
ZHB = "%s e. %s" % (RBC, XTL(BO, fO, "L", QQ))
assert BO == k65b.BO and fO == k65c.fO
assert RBC == trep(k92j.RBQ, k65b.ZN, "B") and XTL(BO, fO, "L", QQ) == k92j.XTO(fO, "U")
KVS = "( ( V0 ` %s ) ` S )" % Ks("J")
UKV = "( U ` %s ) = ( KVc ` <. E , <. O , U >. >. )" % RCN
VKT = "%s = ( ( KI ` %s ) ` <. S , <. Z , U >. >. )" % (KVS, CTJ)
PARD = "A. k e. %s %s = %s" % (PE, DM(CTY, "k"), DM(AsE, "k"))
QQX = "%s e. %s" % (QQ, XTL(AsE, PE, "L", R0))
PF = "( %s +o %s )" % (PE, fO)
KCTV_H = ((("S e. %s" % D1, "U e. %s" % D3, "Z e. %s" % D2), ("L e. %s" % D1, "L = %s" % SDI, "I e. %s" % LVS), ("E e. _V", "A e. KEx", "%s e. KEx" % SPcE)),
          ((om(PE), om(fJ), "%s = %s" % (fO, fJ)), ("O e. _om", "%s e. KEx" % CTY, KPS(CTY, PF)), (PARD, "%s e. KEx" % AsE, KPS(AsE, PE))),
          ((QQX, ZHB, "-. %s" % PRd), (UKV, VKT)))
KCTV_C = "%s = <. O , ( %s KTu %s ) >." % (AW(KVS, fJ, RBC), CVB, fJ)


def gen_kctvw():
    p = P("kctvw", "v2: the restored value of an auxiliary constructor, its template's value, applied to the converted fields rebased onto the argument's value is the recorded constructor's pair of its index and the converted fields.")
    c = Ctx(p, KCTV_H)
    g = c.get
    for v in ("z", "n", "w"):
        assert v not in c.H.split()
    sS, sU, sZ, sL, iL, aK, spK = g("S e. %s" % D1), g("U e. %s" % D3), g("Z e. %s" % D2), g("L e. %s" % D1), g("I e. %s" % LVS), g("A e. KEx"), g("%s e. KEx" % SPcE)
    pO, fjO, ffj, oO, cK, kpc = g(om(PE)), g(om(fJ)), g("%s = %s" % (fO, fJ)), g("O e. _om"), g("%s e. KEx" % CTY), g(KPS(CTY, PF))
    foO = c.st("eqeltrd", [ffj, fjO], om(fO))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    p0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    # the argument's value and the parameters' valuation
    dvl = c.st("syl2anc", [aK, c.st("3jca", [sS, sZ, sU], "( S e. %s /\\ Z e. %s /\\ U e. %s )" % (D1, D2, D3)),
                           p.st("kilw", [], "( ( A e. KEx /\\ ( S e. %s /\\ Z e. %s /\\ U e. %s ) ) -> %s e. LW )" % (D1, D2, D3, DVA))], "%s e. LW" % DVA)
    qd = c.st("syl2anc", [sZ, dvl, p.st("kconscl", [], "( ( Z e. %s /\\ %s e. LW ) -> %s e. %s )" % (D2, DVA, QQ, D2))], "%s e. %s" % (QQ, D2))
    # 1. the template's value at Z is the recorded constant's at the levels L and the argument's value
    mT = {"A": CTJ, "B": SPcE, "D": "A", "Y": "I", "K": "(/)", "S": "S", "X": "Z", "U": "U", "Z": "Z"}
    SHZ = "A. w e. _om ( Z ` ( (/) +o w ) ) = ( Z ` w )"

    def ps(cs):
        return cs.st("fveq2d", [cs.st("syl", [cs.get("n e. _om"), p.st("nna0r", [], "( n e. _om -> ( (/) +o n ) = n )")], "( (/) +o n ) = n")], "( Z ` ( (/) +o n ) ) = ( Z ` n )")
    shz = ral_intro(p, c, "w", "n", "_om", lambda w: "( Z ` ( (/) +o %s ) ) = ( Z ` %s )" % (w, w), ps)
    ctq = c.st("a1i", [p.st("eqid", [], "%s = %s" % (CTJ, CTJ))], "%s = %s" % (CTJ, CTJ))
    tv = kasm.apply(p, c, "kfldins", tinst(KFLDINS_H, mT), tinst(KFLDINS_C, mT), {"%s = %s" % (CTJ, CTJ): ctq, "(/) e. _om": p0, SHZ: shz})
    RB0 = RB("Z", "(/)", QQ)
    assert tinst(KFLDINS_C, mT) == "( ( KI ` %s ) ` <. S , <. Z , U >. >. ) = ( ( KI ` %s ) ` <. %s , <. %s , U >. >. )" % (CTJ, SPcE, SDI, RB0)
    rb0 = c.st("syl", [qd, p.st("krb0", [], "( %s e. %s -> %s = %s )" % (QQ, D2, RB0, QQ))], "%s = %s" % (RB0, QQ))
    t1, T1 = rw(p, c, tv, tinst(KFLDINS_C, mT), rb0, RB0, QQ)
    t2, T2 = rw(p, c, t1, T1, c.st("eqcomd", [g("L = %s" % SDI)], "%s = L" % SDI), SDI, "L")
    KIC0 = "( ( KI ` %s ) ` <. S , <. Z , U >. >. )" % CTJ
    KIS = "( ( KI ` %s ) ` <. L , <. %s , U >. >. )" % (SPcE, QQ)
    assert T2 == "%s = %s" % (KIC0, KIS)
    # 2. kiba: the constant applied to the parameters
    QW = lambda r: "( w e. _om |-> ( %s ` ( (/) +o w ) ) )" % r
    KIH = lambda r: "( ( KI ` %s ) ` <. L , <. %s , U >. >. )" % (HC_, r)
    IBb = lambda i: lambda r: "( ( KI ` ( ( KBa ` <. %s , %s >. ) ` %s ) ) ` <. L , <. %s , U >. >. ) = %s" % (HC_, PE, i, r, AW(KIH(r), PE, "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r, i)))
    IBa = lambda i: "A. r e. %s %s" % (D2, IBb(i)("r"))
    kb = c.st("sylc", [pO, c.st("jca", [sL, sU], "( L e. %s /\\ U e. %s )" % (D1, D3)),
                       p.st("kiba", [kh.setex(p, HC_)], "( %s -> ( ( L e. %s /\\ U e. %s ) -> A. i e. _om %s ) )" % (om(PE), D1, D3, IBa("i")))], "A. i e. _om %s" % IBa("i"))
    kb1 = rsp_at(p, c, "i", "(/)", "_om", IBa, kb, p0)
    kb2 = rsp_at(p, c, "r", QQ, D2, IBb("(/)"), kb1, qd)
    assert IBb("(/)")(QQ) == "%s = %s" % (KIS, AW(KIH(QQ), PE, QW(QQ)))
    # 3. kict: the constant's value at the levels L
    LN = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` L ) )" % IDL
    kc = c.st("syl3anc", [sL, qd, sU, p.st("kict", [kh.setex(p, RCN), kh.setex(p, IDL)], "( ( L e. %s /\\ %s e. %s /\\ U e. %s ) -> %s = ( ( U ` %s ) ` %s ) )" % (D1, QQ, D2, D3, KIH(QQ), RCN, LN))],
              "%s = ( ( U ` %s ) ` %s )" % (KIH(QQ), RCN, LN))

    def pn(cn):
        nO = cn.get("n e. _om")
        iv = cn.st("syl", [nO, p.st("fvmpt", [p.st("!cong", [], "( i' = n -> <. 4o , i' >. = <. 4o , n >. )"), p.st("eqid", [], "%s = %s" % (IDL, IDL)), p.st("opex", [], "<. 4o , n >. e. _V")],
                                         "( n e. _om -> ( %s ` n ) = <. 4o , n >. )" % IDL)], "( %s ` n ) = <. 4o , n >." % IDL)
        e1 = cn.st("fveq1d", [cn.st("fveq2d", [iv], "( KEv ` ( %s ` n ) ) = ( KEv ` <. 4o , n >. )" % IDL)], "( ( KEv ` ( %s ` n ) ) ` L ) = ( ( KEv ` <. 4o , n >. ) ` L )" % IDL)
        e2 = cn.st("syl", [up(p, sL, "L e. %s" % D1, [c.H, cn.H]), p.st("kevpv", [kh.setex(p, "n")], "( L e. %s -> ( ( KEv ` <. 4o , n >. ) ` L ) = ( L ` n ) )" % D1)], "( ( KEv ` <. 4o , n >. ) ` L ) = ( L ` n )")
        return cn.st("eqtrd", [e1, e2], "( ( KEv ` ( %s ` n ) ) ` L ) = ( L ` n )" % IDL)
    cn = Ctx(p, (c.t, "n e. _om"))
    mq = p.st("mpteq2dva", [pn(cn)], "( %s -> %s = ( n e. _om |-> ( L ` n ) ) )" % (c.H, LN))
    lfn = c.st("syl", [c.st("syl", [sL, p.st("elmapi", [], "( L e. %s -> L : _om --> _om )" % D1)], "L : _om --> _om"), p.st("ffn", [], "( L : _om --> _om -> L Fn _om )")], "L Fn _om")
    lm = c.st("sylib", [lfn, p.st("dffn5", [], "( L Fn _om <-> L = ( n e. _om |-> ( L ` n ) ) )")], "L = ( n e. _om |-> ( L ` n ) )")
    ln = c.st("eqtr4d", [mq, lm], "%s = L" % LN)
    kc2, KC2 = rw(p, c, kc, "%s = ( ( U ` %s ) ` %s )" % (KIH(QQ), RCN, LN), ln, LN, "L")
    # 4. the recorded constructor's value at L
    VCL = "( ( KVc ` <. E , <. O , U >. >. ) ` L )"
    BODs = "( z e. %s |-> if ( %s , (/) , <. O , ( z KTu %s ) >. ) )" % (D2, PRd.replace(" ` L ) = (/)", " ` s ) = (/)"), fO)
    BODc = "( z e. %s |-> if ( %s , (/) , <. O , ( z KTu %s ) >. ) )" % (D2, PRd, fO)
    CUs = "( ( KCu ` %s ) ` <. %s , <. %s , <. s , <. %s , U >. >. >. >. )" % (CTY, PF, BODs, R0)
    KCuX = "( ( KCu ` %s ) ` <. %s , <. %s , <. L , <. %s , U >. >. >. >. )" % (CTY, PF, BODc, R0)
    VCM = "( s e. %s |-> %s )" % (D1, CUs)
    kv = c.st("syl3anc", [g("E e. _V"), c.st("elexd", [oO], "O e. _V"), c.st("elexd", [sU], "U e. _V"),
                          p.st("kvcval", [], "( ( E e. _V /\\ O e. _V /\\ U e. _V ) -> ( KVc ` <. E , <. O , U >. >. ) = %s )" % VCM)], "( KVc ` <. E , <. O , U >. >. ) = %s" % VCM)
    kv2 = c.st("syl", [sL, p.st("fvmpt", [p.st("!cong", [], "( s = L -> %s = %s )" % (CUs, KCuX)), p.st("eqid", [], "%s = %s" % (VCM, VCM)), p.st("fvex", [], "%s e. _V" % KCuX)],
                                        "( L e. %s -> ( %s ` L ) = %s )" % (D1, VCM, KCuX))], "( %s ` L ) = %s" % (VCM, KCuX))
    vcl = c.st("eqtrd", [c.st("fveq1d", [kv], "%s = ( %s ` L )" % (VCL, VCM)), kv2], "%s = %s" % (VCL, KCuX))
    url = c.st("eqtrd", [c.st("fveq1d", [g(UKV)], "( ( U ` %s ) ` L ) = %s" % (RCN, VCL)), vcl], "( ( U ` %s ) ` L ) = %s" % (RCN, KCuX))
    # V0's value at the constructor's name: the curried value applied to the parameters
    kih = c.st("eqtrd", [kc2, url], "%s = %s" % (KIH(QQ), KCuX))
    a1, A1 = eq_sub(p, c, kih, KIH(QQ), KCuX, AW(KIH(QQ), PE, QW(QQ)))
    vks = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [g(VKT), t2], "%s = %s" % (KVS, KIS)), kb2], "%s = %s" % (KVS, AW(KIH(QQ), PE, QW(QQ)))), a1], "%s = %s" % (KVS, A1))
    assert A1 == AW(KCuX, PE, QW(QQ))
    # 5. the rebased converted fields: a valuation, shifted by fJ to the parameters
    BO_K, BO_P = "%s e. KEx" % BO, KPS(BO, fO)
    ZHB_ = g(ZHB)
    # BO and its binders come from the constructor's type
    pf_ss = c.st("syl2anc", [pO, foO, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (PE, fO, PE, PF))], "%s C_ %s" % (PE, PF))
    kpP = c.st("sylc", [pf_ss, kpc, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (PE, PF, KPS(CTY, PF), KPS(CTY, PE)))], KPS(CTY, PE))
    boK = c.st("syl3anc", [cK, pO, kpP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (CTY, PE, KPS(CTY, PE), BO_K))], BO_K)
    boP = c.st("syl2anc", [c.st("jca", [cK, kpc], "( %s e. KEx /\\ %s )" % (CTY, KPS(CTY, PF))), c.st("jca", [pO, foO], "( %s e. _om /\\ %s e. _om )" % (PE, fO)),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (CTY, KPS(CTY, PF), PE, fO, BO_P))], BO_P)
    assert XTl(BO, fO, QQ, "L", "U") == XTL(BO, fO, "L", QQ)
    xs = xtsh_l(p, c, BO, boK, fO, foO, boP, RBC, ZHB_, R=QQ, Rl=qd, s_="L", t="U")
    SHF = "A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v )" % (RBC, fO, QQ)
    rbD = c.st("simpld", [xs], "%s e. %s" % (RBC, D2))
    shf0 = c.st("simprd", [xs], SHF)
    shf, SHJ = rw(p, c, shf0, SHF, ffj, fO, fJ)
    assert SHJ == "A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v )" % (RBC, fJ, QQ)
    # 6. the parameters are the rebased valuation's shift: kawcmp
    QW2 = "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (RBC, fJ)

    def pw(cw):
        wO = cw.get("w e. _om")
        e1 = cw.st("fveq2d", [cw.st("syl", [wO, p.st("nna0r", [], "( w e. _om -> ( (/) +o w ) = w )")], "( (/) +o w ) = w")], "( %s ` ( (/) +o w ) ) = ( %s ` w )" % (QQ, QQ))
        e2 = rsp_at(p, cw, "v", "w", "_om", lambda v: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (RBC, fJ, v, QQ, v), up(p, shf, SHJ, [c.H, cw.H]), wO)
        return cw.st("eqtr4d", [e1, e2], "( %s ` ( (/) +o w ) ) = ( %s ` ( %s +o w ) )" % (QQ, RBC, fJ))
    cw = Ctx(p, (c.t, "w e. _om"))
    qw = p.st("mpteq2dva", [pw(cw)], "( %s -> %s = %s )" % (c.H, QW(QQ), QW2))
    a2, A2 = eq_sub(p, c, qw, QW(QQ), QW2, A1)
    vks2 = c.st("eqtrd", [vks, a2], "%s = %s" % (KVS, A2))
    a3, A3 = eq_sub(p, c, vks2, KVS, A2, AW(KVS, fJ, RBC))
    assert A3 == AW(AW(KCuX, PE, QW2), fJ, RBC)
    kcm = c.st("syl2anc", [c.st("3jca", [c.st("a1i", [p.st("fvex", [], "%s e. _V" % KCuX)], "%s e. _V" % KCuX), pO, fjO], "( %s e. _V /\\ %s e. _om /\\ %s e. _om )" % (KCuX, PE, fJ)), rbD,
                           p.st("kawcmp", [], "( ( ( %s e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s e. %s ) -> %s = %s )" % (KCuX, PE, fJ, RBC, D2, A3, AW(KCuX, "( %s +o %s )" % (PE, fJ), RBC)))],
               "%s = %s" % (A3, AW(KCuX, "( %s +o %s )" % (PE, fJ), RBC)))
    # 7. the binder count
    pfq = c.st("oveq2d", [ffj], "%s = ( %s +o %s )" % (PF, PE, fJ))
    x1 = c.st("opeq1d", [c.st("eqcomd", [pfq], "( %s +o %s ) = %s" % (PE, fJ, PF))], "<. ( %s +o %s ) , %s >. = <. %s , %s >." % (PE, fJ, RBC, PF, RBC))
    x2 = c.st("opeq2d", [x1], "<. %s , <. ( %s +o %s ) , %s >. >. = <. %s , <. %s , %s >. >." % (KCuX, PE, fJ, RBC, KCuX, PF, RBC))
    x3 = c.st("fveq2d", [x2], "%s = %s" % (AW(KCuX, "( %s +o %s )" % (PE, fJ), RBC), AW(KCuX, PF, RBC)))
    # 8. the rebased fields are reached through the recorded constructor's binders: kcuapp
    pfO = c.st("syl2anc", [pO, foO, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (PE, fO, PF))], om(PF))
    IFZ = lambda z: "if ( %s , (/) , <. O , ( %s KTu %s ) >. )" % (PRd, z, fO)
    assert BODc == "( z e. %s |-> %s )" % (D2, IFZ("z"))
    cz = Ctx(p, (c.t, "z e. %s" % D2))
    chz = [c.H, cz.H]
    zD = cz.get("z e. %s" % D2)
    tl = cz.st("syl2anc", [zD, up(p, foO, om(fO), chz), p.st("ktulw", [], "( ( z e. %s /\\ %s e. _om ) -> ( z KTu %s ) e. LW )" % (D2, fO, fO))], "( z KTu %s ) e. LW" % fO)
    olw = cz.st("syl", [up(p, oO, "O e. _om", chz), p.st("kuomlw", [], "( O e. _om -> O e. LW )")], "O e. LW")
    pl = cz.st("syl2anc", [olw, tl, p.st("lwop", [], "( ( O e. LW /\\ ( z KTu %s ) e. LW ) -> <. O , ( z KTu %s ) >. e. LW )" % (fO, fO))], "<. O , ( z KTu %s ) >. e. LW" % fO)
    il = cz.st("ifcld", [cz.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), pl], "%s e. LW" % IFZ("z"))
    fm = p.st("fmpttd", [il], "( %s -> %s : %s --> LW )" % (c.H, BODc, D2))
    em = p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("ovex", [], "%s e. _V" % D2),
                        p.st("elmapg", [], "( ( LW e. _V /\\ %s e. _V ) -> ( %s e. %s <-> %s : %s --> LW ) )" % (D2, BODc, FD, BODc, D2))], "( %s e. %s <-> %s : %s --> LW )" % (BODc, FD, BODc, D2))
    bfd = c.st("mpbird", [fm, c.st("a1i", [em], "( %s e. %s <-> %s : %s --> LW )" % (BODc, FD, BODc, D2))], "%s e. %s" % (BODc, FD))
    XT3 = lambda e_, r: "( ( KXt ` %s ) ` <. %s , <. L , <. %s , U >. >. >. )" % (e_, PF, r)
    CUer = lambda e_, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. L , <. %s , U >. >. >. >. )" % (e_, PF, BODc, r)
    QB = lambda e_, r: "A. q e. %s %s = ( %s ` q )" % (XT3(e_, r), AW(CUer(e_, r), PF, "q"), BODc)
    RBb = lambda e_: lambda r: "( %s -> %s )" % (KPS(e_, PF), QB(e_, r))
    EBb = lambda e_: "A. r e. %s %s" % (D2, RBb(e_)("r"))
    KCA = "( %s -> ( ( ( L e. %s /\\ U e. %s ) /\\ %s e. %s ) -> A. e e. KEx %s ) )" % (om(PF), D1, D3, BODc, FD, EBb("e"))
    ka = c.st("sylc", [pfO, c.st("jca", [c.st("jca", [sL, sU], "( L e. %s /\\ U e. %s )" % (D1, D3)), bfd], "( ( L e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, BODc, FD)), p.st("kcuapp", [], KCA)],
              "A. e e. KEx %s" % EBb("e"))
    ka2 = rsp_at(p, c, "e", CTY, "KEx", EBb, ka, cK)
    ka3 = rsp_at(p, c, "r", R0, D2, RBb(CTY), ka2, r0)
    assert CUer(CTY, R0) == KCuX
    ka4 = c.st("mpd", [kpc, ka3], QB(CTY, R0))
    # the parameters' valuation is reached through the constructor's first binders
    XD = "%s = %s" % (XTL(CTY, PE, "L", R0), XTL(AsE, PE, "L", R0))
    xd = c.st("syl3anc", [c.st("3jca", [sL, r0, sU], "( L e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [cK, g("%s e. KEx" % AsE), pO], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (CTY, AsE, PE)),
                          c.st("3jca", [kpP, g(KPS(AsE, PE)), g(PARD)], "( %s /\\ %s /\\ %s )" % (KPS(CTY, PE), KPS(AsE, PE), PARD)),
                          p.st("kxtdm", [], "( ( ( L e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s /\\ %s ) ) -> %s )" % (D1, R0, D2, D3, CTY, AsE, PE, KPS(CTY, PE), KPS(AsE, PE), PARD, XD))], XD)
    qqC = c.st("eleqtrrd", [g(QQX), xd], "%s e. %s" % (QQ, XTL(CTY, PE, "L", R0)))
    XJ = "%s e. %s" % (RBC, XT3(CTY, R0))
    JH = "( ( ( L e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ ( %s e. %s /\\ %s ) )" % (D1, R0, D2, D3, CTY, KPS(CTY, PE), PE, fO, QQ, XTL(CTY, PE, "L", R0), ZHB)
    jh = c.st("jca", [c.st("jca", [c.st("3jca", [sL, r0, sU], "( L e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)),
                                   c.st("3jca", [cK, kpP, c.st("jca", [pO, foO], "( %s e. _om /\\ %s e. _om )" % (PE, fO))], "( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) )" % (CTY, KPS(CTY, PE), PE, fO))],
                             "( ( L e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (D1, R0, D2, D3, CTY, KPS(CTY, PE), PE, fO)),
                      c.st("jca", [qqC, ZHB_], "( %s e. %s /\\ %s )" % (QQ, XTL(CTY, PE, "L", R0), ZHB))], JH)
    rjx = c.st("syl", [jh, p.st("kxtjoin", [], "( %s -> %s )" % (JH, XJ))], XJ)
    ka5 = rsp_at(p, c, "q", RBC, XT3(CTY, R0), lambda q: "%s = ( %s ` %s )" % (AW(KCuX, PF, q), BODc, q), ka4, rjx)
    # 9. the body at the rebased fields
    ifx = p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "<. O , ( %s KTu %s ) >. e. _V" % (RBC, fO))], "%s e. _V" % IFZ(RBC))
    bv = c.st("syl", [rbD, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> %s = %s )" % (RBC, IFZ("z"), IFZ(RBC))), p.st("eqid", [], "%s = %s" % (BODc, BODc)), ifx],
                                        "( %s e. %s -> ( %s ` %s ) = %s )" % (RBC, D2, BODc, RBC, IFZ(RBC)))], "( %s ` %s ) = %s" % (BODc, RBC, IFZ(RBC)))
    bf = c.st("iffalsed", [g("-. %s" % PRd)], "%s = <. O , ( %s KTu %s ) >." % (IFZ(RBC), RBC, fO))
    t3 = c.st("opeq2d", [c.st("oveq2d", [ffj], "( %s KTu %s ) = ( %s KTu %s )" % (RBC, fO, RBC, fJ))], "<. O , ( %s KTu %s ) >. = <. O , ( %s KTu %s ) >." % (RBC, fO, RBC, fJ))
    tu = c.st("syl3anc", [c.st("a1i", [kh.mptex(p, CVB)], "%s e. _V" % CVB), c.st("elexd", [qd], "%s e. _V" % QQ), fjO,
                          p.st("ktueqrb", [], "( ( %s e. _V /\\ %s e. _V /\\ %s e. _om ) -> ( %s KTu %s ) = ( %s KTu %s ) )" % (CVB, QQ, fJ, RBC, fJ, CVB, fJ))],
              "( %s KTu %s ) = ( %s KTu %s )" % (RBC, fJ, CVB, fJ))
    t4 = c.st("opeq2d", [tu], "<. O , ( %s KTu %s ) >. = <. O , ( %s KTu %s ) >." % (RBC, fJ, CVB, fJ))
    R1 = AW(KVS, fJ, RBC)
    f1 = c.st("eqtrd", [c.st("eqtrd", [a3, kcm], "%s = %s" % (R1, AW(KCuX, "( %s +o %s )" % (PE, fJ), RBC))), x3], "%s = %s" % (R1, AW(KCuX, PF, RBC)))
    f2 = c.st("eqtrd", [c.st("eqtrd", [f1, ka5], "%s = ( %s ` %s )" % (R1, BODc, RBC)), bv], "%s = %s" % (R1, IFZ(RBC)))
    f3 = c.st("eqtrd", [c.st("eqtrd", [f2, bf], "%s = <. O , ( %s KTu %s ) >." % (R1, RBC, fO)), t3], "%s = <. O , ( %s KTu %s ) >." % (R1, RBC, fJ))
    c.st("eqtrd", [f3, t4], KCTV_C)
    p.done()


if __name__ == "__main__":
    gen_kctvw()
    open("k98c.msrc", "w").write("\n".join(kh.L) + "\n")
