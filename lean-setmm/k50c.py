#!/usr/bin/env python3
"""Step 4c, M5 (k50, third part), ported from k35e: the recursive fields'
domains of a mutual block at the constant values ` KMut ` .  The blanked
valuation reached through the first ` K ` fields ( kmzrxk , from k40e's
` kmzrxt ` ); the domain of recursive field ` K ` , the target former
applied to the parameters and to index arguments that derivably have that
former's binder types, contains ` (/) ` at the blanked valuation
( kmsrcp , by k40f's ` kmspfi ` at the target former, whose value at
` KMut ` is the iterated lambda into ` 1o ` : ` mut_at_I ` ), for every
recursive field by induction over the fields ( kmsrc ); it has the value
` 1o ` ( kmspone ), so every recursive field domain is a subset of ` 1o `
( kmhr0 ).  The per-field facts about the target former are stated for
every recursive field ( ` A. k e. RPJ ` ).  Writes k50c.msrc."""
import inspect
import kh
from kh import P
from kind import Ctx, tstr, CL
from k13b import D1, D2, D3, FD, KPS, up
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k15b import R0
import k15d
from k16a import BD, DM
from k16d import kxtdm_inst, kps_le_n
from k19a import NM, PM
import k20d as K20D
from k24b import one_fd
from k28d import z0f_fd
from k30o import xtshr_b, grp
import k35c as K35C
from k35c import XTs, Z0
from k35e import KPRFT_H, KPRFT, PRFB, BDN, KGNM_H, GSB
import k40e
import k40f
from k40a import MTF, MTFbody, MUT as UT, MUTbody, KTG
from k41h import Pp, NF, Mm, Cs, Fs, Ks, Os, Ie, Ae, Qe
from k41a import Bs
from k42h import NMS, CJ, dmK, NYK, BK, SPKb, Qk, NNk, Ak, Ik, ICk, TGk, TGF
from k43b import GC, GCo
from k44m import conj_split
from k45d import FORM, IXA, TGFA, SPKA
from k45b import pick
from k50a import DIST, in_nms
from k50b import UNIFE
del kh.L[:]

UTt = k40e.UTt
fJ, RPJ, BJ = k40e.fJ, k40e.RPJ, k40e.BJ
assert R0 == Z0 and BJ == BD(CJ, Pp)
ONE = "( h e. %s |-> 1o )" % D2

# ------------------------------------------------------------------ kmzrxk
SNRK = k40e.SNR.replace("A. i e. %s ( -." % fJ, "A. i e. K ( -.", 1)
SRCK = k40e.SRC.replace("A. i e. %s A. g" % RPJ, "A. i e. ( %s i^i K ) A. g" % RPJ, 1)
assert SNRK != k40e.SNR and SRCK != k40e.SRC
KZK_H = (k40e.KZR_H[0], k40e.KZR_H[1], (k40e.KZR_H[2][0], (SNRK, SRCK), ("K e. _om", "K C_ %s" % fJ)))
KMZRXK = "A. x e. %s %s e. %s" % (k40e.XTn("K", "U"), k40e.ZRn("K", "x"), k40e.XTn("K", UTt))


def _src_kmzrxk():
    import k35e
    s = inspect.getsource(k40e.gen_kmzrxt)
    t = inspect.getsource(k35e._src_kzrxk)
    start = t.index("reps = [")
    end = t.index("    ]\n", start)
    reps = eval(t[start + len("reps = "):end + 6])
    head = [('def gen_kmzrxt():', 'def gen_kmzrxk():', 1),
            (s.split("\n")[1].strip(), 'p = P("kmzrxk", "A valuation reached through the first ` K ` fields of a constructor of a mutual block at constant values ` U ` , with ` (/) ` at the recursive positions, '
                                       'is reached at ` KMut ` , when below ` K ` the non-recursive domains take the same values there and the recursive domains contain ` (/) ` .")', 1)]
    for a, b, n in head + reps[2:]:
        cnt = s.count(a)
        assert cnt >= 1 and (n is None or cnt == n), (cnt, a[:90])
        s = s.replace(a, b)
    return s


_g = dict(vars(k40e))
_g.update(SNRK=SNRK, SRCK=SRCK, KZK_H=KZK_H)
exec(_src_kmzrxk(), _g)
gen_kmzrxk = _g["gen_kmzrxk"]

# ------------------------------------------------------------------ the target former of field K
TK, AK, IK, QK, NNK = TGk("K"), Ak("K"), Ik("K"), Qk("K"), NNk("K")
DMK, NYKK, BKK = dmK("K"), NYK("K"), BK("K")
GCK = GSB(BKK, NNK)
RFbK = "( %s e. KEx /\\ %s e. _om /\\ A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o )" % (DMK, NYKK, NYKK, DMK)
MAPK = {"U": UTt, "E": CJ, "N": Pp, "K": "K", "B": DMK, "L": NYKK, "A": AK, "M": NNK, "G": GCK}
TYKH = tinst(K35C.KTYK_H, MAPK)
DERK = TYKH[2][1]
AGU = "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt
SPKK = SPKb("K")
# the facts about the target former of field K (from the block's shape at the target)
TGL = ["%s e. %s" % (TK, NF), "%s e. KEx" % AK, CL(AK, "(/)"), "%s e. _om" % NNK, KPS(AK, NNK), NM(AK, "Y"), "%s e. _om" % IK]
KMSRCP_L = ["K e. %s" % RPJ, "Z e. %s" % XTs(CJ, Pp, "S", Z0, UTt), "%s KMod F" % UTt, "%s e. KEx" % CJ, "%s e. _om" % Pp, KPS(CJ, Pp), RFbK,
            "Y e. %s" % PM, SPKK, DERK, AGU, "%s e. _om" % NF, DIST] + TGL
KMSRCP_H = (KZK_H, grp(KMSRCP_L[:8]), grp(KMSRCP_L[8:]))
SRCAT = lambda k: "A. g e. %s (/) e. %s" % (k40e.XTn(k, "U"), "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (dmK(k), k40e.ZRn(k, "g"), UTt))
KMSRCP = SRCAT("K")
assert "A. i e. %s %s" % (RPJ, SRCAT("i")) == k40e.SRC


def mspk_parts(k, Y):
    BKs, NNs = BK(k), NNk(k)
    A_ = "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (NNs, BKs)
    B_ = "( %s KSp %s ) = %s" % (BKs, NNs, ICk(k))
    C_ = "A. w e. %s ( %s KAg ( %s +o w ) ) = <. (/) , ( ( %s +o %s ) +o w ) >." % (Pp, BKs, Qk(k), NYK(k), k)
    D_ = "A. o e. %s %s" % (NNs, NM("( %s KAg o )" % BKs, Y))
    assert "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (A_, B_, C_, D_) == tsub(SPKb(k), {"Y": Y})
    return BKs, (A_, B_, C_, D_)


def mut_at_I(p, c, e, el, sD, tl, sl, nfl, distl, iol):
    """( H -> ( ( KMut ` I_e ) ` S ) = KCu ( A_e , P + Q_e , ONE , S , Z0 , T ) ) : the former's value at KMut is the lambda into 1o"""
    tV = c.st("elexd", [tl], "T e. _V")
    utb = MUTbody("D", "T")
    UB = lambda n: "if ( %s e. %s , %s , ( T ` %s ) )" % (n, NMS, MTF("D", "T", KTG("D", n)), n)
    assert utb == "( n e. _om |-> %s )" % UB("n")
    I0 = Ie(e)
    kv = c.st("syl2anc", [sD, tV, p.st("kmutval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (UTt, utb))], "%s = %s" % (UTt, utb))
    fvn = K20D.fv_mpt(p, "n", utb, UB, I0, p.st("ifex", [p.st("fvex", [], "%s e. _V" % MTF("D", "T", KTG("D", I0))), p.st("fvex", [], "( T ` %s ) e. _V" % I0)], "%s e. _V" % UB(I0)))
    ui0 = c.st("eqtrd", [c.st("fveq1d", [kv], "( %s ` %s ) = ( %s ` %s )" % (UTt, I0, utb, I0)), c.st("syl", [iol, fvn], "( %s ` %s ) = %s" % (utb, I0, UB(I0)))], "( %s ` %s ) = %s" % (UTt, I0, UB(I0)))
    it = c.st("syl", [in_nms(p, c, e, el), p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (I0, NMS, UB(I0), MTF("D", "T", KTG("D", I0))))], "%s = %s" % (UB(I0), MTF("D", "T", KTG("D", I0))))
    tg = kasm.apply(p, c, "ktgid", tinst((("D e. _V", "%s e. _om" % NF), (DIST, "E e. %s" % NF)), {"E": e}), "%s = %s" % (KTG("D", I0), e), {"D e. _V": sD, "%s e. _om" % NF: nfl, DIST: distl, "%s e. %s" % (e, NF): el})
    TF = MTF("D", "T", e)
    mt = c.st("syl", [tg, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KTG("D", I0), e, MTF("D", "T", KTG("D", I0)), TF))], "%s = %s" % (MTF("D", "T", KTG("D", I0)), TF))
    ui = c.st("eqtrd", [c.st("eqtrd", [ui0, it], "( %s ` %s ) = %s" % (UTt, I0, MTF("D", "T", KTG("D", I0)))), mt], "( %s ` %s ) = %s" % (UTt, I0, TF))
    KC = lambda s_: "( ( KCu ` %s ) ` <. %s , <. %s , <. %s , <. %s , T >. >. >. >. )" % (Ae(e), "( %s +o %s )" % (Pp, Qe(e)), ONE, s_, Z0)
    MS = MTFbody("D", "T", e)
    assert MS == "( s e. %s |-> %s )" % (D1, KC("s"))
    t1 = c.st("syl3anc", [sD, tV, c.st("elexd", [el], "%s e. _V" % e), p.st("kmtfval", [], "( ( D e. _V /\\ T e. _V /\\ %s e. _V ) -> %s = %s )" % (e, TF, MS))], "%s = %s" % (TF, MS))
    f1 = c.st("fveq1d", [t1], "( %s ` S ) = ( %s ` S )" % (TF, MS))
    f2 = c.st("syl", [sl, p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (KC("s"), KC("S"))), p.st("eqid", [], "%s = %s" % (MS, MS)), p.st("fvex", [], "%s e. _V" % KC("S"))],
                               "( S e. %s -> ( %s ` S ) = %s )" % (D1, MS, KC("S")))], "( %s ` S ) = %s" % (MS, KC("S")))
    u2 = c.st("fveq1d", [ui], "( ( %s ` %s ) ` S ) = ( %s ` S )" % (UTt, I0, TF))
    return c.st("eqtrd", [u2, c.st("eqtrd", [f1, f2], "( %s ` S ) = %s" % (TF, KC("S")))], "( ( %s ` %s ) ` S ) = %s" % (UTt, I0, KC("S")))


def kmsrcp_facts(p, c, g):
    """the facts about field K in KMSRCP's context, shared with kmspone"""
    F = {}
    dK = c.st("simp1d", [g(RFbK)], "%s e. KEx" % DMK)
    nyo = c.st("simp2d", [g(RFbK)], "%s e. _om" % NYKK)
    kpj = c.st("simp3d", [g(RFbK)], "A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o" % (NYKK, DMK))
    kpD = c.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMK, DMK))],
                                               "( A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> %s )" % (NYKK, DMK, KPS(DMK, NYKK)))], KPS(DMK, NYKK))
    BKs, (A_, B_, C_, D_) = mspk_parts("K", "Y")
    assert BKs == BKK and SPKK == "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (A_, B_, C_, D_)
    spA = c.st("simpld", [c.st("simpld", [g(SPKK)], "( %s /\\ %s )" % (A_, B_))], A_)
    spB = c.st("simprd", [c.st("simpld", [g(SPKK)], "( %s /\\ %s )" % (A_, B_))], B_)
    spD = c.st("simprd", [c.st("simprd", [g(SPKK)], "( %s /\\ %s )" % (C_, D_))], D_)
    bK = c.st("syl3anc", [dK, nyo, kpD, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (DMK, NYKK, KPS(DMK, NYKK), BKK))], "%s e. KEx" % BKK)
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NNK, GCK)
    gK = c.st("syl3anc", [bK, g("%s e. _om" % NNK), spA, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (BKK, NNK, A_, GKX))], GKX)
    GNM = "A. k e. %s %s" % (NNK, NM("( %s ` k )" % GCK, "Y"))
    gN = kasm.apply(p, c, "kgnm", tinst(KGNM_H, {"N": NNK, "M": "Y", "B": BKK}), GNM, {D_: spD})
    gV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % GCK)], "%s e. _V" % GCK)
    ut = c.st("syl", [g("%s KMod F" % UTt), p.st("kmodd3", [], "( %s KMod F -> %s e. %s )" % (UTt, UTt, D3))], "%s e. %s" % (UTt, D3))
    uval = mut_at_I(p, c, TK, g("%s e. %s" % (TK, NF)), g("D e. _V"), g("T e. %s" % D3), g("S e. %s" % D1), g("%s e. _om" % NF), g(DIST), g("%s e. _om" % IK))
    oneD = one_fd(p, c)
    SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (NNK, NNK, NNK, BKK, GCK)
    shg = c.st("syl", [g("%s e. _om" % NNK), p.st("kgsh", [], "( %s e. _om -> %s )" % (NNK, SHG))], SHG)
    F.update(dK=dK, nyo=nyo, kpD=kpD, spA=spA, spB=spB, spD=spD, A_=A_, B_=B_, bK=bK, GKX=GKX, gK=gK, GNM=GNM, gN=gN, gV=gV, ut=ut, uval=uval, oneD=oneD, SHG=SHG, shg=shg)
    return F


MSK = {"U": UTt, "G": GCK, "F": ONE, "A": AK, "N": NNK, "B": BKK, "E": TK}
TYPk = lambda k, q: "%s e. %s" % (k15d.KIg("( %s ` %s )" % (GCK, k), q, "T"), k15d.KIg("( 1st ` ( 2nd ` ( <. %s , %s >. KTy %s ) ) )" % (AK, GCK, k), q, "T"))
TB = lambda y: "A. k' e. %s %s" % (NNK, tsub(K35C.TYBv("k'", y), MAPK))
VQ = lambda e, q, t: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (e, q, t)


def spine_at(p, c3, F, L3, qD, typ):
    """kmspfi at the target former of field K at q' : ( H -> ( Z0' e. XT ( AK ) /\\ VQ ( BKK , q' ) = ( ONE ` Z0' ) ) )"""
    MS = dict(MSK, R="q'")
    KH = tinst(k40f.KSPF_H, MS)
    KC = tsub(k40f.KSPF_C, MS)
    UV = tsub("( ( U ` %s ) ` S ) = %s" % (k40f.Ih, k40f.CUSg), MS)
    assert tsub("( B KSp N ) = %s" % k40f.ICg, MS) == F["B_"]
    f = {"%s e. %s" % (UTt, D3): L3(F["ut"], "%s e. %s" % (UTt, D3)), "q' e. %s" % D2: qD, "%s e. _V" % GCK: L3(F["gV"], "%s e. _V" % GCK), "%s e. %s" % (ONE, FD): L3(F["oneD"], "%s e. %s" % (ONE, FD)),
         UV: L3(F["uval"], UV), "%s e. KEx" % BKK: L3(F["bK"], "%s e. KEx" % BKK), F["A_"]: L3(F["spA"], F["A_"]), F["B_"]: L3(F["spB"], F["B_"]),
         F["SHG"]: L3(F["shg"], F["SHG"]), F["GKX"]: L3(F["gK"], F["GKX"]), F["GNM"]: L3(F["gN"], F["GNM"]), "A. k e. %s %s" % (NNK, TYPk("k", "q'")): typ}
    return kasm.apply(p, c3, "kmspfi", KH, KC, f), tsub(k40f.Z0, MS)


def gen_kmsrcp():
    p = P("kmsrcp", "The domain of a recursive field of a constructor of a mutual block at the constant values ` KMut ` , at the blanked valuation, contains the empty set, when the earlier fields "
          "meet the blanking hypotheses and the index arguments of its codomain derivably have the binder types of the target former.")
    c = Ctx(p, KMSRCP_H)
    g = c.get
    kzr = kasm.apply(p, c, "kmzrxk", KZK_H, KMZRXK, {})
    kpBK = c.st("mpd", [g(KPS(BJ, fJ)), c.st("syl", [g("K C_ %s" % fJ), p.st("ssralv", [], "( K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "K")))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, "K")))], KPS(BJ, "K"))
    F = kmsrcp_facts(p, c, g)
    TYC = tsub(K35C.KTYK, MAPK)
    fty = {KPS(BJ, "K"): kpBK, "%s e. KEx" % DMK: F["dK"], "%s e. _om" % NYKK: F["nyo"], KPS(DMK, NYKK): F["kpD"], "%s e. _V" % GCK: F["gV"], F["GKX"]: F["gK"], F["GNM"]: F["gN"]}
    miss = kasm.missing(c, TYKH, fty)
    assert not miss, [m[:150] for m in miss]
    ty = kasm.apply(p, c, "ktyk", TYKH, TYC, fty)
    XG = k40e.XTn("K", "U")
    BL = lambda x: k40e.ZRn("K", x)

    def pg(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch2)
        gl = c2.get("g' e. %s" % XG)
        bl = rsp_at(p, c2, "x", "g'", XG, lambda x: "%s e. %s" % (BL(x), k40e.XTn("K", UTt)), L2(kzr, KMZRXK), gl)
        bD = c2.st("simpld", [xtshr_b(p, c2, BJ, c2.get("%s e. KEx" % BJ), "K", c2.get("K e. _om"), L2(kpBK, KPS(BJ, "K")), "Z", c2.get("Z e. %s" % D2), BL("g'"), bl, "S", c2.get("S e. %s" % D1), UTt, L2(F["ut"], "%s e. %s" % (UTt, D3)))],
                   "%s e. %s" % (BL("g'"), D2))
        XM = XTs(CJ, Pp, "S", Z0, UTt)
        XH = lambda m: XTs(BJ, "K", "S", m, UTt)
        XY = lambda h: XTs(DMK, NYKK, "S", h, UTt)
        t1 = rsp_at(p, c2, "m", "Z", XM, lambda m: "A. h e. %s A. y' e. %s %s" % (XH(m), XY("h"), TB("y'")), L2(ty, TYC), c2.get("Z e. %s" % XM))
        t2 = rsp_at(p, c2, "h", BL("g'"), XH("Z"), lambda h: "A. y' e. %s %s" % (XY(h), TB("y'")), t1, bl)
        XQ = XY(BL("g'"))

        def pq(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, x: up(p, lab, x, ch3)
            ql = c3.get("q' e. %s" % XQ)
            t3 = rsp_at(p, c3, "y'", "q'", XQ, TB, up(p, t2, "A. y' e. %s %s" % (XQ, TB("y'")), [c2.H, c3.H]), ql)
            assert TB("q'") == "A. k' e. %s %s" % (NNK, TYPk("k'", "q'"))
            typ = c3.st("sylib", [t3, p.st("cbvralvw", [p.st("!cong", [], "( k' = k -> ( %s <-> %s ) )" % (TYPk("k'", "q'"), TYPk("k", "q'")))], "( %s <-> A. k e. %s %s )" % (TB("q'"), NNK, TYPk("k", "q'")))],
                        "A. k e. %s %s" % (NNK, TYPk("k", "q'")))
            qD = c3.st("simpld", [xtshr_b(p, c3, DMK, L3(F["dK"], "%s e. KEx" % DMK), NYKK, L3(F["nyo"], "%s e. _om" % NYKK), L3(F["kpD"], KPS(DMK, NYKK)), BL("g'"), up(p, bD, "%s e. %s" % (BL("g'"), D2), [c2.H, c3.H]), "q'", ql,
                                           "S", c3.get("S e. %s" % D1), UTt, L3(F["ut"], "%s e. %s" % (UTt, D3)))], "q' e. %s" % D2)
            sp, ZA = spine_at(p, c3, F, L3, qD, typ)
            XA = k15d.XTg(AK, NNK, R0, "T")
            zX = c3.st("simpld", [sp], "%s e. %s" % (ZA, XA))
            veq = c3.st("simprd", [sp], "%s = ( %s ` %s )" % (VQ(BKK, "q'", UTt), ONE, ZA))
            zD = c3.st("simpld", [xtshr_b(p, c3, AK, c3.get("%s e. KEx" % AK), NNK, c3.get("%s e. _om" % NNK), c3.get(KPS(AK, NNK)), R0, c3.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)),
                                           ZA, zX, "S", c3.get("S e. %s" % D1), "T", c3.get("T e. %s" % D3))], "%s e. %s" % (ZA, D2))
            o1 = c3.st("syl", [zD, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % ZA), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                        "( %s e. %s -> ( %s ` %s ) = 1o )" % (ZA, D2, ONE, ZA))], "( %s ` %s ) = 1o" % (ONE, ZA))
            v1 = c3.st("eqtrd", [veq, o1], "%s = 1o" % VQ(BKK, "q'", UTt))
            return c3.st("eleqtrrd", [c3.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), v1], "(/) e. %s" % VQ(BKK, "q'", UTt))
        prf = ral_intro(p, c2, "q", "q'", XQ, lambda q: "(/) e. %s" % VQ(BKK, q, UTt), pq)
        MP = {"E": DMK, "N": NYKK, "R": BL("g'"), "T": UTt}
        assert tsub(BDN, MP) == BKK
        return kasm.apply(p, c2, "kprft", tinst(KPRFT_H, MP), tsub(KPRFT, MP),
                          {"%s e. KEx" % DMK: L2(F["dK"], "%s e. KEx" % DMK), "%s e. _om" % NYKK: L2(F["nyo"], "%s e. _om" % NYKK), KPS(DMK, NYKK): L2(F["kpD"], KPS(DMK, NYKK)),
                           "%s e. %s" % (BL("g'"), D2): bD, "%s e. %s" % (UTt, D3): L2(F["ut"], "%s e. %s" % (UTt, D3)), tsub(PRFB, MP): prf})
    ral_intro(p, c, "g", "g'", XG, lambda g_: "(/) e. %s" % VQ(DMK, BL(g_), UTt), pg)
    p.done()


# ------------------------------------------------------------------ kmsrc
from k50a import NMAE, CLAA
from k45d import BDF
KDEP = [RFbK, SPKK, DERK]
_kt = set()
for _x in KDEP:
    _kt |= set(_x.split())
WV = [x for x in "wvutsrqponmlkjihgfedcba" if x not in _kt][0]
KDA = ["A. %s e. %s %s" % (WV, RPJ, tsub(x, {"K": WV})) for x in KDEP]
FORMER_L = [TGF, FORM, CLAA, NMAE("Y"), IXA]
KZR0 = (k40e.KZR_H[0], k40e.KZR_H[1], (k40e.KZR_H[2][0], k40e.SNR))
KMSRC_L = [x for x in KMSRCP_L if x != "K e. %s" % RPJ and x not in KDEP and x not in TGL] + KDA + FORMER_L + ["J e. _V"]
KMSRC_H = (KZR0, grp(KMSRC_L[:8]), grp(KMSRC_L[8:]))


def tgl_facts(p, c, k, tkl, fml, cll, nml, ixl, sPl, j="J", YY="Y"):
    """the TGL leaves at field k of constructor j from the target's membership tkl : ( H -> TGk ( k ) e. NF ) and the former-level facts"""
    T_ = tsub(TGk(k), {"J": j})
    out = {"%s e. %s" % (T_, NF): tkl}
    bd = rsp_at(p, c, "e", T_, NF, BDF, fml, tkl)
    A_, Q_ = Ae(T_), Qe(T_)
    N_ = "( %s +o %s )" % (Pp, Q_)
    assert (A_, N_) == (tsub(Ak(k), {"J": j}), tsub(NNk(k), {"J": j}))
    out["%s e. KEx" % A_] = c.st("simp1d", [bd], "%s e. KEx" % A_)
    sQ = c.st("simp2d", [bd], "%s e. _om" % Q_)
    out[KPS(A_, N_)] = c.st("simp3d", [bd], KPS(A_, N_))
    out["%s e. _om" % N_] = c.st("syl2anc", [sPl, sQ, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Q_, N_))], "%s e. _om" % N_)
    out[CL(A_, "(/)")] = rsp_at(p, c, "e", T_, NF, lambda e: CL(Ae(e), "(/)"), cll, tkl)
    out[NM(A_, YY)] = rsp_at(p, c, "e", T_, NF, lambda e: NM(Ae(e), YY), nml, tkl)
    out["%s e. _om" % Ie(T_)] = rsp_at(p, c, "e", T_, NF, lambda e: "%s e. _om" % Ie(e), ixl, tkl)
    assert set(out) == set(tsub(x, {"K": k, "J": j, "Y": YY}) for x in TGL), set(out) ^ set(tsub(x, {"K": k, "J": j, "Y": YY}) for x in TGL)
    return out


def gen_kmsrc():
    p = P("kmsrc", "The domains of the recursive fields of a constructor of a mutual block at ` KMut ` , at the blanked valuations, contain the empty set, by induction over the fields.")
    c = Ctx(p, KMSRC_H)
    toks = set(c.H.split()) | set(k40e.SRC.split()) | set(tstr(KMSRCP_H).split()) | set("abcdefghijklmnopqrstuvwxyz")
    MV, NV, IV = pick(toks, 3)
    SK = lambda k: tsub(SRCK, {"K": k})
    PH = lambda m: "( %s -> ( %s C_ %s -> %s ) )" % (c.H, m, fJ, SK(m))
    cg = lambda v: p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (MV, v, PH(MV), PH(v)))
    BODY = lambda i: SRCAT(i)
    in0 = p.st("in0", [], "( %s i^i (/) ) = (/)" % RPJ)
    rq = p.st("ax-mp", [in0, p.st("raleq", [], "( ( %s i^i (/) ) = (/) -> ( %s <-> A. i e. (/) %s ) )" % (RPJ, SK("(/)"), BODY("i")))], "( %s <-> A. i e. (/) %s )" % (SK("(/)"), BODY("i")))
    b0 = p.st("mpbir", [p.st("ral0", [], "A. i e. (/) %s" % BODY("i")), rq], SK("(/)"))
    base = p.st("a1i", [p.st("a1i", [b0], "( (/) C_ %s -> %s )" % (fJ, SK("(/)")))], PH("(/)"))
    sn = "suc %s" % NV
    cs = Ctx(p, ((("%s e. _om" % NV, PH(NV)), KMSRC_H), "%s C_ %s" % (sn, fJ)))
    g = cs.get
    nO = g("%s e. _om" % NV)
    nss = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "%s C_ %s" % (NV, sn))], "%s C_ %s" % (NV, sn)), g("%s C_ %s" % (sn, fJ))], "%s C_ %s" % (NV, fJ))
    ih = cs.st("mpd", [nss, cs.st("mpd", [g(c.H), g(PH(NV))], "( %s C_ %s -> %s )" % (NV, fJ, SK(NV)))], SK(NV))
    SNRn = tsub(SNRK, {"K": NV})
    snr = cs.st("mpd", [g(k40e.SNR), cs.st("syl", [nss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (NV, fJ, k40e.SNR, SNRn))], "( %s -> %s )" % (k40e.SNR, SNRn))], SNRn)

    def pi(c2):
        ch2 = [cs.H, c2.H]
        il = c2.get("%s e. ( %s i^i %s )" % (IV, RPJ, sn))
        iR = c2.st("elin1d", [il], "%s e. %s" % (IV, RPJ))
        iS = c2.st("elin2d", [il], "%s e. %s" % (IV, sn))
        orr = c2.st("syl", [iS, p.st("elsuci", [], "( %s e. %s -> ( %s e. %s \\/ %s = %s ) )" % (IV, sn, IV, NV, IV, NV))], "( %s e. %s \\/ %s = %s )" % (IV, NV, IV, NV))
        ca = Ctx(p, (c2.t, "%s e. %s" % (IV, NV)))
        cha = ch2 + [ca.H]
        ra = rsp_at(p, ca, "i", IV, "( %s i^i %s )" % (RPJ, NV), BODY, up(p, ih, SK(NV), cha),
                    ca.st("elind", [up(p, iR, "%s e. %s" % (IV, RPJ), [c2.H, ca.H]), ca.get("%s e. %s" % (IV, NV))], "%s e. ( %s i^i %s )" % (IV, RPJ, NV)))
        cb = Ctx(p, (c2.t, "%s = %s" % (IV, NV)))
        chb = ch2 + [cb.H]
        Lb = lambda lab, x: up(p, lab, x, chb)
        ieq = cb.get("%s = %s" % (IV, NV))
        nR = cb.st("eqeltrrd", [ieq, up(p, iR, "%s e. %s" % (IV, RPJ), [c2.H, cb.H])], "%s e. %s" % (NV, RPJ))
        f = {SNRn: Lb(snr, SNRn), SK(NV): Lb(ih, SK(NV)), "%s e. _om" % NV: Lb(nO, "%s e. _om" % NV), "%s C_ %s" % (NV, fJ): Lb(nss, "%s C_ %s" % (NV, fJ)), "%s e. %s" % (NV, RPJ): nR}
        for x, xa in zip(KDEP, KDA):
            f[tsub(x, {"K": NV})] = rsp_at(p, cb, WV, NV, RPJ, lambda w, x=x: tsub(x, {"K": w}), cb.get(xa), nR)
        tk = rsp_at(p, cb, "k", NV, RPJ, lambda k: "%s e. %s" % (TGk(k), NF), cb.get(TGF), nR)
        f.update(tgl_facts(p, cb, NV, tk, cb.get(FORM), cb.get(CLAA), cb.get(NMAE("Y")), cb.get(IXA), cb.get("%s e. _om" % Pp)))
        sp = kasm.apply(p, cb, "kmsrcp", tinst(KMSRCP_H, {"K": NV}), SRCAT(NV), f)
        rb = cb.st("mpbird", [sp, cb.st("syl", [ieq, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (IV, NV, BODY(IV), BODY(NV)))], "( %s <-> %s )" % (BODY(IV), BODY(NV)))], BODY(IV))
        return p.st("mpjaodan", [ra, rb, orr], "( %s -> %s )" % (c2.H, BODY(IV)))
    st = ral_intro(p, cs, "i", IV, "( %s i^i %s )" % (RPJ, sn), BODY, pi)
    e1 = p.st("ex", [st], "( %s -> ( %s C_ %s -> %s ) )" % (tstr((("%s e. _om" % NV, PH(NV)), KMSRC_H)), sn, fJ, SK(sn)))
    e2 = p.st("ex", [e1], "( ( %s e. _om /\\ %s ) -> %s )" % (NV, PH(NV), PH(sn)))
    e3 = p.st("ex", [e2], "( %s e. _om -> ( %s -> %s ) )" % (NV, PH(NV), PH(sn)))
    ind = p.st("finds", [cg("(/)"), cg(NV), cg(sn), cg(fJ), base, e3], "( %s e. _om -> %s )" % (fJ, PH(fJ)))
    gc = c.get
    pf = c.st("mpd", [gc("%s e. _om" % fJ), c.st("a1i", [ind], "( %s e. _om -> %s )" % (fJ, PH(fJ)))], PH(fJ))
    pf2 = c.st("mpd", [gc(c.H), pf], "( %s C_ %s -> %s )" % (fJ, fJ, SK(fJ)))
    sk = c.st("mpi", [p.st("ssid", [], "%s C_ %s" % (fJ, fJ)), pf2], SK(fJ))
    rps = c.st("syl2anc", [gc("D e. _V"), gc("J e. _V"), p.st("kmrpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, fJ))], "%s C_ %s" % (RPJ, fJ))
    ie = c.st("sylib", [rps, p.st("dfss2", [], "( %s C_ %s <-> ( %s i^i %s ) = %s )" % (RPJ, fJ, RPJ, fJ, RPJ))], "( %s i^i %s ) = %s" % (RPJ, fJ, RPJ))
    rq2 = c.st("syl", [ie, p.st("raleq", [], "( ( %s i^i %s ) = %s -> ( %s <-> %s ) )" % (RPJ, fJ, RPJ, SK(fJ), k40e.SRC))], "( %s <-> %s )" % (SK(fJ), k40e.SRC))
    c.st("mpbid", [sk, rq2], k40e.SRC)
    p.done()


# ------------------------------------------------------------------ kmspone
KMSPONE_L = ["%s KMod F" % UTt, "%s e. KEx" % CJ, "%s e. _om" % Pp, KPS(CJ, Pp), "K e. _om", KPS(BJ, "K"), RFbK, "Y e. %s" % PM, SPKK, DERK, AGU,
             "S e. %s" % D1, "T e. %s" % D3, "D e. _V", "%s e. _om" % NF, DIST] + TGL
KMSPONE_H = grp(KMSPONE_L)
XMs = XTs(CJ, Pp, "S", Z0, UTt)
XHs = lambda m: XTs(BJ, "K", "S", m, UTt)
XYs = lambda h: XTs(DMK, NYKK, "S", h, UTt)
KMSPONE = "A. m e. %s A. h e. %s A. q e. %s %s = 1o" % (XMs, XHs("m"), XYs("h"), VQ(BKK, "q", UTt))


def gen_kmspone():
    p = P("kmspone", "At the constant values ` KMut ` , the codomain of a recursive field of a constructor of a mutual block, the target former applied to the parameters and to index arguments "
          "that derivably have its binder types, has the value ` 1o ` .")
    c = Ctx(p, KMSPONE_H)
    g = c.get
    F = kmsrcp_facts(p, c, g)
    bjK = c.st("syl3anc", [g("%s e. KEx" % CJ), g("%s e. _om" % Pp), g(KPS(CJ, Pp)), p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, Pp, KPS(CJ, Pp), BJ))], "%s e. KEx" % BJ)
    TYC = tsub(K35C.KTYK, MAPK)
    fty = {"%s e. KEx" % DMK: F["dK"], "%s e. _om" % NYKK: F["nyo"], KPS(DMK, NYKK): F["kpD"], "%s e. _V" % GCK: F["gV"], F["GKX"]: F["gK"], F["GNM"]: F["gN"]}
    miss = kasm.missing(c, TYKH, fty)
    assert not miss, [m[:150] for m in miss]
    ty = kasm.apply(p, c, "ktyk", TYKH, TYC, fty)
    z0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2))
    GOAL = lambda q: "%s = 1o" % VQ(BKK, q, UTt)

    def pm(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch2)
        ml = c2.get("m' e. %s" % XMs)
        mD = c2.st("simpld", [xtshr_b(p, c2, CJ, c2.get("%s e. KEx" % CJ), Pp, c2.get("%s e. _om" % Pp), c2.get(KPS(CJ, Pp)), Z0, L2(z0, "%s e. %s" % (Z0, D2)), "m'", ml,
                                       "S", c2.get("S e. %s" % D1), UTt, L2(F["ut"], "%s e. %s" % (UTt, D3)))], "m' e. %s" % D2)
        t1 = rsp_at(p, c2, "m", "m'", XMs, lambda m: "A. h e. %s A. y' e. %s %s" % (XHs(m), XYs("h"), TB("y'")), L2(ty, TYC), ml)

        def ph(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, x: up(p, lab, x, ch3)
            hl = c3.get("h' e. %s" % XHs("m'"))
            hD = c3.st("simpld", [xtshr_b(p, c3, BJ, L3(bjK, "%s e. KEx" % BJ), "K", c3.get("K e. _om"), c3.get(KPS(BJ, "K")), "m'", up(p, mD, "m' e. %s" % D2, [c2.H, c3.H]), "h'", hl,
                                           "S", c3.get("S e. %s" % D1), UTt, L3(F["ut"], "%s e. %s" % (UTt, D3)))], "h' e. %s" % D2)
            t2 = rsp_at(p, c3, "h", "h'", XHs("m'"), lambda h: "A. y' e. %s %s" % (XYs(h), TB("y'")), up(p, t1, "A. h e. %s A. y' e. %s %s" % (XHs("m'"), XYs("h"), TB("y'")), [c2.H, c3.H]), hl)

            def pq(c4):
                ch4 = ch3 + [c4.H]
                L4 = lambda lab, x: up(p, lab, x, ch4)
                ql = c4.get("q' e. %s" % XYs("h'"))
                t3 = rsp_at(p, c4, "y'", "q'", XYs("h'"), TB, up(p, t2, "A. y' e. %s %s" % (XYs("h'"), TB("y'")), [c3.H, c4.H]), ql)
                typ = c4.st("sylib", [t3, p.st("cbvralvw", [p.st("!cong", [], "( k' = k -> ( %s <-> %s ) )" % (TYPk("k'", "q'"), TYPk("k", "q'")))], "( %s <-> A. k e. %s %s )" % (TB("q'"), NNK, TYPk("k", "q'")))],
                            "A. k e. %s %s" % (NNK, TYPk("k", "q'")))
                qD = c4.st("simpld", [xtshr_b(p, c4, DMK, L4(F["dK"], "%s e. KEx" % DMK), NYKK, L4(F["nyo"], "%s e. _om" % NYKK), L4(F["kpD"], KPS(DMK, NYKK)), "h'", up(p, hD, "h' e. %s" % D2, [c3.H, c4.H]), "q'", ql,
                                               "S", c4.get("S e. %s" % D1), UTt, L4(F["ut"], "%s e. %s" % (UTt, D3)))], "q' e. %s" % D2)
                sp, ZA = spine_at(p, c4, F, L4, qD, typ)
                XA = k15d.XTg(AK, NNK, R0, "T")
                zX = c4.st("simpld", [sp], "%s e. %s" % (ZA, XA))
                veq = c4.st("simprd", [sp], "%s = ( %s ` %s )" % (VQ(BKK, "q'", UTt), ONE, ZA))
                zD = c4.st("simpld", [xtshr_b(p, c4, AK, c4.get("%s e. KEx" % AK), NNK, c4.get("%s e. _om" % NNK), c4.get(KPS(AK, NNK)), R0, L4(z0, "%s e. %s" % (Z0, D2)),
                                               ZA, zX, "S", c4.get("S e. %s" % D1), "T", c4.get("T e. %s" % D3))], "%s e. %s" % (ZA, D2))
                o1 = c4.st("syl", [zD, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % ZA), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                            "( %s e. %s -> ( %s ` %s ) = 1o )" % (ZA, D2, ONE, ZA))], "( %s ` %s ) = 1o" % (ONE, ZA))
                return c4.st("eqtrd", [veq, o1], GOAL("q'"))
            return ral_intro(p, c3, "q", "q'", XYs("h'"), GOAL, pq)
        return ral_intro(p, c2, "h", "h'", XHs("m'"), lambda h: "A. q e. %s %s" % (XYs(h), GOAL("q")), ph)
    ral_intro(p, c, "m", "m'", XMs, lambda m: "A. h e. %s A. q e. %s %s" % (XHs(m), XYs("h"), GOAL("q")), pm)
    p.done()


# ------------------------------------------------------------------ kmhr0
from k42d import SPKp
AE, QE = Ae("E"), Qe("E")
NNE = "( %s +o %s )" % (Pp, QE)
NMAF = "A. k e. %s %s" % (NNE, NM(DM(AE, "k"), "Y"))
L9b = lambda o, k: tsub(RFbK, {"J": o, "K": k})
L9 = "A. o e. %s A. k e. ( KMrp ` <. D , o >. ) %s" % (Mm, L9b("o", "k"))
DERA = "A. j' e. %s A. w e. ( KMrp ` <. D , j' >. ) %s" % (Mm, tsub(DERK, {"J": "j'", "K": "w"}))
AGUU = "A. o e. Y ( U ` o ) = ( %s ` o )" % UTt
KMHR0_L = ["%s KMod F" % UTt, "U e. %s" % D3, "T e. %s" % D3, "S e. %s" % D1, "D e. _V", "Y e. %s" % PM, AGUU, AGU, "%s e. KEx" % AE, "%s e. _om" % Pp, "%s e. _om" % QE,
           KPS(AE, NNE), NMAF, GC, UNIFE, L9, SPKA, DERA, "%s e. _om" % NF, DIST, TGFA, FORM, CLAA, NMAE("Y"), IXA]
KMHR0_H = grp(KMHR0_L)
DMB = lambda o, k: DM(BD(Cs(o), Pp), k)
HR0B = lambda o, k, h: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. ) C_ 1o" % (DMB(o, k), h, UTt)
HR0h = lambda z, o, k: "A. h e. %s %s" % (XTs(BD(Cs(o), Pp), k, "S", z, UTt), HR0B(o, k, "h"))
HR0k = lambda z, o: "A. k e. ( KMrp ` <. D , %s >. ) %s" % (o, HR0h(z, o, "k"))
HR0m = lambda z: "A. m e. %s %s" % (Mm, HR0k(z, "m"))
KMHR0 = "A. z e. %s %s" % (XTs(AE, Pp, "S", Z0, "U"), HR0m("z"))


def gen_kmhr0():
    p = P("kmhr0", "At ` KMut ` , the domains of the recursive fields of a mutual block are subsets of ` 1o ` at every valuation reached through the earlier fields from parameters of former "
          "` E ` reached at ` U ` .")
    c = Ctx(p, KMHR0_H)
    g = c.get
    toks = set(c.H.split()) | set(KMHR0.split()) | set(KMSPONE.split()) | set(tstr(KMSPONE_H).split()) | set("abcdefghijklmnopqrstuvwxyz")
    ZV, MV, KV, HV = pick(toks, 4)
    pN = c.st("syl2anc", [g("%s e. _om" % Pp), g("%s e. _om" % QE), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, QE, Pp, NNE))], "%s C_ %s" % (Pp, NNE))
    kpAP = kps_le_n(p, c, AE, Pp, NNE, None, None, pN, g(KPS(AE, NNE)))
    NMAP = "A. k e. %s %s" % (Pp, NM(DM(AE, "k"), "Y"))
    nmP = c.st("mpd", [g(NMAF), c.st("syl", [pN, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NNE, NMAF, NMAP))], "( %s -> %s )" % (NMAF, NMAP))], NMAP)
    ut = c.st("syl", [g("%s KMod F" % UTt), p.st("kmodd3", [], "( %s KMod F -> %s e. %s )" % (UTt, UTt, D3))], "%s e. %s" % (UTt, D3))
    z0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2))
    XAU, XAT = XTs(AE, Pp, "S", Z0, "U"), XTs(AE, Pp, "S", Z0, UTt)
    HN = ((("S e. %s" % D1, "%s e. %s" % (Z0, D2)), ("U e. %s" % D3, "%s e. %s" % (UTt, D3))), (("%s e. KEx" % AE, "%s e. _om" % Pp, KPS(AE, Pp)), ("Y e. %s" % PM, AGUU, NMAP)))
    xn = kasm.apply(p, c, "kxtnm", HN, "%s = %s" % (XAU, XAT), {"%s e. %s" % (Z0, D2): z0, "%s e. %s" % (UTt, D3): ut, KPS(AE, Pp): kpAP, NMAP: nmP})
    VQu = lambda e, q: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (e, q, UTt)

    def pz(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch2)
        zA = c2.st("eleqtrd", [c2.get("%s e. %s" % (ZV, XAU)), L2(xn, "%s = %s" % (XAU, XAT))], "%s e. %s" % (ZV, XAT))
        zD = c2.st("simpld", [xtshr_b(p, c2, AE, c2.get("%s e. KEx" % AE), Pp, c2.get("%s e. _om" % Pp), L2(kpAP, KPS(AE, Pp)), Z0, L2(z0, "%s e. %s" % (Z0, D2)), ZV, zA,
                                       "S", c2.get("S e. %s" % D1), UTt, L2(ut, "%s e. %s" % (UTt, D3)))], "%s e. %s" % (ZV, D2))

        def pm(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, x: up(p, lab, x, ch3)
            ml = c3.get("%s e. %s" % (MV, Mm))
            gc = rsp_at(p, c3, "j'", MV, Mm, GCo, c3.get(GC), ml)
            g1 = c3.st("simpld", [gc], "( %s e. KEx /\\ %s e. _om )" % (Cs(MV), Fs(MV)))
            cK, fF = c3.st("simpld", [g1], "%s e. KEx" % Cs(MV)), c3.st("simprd", [g1], "%s e. _om" % Fs(MV))
            NPF = "( %s +o %s )" % (Pp, Fs(MV))
            G2 = conj_split(GCo(MV))[1]
            kpC = c3.st("simp2d", [c3.st("simprd", [gc], G2)], KPS(Cs(MV), NPF))
            un = rsp_at(p, c3, "j", MV, Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(AE, "k")), c3.get(UNIFE), ml)
            pF = c3.st("syl2anc", [c3.get("%s e. _om" % Pp), fF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs(MV), Pp, NPF))], "%s C_ %s" % (Pp, NPF))
            kpCP = kps_le_n(p, c3, Cs(MV), Pp, NPF, None, None, pF, kpC)
            xq = kxtdm_inst(p, c3, Cs(MV), cK, AE, c3.get("%s e. KEx" % AE), Pp, c3.get("%s e. _om" % Pp), kpCP, L3(kpAP, KPS(AE, Pp)), un, Z0, L3(z0, "%s e. %s" % (Z0, D2)),
                            s="S", sl=c3.get("S e. %s" % D1), t=UTt, tl=L3(ut, "%s e. %s" % (UTt, D3)))
            zC = c3.st("eleqtrrd", [up(p, zA, "%s e. %s" % (ZV, XAT), [c2.H, c3.H]), xq], "%s e. %s" % (ZV, XTs(Cs(MV), Pp, "S", Z0, UTt)))
            bjK = c3.st("syl3anc", [cK, c3.get("%s e. _om" % Pp), kpCP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs(MV), Pp, KPS(Cs(MV), Pp), BD(Cs(MV), Pp)))],
                        "%s e. KEx" % BD(Cs(MV), Pp))
            RP = "( KMrp ` <. D , %s >. )" % MV

            def pk(c4):
                ch4 = ch3 + [c4.H]
                L4 = lambda lab, x: up(p, lab, x, ch4)
                L34 = lambda lab, x: up(p, lab, x, [c3.H, c4.H])
                kR = c4.get("%s e. %s" % (KV, RP))
                rps = c4.st("syl2anc", [c4.get("D e. _V"), c4.st("a1i", [p.st("vex", [], "%s e. _V" % MV)], "%s e. _V" % MV),
                                        p.st("kmrpss", [], "( ( D e. _V /\\ %s e. _V ) -> %s C_ %s )" % (MV, RP, Fs(MV)))], "%s C_ %s" % (RP, Fs(MV)))
                kF = c4.st("sseldd", [rps, kR], "%s e. %s" % (KV, Fs(MV)))
                fF4 = L34(fF, "%s e. _om" % Fs(MV))
                ko = c4.st("syl2anc", [kF, fF4, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KV, Fs(MV), Fs(MV), KV))], "%s e. _om" % KV)
                kss = c4.st("syl2anc", [c4.st("syl", [fF4, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (Fs(MV), Fs(MV)))], "Ord %s" % Fs(MV)), kF,
                                        p.st("ordelss", [], "( ( Ord %s /\\ %s e. %s ) -> %s C_ %s )" % (Fs(MV), KV, Fs(MV), KV, Fs(MV)))], "%s C_ %s" % (KV, Fs(MV)))
                sP = c4.get("%s e. _om" % Pp)
                NPK = "( %s +o %s )" % (Pp, KV)
                wsub = c4.st("mpbid", [kss, c4.st("syl3anc", [ko, fF4, sP, p.st("nnaword", [], "( ( %s e. _om /\\ %s e. _om /\\ %s e. _om ) -> ( %s C_ %s <-> %s C_ %s ) )" % (KV, Fs(MV), Pp, KV, Fs(MV), NPK, NPF))],
                                                            "( %s C_ %s <-> %s C_ %s )" % (KV, Fs(MV), NPK, NPF))], "%s C_ %s" % (NPK, NPF))
                kpCk = kps_le_n(p, c4, Cs(MV), NPK, NPF, None, None, wsub, L34(kpC, KPS(Cs(MV), NPF)))
                HB = (("%s e. KEx" % Cs(MV), KPS(Cs(MV), NPK)), ("%s e. _om" % Pp, "%s e. _om" % KV))
                kpBk = kasm.apply(p, c4, "kpsbd", HB, KPS(BD(Cs(MV), Pp), KV), {"%s e. KEx" % Cs(MV): L34(cK, "%s e. KEx" % Cs(MV)), KPS(Cs(MV), NPK): kpCk, "%s e. _om" % KV: ko})
                mR = L34(ml, "%s e. %s" % (MV, Mm))
                rf = rsp_at(p, c4, "k", KV, RP, lambda k: L9b(MV, k), rsp_at(p, c4, "o", MV, Mm, lambda o: "A. k e. ( KMrp ` <. D , %s >. ) %s" % (o, L9b(o, "k")), c4.get(L9), mR), kR)
                SPKj = lambda j: tinst(SPKp, {"J": j})
                spk = rsp_at(p, c4, "k", KV, RP, lambda k: tsub(SPKb(k), {"J": MV}), rsp_at(p, c4, "j'", MV, Mm, SPKj, c4.get(SPKA), mR), kR)
                DRo = lambda o: "A. w e. ( KMrp ` <. D , %s >. ) %s" % (o, tsub(DERK, {"J": o, "K": "w"}))
                der = rsp_at(p, c4, "w", KV, RP, lambda w: tsub(DERK, {"J": MV, "K": w}), rsp_at(p, c4, "j'", MV, Mm, DRo, c4.get(DERA), mR), kR)
                TGo = lambda o: "A. k e. ( KMrp ` <. D , %s >. ) %s e. %s" % (o, tsub(TGk("k"), {"J": o}), NF)
                tk = rsp_at(p, c4, "k", KV, RP, lambda k: "%s e. %s" % (tsub(TGk(k), {"J": MV}), NF), rsp_at(p, c4, "j'", MV, Mm, TGo, c4.get(TGFA), mR), kR)
                MP = {"J": MV, "K": KV}
                assert tsub(CJ, MP) == Cs(MV) and tsub(BJ, MP) == BD(Cs(MV), Pp) and tsub(RFbK, MP) == L9b(MV, KV)
                f = {"%s e. KEx" % Cs(MV): L34(cK, "%s e. KEx" % Cs(MV)), KPS(Cs(MV), Pp): L34(kpCP, KPS(Cs(MV), Pp)), "%s e. _om" % KV: ko, KPS(BD(Cs(MV), Pp), KV): kpBk,
                     L9b(MV, KV): rf, tsub(SPKK, MP): spk, tsub(DERK, MP): der}
                f.update(tgl_facts(p, c4, KV, tk, c4.get(FORM), c4.get(CLAA), c4.get(NMAE("Y")), c4.get(IXA), sP, j=MV))
                so = kasm.apply(p, c4, "kmspone", tinst(KMSPONE_H, MP), tsub(KMSPONE, MP), f)
                DK, NY, BK_ = tsub(DMK, MP), tsub(NYKK, MP), tsub(BKK, MP)
                assert DK == DMB(MV, KV)
                XYh = lambda h: XTs(DK, NY, "S", h, UTt)
                XHh = lambda m: XTs(BD(Cs(MV), Pp), KV, "S", m, UTt)
                ONEB = lambda h: "A. q e. %s %s = 1o" % (XYh(h), VQu(BK_, "q"))
                s1 = rsp_at(p, c4, "m", ZV, XTs(Cs(MV), Pp, "S", Z0, UTt), lambda m: "A. h e. %s %s" % (XHh(m), ONEB("h")), so, L34(zC, "%s e. %s" % (ZV, XTs(Cs(MV), Pp, "S", Z0, UTt))))
                dK = c4.st("simp1d", [rf], "%s e. KEx" % DK)
                nyo = c4.st("simp2d", [rf], "%s e. _om" % NY)
                kpj = c4.st("simp3d", [rf], "A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o" % (NY, DK))
                kpD = c4.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DK, DK))],
                                                            "( A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> %s )" % (NY, DK, KPS(DK, NY)))], KPS(DK, NY))
                BQ2 = lambda e, r: "( ( %s /\\ A. q e. %s %s e. 2o ) -> %s e. 2o )" % (KPS(e, NY), XTs(e, NY, "S", r, UTt), VQu("( ( KBd ` %s ) ` %s )" % (e, NY), "q"), VQu(e, r))
                kip = p.st("kiprop", [], "( %s e. _om -> ( ( S e. %s /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (NY, D1, UTt, D3, D2, BQ2("e", "r")))
                kip1 = c4.st("sylc", [nyo, c4.st("jca", [c4.get("S e. %s" % D1), L4(ut, "%s e. %s" % (UTt, D3))], "( S e. %s /\\ %s e. %s )" % (D1, UTt, D3)), kip], "A. e e. KEx A. r e. %s %s" % (D2, BQ2("e", "r")))
                assert "( ( KBd ` %s ) ` %s )" % (DK, NY) == BK_

                def ph(c5):
                    ch5 = ch4 + [c5.H]
                    L5 = lambda lab, x: up(p, lab, x, ch5)
                    L45 = lambda lab, x: up(p, lab, x, [c4.H, c5.H])
                    hl = c5.get("%s e. %s" % (HV, XHh(ZV)))
                    hD = c5.st("simpld", [xtshr_b(p, c5, BD(Cs(MV), Pp), up(p, bjK, "%s e. KEx" % BD(Cs(MV), Pp), [c3.H, c4.H, c5.H]), KV, L45(ko, "%s e. _om" % KV), L45(kpBk, KPS(BD(Cs(MV), Pp), KV)), ZV,
                                                   up(p, zD, "%s e. %s" % (ZV, D2), [c2.H, c3.H, c4.H, c5.H]), HV, hl, "S", c5.get("S e. %s" % D1), UTt, L5(ut, "%s e. %s" % (UTt, D3)))], "%s e. %s" % (HV, D2))
                    s2 = rsp_at(p, c5, "h", HV, XHh(ZV), ONEB, L45(s1, "A. h e. %s %s" % (XHh(ZV), ONEB("h"))), hl)
                    A1 = VQu(BK_, "q")
                    imp = p.st("mpbiri", [p.st("1oel2o", [], "1o e. 2o"), p.st("eleq1", [], "( %s = 1o -> ( %s e. 2o <-> 1o e. 2o ) )" % (A1, A1))], "( %s = 1o -> %s e. 2o )" % (A1, A1))
                    s3 = c5.st("syl", [s2, p.st("ralimi", [imp], "( %s -> A. q e. %s %s e. 2o )" % (ONEB(HV), XYh(HV), A1))], "A. q e. %s %s e. 2o" % (XYh(HV), A1))
                    k2 = c5.st("sylc", [c5.st("jca", [L45(dK, "%s e. KEx" % DK), hD], "( %s e. KEx /\\ %s e. %s )" % (DK, HV, D2)), L45(kip1, "A. e e. KEx A. r e. %s %s" % (D2, BQ2("e", "r"))),
                                        p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (DK, BQ2("e", "r"), BQ2(DK, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (HV, BQ2(DK, "r"), BQ2(DK, HV)))],
                                             "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (DK, HV, D2, D2, BQ2("e", "r"), BQ2(DK, HV)))], BQ2(DK, HV))
                    v2 = c5.st("mpd", [c5.st("jca", [L45(kpD, KPS(DK, NY)), s3], "( %s /\\ A. q e. %s %s e. 2o )" % (KPS(DK, NY), XYh(HV), A1)), k2], "%s e. 2o" % VQu(DK, HV))
                    return c5.st("sylib", [v2, p.st("el2oss1o", [], "( %s e. 2o <-> %s C_ 1o )" % (VQu(DK, HV), VQu(DK, HV)))], HR0B(MV, KV, HV))
                return ral_intro(p, c4, "h", HV, XHh(ZV), lambda h: HR0B(MV, KV, h), ph)
            return ral_intro(p, c3, "k", KV, RP, lambda k: HR0h(ZV, MV, k), pk)
        return ral_intro(p, c2, "m", MV, Mm, lambda m: HR0k(ZV, m), pm)
    ral_intro(p, c, "z", ZV, XAU, HR0m, pz)
    p.done()


if __name__ == "__main__":
    gen_kmzrxk()
    gen_kmsrcp()
    gen_kmsrc()
    gen_kmspone()
    gen_kmhr0()
    open("k50c.msrc", "w").write("\n".join(kh.L) + "\n")
