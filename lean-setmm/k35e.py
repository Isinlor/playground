#!/usr/bin/env python3
"""Step 4b (k35, discharging the semantic hypotheses of the environment
step): the recursive fields' domains at the constant values of the type
former ( ` (/) ` lies in the value of a telescope whose body holds ` (/) `
at every reached valuation, kprft ; the blanked valuation reached at
` KUt ` through the first ` K ` fields from the hypotheses below ` K ` ,
kzrxk ).  Writes k35e.msrc."""
import inspect
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import up, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k30y import pick
from k30o import xtshr_b, grp
import k24f
import k24j
import k24n
import k15d
import k15b
import k33b as K33B
from k24b import one_fd
from k19a import NM, PM
from kind import CL
from k21a import As, Pp, Qq, NN, Mm, Cs, Fs, BD, DM
from k16b import GC, GCo
import k16b as K16B
import k20c as K20
import k30y as K30Y
from k16d import kxtdm_inst, kps_le_n
import k28d as K28D
from k28d import FD
import k35c as K35C
from k35c import XTs, Z0
del kh.L[:]

Z0F = "( z e. %s |-> (/) )" % D2
VAL = lambda e, q, t: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (e, q, t)
BDN = "( ( KBd ` E ) ` N )"
PRFB = "A. q e. %s (/) e. %s" % (XTs("E", "N", "S", "R", "T"), VAL(BDN, "q", "T"))
KPRFT_H = (("E e. KEx", "N e. _om", KPS("E", "N")), ("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), PRFB)
KPRFT = "(/) e. %s" % VAL("E", "R", "T")


def gen_kprft():
    p = P("kprft", "The empty set lies in the value of a telescope whose body holds the empty set at every valuation reached through the binders.")
    c = Ctx(p, KPRFT_H)
    g = c.get
    XQ = XTs("E", "N", "S", "R", "T")
    KC = lambda e, r: "( ( KCu ` %s ) ` <. N , <. %s , <. S , <. %s , T >. >. >. >. )" % (e, Z0F, r)
    KCT = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> %s e. %s )" % (KPS(e, "N"), XTs(e, "N", "S", r, "T"), Z0F, VAL("( ( KBd ` %s ) ` N )" % e, "q", "T"), KC(e, r), VAL(e, r, "T"))
    fd = K28D.z0f_fd(p, c)
    st = c.st("jca", [g("S e. %s" % D1), g("T e. %s" % D3)], "( S e. %s /\\ T e. %s )" % (D1, D3))
    k = p.st("kcutyp", [], "( N e. _om -> ( ( ( S e. %s /\\ T e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, D3, Z0F, FD, D2, KCT("e", "r")))
    k1 = c.st("sylc", [g("N e. _om"), c.st("jca", [st, fd], "( ( S e. %s /\\ T e. %s ) /\\ %s e. %s )" % (D1, D3, Z0F, FD)), k], "A. e e. KEx A. r e. %s %s" % (D2, KCT("e", "r")))
    er = c.st("jca", [g("E e. KEx"), g("R e. %s" % D2)], "( E e. KEx /\\ R e. %s )" % D2)
    k2 = c.st("sylc", [er, k1, p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (KCT("e", "r"), KCT("E", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (KCT("E", "r"), KCT("E", "R")))],
                                               "( ( E e. KEx /\\ R e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, KCT("e", "r"), KCT("E", "R")))], KCT("E", "R"))
    BODY = lambda q: "( %s ` %s ) e. %s" % (Z0F, q, VAL(BDN, q, "T"))

    def pq(c2):
        ch = [c.H, c2.H]
        L = lambda lab, x: up(p, lab, x, ch)
        ql = c2.get("q' e. %s" % XQ)
        qd = c2.st("simpld", [xtshr_b(p, c2, "E", c2.get("E e. KEx"), "N", c2.get("N e. _om"), c2.get(KPS("E", "N")), "R", c2.get("R e. %s" % D2), "q'", ql, "S", c2.get("S e. %s" % D1), "T", c2.get("T e. %s" % D3))],
                    "q' e. %s" % D2)
        z0 = c2.st("syl", [qd, p.st("fvmpt", [p.st("!cong", [], "( z = q' -> (/) = (/) )"), p.st("eqid", [], "%s = %s" % (Z0F, Z0F)), p.st("0ex", [], "(/) e. _V")],
                                    "( q' e. %s -> ( %s ` q' ) = (/) )" % (D2, Z0F))], "( %s ` q' ) = (/)" % Z0F)
        pr = rsp_at(p, c2, "q", "q'", XQ, lambda q: "(/) e. %s" % VAL(BDN, q, "T"), c2.get(PRFB), ql)
        return c2.st("eqeltrd", [z0, pr], BODY("q'"))
    ral = ral_intro(p, c, "q", "q'", XQ, BODY, pq)
    m = c.st("mpd", [c.st("jca", [g(KPS("E", "N")), ral], "( %s /\\ A. q e. %s %s )" % (KPS("E", "N"), XQ, BODY("q"))), k2], "%s e. %s" % (KC("E", "R"), VAL("E", "R", "T")))
    K0B = lambda e, r: "( %s -> %s = (/) )" % (KPS(e, "N"), KC(e, r))
    k0 = p.st("kcu0f", [], "( N e. _om -> ( ( S e. %s /\\ T e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, D3, D2, K0B("e", "r")))
    k01 = c.st("sylc", [g("N e. _om"), st, k0], "A. e e. KEx A. r e. %s %s" % (D2, K0B("e", "r")))
    k02 = c.st("sylc", [er, k01, p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (K0B("e", "r"), K0B("E", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (K0B("E", "r"), K0B("E", "R")))],
                                                 "( ( E e. KEx /\\ R e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, K0B("e", "r"), K0B("E", "R")))], K0B("E", "R"))
    k03 = c.st("mpd", [g(KPS("E", "N")), k02], "%s = (/)" % KC("E", "R"))
    c.st("eqeltrrd", [k03, m], KPRFT)
    p.done()


# ------------------------------------------------------------------ kzrxk
SNRK = k24f.SNR.replace("A. i e. %s ( -." % k24f.fJ, "A. i e. K ( -.", 1)
SRCK = k24f.SRC.replace("A. i e. %s A. g" % k24f.RPJ, "A. i e. ( %s i^i K ) A. g" % k24f.RPJ, 1)
assert SNRK != k24f.SNR and SRCK != k24f.SRC
KZK_H = (k24f.KZR_H[0], k24f.KZR_H[1], (k24f.KZR_H[2][0], (SNRK, SRCK), ("K e. _om", "K C_ %s" % k24f.fJ)))
KZRXK = "A. x e. %s %s e. %s" % (k24f.XTn("K", "U"), k24f.ZRn("K", "x"), k24f.XTn("K", k24f.UTt))


def _src_kzrxk():
    s = inspect.getsource(k24f.gen_kzrxt)
    reps = [
        ('def gen_kzrxt():', 'def gen_kzrxk():', 1),
        ('p = P("kzrxt", "A valuation reached through the fields of a constructor at constant values ` U ` , with ` (/) ` at the recursive positions, is reached at ` KUt ` , when the non-recursive domains take the same values there and the recursive domains contain ` (/) ` .")',
         'p = P("kzrxk", "A valuation reached through the first ` K ` fields of a constructor at constant values ` U ` , with ` (/) ` at the recursive positions, is reached at ` KUt ` , when below ` K ` the non-recursive domains take the same values there and the recursive domains contain ` (/) ` .")', 1),
        ('KZR_H', 'KZK_H', None),
        ('PH = lambda m: "( %s -> ( %s C_ %s -> %s ) )" % (H, m, fJ, BODY(m))', 'PH = lambda m: "( %s -> ( %s C_ K -> %s ) )" % (H, m, BODY(m))', 1),
        ('"( %s -> ( (/) C_ %s -> %s ) )" % (c0.H, fJ, BODY("(/)"))', '"( %s -> ( (/) C_ K -> %s ) )" % (c0.H, BODY("(/)"))', 1),
        ('"suc n C_ %s" % fJ))', '"suc n C_ K"))', 1),
        ('gs("suc n C_ %s" % fJ)', 'gs("suc n C_ K")', 1),
        ('gs(SNR), gs(SRC))', 'gs(SNRK), gs(SRCK))', 1),
        ('"( n e. _V -> ( suc n C_ %s -> n e. %s ) )" % (fJ, fJ))], "( suc n C_ %s -> n e. %s )" % (fJ, fJ))], "n e. %s" % fJ)',
         '"( n e. _V -> ( suc n C_ K -> n e. K ) )")], "( suc n C_ K -> n e. K )")], "n e. K")', 1),
        ('nss = cS.st("syl2anc", [cS.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ), nf_, p.st("ordelss", [], "( ( Ord %s /\\\\ n e. %s ) -> n C_ %s )" % (fJ, fJ, fJ))], "n C_ %s" % fJ)',
         'nss = cS.st("syl2anc", [cS.st("syl", [gs("K e. _om"), p.st("nnord", [], "( K e. _om -> Ord K )")], "Ord K"), nf_, p.st("ordelss", [], "( ( Ord K /\\\\ n e. K ) -> n C_ K )")], "n C_ K")', 1),
        ('"( n C_ %s -> %s )" % (fJ, BODY("n"))', '"( n C_ K -> %s )" % BODY("n")', 1),
        ('kps1 = cS.st("mpd", [kpf, cS.st("syl", [sn, ', 'snf = cS.st("sstrd", [sn, gs("K C_ %s" % fJ)], "suc n C_ %s" % fJ)\n    kps1 = cS.st("mpd", [kpf, cS.st("syl", [snf, ', 1),
        ('up(p, L4(src, SRC), SRC, [c4.H, c5.H]), c5.get("n e. %s" % RPJ))',
         'up(p, L4(src, SRCK), SRCK, [c4.H, c5.H]), c5.st("elind", [c5.get("n e. %s" % RPJ), up(p, L4(nf_, "n e. K"), "n e. K", [c4.H, c5.H])], "n e. ( %s i^i K )" % RPJ))', 1),
        ('s1 = rsp_at(p, c5, "i", "n", RPJ, ', 's1 = rsp_at(p, c5, "i", "n", "( %s i^i K )" % RPJ, ', 1),
        ('t1 = rsp_at(p, c6, "i", "n", fJ, ', 't1 = rsp_at(p, c6, "i", "n", "K", ', 1),
        ('up(p, L4(snr, SNR), SNR, [c4.H, c6.H]), up(p, L4(nf_, "n e. %s" % fJ), "n e. %s" % fJ, [c4.H, c6.H]))', 'up(p, L4(snr, SNRK), SNRK, [c4.H, c6.H]), up(p, L4(nf_, "n e. K"), "n e. K", [c4.H, c6.H]))', 1),
        ('"( %s -> ( suc n C_ %s -> %s ) )" % (tstr((("n e. _om", PH("n")), KZK_H)), fJ, BODY("suc n"))', '"( %s -> ( suc n C_ K -> %s ) )" % (tstr((("n e. _om", PH("n")), KZK_H)), BODY("suc n"))', 1),
        ('cg(fJ), base, e3], "( %s e. _om -> %s )" % (fJ, PH(fJ)))', 'cg("K"), base, e3], "( K e. _om -> %s )" % PH("K"))', 1),
        ('pf = cF.st("mpd", [cF.get("%s e. _om" % fJ), cF.st("a1i", [ind], "( %s e. _om -> %s )" % (fJ, PH(fJ)))], PH(fJ))', 'pf = cF.st("mpd", [cF.get("K e. _om"), cF.st("a1i", [ind], "( K e. _om -> %s )" % PH("K"))], PH("K"))', 1),
        ('"( %s C_ %s -> %s )" % (fJ, fJ, BODY(fJ)))', '"( K C_ K -> %s )" % BODY("K"))', 1),
        ('cF.st("mpi", [p.st("ssid", [], "%s C_ %s" % (fJ, fJ)), pf2], BODY(fJ))', 'cF.st("mpi", [p.st("ssid", [], "K C_ K"), pf2], BODY("K"))', 1),
    ]
    for a, b, n in reps:
        cnt = s.count(a)
        assert cnt >= 1 and (n is None or cnt == n), (cnt, a[:90])
        s = s.replace(a, b)
    return s


_g = dict(vars(k24f))
_g.update(SNRK=SNRK, SRCK=SRCK, KZK_H=KZK_H)
exec(_src_kzrxk(), _g)
gen_kzrxk = _g["gen_kzrxk"]


# ------------------------------------------------------------------ kgnm
GSB = lambda B, N: "( c' e. _om |-> ( %s KAg ( KSb ` <. %s , suc c' >. ) ) )" % (B, N)
KGNM_H = (("N e. _om", "M e. %s" % PM), "A. o e. N %s" % NM("( B KAg o )", "M"))
KGNM = "A. k e. N %s" % NM("( %s ` k )" % GSB("B", "N"), "M")


def gen_kgnm():
    p = P("kgnm", "The arguments of a spine listed from the last, as a function, mention only names that all the arguments mention.")
    c = Ctx(p, KGNM_H)
    G = GSB("B", "N")

    def pk(c2):
        kl = c2.get("k' e. N")
        nl = c2.get("N e. _om")
        SBk = "( KSb ` <. N , suc k' >. )"
        sb = c2.st("simpld", [c2.st("syl2anc", [nl, kl, p.st("ksbre", [], "( ( N e. _om /\\ k' e. N ) -> ( %s e. N /\\ ( KSb ` <. N , suc %s >. ) = k' ) )" % (SBk, SBk))],
                                    "( %s e. N /\\ ( KSb ` <. N , suc %s >. ) = k' )" % (SBk, SBk))], "%s e. N" % SBk)
        ko = c2.st("syl2anc", [kl, nl, p.st("elnn", [], "( ( k' e. N /\\ N e. _om ) -> k' e. _om )")], "k' e. _om")
        GV = "( B KAg %s )" % SBk
        fv = c2.st("syl", [ko, p.st("fvmpt", [p.st("!cong", [], "( c' = k' -> ( B KAg ( KSb ` <. N , suc c' >. ) ) = %s )" % GV), p.st("eqid", [], "%s = %s" % (G, G)), p.st("ovex", [], "%s e. _V" % GV)],
                                    "( k' e. _om -> ( %s ` k' ) = %s )" % (G, GV))], "( %s ` k' ) = %s" % (G, GV))
        nm = rsp_at(p, c2, "o", SBk, "N", lambda o: NM("( B KAg %s )" % o, "M"), c2.get(KGNM_H[1]), sb)
        e = c2.st("fveq1d", [c2.st("fveq2d", [fv], "( KNm ` ( %s ` k' ) ) = ( KNm ` %s )" % (G, GV))], "( ( KNm ` ( %s ` k' ) ) ` M ) = ( ( KNm ` %s ) ` M )" % (G, GV))
        return c2.st("mpbird", [nm, c2.st("eqeq1d", [e], "( %s <-> %s )" % (NM("( %s ` k' )" % G, "M"), NM(GV, "M")))], NM("( %s ` k' )" % G, "M"))
    ral_intro(p, c, "k", "k'", "N", lambda k: NM("( %s ` %s )" % (G, k), "M"), pk)
    p.done()


# ------------------------------------------------------------------ ksrcp
UTt = k24f.UTt
Is = k24j.Ih
TJ = "( 1st ` ( 2nd ` ( ( 2nd ` ( 2nd ` ( 2nd ` D ) ) ) ` J ) ) )"
DMK, NYKK, BKK = k24n.dmK("K"), k24n.NYK("K"), k24n.BK("K")
GCK = GSB(BKK, NN)
ONE = "( h e. %s |-> 1o )" % D2
RFbK = "( %s e. KEx /\\ %s e. _om /\\ A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o )" % (DMK, NYKK, NYKK, DMK)
MAPK = {"U": UTt, "E": TJ, "N": Pp, "K": "K", "B": DMK, "L": NYKK, "A": As, "M": NN, "G": GCK}
TYKH = tinst(K35C.KTYK_H, MAPK)
DERK = TYKH[2][1]
AGU = "A. o e. Y ( T ` o ) = ( %s ` o )" % UTt
SPKK = k24n.SPKb("K")
KSRCP_L = ["K e. %s" % k24f.RPJ, "Z e. %s" % XTs(TJ, Pp, "S", Z0, UTt), "%s KMod F" % UTt, "%s e. KEx" % TJ, "%s e. _om" % Pp, KPS(TJ, Pp), RFbK,
           "%s e. KEx" % As, CL(As, "(/)"), "%s e. _om" % NN, KPS(As, NN), "Y e. %s" % PM, NM(As, "Y"), SPKK, DERK, AGU, "%s e. _om" % Is]
KSRCP_H = (KZK_H, grp(KSRCP_L[:8]), grp(KSRCP_L[8:]))
SRCAT = lambda k: "A. g e. %s (/) e. %s" % (k24f.XTn(k, "U"), "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (k24n.dmK(k), k24f.ZRn(k, "g"), UTt))
KSRCP = SRCAT("K")
assert "A. i e. %s %s" % (k24f.RPJ, SRCAT("i")) == k24f.SRC


def ut_at_I(p, c):
    """( H -> ( ( UT ` I ) ` S ) = KCu ( AF , PN , ONE , S , Z0 , T ) ), from D e. _V, T e. D3, S e. D1, I e. _om"""
    g = c.get
    tv = c.st("elexd", [g("T e. %s" % D3)], "T e. _V")
    dt = c.st("jca", [g("D e. _V"), tv], "( D e. _V /\\ T e. _V )")
    KTF = "( KTf ` <. D , T >. )"
    MPT = "( n e. _om |-> if ( n = %s , %s , ( T ` n ) ) )" % (Is, KTF)
    IFI = "if ( %s = %s , %s , ( T ` %s ) )" % (Is, Is, KTF, Is)
    u1 = c.st("syl", [dt, p.st("kutval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (UTt, MPT))], "%s = %s" % (UTt, MPT))
    e1 = c.st("fveq1d", [u1], "( %s ` %s ) = ( %s ` %s )" % (UTt, Is, MPT, Is))
    e2 = c.st("syl", [g("%s e. _om" % Is), p.st("fvmpt", [p.st("!cong", [], "( n = %s -> if ( n = %s , %s , ( T ` n ) ) = %s )" % (Is, Is, KTF, IFI)), p.st("eqid", [], "%s = %s" % (MPT, MPT)),
                                                          p.st("ifex", [p.st("fvex", [], "%s e. _V" % KTF), p.st("fvex", [], "( T ` %s ) e. _V" % Is)], "%s e. _V" % IFI)],
                                                "( %s e. _om -> ( %s ` %s ) = %s )" % (Is, MPT, Is, IFI))], "( %s ` %s ) = %s" % (MPT, Is, IFI))
    e3 = c.st("a1i", [p.st("ax-mp", [p.st("eqid", [], "%s = %s" % (Is, Is)), p.st("iftrue", [], "( %s = %s -> %s = %s )" % (Is, Is, IFI, KTF))], "%s = %s" % (IFI, KTF))], "%s = %s" % (IFI, KTF))
    ui = c.st("eqtrd", [e1, c.st("eqtrd", [e2, e3], "( %s ` %s ) = %s" % (MPT, Is, KTF))], "( %s ` %s ) = %s" % (UTt, Is, KTF))
    KC = lambda s_: "( ( KCu ` %s ) ` <. %s , <. %s , <. %s , <. %s , T >. >. >. >. )" % (As, NN, ONE, s_, Z0)
    MS = "( s e. %s |-> %s )" % (D1, KC("s"))
    t1 = c.st("syl", [dt, p.st("ktfval", [], "( ( D e. _V /\\ T e. _V ) -> %s = %s )" % (KTF, MS))], "%s = %s" % (KTF, MS))
    f1 = c.st("fveq1d", [t1], "( %s ` S ) = ( %s ` S )" % (KTF, MS))
    f2 = c.st("syl", [g("S e. %s" % D1), p.st("fvmpt", [p.st("!cong", [], "( s = S -> %s = %s )" % (KC("s"), KC("S"))), p.st("eqid", [], "%s = %s" % (MS, MS)), p.st("fvex", [], "%s e. _V" % KC("S"))],
                                              "( S e. %s -> ( %s ` S ) = %s )" % (D1, MS, KC("S")))], "( %s ` S ) = %s" % (MS, KC("S")))
    u2 = c.st("fveq1d", [ui], "( ( %s ` %s ) ` S ) = ( %s ` S )" % (UTt, Is, KTF))
    return c.st("eqtrd", [u2, c.st("eqtrd", [f1, f2], "( %s ` S ) = %s" % (KTF, KC("S")))], "( ( %s ` %s ) ` S ) = %s" % (UTt, Is, KC("S")))


def gen_ksrcp():
    p = P("ksrcp", "The domain of a recursive field at the constant values of the type former, at the blanked valuation, contains the empty set, when the earlier fields meet the blanking hypotheses and the index arguments of its codomain derivably have the former's binder types.")
    c = Ctx(p, KSRCP_H)
    g = c.get
    kzr = kasm.apply(p, c, "kzrxk", KZK_H, KZRXK, {})
    BJ, fJ = k24f.BJ, k24f.fJ
    kpBK = c.st("mpd", [g(KPS(BJ, fJ)), c.st("syl", [g("K C_ %s" % fJ), p.st("ssralv", [], "( K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "K")))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, "K")))], KPS(BJ, "K"))
    dK = c.st("simp1d", [g(RFbK)], "%s e. KEx" % DMK)
    nyo = c.st("simp2d", [g(RFbK)], "%s e. _om" % NYKK)
    kpj = c.st("simp3d", [g(RFbK)], "A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o" % (NYKK, DMK))
    kpD = c.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMK, DMK))],
                                               "( A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> %s )" % (NYKK, DMK, KPS(DMK, NYKK)))], KPS(DMK, NYKK))
    BKs, (A_, B_, C_, D_) = K33B.spk_parts("J", "K", "Y")
    assert BKs == BKK and SPKK == "( ( %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (A_, B_, C_, D_)
    spA = c.st("simpld", [c.st("simpld", [g(SPKK)], "( %s /\\ %s )" % (A_, B_))], A_)
    spB = c.st("simprd", [c.st("simpld", [g(SPKK)], "( %s /\\ %s )" % (A_, B_))], B_)
    spD = c.st("simprd", [c.st("simprd", [g(SPKK)], "( %s /\\ %s )" % (C_, D_))], D_)
    bK = c.st("syl3anc", [dK, nyo, kpD, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (DMK, NYKK, KPS(DMK, NYKK), BKK))], "%s e. KEx" % BKK)
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NN, GCK)
    gK = c.st("syl3anc", [bK, g("%s e. _om" % NN), spA, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (BKK, NN, A_, GKX))], GKX)
    GNM = "A. k e. %s %s" % (NN, NM("( %s ` k )" % GCK, "Y"))
    gN = kasm.apply(p, c, "kgnm", tinst(KGNM_H, {"N": NN, "M": "Y", "B": BKK}), GNM, {D_: spD})
    gV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % GCK)], "%s e. _V" % GCK)
    TYC = tsub(K35C.KTYK, MAPK)
    ty = kasm.apply(p, c, "ktyk", TYKH, TYC, {KPS(BJ, "K"): kpBK, "%s e. KEx" % DMK: dK, "%s e. _om" % NYKK: nyo, KPS(DMK, NYKK): kpD, "%s e. _V" % GCK: gV, GKX: gK, GNM: gN})
    ut = c.st("syl", [g("%s KMod F" % UTt), p.st("kmodd3", [], "( %s KMod F -> %s e. %s )" % (UTt, UTt, D3))], "%s e. %s" % (UTt, D3))
    uval = ut_at_I(p, c)
    oneD = one_fd(p, c)
    SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (NN, NN, NN, BKK, GCK)
    shg = c.st("syl", [g("%s e. _om" % NN), p.st("kgsh", [], "( %s e. _om -> %s )" % (NN, SHG))], SHG)
    XG = k24f.XTn("K", "U")
    BL = lambda x: k24f.ZRn("K", x)
    VQ = lambda e, q, t: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (e, q, t)

    def pg(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch2)
        gl = c2.get("g' e. %s" % XG)
        bl = rsp_at(p, c2, "x", "g'", XG, lambda x: "%s e. %s" % (BL(x), k24f.XTn("K", UTt)), L2(kzr, KZRXK), gl)
        bD = c2.st("simpld", [xtshr_b(p, c2, BJ, c2.get("%s e. KEx" % BJ), "K", c2.get("K e. _om"), L2(kpBK, KPS(BJ, "K")), "Z", c2.get("Z e. %s" % D2), BL("g'"), bl, "S", c2.get("S e. %s" % D1), UTt, L2(ut, "%s e. %s" % (UTt, D3)))],
                   "%s e. %s" % (BL("g'"), D2))
        XM = XTs(TJ, Pp, "S", Z0, UTt)
        XH = lambda m: XTs(BJ, "K", "S", m, UTt)
        XY = lambda h: XTs(DMK, NYKK, "S", h, UTt)
        TB = lambda y: "A. k' e. %s %s" % (NN, tsub(K35C.TYBv("k'", y), MAPK))
        t1 = rsp_at(p, c2, "m", "Z", XM, lambda m: "A. h e. %s A. y' e. %s %s" % (XH(m), XY("h"), TB("y'")), L2(ty, TYC), c2.get("Z e. %s" % XM))
        t2 = rsp_at(p, c2, "h", BL("g'"), XH("Z"), lambda h: "A. y' e. %s %s" % (XY(h), TB("y'")), t1, bl)
        XQ = XY(BL("g'"))

        def pq(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, x: up(p, lab, x, ch3)
            ql = c3.get("q' e. %s" % XQ)
            t3 = rsp_at(p, c3, "y'", "q'", XQ, TB, up(p, t2, "A. y' e. %s %s" % (XQ, TB("y'")), [c2.H, c3.H]), ql)
            KIG = k15d.KIg
            TYPk = lambda k: "%s e. %s" % (KIG("( %s ` %s )" % (GCK, k), "q'", "T"), KIG("( 1st ` ( 2nd ` ( <. %s , %s >. KTy %s ) ) )" % (As, GCK, k), "q'", "T"))
            assert TB("q'") == "A. k' e. %s %s" % (NN, TYPk("k'"))
            typ = c3.st("sylib", [t3, p.st("cbvralvw", [p.st("!cong", [], "( k' = k -> ( %s <-> %s ) )" % (TYPk("k'"), TYPk("k")))], "( %s <-> A. k e. %s %s )" % (TB("q'"), NN, TYPk("k")))], "A. k e. %s %s" % (NN, TYPk("k")))
            qD = c3.st("simpld", [xtshr_b(p, c3, DMK, L3(dK, "%s e. KEx" % DMK), NYKK, L3(nyo, "%s e. _om" % NYKK), L3(kpD, KPS(DMK, NYKK)), BL("g'"), up(p, bD, "%s e. %s" % (BL("g'"), D2), [c2.H, c3.H]), "q'", ql,
                                           "S", c3.get("S e. %s" % D1), UTt, L3(ut, "%s e. %s" % (UTt, D3)))], "q' e. %s" % D2)
            MS = {"U": UTt, "R": "q'", "G": GCK, "F": ONE, "A": As, "N": NN, "B": BKK}
            KH = tinst(k24j.KSPF_H, MS)
            KC = tsub(k24j.KSPF_C, MS)
            ZA = tsub(k24j.Z0, MS)
            f = {"%s e. %s" % (UTt, D3): L3(ut, "%s e. %s" % (UTt, D3)), "q' e. %s" % D2: qD, "%s e. _V" % GCK: L3(gV, "%s e. _V" % GCK), "%s e. %s" % (ONE, FD): L3(oneD, "%s e. %s" % (ONE, FD)),
                 tsub("( ( U ` %s ) ` S ) = %s" % (Is, k24j.CUSg), MS): L3(uval, tsub("( ( U ` %s ) ` S ) = %s" % (Is, k24j.CUSg), MS)),
                 "%s e. KEx" % BKK: L3(bK, "%s e. KEx" % BKK), A_: L3(spA, A_), tsub("( B KSp N ) = %s" % k24j.ICg, MS): L3(spB, B_),
                 SHG: L3(shg, SHG), GKX: L3(gK, GKX), GNM: L3(gN, GNM), "A. k e. %s %s" % (NN, TYPk("k")): typ}
            assert tsub("( B KSp N ) = %s" % k24j.ICg, MS) == B_
            sp = kasm.apply(p, c3, "kspfi", KH, KC, f)
            XA = k15d.XTg(As, NN, k15b.R0, "T")
            zX = c3.st("simpld", [sp], "%s e. %s" % (ZA, XA))
            veq = c3.st("simprd", [sp], "%s = ( %s ` %s )" % (VQ(BKK, "q'", UTt), ONE, ZA))
            zD = c3.st("simpld", [xtshr_b(p, c3, As, c3.get("%s e. KEx" % As), NN, c3.get("%s e. _om" % NN), c3.get(KPS(As, NN)), k15b.R0, c3.st("a1i", [p.st("kr0", [], "%s e. %s" % (k15b.R0, D2))], "%s e. %s" % (k15b.R0, D2)),
                                           ZA, zX, "S", c3.get("S e. %s" % D1), "T", c3.get("T e. %s" % D3))], "%s e. %s" % (ZA, D2))
            o1 = c3.st("syl", [zD, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % ZA), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                        "( %s e. %s -> ( %s ` %s ) = 1o )" % (ZA, D2, ONE, ZA))], "( %s ` %s ) = 1o" % (ONE, ZA))
            v1 = c3.st("eqtrd", [veq, o1], "%s = 1o" % VQ(BKK, "q'", UTt))
            return c3.st("eleqtrrd", [c3.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), v1], "(/) e. %s" % VQ(BKK, "q'", UTt))
        prf = ral_intro(p, c2, "q", "q'", XQ, lambda q: "(/) e. %s" % VQ(BKK, q, UTt), pq)
        MP = {"E": DMK, "N": NYKK, "R": BL("g'"), "T": UTt}
        assert tsub(BDN, MP) == BKK
        return kasm.apply(p, c2, "kprft", tinst(KPRFT_H, MP), tsub(KPRFT, MP),
                          {"%s e. KEx" % DMK: L2(dK, "%s e. KEx" % DMK), "%s e. _om" % NYKK: L2(nyo, "%s e. _om" % NYKK), KPS(DMK, NYKK): L2(kpD, KPS(DMK, NYKK)),
                           "%s e. %s" % (BL("g'"), D2): bD, "%s e. %s" % (UTt, D3): L2(ut, "%s e. %s" % (UTt, D3)), tsub(PRFB, MP): prf})
    ral_intro(p, c, "g", "g'", XG, lambda g_: "(/) e. %s" % VQ(DMK, BL(g_), UTt), pg)
    p.done()


# ------------------------------------------------------------------ ksrc
WV = [x for x in "wvutsrqponmlkjihgfedcba" if x not in set(DERK.split()) | set(RFbK.split()) | set(SPKK.split())][0]
RFbAll = "A. k e. %s %s" % (k24f.RPJ, tsub(RFbK, {"K": "k"}))
DERAll = "A. %s e. %s %s" % (WV, k24f.RPJ, tsub(DERK, {"K": WV}))
KZR0 = (k24f.KZR_H[0], k24f.KZR_H[1], (k24f.KZR_H[2][0], k24f.SNR))
KSRC_L = [x for x in KSRCP_L if x not in ("K e. %s" % k24f.RPJ, RFbK, SPKK, DERK)] + [RFbAll, k24n.SPK, DERAll, "J e. _V"]
KSRC_H = (KZR0, grp(KSRC_L[:8]), grp(KSRC_L[8:]))


def gen_ksrc():
    p = P("ksrc", "The domains of the recursive fields at the constant values of the type former, at the blanked valuations, contain the empty set, by induction over the fields.")
    c = Ctx(p, KSRC_H)
    RPJ, fJ = k24f.RPJ, k24f.fJ
    toks = set(c.H.split()) | set(k24f.SRC.split()) | set(tstr(KSRCP_H).split()) | set("abcdefghijklmnopqrstuvwxyz")
    MV, NV, IV = pick(toks, 3)
    SK = lambda k: tsub(SRCK, {"K": k})
    PH = lambda m: "( %s -> ( %s C_ %s -> %s ) )" % (c.H, m, fJ, SK(m))
    cg = lambda v: p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (MV, v, PH(MV), PH(v)))
    BODY = lambda i: SRCAT(i)
    # base
    in0 = p.st("in0", [], "( %s i^i (/) ) = (/)" % RPJ)
    rq = p.st("ax-mp", [in0, p.st("raleq", [], "( ( %s i^i (/) ) = (/) -> ( %s <-> A. i e. (/) %s ) )" % (RPJ, SK("(/)"), BODY("i")))], "( %s <-> A. i e. (/) %s )" % (SK("(/)"), BODY("i")))
    b0 = p.st("mpbir", [p.st("ral0", [], "A. i e. (/) %s" % BODY("i")), rq], SK("(/)"))
    base = p.st("a1i", [p.st("a1i", [b0], "( (/) C_ %s -> %s )" % (fJ, SK("(/)")))], PH("(/)"))
    # step
    sn = "suc %s" % NV
    cs = Ctx(p, ((("%s e. _om" % NV, PH(NV)), KSRC_H), "%s C_ %s" % (sn, fJ)))
    g = cs.get
    nO = g("%s e. _om" % NV)
    nss = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "%s C_ %s" % (NV, sn))], "%s C_ %s" % (NV, sn)), g("%s C_ %s" % (sn, fJ))], "%s C_ %s" % (NV, fJ))
    ih = cs.st("mpd", [nss, cs.st("mpd", [g(c.H), g(PH(NV))], "( %s C_ %s -> %s )" % (NV, fJ, SK(NV)))], SK(NV))
    SNRn = tsub(SNRK, {"K": NV})
    snr = cs.st("mpd", [g(k24f.SNR), cs.st("syl", [nss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (NV, fJ, k24f.SNR, SNRn))], "( %s -> %s )" % (k24f.SNR, SNRn))], SNRn)

    def pi(c2):
        ch2 = [cs.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch2)
        il = c2.get("%s e. ( %s i^i %s )" % (IV, RPJ, sn))
        iR = c2.st("elin1d", [il], "%s e. %s" % (IV, RPJ))
        iS = c2.st("elin2d", [il], "%s e. %s" % (IV, sn))
        orr = c2.st("syl", [iS, p.st("elsuci", [], "( %s e. %s -> ( %s e. %s \\/ %s = %s ) )" % (IV, sn, IV, NV, IV, NV))], "( %s e. %s \\/ %s = %s )" % (IV, NV, IV, NV))
        ca = Ctx(p, (c2.t, "%s e. %s" % (IV, NV)))
        cha = ch2 + [ca.H]
        ra = rsp_at(p, ca, "i", IV, "( %s i^i %s )" % (RPJ, NV), BODY, up(p, ih, SK(NV), cha), ca.st("elind", [up(p, iR, "%s e. %s" % (IV, RPJ), [c2.H, ca.H]), ca.get("%s e. %s" % (IV, NV))], "%s e. ( %s i^i %s )" % (IV, RPJ, NV)))
        cb = Ctx(p, (c2.t, "%s = %s" % (IV, NV)))
        chb = ch2 + [cb.H]
        Lb = lambda lab, x: up(p, lab, x, chb)
        ieq = cb.get("%s = %s" % (IV, NV))
        nR = cb.st("eqeltrrd", [ieq, up(p, iR, "%s e. %s" % (IV, RPJ), [c2.H, cb.H])], "%s e. %s" % (NV, RPJ))
        RFn = tsub(RFbK, {"K": NV})
        f = {SNRn: Lb(snr, SNRn), SK(NV): Lb(ih, SK(NV)), "%s e. _om" % NV: Lb(nO, "%s e. _om" % NV), "%s C_ %s" % (NV, fJ): Lb(nss, "%s C_ %s" % (NV, fJ)), "%s e. %s" % (NV, RPJ): nR,
             RFn: rsp_at(p, cb, "k", NV, RPJ, lambda k: tsub(RFbK, {"K": k}), cb.get(RFbAll), nR),
             tsub(SPKK, {"K": NV}): rsp_at(p, cb, "k", NV, RPJ, k24n.SPKb, cb.get(k24n.SPK), nR),
             tsub(DERK, {"K": NV}): rsp_at(p, cb, WV, NV, RPJ, lambda w: tsub(DERK, {"K": w}), cb.get(DERAll), nR)}
        sp = kasm.apply(p, cb, "ksrcp", tinst(KSRCP_H, {"K": NV}), SRCAT(NV), f)
        rb = cb.st("mpbird", [sp, cb.st("syl", [ieq, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (IV, NV, BODY(IV), BODY(NV)))], "( %s <-> %s )" % (BODY(IV), BODY(NV)))], BODY(IV))
        return p.st("mpjaodan", [ra, rb, orr], "( %s -> %s )" % (c2.H, BODY(IV)))
    st = ral_intro(p, cs, "i", IV, "( %s i^i %s )" % (RPJ, sn), BODY, pi)
    e1 = p.st("ex", [st], "( %s -> ( %s C_ %s -> %s ) )" % (tstr((("%s e. _om" % NV, PH(NV)), KSRC_H)), sn, fJ, SK(sn)))
    e2 = p.st("ex", [e1], "( ( %s e. _om /\\ %s ) -> %s )" % (NV, PH(NV), PH(sn)))
    e3 = p.st("ex", [e2], "( %s e. _om -> ( %s -> %s ) )" % (NV, PH(NV), PH(sn)))
    ind = p.st("finds", [cg("(/)"), cg(NV), cg(sn), cg(fJ), base, e3], "( %s e. _om -> %s )" % (fJ, PH(fJ)))
    gc = c.get
    pf = c.st("mpd", [gc("%s e. _om" % fJ), c.st("a1i", [ind], "( %s e. _om -> %s )" % (fJ, PH(fJ)))], PH(fJ))
    pf2 = c.st("mpd", [gc(c.H), pf], "( %s C_ %s -> %s )" % (fJ, fJ, SK(fJ)))
    sk = c.st("mpi", [p.st("ssid", [], "%s C_ %s" % (fJ, fJ)), pf2], SK(fJ))
    rps = c.st("syl2anc", [gc("D e. _V"), gc("J e. _V"), p.st("krpss", [], "( ( D e. _V /\\ J e. _V ) -> %s C_ %s )" % (RPJ, fJ))], "%s C_ %s" % (RPJ, fJ))
    ie = c.st("sylib", [rps, p.st("dfss2", [], "( %s C_ %s <-> ( %s i^i %s ) = %s )" % (RPJ, fJ, RPJ, fJ, RPJ))], "( %s i^i %s ) = %s" % (RPJ, fJ, RPJ))
    rq2 = c.st("syl", [ie, p.st("raleq", [], "( ( %s i^i %s ) = %s -> ( %s <-> %s ) )" % (RPJ, fJ, RPJ, SK(fJ), k24f.SRC))], "( %s <-> %s )" % (SK(fJ), k24f.SRC))
    c.st("mpbid", [sk, rq2], k24f.SRC)
    p.done()


# ------------------------------------------------------------------ kspone
BJ0 = k24f.BJ
KSPONE_L = ["%s KMod F" % UTt, "%s e. KEx" % TJ, "%s e. _om" % Pp, KPS(TJ, Pp), "K e. _om", KPS(BJ0, "K"), RFbK, "%s e. KEx" % As, CL(As, "(/)"), "%s e. _om" % NN, KPS(As, NN),
            "Y e. %s" % PM, NM(As, "Y"), SPKK, DERK, AGU, "%s e. _om" % Is, "S e. %s" % D1, "T e. %s" % D3, "D e. _V"]
KSPONE_H = grp(KSPONE_L)
VQS = lambda e, q, t: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (e, q, t)
XMs = XTs(TJ, Pp, "S", Z0, UTt)
XHs = lambda m: XTs(BJ0, "K", "S", m, UTt)
XYs = lambda h: XTs(DMK, NYKK, "S", h, UTt)
KSPONE = "A. m e. %s A. h e. %s A. q e. %s %s = 1o" % (XMs, XHs("m"), XYs("h"), VQS(BKK, "q", UTt))


def gen_kspone():
    p = P("kspone", "At the constant values of the type former, the codomain of a recursive field, the former applied to the parameters and to index arguments that derivably have its binder types, has the value ` 1o ` at every valuation reached through the earlier binders.")
    c = Ctx(p, KSPONE_H)
    g = c.get
    dK = c.st("simp1d", [g(RFbK)], "%s e. KEx" % DMK)
    nyo = c.st("simp2d", [g(RFbK)], "%s e. _om" % NYKK)
    kpj = c.st("simp3d", [g(RFbK)], "A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o" % (NYKK, DMK))
    kpD = c.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DMK, DMK))],
                                               "( A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> %s )" % (NYKK, DMK, KPS(DMK, NYKK)))], KPS(DMK, NYKK))
    BKs, (A_, B_, C_, D_) = K33B.spk_parts("J", "K", "Y")
    spA = c.st("simpld", [c.st("simpld", [g(SPKK)], "( %s /\\ %s )" % (A_, B_))], A_)
    spB = c.st("simprd", [c.st("simpld", [g(SPKK)], "( %s /\\ %s )" % (A_, B_))], B_)
    spD = c.st("simprd", [c.st("simprd", [g(SPKK)], "( %s /\\ %s )" % (C_, D_))], D_)
    bK = c.st("syl3anc", [dK, nyo, kpD, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (DMK, NYKK, KPS(DMK, NYKK), BKK))], "%s e. KEx" % BKK)
    bjK = c.st("syl3anc", [g("%s e. KEx" % TJ), g("%s e. _om" % Pp), g(KPS(TJ, Pp)), p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (TJ, Pp, KPS(TJ, Pp), BJ0))], "%s e. KEx" % BJ0)
    GKX = "A. k e. %s ( %s ` k ) e. KEx" % (NN, GCK)
    gK = c.st("syl3anc", [bK, g("%s e. _om" % NN), spA, p.st("kgkx", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s )" % (BKK, NN, A_, GKX))], GKX)
    GNM = "A. k e. %s %s" % (NN, NM("( %s ` k )" % GCK, "Y"))
    gN = kasm.apply(p, c, "kgnm", tinst(KGNM_H, {"N": NN, "M": "Y", "B": BKK}), GNM, {D_: spD})
    gV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % GCK)], "%s e. _V" % GCK)
    TYC = tsub(K35C.KTYK, MAPK)
    ty = kasm.apply(p, c, "ktyk", TYKH, TYC, {"%s e. KEx" % DMK: dK, "%s e. _om" % NYKK: nyo, KPS(DMK, NYKK): kpD, "%s e. _V" % GCK: gV, GKX: gK, GNM: gN})
    ut = c.st("syl", [g("%s KMod F" % UTt), p.st("kmodd3", [], "( %s KMod F -> %s e. %s )" % (UTt, UTt, D3))], "%s e. %s" % (UTt, D3))
    uval = ut_at_I(p, c)
    oneD = one_fd(p, c)
    z0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2))
    SHG = "A. o e. %s A. k e. %s ( ( o +o suc k ) = %s -> ( %s KAg o ) = ( %s ` k ) )" % (NN, NN, NN, BKK, GCK)
    shg = c.st("syl", [g("%s e. _om" % NN), p.st("kgsh", [], "( %s e. _om -> %s )" % (NN, SHG))], SHG)
    TB = lambda y: "A. k' e. %s %s" % (NN, tsub(K35C.TYBv("k'", y), MAPK))
    KIG = k15d.KIg
    GOAL = lambda q: "%s = 1o" % VQS(BKK, q, UTt)

    def pm(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch2)
        ml = c2.get("m' e. %s" % XMs)
        mD = c2.st("simpld", [xtshr_b(p, c2, TJ, c2.get("%s e. KEx" % TJ), Pp, c2.get("%s e. _om" % Pp), c2.get(KPS(TJ, Pp)), Z0, L2(z0, "%s e. %s" % (Z0, D2)), "m'", ml,
                                       "S", c2.get("S e. %s" % D1), UTt, L2(ut, "%s e. %s" % (UTt, D3)))], "m' e. %s" % D2)
        t1 = rsp_at(p, c2, "m", "m'", XMs, lambda m: "A. h e. %s A. y' e. %s %s" % (XHs(m), XYs("h"), TB("y'")), L2(ty, TYC), ml)

        def ph(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, x: up(p, lab, x, ch3)
            hl = c3.get("h' e. %s" % XHs("m'"))
            hD = c3.st("simpld", [xtshr_b(p, c3, BJ0, L3(bjK, "%s e. KEx" % BJ0), "K", c3.get("K e. _om"), c3.get(KPS(BJ0, "K")), "m'", up(p, mD, "m' e. %s" % D2, [c2.H, c3.H]), "h'", hl,
                                           "S", c3.get("S e. %s" % D1), UTt, L3(ut, "%s e. %s" % (UTt, D3)))], "h' e. %s" % D2)
            t2 = rsp_at(p, c3, "h", "h'", XHs("m'"), lambda h: "A. y' e. %s %s" % (XYs(h), TB("y'")), up(p, t1, "A. h e. %s A. y' e. %s %s" % (XHs("m'"), XYs("h"), TB("y'")), [c2.H, c3.H]), hl)

            def pq(c4):
                ch4 = ch3 + [c4.H]
                L4 = lambda lab, x: up(p, lab, x, ch4)
                ql = c4.get("q' e. %s" % XYs("h'"))
                t3 = rsp_at(p, c4, "y'", "q'", XYs("h'"), TB, up(p, t2, "A. y' e. %s %s" % (XYs("h'"), TB("y'")), [c3.H, c4.H]), ql)
                TYPk = lambda k: "%s e. %s" % (KIG("( %s ` %s )" % (GCK, k), "q'", "T"), KIG("( 1st ` ( 2nd ` ( <. %s , %s >. KTy %s ) ) )" % (As, GCK, k), "q'", "T"))
                typ = c4.st("sylib", [t3, p.st("cbvralvw", [p.st("!cong", [], "( k' = k -> ( %s <-> %s ) )" % (TYPk("k'"), TYPk("k")))], "( %s <-> A. k e. %s %s )" % (TB("q'"), NN, TYPk("k")))],
                            "A. k e. %s %s" % (NN, TYPk("k")))
                qD = c4.st("simpld", [xtshr_b(p, c4, DMK, L4(dK, "%s e. KEx" % DMK), NYKK, L4(nyo, "%s e. _om" % NYKK), L4(kpD, KPS(DMK, NYKK)), "h'", up(p, hD, "h' e. %s" % D2, [c3.H, c4.H]), "q'", ql,
                                               "S", c4.get("S e. %s" % D1), UTt, L4(ut, "%s e. %s" % (UTt, D3)))], "q' e. %s" % D2)
                MS = {"U": UTt, "R": "q'", "G": GCK, "F": ONE, "A": As, "N": NN, "B": BKK}
                ZA = tsub(k24j.Z0, MS)
                UV = tsub("( ( U ` %s ) ` S ) = %s" % (Is, k24j.CUSg), MS)
                f = {"%s e. %s" % (UTt, D3): L4(ut, "%s e. %s" % (UTt, D3)), "q' e. %s" % D2: qD, "%s e. _V" % GCK: L4(gV, "%s e. _V" % GCK), "%s e. %s" % (ONE, FD): L4(oneD, "%s e. %s" % (ONE, FD)),
                     UV: L4(uval, UV), "%s e. KEx" % BKK: L4(bK, "%s e. KEx" % BKK), A_: L4(spA, A_), B_: L4(spB, B_), SHG: L4(shg, SHG), GKX: L4(gK, GKX), GNM: L4(gN, GNM), "A. k e. %s %s" % (NN, TYPk("k")): typ}
                sp = kasm.apply(p, c4, "kspfi", tinst(k24j.KSPF_H, MS), tsub(k24j.KSPF_C, MS), f)
                XA = k15d.XTg(As, NN, k15b.R0, "T")
                zX = c4.st("simpld", [sp], "%s e. %s" % (ZA, XA))
                veq = c4.st("simprd", [sp], "%s = ( %s ` %s )" % (VQS(BKK, "q'", UTt), ONE, ZA))
                zD = c4.st("simpld", [xtshr_b(p, c4, As, c4.get("%s e. KEx" % As), NN, c4.get("%s e. _om" % NN), c4.get(KPS(As, NN)), k15b.R0, L4(z0, "%s e. %s" % (Z0, D2)),
                                               ZA, zX, "S", c4.get("S e. %s" % D1), "T", c4.get("T e. %s" % D3))], "%s e. %s" % (ZA, D2))
                o1 = c4.st("syl", [zD, p.st("fvmpt", [p.st("!cong", [], "( h = %s -> 1o = 1o )" % ZA), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                            "( %s e. %s -> ( %s ` %s ) = 1o )" % (ZA, D2, ONE, ZA))], "( %s ` %s ) = 1o" % (ONE, ZA))
                return c4.st("eqtrd", [veq, o1], GOAL("q'"))
            return ral_intro(p, c3, "q", "q'", XYs("h'"), GOAL, pq)
        return ral_intro(p, c2, "h", "h'", XHs("m'"), lambda h: "A. q e. %s %s" % (XYs(h), GOAL("q")), ph)
    ral_intro(p, c, "m", "m'", XMs, lambda m: "A. h e. %s A. q e. %s %s" % (XHs(m), XYs("h"), GOAL("q")), pm)
    p.done()


# ------------------------------------------------------------------ khr0
NMAF = "A. k e. %s %s" % (NN, NM(DM(As, "k"), "Y"))
L9b = lambda o, k: tsub(RFbK, {"J": o, "K": k})
L9 = "A. o e. %s A. k e. ( KRp ` <. D , o >. ) %s" % (Mm, L9b("o", "k"))
assert L9 == K33B.L0X[9] and NMAF == K33B.L0X[17]
DERA = "A. j' e. %s A. w e. ( KRp ` <. D , j' >. ) %s" % (Mm, tsub(DERK, {"J": "j'", "K": "w"}))
AGUU = "A. o e. Y ( U ` o ) = ( %s ` o )" % UTt
SPKA = K30Y.SPKA
KHR0_L = ["%s KMod F" % UTt, "U e. %s" % D3, "T e. %s" % D3, "S e. %s" % D1, "D e. _V", "Y e. %s" % PM, AGUU, AGU, "%s e. KEx" % As, CL(As, "(/)"), "%s e. _om" % Pp, "%s e. _om" % Qq,
          KPS(As, NN), NM(As, "Y"), NMAF, GC, K20.UNIFd, L9, SPKA, DERA, "%s e. _om" % Is]
KHR0_H = grp(KHR0_L)
DMB = lambda o, k: DM(BD(Cs(o), Pp), k)
HR0B = lambda o, k, h: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. ) C_ 1o" % (DMB(o, k), h, UTt)
HR0h = lambda z, o, k: "A. h e. %s %s" % (XTs(BD(Cs(o), Pp), k, "S", z, UTt), HR0B(o, k, "h"))
HR0k = lambda z, o: "A. k e. ( KRp ` <. D , %s >. ) %s" % (o, HR0h(z, o, "k"))
HR0m = lambda z: "A. m e. %s %s" % (Mm, HR0k(z, "m"))
KHR0 = "A. z e. %s %s" % (XTs(As, Pp, "S", Z0, "U"), HR0m("z"))


def gen_khr0():
    p = P("khr0", "At the constant values of the type former, the domains of the recursive fields are subsets of ` 1o ` at every valuation reached through the earlier fields from parameters reached at ` U ` .")
    c = Ctx(p, KHR0_H)
    g = c.get
    toks = set(c.H.split()) | set(KHR0.split()) | set(KSPONE.split()) | set(tstr(KSPONE_H).split()) | set("abcdefghijklmnopqrstuvwxyz")
    ZV, MV, KV, HV = pick(toks, 4)
    nn = c.st("syl2anc", [g("%s e. _om" % Pp), g("%s e. _om" % Qq), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (Pp, Qq, NN))], "%s e. _om" % NN)
    pN = c.st("syl2anc", [g("%s e. _om" % Pp), g("%s e. _om" % Qq), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN))
    kpAP = kps_le_n(p, c, As, Pp, NN, None, None, pN, g(KPS(As, NN)))
    NMAP = "A. k e. %s %s" % (Pp, NM(DM(As, "k"), "Y"))
    nmP = c.st("mpd", [g(NMAF), c.st("syl", [pN, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NN, NMAF, NMAP))], "( %s -> %s )" % (NMAF, NMAP))], NMAP)
    ut = c.st("syl", [g("%s KMod F" % UTt), p.st("kmodd3", [], "( %s KMod F -> %s e. %s )" % (UTt, UTt, D3))], "%s e. %s" % (UTt, D3))
    z0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (Z0, D2))], "%s e. %s" % (Z0, D2))
    XAU, XAT = XTs(As, Pp, "S", Z0, "U"), XTs(As, Pp, "S", Z0, UTt)
    HN = ((("S e. %s" % D1, "%s e. %s" % (Z0, D2)), ("U e. %s" % D3, "%s e. %s" % (UTt, D3))), (("%s e. KEx" % As, "%s e. _om" % Pp, KPS(As, Pp)), ("Y e. %s" % PM, AGUU, NMAP)))
    xn = kasm.apply(p, c, "kxtnm", HN, "%s = %s" % (XAU, XAT), {"%s e. %s" % (Z0, D2): z0, "%s e. %s" % (UTt, D3): ut, KPS(As, Pp): kpAP, NMAP: nmP})
    VQ = lambda e, q: "( ( KI ` %s ) ` <. S , <. %s , %s >. >. )" % (e, q, UTt)

    def pz(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, x: up(p, lab, x, ch2)
        zA = c2.st("eleqtrd", [c2.get("%s e. %s" % (ZV, XAU)), L2(xn, "%s = %s" % (XAU, XAT))], "%s e. %s" % (ZV, XAT))
        zD = c2.st("simpld", [xtshr_b(p, c2, As, c2.get("%s e. KEx" % As), Pp, c2.get("%s e. _om" % Pp), L2(kpAP, KPS(As, Pp)), Z0, L2(z0, "%s e. %s" % (Z0, D2)), ZV, zA,
                                       "S", c2.get("S e. %s" % D1), UTt, L2(ut, "%s e. %s" % (UTt, D3)))], "%s e. %s" % (ZV, D2))

        def pm(c3):
            ch3 = ch2 + [c3.H]
            L3 = lambda lab, x: up(p, lab, x, ch3)
            ml = c3.get("%s e. %s" % (MV, Mm))
            gc = rsp_at(p, c3, "j'", MV, Mm, GCo, c3.get(GC), ml)
            g1 = c3.st("simpld", [gc], "( %s e. KEx /\\ %s e. _om )" % (Cs(MV), Fs(MV)))
            cK, fF = c3.st("simpld", [g1], "%s e. KEx" % Cs(MV)), c3.st("simprd", [g1], "%s e. _om" % Fs(MV))
            NPF = "( %s +o %s )" % (Pp, Fs(MV))
            G2 = "( %s e. _om /\\ %s /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (K16B.Ks(MV), KPS(Cs(MV), NPF), Qq, K16B.Bs(MV))
            kpC = c3.st("simp2d", [c3.st("simprd", [gc], G2)], KPS(Cs(MV), NPF))
            un = rsp_at(p, c3, "j", MV, Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), c3.get(K20.UNIFd), ml)
            pF = c3.st("syl2anc", [c3.get("%s e. _om" % Pp), fF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs(MV), Pp, NPF))], "%s C_ %s" % (Pp, NPF))
            kpCP = kps_le_n(p, c3, Cs(MV), Pp, NPF, None, None, pF, kpC)
            xq = kxtdm_inst(p, c3, Cs(MV), cK, As, c3.get("%s e. KEx" % As), Pp, c3.get("%s e. _om" % Pp), kpCP, L3(kpAP, KPS(As, Pp)), un, Z0, L3(z0, "%s e. %s" % (Z0, D2)),
                            s="S", sl=c3.get("S e. %s" % D1), t=UTt, tl=L3(ut, "%s e. %s" % (UTt, D3)))
            zC = c3.st("eleqtrrd", [up(p, zA, "%s e. %s" % (ZV, XAT), [c2.H, c3.H]), xq], "%s e. %s" % (ZV, XTs(Cs(MV), Pp, "S", Z0, UTt)))
            bjK = c3.st("syl3anc", [cK, c3.get("%s e. _om" % Pp), kpCP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs(MV), Pp, KPS(Cs(MV), Pp), BD(Cs(MV), Pp)))],
                        "%s e. KEx" % BD(Cs(MV), Pp))
            RP = "( KRp ` <. D , %s >. )" % MV

            def pk(c4):
                ch4 = ch3 + [c4.H]
                L4 = lambda lab, x: up(p, lab, x, ch4)
                L34 = lambda lab, x: up(p, lab, x, [c3.H, c4.H])
                kR = c4.get("%s e. %s" % (KV, RP))
                rps = c4.st("syl2anc", [c4.get("D e. _V"), c4.st("a1i", [p.st("vex", [], "%s e. _V" % MV)], "%s e. _V" % MV),
                                        p.st("krpss", [], "( ( D e. _V /\\ %s e. _V ) -> %s C_ %s )" % (MV, RP, Fs(MV)))], "%s C_ %s" % (RP, Fs(MV)))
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
                rf = rsp_at(p, c4, "k", KV, RP, lambda k: L9b(MV, k), rsp_at(p, c4, "o", MV, Mm, lambda o: "A. k e. ( KRp ` <. D , %s >. ) %s" % (o, L9b(o, "k")), c4.get(L9), mR), kR)
                SPKj = lambda j: tinst(K28D.SPKp, {"J": j})
                spk = rsp_at(p, c4, "k", KV, RP, lambda k: tsub(k24n.SPKb(k), {"J": MV}), rsp_at(p, c4, "j'", MV, Mm, SPKj, c4.get(SPKA), mR), kR)
                DRo = lambda o: "A. w e. ( KRp ` <. D , %s >. ) %s" % (o, tsub(DERK, {"J": o, "K": "w"}))
                der = rsp_at(p, c4, "w", KV, RP, lambda w: tsub(DERK, {"J": MV, "K": w}), rsp_at(p, c4, "j'", MV, Mm, DRo, c4.get(DERA), mR), kR)
                MP = {"J": MV, "K": KV}
                assert tsub(TJ, MP) == Cs(MV) and tsub(BJ0, MP) == BD(Cs(MV), Pp) and tsub(RFbK, MP) == L9b(MV, KV)
                f = {"%s e. KEx" % Cs(MV): L34(cK, "%s e. KEx" % Cs(MV)), KPS(Cs(MV), Pp): L34(kpCP, KPS(Cs(MV), Pp)), "%s e. _om" % KV: ko, KPS(BD(Cs(MV), Pp), KV): kpBk,
                     L9b(MV, KV): rf, tsub(SPKK, MP): spk, tsub(DERK, MP): der, "%s e. _om" % NN: L4(nn, "%s e. _om" % NN)}
                so = kasm.apply(p, c4, "kspone", tinst(KSPONE_H, MP), tsub(KSPONE, MP), f)
                DK, NY, BK_ = tsub(DMK, MP), tsub(NYKK, MP), tsub(BKK, MP)
                assert DK == DMB(MV, KV)
                XYh = lambda h: XTs(DK, NY, "S", h, UTt)
                XHh = lambda m: XTs(BD(Cs(MV), Pp), KV, "S", m, UTt)
                ONEB = lambda h: "A. q e. %s %s = 1o" % (XYh(h), VQ(BK_, "q"))
                s1 = rsp_at(p, c4, "m", ZV, XTs(Cs(MV), Pp, "S", Z0, UTt), lambda m: "A. h e. %s %s" % (XHh(m), ONEB("h")), so, L34(zC, "%s e. %s" % (ZV, XTs(Cs(MV), Pp, "S", Z0, UTt))))
                dK = c4.st("simp1d", [rf], "%s e. KEx" % DK)
                nyo = c4.st("simp2d", [rf], "%s e. _om" % NY)
                kpj = c4.st("simp3d", [rf], "A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o" % (NY, DK))
                kpD = c4.st("sylib", [kpj, p.st("cbvralvw", [p.st("!cong", [], "( j = k -> ( ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o ) )" % (DK, DK))],
                                                            "( A. j e. %s ( 1st ` ( ( KBd ` %s ) ` j ) ) = 5o <-> %s )" % (NY, DK, KPS(DK, NY)))], KPS(DK, NY))
                BQ2 = lambda e, r: "( ( %s /\\ A. q e. %s %s e. 2o ) -> %s e. 2o )" % (KPS(e, NY), XTs(e, NY, "S", r, UTt), VQ("( ( KBd ` %s ) ` %s )" % (e, NY), "q"), VQ(e, r))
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
                    A1 = VQ(BK_, "q")
                    imp = p.st("mpbiri", [p.st("1oel2o", [], "1o e. 2o"), p.st("eleq1", [], "( %s = 1o -> ( %s e. 2o <-> 1o e. 2o ) )" % (A1, A1))], "( %s = 1o -> %s e. 2o )" % (A1, A1))
                    s3 = c5.st("syl", [s2, p.st("ralimi", [imp], "( %s -> A. q e. %s %s e. 2o )" % (ONEB(HV), XYh(HV), A1))], "A. q e. %s %s e. 2o" % (XYh(HV), A1))
                    k2 = c5.st("sylc", [c5.st("jca", [L45(dK, "%s e. KEx" % DK), hD], "( %s e. KEx /\\ %s e. %s )" % (DK, HV, D2)), L45(kip1, "A. e e. KEx A. r e. %s %s" % (D2, BQ2("e", "r"))),
                                        p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (DK, BQ2("e", "r"), BQ2(DK, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (HV, BQ2(DK, "r"), BQ2(DK, HV)))],
                                             "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (DK, HV, D2, D2, BQ2("e", "r"), BQ2(DK, HV)))], BQ2(DK, HV))
                    v2 = c5.st("mpd", [c5.st("jca", [L45(kpD, KPS(DK, NY)), s3], "( %s /\\ A. q e. %s %s e. 2o )" % (KPS(DK, NY), XYh(HV), A1)), k2], "%s e. 2o" % VQ(DK, HV))
                    return c5.st("sylib", [v2, p.st("el2oss1o", [], "( %s e. 2o <-> %s C_ 1o )" % (VQ(DK, HV), VQ(DK, HV)))], HR0B(MV, KV, HV))
                return ral_intro(p, c4, "h", HV, XHh(ZV), lambda h: HR0B(MV, KV, h), ph)
            return ral_intro(p, c3, "k", KV, RP, lambda k: HR0h(ZV, MV, k), pk)
        return ral_intro(p, c2, "m", MV, Mm, lambda m: HR0k(ZV, m), pm)
    ral_intro(p, c, "z", ZV, XAU, HR0m, pz)
    p.done()


if __name__ == "__main__":
    gen_kprft()
    gen_kzrxk()
    gen_kgnm()
    gen_ksrcp()
    gen_ksrc()
    gen_kspone()
    gen_khr0()
    open("k35e.msrc", "w").write("\n".join(kh.L) + "\n")
