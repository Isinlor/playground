#!/usr/bin/env python3
"""Step 4d (k87, ninth part): the arguments of the nested occurrences have
their types at Step 4c's model ( knarg ): an auxiliary former's argument
` ( R" ` t ) ` , typed by a derivable judgment in Step 4c's extension of ` E `
by the auxiliary block (where the original formers are declared) against the
recorded former's parameter domain instantiated at the occurrence's levels,
has a value in that domain at every level valuation, since Step 4c's model
is a model of that extension ( ` kderxt ` ); with the recorded block's one
parameter, ` R0 ` extended by it is a valuation reached through the
parameter ( ` kxtsnoc ` , ` kiinsl ` ).  Writes k87i.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, tsub
from k13b import D1, D2, D3, KPS, up, rw
from k13c import ral_intro, rsp_at
from k14b import bd_pi, SNOC_H, SNOC
from k15b import R0, dpr
from k16a import INSL, DM, UL
from k16c import XTl
from k21a import KDERXT_H, KDERXT, JD
from k21b import KIv
from k48a import EXTM
from k41h import NF, Os
from k44m import grp
from k81c import SGN
import kn4c
import k50a
import k50c
from kn4c import split_q
del kh.L[:]

DE = "dom ( 1st ` E )"
MMa = "dom ( 2nd ` ( 2nd ` D ) )"
WB = lambda t: "( W\" ` %s )" % t
Ad = lambda t: dpr(WB(t))["A"]
Pd = lambda t: dpr(WB(t))["P"]
Qd = lambda t: dpr(WB(t))["Q"]
RT = lambda t: "( R\" ` %s )" % t
VT = lambda t: "( V\" ` %s )" % t
SGt = lambda t, s: "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` %s ) )" % (VT(t), s)
DM0 = lambda t: DM(Ad(t), "(/)")
AD = lambda t: INSL(DM0(t), VT(t))
JDt = lambda t: tinst(JD, {"E": AD(t), "N": "(/)", "X": RT(t), "A": AD(t)})
GUe = lambda X: "A. e e. %s ( -. e e. N -> %s )" % (NF, X("e"))
GUt = lambda X: "A. t1 e. %s ( -. t1 e. N -> %s )" % (NF, X("t1"))
RKX = GUe(lambda t: "%s e. KEx" % RT(t))
VUL = GUe(lambda t: "%s e. %s" % (VT(t), UL))
QD0 = GUe(lambda t: "%s = (/)" % Qd(t))
AKX = GUe(lambda t: "%s e. KEx" % Ad(t))
KPSA = GUe(lambda t: KPS(Ad(t), "( %s +o %s )" % (Pd(t), Qd(t))))
ARGJ = GUt(lambda t: "%s e. ( KDer ` %s )" % (JDt(t), EXTM))
PD1 = GUt(lambda t: "%s = 1o" % Pd(t))
AGD = "A. o e. %s ( T ` o ) = ( U ` o )" % DE
OSb = lambda j: "%s e. %s" % (Os(j), NF)
OSN = "A. o e. %s %s" % (MMa, OSb("o"))
for _x in (RKX, VUL, QD0, AKX, KPSA, OSN):
    assert _x in kn4c.UF, _x[:150]
BA = lambda s, t: "( -. %s e. N -> ( %s KCons %s ) e. %s )" % (t, R0, KIv(RT(t), s, R0, "U"), XTl(Ad(t), Pd(t), R0, SGt(t, s), "U"))
S21 = "A. s0 e. %s A. t1 e. %s %s" % (D1, NF, BA("s0", "t1"))
SG0 = tsub(SGN, {"s": "s0"})
S10 = "A. s0 e. %s A. t1 e. %s %s" % (D1, NF, BA(SG0, "t1"))
S20 = "A. s0 e. %s A. j1 e. %s %s" % (D1, MMa, BA("s0", Os("j1")))
S6 = "A. s0 e. %s A. j1 e. %s %s" % (D1, MMa, BA(SG0, Os("j1")))
UMX = "U KMod %s" % EXTM
KNARG_H = grp([UMX, "U e. %s" % D3, ARGJ, PD1, RKX, VUL, QD0, AKX, KPSA, OSN])
KNARG_C = tstr(grp([S21, S10, S20, S6]))


def sgn_in(p, cc, z):
    """( cc.H -> SGN ( z ) e. D1 ) from z e. D1 in cc"""
    USp = "if ( ( 2nd ` ( 1st ` ( 2nd ` D ) ) ) = (/) , ( i' e. _om |-> <. 4o , i' >. ) , ( i' e. _om |-> <. 4o , suc i' >. ) )"
    KLO = "( ( KLv ` _om ) ^m _om )"
    SB = lambda n: "( ( KEv ` ( %s ` %s ) ) ` %s )" % (USp, n, z)
    SGz = tsub(SGN, {"s": z})
    assert SGz == "( n1 e. _om |-> %s )" % SB("n1")
    us = cc.st("a1i", [p.st("kmexus", [], "%s e. %s" % (USp, KLO))], "%s e. %s" % (USp, KLO))
    SGj = "( j e. _om |-> %s )" % SB("j")
    sgj = cc.st("syl2anc", [cc.get("%s e. %s" % (z, D1)), us, p.st("kusucl", [], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (z, D1, USp, KLO, SGj, D1))], "%s e. %s" % (SGj, D1))
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = n1 -> %s = %s )" % (SB("j"), SB("n1")))], "%s = %s" % (SGj, SGz))
    return cc.st("eqeltrrd", [cc.st("a1i", [ej], "%s = %s" % (SGj, SGz)), sgj], "%s e. %s" % (SGz, D1))


def gen_knarg():
    p = P("knarg", "v1: the argument of each nested occurrence has, at Step 4c's model and every level valuation, a value that extends ` R0 ` to a valuation of the recorded former's parameter at the occurrence's levels.")
    c = Ctx(p, KNARG_H)
    used = set(c.H.split()) | set(KNARG_C.split())
    TV, JV = [v for v in ("k1", "v1", "p1", "q1") if v not in used][:2]
    assert "s" not in used
    um = c.get(UMX)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    e0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")

    def at_t(cc, gl, tN, Q, t):
        v, d, body = split_q(Q)
        g, X = kn4c.split_bin(body, "->")
        bf = lambda u: "( -. %s e. N -> %s )" % (u, tsub(X, {v: u}))
        r = rsp_at(p, cc, v, t, NF, bf, cc.get(Q), tN)
        return cc.st("mpd", [gl, r], tsub(X, {v: t}))

    def ps(c2):
        sD = c2.get("s e. %s" % D1)

        def pt(c3):
            tN = c3.get("%s e. %s" % (TV, NF))
            G = "-. %s e. N" % TV
            c4 = Ctx(p, (c3.t, G))
            ch4 = [c.H, c2.H, c3.H, c4.H]
            L4 = lambda lab, x: up(p, lab, x, ch4)
            gl, tN4, sD4 = c4.get(G), up(p, tN, "%s e. %s" % (TV, NF), [c3.H, c4.H]), up(p, sD, "s e. %s" % D1, [c2.H, c3.H, c4.H])
            rk = at_t(c4, gl, tN4, RKX, TV)
            vu = at_t(c4, gl, tN4, VUL, TV)
            q0 = at_t(c4, gl, tN4, QD0, TV)
            ak = at_t(c4, gl, tN4, AKX, TV)
            kpa = at_t(c4, gl, tN4, KPSA, TV)
            aj = at_t(c4, gl, tN4, ARGJ, TV)
            p1 = at_t(c4, gl, tN4, PD1, TV)
            # KPS ( A , suc (/) )
            NPQ = "( %s +o %s )" % (Pd(TV), Qd(TV))
            k1, s1 = rw(p, c4, kpa, KPS(Ad(TV), NPQ), p1, Pd(TV), "1o")
            k2, s2 = rw(p, c4, k1, s1, q0, Qd(TV), "(/)")
            oe = p.st("eqtri", [p.st("ax-mp", [p.st("1on", [], "1o e. On"), p.st("oa0", [], "( 1o e. On -> ( 1o +o (/) ) = 1o )")], "( 1o +o (/) ) = 1o"), p.st("df-1o", [], "1o = suc (/)")], "( 1o +o (/) ) = suc (/)")
            k3, s3 = rw(p, c4, k2, s2, c4.st("a1i", [oe], "( 1o +o (/) ) = suc (/)"), "( 1o +o (/) )", "suc (/)")
            assert s3 == KPS(Ad(TV), "suc (/)")
            bp = bd_pi(p, c4, Ad(TV), ak, "(/)", L4(e0, "(/) e. _om"), k3)
            dmK = bp["aK"]
            assert bp["A"] == DM0(TV)
            adK = c4.st("syl2anc", [dmK, vu, p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (DM0(TV), VT(TV), UL, AD(TV)))], "%s e. KEx" % AD(TV))
            # the judgment at Step 4c's model
            mk = {"F": EXTM, "T": "U", "E": AD(TV), "N": "(/)", "X": RT(TV), "A": AD(TV), "S": "s", "R": R0}
            kp0 = c4.st("a1i", [p.st("ral0", [], KPS(AD(TV), "(/)"))], KPS(AD(TV), "(/)"))
            f = {UMX: L4(um, UMX), "%s e. KEx" % AD(TV): adK, "(/) e. _om": L4(e0, "(/) e. _om"), KPS(AD(TV), "(/)"): kp0,
                 "%s e. _V" % RT(TV): c4.st("elexd", [rk], "%s e. _V" % RT(TV)), "%s e. _V" % AD(TV): c4.st("elexd", [adK], "%s e. _V" % AD(TV)),
                 "%s e. ( KDer ` %s )" % (JDt(TV), EXTM): aj, "s e. %s" % D1: sD4, "%s e. %s" % (R0, D2): L4(r0, "%s e. %s" % (R0, D2))}
            kd = kasm.apply(p, c4, "kderxt", tinst(KDERXT_H, mk), tinst(KDERXT, mk), f)
            uD = c4.get("U e. %s" % D3)
            srt = c4.st("3jca", [sD4, L4(r0, "%s e. %s" % (R0, D2)), uD], "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3))
            x0 = c4.st("syl2anc", [srt, adK, p.st("kxt0r", [], "( ( ( s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx ) -> %s = { %s } )" % (D1, R0, D2, D3, AD(TV), XTl(AD(TV), "(/)", R0, "s", "U"), R0))],
                       "%s = { %s }" % (XTl(AD(TV), "(/)", R0, "s", "U"), R0))
            r0v = p.st("elexi", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. _V" % R0)
            rin = c4.st("eleqtrrd", [c4.st("a1i", [p.st("snid", [r0v], "%s e. { %s }" % (R0, R0))], "%s e. { %s }" % (R0, R0)), x0], "%s e. %s" % (R0, XTl(AD(TV), "(/)", R0, "s", "U")))
            V_ = KIv(RT(TV), "s", R0, "U")
            vin = rsp_at(p, c4, "q", R0, XTl(AD(TV), "(/)", R0, "s", "U"), lambda q: "%s e. %s" % (KIv(RT(TV), "s", q, "U"), KIv(AD(TV), "s", q, "U")), kd, rin)
            SG = SGt(TV, "s")
            ki = c4.st("syl3anc", [dmK, vu, srt, p.st("kiinsl", [], "( ( %s e. KEx /\\ %s e. %s /\\ ( s e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s = %s )" % (
                DM0(TV), VT(TV), UL, D1, R0, D2, D3, KIv(AD(TV), "s", R0, "U"), KIv(DM0(TV), SG, R0, "U")))], "%s = %s" % (KIv(AD(TV), "s", R0, "U"), KIv(DM0(TV), SG, R0, "U")))
            vin2 = c4.st("eleqtrd", [vin, ki], "%s e. %s" % (V_, KIv(DM0(TV), SG, R0, "U")))
            vlw = c4.st("syl2anc", [rk, srt, p.st("kilw", [], "( ( %s e. KEx /\\ ( s e. %s /\\ %s e. %s /\\ U e. %s ) ) -> %s e. LW )" % (RT(TV), D1, R0, D2, D3, V_))], "%s e. LW" % V_)
            DMg = lambda g: "( %s i^i LW )" % KIv(DM0(TV), SG, g, "U")
            vD = c4.st("elind", [vin2, vlw], "%s e. %s" % (V_, DMg(R0)))
            # R0 KCons v reached through the parameter
            sgd = c4.st("syl2anc", [sD4, vu, p.st("kusucl", [], "( ( s e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, VT(TV), UL, SG, D1))], "%s e. %s" % (SG, D1))
            mS = {"S": SG, "R": R0, "T": "U", "E": Ad(TV), "K": "(/)"}
            HS = tinst(SNOC_H, mS)
            XS = XTl(Ad(TV), "suc (/)", R0, SG, "U")
            IU = tinst(SNOC("E", "K", "R"), mS)
            sn = kasm.apply(p, c4, "kxtsnoc", HS, "%s = %s" % (XS, IU), {"%s e. %s" % (SG, D1): sgd, "%s e. %s" % (R0, D2): L4(r0, "%s e. %s" % (R0, D2)), "(/) e. _om": L4(e0, "(/) e. _om"), KPS(Ad(TV), "suc (/)"): k3, "%s e. KEx" % Ad(TV): ak})
            X0 = XTl(Ad(TV), "(/)", R0, SG, "U")
            assert IU == "U_ g e. %s U_ y e. %s { ( g KCons y ) }" % (X0, DMg("g")), IU[:300]
            KC = "( %s KCons %s )" % (R0, V_)
            ov = p.st("ovex", [], "%s e. _V" % KC)
            m1 = c4.st("a1i", [p.st("snid", [ov], "%s e. { %s }" % (KC, KC))], "%s e. { %s }" % (KC, KC))
            INy = lambda g: "U_ y e. %s { ( %s KCons y ) }" % (DMg(g), g)
            EY = "E. y e. %s %s e. { ( %s KCons y ) }" % (DMg(R0), KC, R0)
            rv = p.st("rspcev", [p.st("!cong", [], "( y = %s -> ( %s e. { ( %s KCons y ) } <-> %s e. { %s } ) )" % (V_, KC, R0, KC, KC))],
                      "( ( %s e. %s /\\ %s e. { %s } ) -> %s )" % (V_, DMg(R0), KC, KC, EY))
            m2 = c4.st("syl2anc", [vD, m1, rv], EY)
            m3 = c4.st("sylibr", [m2, p.st("eliun", [], "( %s e. %s <-> %s )" % (KC, INy(R0), EY))], "%s e. %s" % (KC, INy(R0)))
            srt2 = c4.st("3jca", [sgd, L4(r0, "%s e. %s" % (R0, D2)), uD], "( %s e. %s /\\ %s e. %s /\\ U e. %s )" % (SG, D1, R0, D2, D3))
            x0b = c4.st("syl2anc", [srt2, ak, p.st("kxt0r", [], "( ( ( %s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx ) -> %s = { %s } )" % (SG, D1, R0, D2, D3, Ad(TV), X0, R0))], "%s = { %s }" % (X0, R0))
            rin2 = c4.st("eleqtrrd", [c4.st("a1i", [p.st("snid", [r0v], "%s e. { %s }" % (R0, R0))], "%s e. { %s }" % (R0, R0)), x0b], "%s e. %s" % (R0, X0))
            EG = "E. g e. %s %s e. %s" % (X0, KC, INy("g"))
            rg = p.st("rspcev", [p.st("!cong", [], "( g = %s -> ( %s e. %s <-> %s e. %s ) )" % (R0, KC, INy("g"), KC, INy(R0)))],
                      "( ( %s e. %s /\\ %s e. %s ) -> %s )" % (R0, X0, KC, INy(R0), EG))
            m5 = c4.st("syl2anc", [rin2, m3, rg], EG)
            m6 = c4.st("sylibr", [m5, p.st("eliun", [], "( %s e. %s <-> %s )" % (KC, IU, EG))], "%s e. %s" % (KC, IU))
            m7 = c4.st("eleqtrrd", [m6, sn], "%s e. %s" % (KC, XS))
            pe = c4.st("eqtrdi", [p1, p.st("df-1o", [], "1o = suc (/)")], "%s = suc (/)" % Pd(TV))
            se = c4.st("eqcomd", [pe], "suc (/) = %s" % Pd(TV))
            m9, s9 = rw(p, c4, m7, "%s e. %s" % (KC, XS), se, "suc (/)", Pd(TV))
            assert "( -. %s e. N -> %s )" % (TV, s9) == BA("s", TV), s9[:300]
            return p.st("ex", [m9], "( %s -> %s )" % (c3.H, BA("s", TV)))
        return ral_intro(p, c2, "t1", TV, NF, lambda t: BA("s", t), pt)
    BT = lambda z: "A. t1 e. %s %s" % (NF, BA(z, "t1"))
    s21 = ral_intro(p, c, "s0", "s", D1, BT, ps)
    SGz = lambda z: tsub(SGN, {"s": z})

    def p10(c2):
        return rsp_at(p, c2, "s0", SGz("s"), D1, BT, up(p, s21, S21, [c.H, c2.H]), sgn_in(p, c2, "s"))
    s10 = ral_intro(p, c, "s0", "s", D1, lambda z: BT(SGz(z)), p10)

    def pj(src, SRC, lev):
        def ps2(c2):
            def pj2(c3):
                ch = [c.H, c2.H, c3.H]
                sD = up(p, c2.get("s e. %s" % D1), "s e. %s" % D1, [c2.H, c3.H])
                r1 = rsp_at(p, c3, "s0", "s", D1, lambda z: BT(lev(z)), up(p, src, SRC, ch), sD)
                oN = rsp_at(p, c3, "o", JV, MMa, OSb, c3.get(OSN), c3.get("%s e. %s" % (JV, MMa)))
                return rsp_at(p, c3, "t1", Os(JV), NF, lambda t: BA(lev("s"), t), r1, oN)
            return ral_intro(p, c2, "j1", JV, MMa, lambda j: BA(lev("s"), Os(j)), pj2)
        return ral_intro(p, c, "s0", "s", D1, lambda z: "A. j1 e. %s %s" % (MMa, BA(lev(z), Os("j1"))), ps2)
    s20 = pj(s21, S21, lambda z: z)
    s6 = pj(s10, S10, SGz)
    kasm.build(p, c, grp([S21, S10, S20, S6]), {S21: s21, S10: s10, S20: s20, S6: s6})
    p.done()


# ------------------------------------------------------------------ knhr0
UTt = k50c.UTt
MH = {"F": k50a.EIM, "Y": DE}
AGU_ = tinst(k50c.AGU, MH)
AGUU_ = tinst(k50c.AGUU, MH)
P0 = "( 1st ` ( 1st ` ( 2nd ` D ) ) ) = (/)"
assert P0 in kn4c.UF
_HR0 = kasm.leaves(k50c.KMHR0_H)
HR_E = [l for l in _HR0 if "E" in l.split()]
HR_EQ = ["A. e e. %s %s" % (NF, tinst(l, dict(MH, E="e"))) for l in HR_E]
HR_O = [tinst(l, MH) for l in _HR0 if l not in HR_E and tinst(l, MH) not in ("S e. %s" % D1, AGUU_)]
KNHR0_H = grp(HR_O + HR_EQ + [AGD, OSN, P0])
_q = tsub(tinst(k50c.KMHR0, MH), {"S": "s0"})
_v, _d, _b = split_q(_q)
assert _v == "z"
_v2, _d2, HRB = split_q(tsub(_b, {"z": R0}))
assert _v2 == "m"
S19 = "A. s0 e. %s A. j1 e. %s %s" % (D1, MMa, tsub(HRB, {"m": "j1"}))
S13 = "A. s0 e. %s A. j1 e. %s %s" % (D1, MMa, tsub(tsub(HRB, {"m": "j1"}), {"s0": SG0}))
KNHR0_C = tstr(grp([S19, S13]))


def gen_knhr0():
    p = P("knhr0", "v1: at the formers' values of ` KMut ` , the domains of the recursive fields of the auxiliary block are subsets of ` 1o ` at every level valuation and at the auxiliary block's level valuations ( ` kmhr0 ` ).")
    c = Ctx(p, KNHR0_H)
    used = set(c.H.split()) | set(KNHR0_C.split())
    JV, OV = [v for v in ("k1", "v1", "p1", "q1") if v not in used][:2]
    assert "s" not in used

    def po(c2):
        ol = c2.get("%s e. %s" % (OV, DE))
        a1 = rsp_at(p, c2, "o", OV, DE, lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), c2.get(AGD), ol)
        a2 = rsp_at(p, c2, "o", OV, DE, lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UTt, o), c2.get(AGU_), ol)
        return c2.st("eqtr3d", [a1, a2], "( U ` %s ) = ( %s ` %s )" % (OV, UTt, OV))
    aguu = ral_intro(p, c, "o", OV, DE, lambda o: "( U ` %s ) = ( %s ` %s )" % (o, UTt, o), po)
    assert AGUU_ == "A. o e. %s ( U ` o ) = ( %s ` o )" % (DE, UTt)
    p0 = c.get(P0)
    r0v = p.st("elexi", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. _V" % R0)

    def level(lev, levD):
        """( c.H -> A. s0 e. D1 A. j1 e. Mm HRB ( lev ( s0 ) , j1 ) ) ; levD ( cc ) : ( cc.H -> lev ( s ) e. D1 )"""
        BJ = lambda z, j: tsub(tsub(HRB, {"m": j}), {"s0": lev(z)})

        def ps(c2):
            lD = levD(c2)

            def pj(c3):
                ch = [c.H, c2.H, c3.H]
                jM = c3.get("%s e. %s" % (JV, MMa))
                oN = rsp_at(p, c3, "o", JV, MMa, OSb, c3.get(OSN), jM)
                OJ = Os(JV)
                f = {}
                for l, q in zip(HR_E, HR_EQ):
                    v, d, b = split_q(q)
                    assert tsub(b, {"e": OJ}) == tinst(l, dict(MH, E=OJ))
                    f[tinst(l, dict(MH, E=OJ))] = rsp_at(p, c3, "e", OJ, NF, lambda u, b=b: tsub(b, {"e": u}), c3.get(q), oN)
                f["%s e. %s" % (lev("s"), D1)] = up(p, lD, "%s e. %s" % (lev("s"), D1), [c2.H, c3.H])
                f[AGUU_] = up(p, aguu, AGUU_, ch)
                mh = dict(MH, S=lev("s"), E=OJ)
                KC = tinst(k50c.KMHR0, mh)
                kh_ = kasm.apply(p, c3, "kmhr0", tinst(k50c.KMHR0_H, mh), KC, f)
                v, XP, bz = split_q(KC)
                X0 = XTl(tinst(k50c.AE, mh), "(/)", R0, lev("s"), "U")
                assert XP == XTl(tinst(k50c.AE, mh), tinst(k50c.Pp, mh), R0, lev("s"), "U")
                AK = tinst("%s e. KEx" % k50c.AE, mh)
                srt = c3.st("3jca", [f["%s e. %s" % (lev("s"), D1)], c3.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), c3.get("U e. %s" % D3)],
                            "( %s e. %s /\\ %s e. %s /\\ U e. %s )" % (lev("s"), D1, R0, D2, D3))
                x0 = c3.st("syl2anc", [srt, f[AK], p.st("kxt0r", [], "( ( ( %s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s ) -> %s = { %s } )" % (lev("s"), D1, R0, D2, D3, AK, X0, R0))], "%s = { %s }" % (X0, R0))
                rin0 = c3.st("eleqtrrd", [c3.st("a1i", [p.st("snid", [r0v], "%s e. { %s }" % (R0, R0))], "%s e. { %s }" % (R0, R0)), x0], "%s e. %s" % (R0, X0))
                eqP = c3.st("syl", [up(p, p0, P0, ch), p.st("!cong", [], "( %s -> %s = %s )" % (P0, XP, X0))], "%s = %s" % (XP, X0))
                rin = c3.st("eleqtrrd", [rin0, eqP], "%s e. %s" % (R0, XP))
                hz = rsp_at(p, c3, "z", R0, XP, lambda z: tsub(bz, {"z": z}), kh_, rin)
                v2, d2, bm = split_q(tsub(bz, {"z": R0}))
                hm = rsp_at(p, c3, "m", JV, MMa, lambda m: tsub(bm, {"m": m}), hz, jM)
                assert tsub(bm, {"m": JV}) == BJ("s", JV), (tsub(bm, {"m": JV})[:300], BJ("s", JV)[:300])
                return hm
            return ral_intro(p, c2, "j1", JV, MMa, lambda j: BJ("s", j), pj)
        return ral_intro(p, c, "s0", "s", D1, lambda z: "A. j1 e. %s %s" % (MMa, BJ(z, "j1")), ps)
    s19 = level(lambda z: z, lambda cc: cc.get("s e. %s" % D1))
    s13 = level(lambda z: tsub(SGN, {"s": z}), lambda cc: sgn_in(p, cc, "s"))
    kasm.build(p, c, grp([S19, S13]), {S19: s19, S13: s13})
    p.done()


if __name__ == "__main__":
    gen_knarg()
    gen_knhr0()
    open("k87i.msrc", "w").write("\n".join(kh.L) + "\n")
