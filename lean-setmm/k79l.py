#!/usr/bin/env python3
"""Step 4d (k79, twelfth part): kihty, a recursor constant ` R ` of former
` E ` applied as in a rule (k44e's ` APPt ` with major premise ` O ` ) takes
at the auxiliary model ` U ` a value in the motive of ` E ` (read off ` W `
after the fields and the minor premises) applied to the major premise's
value, when the auxiliary recursor's value is typed and the argument
valuation is reached ( ` kappsp ` , ` kawty ` , the recursor type's body
` KBd ` at ` NS ` , ` kiat ` , ` kibt ` ).  The typing of the induction
hypotheses at ` U ` .  Writes k79l.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst, leaves
from karith import Arith
from k13b import KPS, up, rw, eq_sub
from k13c import AW, rsp_at, ral_intro
from k16a import SPA
from k16d import elnn_l, fvmpt_at
from k24a import KXT
from k63a import D1, D2, D3
from k72a import NFM, NS
from k41h import NF, Mm, Pp, Fs
from k41e import Qq
from k41f import NRm as NR
from k44e import APPt, SPM
from k74a import KRECTY_H, B0
from k77a import KAPPSP_H, KAPPSP_C
from k78e import KAWTY_H, KAWTY_C
from k78g import ZVg, PFg
del kh.L[:]

fJ = Fs("J")
om = lambda x: "%s e. _om" % x
KIw = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
RT = "( D KMrt E )"
GU = "( ( U ` R ) ` s )"
PO = KIw("O", "W", "U")
ZW = ZVg("W", PO)
GW = PFg("W")
KRl = leaves(KRECTY_H)
Z1 = KRl[9]
BDNS = KRl[13]
assert Z1.startswith("( %s e. KEx /\\ " % RT)
KSE = "( KSb ` <. %s , suc E >. )" % NF
N1 = "( ( 1o +o %s ) +o %s )" % (Mm, KSE)
BODN = "<. 3o , <. <. (/) , %s >. , <. (/) , (/) >. >. >." % N1
assert BDNS == "( ( KBd ` %s ) ` %s ) = %s" % (RT, NS, BODN)
GT = "%s e. %s" % (GU, KIw(RT, B0, "U"))
XTU = KXT(RT, NS, "s", B0, "U")
APPI = tinst(APPt, {"M": "O", "K": fJ})
KIHTY_H = ((("s e. %s" % D1, "U e. %s" % D3, "W e. %s" % D2), (om(NF), om(Mm), om(fJ)), ("E e. dom ( 1st ` D )", "R e. _om", om(Pp))),
           (("%s = (/)" % Pp, "%s = (/)" % Qq, "C e. KEx"), ("O e. KEx", GT, Z1), (BDNS, "%s e. %s" % (ZW, XTU))))
MOT = "( W ` ( %s +o ( %s +o %s ) ) )" % (fJ, Mm, KSE)
KIHTY_C = "%s e. ( %s \" { %s } )" % (KIw(APPI, "W", "U"), MOT, PO)


def gen_kihty():
    p = P("kihty", "A recursor constant applied as in a rule takes at the auxiliary model a value in the motive applied to the major premise.")
    c = Ctx(p, KIHTY_H)
    g = c.get
    sS, uD, wD, nfO, mmO, fO = g("s e. %s" % D1), g("U e. %s" % D3), g("W e. %s" % D2), g(om(NF)), g(om(Mm)), g(om(fJ))
    eD, rO, pO, p0, q0, cK, oK = g("E e. dom ( 1st ` D )"), g("R e. _om"), g(om(Pp)), g("%s = (/)" % Pp), g("%s = (/)" % Qq), g("C e. KEx"), g("O e. KEx")
    eO = c.st("syl2anc", [eD, nfO, p.st("elnn", [], "( ( E e. dom ( 1st ` D ) /\\ dom ( 1st ` D ) e. _om ) -> E e. _om )")], "E e. _om")
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    qO = c.st("eqeltrd", [q0, z0], om(Qq))
    A = Arith(p, c, {Pp: pO, Qq: qO, Mm: mmO, NF: nfO})
    spm = A.mem(SPM)
    SPA0 = "A. o e. (/) ( 1st ` ( C KSp o ) ) = 3o"
    spa, _ = rw(p, c, c.st("a1i", [p.st("ral0", [], SPA0)], SPA0), SPA0, c.st("eqcomd", [q0], "(/) = %s" % Qq), "(/)", Qq)
    # kappsp at W and U
    gwD = c.st("syl2anc", [wD, fO, p.st("kshncl", [], "( ( W e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, fJ, GW, D2))], "%s e. %s" % (GW, D2))
    V3 = "( s e. %s /\\ W e. %s /\\ U e. %s )" % (D1, D2, D3)
    poL = c.st("syl2anc", [oK, c.st("3jca", [sS, wD, uD], V3), p.st("kilw", [], "( ( O e. KEx /\\ %s ) -> %s e. LW )" % (V3, PO))], "%s e. LW" % PO)
    zD = c.st("syl2anc", [gwD, poL, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (GW, D2, PO, ZW, D2))], "%s e. %s" % (ZW, D2))
    gV, poV = c.st("elexd", [gwD], "%s e. _V" % GW), c.st("elexd", [poL], "%s e. _V" % PO)
    zz = c.st("syl2anc", [gV, poV, p.st("kconsv0", [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s ` (/) ) = %s )" % (GW, PO, ZW, PO))], "( %s ` (/) ) = %s" % (ZW, PO))
    ZSHb = lambda v: "( %s ` ( suc %s +o %s ) ) = ( W ` ( %s +o %s ) )" % (ZW, Qq, v, fJ, v)

    def pzs(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        vl = c2.get("a e. %s" % SPM)
        vO = elnn_l(p, c2, "a", vl, SPM, L(spm, om(SPM)))
        q1 = c2.st("suceqd", [L(q0, "%s = (/)" % Qq)], "suc %s = suc (/)" % Qq)
        a1 = c2.st("oveq1d", [q1], "( suc %s +o a ) = ( suc (/) +o a )" % Qq)
        a2 = Arith(p, c2, {"a": vO}).eq("( suc (/) +o a )", "suc a")
        e1 = c2.st("fveq2d", [c2.st("eqtrd", [a1, a2], "( suc %s +o a ) = suc a" % Qq)], "( %s ` ( suc %s +o a ) ) = ( %s ` suc a )" % (ZW, Qq, ZW))
        e2 = c2.st("syl3anc", [L(gV, "%s e. _V" % GW), L(poV, "%s e. _V" % PO), vO, p.st("kconsvs", [], "( ( %s e. _V /\\ %s e. _V /\\ a e. _om ) -> ( %s ` suc a ) = ( %s ` a ) )" % (GW, PO, ZW, GW))],
                   "( %s ` suc a ) = ( %s ` a )" % (ZW, GW))
        e3 = fvmpt_at(p, c2, "w", GW, lambda w: "( W ` ( %s +o %s ) )" % (fJ, w), "a", vO, p.st("fvex", [], "( W ` ( %s +o a ) ) e. _V" % fJ))
        return c2.st("3eqtrd", [e1, e2, e3], ZSHb("a"))
    zsh = ral_intro(p, c, "v", "a", SPM, ZSHb, pzs)
    ZIX0 = "A. o e. (/) ( %s ` suc o ) = %s" % (ZW, KIw("( C KAg o )", "W", "U"))
    zix, _ = rw(p, c, c.st("a1i", [p.st("ral0", [], ZIX0)], ZIX0), ZIX0, c.st("eqcomd", [q0], "(/) = %s" % Qq), "(/)", Qq)
    m = {"Z": ZW, "M": "O", "K": fJ}
    Hk, Ck = tinst(KAPPSP_H, m), tinst(KAPPSP_C, m)
    ap = kasm.apply(p, c, "kappsp", Hk, Ck, {"%s e. %s" % (ZW, D2): zD, om(Qq): qO, SPA("C", Qq): spa, "E e. _om": eO,
                                              tinst(KAPPSP_H[2][0], m): zsh, tinst(KAPPSP_H[2][1], m): zix, tinst(KAPPSP_H[2][2], m): zz})
    assert Ck == "%s = %s" % (KIw(APPI, "W", "U"), AW(GU, NR, ZW))
    nr1, NR1 = eq_sub(p, c, p0, Pp, "(/)", NR)
    nr2, NR2 = eq_sub(p, c, q0, Qq, "(/)", NR1)
    nr3 = Arith(p, c, {Mm: mmO, NF: nfO}).eq(NR2, NS)
    nrs = c.st("3eqtrd", [nr1, nr2, nr3], "%s = %s" % (NR, NS))
    ap2, AP2 = rw(p, c, ap, Ck, nrs, NR, NS)
    # kawty: the value lies in the body's value at the argument valuation
    z1 = g(Z1)
    nsO = Arith(p, c, {Mm: mmO, NF: nfO}).mem(NS)
    mw = {"S": "s", "R": B0, "T": "U", "E": RT, "N": NS, "F": GU, "Q": ZW}
    b0D = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))
    aw = kasm.apply(p, c, "kawty", tinst(KAWTY_H, mw), tinst(KAWTY_C, mw), {"%s e. %s" % (B0, D2): b0D, "%s e. KEx" % RT: c.st("simpld", [z1], "%s e. KEx" % RT), "%s e. _om" % NS: nsO,
                                                                      KPS(RT, NS): c.st("simprd", [z1], KPS(RT, NS))})
    BI = KIw("( ( KBd ` %s ) ` %s )" % (RT, NS), ZW, "U")
    assert tinst(KAWTY_C, mw) == "%s e. %s" % (AW(GU, NS, ZW), BI)
    b1, B1 = eq_sub(p, c, g(BDNS), "( ( KBd ` %s ) ` %s )" % (RT, NS), BODN, BI)
    SZU = "( s e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, ZW, D2, D3)
    szu = c.st("3jca", [sS, zD, uD], SZU)
    X1, X2 = "<. (/) , %s >." % N1, "<. (/) , (/) >."
    ka = c.st("syl", [szu, p.st("kiat", [p.st("opex", [], "%s e. _V" % X1), p.st("opex", [], "%s e. _V" % X2)], "( %s -> %s = ( %s \" { %s } ) )" % (SZU, B1, KIw(X1, ZW, "U"), KIw(X2, ZW, "U")))],
              "%s = ( %s \" { %s } )" % (B1, KIw(X1, ZW, "U"), KIw(X2, ZW, "U")))
    k1 = c.st("syl", [szu, p.st("kibt", [p.st("ovex", [], "%s e. _V" % N1)], "( %s -> %s = ( %s ` %s ) )" % (SZU, KIw(X1, ZW, "U"), ZW, N1))], "%s = ( %s ` %s )" % (KIw(X1, ZW, "U"), ZW, N1))
    k2 = c.st("syl", [szu, p.st("kibt", [p.st("0ex", [], "(/) e. _V")], "( %s -> %s = ( %s ` (/) ) )" % (SZU, KIw(X2, ZW, "U"), ZW))], "%s = ( %s ` (/) )" % (KIw(X2, ZW, "U"), ZW))
    kr = c.st("syl2anc", [nfO, eD, p.st("ksbreg", [], "( ( %s e. _om /\\ E e. %s ) -> ( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = E ) )" % (NF, NF, KSE, NF, NF, KSE))],
              "( %s e. %s /\\ ( KSb ` <. %s , suc %s >. ) = E )" % (KSE, NF, NF, KSE))
    ksO = c.st("syl2anc", [c.st("simpld", [kr], "%s e. %s" % (KSE, NF)), nfO, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (KSE, NF, NF, KSE))], om(KSE))
    A2 = Arith(p, c, {Mm: mmO, KSE: ksO})
    MK = "( %s +o %s )" % (Mm, KSE)
    n1e = A2.eq(N1, "suc %s" % MK)
    mkO = A2.mem(MK)
    e1 = c.st("fveq2d", [n1e], "( %s ` %s ) = ( %s ` suc %s )" % (ZW, N1, ZW, MK))
    e2 = c.st("syl3anc", [gV, poV, mkO, p.st("kconsvs", [], "( ( %s e. _V /\\ %s e. _V /\\ %s e. _om ) -> ( %s ` suc %s ) = ( %s ` %s ) )" % (GW, PO, MK, ZW, MK, GW, MK))], "( %s ` suc %s ) = ( %s ` %s )" % (ZW, MK, GW, MK))
    e3 = c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (GW, GW)), p.st("!cong", [], "( w = %s -> ( W ` ( %s +o w ) ) = %s )" % (MK, fJ, MOT)), mkO,
                          c.st("a1i", [p.st("fvex", [], "%s e. _V" % MOT)], "%s e. _V" % MOT)], "( %s ` %s ) = %s" % (GW, MK, MOT))
    mo = c.st("3eqtrd", [e1, e2, e3], "( %s ` %s ) = %s" % (ZW, N1, MOT))
    v1 = c.st("eqtrd", [k1, mo], "%s = %s" % (KIw(X1, ZW, "U"), MOT))
    v2 = c.st("eqtrd", [k2, zz], "%s = %s" % (KIw(X2, ZW, "U"), PO))
    TGT = "( %s \" { %s } )" % (MOT, PO)
    r1 = c.st("imaeq12d", [v1, c.st("sneqd", [v2], "{ %s } = { %s }" % (KIw(X2, ZW, "U"), PO))], "( %s \" { %s } ) = %s" % (KIw(X1, ZW, "U"), KIw(X2, ZW, "U"), TGT))
    bt = c.st("3eqtrd", [b1, ka, r1], "%s = %s" % (BI, TGT))
    awT = c.st("eleqtrd", [aw, bt], "%s e. %s" % (AW(GU, NS, ZW), TGT))
    c.st("eqeltrd", [ap2, awT], KIHTY_C)
    p.done()


if __name__ == "__main__":
    gen_kihty()
    open("k79l.msrc", "w").write("\n".join(kh.L) + "\n")
