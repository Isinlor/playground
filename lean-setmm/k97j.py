#!/usr/bin/env python3
"""v2 copy of Step 4d (k82, second part): kgtw, the nested step's assignments ` T1 ` and
` T' ` (k82a's updates of ` U ` ): both are assignments, ` T' ` gives each
original constructor its curried value and each recursor its restored value,
and agrees with ` U ` off those names; from ` knupdcw ` (keeping the names
off the original constructors' names) and ` knupdrw ` (keeping the names off
the recursors' names), with the names distinct and the values functions
from level valuations to ` LW ` .  Writes k97j.msrc."""
import kh
import k92b
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import D1, D3, up, rw
from k13c import ral_intro, rsp_at
from k20d import W_, CV1
from k41h import NF, Mm, Ks
from k48b import ran_mem, not_ran
from k97i import ORC, VCJ, VRT, MUC, MUR, T1X, TPX
del kh.L[:]

KTW = k92b.KTW

MPC = "( r' e. %s |-> %s )" % (ORC, Ks("r'"))
MPR = "( r' e. %s |-> ( R ` r' ) )" % NF
YC1 = "( _om \\ ran %s )" % MPC
YR1 = "( _om \\ ran %s )" % MPR
Y0 = "( _om \\ ( ran %s u. ran %s ) )" % (MPC, MPR)
H_NC = "A. j e. %s %s e. _om" % (Mm, Ks("j"))
H_IC = "A. j e. %s A. k e. %s ( %s = %s -> j = k )" % (Mm, Mm, Ks("j"), Ks("k"))
H_NR = "A. e e. %s ( R ` e ) e. _om" % NF
H_IR = "A. j e. %s A. k e. %s ( ( R ` j ) = ( R ` k ) -> j = k )" % (NF, NF)
H_DR = "A. j e. %s A. k e. %s -. ( R ` j ) = %s" % (NF, Mm, Ks("k"))
H_VC = "A. j e. %s %s e. %s" % (ORC, VCJ("j"), CV1)
H_VR = "A. t e. %s %s e. %s" % (NF, VRT("t"), CV1)
KGT_H = (("U e. %s" % D3, "T1 = %s" % T1X, "T' = %s" % TPX), (H_NC, H_IC, H_NR), (H_IR, H_DR, (H_VC, H_VR)))
G_C = "A. j e. %s ( T' ` %s ) = %s" % (ORC, Ks("j"), VCJ("j"))
G_R = "A. t e. %s ( T' ` ( R ` t ) ) = %s" % (NF, VRT("t"))
G_O = "A. o e. %s ( T' ` o ) = ( U ` o )" % Y0
KGT_C = "( T1 e. %s /\\ T' e. %s /\\ ( %s /\\ %s /\\ %s ) )" % (D3, D3, G_C, G_R, G_O)


def gen_kgtw():
    p = P("kgtw", "The assignments of the nested step: ` T' ` gives the original constructors their curried values and the recursors their restored values and agrees with Step 4c's model elsewhere.")
    c = Ctx(p, KGT_H)
    g = c.get
    used = set(c.H.split()) | set(KGT_C.split())
    FV = [v for v in ("c'", "f'", "g'", "l'", "m'", "u'", "w'", "z'", "e0", "f1", "g0", "g1", "h0", "h1") if v not in used]
    JV, TV, OV = FV[:3]
    om = lambda x: "%s e. _om" % x
    elpw = lambda Y: c.st("a1i", [p.st("mpbir", [p.st("difss", [], "%s C_ _om" % Y), p.st("elpw2", [p.st("omex", [], "_om e. _V")], "( %s e. ~P _om <-> %s C_ _om )" % (Y, Y))], "%s e. ~P _om" % Y)], "%s e. ~P _om" % Y)
    orcss = p.st("ssrab2", [], "%s C_ %s" % (ORC, Mm))
    # knupdc at V := U , Y := YC1
    mC = {"V": "U", "Y": YC1}
    HC = tinst(MUC["H"], mC)
    CC = tinst(MUC["CON"], mC)
    ncO = c.st("mpd", [g(H_NC), c.st("a1i", [p.st("ax-mp", [orcss, p.st("ssralv", [], "( %s C_ %s -> ( %s -> A. j e. %s %s e. _om ) )" % (ORC, Mm, H_NC, ORC, Ks("j")))],
                                                        "( %s -> A. j e. %s %s e. _om )" % (H_NC, ORC, Ks("j")))], "( %s -> A. j e. %s %s e. _om )" % (H_NC, ORC, Ks("j")))], "A. j e. %s %s e. _om" % (ORC, Ks("j")))
    INJO = "A. j e. %s A. k e. %s ( %s = %s -> j = k )" % (ORC, ORC, Ks("j"), Ks("k"))
    icO = c.st("mpd", [g(H_IC), c.st("a1i", [p.st("ax-mp", [orcss, p.st("ss2ralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (ORC, Mm, H_IC, INJO))], "( %s -> %s )" % (H_IC, INJO))], "( %s -> %s )" % (H_IC, INJO))], INJO)

    def nyc(c2):
        jO = c2.get("%s e. %s" % (JV, ORC))
        return c2.st("syl", [ran_mem(p, c2, MPC, ORC, JV, jO), p.st("elndif", [], "( %s e. ran %s -> -. %s e. %s )" % (Ks(JV), MPC, Ks(JV), YC1))], "-. %s e. %s" % (Ks(JV), YC1))
    nyC = ral_intro(p, c, "j", JV, ORC, lambda j: "-. %s e. %s" % (Ks(j), YC1), nyc)
    fC = {"U e. %s" % D3: g("U e. %s" % D3), "%s e. ~P _om" % YC1: elpw(YC1), "A. j e. %s %s e. _om" % (ORC, Ks("j")): ncO, "A. j e. %s -. %s e. %s" % (ORC, Ks("j"), YC1): nyC, INJO: icO}
    kc = kasm.apply(p, c, "knupdcw", HC, CC, fC)
    e1 = c.st("eqcomd", [g("T1 = %s" % T1X)], "%s = T1" % T1X)
    kc2, CC2 = rw(p, c, kc, CC, e1, T1X, "T1")
    c1 = "T1 e. %s" % D3
    CJ1 = "A. j e. %s ( T1 ` %s ) = %s" % (ORC, Ks("j"), W_(VCJ("j")))
    CO1 = "A. o e. %s ( T1 ` o ) = ( U ` o )" % YC1
    assert CC2 == "( %s /\\ %s /\\ %s )" % (c1, CJ1, CO1), CC2[:400]
    t1D, cj1, co1 = c.st("simp1d", [kc2], c1), c.st("simp2d", [kc2], CJ1), c.st("simp3d", [kc2], CO1)
    # knupdr at V := T1 , Y := YR1
    mR = {"V": "T1", "Y": YR1}
    HR = tinst(MUR["H"], mR)
    CR = tinst(MUR["CON"], mR)

    def nyr(c2):
        tN = c2.get("%s e. %s" % (TV, NF))
        return c2.st("syl", [ran_mem(p, c2, MPR, NF, TV, tN), p.st("elndif", [], "( ( R ` %s ) e. ran %s -> -. ( R ` %s ) e. %s )" % (TV, MPR, TV, YR1))], "-. ( R ` %s ) e. %s" % (TV, YR1))
    nyR = ral_intro(p, c, "j", TV, NF, lambda j: "-. ( R ` %s ) e. %s" % (j, YR1), nyr)
    nrO = c.st("sylib", [g(H_NR), p.st("cbvralvw", [p.st("!cong", [], "( e = j -> ( ( R ` e ) e. _om <-> ( R ` j ) e. _om ) )")], "( %s <-> A. j e. %s ( R ` j ) e. _om )" % (H_NR, NF))], "A. j e. %s ( R ` j ) e. _om" % NF)
    fR = {"T1 e. %s" % D3: t1D, "%s e. ~P _om" % YR1: elpw(YR1), "A. j e. %s ( R ` j ) e. _om" % NF: nrO, "A. j e. %s -. ( R ` j ) e. %s" % (NF, YR1): nyR, H_IR: g(H_IR)}
    kr = kasm.apply(p, c, "knupdrw", HR, CR, fR)
    e2 = c.st("eqcomd", [g("T' = %s" % TPX)], "%s = T'" % TPX)
    kr2, CR2 = rw(p, c, kr, CR, e2, TPX, "T'")
    c2_ = "T' e. %s" % D3
    CJ2 = "A. j e. %s ( T' ` ( R ` j ) ) = %s" % (NF, W_(VRT("j")))
    CO2 = "A. o e. %s ( T' ` o ) = ( T1 ` o )" % YR1
    assert CR2 == "( %s /\\ %s /\\ %s )" % (c2_, CJ2, CO2), CR2[:400]
    tpD, cj2, co2 = c.st("simp1d", [kr2], c2_), c.st("simp2d", [kr2], CJ2), c.st("simp3d", [kr2], CO2)

    # the original constructors
    tok = set(c.H.split()) | set(KGT_C.split())

    def pc(c3):
        ch = [c.H, c3.H]
        L = lambda lab, st: up(p, lab, st, ch)
        jO = c3.get("%s e. %s" % (JV, ORC))
        jM = c3.st("sseldd", [c3.st("a1i", [orcss], "%s C_ %s" % (ORC, Mm)), jO], "%s e. %s" % (JV, Mm))
        K = Ks(JV)
        kO = rsp_at(p, c3, "j", JV, Mm, lambda j: "%s e. _om" % Ks(j), c3.get(H_NC), jM)

        def ne(c4, v):
            vN = c4.get("%s e. %s" % (v, NF))
            a = rsp_at(p, c4, "j", v, NF, lambda j: "A. k e. %s -. ( R ` %s ) = %s" % (Mm, j, Ks("k")), c4.get(H_DR), vN)
            b = rsp_at(p, c4, "k", JV, Mm, lambda k: "-. ( R ` %s ) = %s" % (v, Ks(k)), a, up(p, jM, "%s e. %s" % (JV, Mm), [c3.H, c4.H]))
            return c4.st("sylnibr", [b, p.st("eqcom", [], "( %s = ( R ` %s ) <-> ( R ` %s ) = %s )" % (K, v, v, K))], "-. %s = ( R ` %s )" % (K, v))
        nr = not_ran(p, c3, K, p.st("fvex", [], "%s e. _V" % K), MPR, NF, ne, tok | {JV})
        kY = c3.st("sylibr", [c3.st("jca", [kO, nr], "( %s e. _om /\\ -. %s e. ran %s )" % (K, K, MPR)),
                              p.st("eldif", [], "( %s e. %s <-> ( %s e. _om /\\ -. %s e. ran %s ) )" % (K, YR1, K, K, MPR))], "%s e. %s" % (K, YR1))
        a1 = rsp_at(p, c3, "o", K, YR1, lambda o: "( T' ` %s ) = ( T1 ` %s )" % (o, o), L(co2, CO2), kY)
        a2 = rsp_at(p, c3, "j", JV, ORC, lambda j: "( T1 ` %s ) = %s" % (Ks(j), W_(VCJ(j))), L(cj1, CJ1), jO)
        vc = rsp_at(p, c3, "j", JV, ORC, lambda j: "%s e. %s" % (VCJ(j), CV1), c3.get(H_VC), jO)
        a3 = c3.st("syl", [vc, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (VCJ(JV), CV1, W_(VCJ(JV)), VCJ(JV)))], "%s = %s" % (W_(VCJ(JV)), VCJ(JV)))
        return c3.st("eqtrd", [c3.st("eqtrd", [a1, a2], "( T' ` %s ) = %s" % (K, W_(VCJ(JV)))), a3], "( T' ` %s ) = %s" % (K, VCJ(JV)))
    gC = ral_intro(p, c, "j", JV, ORC, lambda j: "( T' ` %s ) = %s" % (Ks(j), VCJ(j)), pc)

    # the recursors
    def pr(c3):
        ch = [c.H, c3.H]
        tN = c3.get("%s e. %s" % (TV, NF))
        a1 = rsp_at(p, c3, "j", TV, NF, lambda j: "( T' ` ( R ` %s ) ) = %s" % (j, W_(VRT(j))), up(p, cj2, CJ2, ch), tN)
        vr = rsp_at(p, c3, "t", TV, NF, lambda t: "%s e. %s" % (VRT(t), CV1), c3.get(H_VR), tN)
        a2 = c3.st("syl", [vr, p.st("iftrue", [], "( %s e. %s -> %s = %s )" % (VRT(TV), CV1, W_(VRT(TV)), VRT(TV)))], "%s = %s" % (W_(VRT(TV)), VRT(TV)))
        return c3.st("eqtrd", [a1, a2], "( T' ` ( R ` %s ) ) = %s" % (TV, VRT(TV)))
    gR = ral_intro(p, c, "t", TV, NF, lambda t: "( T' ` ( R ` %s ) ) = %s" % (t, VRT(t)), pr)

    # the other names
    def po(c3):
        ch = [c.H, c3.H]
        oY = c3.get("%s e. %s" % (OV, Y0))
        UN = "( ran %s u. ran %s )" % (MPC, MPR)
        e0 = c3.st("sylib", [oY, p.st("eldif", [], "( %s e. %s <-> ( %s e. _om /\\ -. %s e. %s ) )" % (OV, Y0, OV, OV, UN))], "( %s e. _om /\\ -. %s e. %s )" % (OV, OV, UN))
        oO = c3.st("simpld", [e0], "%s e. _om" % OV)
        nU = c3.st("simprd", [e0], "-. %s e. %s" % (OV, UN))
        n2 = c3.st("sylnib", [nU, p.st("elun", [], "( %s e. %s <-> ( %s e. ran %s \\/ %s e. ran %s ) )" % (OV, UN, OV, MPC, OV, MPR))], "-. ( %s e. ran %s \\/ %s e. ran %s )" % (OV, MPC, OV, MPR))
        n3 = c3.st("sylib", [n2, p.st("ioran", [], "( -. ( %s e. ran %s \\/ %s e. ran %s ) <-> ( -. %s e. ran %s /\\ -. %s e. ran %s ) )" % (OV, MPC, OV, MPR, OV, MPC, OV, MPR))],
                     "( -. %s e. ran %s /\\ -. %s e. ran %s )" % (OV, MPC, OV, MPR))
        nC, nR = c3.st("simpld", [n3], "-. %s e. ran %s" % (OV, MPC)), c3.st("simprd", [n3], "-. %s e. ran %s" % (OV, MPR))
        yR = c3.st("sylibr", [c3.st("jca", [oO, nR], "( %s e. _om /\\ -. %s e. ran %s )" % (OV, OV, MPR)), p.st("eldif", [], "( %s e. %s <-> ( %s e. _om /\\ -. %s e. ran %s ) )" % (OV, YR1, OV, OV, MPR))], "%s e. %s" % (OV, YR1))
        yC = c3.st("sylibr", [c3.st("jca", [oO, nC], "( %s e. _om /\\ -. %s e. ran %s )" % (OV, OV, MPC)), p.st("eldif", [], "( %s e. %s <-> ( %s e. _om /\\ -. %s e. ran %s ) )" % (OV, YC1, OV, OV, MPC))], "%s e. %s" % (OV, YC1))
        a1 = rsp_at(p, c3, "o", OV, YR1, lambda o: "( T' ` %s ) = ( T1 ` %s )" % (o, o), up(p, co2, CO2, ch), yR)
        a2 = rsp_at(p, c3, "o", OV, YC1, lambda o: "( T1 ` %s ) = ( U ` %s )" % (o, o), up(p, co1, CO1, ch), yC)
        return c3.st("eqtrd", [a1, a2], "( T' ` %s ) = ( U ` %s )" % (OV, OV))
    gO = ral_intro(p, c, "o", OV, Y0, lambda o: "( T' ` %s ) = ( U ` %s )" % (o, o), po)
    g3 = c.st("3jca", [gC, gR, gO], "( %s /\\ %s /\\ %s )" % (G_C, G_R, G_O))
    c.st("3jca", [t1D, tpD, g3], KGT_C)
    p.done()


if __name__ == "__main__":
    gen_kgtw()
    open("k97j.msrc", "w").write("\n".join(kh.L) + "\n")
