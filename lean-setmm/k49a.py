#!/usr/bin/env python3
"""Step 4c, M5 (k49, first part), ported from k34d: the non-recursive field
domains of constructor ` J ` of a mutual block take the same value at a
field valuation at ` U ` and at its blanking at ` KMut ` ( kmsnr , the
hypothesis ` SNR ` of k40f's ` kmlabcb ` ), from the names of those domains
(old names, on which ` U ` and ` KMut ` agree: ` kmutagr ` with the old names
disjoint from the formers' names) and R1 (each is a lift over every earlier
recursive position).  Writes k49a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, up, KI, W, KPS
from k13c import ral_intro, rsp_at
import kasm
from kasm import tinst, tsub
from k19a import NM, PM
from k24a import KXT
from k40a import DM
from k40e import fJ, BJ, RPJ, UTt, ZRn, SNR, Mm
from k42h import NMS
from k34a import BLg, R1H, KBLIV_H, KBLIV
from k14b import bd_pi
from k24n import xtsh2
from k45b import pick
del kh.L[:]

DMi = lambda i: DM("D", "J", i)
AGRU = "A. o e. Y ( T ` o ) = ( U ` o )"
NIY = "( Y i^i %s ) = (/)" % NMS
NMNRJ = "A. i e. %s ( -. i e. %s -> %s )" % (fJ, RPJ, NM(DMi("i"), "Y"))
R1AJ = "A. i e. %s %s" % (fJ, R1H(DMi("i"), "i", RPJ))
KMSNR_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3), (("D e. _V", "J e. %s" % Mm, "Z e. %s" % D2), ("%s e. KEx" % BJ, "%s e. _om" % fJ, KPS(BJ, fJ)), "%s e. %s" % (UTt, D3)),
           (("Y e. %s" % PM, AGRU, NIY), (NMNRJ, R1AJ)))
assert SNR == "A. i e. %s ( -. i e. %s -> A. g e. %s %s = %s )" % (fJ, RPJ, KXT(BJ, "i", "S", "Z", "U"), KI(DMi("i"), W("S", "g", "U")), KI(DMi("i"), W("S", ZRn("i", "g"), UTt)))


def kut_agr(p, c, sD, tl, yl, nil):
    """( H -> A. w e. Y ( T ` w ) = ( KMut ` w ) ) through kmutagr"""
    tV = c.st("elexd", [tl], "T e. _V")
    HA = "( ( D e. _V /\\ T e. _V ) /\\ ( Y e. %s /\\ %s ) )" % (PM, NIY)
    AG = "A. w e. Y ( T ` w ) = ( %s ` w )" % UTt
    return c.st("syl2anc", [c.st("jca", [sD, tV], "( D e. _V /\\ T e. _V )"), c.st("jca", [yl, nil], "( Y e. %s /\\ %s )" % (PM, NIY)),
                            p.st("kmutagr", [], "( %s -> %s )" % (HA, AG))], AG)


def muut(p, c, tl, sD, yl, agl, nil, OV="o"):
    """( H -> A. o e. Y ( U ` o ) = ( KMut ` o ) )"""
    ka = kut_agr(p, c, sD, tl, yl, nil)
    AG = "A. w e. Y ( T ` w ) = ( %s ` w )" % UTt

    def po(c2):
        a = rsp_at(p, c2, "o", OV, "Y", lambda o: "( T ` %s ) = ( U ` %s )" % (o, o), up(p, agl, AGRU, [c.H, c2.H]), c2.get("%s e. Y" % OV))
        b = rsp_at(p, c2, "w", OV, "Y", lambda o: "( T ` %s ) = ( %s ` %s )" % (o, UTt, o), up(p, ka, AG, [c.H, c2.H]), c2.get("%s e. Y" % OV))
        return c2.st("eqtr3d", [a, b], "( U ` %s ) = ( %s ` %s )" % (OV, UTt, OV))
    return ral_intro(p, c, "o", OV, "Y", lambda o: "( U ` %s ) = ( %s ` %s )" % (o, UTt, o), po)


def gen_kmsnr():
    p = P("kmsnr", "The non-recursive field domains of a constructor of a mutual block take the same value at a field valuation at ` U ` and at its blanking at ` KMut ` , "
          "when they mention only old names and are lifts over the earlier recursive positions.")
    c = Ctx(p, KMSNR_H)
    g = c.get
    toks = set(tstr(c.t).split()) | set(SNR.split()) | {"a", "b", "k", "q", "t", "v", "w", "r", "u", "x", "z"}
    IV, GV, OV = pick(toks, 3)
    sS, sT, sU, sD, sZ, bK, fO, kpb, ut = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V"), g("Z e. %s" % D2), g("%s e. KEx" % BJ), g("%s e. _om" % fJ), g(KPS(BJ, fJ)), g("%s e. %s" % (UTt, D3))
    yl, agl, nil = g("Y e. %s" % PM), g(AGRU), g(NIY)
    ag2 = muut(p, c, sT, sD, yl, agl, nil, OV)
    AG2 = "A. o e. Y ( U ` o ) = ( %s ` o )" % UTt
    BODY = lambda i: "( -. %s e. %s -> A. g e. %s %s = %s )" % (i, RPJ, KXT(BJ, i, "S", "Z", "U"), KI(DMi(i), W("S", "g", "U")), KI(DMi(i), W("S", ZRn(i, "g"), UTt)))

    def pi(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        iF = c2.get("%s e. %s" % (IV, fJ))
        io = c2.st("syl2anc", [iF, L2(fO, "%s e. _om" % fJ), p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (IV, fJ, fJ, IV))], "%s e. _om" % IV)
        sI = c2.st("sylc", [c2.st("syl", [L2(fO, "%s e. _om" % fJ), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ), iF,
                            p.st("ordsucss", [], "( Ord %s -> ( %s e. %s -> suc %s C_ %s ) )" % (fJ, IV, fJ, IV, fJ))], "suc %s C_ %s" % (IV, fJ))
        kps1 = c2.st("mpd", [L2(kpb, KPS(BJ, fJ)), c2.st("syl", [sI, p.st("ssralv", [], "( suc %s C_ %s -> ( %s -> %s ) )" % (IV, fJ, KPS(BJ, fJ), KPS(BJ, "suc %s" % IV)))], "( %s -> %s )" % (KPS(BJ, fJ), KPS(BJ, "suc %s" % IV)))],
                     KPS(BJ, "suc %s" % IV))
        bp = bd_pi(p, c2, BJ, L2(bK, "%s e. KEx" % BJ), IV, io, kps1)
        assert bp["A"] == DMi(IV)
        dK = bp["aK"]
        kpsi = bp["kps"]
        c3 = Ctx(p, (c2.t, "-. %s e. %s" % (IV, RPJ)))
        ch3 = ch2 + [c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        nmd = rsp_at(p, c3, "i", IV, fJ, lambda i: "( -. %s e. %s -> %s )" % (i, RPJ, NM(DMi(i), "Y")), L3(g(NMNRJ), NMNRJ), up(p, iF, "%s e. %s" % (IV, fJ), [c2.H, c3.H]))
        nm = c3.st("mpd", [c3.get("-. %s e. %s" % (IV, RPJ)), nmd], NM(DMi(IV), "Y"))
        r1 = rsp_at(p, c3, "i", IV, fJ, lambda i: R1H(DMi(i), i, RPJ), L3(g(R1AJ), R1AJ), up(p, iF, "%s e. %s" % (IV, fJ), [c2.H, c3.H]))

        def pg(c4):
            ch4 = ch3 + [c4.H]
            L4 = lambda lab, st: up(p, lab, st, ch4)
            L24 = lambda lab, st: up(p, lab, st, [c2.H, c3.H, c4.H])
            gX = c4.get("%s e. %s" % (GV, KXT(BJ, IV, "S", "Z", "U")))
            gsh = xtsh2(p, c4, BJ, L4(bK, "%s e. KEx" % BJ), "Z", L4(sZ, "Z e. %s" % D2), IV, L24(io, "%s e. _om" % IV), L24(kpsi, KPS(BJ, IV)), "U", L4(sU, "U e. %s" % D3), GV, gX)
            gD = c4.st("simpld", [gsh], "%s e. %s" % (GV, D2))
            HK = "( ( %s e. KEx /\\ Y e. %s /\\ %s ) /\\ ( S e. %s /\\ %s e. %s ) /\\ ( ( U e. %s /\\ %s e. %s ) /\\ %s ) )" % (DMi(IV), PM, NM(DMi(IV), "Y"), D1, GV, D2, D3, UTt, D3, AG2)
            hk = c4.st("3jca", [c4.st("3jca", [L24(dK, "%s e. KEx" % DMi(IV)), L4(yl, "Y e. %s" % PM), up(p, nm, NM(DMi(IV), "Y"), [c3.H, c4.H])], "( %s e. KEx /\\ Y e. %s /\\ %s )" % (DMi(IV), PM, NM(DMi(IV), "Y"))),
                                c4.st("jca", [L4(sS, "S e. %s" % D1), gD], "( S e. %s /\\ %s e. %s )" % (D1, GV, D2)),
                                c4.st("jca", [c4.st("jca", [L4(sU, "U e. %s" % D3), L4(ut, "%s e. %s" % (UTt, D3))], "( U e. %s /\\ %s e. %s )" % (D3, UTt, D3)), L4(ag2, AG2)], "( ( U e. %s /\\ %s e. %s ) /\\ %s )" % (D3, UTt, D3, AG2))], HK)
            e1 = c4.st("syl", [hk, p.st("kinmo", [], "( %s -> %s = %s )" % (HK, KI(DMi(IV), W("S", GV, "U")), KI(DMi(IV), W("S", GV, UTt))))], "%s = %s" % (KI(DMi(IV), W("S", GV, "U")), KI(DMi(IV), W("S", GV, UTt))))
            mb = {"E": DMi(IV), "N": IV, "P": RPJ, "G": GV, "T": UTt}
            e2 = kasm.apply(p, c4, "kbliv", tinst(KBLIV_H, mb), tsub(KBLIV, mb),
                            {"%s e. KEx" % DMi(IV): L24(dK, "%s e. KEx" % DMi(IV)), "%s e. _om" % IV: L24(io, "%s e. _om" % IV), "%s e. %s" % (GV, D2): gD, "%s e. %s" % (UTt, D3): L4(ut, "%s e. %s" % (UTt, D3)),
                             R1H(DMi(IV), IV, RPJ): up(p, r1, R1H(DMi(IV), IV, RPJ), [c3.H, c4.H])})
            assert BLg(GV, IV, RPJ) == ZRn(IV, GV)
            return c4.st("eqtr4d", [e1, e2], "%s = %s" % (KI(DMi(IV), W("S", GV, "U")), KI(DMi(IV), W("S", ZRn(IV, GV), UTt))))
        al = ral_intro(p, c3, "g", GV, KXT(BJ, IV, "S", "Z", "U"), lambda g_: "%s = %s" % (KI(DMi(IV), W("S", g_, "U")), KI(DMi(IV), W("S", ZRn(IV, g_), UTt))), pg)
        return p.st("ex", [al], "( %s -> %s )" % (c2.H, BODY(IV)))
    ral_intro(p, c, "i", IV, fJ, BODY, pi)
    p.done()


if __name__ == "__main__":
    gen_kmsnr()
    open("k49a.msrc", "w").write("\n".join(kh.L) + "\n")
