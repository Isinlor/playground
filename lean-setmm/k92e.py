#!/usr/bin/env python3
"""v2 (k92, fifth part): kf42cw, k65a's ` kf42ch ` in the context of
k92c's ` kfldcw ` (the conversion ` Q ` in place of ` KTo ` ): k42d's value
of a recursive field outside a proposition is the child at the branch
` <. K , (/) >. ` .  Writes k92e.msrc."""
import kh
from kh import P
from k13b import KPS
from k13c import rsp_at
from k63a import D1, D2, D3
from k40c import G3, g3_at
from k42c import BJ
from k42d import RPJ, fJ, dmK, NYK, PRs, CHFb, dm_kex, Mm
from k64a import kcu0c
from k92c import KFLD_H, F42, V1
from kind import Ctx
del kh.L[:]

KF42_H = (KFLD_H, ("K e. %s" % RPJ, "-. %s" % PRs))
FBK = "( F \" { <. K , (/) >. } )"


def gen_kf42cw():
    p = P("kf42cw", "v1: k42d's value of a recursive field outside a proposition is the child at the branch ` <. K , (/) >. ` ( ` kf42ch ` in the context of ` kfldcw ` ).")
    c = Ctx(p, KF42_H)
    g = c.get
    sS, sU, jM, g3, kF, wD, fL = g("S e. %s" % D1), g("U e. %s" % D3), g("J e. %s" % Mm), g(G3), g("K e. %s" % fJ), g("W e. %s" % D2), g("F e. LW")
    kR, npr = g("K e. %s" % RPJ), g("-. %s" % PRs)
    fO, bK, kpb = g3_at(p, c, "J", jM, g3)
    ordf = c.st("syl", [fO, p.st("nnord", [], "( %s e. _om -> Ord %s )" % (fJ, fJ))], "Ord %s" % fJ)
    kO = c.st("syl2anc", [kF, fO, p.st("elnn", [], "( ( K e. %s /\\ %s e. _om ) -> K e. _om )" % (fJ, fJ))], "K e. _om")
    kss = c.st("syl2anc", [ordf, kF, p.st("ordelss", [], "( ( Ord %s /\\ K e. %s ) -> K C_ %s )" % (fJ, fJ, fJ))], "K C_ %s" % fJ)
    kps0 = c.st("sylc", [kss, kpb, p.st("ssralv", [], "( K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "K")))], KPS(BJ, "K"))
    ksc = c.st("mpd", [kF, c.st("syl", [ordf, p.st("ordsucss", [], "( Ord %s -> ( K e. %s -> suc K C_ %s ) )" % (fJ, fJ, fJ))], "( K e. %s -> suc K C_ %s )" % (fJ, fJ))], "suc K C_ %s" % fJ)
    kps1 = c.st("sylc", [ksc, kpb, p.st("ssralv", [], "( suc K C_ %s -> ( %s -> %s ) )" % (fJ, KPS(BJ, fJ), KPS(BJ, "suc K")))], KPS(BJ, "suc K"))
    dk = dm_kex(p, c, BJ, bK, "K", kO, kps0, kps1)
    F4s = F42("K", "W")
    KC4 = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. W , U >. >. >. >. )" % (dmK("K"), NYK("K"), CHFb("K", "q'"))
    IF4 = "if ( %s , (/) , %s )" % (PRs, KC4)
    f4q = c.st("eqtrd", [c.st("iftrued", [kR], "%s = %s" % (F4s, IF4)), c.st("iffalsed", [npr], "%s = %s" % (IF4, KC4))], "%s = %s" % (F4s, KC4))
    ny0 = rsp_at(p, c, "k", "K", RPJ, lambda k: "%s = (/)" % NYK(k), g(V1), kR)
    KC40 = KC4.replace(NYK("K"), "(/)")
    r4 = c.st("syl", [ny0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (NYK("K"), KC4, KC40))], "%s = %s" % (KC4, KC40))
    MF0 = "( q' e. %s |-> ( F \" { <. K , ( q' KTu (/) ) >. } ) )" % D2
    MF1 = "( q' e. %s |-> %s )" % (D2, FBK)
    assert MF0 in KC40
    KC41 = KC40.replace(MF0, MF1)
    kt = p.st("ax-mp", [p.st("vex", [], "q' e. _V"), p.st("ktu0", [], "( q' e. _V -> ( q' KTu (/) ) = (/) )")], "( q' KTu (/) ) = (/)")
    imf = p.st("ax-mp", [kt, p.st("!cong", [], "( ( q' KTu (/) ) = (/) -> ( F \" { <. K , ( q' KTu (/) ) >. } ) = %s )" % FBK)], "( F \" { <. K , ( q' KTu (/) ) >. } ) = %s" % FBK)
    mqf = p.st("mpteq2ia", [p.st("a1i", [imf], "( q' e. %s -> ( F \" { <. K , ( q' KTu (/) ) >. } ) = %s )" % (D2, FBK))], "%s = %s" % (MF0, MF1))
    r5 = c.st("a1i", [p.st("ax-mp", [mqf, p.st("!cong", [], "( %s = %s -> %s = %s )" % (MF0, MF1, KC40, KC41))], "%s = %s" % (KC40, KC41))], "%s = %s" % (KC40, KC41))
    fbl = c.st("syl", [fL, p.st("kuima", [], "( F e. LW -> %s e. LW )" % FBK)], "%s e. LW" % FBK)
    kk4 = kcu0c(p, sS, dk, c, [c.H], FBK, fbl, "W", wD, "U", sU)
    c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [f4q, r4], "%s = %s" % (F4s, KC40)), r5], "%s = %s" % (F4s, KC41)), kk4], "%s = %s" % (F4s, FBK))
    p.done()


if __name__ == "__main__":
    gen_kf42cw()
    open("k92e.msrc", "w").write("\n".join(kh.L) + "\n")
