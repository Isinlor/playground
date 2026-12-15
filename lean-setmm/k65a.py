#!/usr/bin/env python3
"""Step 4d (k65, first part): small facts for KTo's into direction.
kseqpos: in a sequence of valuations each of which conses one value onto
the previous, the value at binder ` K ` of the ` N ` -th is the value consed
at step ` K ` .  kcvid: the conversion by identity maps on ` LW ` changes
nothing.  Writes k65a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import up
from k13c import rsp_at, ral_intro
from k63a import CV, D1, D2, D3
from k13b import KPS, trep
from k40c import G3, g3_at
from k42c import BJ
from k42d import RPJ, fJ, dmK, NYK, PRs, CHFb, dm_kex, Mm
from k64a import KFLD_H, F42, V1, kcu0c
del kh.L[:]

STEP = "A. n e. _om ( Q ` suc n ) = ( ( Q ` n ) KCons ( ( Q ` suc n ) ` (/) ) )"
POS = lambda m: "( ( Q ` %s ) ` ( KSb ` <. %s , suc K >. ) )" % (m, m)
VAL = "( ( Q ` suc K ) ` (/) )"


def gen_kseqpos():
    p = P("kseqpos", "In a sequence of valuations each consing one value onto the previous, binder ` K ` of the ` N ` -th holds the value consed at step ` K ` .")
    HS = ("K e. _om", STEP)
    PSI = lambda m: "( ( %s /\\ K e. %s ) -> %s = %s )" % (tstr(HS), m, POS(m), VAL)
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "j", "suc j", "N")]
    base = p.st("pm2.21i", [p.st("noel", [], "-. K e. (/)")], "( K e. (/) -> %s = %s )" % (POS("(/)"), VAL))
    base = p.st("adantl", [base], PSI("(/)"))
    cs = Ctx(p, (("j e. _om", PSI("j")), (HS, "K e. suc j")))
    g = cs.get
    jo, kO, stp, ks = g("j e. _om"), g("K e. _om"), g(STEP), g("K e. suc j")
    sjo = cs.st("syl", [jo, p.st("peano2", [], "( j e. _om -> suc j e. _om )")], "suc j e. _om")
    QS = "( ( Q ` j ) KCons ( ( Q ` suc j ) ` (/) ) )"
    qs = rsp_at(p, cs, "n", "j", "_om", lambda n: "( Q ` suc %s ) = ( ( Q ` %s ) KCons ( ( Q ` suc %s ) ` (/) ) )" % (n, n, n), stp, jo)
    # K = j
    ce = Ctx(p, (cs.t, "K = j"))
    Le = lambda lab, st: up(p, lab, st, [cs.H, ce.H])
    ke = ce.get("K = j")
    a1 = ce.st("syl", [Le(sjo, "suc j e. _om"), p.st("nna0", [], "( suc j e. _om -> ( suc j +o (/) ) = suc j )")], "( suc j +o (/) ) = suc j")
    a2 = ce.st("fveq2d", [ce.st("opeq1d", [a1], "<. ( suc j +o (/) ) , suc j >. = <. suc j , suc j >.")], "( KSb ` <. ( suc j +o (/) ) , suc j >. ) = ( KSb ` <. suc j , suc j >. )")
    a3 = ce.st("syl2anc", [Le(sjo, "suc j e. _om"), ce.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("ksbadd", [], "( ( suc j e. _om /\\ (/) e. _om ) -> ( KSb ` <. ( suc j +o (/) ) , suc j >. ) = (/) )")],
               "( KSb ` <. ( suc j +o (/) ) , suc j >. ) = (/)")
    a4 = ce.st("eqtr3d", [a2, a3], "( KSb ` <. suc j , suc j >. ) = (/)")
    sk = ce.st("suceqd", [ke], "suc K = suc j")
    a5 = ce.st("eqtrd", [ce.st("fveq2d", [ce.st("fveq2d", [ce.st("opeq2d", [sk], "<. suc j , suc K >. = <. suc j , suc j >.")], "( KSb ` <. suc j , suc K >. ) = ( KSb ` <. suc j , suc j >. )")],
                                         "%s = ( ( Q ` suc j ) ` ( KSb ` <. suc j , suc j >. ) )" % POS("suc j")),
                         ce.st("fveq2d", [a4], "( ( Q ` suc j ) ` ( KSb ` <. suc j , suc j >. ) ) = ( ( Q ` suc j ) ` (/) )")], "%s = ( ( Q ` suc j ) ` (/) )" % POS("suc j"))
    a6 = ce.st("fveq1d", [ce.st("fveq2d", [sk], "( Q ` suc K ) = ( Q ` suc j )")], "%s = ( ( Q ` suc j ) ` (/) )" % VAL)
    re = ce.st("eqtr4d", [a5, a6], "%s = %s" % (POS("suc j"), VAL))
    # K e. j
    cl = Ctx(p, (cs.t, "K e. j"))
    Ll = lambda lab, st: up(p, lab, st, [cs.H, cl.H])
    kj = cl.get("K e. j")
    jO = Ll(jo, "j e. _om")
    X = "( KSb ` <. j , suc K >. )"
    skO = cl.st("syl", [Ll(kO, "K e. _om"), p.st("peano2", [], "( K e. _om -> suc K e. _om )")], "suc K e. _om")
    ordj = cl.st("syl", [jO, p.st("nnord", [], "( j e. _om -> Ord j )")], "Ord j")
    sks = cl.st("mpd", [kj, cl.st("syl", [ordj, p.st("ordsucss", [], "( Ord j -> ( K e. j -> suc K C_ j ) )")], "( K e. j -> suc K C_ j )")], "suc K C_ j")
    njs = cl.st("mpbid", [sks, cl.st("syl2anc", [cl.st("syl", [skO, p.st("nnord", [], "( suc K e. _om -> Ord suc K )")], "Ord suc K"), ordj,
                                                 p.st("ordtri1", [], "( ( Ord suc K /\\ Ord j ) -> ( suc K C_ j <-> -. j e. suc K ) )")], "( suc K C_ j <-> -. j e. suc K )")], "-. j e. suc K")
    kg = cl.st("syl3anc", [skO, jO, njs, p.st("ksbge", [], "( ( suc K e. _om /\\ j e. _om /\\ -. j e. suc K ) -> ( %s e. _om /\\ ( suc K +o %s ) = j ) )" % (X, X))], "( %s e. _om /\\ ( suc K +o %s ) = j )" % (X, X))
    xo = cl.st("simpld", [kg], "%s e. _om" % X)
    sx = cl.st("eqtr4d", [cl.st("suceqd", [cl.st("eqcomd", [cl.st("simprd", [kg], "( suc K +o %s ) = j" % X)], "j = ( suc K +o %s )" % X)], "suc j = suc ( suc K +o %s )" % X),
                          cl.st("syl2anc", [skO, xo, p.st("nnasuc", [], "( ( suc K e. _om /\\ %s e. _om ) -> ( suc K +o suc %s ) = suc ( suc K +o %s ) )" % (X, X, X))], "( suc K +o suc %s ) = suc ( suc K +o %s )" % (X, X))],
               "suc j = ( suc K +o suc %s )" % X)
    b3 = cl.st("eqtrd", [cl.st("fveq2d", [cl.st("opeq1d", [sx], "<. suc j , suc K >. = <. ( suc K +o suc %s ) , suc K >." % X)], "( KSb ` <. suc j , suc K >. ) = ( KSb ` <. ( suc K +o suc %s ) , suc K >. )" % X),
                         cl.st("syl2anc", [skO, cl.st("syl", [xo, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (X, X))], "suc %s e. _om" % X),
                                           p.st("ksbadd", [], "( ( suc K e. _om /\\ suc %s e. _om ) -> ( KSb ` <. ( suc K +o suc %s ) , suc K >. ) = suc %s )" % (X, X, X))], "( KSb ` <. ( suc K +o suc %s ) , suc K >. ) = suc %s" % (X, X))],
               "( KSb ` <. suc j , suc K >. ) = suc %s" % X)
    b4 = cl.st("eqtrd", [cl.st("fveq2d", [b3], "%s = ( ( Q ` suc j ) ` suc %s )" % (POS("suc j"), X)), cl.st("fveq1d", [Ll(qs, "( Q ` suc j ) = %s" % QS)], "( ( Q ` suc j ) ` suc %s ) = ( %s ` suc %s )" % (X, QS, X))],
               "%s = ( %s ` suc %s )" % (POS("suc j"), QS, X))
    b5 = cl.st("syl3anc", [cl.st("a1i", [p.st("fvex", [], "( Q ` j ) e. _V")], "( Q ` j ) e. _V"), cl.st("a1i", [p.st("fvex", [], "( ( Q ` suc j ) ` (/) ) e. _V")], "( ( Q ` suc j ) ` (/) ) e. _V"), xo,
                           p.st("kconsvs", [], "( ( ( Q ` j ) e. _V /\\ ( ( Q ` suc j ) ` (/) ) e. _V /\\ %s e. _om ) -> ( %s ` suc %s ) = ( ( Q ` j ) ` %s ) )" % (X, QS, X, X))],
               "( %s ` suc %s ) = ( ( Q ` j ) ` %s )" % (QS, X, X))
    ih = cl.st("mpd", [cl.st("jca", [Ll(g(tstr(HS)), tstr(HS)), kj], "( %s /\\ K e. j )" % tstr(HS)), Ll(g(PSI("j")), PSI("j"))], "%s = %s" % (POS("j"), VAL))
    rl = cl.st("eqtrd", [cl.st("eqtrd", [b4, b5], "%s = %s" % (POS("suc j"), POS("j"))), ih], "%s = %s" % (POS("suc j"), VAL))
    el = cs.st("syl", [ks, p.st("elsuci", [], "( K e. suc j -> ( K e. j \\/ K = j ) )")], "( K e. j \\/ K = j )")
    r = cs.st("mpjaodan", [rl, re, el], "%s = %s" % (POS("suc j"), VAL))
    s1 = p.st("expr", [r], "( ( ( j e. _om /\\ %s ) /\\ %s ) -> ( K e. suc j -> %s = %s ) )" % (PSI("j"), tstr(HS), POS("suc j"), VAL))
    s2 = p.st("impd", [p.st("ex", [s1], "( ( j e. _om /\\ %s ) -> ( %s -> ( K e. suc j -> %s = %s ) ) )" % (PSI("j"), tstr(HS), POS("suc j"), VAL))], "( ( j e. _om /\\ %s ) -> %s )" % (PSI("j"), PSI("suc j")))
    s3 = p.st("ex", [s2], "( j e. _om -> ( %s -> %s ) )" % (PSI("j"), PSI("suc j")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PSI("N"))
    c = Ctx(p, (("N e. _om", "K e. N"), STEP))
    kO = c.st("syl2anc", [c.get("K e. N"), c.get("N e. _om"), p.st("elnn", [], "( ( K e. N /\\ N e. _om ) -> K e. _om )")], "K e. _om")
    c.st("mpd", [c.st("jca", [c.st("jca", [kO, c.get(STEP)], tstr(HS)), c.get("K e. N")], "( %s /\\ K e. N )" % tstr(HS)), c.st("syl", [c.get("N e. _om"), fin], PSI("N"))], "%s = %s" % (POS("N"), VAL))
    p.done()


IDH = "A. y e. K ( G ` y ) = ( _I |` LW )"


def gen_kcvid():
    p = P("kcvid", "Converting a valuation by identity maps on ` LW ` changes nothing.")
    c = Ctx(p, ("K e. _om", "X e. %s" % D2, IDH))
    g = c.get
    kO, xD = g("K e. _om"), g("X e. %s" % D2)
    xf = c.st("syl", [xD, p.st("elmapi", [], "( X e. %s -> X : _om --> LW )" % D2)], "X : _om --> LW")
    IFi = "if ( i e. K , ( ( G ` ( KSb ` <. K , suc i >. ) ) ` ( X ` i ) ) , ( X ` i ) )"
    ci = Ctx(p, (c.t, "i e. _om"))
    Li = lambda lab, st: up(p, lab, st, [c.H, ci.H])
    ck = Ctx(p, (ci.t, "i e. K"))
    Lk = lambda lab, st: up(p, lab, st, [c.H, ci.H, ck.H])
    KS = "( KSb ` <. K , suc i >. )"
    kin = ck.st("simpld", [ck.st("syl2anc", [Lk(kO, "K e. _om"), ck.get("i e. K"), p.st("ksbreg", [], "( ( K e. _om /\\ i e. K ) -> ( %s e. K /\\ ( KSb ` <. K , suc %s >. ) = i ) )" % (KS, KS))],
                                 "( %s e. K /\\ ( KSb ` <. K , suc %s >. ) = i )" % (KS, KS))], "%s e. K" % KS)
    gi = rsp_at(p, ck, "y", KS, "K", lambda y: "( G ` %s ) = ( _I |` LW )" % y, Lk(g(IDH), IDH), kin)
    xl = ck.st("ffvelcdmd", [Lk(xf, "X : _om --> LW"), up(p, ci.get("i e. _om"), "i e. _om", [ci.H, ck.H])], "( X ` i ) e. LW")
    e1 = ck.st("eqtrd", [ck.st("fveq1d", [gi], "( ( G ` %s ) ` ( X ` i ) ) = ( ( _I |` LW ) ` ( X ` i ) )" % KS),
                         ck.st("syl", [xl, p.st("fvresi", [], "( ( X ` i ) e. LW -> ( ( _I |` LW ) ` ( X ` i ) ) = ( X ` i ) )")], "( ( _I |` LW ) ` ( X ` i ) ) = ( X ` i )")],
               "( ( G ` %s ) ` ( X ` i ) ) = ( X ` i )" % KS)
    t1 = ck.st("eqtrd", [ck.st("iftrued", [ck.get("i e. K")], "%s = ( ( G ` %s ) ` ( X ` i ) )" % (IFi, KS)), e1], "%s = ( X ` i )" % IFi)
    cn = Ctx(p, (ci.t, "-. i e. K"))
    t2 = cn.st("iffalsed", [cn.get("-. i e. K")], "%s = ( X ` i )" % IFi)
    t = p.st("pm2.61dan", [t1, t2], "( %s -> %s = ( X ` i ) )" % (ci.H, IFi))
    mq = p.st("mpteq2dva", [t], "( %s -> %s = ( i e. _om |-> ( X ` i ) ) )" % (c.H, CV("K", "X")))
    x5 = c.st("sylib", [c.st("ffnd", [xf], "X Fn _om"), p.st("dffn5", [], "( X Fn _om <-> X = ( i e. _om |-> ( X ` i ) ) )")], "X = ( i e. _om |-> ( X ` i ) )")
    c.st("eqtr4d", [mq, x5], "%s = X" % CV("K", "X"))
    p.done()


KF42_H = (KFLD_H, ("K e. %s" % RPJ, "-. %s" % PRs))
FBK = "( F \" { <. K , (/) >. } )"


def gen_kf42ch():
    p = P("kf42ch", "v1: k42d's value of a recursive field outside a proposition is the child at the branch ` <. K , (/) >. ` .")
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
    gen_kseqpos()
    gen_kcvid()
    gen_kf42ch()
    open("k65a.msrc", "w").write("\n".join(kh.L) + "\n")
