#!/usr/bin/env python3
"""Step 4d (k78, fifth part).  kawty: an element of a telescope's value,
applied to a valuation reached through its first ` N ` binders, lies in the
value of the body after them ( ` krcapp ` at the body itself, ` krcself ` ).
kysrb, kyspos: consing values onto a base ` Q ` is consing them onto ` B0 ` and
rebasing the result onto ` Q ` ( ` krbcons ` , ` krb0 ` ; induction along
` seqom ` ).  Writes k78e.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from kasm import tinst
from k13b import KPS, eq_sub, rw
from k13c import AW, rsp_at
from k16a import BD
from k24a import KXT
from k63a import D1, D2, D3
from k64b import RB
from k74a import B0
del kh.L[:]

KIg = lambda e, r: "( ( KI ` %s ) ` <. S , <. %s , T >. >. )" % (e, r)
XT = lambda m: KXT("E", m, "S", "R", "T")
KAWTY_H = ((("S e. %s" % D1, "R e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "N"))), ("F e. %s" % KIg("E", "R"), "Q e. %s" % XT("N")))
KAWTY_C = "%s e. %s" % (AW("F", "N", "Q"), KIg(BD("E", "N"), "Q"))


def gen_kawty():
    p = P("kawty", "An element of a telescope's value applied to a valuation reached through its first ` N ` binders lies in the value of the body after them.")
    c = Ctx(p, KAWTY_H)
    g = c.get
    sS, sT, eK, nO, kp, fE, qX = g("S e. %s" % D1), g("T e. %s" % D3), g("E e. KEx"), g("N e. _om"), g(KPS("E", "N")), g("F e. %s" % KIg("E", "R")), g("Q e. %s" % XT("N"))
    BN = BD("E", "N")
    bK = c.st("syl3anc", [eK, nO, kp, p.st("kbdex", [], "( ( E e. KEx /\\ N e. _om /\\ %s ) -> %s e. KEx )" % (KPS("E", "N"), BN))], "%s e. KEx" % BN)
    bL = c.st("sseldd", [c.st("a1i", [p.st("kexss", [], "KEx C_ LW")], "KEx C_ LW"), bK], "%s e. LW" % BN)
    RC = lambda e: "( ( KRc ` %s ) ` <. N , %s >. )" % (e, BN)
    KIe = lambda e, r: "( ( KI ` %s ) ` <. S , <. %s , T >. >. )" % (e, r)
    BZ = lambda e, r, q: "A. z e. %s %s e. %s" % (KIe(RC(e), r), AW("z", "N", q), KIe(BN, q))
    BQ = lambda e, r: "A. q e. %s %s" % (KXT(e, "N", "S", r, "T"), BZ(e, r, "q"))
    BR = lambda e, r: "( %s -> %s )" % (KPS(e, "N"), BQ(e, r))
    BE = lambda e: "A. r e. %s %s" % (D2, BR(e, "r"))
    ALL = "A. e e. KEx %s" % BE("e")
    ANT = "( ( S e. %s /\\ T e. %s ) /\\ %s e. LW )" % (D1, D3, BN)
    rc = p.st("krcapp", [], "( N e. _om -> ( %s -> %s ) )" % (ANT, ALL))
    al = c.st("mpd", [c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), bL], ANT), c.st("syl", [nO, rc], "( %s -> %s )" % (ANT, ALL))], ALL)
    a1 = rsp_at(p, c, "e", "E", "KEx", BE, al, eK)
    a2 = rsp_at(p, c, "r", "R", D2, lambda r: BR("E", r), a1, g("R e. %s" % D2))
    a3 = c.st("mpd", [kp, a2], BQ("E", "R"))
    a4 = rsp_at(p, c, "q", "Q", XT("N"), lambda q: BZ("E", "R", q), a3, qX)
    rs = c.st("syl3anc", [eK, nO, kp, p.st("krcself", [], "( ( E e. KEx /\\ N e. _om /\\ %s ) -> %s = E )" % (KPS("E", "N"), RC("E")))], "%s = E" % RC("E"))
    ki = c.st("fveq1d", [c.st("fveq2d", [rs], "( KI ` %s ) = ( KI ` E )" % RC("E"))], "%s = %s" % (KIe(RC("E"), "R"), KIe("E", "R")))
    fR = c.st("eleqtrrd", [fE, ki], "F e. %s" % KIe(RC("E"), "R"))
    rsp_at(p, c, "z", "F", KIe(RC("E"), "R"), lambda z: "%s e. %s" % (AW(z, "N", "Q"), KIe(BN, "Q")), a4, fR)
    p.done()


STEP = "( r' e. _om , y' e. _V |-> ( y' KCons ( H ` r' ) ) )"
STEP2 = "( d' e. _om , e' e. _V |-> ( e' KCons ( H ` d' ) ) )"
YSB = lambda b, r: "( seqom ( %s , %s ) ` %s )" % (STEP, b, r)
KYSRB_H = (("Q e. %s" % D2, "N e. _om"), "A. r e. N ( H ` r ) e. LW")
KYSRB_C = "( %s = %s /\\ %s e. %s )" % (YSB("Q", "N"), RB(YSB(B0, "N"), "N", "Q"), YSB(B0, "N"), D2)


def seq_suc(p, c, b, jo):
    """( c.H -> YSB(b, suc j) = ( YSB(b, j) KCons ( H ` j ) ) )"""
    SEQ = "seqom ( %s , %s )" % (STEP, b)
    seqd = p.st("eqid", [], "%s = %s" % (SEQ, SEQ))
    Yj = YSB(b, "j")
    STj = "( %s KCons ( H ` j ) )" % Yj
    ss = c.st("syl", [jo, p.st("seqomsuc", [seqd], "( j e. _om -> %s = ( j %s %s ) )" % (YSB(b, "suc j"), STEP, Yj))], "%s = ( j %s %s )" % (YSB(b, "suc j"), STEP, Yj))
    cbs = p.st("cbvmpov", [p.st("!cong", [], "( r' = d' -> ( y' KCons ( H ` r' ) ) = ( y' KCons ( H ` d' ) ) )"),
                           p.st("!cong", [], "( y' = e' -> ( y' KCons ( H ` d' ) ) = ( e' KCons ( H ` d' ) ) )")], "%s = %s" % (STEP, STEP2))
    R1 = "( e' KCons ( H ` j ) )"
    ov0 = p.st("ovmpog", [p.st("!cong", [], "( d' = j -> ( e' KCons ( H ` d' ) ) = %s )" % R1), p.st("!cong", [], "( e' = %s -> %s = %s )" % (Yj, R1, STj)), p.st("eqid", [], "%s = %s" % (STEP2, STEP2))],
               "( ( j e. _om /\\ %s e. _V /\\ %s e. _V ) -> ( j %s %s ) = %s )" % (Yj, STj, STEP2, Yj, STj))
    ov1 = c.st("syl3anc", [jo, c.st("a1i", [p.st("fvex", [], "%s e. _V" % Yj)], "%s e. _V" % Yj), c.st("a1i", [p.st("ovex", [], "%s e. _V" % STj)], "%s e. _V" % STj), ov0],
               "( j %s %s ) = %s" % (STEP2, Yj, STj))
    ov2 = c.st("eqtrd", [c.st("a1i", [p.st("oveqi", [cbs], "( j %s %s ) = ( j %s %s )" % (STEP, Yj, STEP2, Yj))], "( j %s %s ) = ( j %s %s )" % (STEP, Yj, STEP2, Yj)), ov1],
               "( j %s %s ) = %s" % (STEP, Yj, STj))
    return c.st("eqtrd", [ss, ov2], "%s = %s" % (YSB(b, "suc j"), STj))


def gen_kysrb():
    p = P("kysrb", "Consing values onto a base is consing them onto the zero valuation and rebasing the result.")
    H = tstr(KYSRB_H)
    CL = lambda m: "( %s = %s /\\ %s e. %s )" % (YSB("Q", m), RB(YSB(B0, m), m, "Q"), YSB(B0, m), D2)
    PSI = lambda m: "( %s -> ( %s C_ N -> %s ) )" % (H, m, CL(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "j", "suc j", "N")]
    # base
    cb = Ctx(p, (KYSRB_H, "(/) C_ N"))
    qD = cb.get("Q e. %s" % D2)
    b0D = cb.st("a1i", [p.st("kr0", [], "%s e. %s" % (B0, D2))], "%s e. %s" % (B0, D2))
    SQ, SB = "seqom ( %s , Q )" % STEP, "seqom ( %s , %s )" % (STEP, B0)
    sq0 = cb.st("syl", [qD, p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SQ, SQ))], "( Q e. %s -> %s = Q )" % (D2, YSB("Q", "(/)")))], "%s = Q" % YSB("Q", "(/)"))
    sb0 = cb.st("syl", [b0D, p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SB, SB))], "( %s e. %s -> %s = %s )" % (B0, D2, YSB(B0, "(/)"), B0))], "%s = %s" % (YSB(B0, "(/)"), B0))
    rb0 = cb.st("syl", [qD, p.st("krb0", [], "( Q e. %s -> %s = Q )" % (D2, RB(YSB(B0, "(/)"), "(/)", "Q")))], "%s = Q" % RB(YSB(B0, "(/)"), "(/)", "Q"))
    e0 = cb.st("eqtr4d", [sq0, rb0], "%s = %s" % (YSB("Q", "(/)"), RB(YSB(B0, "(/)"), "(/)", "Q")))
    d0 = cb.st("eqeltrd", [sb0, b0D], "%s e. %s" % (YSB(B0, "(/)"), D2))
    base = p.st("ex", [cb.st("jca", [e0, d0], CL("(/)"))], PSI("(/)"))
    # step
    cs = Ctx(p, ((("j e. _om", PSI("j")), KYSRB_H), "suc j C_ N"))
    g = cs.get
    jo, sj, qD = g("j e. _om"), g("suc j C_ N"), g("Q e. %s" % D2)
    jn = cs.st("syl", [sj, p.st("ax-mp", [p.st("vex", [], "j e. _V"), p.st("sucssel", [], "( j e. _V -> ( suc j C_ N -> j e. N ) )")], "( suc j C_ N -> j e. N )")], "j e. N")
    jsub = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "j C_ suc j")], "j C_ suc j"), sj], "j C_ N")
    ih = cs.st("mpd", [jsub, cs.st("mpd", [g(H), g(PSI("j"))], "( j C_ N -> %s )" % CL("j"))], CL("j"))
    ihe = cs.st("simpld", [ih], "%s = %s" % (YSB("Q", "j"), RB(YSB(B0, "j"), "j", "Q")))
    ihd = cs.st("simprd", [ih], "%s e. %s" % (YSB(B0, "j"), D2))
    hj = rsp_at(p, cs, "r", "j", "N", lambda r: "( H ` %s ) e. LW" % r, g("A. r e. N ( H ` r ) e. LW"), jn)
    G = YSB(B0, "j")
    GK = "( %s KCons ( H ` j ) )" % G
    sq = seq_suc(p, cs, "Q", jo)
    sb = seq_suc(p, cs, B0, jo)
    kc = cs.st("syl2anc", [cs.st("jca", [ihd, hj], "( %s e. %s /\\ ( H ` j ) e. LW )" % (G, D2)), cs.st("jca", [jo, qD], "( j e. _om /\\ Q e. %s )" % D2),
                           p.st("krbcons", [], "( ( ( %s e. %s /\\ ( H ` j ) e. LW ) /\\ ( j e. _om /\\ Q e. %s ) ) -> %s = ( %s KCons ( H ` j ) ) )" % (G, D2, D2, RB(GK, "suc j", "Q"), RB(G, "j", "Q")))],
               "%s = ( %s KCons ( H ` j ) )" % (RB(GK, "suc j", "Q"), RB(G, "j", "Q")))
    t1 = cs.st("eqtrd", [sq, cs.st("oveq1d", [ihe], "( %s KCons ( H ` j ) ) = ( %s KCons ( H ` j ) )" % (YSB("Q", "j"), RB(G, "j", "Q")))],
               "%s = ( %s KCons ( H ` j ) )" % (YSB("Q", "suc j"), RB(G, "j", "Q")))
    t2 = cs.st("eqtr4d", [t1, kc], "%s = %s" % (YSB("Q", "suc j"), RB(GK, "suc j", "Q")))
    t3, T3 = eq_sub(p, cs, cs.st("eqcomd", [sb], "%s = %s" % (GK, YSB(B0, "suc j"))), GK, YSB(B0, "suc j"), RB(GK, "suc j", "Q"))
    assert T3 == RB(YSB(B0, "suc j"), "suc j", "Q")
    t4 = cs.st("eqtrd", [t2, t3], "%s = %s" % (YSB("Q", "suc j"), T3))
    d1 = cs.st("eqeltrd", [sb, cs.st("syl2anc", [ihd, hj, p.st("kconscl", [], "( ( %s e. %s /\\ ( H ` j ) e. LW ) -> %s e. %s )" % (G, D2, GK, D2))], "%s e. %s" % (GK, D2))],
               "%s e. %s" % (YSB(B0, "suc j"), D2))
    stp = cs.st("jca", [t4, d1], CL("suc j"))
    s1 = p.st("ex", [stp], "( %s -> ( suc j C_ N -> %s ) )" % (tstr((("j e. _om", PSI("j")), KYSRB_H)), CL("suc j")))
    s2 = p.st("ex", [s1], "( ( j e. _om /\\ %s ) -> %s )" % (PSI("j"), PSI("suc j")))
    s3 = p.st("ex", [s2], "( j e. _om -> ( %s -> %s ) )" % (PSI("j"), PSI("suc j")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PSI("N"))
    c = Ctx(p, KYSRB_H)
    pn = c.st("syl", [c.get("N e. _om"), fin], PSI("N"))
    nn = c.st("a1i", [p.st("ssid", [], "N C_ N")], "N C_ N")
    c.st("mpd", [nn, c.st("mpd", [c.get(H), pn], "( N C_ N -> %s )" % CL("N"))], KYSRB_C)
    p.done()


KYSPOS_H = (("Y e. %s" % D2, "R e. _om"), "A. r e. R ( H ` r ) e. LW")
YR = YSB("Y", "R")
KYSPOS_C = "( %s e. %s /\\ A. w e. _om ( %s ` ( R +o w ) ) = ( Y ` w ) /\\ A. x e. R ( %s ` x ) = ( %s ` x ) )" % (YR, D2, YR, YR, YSB(B0, "R"))


def gen_kyspos():
    p = P("kyspos", "The positions of a valuation built by consing values onto a base: the values come first, then the base.")
    c = Ctx(p, KYSPOS_H)
    m = {"Q": "Y", "N": "R"}
    sr = kasm.apply(p, c, "kysrb", tinst(KYSRB_H, m), tinst(KYSRB_C, m), {})
    G = YSB(B0, "R")
    RG = RB(G, "R", "Y")
    e = c.st("simpld", [sr], "%s = %s" % (YR, RG))
    gD = c.st("simprd", [sr], "%s e. %s" % (G, D2))
    KB = "( %s e. %s /\\ A. w e. _om ( %s ` ( R +o w ) ) = ( Y ` w ) /\\ A. x e. R ( %s ` x ) = ( %s ` x ) )" % (RG, D2, RG, RG, G)
    kb = c.st("syl3anc", [gD, c.get("Y e. %s" % D2), c.get("R e. _om"), p.st("krbsh", [], "( ( %s e. %s /\\ Y e. %s /\\ R e. _om ) -> %s )" % (G, D2, D2, KB))], KB)
    out, OUT = rw(p, c, kb, KB, c.st("eqcomd", [e], "%s = %s" % (RG, YR)), RG, YR)
    assert OUT == KYSPOS_C
    p.done()


if __name__ == "__main__":
    gen_kawty()
    gen_kysrb()
    gen_kyspos()
    open("k78e.msrc", "w").write("\n".join(kh.L) + "\n")
