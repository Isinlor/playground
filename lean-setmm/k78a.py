#!/usr/bin/env python3
"""Step 4d (k78, first part): kxtseq, a valuation built by consing given
values onto a base is reached through a telescope's first ` N ` binders
when each value lies in its binder's domain at the valuation built so far
( ` kxt0r ` , ` kxtsnoc ` , induction along ` seqom ` ).  Used for the
induction hypotheses' values on top of a minor premise's fields.
Writes k78a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import KPS, up, rw
from k13c import rsp_at
from k16a import DM
from k24a import KXT
from k63a import D1, D2, D3
del kh.L[:]

STEP = "( r' e. _om , y' e. _V |-> ( y' KCons ( H ` r' ) ) )"
SEQ = "seqom ( %s , Q )" % STEP
YS = lambda r: "( %s ` %s )" % (SEQ, r)
KI_ = lambda e, r: "( ( KI ` %s ) ` <. S , <. %s , T >. >. )" % (e, r)
HV = "A. r e. N ( H ` r ) e. ( %s i^i LW )" % KI_(DM("E", "r"), YS("r"))
KXTSEQ_H = ((("S e. %s" % D1, "Q e. %s" % D2, "T e. %s" % D3), ("E e. KEx", "N e. _om", KPS("E", "N"))), HV)
XT = lambda m: KXT("E", m, "S", "Q", "T")
KXTSEQ_C = "%s e. %s" % (YS("N"), XT("N"))


def gen_kxtseq():
    p = P("kxtseq", "A valuation built by consing values onto a base is reached through the first ` N ` binders of a telescope when each value lies in its binder's domain at the valuation built so far.")
    H = tstr(KXTSEQ_H)
    CL = lambda m: "%s e. %s" % (YS(m), XT(m))
    PSI = lambda m: "( %s -> ( %s C_ N -> %s ) )" % (H, m, CL(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "j", "suc j", "N")]
    seqd = p.st("eqid", [], "%s = %s" % (SEQ, SEQ))
    CTX = "( S e. %s /\\ Q e. %s /\\ T e. %s )" % (D1, D2, D3)
    # base
    cb = Ctx(p, (KXTSEQ_H, "(/) C_ N"))
    gb = cb.get
    sS, sQ, sT, eK = gb("S e. %s" % D1), gb("Q e. %s" % D2), gb("T e. %s" % D3), gb("E e. KEx")
    s0 = cb.st("syl", [sQ, p.st("seqom0g", [seqd], "( Q e. %s -> %s = Q )" % (D2, YS("(/)")))], "%s = Q" % YS("(/)"))
    x0 = cb.st("syl2anc", [cb.st("3jca", [sS, sQ, sT], CTX), eK, p.st("kxt0r", [], "( ( %s /\\ E e. KEx ) -> %s = { Q } )" % (CTX, XT("(/)")))], "%s = { Q }" % XT("(/)"))
    qin = cb.st("eleqtrrd", [cb.st("syl", [sQ, p.st("snidg", [], "( Q e. %s -> Q e. { Q } )" % D2)], "Q e. { Q }"), x0], "Q e. %s" % XT("(/)"))
    b0 = cb.st("eqeltrd", [s0, qin], CL("(/)"))
    base = p.st("ex", [b0], PSI("(/)"))
    # step
    cs = Ctx(p, ((("j e. _om", PSI("j")), KXTSEQ_H), "suc j C_ N"))
    g = cs.get
    jo, sj = g("j e. _om"), g("suc j C_ N")
    sS, sQ, sT, eK, nO, kpE, hv = g("S e. %s" % D1), g("Q e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("N e. _om"), g(KPS("E", "N")), g(HV)
    jn = cs.st("syl", [sj, p.st("ax-mp", [p.st("vex", [], "j e. _V"), p.st("sucssel", [], "( j e. _V -> ( suc j C_ N -> j e. N ) )")], "( suc j C_ N -> j e. N )")], "j e. N")
    jsub = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "j C_ suc j")], "j C_ suc j"), sj], "j C_ N")
    ih = cs.st("mpd", [jsub, cs.st("mpd", [g(H), g(PSI("j"))], "( j C_ N -> %s )" % CL("j"))], CL("j"))
    # the recursion's step
    STEP2 = "( d' e. _om , e' e. _V |-> ( e' KCons ( H ` d' ) ) )"
    STj = "( %s KCons ( H ` j ) )" % YS("j")
    ss = cs.st("syl", [jo, p.st("seqomsuc", [seqd], "( j e. _om -> %s = ( j %s %s ) )" % (YS("suc j"), STEP, YS("j")))], "%s = ( j %s %s )" % (YS("suc j"), STEP, YS("j")))
    cbs = p.st("cbvmpov", [p.st("!cong", [], "( r' = d' -> ( y' KCons ( H ` r' ) ) = ( y' KCons ( H ` d' ) ) )"),
                           p.st("!cong", [], "( y' = e' -> ( y' KCons ( H ` d' ) ) = ( e' KCons ( H ` d' ) ) )")], "%s = %s" % (STEP, STEP2))
    R1 = "( e' KCons ( H ` j ) )"
    ov0 = p.st("ovmpog", [p.st("!cong", [], "( d' = j -> ( e' KCons ( H ` d' ) ) = %s )" % R1), p.st("!cong", [], "( e' = %s -> %s = %s )" % (YS("j"), R1, STj)), p.st("eqid", [], "%s = %s" % (STEP2, STEP2))],
               "( ( j e. _om /\\ %s e. _V /\\ %s e. _V ) -> ( j %s %s ) = %s )" % (YS("j"), STj, STEP2, YS("j"), STj))
    ov1 = cs.st("syl3anc", [jo, cs.st("a1i", [p.st("fvex", [], "%s e. _V" % YS("j"))], "%s e. _V" % YS("j")), cs.st("a1i", [p.st("ovex", [], "%s e. _V" % STj)], "%s e. _V" % STj), ov0],
                "( j %s %s ) = %s" % (STEP2, YS("j"), STj))
    ov2 = cs.st("eqtrd", [cs.st("a1i", [p.st("oveqi", [cbs], "( j %s %s ) = ( j %s %s )" % (STEP, YS("j"), STEP2, YS("j")))], "( j %s %s ) = ( j %s %s )" % (STEP, YS("j"), STEP2, YS("j"))), ov1],
                "( j %s %s ) = %s" % (STEP, YS("j"), STj))
    sse = cs.st("eqtrd", [ss, ov2], "%s = %s" % (YS("suc j"), STj))
    # the new value in its domain
    DOMg = lambda gg: "( %s i^i LW )" % KI_(DM("E", "j"), gg)
    vd = rsp_at(p, cs, "r", "j", "N", lambda r: "( H ` %s ) e. ( %s i^i LW )" % (r, KI_(DM("E", r), YS(r))), hv, jn)
    kps = cs.st("mpd", [kpE, cs.st("syl", [sj, p.st("ssralv", [], "( suc j C_ N -> ( %s -> %s ) )" % (KPS("E", "N"), KPS("E", "suc j")))], "( %s -> %s )" % (KPS("E", "N"), KPS("E", "suc j")))], KPS("E", "suc j"))
    IU_y = lambda gg: "U_ y e. %s { ( %s KCons y ) }" % (DOMg(gg), gg)
    IU_g = "U_ g e. %s %s" % (XT("j"), IU_y("g"))
    SNC = "( ( %s /\\ ( E e. KEx /\\ j e. _om /\\ %s ) ) -> %s = %s )" % (CTX, KPS("E", "suc j"), XT("suc j"), IU_g)
    sn = cs.st("syl2anc", [cs.st("3jca", [sS, sQ, sT], CTX), cs.st("3jca", [eK, jo, kps], "( E e. KEx /\\ j e. _om /\\ %s )" % KPS("E", "suc j")), p.st("kxtsnoc", [], SNC)],
               "%s = %s" % (XT("suc j"), IU_g))
    sB = p.st("ssiun2s", [p.st("!cong", [], "( y = ( H ` j ) -> { ( %s KCons y ) } = { %s } )" % (YS("j"), STj))], "( ( H ` j ) e. %s -> { %s } C_ %s )" % (DOMg(YS("j")), STj, IU_y(YS("j"))))
    sC = p.st("ssiun2s", [p.st("!cong", [], "( g = %s -> %s = %s )" % (YS("j"), IU_y("g"), IU_y(YS("j"))))], "( %s e. %s -> %s C_ %s )" % (YS("j"), XT("j"), IU_y(YS("j")), IU_g))
    sBC = cs.st("sstrd", [cs.st("syl", [vd, sB], "{ %s } C_ %s" % (STj, IU_y(YS("j")))), cs.st("syl", [ih, sC], "%s C_ %s" % (IU_y(YS("j")), IU_g))], "{ %s } C_ %s" % (STj, IU_g))
    stv = cs.st("a1i", [p.st("ovex", [], "%s e. _V" % STj)], "%s e. _V" % STj)
    sin = cs.st("sseldd", [sBC, cs.st("syl", [stv, p.st("snidg", [], "( %s e. _V -> %s e. { %s } )" % (STj, STj, STj))], "%s e. { %s }" % (STj, STj))], "%s e. %s" % (STj, IU_g))
    stp = cs.st("eleqtrrd", [cs.st("eqeltrd", [sse, sin], "%s e. %s" % (YS("suc j"), IU_g)), sn], CL("suc j"))
    s1 = p.st("ex", [stp], "( %s -> ( suc j C_ N -> %s ) )" % (tstr((("j e. _om", PSI("j")), KXTSEQ_H)), CL("suc j")))
    s2 = p.st("ex", [s1], "( ( j e. _om /\\ %s ) -> %s )" % (PSI("j"), PSI("suc j")))
    s3 = p.st("ex", [s2], "( j e. _om -> ( %s -> %s ) )" % (PSI("j"), PSI("suc j")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PSI("N"))
    c = Ctx(p, KXTSEQ_H)
    pn = c.st("syl", [c.get("N e. _om"), fin], PSI("N"))
    nn = c.st("a1i", [p.st("ssid", [], "N C_ N")], "N C_ N")
    c.st("mpd", [nn, c.st("mpd", [c.get(H), pn], "( N C_ N -> %s )" % CL("N"))], KXTSEQ_C)
    p.done()


if __name__ == "__main__":
    gen_kxtseq()
    open("k78a.msrc", "w").write("\n".join(kh.L) + "\n")
