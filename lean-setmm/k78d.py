#!/usr/bin/env python3
"""Step 4d (k78, fourth part): kxrv1, the value of the right side of rule
` J ` of a mutual block in v1, at any constant values ` X ` and valuation
` W ` : the minor premise ` ( W ` FK ) ` applied to the ` F ` fields and the
` G ` induction hypotheses' values, as one curried application to the
valuation ` YS ( G ) ` that conses the induction hypotheses' values onto any
` Y ` agreeing with ` W ` on the fields.  The fields before ` A ` have no
induction hypothesis and the recursive fields ` A +o r ` come last
( ` kmxrsuc ` , ` kiba ` , ` kiat ` , ` kawsnoc ` ; k44i's ` kmiorhs ` without
` IHV ` ).  Writes k78d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from karith import Arith
from k13b import KPS, up, rw, eq_sub
from k13c import AW, rsp_at
from k63a import D1, D2, D3
from k44i import XRm, MPR, X0R, TR, IHT, XS, APP, FK
from k41h import Fs
from k44e import kawext_at
del kh.L[:]

F = Fs("J")
KIg = lambda e, W, X: "( ( KI ` %s ) ` <. s , <. %s , %s >. >. )" % (e, W, X)
HI = "H"
STEP = "( r' e. _om , y' e. _V |-> ( y' KCons ( H ` r' ) ) )"
SEQ = "seqom ( %s , Y )" % STEP
YS = lambda r: "( %s ` %s )" % (SEQ, r)
FVY = "A. o e. %s ( Y ` o ) = ( W ` o )" % F
TRA = "A. e e. A %s" % TR("e")
TRR = "A. r e. G -. %s" % TR("( A +o r )")
IHK = "A. r e. G %s e. KEx" % IHT("( A +o r )")
HIH = "A. r e. G ( H ` r ) = %s" % KIg(IHT("( A +o r )"), "W", "X")
KXRV1_H = ((("s e. %s" % D1, "W e. %s" % D2, "X e. %s" % D3), ("Y e. %s" % D2, FVY, HIH)), (("A e. _om", "G e. _om", "( A +o G ) = %s" % F), (TRA, TRR, IHK)))
FW = "( W ` %s )" % FK
KXRV1_C = "%s = %s" % (KIg(XRm, "W", "X"), AW(FW, "( %s +o G )" % F, YS("G")))
assert XRm == XS(F)


def gen_kxrv1():
    p = P("kxrv1", "v1: the right side of rule ` J ` is the minor premise applied to the fields and the induction hypotheses' values of the recursive fields, which come last.")
    H = tstr(KXRV1_H)
    om = lambda x: "%s e. _om" % x
    seqd = p.st("eqid", [], "%s = %s" % (SEQ, SEQ))
    SEQR = XS("N")[len("( "):-len(" ` N )")]
    seqr = p.st("eqid", [], "%s = %s" % (SEQR, SEQR))
    c = Ctx(p, KXRV1_H)
    g = c.get
    sS, wD, xD, yD, fvy = g("s e. %s" % D1), g("W e. %s" % D2), g("X e. %s" % D3), g("Y e. %s" % D2), g(FVY)
    aO, rO, arF = g("A e. _om"), g("G e. _om"), g("( A +o G ) = %s" % F)
    fO = c.st("eqeltrrd", [arF, Arith(p, c, {"A": aO, "G": rO}).mem("( A +o G )")], om(F))
    SWX = "( s e. %s /\\ X e. %s )" % (D1, D3)
    swx = c.st("jca", [sS, xD], SWX)
    V3 = "( s e. %s /\\ W e. %s /\\ X e. %s )" % (D1, D2, D3)
    v3 = c.st("3jca", [sS, wD, xD], V3)
    # the value of X0R
    HD0 = "<. (/) , %s >." % FK
    BOD = lambda i_, r_: "%s = %s" % (KIg("( ( KBa ` <. %s , %s >. ) ` %s )" % (HD0, F, i_), r_, "X"), AW(KIg(HD0, r_, "X"), F, "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r_, i_)))
    assert X0R == "( ( KBa ` <. %s , %s >. ) ` (/) )" % (HD0, F)
    kb = p.st("kiba", [p.st("opex", [], "%s e. _V" % HD0)], "( %s e. _om -> ( ( s e. %s /\\ X e. %s ) -> A. i e. _om A. r e. %s %s ) )" % (F, D1, D3, D2, BOD("i", "r")))
    kb1 = c.st("sylc", [fO, swx, kb], "A. i e. _om A. r e. %s %s" % (D2, BOD("i", "r")))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    kb2 = c.st("sylc", [c.st("jca", [z0, wD], "( (/) e. _om /\\ W e. %s )" % D2), kb1,
                        p.st("rspc2v", [p.st("!cong", [], "( i = (/) -> ( %s <-> %s ) )" % (BOD("i", "r"), BOD("(/)", "r"))), p.st("!cong", [], "( r = W -> ( %s <-> %s ) )" % (BOD("(/)", "r"), BOD("(/)", "W")))],
                             "( ( (/) e. _om /\\ W e. %s ) -> ( A. i e. _om A. r e. %s %s -> %s ) )" % (D2, D2, BOD("i", "r"), BOD("(/)", "W")))], BOD("(/)", "W"))
    kt = c.st("syl", [v3, p.st("kibt", [p.st("ovex", [], "%s e. _V" % FK)], "( %s -> %s = %s )" % (V3, KIg(HD0, "W", "X"), FW))], "%s = %s" % (KIg(HD0, "W", "X"), FW))
    W0 = "( w e. _om |-> ( W ` ( (/) +o w ) ) )"
    x0a = c.st("eqtrd", [kb2, c.st("fveq2d", [c.st("opeq1d", [kt], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (KIg(HD0, "W", "X"), F, W0, FW, F, W0))],
                                          "%s = %s" % (AW(KIg(HD0, "W", "X"), F, W0), AW(FW, F, W0)))], "%s = %s" % (KIg(X0R, "W", "X"), AW(FW, F, W0)))
    w0D = c.st("syl2anc", [wD, z0, p.st("kshncl", [], "( ( W e. %s /\\ (/) e. _om ) -> %s e. %s )" % (D2, W0, D2))], "%s e. %s" % (W0, D2))
    cv = Ctx(p, (c.t, "a e. %s" % F))
    chv = [c.H, cv.H]
    aF = cv.get("a e. %s" % F)
    aO2 = cv.st("syl2anc", [aF, up(p, fO, om(F), chv), p.st("elnn", [], "( ( a e. %s /\\ %s e. _om ) -> a e. _om )" % (F, F))], "a e. _om")
    e1 = cv.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (W0, W0)), p.st("!cong", [], "( w = a -> ( W ` ( (/) +o w ) ) = ( W ` ( (/) +o a ) ) )"), aO2,
                           cv.st("a1i", [p.st("fvex", [], "( W ` ( (/) +o a ) ) e. _V")], "( W ` ( (/) +o a ) ) e. _V")], "( %s ` a ) = ( W ` ( (/) +o a ) )" % W0)
    e2 = cv.st("fveq2d", [cv.st("syl", [aO2, p.st("nna0r", [], "( a e. _om -> ( (/) +o a ) = a )")], "( (/) +o a ) = a")], "( W ` ( (/) +o a ) ) = ( W ` a )")
    e3 = rsp_at(p, cv, "o", "a", F, lambda o: "( Y ` %s ) = ( W ` %s )" % (o, o), up(p, fvy, FVY, chv), aF)
    ag = p.st("ralrimiva", [cv.st("eqtr4d", [cv.st("eqtrd", [e1, e2], "( %s ` a ) = ( W ` a )" % W0), e3], "( %s ` a ) = ( Y ` a )" % W0)], "( %s -> A. a e. %s ( %s ` a ) = ( Y ` a ) )" % (c.H, F, W0))
    ag2 = c.st("sylib", [ag, p.st("cbvralvw", [p.st("!cong", [], "( a = o -> ( ( %s ` a ) = ( Y ` a ) <-> ( %s ` o ) = ( Y ` o ) ) )" % (W0, W0))],
                                  "( A. a e. %s ( %s ` a ) = ( Y ` a ) <-> A. o e. %s ( %s ` o ) = ( Y ` o ) )" % (F, W0, F, W0))], "A. o e. %s ( %s ` o ) = ( Y ` o )" % (F, W0))
    fwV = c.st("a1i", [p.st("fvex", [], "%s e. _V" % FW)], "%s e. _V" % FW)
    x0b = kawext_at(p, c, F, fO, "Y", yD, FW, fwV, W0, w0D, ag2)
    x0 = c.st("eqtrd", [x0a, x0b], "%s = %s" % (KIg(X0R, "W", "X"), AW(FW, F, "Y")))
    xsr0 = c.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % X0R), p.st("seqom0g", [seqr], "( %s e. _V -> %s = %s )" % (X0R, XS("(/)"), X0R))], "%s = %s" % (XS("(/)"), X0R))],
                "%s = %s" % (XS("(/)"), X0R))
    # the fields before A
    CL1 = lambda m: "%s = %s" % (KIg(XS(m), "W", "X"), AW(FW, F, "Y"))
    PSI1 = lambda m: "( %s -> ( %s C_ A -> %s ) )" % (H, m, CL1(m))
    f1 = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI1("m"), PSI1(v))) for v in ("(/)", "j", "suc j", "A")]
    base1 = p.st("a1d", [c.st("eqtrd", [c.st("fveq1d", [c.st("fveq2d", [xsr0], "( KI ` %s ) = ( KI ` %s )" % (XS("(/)"), X0R))], "%s = %s" % (KIg(XS("(/)"), "W", "X"), KIg(X0R, "W", "X"))), x0], CL1("(/)"))],
                   PSI1("(/)"))
    cs = Ctx(p, ((("j e. _om", PSI1("j")), KXRV1_H), "suc j C_ A"))
    gs = cs.get
    jo, sj = gs("j e. _om"), gs("suc j C_ A")
    jn = cs.st("syl", [sj, p.st("ax-mp", [p.st("vex", [], "j e. _V"), p.st("sucssel", [], "( j e. _V -> ( suc j C_ A -> j e. A ) )")], "( suc j C_ A -> j e. A )")], "j e. A")
    jsub = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "j C_ suc j")], "j C_ suc j"), sj], "j C_ A")
    ih = cs.st("mpd", [jsub, cs.st("mpd", [gs(H), gs(PSI1("j"))], "( j C_ A -> %s )" % CL1("j"))], CL1("j"))
    TWj = "if ( %s , %s , %s )" % (TR("j"), XS("j"), APP(XS("j"), "j"))
    kx = cs.st("syl", [jo, p.st("kmxrsuc", [], "( j e. _om -> %s = %s )" % (XS("suc j"), TWj))], "%s = %s" % (XS("suc j"), TWj))
    trj = rsp_at(p, cs, "e", "j", "A", TR, gs(TRA), jn)
    xse = cs.st("eqtrd", [kx, cs.st("iftrued", [trj], "%s = %s" % (TWj, XS("j")))], "%s = %s" % (XS("suc j"), XS("j")))
    st1 = cs.st("eqtrd", [cs.st("fveq1d", [cs.st("fveq2d", [xse], "( KI ` %s ) = ( KI ` %s )" % (XS("suc j"), XS("j")))], "%s = %s" % (KIg(XS("suc j"), "W", "X"), KIg(XS("j"), "W", "X"))), ih], CL1("suc j"))
    s1 = p.st("ex", [st1], "( %s -> ( suc j C_ A -> %s ) )" % (tstr((("j e. _om", PSI1("j")), KXRV1_H)), CL1("suc j")))
    s2 = p.st("ex", [s1], "( ( j e. _om /\\ %s ) -> %s )" % (PSI1("j"), PSI1("suc j")))
    s3 = p.st("ex", [s2], "( j e. _om -> ( %s -> %s ) )" % (PSI1("j"), PSI1("suc j")))
    fin1 = p.st("finds", f1 + [base1, s3], "( A e. _om -> %s )" % PSI1("A"))
    pa = c.st("mpd", [c.st("a1i", [p.st("ssid", [], "A C_ A")], "A C_ A"), c.st("mpd", [g(H), c.st("syl", [aO, fin1], PSI1("A"))], "( A C_ A -> %s )" % CL1("A"))], CL1("A"))
    # the recursive fields
    AM = lambda m: "( A +o %s )" % m
    FM = lambda m: "( %s +o %s )" % (F, m)
    CL2 = lambda m: "( %s = %s /\\ %s e. %s )" % (KIg(XS(AM(m)), "W", "X"), AW(FW, FM(m), YS(m)), YS(m), D2)
    PSI2 = lambda m: "( %s -> ( %s C_ G -> %s ) )" % (H, m, CL2(m))
    f2 = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI2("m"), PSI2(v))) for v in ("(/)", "j", "suc j", "G")]
    cb = Ctx(p, (KXRV1_H, "(/) C_ G"))
    gb = cb.get
    hb = gb(H)
    pab = cb.st("syl", [hb, pa], CL1("A"))
    a0 = cb.st("syl", [gb("A e. _om"), p.st("nna0", [], "( A e. _om -> ( A +o (/) ) = A )")], "( A +o (/) ) = A")
    fO_b = cb.st("syl", [hb, fO], om(F))
    f0 = cb.st("syl", [fO_b, p.st("nna0", [], "( %s e. _om -> %s = %s )" % (F, FM("(/)"), F))], "%s = %s" % (FM("(/)"), F))
    y0 = cb.st("syl", [gb("Y e. %s" % D2), p.st("seqom0g", [seqd], "( Y e. %s -> %s = Y )" % (D2, YS("(/)")))], "%s = Y" % YS("(/)"))
    v0 = cb.st("eqtrd", [cb.st("fveq1d", [cb.st("fveq2d", [cb.st("fveq2d", [a0], "%s = %s" % (XS(AM("(/)")), XS("A")))], "( KI ` %s ) = ( KI ` %s )" % (XS(AM("(/)")), XS("A")))],
                                       "%s = %s" % (KIg(XS(AM("(/)")), "W", "X"), KIg(XS("A"), "W", "X"))), pab], "%s = %s" % (KIg(XS(AM("(/)")), "W", "X"), AW(FW, F, "Y")))
    a2 = cb.st("fveq2d", [cb.st("opeq2d", [cb.st("opeq12d", [f0, y0], "<. %s , %s >. = <. %s , Y >." % (FM("(/)"), YS("(/)"), F))], "<. %s , <. %s , %s >. >. = <. %s , <. %s , Y >. >." % (FW, FM("(/)"), YS("(/)"), FW, F))],
               "%s = %s" % (AW(FW, FM("(/)"), YS("(/)")), AW(FW, F, "Y")))
    b0 = cb.st("eqtr4d", [v0, a2], "%s = %s" % (KIg(XS(AM("(/)")), "W", "X"), AW(FW, FM("(/)"), YS("(/)"))))
    yd0 = cb.st("eqeltrd", [y0, gb("Y e. %s" % D2)], "%s e. %s" % (YS("(/)"), D2))
    base2 = p.st("ex", [cb.st("jca", [b0, yd0], CL2("(/)"))], PSI2("(/)"))
    cs = Ctx(p, ((("j e. _om", PSI2("j")), KXRV1_H), "suc j C_ G"))
    gs = cs.get
    hs = gs(H)
    jo, sj = gs("j e. _om"), gs("suc j C_ G")
    jn = cs.st("syl", [sj, p.st("ax-mp", [p.st("vex", [], "j e. _V"), p.st("sucssel", [], "( j e. _V -> ( suc j C_ G -> j e. G ) )")], "( suc j C_ G -> j e. G )")], "j e. G")
    jsub = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "j C_ suc j")], "j C_ suc j"), sj], "j C_ G")
    ih = cs.st("mpd", [jsub, cs.st("mpd", [hs, gs(PSI2("j"))], "( j C_ G -> %s )" % CL2("j"))], CL2("j"))
    ihv = cs.st("simpld", [ih], "%s = %s" % (KIg(XS(AM("j")), "W", "X"), AW(FW, FM("j"), YS("j"))))
    ihd = cs.st("simprd", [ih], "%s e. %s" % (YS("j"), D2))
    aOs, fOs = gs("A e. _om"), cs.st("syl", [hs, fO], om(F))
    AS = Arith(p, cs, {"A": aOs, "j": jo, F: fOs})
    ajO = AS.mem(AM("j"))
    as1 = AS.eq(AM("suc j"), "suc %s" % AM("j"))
    TWj = "if ( %s , %s , %s )" % (TR(AM("j")), XS(AM("j")), APP(XS(AM("j")), AM("j")))
    kx = cs.st("syl", [ajO, p.st("kmxrsuc", [], "( %s e. _om -> %s = %s )" % (AM("j"), XS("suc %s" % AM("j")), TWj))], "%s = %s" % (XS("suc %s" % AM("j")), TWj))
    ntr = rsp_at(p, cs, "r", "j", "G", lambda r: "-. %s" % TR(AM(r)), gs(TRR), jn)
    xs2 = cs.st("eqtrd", [kx, cs.st("iffalsed", [ntr], "%s = %s" % (TWj, APP(XS(AM("j")), AM("j"))))], "%s = %s" % (XS("suc %s" % AM("j")), APP(XS(AM("j")), AM("j"))))
    xs3 = cs.st("eqtrd", [cs.st("fveq2d", [as1], "%s = %s" % (XS(AM("suc j")), XS("suc %s" % AM("j")))), xs2], "%s = %s" % (XS(AM("suc j")), APP(XS(AM("j")), AM("j"))))
    sv3 = cs.st("3jca", [gs("s e. %s" % D1), gs("W e. %s" % D2), gs("X e. %s" % D3)], V3)
    IHj = IHT(AM("j"))
    ka = cs.st("syl", [sv3, p.st("kiat", [p.st("fvex", [], "%s e. _V" % XS(AM("j"))), p.st("fvex", [], "%s e. _V" % IHj)],
                                 "( %s -> %s = ( %s \" { %s } ) )" % (V3, KIg(APP(XS(AM("j")), AM("j")), "W", "X"), KIg(XS(AM("j")), "W", "X"), KIg(IHj, "W", "X")))],
               "%s = ( %s \" { %s } )" % (KIg(APP(XS(AM("j")), AM("j")), "W", "X"), KIg(XS(AM("j")), "W", "X"), KIg(IHj, "W", "X")))
    HJ_ = "( H ` j )"
    hi = rsp_at(p, cs, "r", "j", "G", lambda r: "( H ` %s ) = %s" % (r, KIg(IHT(AM(r)), "W", "X")), gs(HIH), jn)
    ihK = rsp_at(p, cs, "r", "j", "G", lambda r: "%s e. KEx" % IHT(AM(r)), gs(IHK), jn)
    hiL = cs.st("eqeltrd", [hi, cs.st("syl2anc", [ihK, sv3, p.st("kilw", [], "( ( %s e. KEx /\\ %s ) -> %s e. LW )" % (IHj, V3, KIg(IHj, "W", "X")))], "%s e. LW" % KIg(IHj, "W", "X"))], "%s e. LW" % HJ_)
    # the valuation's step
    STEP2 = "( d' e. _om , e' e. _V |-> ( e' KCons ( H ` d' ) ) )"
    STj = "( %s KCons %s )" % (YS("j"), HJ_)
    ss = cs.st("syl", [jo, p.st("seqomsuc", [seqd], "( j e. _om -> %s = ( j %s %s ) )" % (YS("suc j"), STEP, YS("j")))], "%s = ( j %s %s )" % (YS("suc j"), STEP, YS("j")))
    cbs = p.st("cbvmpov", [p.st("!cong", [], "( r' = d' -> ( y' KCons ( H ` r' ) ) = ( y' KCons ( H ` d' ) ) )"),
                           p.st("!cong", [], "( y' = e' -> ( y' KCons ( H ` d' ) ) = ( e' KCons ( H ` d' ) ) )")], "%s = %s" % (STEP, STEP2))
    R1 = "( e' KCons %s )" % HJ_
    ov0 = p.st("ovmpog", [p.st("!cong", [], "( d' = j -> ( e' KCons ( H ` d' ) ) = %s )" % R1), p.st("!cong", [], "( e' = %s -> %s = %s )" % (YS("j"), R1, STj)), p.st("eqid", [], "%s = %s" % (STEP2, STEP2))],
               "( ( j e. _om /\\ %s e. _V /\\ %s e. _V ) -> ( j %s %s ) = %s )" % (YS("j"), STj, STEP2, YS("j"), STj))
    ov1 = cs.st("syl3anc", [jo, cs.st("a1i", [p.st("fvex", [], "%s e. _V" % YS("j"))], "%s e. _V" % YS("j")), cs.st("a1i", [p.st("ovex", [], "%s e. _V" % STj)], "%s e. _V" % STj), ov0],
                "( j %s %s ) = %s" % (STEP2, YS("j"), STj))
    ov2 = cs.st("eqtrd", [cs.st("a1i", [p.st("oveqi", [cbs], "( j %s %s ) = ( j %s %s )" % (STEP, YS("j"), STEP2, YS("j")))], "( j %s %s ) = ( j %s %s )" % (STEP, YS("j"), STEP2, YS("j"))), ov1],
                "( j %s %s ) = %s" % (STEP, YS("j"), STj))
    ys = cs.st("eqtrd", [ss, ov2], "%s = %s" % (YS("suc j"), STj))
    ysD = cs.st("eqeltrd", [ys, cs.st("syl2anc", [ihd, hiL, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (YS("j"), D2, HJ_, STj, D2))], "%s e. %s" % (STj, D2))],
                "%s e. %s" % (YS("suc j"), D2))
    # kawsnoc
    fjO = AS.mem(FM("j"))
    fwV = cs.st("a1i", [p.st("fvex", [], "%s e. _V" % FW)], "%s e. _V" % FW)
    SH = "( v e. _om |-> ( %s ` suc v ) )" % YS("suc j")
    KS = "%s = ( %s \" { ( %s ` (/) ) } )" % (AW(FW, "suc %s" % FM("j"), YS("suc j")), AW(FW, FM("j"), SH), YS("suc j"))
    ksn = cs.st("syl3anc", [fwV, fjO, ysD, p.st("kawsnoc", [], "( ( %s e. _V /\\ %s e. _om /\\ %s e. %s ) -> %s )" % (FW, FM("j"), YS("suc j"), D2, KS))], KS)
    SH2 = "( v e. _om |-> ( %s ` suc v ) )" % STj
    sh1, _ = eq_sub(p, cs, ys, YS("suc j"), STj, SH)
    cvv = Ctx(p, (cs.t, "v e. _om"))
    chv2 = [cs.H, cvv.H]
    L2 = lambda lab, st: up(p, lab, st, chv2)
    kv = cvv.st("syl3anc", [L2(cs.st("a1i", [p.st("fvex", [], "%s e. _V" % YS("j"))], "%s e. _V" % YS("j")), "%s e. _V" % YS("j")), L2(cs.st("elexd", [hiL], "%s e. _V" % HJ_), "%s e. _V" % HJ_),
                            cvv.get("v e. _om"), p.st("kconsvs", [], "( ( %s e. _V /\\ %s e. _V /\\ v e. _om ) -> ( %s ` suc v ) = ( %s ` v ) )" % (YS("j"), HJ_, STj, YS("j")))],
                 "( %s ` suc v ) = ( %s ` v )" % (STj, YS("j")))
    sh2 = cs.st("mpteq2dva", [kv], "%s = ( v e. _om |-> ( %s ` v ) )" % (SH2, YS("j")))
    yfn = cs.st("ffnd", [cs.st("syl", [ihd, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (YS("j"), D2, YS("j")))], "%s : _om --> LW" % YS("j"))], "%s Fn _om" % YS("j"))
    y5 = cs.st("sylib", [yfn, p.st("dffn5", [], "( %s Fn _om <-> %s = ( v e. _om |-> ( %s ` v ) ) )" % (YS("j"), YS("j"), YS("j")))], "%s = ( v e. _om |-> ( %s ` v ) )" % (YS("j"), YS("j")))
    sheq = cs.st("eqtr4d", [cs.st("eqtrd", [sh1, sh2], "%s = ( v e. _om |-> ( %s ` v ) )" % (SH, YS("j"))), y5], "%s = %s" % (SH, YS("j")))
    z0e = cs.st("eqtrd", [cs.st("fveq1d", [ys], "( %s ` (/) ) = ( %s ` (/) )" % (YS("suc j"), STj)),
                          cs.st("syl2anc", [cs.st("a1i", [p.st("fvex", [], "%s e. _V" % YS("j"))], "%s e. _V" % YS("j")), cs.st("elexd", [hiL], "%s e. _V" % HJ_),
                                            p.st("kconsv0", [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s ` (/) ) = %s )" % (YS("j"), HJ_, STj, HJ_))], "( %s ` (/) ) = %s" % (STj, HJ_))],
                 "( %s ` (/) ) = %s" % (YS("suc j"), HJ_))
    k2 = cs.st("eqtrd", [ksn, cs.st("imaeq12d", [cs.st("fveq2d", [cs.st("opeq2d", [cs.st("opeq2d", [sheq], "<. %s , %s >. = <. %s , %s >." % (FM("j"), SH, FM("j"), YS("j")))],
                                                                               "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (FW, FM("j"), SH, FW, FM("j"), YS("j")))],
                                                              "%s = %s" % (AW(FW, FM("j"), SH), AW(FW, FM("j"), YS("j")))), cs.st("sneqd", [z0e], "{ ( %s ` (/) ) } = { %s }" % (YS("suc j"), HJ_))],
                                         "( %s \" { ( %s ` (/) ) } ) = ( %s \" { %s } )" % (AW(FW, FM("j"), SH), YS("suc j"), AW(FW, FM("j"), YS("j")), HJ_))],
               "%s = ( %s \" { %s } )" % (AW(FW, "suc %s" % FM("j"), YS("suc j")), AW(FW, FM("j"), YS("j")), HJ_))
    fs = AS.eq(FM("suc j"), "suc %s" % FM("j"))
    k3 = cs.st("eqtrd", [cs.st("fveq2d", [cs.st("opeq2d", [cs.st("opeq1d", [fs], "<. %s , %s >. = <. suc %s , %s >." % (FM("suc j"), YS("suc j"), FM("j"), YS("suc j")))],
                                                       "<. %s , <. %s , %s >. >. = <. %s , <. suc %s , %s >. >." % (FW, FM("suc j"), YS("suc j"), FW, FM("j"), YS("suc j")))],
                                      "%s = %s" % (AW(FW, FM("suc j"), YS("suc j")), AW(FW, "suc %s" % FM("j"), YS("suc j")))), k2],
               "%s = ( %s \" { %s } )" % (AW(FW, FM("suc j"), YS("suc j")), AW(FW, FM("j"), YS("j")), HJ_))
    lv = cs.st("eqtrd", [cs.st("eqtrd", [cs.st("fveq1d", [cs.st("fveq2d", [xs3], "( KI ` %s ) = ( KI ` %s )" % (XS(AM("suc j")), APP(XS(AM("j")), AM("j"))))],
                                                       "%s = %s" % (KIg(XS(AM("suc j")), "W", "X"), KIg(APP(XS(AM("j")), AM("j")), "W", "X"))), ka],
                                      "%s = ( %s \" { %s } )" % (KIg(XS(AM("suc j")), "W", "X"), KIg(XS(AM("j")), "W", "X"), KIg(IHj, "W", "X"))),
                         cs.st("imaeq12d", [ihv, cs.st("sneqd", [cs.st("eqcomd", [hi], "%s = %s" % (KIg(IHj, "W", "X"), HJ_))], "{ %s } = { %s }" % (KIg(IHj, "W", "X"), HJ_))],
                               "( %s \" { %s } ) = ( %s \" { %s } )" % (KIg(XS(AM("j")), "W", "X"), KIg(IHj, "W", "X"), AW(FW, FM("j"), YS("j")), HJ_))],
               "%s = ( %s \" { %s } )" % (KIg(XS(AM("suc j")), "W", "X"), AW(FW, FM("j"), YS("j")), HJ_))
    stv = cs.st("eqtr4d", [lv, k3], "%s = %s" % (KIg(XS(AM("suc j")), "W", "X"), AW(FW, FM("suc j"), YS("suc j"))))
    st2 = cs.st("jca", [stv, ysD], CL2("suc j"))
    t1 = p.st("ex", [st2], "( %s -> ( suc j C_ G -> %s ) )" % (tstr((("j e. _om", PSI2("j")), KXRV1_H)), CL2("suc j")))
    t2 = p.st("ex", [t1], "( ( j e. _om /\\ %s ) -> %s )" % (PSI2("j"), PSI2("suc j")))
    t3 = p.st("ex", [t2], "( j e. _om -> ( %s -> %s ) )" % (PSI2("j"), PSI2("suc j")))
    fin2 = p.st("finds", f2 + [base2, t3], "( G e. _om -> %s )" % PSI2("G"))
    cr = c.st("mpd", [c.st("a1i", [p.st("ssid", [], "G C_ G")], "G C_ G"), c.st("mpd", [g(H), c.st("syl", [rO, fin2], PSI2("G"))], "( G C_ G -> %s )" % CL2("G"))], CL2("G"))
    crv = c.st("simpld", [cr], "%s = %s" % (KIg(XS(AM("G")), "W", "X"), AW(FW, FM("G"), YS("G"))))
    xr, _ = rw(p, c, crv, "%s = %s" % (KIg(XS(AM("G")), "W", "X"), AW(FW, FM("G"), YS("G"))), arF, AM("G"), F)
    c.st("eqtrd", [c.st("eqidd", [], "%s = %s" % (KIg(XRm, "W", "X"), KIg(XRm, "W", "X"))), xr], KXRV1_C)
    p.done()


if __name__ == "__main__":
    gen_kxrv1()
    open("k78d.msrc", "w").write("\n".join(kh.L) + "\n")
