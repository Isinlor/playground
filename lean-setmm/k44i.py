#!/usr/bin/env python3
"""Step 4c, M5 (k44, ninth part): the right side of rule ` J ` of a mutual
block at a valuation ` W ` (k30i for a mutual block).  ` kmxrsuc ` : one
step of the ` seqom ` of the right side's body; ` kmiorhs ` : by induction
along the fields in step with the ` seqom ` ` IAS ` of the recursor's value
from a valuation ` X ` of the field binders that agrees with ` W ` on the
fields, the value of the right side's body is the minor premise's value
applied to ` fJ + NRV ` values of ` IAS ` , given that the tests for an
induction hypothesis agree and that each induction hypothesis's value is the
value of the recursor's step for that field.  The right side's body ` XRm `
is read off ` kmrhval ` 's value with k44b's telescope at the maps ` MTF ` ,
` MNRF ` .  Writes k44i.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from kasm import tinst
from k13b import D1, D2, D3, trep, up
from k13c import AW, ral_intro, rsp_at
from k16a import RC
from k16c import KIl
import k16d as V
from k16d import elnn_l, fvmpt_at
import k41h as H
from k41h import Mm, Fs, SQF, RR, STEPF, NOREC, S0, B0
from k41g import MTF, MNRF
from k42a import RRd, SQd
import k42f
from k42f import IAS, IHV
from k28i import rwb
import k44a
import k44b
from k30e import kawext_at

fJ = Fs("J")


def _xrm():
    pre, suf = "( ( KPl ` ", " ) ` %s )" % k44b.NL
    RH = k44a.RHm
    assert RH.startswith(pre) and RH.endswith(suf)
    X = RH[len(pre):-len(suf)]
    a, b = tinst(k44b.TEL("@"), {"H": MTF, "G": MNRF}).split("@")
    assert X.startswith(a) and X.endswith(b)
    return X[len(a):-len(b)]


XRm = _xrm()


def _match(t, i):
    d = 0
    for j in range(i, len(t)):
        if t[j] in ("(", "<.", "{"):
            d += 1
        elif t[j] in (")", ">.", "}"):
            d -= 1
        if d == 0:
            return j
    raise ValueError


def _top_split(t):
    out, d, cur = [], 0, []
    for tk in t:
        if tk in ("(", "<.", "{"):
            d += 1
        elif tk in (")", ">.", "}"):
            d -= 1
        if tk == "," and d == 0:
            out.append(cur)
            cur = []
        else:
            cur.append(tk)
    out.append(cur)
    return [" ".join(x) for x in out]


def _parts():
    X = XRm.split()
    assert X[:3] == ["(", "seqom", "("]
    j = _match(X, 2)
    mp, x0 = _top_split(X[3:j])
    assert " ".join(X[j + 1:]) == "` %s )" % fJ
    hd = "( e e. _om , w e. _V |-> "
    assert mp.startswith(hd) and mp.endswith(" )")
    body = mp[len(hd):-2].split()
    assert body[:2] == ["if", "("] and _match(body, 1) == len(body) - 1
    tr, w_, ap = _top_split(body[2:-1])
    assert w_ == "w"
    a = ap.split()
    assert a[:4] == ["<.", "3o", ",", "<."] and a[4:6] == ["w", ","] and a[-2:] == [">.", ">."]
    iht = " ".join(a[6:-2])
    return mp, x0, tr, iht


MPR, X0R, TRe, IHTe = _parts()


TR = lambda x: trep(TRe, "e", x)


IHT = lambda x: trep(IHTe, "e", x)


SEQR = "seqom ( %s , %s )" % (MPR, X0R)


XS = lambda m: "( %s ` %s )" % (SEQR, m)


APP = lambda w, x: "<. 3o , <. %s , %s >. >." % (w, IHT(x))


FK = "( %s +o ( KSb ` <. %s , suc J >. ) )" % (fJ, Mm)


MINt = "<. (/) , %s >." % FK


FKV = "( W ` %s )" % FK


WG = lambda e: KIl(e, "W", "S", "U")


Y0 = "( w e. _om |-> ( W ` ( (/) +o w ) ) )"


def gen_kmxrsuc():
    p = P("kmxrsuc", "One step of the chain of the right side of rule ` J ` : a field with an induction hypothesis applies the chain to it.")
    Tw = lambda b: "if ( %s , %s , %s )" % (TR("N"), b, APP(b, "N"))
    St = lambda e, b: "if ( %s , %s , <. 3o , <. %s , %s >. >. )" % (TR(e), b, b, IHT(e))
    TW = lambda x, t: "( N e. _om -> ( N %s %s ) = %s )" % (MPR, x, t)
    sq = p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SEQR, SEQR))], "( N e. _om -> %s = ( N %s %s ) )" % (XS("suc N"), MPR, XS("N")))
    ow = p.st("ovmpog", [p.st("!cong", [], "( e = N -> %s = %s )" % (St("e", "w"), St("N", "w"))),
                         p.st("!cong", [], "( w = v -> %s = %s )" % (St("N", "w"), Tw("v"))), p.st("eqid", [], "%s = %s" % (MPR, MPR))],
              "( ( N e. _om /\\ v e. _V /\\ %s e. _V ) -> ( N %s v ) = %s )" % (Tw("v"), MPR, Tw("v")))
    ex = p.st("ifex", [p.st("vex", [], "v e. _V"), p.st("opex", [], "%s e. _V" % APP("v", "N"))], "%s e. _V" % Tw("v"))
    tw = p.st("mp3an23", [p.st("vex", [], "v e. _V"), ex, ow], TW("v", Tw("v")))
    tz = p.st("vtoclg", [p.st("!cong", [], "( v = %s -> ( %s <-> %s ) )" % (XS("N"), TW("v", Tw("v")), TW(XS("N"), Tw(XS("N"))))), tw],
              "( %s e. _V -> %s )" % (XS("N"), TW(XS("N"), Tw(XS("N")))))
    tz2 = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % XS("N")), tz], TW(XS("N"), Tw(XS("N"))))
    c = Ctx(p, "N e. _om")
    nO = c.get("N e. _om")
    c.st("eqtrd", [c.st("syl", [nO, sq], "%s = ( N %s %s )" % (XS("suc N"), MPR, XS("N"))), c.st("syl", [nO, tz2], "( N %s %s ) = %s" % (MPR, XS("N"), Tw(XS("N"))))],
         "%s = %s" % (XS("suc N"), Tw(XS("N"))))
    p.done()


SRU = "( S e. %s /\\ W e. %s /\\ U e. %s )" % (D1, D2, D3)


FVW = "A. o e. %s ( X ` o ) = ( W ` o )" % fJ


CTXa_t = (("S e. %s" % D1, "W e. %s" % D2, "U e. %s" % D3), ("%s e. _om" % fJ, "X e. %s" % D2, FVW))


NMQ = lambda m: "A. t e. %s ( %s <-> %s )" % (m, TR("t"), NOREC("J", "t"))


IHB = lambda e: "( -. %s -> ( %s = %s /\\ %s e. LW ) )" % (NOREC("J", e), WG(IHT(e)), IHV(e, IAS(e)), IHV(e, IAS(e)))


IHQ = lambda m: "A. t e. %s %s" % (m, IHB("t"))


CL = lambda m: "( %s = %s /\\ %s e. %s /\\ %s e. _om )" % (WG(XS(m)), AW(FKV, "( %s +o %s )" % (fJ, RR("J", m)), IAS(m)), IAS(m), D2, RR("J", m))


PH = lambda m: "( ( %s /\\ ( %s /\\ %s ) ) -> %s )" % (tstr(CTXa_t), NMQ(m), IHQ(m), CL(m))


NRV = RRd("D", "J", fJ)


KIORHS_H = (CTXa_t, ("D e. _V", "J e. _om"), (NMQ(fJ), IHQ(fJ)))


KIORHS_C = "%s = %s" % (WG(XRm), AW(FKV, "( %s +o %s )" % (fJ, NRV), IAS(fJ)))


def gen_kmiorhs():
    p = P("kmiorhs", "The right side's body of rule ` J ` at a valuation ` W ` : the value of the minor premise of constructor ` J ` applied to ` fJ + NRV ` values of the "
          "valuation of the induction hypotheses' binders built from a valuation ` X ` of the field binders that agrees with ` W ` on the fields, when the tests for an "
          "induction hypothesis agree and each induction hypothesis's value is the recursor's step for its field.")
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "a", "suc a", fJ)]
    CTXa = tstr(CTXa_t)
    # ---- base
    c0 = Ctx(p, (CTXa_t, (NMQ("(/)"), IHQ("(/)"))))
    g = c0.get
    sS, sW, sU, sF, sX, fvw = [g(x) for x in ("S e. %s" % D1, "W e. %s" % D2, "U e. %s" % D3, "%s e. _om" % fJ, "X e. %s" % D2, FVW)]
    xs0 = c0.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % X0R), p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQR, SEQR))], "( %s e. _V -> %s = %s )" % (X0R, XS("(/)"), X0R))],
                              "%s = %s" % (XS("(/)"), X0R))], "%s = %s" % (XS("(/)"), X0R))
    z0 = c0.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    krb = V.kiba_inst(p, c0, MINt, p.st("opex", [], "%s e. _V" % MINt), fJ, sF, "(/)", z0, "W", sW, t="U")
    sru = c0.st("3jca", [sS, sW, sU], SRU)
    kbt = c0.st("syl", [sru, p.st("kibt", [p.st("ovex", [], "%s e. _V" % FK)], "( %s -> %s = %s )" % (SRU, WG(MINt), FKV))], "%s = %s" % (WG(MINt), FKV))
    rb1 = c0.st("eqtrd", [krb, c0.st("fveq2d", [c0.st("opeq1d", [kbt], "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (WG(MINt), fJ, Y0, FKV, fJ, Y0))],
                                     "%s = %s" % (AW(WG(MINt), fJ, Y0), AW(FKV, fJ, Y0)))], "%s = %s" % (WG(X0R), AW(FKV, fJ, Y0)))
    wx0 = c0.st("eqtrd", [c0.st("fveq1d", [c0.st("fveq2d", [xs0], "( KI ` %s ) = ( KI ` %s )" % (XS("(/)"), X0R))], "%s = %s" % (WG(XS("(/)")), WG(X0R))), rb1],
                "%s = %s" % (WG(XS("(/)")), AW(FKV, fJ, Y0)))
    y0D = c0.st("syl2anc", [sW, z0, p.st("kshncl", [], "( ( W e. %s /\\ (/) e. _om ) -> %s e. %s )" % (D2, Y0, D2))], "%s e. %s" % (Y0, D2))

    def pxy(c2):
        ch = [c0.H, c2.H]
        cl = c2.get("c e. %s" % fJ)
        co = elnn_l(p, c2, "c", cl, fJ, up(p, sF, "%s e. _om" % fJ, ch))
        a1 = rsp_at(p, c2, "o", "c", fJ, lambda o: "( X ` %s ) = ( W ` %s )" % (o, o), up(p, fvw, FVW, ch), cl)
        a2 = c2.st("eqtrd", [fvmpt_at(p, c2, "w", Y0, lambda w: "( W ` ( (/) +o %s ) )" % w, "c", co, p.st("fvex", [], "( W ` ( (/) +o c ) ) e. _V")),
                             c2.st("fveq2d", [c2.st("syl", [co, p.st("nna0r", [], "( c e. _om -> ( (/) +o c ) = c )")], "( (/) +o c ) = c")], "( W ` ( (/) +o c ) ) = ( W ` c )")], "( %s ` c ) = ( W ` c )" % Y0)
        return c2.st("eqtr4d", [a1, a2], "( X ` c ) = ( %s ` c )" % Y0)
    xy = ral_intro(p, c0, "o", "c", fJ, lambda o: "( X ` %s ) = ( %s ` %s )" % (o, Y0, o), pxy)
    fkv = c0.st("a1i", [p.st("fvex", [], "%s e. _V" % FKV)], "%s e. _V" % FKV)
    kx = kawext_at(p, c0, fJ, sF, Y0, y0D, FKV, fkv, "X", sX, xy)
    w1 = c0.st("eqtr4d", [wx0, kx], "%s = %s" % (WG(XS("(/)")), AW(FKV, fJ, "X")))
    s0b = c0.st("a1i", [p.st("ax-mp", [p.st("opex", [], "%s e. _V" % S0), p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (H.SEQF("J"), H.SEQF("J")))], "( %s e. _V -> %s = %s )" % (S0, SQF("J", "(/)"), S0))],
                              "%s = %s" % (SQF("J", "(/)"), S0))], "%s = %s" % (SQF("J", "(/)"), S0))
    o1 = c0.st("a1i", [p.st("op1st", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % B0)], "( 1st ` %s ) = (/)" % S0)], "( 1st ` %s ) = (/)" % S0)
    rr0 = c0.st("eqtrd", [c0.st("fveq2d", [s0b], "%s = ( 1st ` %s )" % (RR("J", "(/)"), S0)), o1], "%s = (/)" % RR("J", "(/)"))
    i0 = c0.st("syl", [c0.st("elexd", [sX], "X e. _V"), p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (k42f.SEQI, k42f.SEQI))], "( X e. _V -> %s = X )" % IAS("(/)"))], "%s = X" % IAS("(/)"))
    fa0 = c0.st("eqtrd", [c0.st("oveq2d", [rr0], "( %s +o %s ) = ( %s +o (/) )" % (fJ, RR("J", "(/)"), fJ)), c0.st("syl", [sF, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (fJ, fJ, fJ))], "( %s +o (/) ) = %s" % (fJ, fJ))],
                 "( %s +o %s ) = %s" % (fJ, RR("J", "(/)"), fJ))
    A0 = AW(FKV, "( %s +o %s )" % (fJ, RR("J", "(/)")), IAS("(/)"))
    A1 = AW(FKV, fJ, IAS("(/)"))
    e1 = c0.st("syl", [fa0, p.st("!cong", [], "( ( %s +o %s ) = %s -> %s = %s )" % (fJ, RR("J", "(/)"), fJ, A0, A1))], "%s = %s" % (A0, A1))
    e2 = c0.st("syl", [i0, p.st("!cong", [], "( %s = X -> %s = %s )" % (IAS("(/)"), A1, AW(FKV, fJ, "X")))], "%s = %s" % (A1, AW(FKV, fJ, "X")))
    b1 = c0.st("eqtr4d", [w1, c0.st("eqtrd", [e1, e2], "%s = %s" % (A0, AW(FKV, fJ, "X")))], "%s = %s" % (WG(XS("(/)")), A0))
    b2 = c0.st("eqeltrd", [i0, sX], "%s e. %s" % (IAS("(/)"), D2))
    b3 = c0.st("eqeltrd", [rr0, z0], "%s e. _om" % RR("J", "(/)"))
    base = c0.st("3jca", [b1, b2, b3], CL("(/)"))
    # ---- step
    c = Ctx(p, (("a e. _om", PH("a")), (CTXa_t, (NMQ("suc a"), IHQ("suc a")))))
    ch = [c.H]
    g = c.get
    sa, ph = g("a e. _om"), g(PH("a"))
    sS, sW, sU, sF, sX, fvw = [g(x) for x in ("S e. %s" % D1, "W e. %s" % D2, "U e. %s" % D3, "%s e. _om" % fJ, "X e. %s" % D2, FVW)]
    nm1, ih1 = g(NMQ("suc a")), g(IHQ("suc a"))
    ssn = p.st("sssucid", [], "a C_ suc a")

    def shrink(lab, Q):
        im = p.st("ax-mp", [ssn, p.st("ssralv", [], "( a C_ suc a -> ( %s -> %s ) )" % (Q("suc a"), Q("a")))], "( %s -> %s )" % (Q("suc a"), Q("a")))
        return c.st("mpd", [lab, c.st("a1i", [im], "( %s -> %s )" % (Q("suc a"), Q("a")))], Q("a"))
    nma, iha = shrink(nm1, NMQ), shrink(ih1, IHQ)
    ctx = c.st("jca", [c.st("3jca", [sS, sW, sU], tstr(CTXa_t[0])), c.st("3jca", [sF, sX, fvw], tstr(CTXa_t[1]))], CTXa)
    ihn = c.st("mpd", [c.st("jca", [ctx, c.st("jca", [nma, iha], "( %s /\\ %s )" % (NMQ("a"), IHQ("a")))], "( %s /\\ ( %s /\\ %s ) )" % (CTXa, NMQ("a"), IHQ("a"))), ph], CL("a"))
    WA = "%s = %s" % (WG(XS("a")), AW(FKV, "( %s +o %s )" % (fJ, RR("J", "a")), IAS("a")))
    wa = c.st("simp1d", [ihn], WA)
    iaD = c.st("simp2d", [ihn], "%s e. %s" % (IAS("a"), D2))
    rra = c.st("simp3d", [ihn], "%s e. _om" % RR("J", "a"))
    asn = c.st("syl", [sa, p.st("sucidg", [], "( a e. _om -> a e. suc a )")], "a e. suc a")
    nmA = rsp_at(p, c, "t", "a", "suc a", lambda e: "( %s <-> %s )" % (TR(e), NOREC("J", e)), nm1, asn)
    ihA = rsp_at(p, c, "t", "a", "suc a", IHB, ih1, asn)
    Tx = "if ( %s , %s , %s )" % (TR("a"), XS("a"), APP(XS("a"), "a"))
    xsu = c.st("syl", [sa, p.st("kmxrsuc", [], "( a e. _om -> %s = %s )" % (XS("suc a"), Tx))], "%s = %s" % (XS("suc a"), Tx))
    Sn = SQF("J", "a")
    St = STEPF("J", "a", Sn, "m'")
    fs = c.st("syl", [sa, p.st("kmseqfs", [], "( a e. _om -> %s = %s )" % (SQF("J", "suc a"), St))], "%s = %s" % (SQF("J", "suc a"), St))
    Bn = IAS("a")
    Vn = IHV("a", Bn)
    Ti = "if ( %s , %s , ( %s KCons %s ) )" % (NOREC("J", "a"), Bn, Bn, Vn)
    ia = c.st("syl", [sa, p.st("kmiassuc", [], "( a e. _om -> %s = %s )" % (IAS("suc a"), Ti))], "%s = %s" % (IAS("suc a"), Ti))
    # case 1: no induction hypothesis
    c1 = Ctx(p, (c.t, NOREC("J", "a")))
    ch1 = [c.H, c1.H]
    U1 = lambda lab, s_: up(p, lab, s_, ch1)
    nr1 = c1.get(NOREC("J", "a"))
    tr1 = c1.st("mpbird", [nr1, U1(nmA, "( %s <-> %s )" % (TR("a"), NOREC("J", "a")))], TR("a"))
    ex1 = c1.st("eqtrd", [U1(xsu, "%s = %s" % (XS("suc a"), Tx)), c1.st("syl", [tr1, p.st("iftrue", [], "( %s -> %s = %s )" % (TR("a"), Tx, XS("a")))], "%s = %s" % (Tx, XS("a")))], "%s = %s" % (XS("suc a"), XS("a")))
    es1 = c1.st("eqtrd", [U1(fs, "%s = %s" % (SQF("J", "suc a"), St)), c1.st("syl", [nr1, p.st("iftrue", [], "( %s -> %s = %s )" % (NOREC("J", "a"), St, Sn))], "%s = %s" % (St, Sn))], "%s = %s" % (SQF("J", "suc a"), Sn))
    er1 = c1.st("fveq2d", [es1], "%s = %s" % (RR("J", "suc a"), RR("J", "a")))
    ei1 = c1.st("eqtrd", [U1(ia, "%s = %s" % (IAS("suc a"), Ti)), c1.st("syl", [nr1, p.st("iftrue", [], "( %s -> %s = %s )" % (NOREC("J", "a"), Ti, Bn))], "%s = %s" % (Ti, Bn))], "%s = %s" % (IAS("suc a"), Bn))
    ra, A1 = rwb(p, c1, ex1, XS("suc a"), XS("a"), CL("suc a"))
    rb, A2 = rwb(p, c1, ei1, IAS("suc a"), Bn, A1)
    rc, A3 = rwb(p, c1, er1, RR("J", "suc a"), RR("J", "a"), A2)
    assert A3 == CL("a")
    g1 = c1.st("mpbird", [c1.st("mpbird", [c1.st("mpbird", [U1(ihn, CL("a")), rc], A2), rb], A1), ra], CL("suc a"))
    # case 2: an induction hypothesis
    c2 = Ctx(p, (c.t, "-. %s" % NOREC("J", "a")))
    ch2 = [c.H, c2.H]
    U2 = lambda lab, s_: up(p, lab, s_, ch2)
    nr = c2.get("-. %s" % NOREC("J", "a"))
    ntr = c2.st("mtbird", [nr, U2(nmA, "( %s <-> %s )" % (TR("a"), NOREC("J", "a")))], "-. %s" % TR("a"))
    AP = APP(XS("a"), "a")
    ex2 = c2.st("eqtrd", [U2(xsu, "%s = %s" % (XS("suc a"), Tx)), c2.st("syl", [ntr, p.st("iffalse", [], "( -. %s -> %s = %s )" % (TR("a"), Tx, AP))], "%s = %s" % (Tx, AP))], "%s = %s" % (XS("suc a"), AP))
    ihv = c2.st("mpd", [nr, U2(ihA, IHB("a"))], "( %s = %s /\\ %s e. LW )" % (WG(IHT("a")), Vn, Vn))
    ihe, vL = c2.st("simpld", [ihv], "%s = %s" % (WG(IHT("a")), Vn)), c2.st("simprd", [ihv], "%s e. LW" % Vn)
    sru2 = c2.st("3jca", [U2(sS, "S e. %s" % D1), U2(sW, "W e. %s" % D2), U2(sU, "U e. %s" % D3)], SRU)
    kat = c2.st("syl", [sru2, p.st("kiat", [p.st("fvex", [], "%s e. _V" % XS("a")), p.st("fvex", [], "%s e. _V" % IHT("a"))], "( %s -> %s = ( %s \" { %s } ) )" % (SRU, WG(AP), WG(XS("a")), WG(IHT("a"))))], "%s = ( %s \" { %s } )" % (WG(AP), WG(XS("a")), WG(IHT("a"))))
    RA = RR("J", "a")
    AWa = AW(FKV, "( %s +o %s )" % (fJ, RA), Bn)
    kat2 = c2.st("eqtrd", [kat, c2.st("imaeq12d", [U2(wa, WA), c2.st("sneqd", [ihe], "{ %s } = { %s }" % (WG(IHT("a")), Vn))], "( %s \" { %s } ) = ( %s \" { %s } )" % (WG(XS("a")), WG(IHT("a")), AWa, Vn))],
                   "%s = ( %s \" { %s } )" % (WG(AP), AWa, Vn))
    wsa = c2.st("eqtrd", [c2.st("fveq1d", [c2.st("fveq2d", [ex2], "( KI ` %s ) = ( KI ` %s )" % (XS("suc a"), AP))], "%s = %s" % (WG(XS("suc a")), WG(AP))), kat2], "%s = ( %s \" { %s } )" % (WG(XS("suc a")), AWa, Vn))
    # the chain's count and the valuation
    IHn = H.IHm("J", "a", RA)
    CH2 = RC("( 2nd ` %s )" % Sn, RA, H.PIN(IHn))
    NEW = "<. suc %s , %s >." % (RA, CH2)
    es2 = c2.st("eqtrd", [U2(fs, "%s = %s" % (SQF("J", "suc a"), St)), c2.st("syl", [nr, p.st("iffalse", [], "( -. %s -> %s = %s )" % (NOREC("J", "a"), St, NEW))], "%s = %s" % (St, NEW))], "%s = %s" % (SQF("J", "suc a"), NEW))
    sro = c2.st("syl", [U2(rra, "%s e. _om" % RA), p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (RA, RA))], "suc %s e. _om" % RA)
    q1 = c2.st("syl2anc", [c2.st("elexd", [sro], "suc %s e. _V" % RA), c2.st("a1i", [p.st("fvex", [], "%s e. _V" % CH2)], "%s e. _V" % CH2),
                           p.st("op1stg", [], "( ( suc %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = suc %s )" % (RA, CH2, NEW, RA))], "( 1st ` %s ) = suc %s" % (NEW, RA))
    er2 = c2.st("eqtrd", [c2.st("fveq2d", [es2], "%s = ( 1st ` %s )" % (RR("J", "suc a"), NEW)), q1], "%s = suc %s" % (RR("J", "suc a"), RA))
    KB = "( %s KCons %s )" % (Bn, Vn)
    ei2 = c2.st("eqtrd", [U2(ia, "%s = %s" % (IAS("suc a"), Ti)), c2.st("syl", [nr, p.st("iffalse", [], "( -. %s -> %s = %s )" % (NOREC("J", "a"), Ti, KB))], "%s = %s" % (Ti, KB))], "%s = %s" % (IAS("suc a"), KB))
    iaD2 = U2(iaD, "%s e. %s" % (Bn, D2))
    kbD = c2.st("syl2anc", [iaD2, vL, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (Bn, D2, Vn, KB, D2))], "%s e. %s" % (KB, D2))
    FR = "( %s +o %s )" % (fJ, RA)
    sF2 = U2(sF, "%s e. _om" % fJ)
    fro = c2.st("syl2anc", [sF2, U2(rra, "%s e. _om" % RA), p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> %s e. _om )" % (fJ, RA, FR))], "%s e. _om" % FR)
    nas = c2.st("syl2anc", [sF2, U2(rra, "%s e. _om" % RA), p.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o suc %s ) = suc %s )" % (fJ, RA, fJ, RA, FR))], "( %s +o suc %s ) = suc %s" % (fJ, RA, FR))
    SHK = "( v e. _om |-> ( %s ` suc v ) )" % KB
    ksn = c2.st("syl3anc", [c2.st("a1i", [p.st("fvex", [], "%s e. _V" % FKV)], "%s e. _V" % FKV), fro, kbD,
                            p.st("kawsnoc", [], "( ( %s e. _V /\\ %s e. _om /\\ %s e. %s ) -> %s = ( %s \" { ( %s ` (/) ) } ) )" % (FKV, FR, KB, D2, AW(FKV, "suc %s" % FR, KB), AW(FKV, FR, SHK), KB))],
                "%s = ( %s \" { ( %s ` (/) ) } )" % (AW(FKV, "suc %s" % FR, KB), AW(FKV, FR, SHK), KB))
    ksh = c2.st("syl2anc", [iaD2, vL, p.st("kushcons", [], "( ( %s e. %s /\\ %s e. LW ) -> %s = %s )" % (Bn, D2, Vn, SHK, Bn))], "%s = %s" % (SHK, Bn))
    kc0 = c2.st("a1i", [p.st("mp2an", [p.st("fvex", [], "%s e. _V" % Bn), p.st("fvex", [], "%s e. _V" % Vn), p.st("kconsv0", [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s ` (/) ) = %s )" % (Bn, Vn, KB, Vn))],
                                  "( %s ` (/) ) = %s" % (KB, Vn))], "( %s ` (/) ) = %s" % (KB, Vn))
    k2 = c2.st("eqtrd", [ksn, c2.st("imaeq12d", [c2.st("fveq2d", [c2.st("opeq2d", [c2.st("opeq2d", [ksh], "<. %s , %s >. = <. %s , %s >." % (FR, SHK, FR, Bn))],
                                                                                 "<. %s , <. %s , %s >. >. = <. %s , <. %s , %s >. >." % (FKV, FR, SHK, FKV, FR, Bn))], "%s = %s" % (AW(FKV, FR, SHK), AWa)),
                                                 c2.st("sneqd", [kc0], "{ ( %s ` (/) ) } = { %s }" % (KB, Vn))], "( %s \" { ( %s ` (/) ) } ) = ( %s \" { %s } )" % (AW(FKV, FR, SHK), KB, AWa, Vn))],
               "%s = ( %s \" { %s } )" % (AW(FKV, "suc %s" % FR, KB), AWa, Vn))
    G0 = AW(FKV, "( %s +o suc %s )" % (fJ, RA), KB)
    k3 = c2.st("eqtrd", [c2.st("fveq2d", [c2.st("opeq2d", [c2.st("opeq1d", [nas], "<. ( %s +o suc %s ) , %s >. = <. suc %s , %s >." % (fJ, RA, KB, FR, KB))],
                                                                 "<. %s , <. ( %s +o suc %s ) , %s >. >. = <. %s , <. suc %s , %s >. >." % (FKV, fJ, RA, KB, FKV, FR, KB))], "%s = %s" % (G0, AW(FKV, "suc %s" % FR, KB))), k2],
               "%s = ( %s \" { %s } )" % (G0, AWa, Vn))
    gl1 = c2.st("eqtr4d", [wsa, k3], "%s = %s" % (WG(XS("suc a")), G0))
    GOAL = "( %s = %s /\\ %s e. %s /\\ suc %s e. _om )" % (WG(XS("suc a")), G0, KB, D2, RA)
    gl = c2.st("3jca", [gl1, kbD, sro], GOAL)
    r1, B1 = rwb(p, c2, ei2, IAS("suc a"), KB, CL("suc a"))
    r2, B2 = rwb(p, c2, er2, RR("J", "suc a"), "suc %s" % RA, B1)
    assert B2 == GOAL, (B2, GOAL)
    g2 = c2.st("mpbird", [c2.st("mpbird", [gl, r2], B1), r1], CL("suc a"))
    gg = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (c.H, CL("suc a")))
    s1 = p.st("ex", [gg], "( ( a e. _om /\\ %s ) -> %s )" % (PH("a"), PH("suc a")))
    stp = p.st("ex", [s1], "( a e. _om -> ( %s -> %s ) )" % (PH("a"), PH("suc a")))
    fin = p.st("finds", f + [base, stp], "( %s e. _om -> %s )" % (fJ, PH(fJ)))
    # ---- at fJ
    cf = Ctx(p, KIORHS_H)
    gf = cf.get
    ctxf = cf.st("jca", [cf.st("3jca", [gf("S e. %s" % D1), gf("W e. %s" % D2), gf("U e. %s" % D3)], tstr(CTXa_t[0])),
                          cf.st("3jca", [gf("%s e. _om" % fJ), gf("X e. %s" % D2), gf(FVW)], tstr(CTXa_t[1]))], CTXa)
    clf = cf.st("mpd", [cf.st("jca", [ctxf, cf.st("jca", [gf(NMQ(fJ)), gf(IHQ(fJ))], "( %s /\\ %s )" % (NMQ(fJ), IHQ(fJ)))], "( %s /\\ ( %s /\\ %s ) )" % (CTXa, NMQ(fJ), IHQ(fJ))),
                        cf.st("syl", [gf("%s e. _om" % fJ), fin], PH(fJ))], CL(fJ))
    wf = cf.st("simp1d", [clf], "%s = %s" % (WG(XS(fJ)), AW(FKV, "( %s +o %s )" % (fJ, RR("J", fJ)), IAS(fJ))))
    jV = cf.st("elexd", [gf("J e. _om")], "J e. _V")
    sq = cf.st("syl3anc", [gf("D e. _V"), jV, cf.st("elexd", [gf("%s e. _om" % fJ)], "%s e. _V" % fJ),
                           p.st("kmsqval", [], "( ( D e. _V /\\ J e. _V /\\ %s e. _V ) -> %s = %s )" % (fJ, SQd("D", "J", fJ), SQF("J", fJ)))], "%s = %s" % (SQd("D", "J", fJ), SQF("J", fJ)))
    rq = cf.st("fveq2d", [sq], "%s = %s" % (NRV, RR("J", fJ)))
    A_ = lambda r: AW(FKV, "( %s +o %s )" % (fJ, r), IAS(fJ))
    e3 = cf.st("syl", [rq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (NRV, RR("J", fJ), A_(NRV), A_(RR("J", fJ))))], "%s = %s" % (A_(NRV), A_(RR("J", fJ))))
    cf.st("eqtr4d", [wf, e3], KIORHS_C)
    p.done()


for t_ in (TRe, IHTe):
    assert "w" not in t_.split() and "N" not in t_.split() and "a" not in t_.split()
    assert "e e." not in t_
assert XS(fJ) == XRm
assert X0R == "( ( KBa ` <. %s , %s >. ) ` (/) )" % (MINt, fJ)


if __name__ == "__main__":
    gen_kmxrsuc()
    gen_kmiorhs()
    open("k44i.msrc", "w").write("\n".join(kh.L) + "\n")
