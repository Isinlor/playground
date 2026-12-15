#!/usr/bin/env python3
"""Step 4b (k28, ninth part): the valuation of the induction hypotheses'
binders in a minor premise.  ` IAS ` (the outer ` seqom ` of the step of
` df-kvrb ` ) pushes, for each field that mentions the type former, the
value of its induction hypothesis on top of the valuation of the field
binders; after ` N ` fields it is reached through the first binders of the
chain of induction hypotheses of ` df-krtr ` after ` N ` fields ( ` kias ` ,
by induction on ` N ` with ` kseqf ` , ` kseqfs ` , ` kxtsnoc ` and ` kdmrc ` ),
given that each induction hypothesis's value has its type at every
valuation reached so far.  The children's values are a class ` G ` here.
Writes k28i.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, KPS, KI, up, trep, rw
from k13c import rsp_at
from k16a import BD, DM, RC
from k16b import Cs, Pp
from k24a import KXT
from k27h import SEQF, SQF, CHF, RR, STEPF, S0, B0, PIN, IHm, NOREC
from k27a import MK, XK
from k28a import IHd, RRd, tsub, vrbg

BCP = BD(Cs("J"), Pp)
NYc = lambda e: "( KNy ` %s )" % DM(BCP, e)


def IHV(e, b, G="G", S="S", U="U"):
    """the value of the induction hypothesis of field e on top of the valuation b"""
    IHe = IHd("D", "J", e, RRd("D", "J", e))
    import k27h as H
    NYh = trep(H.NY("J", e, "RRX", "m'"), "RRX", RRd("D", "J", e))
    return "( ( KCu ` %s ) ` <. %s , <. ( q e. %s |-> ( %s \" { <. %s , ( q KTu %s ) >. } ) ) , <. %s , <. %s , %s >. >. >. >. )" % (
        IHe, NYh, D2, G, e, NYc(e), S, b, U)


MPI = "( e e. _om , b e. _V |-> if ( %s , b , ( b KCons %s ) ) )" % (NOREC("J", "e"), IHV("e", "b"))
SEQI = "seqom ( %s , X )" % MPI
IAS = lambda m: "( %s ` %s )" % (SEQI, m)

# agreement with the step of df-kvrb at J = ( 1st ` a ) , G = g , S = s
_g = vrbg("D", "s", "T", "U", "Z", "O", lambda j: "GG", lambda j: "VV")
from k16b import Fs
_mine = tsub(IAS(Fs("J")), J="( 1st ` a )", G="g", S="s", X="XX")
assert _mine == _g["IAS"].replace(_g["FVS"], "XX"), "ias form"

CTX_t = ("S e. %s" % D1, "X e. %s" % D2, "U e. %s" % D3)
CTX = tstr(CTX_t)


def CLg(b, sq):
    return "%s e. %s" % (b, KXT("( 2nd ` %s )" % sq, "( 1st ` %s )" % sq, "S", "X", "U"))


def CL(m):
    return CLg(IAS(m), SQF("J", m))


def HIB(e):
    return "A. h e. %s ( -. %s -> %s e. ( %s i^i LW ) )" % (
        KXT(CHF("J", e), RR("J", e), "S", "X", "U"), NOREC("J", e), IHV(e, "h"), KI(IHm("J", e, RR("J", e)), "<. S , <. h , U >. >."))


def HI(m):
    return "A. t e. %s %s" % (m, HIB("t"))


def PH(m):
    return "( ( %s /\\ ( %s /\\ %s ) ) -> %s )" % (CTX, MK(m), HI(m), CL(m))


def gen_kiassuc():
    p = P("kiassuc", "One step of the valuation of the induction hypotheses' binders: a field that "
          "mentions the type former pushes its induction hypothesis's value.")
    Tw = lambda b: "if ( %s , %s , ( %s KCons %s ) )" % (NOREC("J", "N"), b, b, IHV("N", b))
    St = lambda e, b: "if ( %s , %s , ( %s KCons %s ) )" % (NOREC("J", e), b, b, IHV(e, b))
    TW = lambda x, t: "( N e. _om -> ( N %s %s ) = %s )" % (MPI, x, t)
    sq = p.st("seqomsuc", [p.st("eqid", [], "%s = %s" % (SEQI, SEQI))], "( N e. _om -> %s = ( N %s %s ) )" % (IAS("suc N"), MPI, IAS("N")))
    ow = p.st("ovmpog", [p.st("!cong", [], "( e = N -> %s = %s )" % (St("e", "b"), St("N", "b"))),
                         p.st("!cong", [], "( b = w -> %s = %s )" % (St("N", "b"), Tw("w"))), p.st("eqid", [], "%s = %s" % (MPI, MPI))],
              "( ( N e. _om /\\ w e. _V /\\ %s e. _V ) -> ( N %s w ) = %s )" % (Tw("w"), MPI, Tw("w")))
    ex = p.st("ifex", [p.st("vex", [], "w e. _V"), p.st("ovex", [], "( w KCons %s ) e. _V" % IHV("N", "w"))], "%s e. _V" % Tw("w"))
    tw = p.st("mp3an23", [p.st("vex", [], "w e. _V"), ex, ow], TW("w", Tw("w")))
    tz = p.st("vtoclg", [p.st("!cong", [], "( w = %s -> ( %s <-> %s ) )" % (IAS("N"), TW("w", Tw("w")), TW(IAS("N"), Tw(IAS("N"))))), tw],
              "( %s e. _V -> %s )" % (IAS("N"), TW(IAS("N"), Tw(IAS("N")))))
    tz2 = p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % IAS("N")), tz], TW(IAS("N"), Tw(IAS("N"))))
    c = Ctx(p, "N e. _om")
    nO = c.get("N e. _om")
    c.st("eqtrd", [c.st("syl", [nO, sq], "%s = ( N %s %s )" % (IAS("suc N"), MPI, IAS("N"))), c.st("syl", [nO, tz2], "( N %s %s ) = %s" % (MPI, IAS("N"), Tw(IAS("N"))))],
         "%s = %s" % (IAS("suc N"), Tw(IAS("N"))))
    p.done()


def rwb(p, c, eqlab, old, new, A):
    """( c.H -> old = new ) gives ( c.H -> ( A <-> A[old:=new] ) )"""
    B = trep(A, old, new)
    return c.st("syl", [eqlab, p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (old, new, A, B))], "( %s <-> %s )" % (A, B)), B


def gen_kias():
    p = P("kias", "The valuation of the induction hypotheses' binders after ` N ` fields is reached "
          "through the first binders of the chain of induction hypotheses after ` N ` fields, "
          "from the valuation ` X ` of the field binders, given that each induction hypothesis's "
          "value has its type at the valuations reached before it.")
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    bk = p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kexbv", [], "( (/) e. _om -> %s e. KEx )" % B0)], "%s e. KEx" % B0)
    # base
    c0 = Ctx(p, (CTX_t, (MK("(/)"), HI("(/)"))))
    sS, sX, sU = c0.get(CTX_t[0]), c0.get(CTX_t[1]), c0.get(CTX_t[2])
    s0 = p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQF("J"), SEQF("J")))], "( %s e. _V -> %s = %s )" % (S0, SQF("J", "(/)"), S0))
    s0b = p.st("ax-mp", [p.st("opex", [], "%s e. _V" % S0), s0], "%s = %s" % (SQF("J", "(/)"), S0))
    i0 = c0.st("syl", [c0.st("elexd", [sX], "X e. _V"), p.st("seqom0g", [p.st("eqid", [], "%s = %s" % (SEQI, SEQI))], "( X e. _V -> %s = X )" % IAS("(/)"))], "%s = X" % IAS("(/)"))
    o1 = p.st("op1st", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % B0)], "( 1st ` %s ) = (/)" % S0)
    o2 = p.st("op2nd", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "%s e. _V" % B0)], "( 2nd ` %s ) = %s" % (S0, B0))
    X0 = KXT(B0, "(/)", "S", "X", "U")
    x0 = c0.st("syl2anc", [c0.st("3jca", [sS, sX, sU], CTX), c0.st("a1i", [bk], "%s e. KEx" % B0),
                           p.st("kxt0r", [], "( ( %s /\\ %s e. KEx ) -> %s = { X } )" % (CTX, B0, X0))], "%s = { X }" % X0)
    xin = c0.st("eleqtrrd", [c0.st("syl", [sX, p.st("snidg", [], "( X e. %s -> X e. { X } )" % D2)], "X e. { X }"), x0], "X e. %s" % X0)
    b1, A1 = rwb(p, c0, i0, IAS("(/)"), "X", CL("(/)"))
    b2, A2 = rwb(p, c0, c0.st("a1i", [s0b], "%s = %s" % (SQF("J", "(/)"), S0)), SQF("J", "(/)"), S0, A1)
    b3, A3 = rwb(p, c0, c0.st("a1i", [o1], "( 1st ` %s ) = (/)" % S0), "( 1st ` %s )" % S0, "(/)", A2)
    b4, A4 = rwb(p, c0, c0.st("a1i", [o2], "( 2nd ` %s ) = %s" % (S0, B0)), "( 2nd ` %s )" % S0, B0, A3)
    assert A4 == "X e. %s" % X0
    l = c0.st("mpbird", [xin, b4], A3)
    l = c0.st("mpbird", [l, b3], A2)
    l = c0.st("mpbird", [l, b2], A1)
    l = c0.st("mpbird", [l, b1], CL("(/)"))
    base = l
    # step
    c = Ctx(p, (("n e. _om", PH("n")), (CTX_t, (MK("suc n"), HI("suc n")))))
    ch = [c.H]
    g = c.get
    sn, ph = g("n e. _om"), g(PH("n"))
    sS, sX, sU = g(CTX_t[0]), g(CTX_t[1]), g(CTX_t[2])
    mk1, hi1 = g(MK("suc n")), g(HI("suc n"))
    ctx = c.st("3jca", [sS, sX, sU], CTX)
    ssn = p.st("sssucid", [], "n C_ suc n")
    mkn = c.st("mpd", [mk1, c.st("a1i", [p.st("ax-mp", [ssn, p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (MK("suc n"), MK("n")))],
                                                    "( %s -> %s )" % (MK("suc n"), MK("n")))], "( %s -> %s )" % (MK("suc n"), MK("n")))], MK("n"))
    hin = c.st("mpd", [hi1, c.st("a1i", [p.st("ax-mp", [ssn, p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (HI("suc n"), HI("n")))],
                                                    "( %s -> %s )" % (HI("suc n"), HI("n")))], "( %s -> %s )" % (HI("suc n"), HI("n")))], HI("n"))
    ihn = c.st("mpd", [c.st("jca", [ctx, c.st("jca", [mkn, hin], "( %s /\\ %s )" % (MK("n"), HI("n")))], "( %s /\\ ( %s /\\ %s ) )" % (CTX, MK("n"), HI("n"))), ph], CL("n"))
    Sn, RRn, CHn = SQF("J", "n"), RR("J", "n"), CHF("J", "n")
    CLAIMn = "( %s e. %s /\\ %s )" % (Sn, XK, KPS(CHn, RRn))
    kq = c.st("syl2anc", [sn, mkn, p.st("kseqf", [], "( ( n e. _om /\\ %s ) -> %s )" % (MK("n"), CLAIMn))], CLAIMn)
    sx = c.st("simpld", [kq], "%s e. %s" % (Sn, XK))
    kpn = c.st("simprd", [kq], KPS(CHn, RRn))
    rro = c.st("syl", [sx, p.st("xp1st", [], "( %s e. %s -> %s e. _om )" % (Sn, XK, RRn))], "%s e. _om" % RRn)
    chK = c.st("syl", [sx, p.st("xp2nd", [], "( %s e. %s -> %s e. KEx )" % (Sn, XK, CHn))], "%s e. KEx" % CHn)
    St = STEPF("J", "n", Sn, "m'")
    fs = c.st("syl", [sn, p.st("kseqfs", [], "( n e. _om -> %s = %s )" % (SQF("J", "suc n"), St))], "%s = %s" % (SQF("J", "suc n"), St))
    Bn = IAS("n")
    Tw = "if ( %s , %s , ( %s KCons %s ) )" % (NOREC("J", "n"), Bn, Bn, IHV("n", Bn))
    ia = c.st("syl", [sn, p.st("kiassuc", [], "( n e. _om -> %s = %s )" % (IAS("suc n"), Tw))], "%s = %s" % (IAS("suc n"), Tw))
    # case: no induction hypothesis
    c1 = Ctx(p, (c.t, NOREC("J", "n")))
    ch1 = [c.H, c1.H]
    nr1 = c1.get(NOREC("J", "n"))
    e1 = c1.st("eqtrd", [up(p, fs, "%s = %s" % (SQF("J", "suc n"), St), ch1),
                         c1.st("syl", [nr1, p.st("iftrue", [], "( %s -> %s = %s )" % (NOREC("J", "n"), St, Sn))], "%s = %s" % (St, Sn))], "%s = %s" % (SQF("J", "suc n"), Sn))
    ei = c1.st("eqtrd", [up(p, ia, "%s = %s" % (IAS("suc n"), Tw), ch1),
                         c1.st("syl", [nr1, p.st("iftrue", [], "( %s -> %s = %s )" % (NOREC("J", "n"), Tw, Bn))], "%s = %s" % (Tw, Bn))], "%s = %s" % (IAS("suc n"), Bn))
    ba, A1 = rwb(p, c1, ei, IAS("suc n"), Bn, CL("suc n"))
    bb, A2 = rwb(p, c1, e1, SQF("J", "suc n"), Sn, A1)
    assert A2 == CL("n")
    g1 = c1.st("mpbird", [c1.st("mpbird", [up(p, ihn, CL("n"), ch1), bb], A1), ba], CL("suc n"))
    # case: an induction hypothesis
    c2 = Ctx(p, (c.t, "-. %s" % NOREC("J", "n")))
    ch2 = [c.H, c2.H]
    U2 = lambda lab, s_: up(p, lab, s_, ch2)
    nr = c2.get("-. %s" % NOREC("J", "n"))
    IHn = IHm("J", "n", RRn)
    PX = PIN(IHn)
    CH2 = RC(CHn, RRn, PX)
    NEW = "<. suc %s , %s >." % (RRn, CH2)
    e2 = c2.st("eqtrd", [U2(fs, "%s = %s" % (SQF("J", "suc n"), St)),
                         c2.st("syl", [nr, p.st("iffalse", [], "( -. %s -> %s = %s )" % (NOREC("J", "n"), St, NEW))], "%s = %s" % (St, NEW))], "%s = %s" % (SQF("J", "suc n"), NEW))
    Vn = IHV("n", Bn)
    KB = "( %s KCons %s )" % (Bn, Vn)
    ei2 = c2.st("eqtrd", [U2(ia, "%s = %s" % (IAS("suc n"), Tw)),
                          c2.st("syl", [nr, p.st("iffalse", [], "( -. %s -> %s = %s )" % (NOREC("J", "n"), Tw, KB))], "%s = %s" % (Tw, KB))], "%s = %s" % (IAS("suc n"), KB))
    nsn = c2.st("syl", [U2(sn, "n e. _om"), p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n")
    BODY = lambda e: "A. r e. _om ( -. %s -> %s e. KEx )" % (NOREC("J", e), IHm("J", e, "r"))
    al = rsp_at(p, c2, "e", "n", "suc n", BODY, U2(mk1, MK("suc n")), nsn)
    al2 = rsp_at(p, c2, "r", RRn, "_om", lambda r: "( -. %s -> %s e. KEx )" % (NOREC("J", "n"), IHm("J", "n", r)), al, U2(rro, "%s e. _om" % RRn))
    ihK = c2.st("mpd", [nr, al2], "%s e. KEx" % IHn)
    CLN = "( %s e. %s /\\ %s )" % (NEW, XK, KPS("( 2nd ` %s )" % NEW, "( 1st ` %s )" % NEW))
    cln = c2.st("syl2anc", [c2.st("3jca", [U2(rro, "%s e. _om" % RRn), U2(chK, "%s e. KEx" % CHn), U2(kpn, KPS(CHn, RRn))],
                                  "( %s e. _om /\\ %s e. KEx /\\ %s )" % (RRn, CHn, KPS(CHn, RRn))), ihK,
                            p.st("kseqfp", [], "( ( ( %s e. _om /\\ %s e. KEx /\\ %s ) /\\ %s e. KEx ) -> %s )" % (RRn, CHn, KPS(CHn, RRn), IHn, CLN))], CLN)
    sro = c2.st("syl", [U2(rro, "%s e. _om" % RRn), p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (RRn, RRn))], "suc %s e. _om" % RRn)
    vR = c2.st("elexd", [sro], "suc %s e. _V" % RRn)
    vC = c2.st("a1i", [p.st("fvex", [], "%s e. _V" % CH2)], "%s e. _V" % CH2)
    q1 = c2.st("syl2anc", [vR, vC, p.st("op1stg", [], "( ( suc %s e. _V /\\ %s e. _V ) -> ( 1st ` %s ) = suc %s )" % (RRn, CH2, NEW, RRn))], "( 1st ` %s ) = suc %s" % (NEW, RRn))
    q2 = c2.st("syl2anc", [vR, vC, p.st("op2ndg", [], "( ( suc %s e. _V /\\ %s e. _V ) -> ( 2nd ` %s ) = %s )" % (RRn, CH2, NEW, CH2))], "( 2nd ` %s ) = %s" % (NEW, CH2))
    k2, K2 = rw(p, c2, c2.st("simprd", [cln], KPS("( 2nd ` %s )" % NEW, "( 1st ` %s )" % NEW)), KPS("( 2nd ` %s )" % NEW, "( 1st ` %s )" % NEW), q1, "( 1st ` %s )" % NEW, "suc %s" % RRn)
    kp2, K3 = rw(p, c2, k2, K2, q2, "( 2nd ` %s )" % NEW, CH2)
    assert K3 == KPS(CH2, "suc %s" % RRn)
    BIN = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ %s e. KEx )" % (IHn, B0, IHn, B0, PX)
    pxK = c2.st("simp3d", [c2.st("syl2anc", [ihK, c2.st("a1i", [bk], "%s e. KEx" % B0), p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (IHn, B0, BIN))], BIN)], "%s e. KEx" % PX)
    KD = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (CH2, KPS(CH2, RRn), RRn, DM(CH2, "k"), DM(CHn, "k"), BD(CH2, RRn), PX)
    kd = c2.st("syl2anc", [c2.st("3jca", [U2(chK, "%s e. KEx" % CHn), U2(rro, "%s e. _om" % RRn), U2(kpn, KPS(CHn, RRn))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CHn, RRn, KPS(CHn, RRn))), pxK,
                           p.st("kdmrc", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. KEx ) -> %s )" % (CHn, RRn, KPS(CHn, RRn), PX, KD))], KD)
    ch2K = c2.st("simp1d", [kd], "%s e. KEx" % CH2)
    kpr = c2.st("simp2d", [kd], KPS(CH2, RRn))
    kd3 = c2.st("simp3d", [kd], "( A. k e. %s %s = %s /\\ %s = %s )" % (RRn, DM(CH2, "k"), DM(CHn, "k"), BD(CH2, RRn), PX))
    dme, bde = c2.st("simpld", [kd3], "A. k e. %s %s = %s" % (RRn, DM(CH2, "k"), DM(CHn, "k"))), c2.st("simprd", [kd3], "%s = %s" % (BD(CH2, RRn), PX))
    ctx2 = U2(ctx, CTX)
    XD = "%s = %s" % (KXT(CH2, RRn, "S", "X", "U"), KXT(CHn, RRn, "S", "X", "U"))
    xd = c2.st("syl3anc", [ctx2, c2.st("3jca", [ch2K, U2(chK, "%s e. KEx" % CHn), U2(rro, "%s e. _om" % RRn)], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (CH2, CHn, RRn)),
                           c2.st("3jca", [kpr, U2(kpn, KPS(CHn, RRn)), dme], "( %s /\\ %s /\\ A. k e. %s %s = %s )" % (KPS(CH2, RRn), KPS(CHn, RRn), RRn, DM(CH2, "k"), DM(CHn, "k"))),
                           p.st("kxtdm", [], "( ( %s /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s /\\ A. k e. %s %s = %s ) ) -> %s )" % (
                               CTX, CH2, CHn, RRn, KPS(CH2, RRn), KPS(CHn, RRn), RRn, DM(CH2, "k"), DM(CHn, "k"), XD))], XD)
    ihn2 = U2(ihn, CL("n"))
    bin_ = c2.st("eleqtrrd", [ihn2, xd], "%s e. %s" % (Bn, KXT(CH2, RRn, "S", "X", "U")))
    # the induction hypothesis's value
    hb = rsp_at(p, c2, "t", "n", "suc n", HIB, U2(hi1, HI("suc n")), nsn)
    IHB = lambda h: "( -. %s -> %s e. ( %s i^i LW ) )" % (NOREC("J", "n"), IHV("n", h), KI(IHn, "<. S , <. %s , U >. >." % h))
    hb2 = rsp_at(p, c2, "h", Bn, KXT(CHn, RRn, "S", "X", "U"), IHB, hb, ihn2)
    vin = c2.st("mpd", [nr, hb2], "%s e. ( %s i^i LW )" % (Vn, KI(IHn, "<. S , <. %s , U >. >." % Bn)))
    # 1st ` 2nd ` of the new binder type
    v5 = p.st("elexi", [p.st("kpnn5", [], "5o e. _om")], "5o e. _V")
    o2p = p.st("op2nd", [v5, p.st("opex", [], "<. %s , %s >. e. _V" % (IHn, B0))], "( 2nd ` %s ) = <. %s , %s >." % (PX, IHn, B0))
    o1p = p.st("op1st", [p.st("fvex", [], "%s e. _V" % IHn), p.st("opex", [], "%s e. _V" % B0)], "( 1st ` <. %s , %s >. ) = %s" % (IHn, B0, IHn))
    e12 = p.st("eqtri", [p.st("fveq2i", [o2p], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. %s , %s >. )" % (PX, IHn, B0)), o1p], "( 1st ` ( 2nd ` %s ) ) = %s" % (PX, IHn))
    F12 = "( 1st ` ( 2nd ` %s ) )" % BD(CH2, RRn)
    e5 = c2.st("eqtrd", [c2.st("fveq2d", [c2.st("fveq2d", [bde], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(CH2, RRn), PX))], "%s = ( 1st ` ( 2nd ` %s ) )" % (F12, PX)),
                         c2.st("a1i", [e12], "( 1st ` ( 2nd ` %s ) ) = %s" % (PX, IHn))], "%s = %s" % (F12, IHn))
    DOMg = lambda gg: "( %s i^i LW )" % KI(F12, "<. S , <. %s , U >. >." % gg)
    bv, Av = rwb(p, c2, e5, F12, IHn, "%s e. %s" % (Vn, DOMg(Bn)))
    assert Av == "%s e. ( %s i^i LW )" % (Vn, KI(IHn, "<. S , <. %s , U >. >." % Bn))
    vd = c2.st("mpbird", [vin, bv], "%s e. %s" % (Vn, DOMg(Bn)))
    IU_y = lambda gg: "U_ y e. %s { ( %s KCons y ) }" % (DOMg(gg), gg)
    IU_g = "U_ g e. %s %s" % (KXT(CH2, RRn, "S", "X", "U"), IU_y("g"))
    sB = p.st("ssiun2s", [p.st("!cong", [], "( y = %s -> { ( %s KCons y ) } = { %s } )" % (Vn, Bn, KB))], "( %s e. %s -> { %s } C_ %s )" % (Vn, DOMg(Bn), KB, IU_y(Bn)))
    sC = p.st("ssiun2s", [p.st("!cong", [], "( g = %s -> %s = %s )" % (Bn, IU_y("g"), IU_y(Bn)))], "( %s e. %s -> %s C_ %s )" % (Bn, KXT(CH2, RRn, "S", "X", "U"), IU_y(Bn), IU_g))
    sBC = c2.st("sstrd", [c2.st("syl", [vd, sB], "{ %s } C_ %s" % (KB, IU_y(Bn))), c2.st("syl", [bin_, sC], "%s C_ %s" % (IU_y(Bn), IU_g))], "{ %s } C_ %s" % (KB, IU_g))
    kbs = c2.st("a1i", [p.st("snid", [p.st("ovex", [], "%s e. _V" % KB)], "%s e. { %s }" % (KB, KB))], "%s e. { %s }" % (KB, KB))
    kbu = c2.st("sseldd", [sBC, kbs], "%s e. %s" % (KB, IU_g))
    XS = "%s = %s" % (KXT(CH2, "suc %s" % RRn, "S", "X", "U"), IU_g)
    xs = c2.st("syl2anc", [ctx2, c2.st("3jca", [ch2K, U2(rro, "%s e. _om" % RRn), kp2], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CH2, RRn, KPS(CH2, "suc %s" % RRn))),
                           p.st("kxtsnoc", [], "( ( %s /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) -> %s )" % (CTX, CH2, RRn, KPS(CH2, "suc %s" % RRn), XS))], XS)
    GOAL = "%s e. %s" % (KB, KXT(CH2, "suc %s" % RRn, "S", "X", "U"))
    gl = c2.st("eleqtrrd", [kbu, xs], GOAL)
    r1, B1 = rwb(p, c2, ei2, IAS("suc n"), KB, CL("suc n"))
    r2, B2 = rwb(p, c2, e2, SQF("J", "suc n"), NEW, B1)
    r3, B3 = rwb(p, c2, q1, "( 1st ` %s )" % NEW, "suc %s" % RRn, B2)
    r4, B4 = rwb(p, c2, q2, "( 2nd ` %s )" % NEW, CH2, B3)
    assert B4 == GOAL, (B4, GOAL)
    l2 = c2.st("mpbird", [gl, r4], B3)
    l2 = c2.st("mpbird", [l2, r3], B2)
    l2 = c2.st("mpbird", [l2, r2], B1)
    g2 = c2.st("mpbird", [l2, r1], CL("suc n"))
    gg = p.st("pm2.61dan", [g1, g2], "( %s -> %s )" % (c.H, CL("suc n")))
    s1 = p.st("ex", [gg], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    stp = p.st("ex", [s1], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, stp], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, (CTX_t, ("N e. _om", MK("N"), HI("N"))))
    gf = cf.get
    ctxf = cf.st("3jca", [gf(CTX_t[0]), gf(CTX_t[1]), gf(CTX_t[2])], CTX)
    cf.st("mpd", [cf.st("jca", [ctxf, cf.st("jca", [gf(MK("N")), gf(HI("N"))], "( %s /\\ %s )" % (MK("N"), HI("N")))], "( %s /\\ ( %s /\\ %s ) )" % (CTX, MK("N"), HI("N"))),
                  cf.st("syl", [gf("N e. _om"), fin], PH("N"))], CL("N"))
    p.done()

if __name__ == "__main__":
    gen_kiassuc()
    gen_kias()
    open("k28i.msrc", "w").write("\n".join(kh.L) + "\n")
