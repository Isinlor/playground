#!/usr/bin/env python3
"""v2 (k93, first part): helpers for ` KTw ` 's onto direction.
kxtcnvr2 (k64b's ` kxtcnvr ` whose per-field hypothesis may also use that the
converted and rebased earlier values are reached through the target
telescope: the reverse of k24f's ` kzrxt ` needs it, a domain at ` U ` read
at ` KUt ` through ` SNR ` ), konprew (k69a's ` konpre ` for ` KTw ` : the
unique coherent tree of an auxiliary former converting to a value, by
` ktwinj ` ).  Writes k93a.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
import kasm
from k13b import up
from k13c import rsp_at
from k63a import CV, D1, D2, D3, DM_, TAGS
from k63b import PF
from k64b import XTL, KIL, RB, WR, KXTCNVR_H, KXTCNVR_C
from k66b import COt, RF
from k67c import MINJ
import k92b
from k92l import KTWIN_H
from k92n import HIP, HI, KTWINJ_H, KTWINJ_C
del kh.L[:]

HYPR2 = "A. k e. N ( ( %s e. %s /\\ %s e. %s ) -> ( ( G ` k ) ` ( Z ` ( KSb ` <. N , suc k >. ) ) ) e. %s )" % (CV("k", PF("k")), D2, WR("k"), XTL("E", "k", "L", "Q", "T"), KIL(DM_("E", "k"), WR("k"), "T", "L"))
KXTCNVR2_H = (KXTCNVR_H[0], KXTCNVR_H[1], (KXTCNVR_H[2][0], HYPR2))
KXTCNVR2_C = KXTCNVR_C
KTW = k92b.KTW
_HT = set(tstr((KTWIN_H, MINJ)).split())
BV, PV = [v for v in ("Y", "P", "X", "A", "V") if v not in _HT][:2]
PHI = lambda t: "( %s = %s /\\ %s = %s )" % (RF(t), BV, KTW(t), PV)
PIV = "( iota_ t' e. %s %s )" % (COt, PHI("t'"))
KONPREW_H = (KTWIN_H, MINJ, ("-. %s e. N" % BV, "E. v e. %s %s" % (COt, PHI("v"))))
KONPREW_C = "( %s e. %s /\\ %s )" % (PIV, COt, PHI(PIV))


def gen_kxtcnvr2():
    p = P("kxtcnvr2", "` kxtcnvr ` with the per-field hypothesis also given that the converted and rebased earlier values are reached through the other telescope.")
    H = tstr(KXTCNVR2_H)
    CNC = lambda m: "( %s e. %s /\\ %s e. %s )" % (WR(m), XTL("E", m, "L", "Q", "T"), CV(m, PF(m)), D2)
    PSI = lambda m: "( %s -> ( %s C_ N -> %s ) )" % (H, m, CNC(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "j", "suc j", "N")]
    KSH = lambda e, r: "( %s -> A. q e. %s ( q e. %s /\\ A. v e. _om ( q ` ( N +o v ) ) = ( %s ` v ) ) )" % (TAGS(e, "N"), XTL(e, "N", "S", r, "U"), D2, r)
    QB = lambda q: "( %s e. %s /\\ A. v e. _om ( %s ` ( N +o v ) ) = ( R ` v ) )" % (q, D2, q)

    def zfacts(c):
        g = c.get
        sS, sR, sU, sF, nO = g("S e. %s" % D1), g("R e. %s" % D2), g("U e. %s" % D3), g("F e. KEx"), g("N e. _om")
        k1 = c.st("sylc", [nO, c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)),
                           p.st("kxtsh", [], "( N e. _om -> ( ( S e. %s /\\ U e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, D3, D2, KSH("e", "r")))], "A. e e. KEx A. r e. %s %s" % (D2, KSH("e", "r")))
        k2 = c.st("sylc", [c.st("jca", [sF, sR], "( F e. KEx /\\ R e. %s )" % D2), k1,
                           p.st("rspc2v", [p.st("!cong", [], "( e = F -> ( %s <-> %s ) )" % (KSH("e", "r"), KSH("F", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (KSH("F", "r"), KSH("F", "R")))],
                                "( ( F e. KEx /\\ R e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, KSH("e", "r"), KSH("F", "R")))], KSH("F", "R"))
        k3 = c.st("mpd", [g(TAGS("F", "N")), k2], "A. q e. %s %s" % (XTL("F", "N", "S", "R", "U"), QB("q")))
        return rsp_at(p, c, "q", "Z", XTL("F", "N", "S", "R", "U"), QB, k3, g("Z e. %s" % XTL("F", "N", "S", "R", "U")))

    # ---------------------------------------------------------------- base
    cb = Ctx(p, (KXTCNVR2_H, "(/) C_ N"))
    g = cb.get
    sL, sR, sQ, sT, sE, nO = g("L e. %s" % D1), g("R e. %s" % D2), g("Q e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("N e. _om")
    zsh = cb.st("simprd", [zfacts(cb)], "A. v e. _om ( Z ` ( N +o v ) ) = ( R ` v )")
    k0 = cb.st("syl", [nO, p.st("ksb0", [], "( N e. _om -> ( KSb ` <. N , (/) >. ) = N )")], "( KSb ` <. N , (/) >. ) = N")
    cv = Ctx(p, (cb.t, "a e. _om"))
    pv = cv.st("eqtrd", [cv.st("fveq2d", [cv.st("oveq1d", [up(p, k0, "( KSb ` <. N , (/) >. ) = N", [cb.H, cv.H])], "( ( KSb ` <. N , (/) >. ) +o a ) = ( N +o a )")],
                                     "( Z ` ( ( KSb ` <. N , (/) >. ) +o a ) ) = ( Z ` ( N +o a ) )"),
                         rsp_at(p, cv, "v", "a", "_om", lambda v: "( Z ` ( N +o %s ) ) = ( R ` %s )" % (v, v), up(p, zsh, "A. v e. _om ( Z ` ( N +o v ) ) = ( R ` v )", [cb.H, cv.H]), cv.get("a e. _om"))],
               "( Z ` ( ( KSb ` <. N , (/) >. ) +o a ) ) = ( R ` a )")
    PA0 = "( a e. _om |-> ( Z ` ( ( KSb ` <. N , (/) >. ) +o a ) ) )"
    pm = p.st("mpteq2dva", [pv], "( %s -> %s = ( a e. _om |-> ( R ` a ) ) )" % (cb.H, PA0))
    cba = p.st("cbvmptv", [p.st("!cong", [], "( v = a -> ( Z ` ( ( KSb ` <. N , (/) >. ) +o v ) ) = ( Z ` ( ( KSb ` <. N , (/) >. ) +o a ) ) )")], "%s = %s" % (PF("(/)"), PA0))
    rf = cb.st("ffnd", [cb.st("syl", [sR, p.st("elmapi", [], "( R e. %s -> R : _om --> LW )" % D2)], "R : _om --> LW")], "R Fn _om")
    r5 = cb.st("sylib", [rf, p.st("dffn5", [], "( R Fn _om <-> R = ( a e. _om |-> ( R ` a ) ) )")], "R = ( a e. _om |-> ( R ` a ) )")
    p0 = cb.st("eqtr4d", [cb.st("eqtrd", [cb.st("a1i", [cba], "%s = %s" % (PF("(/)"), PA0)), pm], "%s = ( a e. _om |-> ( R ` a ) )" % PF("(/)")), r5], "%s = R" % PF("(/)"))
    IF0 = "if ( i e. (/) , ( ( G ` ( KSb ` <. (/) , suc i >. ) ) ` ( R ` i ) ) , ( R ` i ) )"
    if0 = p.st("ax-mp", [p.st("noel", [], "-. i e. (/)"), p.st("iffalse", [], "( -. i e. (/) -> %s = ( R ` i ) )" % IF0)], "%s = ( R ` i )" % IF0)
    mq = p.st("mpteq2ia", [p.st("a1i", [if0], "( i e. _om -> %s = ( R ` i ) )" % IF0)], "%s = ( i e. _om |-> ( R ` i ) )" % CV("(/)", "R"))
    r6 = cb.st("sylib", [rf, p.st("dffn5", [], "( R Fn _om <-> R = ( i e. _om |-> ( R ` i ) ) )")], "R = ( i e. _om |-> ( R ` i ) )")
    cvr = cb.st("eqtr4d", [cb.st("a1i", [mq], "%s = ( i e. _om |-> ( R ` i ) )" % CV("(/)", "R")), r6], "%s = R" % CV("(/)", "R"))
    c0 = cb.st("eqtrd", [cb.st("syl", [p0, p.st("!cong", [], "( %s = R -> %s = %s )" % (PF("(/)"), CV("(/)", PF("(/)")), CV("(/)", "R")))], "%s = %s" % (CV("(/)", PF("(/)")), CV("(/)", "R"))), cvr],
                 "%s = R" % CV("(/)", PF("(/)")))
    cd0 = cb.st("eqeltrd", [c0, sR], "%s e. %s" % (CV("(/)", PF("(/)")), D2))
    w0 = cb.st("syl", [sQ, p.st("krb0", [], "( Q e. %s -> %s = Q )" % (D2, WR("(/)")))], "%s = Q" % WR("(/)"))
    x0 = cb.st("syl2anc", [cb.st("3jca", [sL, sQ, sT], "( L e. %s /\\ Q e. %s /\\ T e. %s )" % (D1, D2, D3)), sE,
                           p.st("kxt0r", [], "( ( ( L e. %s /\\ Q e. %s /\\ T e. %s ) /\\ E e. KEx ) -> %s = { Q } )" % (D1, D2, D3, XTL("E", "(/)", "L", "Q", "T")))],
               "%s = { Q }" % XTL("E", "(/)", "L", "Q", "T"))
    qin = cb.st("eleqtrrd", [cb.st("syl", [sQ, p.st("snidg", [], "( Q e. %s -> Q e. { Q } )" % D2)], "Q e. { Q }"), x0], "Q e. %s" % XTL("E", "(/)", "L", "Q", "T"))
    wx0 = cb.st("eqeltrd", [w0, qin], "%s e. %s" % (WR("(/)"), XTL("E", "(/)", "L", "Q", "T")))
    base = p.st("ex", [cb.st("jca", [wx0, cd0], CNC("(/)"))], PSI("(/)"))
    # ---------------------------------------------------------------- step
    cs = Ctx(p, ((("j e. _om", PSI("j")), KXTCNVR2_H), "suc j C_ N"))
    g = cs.get
    jo, sj = g("j e. _om"), g("suc j C_ N")
    sL, sQ, sT, sE, nO = g("L e. %s" % D1), g("Q e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("N e. _om")
    jn = cs.st("syl", [sj, p.st("ax-mp", [p.st("vex", [], "j e. _V"), p.st("sucssel", [], "( j e. _V -> ( suc j C_ N -> j e. N ) )")], "( suc j C_ N -> j e. N )")], "j e. N")
    jsub = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "j C_ suc j")], "j C_ suc j"), sj], "j C_ N")
    ih = cs.st("mpd", [jsub, cs.st("mpd", [g(H), g(PSI("j"))], "( j C_ N -> %s )" % CNC("j"))], CNC("j"))
    ihw = cs.st("simpld", [ih], "%s e. %s" % (WR("j"), XTL("E", "j", "L", "Q", "T")))
    ihc = cs.st("simprd", [ih], "%s e. %s" % (CV("j", PF("j")), D2))
    XZ = "( Z ` ( KSb ` <. N , suc j >. ) )"
    GX = "( ( G ` j ) ` %s )" % XZ
    ps = cs.st("syl2anc", [nO, jn, p.st("kpfsuc", [], "( ( N e. _om /\\ j e. N ) -> %s = ( %s KCons %s ) )" % (PF("suc j"), PF("j"), XZ))], "%s = ( %s KCons %s )" % (PF("suc j"), PF("j"), XZ))
    PK = "( %s KCons %s )" % (PF("j"), XZ)
    kc = cs.st("syl3anc", [jo, cs.st("a1i", [kh.mptex(p, PF("j"))], "%s e. _V" % PF("j")), cs.st("a1i", [p.st("fvex", [], "%s e. _V" % XZ)], "%s e. _V" % XZ),
                           p.st("kcvcons", [], "( ( j e. _om /\\ %s e. _V /\\ %s e. _V ) -> %s = ( %s KCons %s ) )" % (PF("j"), XZ, CV("suc j", PK), CV("j", PF("j")), GX))],
               "%s = ( %s KCons %s )" % (CV("suc j", PK), CV("j", PF("j")), GX))
    ce = cs.st("eqtrd", [cs.st("syl", [ps, p.st("!cong", [], "( %s = %s -> %s = %s )" % (PF("suc j"), PK, CV("suc j", PF("suc j")), CV("suc j", PK)))], "%s = %s" % (CV("suc j", PF("suc j")), CV("suc j", PK))), kc],
               "%s = ( %s KCons %s )" % (CV("suc j", PF("suc j")), CV("j", PF("j")), GX))
    HB = lambda k: "( ( %s e. %s /\\ %s e. %s ) -> ( ( G ` %s ) ` ( Z ` ( KSb ` <. N , suc %s >. ) ) ) e. %s )" % (CV(k, PF(k)), D2, WR(k), XTL("E", k, "L", "Q", "T"), k, k, KIL(DM_("E", k), WR(k), "T", "L"))
    gin = cs.st("mpd", [cs.st("jca", [ihc, ihw], "( %s e. %s /\\ %s e. %s )" % (CV("j", PF("j")), D2, WR("j"), XTL("E", "j", "L", "Q", "T"))), rsp_at(p, cs, "k", "j", "N", HB, g(HYPR2), jn)],
                      "%s e. %s" % (GX, KIL(DM_("E", "j"), WR("j"), "T", "L")))
    DEj = lambda x: KIL(DM_("E", "j"), x, "T", "L")
    gxl = cs.st("elin2d", [gin], "%s e. LW" % GX)
    CJ = CV("j", PF("j"))
    GK = "( %s KCons %s )" % (CJ, GX)
    cd = cs.st("eqeltrd", [ce, cs.st("syl2anc", [ihc, gxl, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (CJ, D2, GX, GK, D2))], "%s e. %s" % (GK, D2))],
               "%s e. %s" % (CV("suc j", PF("suc j")), D2))
    rbc = cs.st("syl22anc", [ihc, gxl, jo, sQ, p.st("krbcons", [], "( ( ( %s e. %s /\\ %s e. LW ) /\\ ( j e. _om /\\ Q e. %s ) ) -> %s = ( %s KCons %s ) )" % (CJ, D2, GX, D2, RB(GK, "suc j", "Q"), WR("j"), GX))],
                "%s = ( %s KCons %s )" % (RB(GK, "suc j", "Q"), WR("j"), GX))
    we = cs.st("eqtrd", [cs.st("syl", [ce, p.st("!cong", [], "( %s = %s -> %s = %s )" % (CV("suc j", PF("suc j")), GK, WR("suc j"), RB(GK, "suc j", "Q")))], "%s = %s" % (WR("suc j"), RB(GK, "suc j", "Q"))), rbc],
               "%s = ( %s KCons %s )" % (WR("suc j"), WR("j"), GX))
    tg = cs.st("sylc", [sj, g(TAGS("E", "N")), p.st("ssralv", [], "( suc j C_ N -> ( %s -> %s ) )" % (TAGS("E", "N"), TAGS("E", "suc j")))], TAGS("E", "suc j"))
    IUi = lambda x: "U_ y e. %s { ( %s KCons y ) }" % (DEj(x), x)
    IUE = "U_ g e. %s %s" % (XTL("E", "j", "L", "Q", "T"), IUi("g"))
    A1 = "( L e. %s /\\ Q e. %s /\\ T e. %s )" % (D1, D2, D3)
    A2 = "( E e. KEx /\\ j e. _om /\\ %s )" % TAGS("E", "suc j")
    xs = cs.st("syl2anc", [cs.st("3jca", [sL, sQ, sT], A1), cs.st("3jca", [sE, jo, tg], A2), p.st("kxtsnoc", [], "( ( %s /\\ %s ) -> %s = %s )" % (A1, A2, XTL("E", "suc j", "L", "Q", "T"), IUE))],
               "%s = %s" % (XTL("E", "suc j", "L", "Q", "T"), IUE))
    WK = "( %s KCons %s )" % (WR("j"), GX)
    sn = p.st("snid", [p.st("ovex", [], "%s e. _V" % WK)], "%s e. { %s }" % (WK, WK))
    e1 = cs.st("syl2anc", [gin, cs.st("a1i", [sn], "%s e. { %s }" % (WK, WK)),
                           p.st("eliuni", [p.st("!cong", [], "( y = %s -> { ( %s KCons y ) } = { %s } )" % (GX, WR("j"), WK))], "( ( %s e. %s /\\ %s e. { %s } ) -> %s e. %s )" % (GX, DEj(WR("j")), WK, WK, WK, IUi(WR("j"))))],
               "%s e. %s" % (WK, IUi(WR("j"))))
    e2 = cs.st("syl2anc", [ihw, e1, p.st("eliuni", [p.st("!cong", [], "( g = %s -> %s = %s )" % (WR("j"), IUi("g"), IUi(WR("j"))))],
                                         "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (WR("j"), XTL("E", "j", "L", "Q", "T"), WK, IUi(WR("j")), WK, IUE))], "%s e. %s" % (WK, IUE))
    wxs = cs.st("eqeltrd", [we, cs.st("eleqtrrd", [e2, xs], "%s e. %s" % (WK, XTL("E", "suc j", "L", "Q", "T")))], "%s e. %s" % (WR("suc j"), XTL("E", "suc j", "L", "Q", "T")))
    stp = cs.st("jca", [wxs, cd], CNC("suc j"))
    s1 = p.st("ex", [stp], "( %s -> ( suc j C_ N -> %s ) )" % (tstr((("j e. _om", PSI("j")), KXTCNVR2_H)), CNC("suc j")))
    s2 = p.st("ex", [s1], "( ( j e. _om /\\ %s ) -> %s )" % (PSI("j"), PSI("suc j")))
    s3 = p.st("ex", [s2], "( j e. _om -> ( %s -> %s ) )" % (PSI("j"), PSI("suc j")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PSI("N"))
    # at N : PF ( N ) = Z
    cf = Ctx(p, KXTCNVR2_H)
    nO = cf.get("N e. _om")
    q = cf.st("mpi", [p.st("ssid", [], "N C_ N"), cf.st("mpd", [cf.get(H), cf.st("syl", [nO, fin], PSI("N"))], "( N C_ N -> %s )" % CNC("N"))], CNC("N"))
    qw = cf.st("simpld", [q], "%s e. %s" % (WR("N"), XTL("E", "N", "L", "Q", "T")))
    zD = cf.st("simpld", [zfacts(cf)], "Z e. %s" % D2)
    e1 = cf.st("syl", [nO, p.st("nna0", [], "( N e. _om -> ( N +o (/) ) = N )")], "( N +o (/) ) = N")
    e2 = cf.st("fveq2d", [cf.st("opeq1d", [e1], "<. ( N +o (/) ) , N >. = <. N , N >.")], "( KSb ` <. ( N +o (/) ) , N >. ) = ( KSb ` <. N , N >. )")
    e3 = cf.st("syl2anc", [nO, cf.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("ksbadd", [], "( ( N e. _om /\\ (/) e. _om ) -> ( KSb ` <. ( N +o (/) ) , N >. ) = (/) )")],
               "( KSb ` <. ( N +o (/) ) , N >. ) = (/)")
    nn = cf.st("eqtr3d", [e2, e3], "( KSb ` <. N , N >. ) = (/)")
    cvv = Ctx(p, (cf.t, "a e. _om"))
    pz = cvv.st("eqtrd", [cvv.st("fveq2d", [cvv.st("oveq1d", [up(p, nn, "( KSb ` <. N , N >. ) = (/)", [cf.H, cvv.H])], "( ( KSb ` <. N , N >. ) +o a ) = ( (/) +o a )")],
                                         "( Z ` ( ( KSb ` <. N , N >. ) +o a ) ) = ( Z ` ( (/) +o a ) )"),
                          cvv.st("fveq2d", [cvv.st("syl", [cvv.get("a e. _om"), p.st("nna0r", [], "( a e. _om -> ( (/) +o a ) = a )")], "( (/) +o a ) = a")], "( Z ` ( (/) +o a ) ) = ( Z ` a )")],
                "( Z ` ( ( KSb ` <. N , N >. ) +o a ) ) = ( Z ` a )")
    PAN = "( a e. _om |-> ( Z ` ( ( KSb ` <. N , N >. ) +o a ) ) )"
    pm = p.st("mpteq2dva", [pz], "( %s -> %s = ( a e. _om |-> ( Z ` a ) ) )" % (cf.H, PAN))
    cbn = p.st("cbvmptv", [p.st("!cong", [], "( v = a -> ( Z ` ( ( KSb ` <. N , N >. ) +o v ) ) = ( Z ` ( ( KSb ` <. N , N >. ) +o a ) ) )")], "%s = %s" % (PF("N"), PAN))
    zf = cf.st("ffnd", [cf.st("syl", [zD, p.st("elmapi", [], "( Z e. %s -> Z : _om --> LW )" % D2)], "Z : _om --> LW")], "Z Fn _om")
    z5 = cf.st("sylib", [zf, p.st("dffn5", [], "( Z Fn _om <-> Z = ( a e. _om |-> ( Z ` a ) ) )")], "Z = ( a e. _om |-> ( Z ` a ) )")
    pzz = cf.st("eqtr4d", [cf.st("eqtrd", [cf.st("a1i", [cbn], "%s = %s" % (PF("N"), PAN)), pm], "%s = ( a e. _om |-> ( Z ` a ) )" % PF("N")), z5], "%s = Z" % PF("N"))
    cf.st("mpbid", [qw, cf.st("syl", [pzz, p.st("!cong", [], "( %s = Z -> ( %s e. %s <-> %s ) )" % (PF("N"), WR("N"), XTL("E", "N", "L", "Q", "T"), KXTCNVR2_C))], "( %s e. %s <-> %s )" % (WR("N"), XTL("E", "N", "L", "Q", "T"), KXTCNVR2_C))],
          KXTCNVR2_C)
    p.done()


def gen_konprew():
    p = P("konprew", "v2: when some coherent tree of an auxiliary former converts under ` KTw ` to a value, the unique one does.")
    c = Ctx(p, KONPREW_H)
    g = c.get
    assert "t'" not in _HT and "r'" not in _HT
    kin = kasm.apply(p, c, "ktwinj", KTWINJ_H, KTWINJ_C, {})
    nB = g("-. %s e. N" % BV)
    ex = c.st("sylib", [g("E. v e. %s %s" % (COt, PHI("v"))), p.st("cbvrexvw", [p.st("!cong", [], "( v = t' -> ( %s <-> %s ) )" % (PHI("v"), PHI("t'")))],
                                                                          "( E. v e. %s %s <-> E. t' e. %s %s )" % (COt, PHI("v"), COt, PHI("t'")))], "E. t' e. %s %s" % (COt, PHI("t'")))
    # at most one
    ca = Ctx(p, (c.t, ("t' e. %s" % COt, "r' e. %s" % COt)))
    cb = Ctx(p, (ca.t, (PHI("t'"), PHI("r'"))))
    Lb = lambda lab, st: up(p, lab, st, [c.H, ca.H, cb.H])
    tC = up(p, ca.get("t' e. %s" % COt), "t' e. %s" % COt, [ca.H, cb.H])
    sC = up(p, ca.get("r' e. %s" % COt), "r' e. %s" % COt, [ca.H, cb.H])
    pt, ps = cb.get(PHI("t'")), cb.get(PHI("r'"))
    tH = cb.st("sseldd", [Lb(kin, KTWINJ_C), tC], "t' e. %s" % HI)
    el = p.st("elabg", [p.st("!cong", [], "( w = t' -> ( %s <-> %s ) )" % (HIP("w"), HIP("t'")))], "( t' e. _V -> ( t' e. %s <-> %s ) )" % (HI, HIP("t'")))
    hp = cb.st("mpbid", [tH, cb.st("a1i", [p.st("ax-mp", [p.st("vex", [], "t' e. _V"), el], "( t' e. %s <-> %s )" % (HI, HIP("t'")))], "( t' e. %s <-> %s )" % (HI, HIP("t'")))], HIP("t'"))
    rfB = cb.st("simpld", [pt], "%s = %s" % (RF("t'"), BV))
    nR = cb.st("mtbird", [Lb(nB, "-. %s e. N" % BV), cb.st("eleq1d", [rfB], "( %s e. N <-> %s e. N )" % (RF("t'"), BV))], "-. %s e. N" % RF("t'"))
    AV = "A. v e. %s ( ( %s = %s /\\ %s = %s ) -> v = t' )" % (COt, RF("v"), RF("t'"), KTW("v"), KTW("t'"))
    av = cb.st("mpd", [nR, hp], AV)
    sv = rsp_at(p, cb, "v", "r'", COt, lambda v: "( ( %s = %s /\\ %s = %s ) -> %s = t' )" % (RF(v), RF("t'"), KTW(v), KTW("t'"), v), av, sC)
    e1 = cb.st("eqtr4d", [cb.st("simpld", [ps], "%s = %s" % (RF("r'"), BV)), rfB], "%s = %s" % (RF("r'"), RF("t'")))
    e2 = cb.st("eqtr4d", [cb.st("simprd", [ps], "%s = %s" % (KTW("r'"), PV)), cb.st("simprd", [pt], "%s = %s" % (KTW("t'"), PV))], "%s = %s" % (KTW("r'"), KTW("t'")))
    st = cb.st("mpd", [cb.st("jca", [e1, e2], "( %s = %s /\\ %s = %s )" % (RF("r'"), RF("t'"), KTW("r'"), KTW("t'"))), sv], "r' = t'")
    ts = cb.st("eqcomd", [st], "t' = r'")
    im = p.st("ex", [ts], "( %s -> ( ( %s /\\ %s ) -> t' = r' ) )" % (ca.H, PHI("t'"), PHI("r'")))
    r2 = p.st("ralrimivva", [im], "( %s -> A. t' e. %s A. r' e. %s ( ( %s /\\ %s ) -> t' = r' ) )" % (c.H, COt, COt, PHI("t'"), PHI("r'")))
    mo = p.st("rmo4", [p.st("!cong", [], "( t' = r' -> ( %s <-> %s ) )" % (PHI("t'"), PHI("r'")))],
              "( E* t' e. %s %s <-> A. t' e. %s A. r' e. %s ( ( %s /\\ %s ) -> t' = r' ) )" % (COt, PHI("t'"), COt, COt, PHI("t'"), PHI("r'")))
    rmo = c.st("sylibr", [r2, mo], "E* t' e. %s %s" % (COt, PHI("t'")))
    reu = c.st("sylibr", [c.st("jca", [ex, rmo], "( E. t' e. %s %s /\\ E* t' e. %s %s )" % (COt, PHI("t'"), COt, PHI("t'"))),
                          p.st("reu5", [], "( E! t' e. %s %s <-> ( E. t' e. %s %s /\\ E* t' e. %s %s ) )" % (COt, PHI("t'"), COt, PHI("t'"), COt, PHI("t'")))], "E! t' e. %s %s" % (COt, PHI("t'")))
    RAB = "{ t' e. %s | %s }" % (COt, PHI("t'"))
    RAB2 = "{ r' e. %s | %s }" % (COt, PHI("r'"))
    rc = c.st("syl", [reu, p.st("riotacl2", [], "( E! t' e. %s %s -> %s e. %s )" % (COt, PHI("t'"), PIV, RAB))], "%s e. %s" % (PIV, RAB))
    cr = p.st("cbvrabv", [p.st("!cong", [], "( t' = r' -> ( %s <-> %s ) )" % (PHI("t'"), PHI("r'")))], "%s = %s" % (RAB, RAB2))
    rc2 = c.st("eleqtrd", [rc, c.st("a1i", [cr], "%s = %s" % (RAB, RAB2))], "%s e. %s" % (PIV, RAB2))
    er = p.st("elrab", [p.st("!cong", [], "( r' = %s -> ( %s <-> %s ) )" % (PIV, PHI("r'"), PHI(PIV)))], "( %s e. %s <-> %s )" % (PIV, RAB2, KONPREW_C))
    c.st("sylib", [rc2, er], KONPREW_C)
    p.done()


if __name__ == "__main__":
    gen_kxtcnvr2()
    gen_konprew()
    open("k93a.msrc", "w").write("\n".join(kh.L) + "\n")
