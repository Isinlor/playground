#!/usr/bin/env python3
"""Step 4d (k63, second part): the pointwise form of k63a's transport.
` PF ( K ) ` (written out): the valuation of the first ` K ` binders read off
a valuation ` Z ` reached through ` N ` binders (Z shifted by ` N - K ` , as in
` kxtfld ` ).  kpfsuc: one more binder conses the value of binder ` K ` .
kxtcnvi: if ` Z ` is reached through the telescope ` F ` (model ` U ` ) and
the image under ` ( G ` k ) ` of each binder's value lies in binder ` k ` 's
domain of the telescope ` E ` (model ` T ` ) at the converted valuation of the
earlier binders, the converted ` Z ` is reached through ` E ` .
Writes k63b.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import up
from k13c import rsp_at
from k63a import CV, D1, D2, D3, XT, DM_, KIv, TAGS
del kh.L[:]

PF = lambda K: "( v e. _om |-> ( Z ` ( ( KSb ` <. N , %s >. ) +o v ) ) )" % K


def gen_kpfsuc():
    p = P("kpfsuc", "The valuation of the first ` M + 1 ` binders read off a valuation reached through ` N ` binders is that of the first ` M ` binders extended by the value of binder ` M ` .")
    c = Ctx(p, ("N e. _om", "M e. N"))
    nO, mN = c.get("N e. _om"), c.get("M e. N")
    A = "( KSb ` <. N , suc M >. )"
    aN = c.st("simpld", [c.st("syl2anc", [nO, mN, p.st("ksbreg", [], "( ( N e. _om /\\ M e. N ) -> ( %s e. N /\\ ( KSb ` <. N , suc %s >. ) = M ) )" % (A, A))],
                              "( %s e. N /\\ ( KSb ` <. N , suc %s >. ) = M )" % (A, A))], "%s e. N" % A)
    aO = c.st("syl2anc", [aN, nO, p.st("elnn", [], "( ( %s e. N /\\ N e. _om ) -> %s e. _om )" % (A, A))], "%s e. _om" % A)
    sg = c.st("syl2anc", [nO, mN, p.st("ksbsucg", [], "( ( N e. _om /\\ M e. N ) -> ( KSb ` <. N , M >. ) = suc %s )" % A)], "( KSb ` <. N , M >. ) = suc %s" % A)
    PFm, PFs = PF("M"), PF("suc M")
    ZA = "( Z ` %s )" % A
    IF = lambda j: "if ( %s = (/) , %s , ( %s ` U. %s ) )" % (j, ZA, PFm, j)
    kv = p.st("mp2an", [kh.mptex(p, PFm), p.st("fvex", [], "%s e. _V" % ZA),
                        p.st("kconsval", [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s KCons %s ) = ( j e. _om |-> %s ) )" % (PFm, ZA, PFm, ZA, IF("j")))],
              "( %s KCons %s ) = ( j e. _om |-> %s )" % (PFm, ZA, IF("j")))
    LJ = lambda j: "( Z ` ( %s +o %s ) )" % (A, j)
    cj = Ctx(p, (c.t, "j e. _om"))
    # j = (/)
    c0 = Ctx(p, (cj.t, "j = (/)"))
    j0 = c0.get("j = (/)")
    l0 = c0.st("eqtrd", [c0.st("fveq2d", [c0.st("oveq2d", [j0], "( %s +o j ) = ( %s +o (/) )" % (A, A))], "%s = %s" % (LJ("j"), LJ("(/)"))),
                         c0.st("fveq2d", [c0.st("syl", [up(p, aO, "%s e. _om" % A, [c.H, cj.H, c0.H]), p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (A, A, A))], "( %s +o (/) ) = %s" % (A, A))],
                                "%s = %s" % (LJ("(/)"), ZA))], "%s = %s" % (LJ("j"), ZA))
    e0 = c0.st("eqtr4d", [l0, c0.st("iftrued", [j0], "%s = %s" % (IF("j"), ZA))], "%s = %s" % (LJ("j"), IF("j")))
    # j = suc u1
    cn = Ctx(p, (cj.t, "-. j = (/)"))
    jo = up(p, cj.get("j e. _om"), "j e. _om", [cj.H, cn.H])
    ex = cn.st("syl2anc", [jo, cn.st("neqned", [cn.get("-. j = (/)")], "j =/= (/)"), p.st("nnsuc", [], "( ( j e. _om /\\ j =/= (/) ) -> E. u1 e. _om j = suc u1 )")], "E. u1 e. _om j = suc u1")
    ca = Ctx(p, (cn.t, "u1 e. _om"))
    cs = Ctx(p, (ca.t, "j = suc u1"))
    chs = [c.H, cj.H, cn.H, ca.H, cs.H]
    uo, js = cs.get("u1 e. _om"), cs.get("j = suc u1")
    uj = cs.st("eqtrd", [cs.st("unieqd", [js], "U. j = U. suc u1"), cs.st("syl", [cs.st("syl", [uo, p.st("nnon", [], "( u1 e. _om -> u1 e. On )")], "u1 e. On"), p.st("onunisuc", [], "( u1 e. On -> U. suc u1 = u1 )")], "U. suc u1 = u1")],
               "U. j = u1")
    PV = lambda x: "( Z ` ( ( KSb ` <. N , M >. ) +o %s ) )" % x
    fv = cs.st("syl", [uo, p.st("fvmpt", [p.st("!cong", [], "( v = u1 -> %s = %s )" % (PV("v"), PV("u1"))), p.st("eqid", [], "%s = %s" % (PFm, PFm)), p.st("fvex", [], "%s e. _V" % PV("u1"))], "( u1 e. _om -> ( %s ` u1 ) = %s )" % (PFm, PV("u1")))],
               "( %s ` u1 ) = %s" % (PFm, PV("u1")))
    aOs = up(p, aO, "%s e. _om" % A, chs)
    ad1 = cs.st("oveq1d", [up(p, sg, "( KSb ` <. N , M >. ) = suc %s" % A, chs)], "( ( KSb ` <. N , M >. ) +o u1 ) = ( suc %s +o u1 )" % A)
    ad2 = cs.st("syl2anc", [aOs, uo, p.st("nnsucadd", [], "( ( %s e. _om /\\ u1 e. _om ) -> ( suc %s +o u1 ) = ( %s +o suc u1 ) )" % (A, A, A))], "( suc %s +o u1 ) = ( %s +o suc u1 )" % (A, A))
    ad3 = cs.st("oveq2d", [cs.st("eqcomd", [js], "suc u1 = j")], "( %s +o suc u1 ) = ( %s +o j )" % (A, A))
    ad = cs.st("eqtrd", [cs.st("eqtrd", [ad1, ad2], "( ( KSb ` <. N , M >. ) +o u1 ) = ( %s +o suc u1 )" % A), ad3], "( ( KSb ` <. N , M >. ) +o u1 ) = ( %s +o j )" % A)
    nj = up(p, cn.get("-. j = (/)"), "-. j = (/)", [cn.H, ca.H, cs.H])
    r1 = cs.st("eqtrd", [cs.st("iffalsed", [nj], "%s = ( %s ` U. j )" % (IF("j"), PFm)), cs.st("fveq2d", [uj], "( %s ` U. j ) = ( %s ` u1 )" % (PFm, PFm))], "%s = ( %s ` u1 )" % (IF("j"), PFm))
    r2 = cs.st("eqtrd", [cs.st("eqtrd", [r1, fv], "%s = %s" % (IF("j"), PV("u1"))), cs.st("fveq2d", [ad], "%s = %s" % (PV("u1"), LJ("j")))], "%s = %s" % (IF("j"), LJ("j")))
    es = cs.st("eqcomd", [r2], "%s = %s" % (LJ("j"), IF("j")))
    rs = p.st("rexlimdva", [p.st("ex", [es], "( %s -> ( j = suc u1 -> %s = %s ) )" % (ca.H, LJ("j"), IF("j")))], "( %s -> ( E. u1 e. _om j = suc u1 -> %s = %s ) )" % (cn.H, LJ("j"), IF("j")))
    en = cn.st("mpd", [ex, rs], "%s = %s" % (LJ("j"), IF("j")))
    ej = p.st("pm2.61dan", [e0, en], "( %s -> %s = %s )" % (cj.H, LJ("j"), IF("j")))
    mq = p.st("mpteq2dva", [ej], "( %s -> ( j e. _om |-> %s ) = ( j e. _om |-> %s ) )" % (c.H, LJ("j"), IF("j")))
    cb = p.st("cbvmptv", [p.st("!cong", [], "( v = j -> ( Z ` ( %s +o v ) ) = %s )" % (A, LJ("j")))], "%s = ( j e. _om |-> %s )" % (PFs, LJ("j")))
    c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cb], "%s = ( j e. _om |-> %s )" % (PFs, LJ("j"))), mq], "%s = ( j e. _om |-> %s )" % (PFs, IF("j"))),
                    c.st("a1i", [kv], "( %s KCons %s ) = ( j e. _om |-> %s )" % (PFm, ZA, IF("j")))], "%s = ( %s KCons %s )" % (PFs, PFm, ZA))
    p.done()


HYPI = "A. k e. N ( ( G ` k ) ` ( Z ` ( KSb ` <. N , suc k >. ) ) ) e. %s" % KIv(DM_("E", "k"), CV("k", PF("k")), "T")
KXTCNVI_H = ((("S e. %s" % D1, "R e. %s" % D2), ("T e. %s" % D3, "U e. %s" % D3)), (("E e. KEx", "F e. KEx", "N e. _om"), (TAGS("E", "N"), TAGS("F", "N"))),
             ("Z e. %s" % XT("F", "N", "R", "U"), HYPI))


def gen_kxtcnvi():
    p = P("kxtcnvi", "A valuation reached through a telescope, converted by the functions ` ( G ` k ) ` , is reached through another telescope when each converted value lies in that telescope's binder domain at the converted earlier values.")
    H = tstr(KXTCNVI_H)
    CNC = lambda m: "%s e. %s" % (CV(m, PF(m)), XT("E", m, "R", "T"))
    PSI = lambda m: "( %s -> ( %s C_ N -> %s ) )" % (H, m, CNC(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "j", "suc j", "N")]
    BIG = "( %s X. ( %s X. %s ) )" % (D1, D2, D3)
    # facts on Z shared by the base and the step: Z e. D2 and its shift by N is R
    KSH = lambda e, r: "( %s -> A. q e. %s ( q e. %s /\\ A. v e. _om ( q ` ( N +o v ) ) = ( %s ` v ) ) )" % (TAGS(e, "N"), XT(e, "N", r, "U"), D2, r)
    QB = lambda q: "( %s e. %s /\\ A. v e. _om ( %s ` ( N +o v ) ) = ( R ` v ) )" % (q, D2, q)

    def zfacts(c):
        g = c.get
        sS, sR, sU, sF, nO = g("S e. %s" % D1), g("R e. %s" % D2), g("U e. %s" % D3), g("F e. KEx"), g("N e. _om")
        k1 = c.st("sylc", [nO, c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)),
                           p.st("kxtsh", [], "( N e. _om -> ( ( S e. %s /\\ U e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (D1, D3, D2, KSH("e", "r")))], "A. e e. KEx A. r e. %s %s" % (D2, KSH("e", "r")))
        k2 = c.st("sylc", [c.st("jca", [sF, sR], "( F e. KEx /\\ R e. %s )" % D2), k1,
                           p.st("rspc2v", [p.st("!cong", [], "( e = F -> ( %s <-> %s ) )" % (KSH("e", "r"), KSH("F", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (KSH("F", "r"), KSH("F", "R")))],
                                "( ( F e. KEx /\\ R e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (D2, D2, KSH("e", "r"), KSH("F", "R")))], KSH("F", "R"))
        k3 = c.st("mpd", [g(TAGS("F", "N")), k2], "A. q e. %s %s" % (XT("F", "N", "R", "U"), QB("q")))
        return rsp_at(p, c, "q", "Z", XT("F", "N", "R", "U"), QB, k3, g("Z e. %s" % XT("F", "N", "R", "U")))

    # ---------------------------------------------------------------- base
    cb = Ctx(p, (KXTCNVI_H, "(/) C_ N"))
    g = cb.get
    sS, sR, sT, sE, nO = g("S e. %s" % D1), g("R e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("N e. _om")
    zf = zfacts(cb)
    zsh = cb.st("simprd", [zf], "A. v e. _om ( Z ` ( N +o v ) ) = ( R ` v )")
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
    X = "<. S , <. R , T >. >."
    rt = cb.st("opelxpd", [sR, sT], "<. R , T >. e. ( %s X. %s )" % (D2, D3))
    xin = cb.st("opelxpd", [sS, rt], "%s e. %s" % (X, BIG))
    kx = cb.st("syl2anc", [xin, sE, p.st("kxt0", [], "( ( %s e. %s /\\ E e. KEx ) -> %s = { ( 1st ` ( 2nd ` %s ) ) } )" % (X, BIG, XT("E", "(/)", "R", "T"), X))],
               "%s = { ( 1st ` ( 2nd ` %s ) ) }" % (XT("E", "(/)", "R", "T"), X))
    o2 = cb.st("syl2anc", [cb.st("elexd", [sS], "S e. _V"), cb.st("a1i", [p.st("opex", [], "<. R , T >. e. _V")], "<. R , T >. e. _V"),
                           p.st("op2ndg", [], "( ( S e. _V /\\ <. R , T >. e. _V ) -> ( 2nd ` %s ) = <. R , T >. )" % X)], "( 2nd ` %s ) = <. R , T >." % X)
    o1 = cb.st("syl2anc", [cb.st("elexd", [sR], "R e. _V"), cb.st("elexd", [sT], "T e. _V"), p.st("op1stg", [], "( ( R e. _V /\\ T e. _V ) -> ( 1st ` <. R , T >. ) = R )")], "( 1st ` <. R , T >. ) = R")
    o = cb.st("eqtrd", [cb.st("fveq2d", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. R , T >. )" % X), o1], "( 1st ` ( 2nd ` %s ) ) = R" % X)
    kxr = cb.st("eqtrd", [kx, cb.st("sneqd", [o], "{ ( 1st ` ( 2nd ` %s ) ) } = { R }" % X)], "%s = { R }" % XT("E", "(/)", "R", "T"))
    rin = cb.st("eleqtrrd", [cb.st("syl", [sR, p.st("snidg", [], "( R e. %s -> R e. { R } )" % D2)], "R e. { R }"), kxr], "R e. %s" % XT("E", "(/)", "R", "T"))
    base = p.st("ex", [cb.st("eqeltrd", [c0, rin], CNC("(/)"))], PSI("(/)"))
    # ---------------------------------------------------------------- step
    cs = Ctx(p, ((("j e. _om", PSI("j")), KXTCNVI_H), "suc j C_ N"))
    g = cs.get
    jo, sj = g("j e. _om"), g("suc j C_ N")
    sS, sR, sT, sE, nO = g("S e. %s" % D1), g("R e. %s" % D2), g("T e. %s" % D3), g("E e. KEx"), g("N e. _om")
    jn = cs.st("syl", [sj, p.st("ax-mp", [p.st("vex", [], "j e. _V"), p.st("sucssel", [], "( j e. _V -> ( suc j C_ N -> j e. N ) )")], "( suc j C_ N -> j e. N )")], "j e. N")
    jsub = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "j C_ suc j")], "j C_ suc j"), sj], "j C_ N")
    ih = cs.st("mpd", [jsub, cs.st("mpd", [g(H), g(PSI("j"))], "( j C_ N -> %s )" % CNC("j"))], CNC("j"))
    XZ = "( Z ` ( KSb ` <. N , suc j >. ) )"
    GX = "( ( G ` j ) ` %s )" % XZ
    ps = cs.st("syl2anc", [nO, jn, p.st("kpfsuc", [], "( ( N e. _om /\\ j e. N ) -> %s = ( %s KCons %s ) )" % (PF("suc j"), PF("j"), XZ))], "%s = ( %s KCons %s )" % (PF("suc j"), PF("j"), XZ))
    kc = cs.st("syl3anc", [jo, cs.st("a1i", [kh.mptex(p, PF("j"))], "%s e. _V" % PF("j")), cs.st("a1i", [p.st("fvex", [], "%s e. _V" % XZ)], "%s e. _V" % XZ),
                           p.st("kcvcons", [], "( ( j e. _om /\\ %s e. _V /\\ %s e. _V ) -> %s = ( %s KCons %s ) )" % (PF("j"), XZ, CV("suc j", "( %s KCons %s )" % (PF("j"), XZ)), CV("j", PF("j")), GX))],
               "%s = ( %s KCons %s )" % (CV("suc j", "( %s KCons %s )" % (PF("j"), XZ)), CV("j", PF("j")), GX))
    ce = cs.st("eqtrd", [cs.st("syl", [ps, p.st("!cong", [], "( %s = ( %s KCons %s ) -> %s = %s )" % (PF("suc j"), PF("j"), XZ, CV("suc j", PF("suc j")), CV("suc j", "( %s KCons %s )" % (PF("j"), XZ))))],
                                 "%s = %s" % (CV("suc j", PF("suc j")), CV("suc j", "( %s KCons %s )" % (PF("j"), XZ)))), kc], "%s = ( %s KCons %s )" % (CV("suc j", PF("suc j")), CV("j", PF("j")), GX))
    HB = lambda k: "( ( G ` %s ) ` ( Z ` ( KSb ` <. N , suc %s >. ) ) ) e. %s" % (k, k, KIv(DM_("E", k), CV(k, PF(k)), "T"))
    gin = rsp_at(p, cs, "k", "j", "N", HB, g(HYPI), jn)
    tg = cs.st("sylc", [sj, g(TAGS("E", "N")), p.st("ssralv", [], "( suc j C_ N -> ( %s -> %s ) )" % (TAGS("E", "N"), TAGS("E", "suc j")))], TAGS("E", "suc j"))
    DE = lambda x: KIv(DM_("E", "j"), x, "T")
    IUi = lambda x: "U_ y e. %s { ( %s KCons y ) }" % (DE(x), x)
    IUE = "U_ g e. %s %s" % (XT("E", "j", "R", "T"), IUi("g"))
    A1 = "( S e. %s /\\ R e. %s /\\ T e. %s )" % (D1, D2, D3)
    A2 = "( E e. KEx /\\ j e. _om /\\ %s )" % TAGS("E", "suc j")
    xs = cs.st("syl2anc", [cs.st("3jca", [sS, sR, sT], A1), cs.st("3jca", [sE, jo, tg], A2), p.st("kxtsnoc", [], "( ( %s /\\ %s ) -> %s = %s )" % (A1, A2, XT("E", "suc j", "R", "T"), IUE))],
               "%s = %s" % (XT("E", "suc j", "R", "T"), IUE))
    CJ = CV("j", PF("j"))
    GK = "( %s KCons %s )" % (CJ, GX)
    sn = p.st("snid", [p.st("ovex", [], "%s e. _V" % GK)], "%s e. { %s }" % (GK, GK))
    e1 = cs.st("syl2anc", [gin, cs.st("a1i", [sn], "%s e. { %s }" % (GK, GK)),
                           p.st("eliuni", [p.st("!cong", [], "( y = %s -> { ( %s KCons y ) } = { %s } )" % (GX, CJ, GK))], "( ( %s e. %s /\\ %s e. { %s } ) -> %s e. %s )" % (GX, DE(CJ), GK, GK, GK, IUi(CJ)))],
               "%s e. %s" % (GK, IUi(CJ)))
    e2 = cs.st("syl2anc", [ih, e1, p.st("eliuni", [p.st("!cong", [], "( g = %s -> %s = %s )" % (CJ, IUi("g"), IUi(CJ)))], "( ( %s e. %s /\\ %s e. %s ) -> %s e. %s )" % (CJ, XT("E", "j", "R", "T"), GK, IUi(CJ), GK, IUE))],
               "%s e. %s" % (GK, IUE))
    stp = cs.st("eqeltrd", [ce, cs.st("eleqtrrd", [e2, xs], "%s e. %s" % (GK, XT("E", "suc j", "R", "T")))], CNC("suc j"))
    s1 = p.st("ex", [stp], "( %s -> ( suc j C_ N -> %s ) )" % (tstr((("j e. _om", PSI("j")), KXTCNVI_H)), CNC("suc j")))
    s2 = p.st("ex", [s1], "( ( j e. _om /\\ %s ) -> %s )" % (PSI("j"), PSI("suc j")))
    s3 = p.st("ex", [s2], "( j e. _om -> ( %s -> %s ) )" % (PSI("j"), PSI("suc j")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PSI("N"))
    # at N : PF ( N ) = Z
    cf = Ctx(p, KXTCNVI_H)
    nO = cf.get("N e. _om")
    q = cf.st("mpi", [p.st("ssid", [], "N C_ N"), cf.st("mpd", [cf.get(H), cf.st("syl", [nO, fin], PSI("N"))], "( N C_ N -> %s )" % CNC("N"))], CNC("N"))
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
    cf.st("mpbid", [q, cf.st("syl", [pzz, p.st("!cong", [], "( %s = Z -> ( %s <-> %s e. %s ) )" % (PF("N"), CNC("N"), CV("N", "Z"), XT("E", "N", "R", "T")))],
                             "( %s <-> %s e. %s )" % (CNC("N"), CV("N", "Z"), XT("E", "N", "R", "T")))], "%s e. %s" % (CV("N", "Z"), XT("E", "N", "R", "T")))
    p.done()


if __name__ == "__main__":
    gen_kpfsuc()
    gen_kxtcnvi()
    open("k63b.msrc", "w").write("\n".join(kh.L) + "\n")
