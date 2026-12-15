#!/usr/bin/env python3
"""Step 4d (k63, first part): valuations reached through two telescopes
related binder by binder by a family of maps ` G ` (DESIGN4d.md, "the one
transport lemma").  ` CV ` (written out, not a definition): the valuation
` z ` with the value at position ` i e. K ` (binder ` K - 1 - i ` , that is
` ( KSb ` <. K , suc i >. ) ` ) sent through that binder's map.  kcvcons:
converting after one more binder is converting the earlier ones and
sending the new value through the new binder's map.  kxtcnv: when at
every reached valuation ` z ` of the source telescope ` F ` (model ` U ` )
binder ` k ` 's values in the target telescope ` E ` (model ` T ` ) at the
converted valuation are the image under the function ` ( G ` k ) ` of its
values in ` F ` , the valuations reached through ` E ` are exactly the
converted valuations reached through ` F ` .  Writes k63a.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import up
from k13c import ral_intro, rsp_at
from kind import tstr
del kh.L[:]

D2 = "( LW ^m _om )"
CV = lambda K, z: "( i e. _om |-> if ( i e. %s , ( ( G ` ( KSb ` <. %s , suc i >. ) ) ` ( %s ` i ) ) , ( %s ` i ) ) )" % (K, K, z, z)
CVi = lambda K, z, j: "if ( %s e. %s , ( ( G ` ( KSb ` <. %s , suc %s >. ) ) ` ( %s ` %s ) ) , ( %s ` %s ) )" % (j, K, K, j, z, j, z, j)


def gen_kcvcons():
    p = P("kcvcons", "Converting a valuation extended by one value, after one more binder, is converting the valuation and sending the value through the new binder's map.")
    H = ("K e. _om", "A e. _V", "B e. _V")
    c = Ctx(p, H)
    ko, zv, yv = c.get("K e. _om"), c.get("A e. _V"), c.get("B e. _V")
    ordk = c.st("syl", [ko, p.st("nnord", [], "( K e. _om -> Ord K )")], "Ord K")
    ZY = "( A KCons B )"
    GKy = "( ( G ` K ) ` B )"
    CVK = CV("K", "A")
    cvv = p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % CVK)
    RHSF = "( j1 e. _om |-> if ( j1 = (/) , %s , ( %s ` U. j1 ) ) )" % (GKy, CVK)
    kv = c.st("syl2anc", [c.st("a1i", [cvv], "%s e. _V" % CVK), c.st("a1i", [p.st("fvex", [], "%s e. _V" % GKy)], "%s e. _V" % GKy),
                          p.st("kconsval", [], "( ( %s e. _V /\\ %s e. _V ) -> ( %s KCons %s ) = %s )" % (CVK, GKy, CVK, GKy, RHSF))], "( %s KCons %s ) = %s" % (CVK, GKy, RHSF))
    LJ = CVi("suc K", ZY, "j1")
    RJ = "if ( j1 = (/) , %s , ( %s ` U. j1 ) )" % (GKy, CVK)
    cj = Ctx(p, (c.t, "j1 e. _om"))
    chj = [c.H, cj.H]
    # j1 = (/)
    c0 = Ctx(p, (cj.t, "j1 = (/)"))
    ch0 = chj + [c0.H]
    L0 = lambda lab, st: up(p, lab, st, ch0)
    j0 = c0.get("j1 = (/)")
    z0 = c0.st("syl", [L0(ordk, "Ord K"), p.st("0elsuc", [], "( Ord K -> (/) e. suc K )")], "(/) e. suc K")
    jin = c0.st("eqeltrd", [j0, z0], "j1 e. suc K")
    l1 = c0.st("iftrued", [jin], "%s = ( ( G ` ( KSb ` <. suc K , suc j1 >. ) ) ` ( %s ` j1 ) )" % (LJ, ZY))
    sj = c0.st("eqtrd", [c0.st("suceqd", [j0], "suc j1 = suc (/)"), c0.st("a1i", [p.st("eqcomi", [p.st("df-1o", [], "1o = suc (/)")], "suc (/) = 1o")], "suc (/) = 1o")], "suc j1 = 1o")
    kb = c0.st("eqtrd", [c0.st("fveq2d", [c0.st("opeq2d", [sj], "<. suc K , suc j1 >. = <. suc K , 1o >.")], "( KSb ` <. suc K , suc j1 >. ) = ( KSb ` <. suc K , 1o >. )"),
                         c0.st("syl", [L0(ko, "K e. _om"), p.st("ksb1", [], "( K e. _om -> ( KSb ` <. suc K , 1o >. ) = K )")], "( KSb ` <. suc K , 1o >. ) = K")], "( KSb ` <. suc K , suc j1 >. ) = K")
    zy0 = c0.st("eqtrd", [c0.st("fveq2d", [j0], "( %s ` j1 ) = ( %s ` (/) )" % (ZY, ZY)),
                          c0.st("syl2anc", [L0(zv, "A e. _V"), L0(yv, "B e. _V"), p.st("kconsv0", [], "( ( A e. _V /\\ B e. _V ) -> ( %s ` (/) ) = B )" % ZY)], "( %s ` (/) ) = B" % ZY)],
                 "( %s ` j1 ) = B" % ZY)
    l2 = c0.st("fveq12d", [c0.st("fveq2d", [kb], "( G ` ( KSb ` <. suc K , suc j1 >. ) ) = ( G ` K )"), zy0],
               "( ( G ` ( KSb ` <. suc K , suc j1 >. ) ) ` ( %s ` j1 ) ) = %s" % (ZY, GKy))
    r0 = c0.st("iftrued", [j0], "%s = %s" % (RJ, GKy))
    e0 = c0.st("eqtr4d", [c0.st("eqtrd", [l1, l2], "%s = %s" % (LJ, GKy)), r0], "%s = %s" % (LJ, RJ))
    # j1 = suc u1
    cn = Ctx(p, (cj.t, "-. j1 = (/)"))
    chn = chj + [cn.H]
    jo = up(p, cj.get("j1 e. _om"), "j1 e. _om", [cj.H, cn.H])
    ex = cn.st("syl2anc", [jo, cn.st("neqned", [cn.get("-. j1 = (/)")], "j1 =/= (/)"), p.st("nnsuc", [], "( ( j1 e. _om /\\ j1 =/= (/) ) -> E. u1 e. _om j1 = suc u1 )")], "E. u1 e. _om j1 = suc u1")
    ca = Ctx(p, (cn.t, "u1 e. _om"))
    cs = Ctx(p, (ca.t, "j1 = suc u1"))
    chs = chn + [ca.H, cs.H]
    Ls = lambda lab, st: up(p, lab, st, chs)
    uo, js = cs.get("u1 e. _om"), cs.get("j1 = suc u1")
    uj = cs.st("eqtrd", [cs.st("unieqd", [js], "U. j1 = U. suc u1"), cs.st("syl", [cs.st("syl", [uo, p.st("nnon", [], "( u1 e. _om -> u1 e. On )")], "u1 e. On"), p.st("onunisuc", [], "( u1 e. On -> U. suc u1 = u1 )")], "U. suc u1 = u1")], "U. j1 = u1")
    fvc = p.st("fvmpt", [p.st("!cong", [], "( i = u1 -> %s = %s )" % (CVi("K", "A", "i"), CVi("K", "A", "u1"))), p.st("eqid", [], "%s = %s" % (CVK, CVK)),
                         p.st("ifex", [p.st("fvex", [], "( ( G ` ( KSb ` <. K , suc u1 >. ) ) ` ( A ` u1 ) ) e. _V"), p.st("fvex", [], "( A ` u1 ) e. _V")], "%s e. _V" % CVi("K", "A", "u1"))],
                "( u1 e. _om -> ( %s ` u1 ) = %s )" % (CVK, CVi("K", "A", "u1")))
    nj = up(p, cn.get("-. j1 = (/)"), "-. j1 = (/)", [cn.H, ca.H, cs.H])
    r1 = cs.st("eqtrd", [cs.st("eqtrd", [cs.st("iffalsed", [nj], "%s = ( %s ` U. j1 )" % (RJ, CVK)), cs.st("fveq2d", [uj], "( %s ` U. j1 ) = ( %s ` u1 )" % (CVK, CVK))], "%s = ( %s ` u1 )" % (RJ, CVK)),
                         cs.st("syl", [uo, fvc], "( %s ` u1 ) = %s" % (CVK, CVi("K", "A", "u1")))], "%s = %s" % (RJ, CVi("K", "A", "u1")))
    zyj = cs.st("eqtrd", [cs.st("fveq2d", [js], "( %s ` j1 ) = ( %s ` suc u1 )" % (ZY, ZY)),
                          cs.st("syl3anc", [Ls(zv, "A e. _V"), Ls(yv, "B e. _V"), uo, p.st("kconsvs", [], "( ( A e. _V /\\ B e. _V /\\ u1 e. _om ) -> ( %s ` suc u1 ) = ( A ` u1 ) )" % ZY)], "( %s ` suc u1 ) = ( A ` u1 )" % ZY)],
                  "( %s ` j1 ) = ( A ` u1 )" % ZY)
    sib = cs.st("bitr4d", [cs.st("eleq1d", [js], "( j1 e. suc K <-> suc u1 e. suc K )"), cs.st("syl", [Ls(ordk, "Ord K"), p.st("ordsucelsuc", [], "( Ord K -> ( u1 e. K <-> suc u1 e. suc K ) )")], "( u1 e. K <-> suc u1 e. suc K )")],
                "( j1 e. suc K <-> u1 e. K )")
    # u1 e. K
    ct = Ctx(p, (cs.t, "u1 e. K"))
    cht = chs + [ct.H]
    Lt = lambda lab, st: up(p, lab, st, [cs.H, ct.H])
    uk = ct.get("u1 e. K")
    jk = ct.st("mpbird", [uk, Lt(sib, "( j1 e. suc K <-> u1 e. K )")], "j1 e. suc K")
    lt1 = ct.st("iftrued", [jk], "%s = ( ( G ` ( KSb ` <. suc K , suc j1 >. ) ) ` ( %s ` j1 ) )" % (LJ, ZY))
    sbs = ct.st("eqtrd", [ct.st("fveq2d", [ct.st("opeq2d", [ct.st("suceqd", [Lt(js, "j1 = suc u1")], "suc j1 = suc suc u1")], "<. suc K , suc j1 >. = <. suc K , suc suc u1 >.")],
                                         "( KSb ` <. suc K , suc j1 >. ) = ( KSb ` <. suc K , suc suc u1 >. )"),
                          ct.st("syl2anc", [up(p, ko, "K e. _om", cht), uk, p.st("ksbss", [], "( ( K e. _om /\\ u1 e. K ) -> ( KSb ` <. suc K , suc suc u1 >. ) = ( KSb ` <. K , suc u1 >. ) )")],
                                "( KSb ` <. suc K , suc suc u1 >. ) = ( KSb ` <. K , suc u1 >. )")], "( KSb ` <. suc K , suc j1 >. ) = ( KSb ` <. K , suc u1 >. )")
    lt2 = ct.st("fveq12d", [ct.st("fveq2d", [sbs], "( G ` ( KSb ` <. suc K , suc j1 >. ) ) = ( G ` ( KSb ` <. K , suc u1 >. ) )"), Lt(zyj, "( %s ` j1 ) = ( A ` u1 )" % ZY)],
                "( ( G ` ( KSb ` <. suc K , suc j1 >. ) ) ` ( %s ` j1 ) ) = ( ( G ` ( KSb ` <. K , suc u1 >. ) ) ` ( A ` u1 ) )" % ZY)
    rt = ct.st("eqtrd", [Lt(r1, "%s = %s" % (RJ, CVi("K", "A", "u1"))), ct.st("iftrued", [uk], "%s = ( ( G ` ( KSb ` <. K , suc u1 >. ) ) ` ( A ` u1 ) )" % CVi("K", "A", "u1"))],
               "%s = ( ( G ` ( KSb ` <. K , suc u1 >. ) ) ` ( A ` u1 ) )" % RJ)
    et = ct.st("eqtr4d", [ct.st("eqtrd", [lt1, lt2], "%s = ( ( G ` ( KSb ` <. K , suc u1 >. ) ) ` ( A ` u1 ) )" % LJ), rt], "%s = %s" % (LJ, RJ))
    # -. u1 e. K
    cf = Ctx(p, (cs.t, "-. u1 e. K"))
    Lf = lambda lab, st: up(p, lab, st, [cs.H, cf.H])
    nuk = cf.get("-. u1 e. K")
    njk = cf.st("mtbird", [nuk, Lf(sib, "( j1 e. suc K <-> u1 e. K )")], "-. j1 e. suc K")
    lf1 = cf.st("eqtrd", [cf.st("iffalsed", [njk], "%s = ( %s ` j1 )" % (LJ, ZY)), Lf(zyj, "( %s ` j1 ) = ( A ` u1 )" % ZY)], "%s = ( A ` u1 )" % LJ)
    rf = cf.st("eqtrd", [Lf(r1, "%s = %s" % (RJ, CVi("K", "A", "u1"))), cf.st("iffalsed", [nuk], "%s = ( A ` u1 )" % CVi("K", "A", "u1"))], "%s = ( A ` u1 )" % RJ)
    ef = cf.st("eqtr4d", [lf1, rf], "%s = %s" % (LJ, RJ))
    es = p.st("pm2.61dan", [et, ef], "( %s -> %s = %s )" % (cs.H, LJ, RJ))
    rs = p.st("rexlimdva", [p.st("ex", [es], "( %s -> ( j1 = suc u1 -> %s = %s ) )" % (ca.H, LJ, RJ))], "( %s -> ( E. u1 e. _om j1 = suc u1 -> %s = %s ) )" % (cn.H, LJ, RJ))
    en = cn.st("mpd", [ex, rs], "%s = %s" % (LJ, RJ))
    ej = p.st("pm2.61dan", [e0, en], "( %s -> %s = %s )" % (cj.H, LJ, RJ))
    mq = p.st("mpteq2dva", [ej], "( %s -> ( j1 e. _om |-> %s ) = %s )" % (c.H, LJ, RHSF))
    LV = CV("suc K", ZY)
    cb = p.st("cbvmptv", [p.st("!cong", [], "( i = j1 -> %s = %s )" % (CVi("suc K", ZY, "i"), LJ))], "%s = ( j1 e. _om |-> %s )" % (LV, LJ))
    c.st("eqtr4d", [c.st("eqtrd", [c.st("a1i", [cb], "%s = ( j1 e. _om |-> %s )" % (LV, LJ)), mq], "%s = %s" % (LV, RHSF)), kv], "%s = ( %s KCons %s )" % (LV, CVK, GKy))
    p.done()


D1, D3 = "( _om ^m _om )", "( ( LW ^m ( _om ^m _om ) ) ^m _om )"
XT = lambda F, K, R, T: "( ( KXt ` %s ) ` <. %s , <. S , <. %s , %s >. >. >. )" % (F, K, R, T)
DM_ = lambda F, k: "( 1st ` ( 2nd ` ( ( KBd ` %s ) ` %s ) ) )" % (F, k)
KIv = lambda e, z, T: "( ( ( KI ` %s ) ` <. S , <. %s , %s >. >. ) i^i LW )" % (e, z, T)
TAGS = lambda F, N: "A. k e. %s ( 1st ` ( ( KBd ` %s ) ` k ) ) = 5o" % (N, F)
HYPB = lambda k, z: "( ( Fun ( G ` %s ) /\\ %s C_ dom ( G ` %s ) ) /\\ %s = ( ( G ` %s ) \" %s ) )" % (k, KIv(DM_("F", k), z, "U"), k, KIv(DM_("E", k), CV(k, z), "T"), k, KIv(DM_("F", k), z, "U"))
HYP = "A. k e. N A. z e. %s %s" % (XT("F", "k", "R", "U"), HYPB("k", "z"))
KXTCV_H = ((("S e. %s" % D1, "R e. %s" % D2), ("T e. %s" % D3, "U e. %s" % D3)), (("E e. KEx", "F e. KEx", "N e. _om"), (TAGS("E", "N"), TAGS("F", "N"))), HYP)
CONC = lambda K: "A. w ( w e. %s <-> E. z e. %s w = %s )" % (XT("E", K, "R", "T"), XT("F", K, "R", "U"), CV(K, "z"))


def gen_krexiunsn():
    p = P("krexiunsn", "Existential quantification over a doubly indexed union of singletons.", hyps=["krexiunsn.1 |- C e. _V", "krexiunsn.2 |- ( z = C -> ( ph <-> ps ) )"])
    IUi = "U_ y e. B { C }"
    IU = "U_ g e. A %s" % IUi
    Q = "( z = C /\\ ph )"
    a1 = p.st("df-rex", [], "( E. z e. %s ph <-> E. z ( z e. %s /\\ ph ) )" % (IU, IU))
    e1 = p.st("eliun", [], "( z e. %s <-> E. g e. A z e. %s )" % (IU, IUi))
    e2 = p.st("eliun", [], "( z e. %s <-> E. y e. B z e. { C } )" % IUi)
    e4 = p.st("rexbii", [p.st("velsn", [], "( z e. { C } <-> z = C )")], "( E. y e. B z e. { C } <-> E. y e. B z = C )")
    e5 = p.st("bitri", [e2, e4], "( z e. %s <-> E. y e. B z = C )" % IUi)
    e6 = p.st("rexbii", [e5], "( E. g e. A z e. %s <-> E. g e. A E. y e. B z = C )" % IUi)
    e7 = p.st("bitri", [e1, e6], "( z e. %s <-> E. g e. A E. y e. B z = C )" % IU)
    a2 = p.st("anbi1i", [e7], "( ( z e. %s /\\ ph ) <-> ( E. g e. A E. y e. B z = C /\\ ph ) )" % IU)
    r2 = p.st("rexbii", [p.st("r19.41v", [], "( E. y e. B %s <-> ( E. y e. B z = C /\\ ph ) )" % Q)], "( E. g e. A E. y e. B %s <-> E. g e. A ( E. y e. B z = C /\\ ph ) )" % Q)
    r3 = p.st("r19.41v", [], "( E. g e. A ( E. y e. B z = C /\\ ph ) <-> ( E. g e. A E. y e. B z = C /\\ ph ) )")
    r4 = p.st("bitri", [r2, r3], "( E. g e. A E. y e. B %s <-> ( E. g e. A E. y e. B z = C /\\ ph ) )" % Q)
    a3 = p.st("bitr4i", [a2, r4], "( ( z e. %s /\\ ph ) <-> E. g e. A E. y e. B %s )" % (IU, Q))
    a4 = p.st("exbii", [a3], "( E. z ( z e. %s /\\ ph ) <-> E. z E. g e. A E. y e. B %s )" % (IU, Q))
    q2 = p.st("rexbii", [p.st("rexcom4", [], "( E. y e. B E. z %s <-> E. z E. y e. B %s )" % (Q, Q))], "( E. g e. A E. y e. B E. z %s <-> E. g e. A E. z E. y e. B %s )" % (Q, Q))
    q3 = p.st("rexcom4", [], "( E. g e. A E. z E. y e. B %s <-> E. z E. g e. A E. y e. B %s )" % (Q, Q))
    q4 = p.st("bitri", [q2, q3], "( E. g e. A E. y e. B E. z %s <-> E. z E. g e. A E. y e. B %s )" % (Q, Q))
    c1 = p.st("ceqsexv", ["krexiunsn.1", "krexiunsn.2"], "( E. z %s <-> ps )" % Q)
    c3 = p.st("rexbii", [p.st("rexbii", [c1], "( E. y e. B E. z %s <-> E. y e. B ps )" % Q)], "( E. g e. A E. y e. B E. z %s <-> E. g e. A E. y e. B ps )" % Q)
    t1 = p.st("bitri", [a1, a4], "( E. z e. %s ph <-> E. z E. g e. A E. y e. B %s )" % (IU, Q))
    t2 = p.st("bitr4i", [t1, q4], "( E. z e. %s ph <-> E. g e. A E. y e. B E. z %s )" % (IU, Q))
    p.st("bitri", [t2, c3], "( E. z e. %s ph <-> E. g e. A E. y e. B ps )" % IU)
    p.done()


def gen_kxtcnv():
    p = P("kxtcnv", "Valuations reached through a telescope whose binders' values are the images of another telescope's under the functions ` ( G ` k ) ` are the converted valuations reached through the other.")
    H = tstr(KXTCV_H)
    PSI = lambda m: "( %s -> ( %s C_ N -> %s ) )" % (H, m, CONC(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PSI("m"), PSI(v))) for v in ("(/)", "j", "suc j", "N")]
    BIG = "( %s X. ( %s X. %s ) )" % (D1, D2, D3)
    XX = lambda T: "<. S , <. R , %s >. >." % T

    def x0(c, F, T):
        """( c.H -> XT(F, (/), R, T) = { R } )"""
        sS, sR, sT, sF = c.get("S e. %s" % D1), c.get("R e. %s" % D2), c.get("%s e. %s" % (T, D3)), c.get("%s e. KEx" % F)
        X = XX(T)
        rt = c.st("syl2anc", [sR, sT, p.st("opelxpi", [], "( ( R e. %s /\\ %s e. %s ) -> <. R , %s >. e. ( %s X. %s ) )" % (D2, T, D3, T, D2, D3))], "<. R , %s >. e. ( %s X. %s )" % (T, D2, D3))
        xin = c.st("syl2anc", [sS, rt, p.st("opelxpi", [], "( ( S e. %s /\\ <. R , %s >. e. ( %s X. %s ) ) -> %s e. %s )" % (D1, T, D2, D3, X, BIG))], "%s e. %s" % (X, BIG))
        k0 = c.st("syl2anc", [xin, sF, p.st("kxt0", [], "( ( %s e. %s /\\ %s e. KEx ) -> %s = { ( 1st ` ( 2nd ` %s ) ) } )" % (X, BIG, F, XT(F, "(/)", "R", T), X))],
                  "%s = { ( 1st ` ( 2nd ` %s ) ) }" % (XT(F, "(/)", "R", T), X))
        o2 = c.st("syl2anc", [c.st("elexd", [sS], "S e. _V"), c.st("a1i", [p.st("opex", [], "<. R , %s >. e. _V" % T)], "<. R , %s >. e. _V" % T),
                              p.st("op2ndg", [], "( ( S e. _V /\\ <. R , %s >. e. _V ) -> ( 2nd ` %s ) = <. R , %s >. )" % (T, X, T))], "( 2nd ` %s ) = <. R , %s >." % (X, T))
        o1 = c.st("syl2anc", [c.st("elexd", [sR], "R e. _V"), c.st("elexd", [sT], "%s e. _V" % T), p.st("op1stg", [], "( ( R e. _V /\\ %s e. _V ) -> ( 1st ` <. R , %s >. ) = R )" % (T, T))],
                  "( 1st ` <. R , %s >. ) = R" % T)
        o = c.st("eqtrd", [c.st("fveq2d", [o2], "( 1st ` ( 2nd ` %s ) ) = ( 1st ` <. R , %s >. )" % (X, T)), o1], "( 1st ` ( 2nd ` %s ) ) = R" % X)
        return c.st("eqtrd", [k0, c.st("sneqd", [o], "{ ( 1st ` ( 2nd ` %s ) ) } = { R }" % X)], "%s = { R }" % XT(F, "(/)", "R", T))

    # ---------------------------------------------------------------- base
    cb = Ctx(p, (KXTCV_H, "(/) C_ N"))
    sR = cb.get("R e. %s" % D2)
    XE0, XF0 = XT("E", "(/)", "R", "T"), XT("F", "(/)", "R", "U")
    CV0 = lambda z: CV("(/)", z)
    b1 = cb.st("eleq2d", [x0(cb, "E", "T")], "( w e. %s <-> w e. { R } )" % XE0)
    t1 = cb.st("bitrdi", [b1, p.st("velsn", [], "( w e. { R } <-> w = R )")], "( w e. %s <-> w = R )" % XE0)
    IF0 = CVi("(/)", "R", "i")
    if0 = p.st("ax-mp", [p.st("noel", [], "-. i e. (/)"), p.st("iffalse", [], "( -. i e. (/) -> %s = ( R ` i ) )" % IF0)], "%s = ( R ` i )" % IF0)
    mq = p.st("mpteq2ia", [p.st("a1i", [if0], "( i e. _om -> %s = ( R ` i ) )" % IF0)], "%s = ( i e. _om |-> ( R ` i ) )" % CV0("R"))
    rf = cb.st("ffnd", [cb.st("syl", [sR, p.st("elmapi", [], "( R e. %s -> R : _om --> LW )" % D2)], "R : _om --> LW")], "R Fn _om")
    r5 = cb.st("sylib", [rf, p.st("dffn5", [], "( R Fn _om <-> R = ( i e. _om |-> ( R ` i ) ) )")], "R = ( i e. _om |-> ( R ` i ) )")
    rv = cb.st("eqtr4d", [r5, cb.st("a1i", [mq], "%s = ( i e. _om |-> ( R ` i ) )" % CV0("R"))], "R = %s" % CV0("R"))
    t2 = cb.st("bitrd", [t1, cb.st("eqeq2d", [rv], "( w = R <-> w = %s )" % CV0("R"))], "( w e. %s <-> w = %s )" % (XE0, CV0("R")))
    b4 = cb.st("syl", [sR, p.st("rexsng", [p.st("!cong", [], "( z = R -> ( w = %s <-> w = %s ) )" % (CV0("z"), CV0("R")))],
                                "( R e. %s -> ( E. z e. { R } w = %s <-> w = %s ) )" % (D2, CV0("z"), CV0("R")))], "( E. z e. { R } w = %s <-> w = %s )" % (CV0("z"), CV0("R")))
    t3 = cb.st("bitr4d", [t2, b4], "( w e. %s <-> E. z e. { R } w = %s )" % (XE0, CV0("z")))
    b5 = cb.st("syl", [x0(cb, "F", "U"), p.st("rexeq", [], "( %s = { R } -> ( E. z e. %s w = %s <-> E. z e. { R } w = %s ) )" % (XF0, XF0, CV0("z"), CV0("z")))],
               "( E. z e. %s w = %s <-> E. z e. { R } w = %s )" % (XF0, CV0("z"), CV0("z")))
    t4 = cb.st("bitr4d", [t3, b5], "( w e. %s <-> E. z e. %s w = %s )" % (XE0, XF0, CV0("z")))
    base = p.st("ex", [cb.st("alrimiv", [t4], CONC("(/)"))], PSI("(/)"))
    # ---------------------------------------------------------------- step
    cs = Ctx(p, ((("j e. _om", PSI("j")), KXTCV_H), "suc j C_ N"))
    g = cs.get
    jo, sj = g("j e. _om"), g("suc j C_ N")
    sS, sR, sT, sU, sE, sF = g("S e. %s" % D1), g("R e. %s" % D2), g("T e. %s" % D3), g("U e. %s" % D3), g("E e. KEx"), g("F e. KEx")
    jn = cs.st("syl", [sj, p.st("ax-mp", [p.st("vex", [], "j e. _V"), p.st("sucssel", [], "( j e. _V -> ( suc j C_ N -> j e. N ) )")], "( suc j C_ N -> j e. N )")], "j e. N")
    jsub = cs.st("sstrd", [cs.st("a1i", [p.st("sssucid", [], "j C_ suc j")], "j C_ suc j"), sj], "j C_ N")
    ihc = cs.st("mpd", [jsub, cs.st("mpd", [g(H), g(PSI("j"))], "( j C_ N -> %s )" % CONC("j"))], CONC("j"))
    XEs, XEj, XFs, XFj = XT("E", "suc j", "R", "T"), XT("E", "j", "R", "T"), XT("F", "suc j", "R", "U"), XT("F", "j", "R", "U")
    DE = lambda x: KIv(DM_("E", "j"), x, "T")
    DF = lambda x: KIv(DM_("F", "j"), x, "U")
    IUE = "U_ g e. %s U_ y e. %s { ( g KCons y ) }" % (XEj, DE("g"))
    IUF = "U_ g e. %s U_ y e. %s { ( g KCons y ) }" % (XFj, DF("g"))
    CVs = lambda x: CV("suc j", x)
    CVj = lambda x: CV("j", x)
    Gj = "( G ` j )"

    def snoc(X, T, sT, sX):
        tg = cs.st("sylc", [sj, g(TAGS(X, "N")), p.st("ssralv", [], "( suc j C_ N -> ( %s -> %s ) )" % (TAGS(X, "N"), TAGS(X, "suc j")))], TAGS(X, "suc j"))
        XS, IU = XT(X, "suc j", "R", T), "U_ g e. %s U_ y e. %s { ( g KCons y ) }" % (XT(X, "j", "R", T), KIv(DM_(X, "j"), "g", T))
        A1 = "( S e. %s /\\ R e. %s /\\ %s e. %s )" % (D1, D2, T, D3)
        A2 = "( %s e. KEx /\\ j e. _om /\\ %s )" % (X, TAGS(X, "suc j"))
        return cs.st("syl2anc", [cs.st("3jca", [sS, sR, sT], A1), cs.st("3jca", [sX, jo, tg], A2), p.st("kxtsnoc", [], "( ( %s /\\ %s ) -> %s = %s )" % (A1, A2, XS, IU))], "%s = %s" % (XS, IU))
    eqE, eqF = snoc("E", "T", sT, sE), snoc("F", "U", sU, sF)
    # v e. XEs <-> E. g e. XEj PHI(g)
    PHI = lambda x: "E. y e. %s v = ( %s KCons y )" % (DE(x), x)
    IUi = lambda x: "U_ y e. %s { ( %s KCons y ) }" % (DE(x), x)
    c1 = cs.st("eleq2d", [eqE], "( v e. %s <-> v e. %s )" % (XEs, IUE))
    c3 = p.st("bitri", [p.st("eliun", [], "( v e. %s <-> E. y e. %s v e. { ( g KCons y ) } )" % (IUi("g"), DE("g"))),
                        p.st("rexbii", [p.st("velsn", [], "( v e. { ( g KCons y ) } <-> v = ( g KCons y ) )")], "( E. y e. %s v e. { ( g KCons y ) } <-> %s )" % (DE("g"), PHI("g")))],
              "( v e. %s <-> %s )" % (IUi("g"), PHI("g")))
    c25 = p.st("bitri", [p.st("eliun", [], "( v e. %s <-> E. g e. %s v e. %s )" % (IUE, XEj, IUi("g"))), p.st("rexbii", [c3], "( E. g e. %s v e. %s <-> E. g e. %s %s )" % (XEj, IUi("g"), XEj, PHI("g")))],
               "( v e. %s <-> E. g e. %s %s )" % (IUE, XEj, PHI("g")))
    L13 = cs.st("bitrdi", [c1, c25], "( v e. %s <-> E. g e. %s %s )" % (XEs, XEj, PHI("g")))
    # E. g e. XEj PHI(g) <-> E. u e. XFj PHI(CVj(u))
    IHB = lambda x: "( %s e. %s <-> E. z e. %s %s = %s )" % (x, XEj, XFj, x, CVj("z"))
    ihg = cs.st("syl", [ihc, p.st("spvv", [p.st("!cong", [], "( w = g -> ( %s <-> %s ) )" % (IHB("w"), IHB("g")))], "( %s -> %s )" % (CONC("j"), IHB("g")))], IHB("g"))
    Q = "( g = %s /\\ %s )" % (CVj("z"), PHI("g"))
    EZ = "E. z e. %s g = %s" % (XFj, CVj("z"))
    d4 = cs.st("exbidv", [cs.st("anbi1d", [ihg], "( ( g e. %s /\\ %s ) <-> ( %s /\\ %s ) )" % (XEj, PHI("g"), EZ, PHI("g")))],
               "( E. g ( g e. %s /\\ %s ) <-> E. g ( %s /\\ %s ) )" % (XEj, PHI("g"), EZ, PHI("g")))
    d6 = p.st("exbii", [p.st("r19.41v", [], "( E. z e. %s %s <-> ( %s /\\ %s ) )" % (XFj, Q, EZ, PHI("g")))], "( E. g E. z e. %s %s <-> E. g ( %s /\\ %s ) )" % (XFj, Q, EZ, PHI("g")))
    d7 = p.st("rexcom4", [], "( E. z e. %s E. g %s <-> E. g E. z e. %s %s )" % (XFj, Q, XFj, Q))
    d8 = p.st("ceqsexv", [kh.mptex(p, CVj("z")), p.st("!cong", [], "( g = %s -> ( %s <-> %s ) )" % (CVj("z"), PHI("g"), PHI(CVj("z"))))],
              "( E. g %s <-> %s )" % (Q, PHI(CVj("z"))))
    d9 = p.st("rexbii", [d8], "( E. z e. %s E. g %s <-> E. z e. %s %s )" % (XFj, Q, XFj, PHI(CVj("z"))))
    d10 = p.st("cbvrexvw", [p.st("!cong", [], "( z = u -> ( %s <-> %s ) )" % (PHI(CVj("z")), PHI(CVj("u"))))], "( E. z e. %s %s <-> E. u e. %s %s )" % (XFj, PHI(CVj("z")), XFj, PHI(CVj("u"))))
    y1 = p.st("bitri", [p.st("bitri", [p.st("bicomi", [d7], "( E. g E. z e. %s %s <-> E. z e. %s E. g %s )" % (XFj, Q, XFj, Q)), d9], "( E. g E. z e. %s %s <-> E. z e. %s %s )" % (XFj, Q, XFj, PHI(CVj("z")))), d10],
              "( E. g E. z e. %s %s <-> E. u e. %s %s )" % (XFj, Q, XFj, PHI(CVj("u"))))
    y2 = p.st("bitr3i", [d6, y1], "( E. g ( %s /\\ %s ) <-> E. u e. %s %s )" % (EZ, PHI("g"), XFj, PHI(CVj("u"))))
    d11 = cs.st("bitrdi", [d4, y2], "( E. g ( g e. %s /\\ %s ) <-> E. u e. %s %s )" % (XEj, PHI("g"), XFj, PHI(CVj("u"))))
    L5 = cs.st("bitrid", [p.st("df-rex", [], "( E. g e. %s %s <-> E. g ( g e. %s /\\ %s ) )" % (XEj, PHI("g"), XEj, PHI("g"))), d11],
               "( E. g e. %s %s <-> E. u e. %s %s )" % (XEj, PHI("g"), XFj, PHI(CVj("u"))))
    # per u: PHI(CVj(u)) <-> E. x e. DF(u) v = CVs(( u KCons x ))
    hk = rsp_at(p, cs, "k", "j", "N", lambda k: "A. z e. %s %s" % (XT("F", k, "R", "U"), HYPB(k, "z")), g(HYP), jn)
    cu = Ctx(p, (cs.t, "u e. %s" % XFj))
    chu = [cs.H, cu.H]
    Lu = lambda lab, st: up(p, lab, st, chu)
    uX = cu.get("u e. %s" % XFj)
    uV = cu.st("a1i", [p.st("vex", [], "u e. _V")], "u e. _V")
    hz = rsp_at(p, cu, "z", "u", XFj, lambda z: HYPB("j", z), Lu(hk, "A. z e. %s %s" % (XFj, HYPB("j", "z"))), uX)
    hz1 = cu.st("simpld", [hz], "( Fun %s /\\ %s C_ dom %s )" % (Gj, DF("u"), Gj))
    fn = cu.st("sylib", [cu.st("simpld", [hz1], "Fun %s" % Gj), p.st("funfn", [], "( Fun %s <-> %s Fn dom %s )" % (Gj, Gj, Gj))], "%s Fn dom %s" % (Gj, Gj))
    sub = cu.st("simprd", [hz1], "%s C_ dom %s" % (DF("u"), Gj))
    IMG = "( %s \" %s )" % (Gj, DF("u"))
    eqi = cu.st("simprd", [hz], "%s = %s" % (DE(CVj("u")), IMG))
    PY = lambda x: "v = ( %s KCons %s )" % (CVj("u"), x)
    e1 = cu.st("syl", [eqi, p.st("rexeq", [], "( %s = %s -> ( %s <-> E. y e. %s %s ) )" % (DE(CVj("u")), IMG, PHI(CVj("u")), IMG, PY("y")))], "( %s <-> E. y e. %s %s )" % (PHI(CVj("u")), IMG, PY("y")))
    GX = "( %s ` x )" % Gj
    e2 = cu.st("syl2anc", [fn, sub, p.st("rexima", [p.st("!cong", [], "( y = %s -> ( %s <-> %s ) )" % (GX, PY("y"), PY(GX)))],
                                         "( ( %s Fn dom %s /\\ %s C_ dom %s ) -> ( E. y e. %s %s <-> E. x e. %s %s ) )" % (Gj, Gj, DF("u"), Gj, IMG, PY("y"), DF("u"), PY(GX)))],
               "( E. y e. %s %s <-> E. x e. %s %s )" % (IMG, PY("y"), DF("u"), PY(GX)))
    UX = "( u KCons x )"
    kc = cu.st("syl3anc", [Lu(jo, "j e. _om"), uV, cu.st("a1i", [p.st("vex", [], "x e. _V")], "x e. _V"),
                           p.st("kcvcons", [], "( ( j e. _om /\\ u e. _V /\\ x e. _V ) -> %s = ( %s KCons %s ) )" % (CVs(UX), CVj("u"), GX))], "%s = ( %s KCons %s )" % (CVs(UX), CVj("u"), GX))
    e5 = cu.st("rexbidv", [cu.st("eqeq2d", [kc], "( v = %s <-> %s )" % (CVs(UX), PY(GX)))], "( E. x e. %s v = %s <-> E. x e. %s %s )" % (DF("u"), CVs(UX), DF("u"), PY(GX)))
    e6 = cu.st("bitr4d", [cu.st("bitrd", [e1, e2], "( %s <-> E. x e. %s %s )" % (PHI(CVj("u")), DF("u"), PY(GX))), e5], "( %s <-> E. x e. %s v = %s )" % (PHI(CVj("u")), DF("u"), CVs(UX)))
    RU = "E. u e. %s E. x e. %s v = %s" % (XFj, DF("u"), CVs(UX))
    L6 = p.st("rexbidva", [e6], "( %s -> ( E. u e. %s %s <-> %s ) )" % (cs.H, XFj, PHI(CVj("u")), RU))
    # E. z e. XFs v = CVs(z) <-> E. u e. XFj E. x e. DF(u) v = CVs(( u KCons x ))
    GY, GXx = "( g KCons y )", "( g KCons x )"
    f0 = cs.st("syl", [eqF, p.st("rexeq", [], "( %s = %s -> ( E. z e. %s v = %s <-> E. z e. %s v = %s ) )" % (XFs, IUF, XFs, CVs("z"), IUF, CVs("z")))],
               "( E. z e. %s v = %s <-> E. z e. %s v = %s )" % (XFs, CVs("z"), IUF, CVs("z")))
    f1 = p.st("krexiunsn", [p.st("ovex", [], "%s e. _V" % GY), p.st("!cong", [], "( z = %s -> ( v = %s <-> v = %s ) )" % (GY, CVs("z"), CVs(GY)))],
              "( E. z e. %s v = %s <-> E. g e. %s E. y e. %s v = %s )" % (IUF, CVs("z"), XFj, DF("g"), CVs(GY)))
    f2a = p.st("cbvrexvw", [p.st("!cong", [], "( y = x -> ( v = %s <-> v = %s ) )" % (CVs(GY), CVs(GXx)))], "( E. y e. %s v = %s <-> E. x e. %s v = %s )" % (DF("g"), CVs(GY), DF("g"), CVs(GXx)))
    f2b = p.st("rexbii", [f2a], "( E. g e. %s E. y e. %s v = %s <-> E. g e. %s E. x e. %s v = %s )" % (XFj, DF("g"), CVs(GY), XFj, DF("g"), CVs(GXx)))
    f2c = p.st("cbvrexvw", [p.st("!cong", [], "( g = u -> ( E. x e. %s v = %s <-> E. x e. %s v = %s ) )" % (DF("g"), CVs(GXx), DF("u"), CVs(UX)))],
               "( E. g e. %s E. x e. %s v = %s <-> %s )" % (XFj, DF("g"), CVs(GXx), RU))
    f3 = p.st("bitri", [p.st("bitri", [f1, f2b], "( E. z e. %s v = %s <-> E. g e. %s E. x e. %s v = %s )" % (IUF, CVs("z"), XFj, DF("g"), CVs(GXx))), f2c],
              "( E. z e. %s v = %s <-> %s )" % (IUF, CVs("z"), RU))
    R7 = cs.st("bitrdi", [f0, f3], "( E. z e. %s v = %s <-> %s )" % (XFs, CVs("z"), RU))
    m1 = cs.st("bitrd", [L13, L5], "( v e. %s <-> E. u e. %s %s )" % (XEs, XFj, PHI(CVj("u"))))
    m2 = cs.st("bitrd", [m1, L6], "( v e. %s <-> %s )" % (XEs, RU))
    VB = lambda x: "( %s e. %s <-> E. z e. %s %s = %s )" % (x, XEs, XFs, x, CVs("z"))
    m3 = cs.st("bitr4d", [m2, R7], VB("v"))
    al = cs.st("sylib", [cs.st("alrimiv", [m3], "A. v %s" % VB("v")), p.st("cbvalvw", [p.st("!cong", [], "( v = w -> ( %s <-> %s ) )" % (VB("v"), VB("w")))], "( A. v %s <-> %s )" % (VB("v"), CONC("suc j")))],
               CONC("suc j"))
    s1 = p.st("ex", [al], "( %s -> ( suc j C_ N -> %s ) )" % (tstr((("j e. _om", PSI("j")), KXTCV_H)), CONC("suc j")))
    s2 = p.st("ex", [s1], "( ( j e. _om /\\ %s ) -> %s )" % (PSI("j"), PSI("suc j")))
    s3 = p.st("ex", [s2], "( j e. _om -> ( %s -> %s ) )" % (PSI("j"), PSI("suc j")))
    fin = p.st("finds", f + [base, s3], "( N e. _om -> %s )" % PSI("N"))
    cf = Ctx(p, KXTCV_H)
    q = cf.st("mpd", [cf.get(H), cf.st("syl", [cf.get("N e. _om"), fin], PSI("N"))], "( N C_ N -> %s )" % CONC("N"))
    cf.st("mpi", [p.st("ssid", [], "N C_ N"), q], CONC("N"))
    p.done()


if __name__ == "__main__":
    gen_kcvcons()
    gen_krexiunsn()
    gen_kxtcnv()
    open("k63a.msrc", "w").write("\n".join(kh.L) + "\n")
