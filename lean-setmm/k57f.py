#!/usr/bin/env python3
"""Step 4e (k57, sixth part): kppsh: the valuation that k14's kity0 reads
the projections' types at, ` ( KPv ` <. R0 , <. V , ( P + K ) >. >. ) ` ,
where ` V ` holds the parameters' values (read off ` Q ` ) and then the
projections' values (the field values of ` q ` ), is ` q ` shifted by
` f - K ` .  Writes k57f.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import up, rw
from k13c import ral_intro, rsp_at
from k15b import R0
import k57a
from kasm import apply, build
del kh.L[:]

KSB = lambda a, b: "( KSb ` <. %s , %s >. )" % (a, b)
KP = lambda m: "( KPv ` <. %s , <. V , %s >. >. )" % (R0, m)
SH = lambda k: "( w e. _om |-> ( q ` ( %s +o w ) ) )" % KSB("N", k)
H1 = "A. a e. P ( V ` a ) = ( Q ` %s )" % KSB("P", "suc a")
H2 = "A. j e. N ( V ` ( P +o j ) ) = ( q ` %s )" % KSB("N", "suc j")
H3a = "A. v e. _om ( Q ` ( P +o v ) ) = ( %s ` v )" % R0
H3b = "A. v e. _om ( q ` ( N +o v ) ) = ( Q ` v )"
KPPSH_H = (("V e. %s" % D2, "Q e. %s" % D2, "q e. %s" % D2), (("P e. _om", "N e. _om"), ("K e. _om", "K C_ N")), (H1, H2, (H3a, H3b)))
KPPSH = "%s = %s" % (KP("( P +o K )"), SH("K"))
BH = (("V e. %s" % D2, "Q e. %s" % D2, "q e. %s" % D2), ("P e. _om", "N e. _om"), (H1, H2, (H3a, H3b)))


def fnom(p, c, X, Xl):
    """( H -> X Fn _om ) from ( H -> X e. D2 )"""
    f = c.st("syl", [Xl, p.st("elmapi", [], "( %s e. %s -> %s : _om --> LW )" % (X, D2, X))], "%s : _om --> LW" % X)
    return c.st("syl", [f, p.st("ffn", [], "( %s : _om --> LW -> %s Fn _om )" % (X, X))], "%s Fn _om" % X)


def gen_kppsh():
    p = P("kppsh", "Prepending the values ` V ` of the parameters (read off ` Q ` ) and then the field values of ` q ` (from the last) gives ` q ` shifted past the fields not yet prepended.")
    r0 = p.st("kr0", [], "%s e. %s" % (R0, D2))
    PH = lambda m: "( %s -> ( %s C_ N -> %s = %s ) )" % (tstr(BH), m, KP("( P +o %s )" % m), SH(m))
    # ---- base: KP(P) = Q
    c = Ctx(p, BH)
    g = c.get
    sV, sQ, sq, sP, sN, h1, h2, h3a, h3b = [g(x) for x in k57a.leaves_of(BH)]
    r0c = c.st("a1i", [r0], "%s e. %s" % (R0, D2))
    kpD = c.st("syl3anc", [r0c, sV, sP, p.st("kppcl", [], "( ( %s e. %s /\\ V e. %s /\\ P e. _om ) -> %s e. %s )" % (R0, D2, D2, KP("P"), D2))], "%s e. %s" % (KP("P"), D2))

    def pi(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        io = c2.get("i e. _om")
        # i e. P
        c3 = Ctx(p, (c2.t, "i e. P"))
        ch3 = ch + [c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        ex = c3.st("syl2anc", [L3(sP, "P e. _om"), c3.get("i e. P"), p.st("nnsubsuc", [], "( ( P e. _om /\\ i e. P ) -> E. b' e. P ( i +o suc b' ) = P )")], "E. b' e. P ( i +o suc b' ) = P")
        c4 = Ctx(p, ((c3.t, "b' e. P"), "( i +o suc b' ) = P"))
        ch4 = [c3.H, "( %s /\\ b' e. P )" % c3.H, c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        jP = c4.get("b' e. P")
        sP4 = up(p, sP, "P e. _om", ch3 + ch4[1:])
        jo = c4.st("syl2anc", [jP, sP4, p.st("elnn", [], "( ( b' e. P /\\ P e. _om ) -> b' e. _om )")], "b' e. _om")
        eqP = c4.get("( i +o suc b' ) = P")
        io4 = up(p, io, "i e. _om", [c2.H, c3.H] + ch4[1:])
        HPA = "( ( ( %s e. %s /\\ V e. %s ) /\\ ( P e. _om /\\ i e. _om /\\ b' e. _om ) /\\ ( i +o suc b' ) = P ) )" % (R0, D2, D2)
        HPA = "( ( %s e. %s /\\ V e. %s ) /\\ ( P e. _om /\\ i e. _om /\\ b' e. _om ) /\\ ( i +o suc b' ) = P )" % (R0, D2, D2)
        pa = c4.st("syl3anc", [c4.st("jca", [c4.st("a1i", [r0], "%s e. %s" % (R0, D2)), up(p, sV, "V e. %s" % D2, ch3 + ch4[1:])], "( %s e. %s /\\ V e. %s )" % (R0, D2, D2)),
                               c4.st("3jca", [sP4, io4, jo], "( P e. _om /\\ i e. _om /\\ b' e. _om )"), eqP,
                               p.st("kppat", [], "( %s -> ( %s ` i ) = ( V ` b' ) )" % (HPA, KP("P")))], "( %s ` i ) = ( V ` b' )" % KP("P"))
        v1 = rsp_at(p, c4, "a", "b'", "P", lambda a: "( V ` %s ) = ( Q ` %s )" % (a, KSB("P", "suc %s" % a)), up(p, h1, H1, ch3 + ch4[1:]), jP)
        sj = c4.st("syl", [jo, p.st("peano2", [], "( b' e. _om -> suc b' e. _om )")], "suc b' e. _om")
        cm = c4.st("syl2anc", [io4, sj, p.st("nnacom", [], "( ( i e. _om /\\ suc b' e. _om ) -> ( i +o suc b' ) = ( suc b' +o i ) )")], "( i +o suc b' ) = ( suc b' +o i )")
        sp = c4.st("eqtr3d", [cm, eqP], "( suc b' +o i ) = P")
        ad = c4.st("syl2anc", [sj, io4, p.st("ksbadd", [], "( ( suc b' e. _om /\\ i e. _om ) -> %s = i )" % KSB("( suc b' +o i )", "suc b'"))], "%s = i" % KSB("( suc b' +o i )", "suc b'"))
        ks, kst = rw(p, c4, ad, "%s = i" % KSB("( suc b' +o i )", "suc b'"), sp, "( suc b' +o i )", "P")
        qv = c4.st("fveq2d", [ks], "( Q ` %s ) = ( Q ` i )" % KSB("P", "suc b'"))
        r4 = c4.st("eqtrd", [c4.st("eqtrd", [pa, v1], "( %s ` i ) = ( Q ` %s )" % (KP("P"), KSB("P", "suc b'"))), qv], "( %s ` i ) = ( Q ` i )" % KP("P"))
        im = p.st("ex", [r4], "( ( %s /\\ b' e. P ) -> ( ( i +o suc b' ) = P -> ( %s ` i ) = ( Q ` i ) ) )" % (c3.H, KP("P")))
        inP = c3.st("mpd", [ex, p.st("rexlimdva", [im], "( %s -> ( E. b' e. P ( i +o suc b' ) = P -> ( %s ` i ) = ( Q ` i ) ) )" % (c3.H, KP("P")))], "( %s ` i ) = ( Q ` i )" % KP("P"))
        # -. i e. P
        c5 = Ctx(p, (c2.t, "-. i e. P"))
        ch5 = ch + [c5.H]
        L5 = lambda lab, st: up(p, lab, st, ch5)
        WI = KSB("i", "P")
        ge = c5.st("syl3anc", [L5(sP, "P e. _om"), up(p, io, "i e. _om", [c2.H, c5.H]), c5.get("-. i e. P"),
                               p.st("ksbge", [], "( ( P e. _om /\\ i e. _om /\\ -. i e. P ) -> ( %s e. _om /\\ ( P +o %s ) = i ) )" % (WI, WI))], "( %s e. _om /\\ ( P +o %s ) = i )" % (WI, WI))
        wo = c5.st("simpld", [ge], "%s e. _om" % WI)
        pw = c5.st("simprd", [ge], "( P +o %s ) = i" % WI)
        DR = "( z e. _om |-> ( %s ` ( P +o z ) ) )" % KP("P")
        dr = c5.st("syl3anc", [c5.st("a1i", [r0], "%s e. %s" % (R0, D2)), L5(sV, "V e. %s" % D2), L5(sP, "P e. _om"),
                               p.st("kppdrop", [], "( ( %s e. %s /\\ V e. %s /\\ P e. _om ) -> %s = %s )" % (R0, D2, D2, DR, R0))], "%s = %s" % (DR, R0))
        d1 = c5.st("fveq1d", [dr], "( %s ` %s ) = ( %s ` %s )" % (DR, WI, R0, WI))
        d0 = c5.st("syl", [wo, p.st("fvmpt", [p.st("!cong", [], "( z = %s -> ( %s ` ( P +o z ) ) = ( %s ` ( P +o %s ) ) )" % (WI, KP("P"), KP("P"), WI)), p.st("eqid", [], "%s = %s" % (DR, DR)),
                                              p.st("fvex", [], "( %s ` ( P +o %s ) ) e. _V" % (KP("P"), WI))], "( %s e. _om -> ( %s ` %s ) = ( %s ` ( P +o %s ) ) )" % (WI, DR, WI, KP("P"), WI))],
                   "( %s ` %s ) = ( %s ` ( P +o %s ) )" % (DR, WI, KP("P"), WI))
        e1 = c5.st("eqtr3d", [d0, d1], "( %s ` ( P +o %s ) ) = ( %s ` %s )" % (KP("P"), WI, R0, WI))
        e2 = rsp_at(p, c5, "v", WI, "_om", lambda v: "( Q ` ( P +o %s ) ) = ( %s ` %s )" % (v, R0, v), L5(h3a, H3a), wo)
        e3 = c5.st("eqtr4d", [e1, e2], "( %s ` ( P +o %s ) ) = ( Q ` ( P +o %s ) )" % (KP("P"), WI, WI))
        nP, nPt = rw(p, c5, e3, "( %s ` ( P +o %s ) ) = ( Q ` ( P +o %s ) )" % (KP("P"), WI, WI), pw, "( P +o %s )" % WI, "i")
        return p.st("pm2.61dan", [inP, nP], "( %s -> ( %s ` i ) = ( Q ` i ) )" % (c2.H, KP("P")))
    al = ral_intro(p, c, "x", "i", "_om", lambda x: "( %s ` %s ) = ( Q ` %s )" % (KP("P"), x, x), pi)
    ef = c.st("syl2anc", [fnom(p, c, KP("P"), kpD), fnom(p, c, "Q", sQ), p.st("eqfnfv", [], "( ( %s Fn _om /\\ Q Fn _om ) -> ( %s = Q <-> A. x e. _om ( %s ` x ) = ( Q ` x ) ) )" % (KP("P"), KP("P"), KP("P")))],
              "( %s = Q <-> A. x e. _om ( %s ` x ) = ( Q ` x ) )" % (KP("P"), KP("P")))
    kq = c.st("mpbird", [al, ef], "%s = Q" % KP("P"))
    p0 = c.st("syl", [sP, p.st("nna0", [], "( P e. _om -> ( P +o (/) ) = P )")], "( P +o (/) ) = P")
    k0 = c.st("eqtrd", [c.st("syl", [p0, p.st("!cong", [], "( ( P +o (/) ) = P -> %s = %s )" % (KP("( P +o (/) )"), KP("P")))], "%s = %s" % (KP("( P +o (/) )"), KP("P"))), kq], "%s = Q" % KP("( P +o (/) )"))
    s0 = c.st("syl", [sN, p.st("ksb0", [], "( N e. _om -> %s = N )" % KSB("N", "(/)"))], "%s = N" % KSB("N", "(/)"))
    SHN = "( w e. _om |-> ( q ` ( N +o w ) ) )"
    s1 = c.st("syl", [s0, p.st("!cong", [], "( %s = N -> %s = %s )" % (KSB("N", "(/)"), SH("(/)"), SHN))], "%s = %s" % (SH("(/)"), SHN))
    c6 = Ctx(p, (c.t, "w e. _om"))
    s2a = rsp_at(p, c6, "v", "w", "_om", lambda v: "( q ` ( N +o %s ) ) = ( Q ` %s )" % (v, v), up(p, h3b, H3b, [c.H, c6.H]), c6.get("w e. _om"))
    s2 = p.st("mpteq2dva", [s2a], "( %s -> %s = ( w e. _om |-> ( Q ` w ) ) )" % (c.H, SHN))
    s3 = c.st("sylib", [fnom(p, c, "Q", sQ), p.st("dffn5", [], "( Q Fn _om <-> Q = ( w e. _om |-> ( Q ` w ) ) )")], "Q = ( w e. _om |-> ( Q ` w ) )")
    sh0 = c.st("eqtr4d", [c.st("eqtrd", [s1, s2], "%s = ( w e. _om |-> ( Q ` w ) )" % SH("(/)")), s3], "%s = Q" % SH("(/)"))
    b = c.st("eqtr4d", [k0, sh0], "%s = %s" % (KP("( P +o (/) )"), SH("(/)")))
    base = p.st("a1d", [b], PH("(/)"))
    # ---- step
    c1 = Ctx(p, ("n e. _om", PH("n")))
    c2 = Ctx(p, (c1.t, BH))
    c3 = Ctx(p, (c2.t, "suc n C_ N"))
    ch3 = [c1.H, c2.H, c3.H]
    g3 = c3.get
    sn = up(p, c1.get("n e. _om"), "n e. _om", ch3)
    ss = g3("suc n C_ N")
    nN = c3.st("syl", [ss, p.st("ax-mp", [p.st("vex", [], "n e. _V"), p.st("sucssel", [], "( n e. _V -> ( suc n C_ N -> n e. N ) )")], "( suc n C_ N -> n e. N )")], "n e. N")
    nsN = c3.st("sstrd", [c3.st("a1i", [p.st("sssucid", [], "n C_ suc n")], "n C_ suc n"), ss], "n C_ N")
    ih = c3.st("mpd", [nsN, c3.st("mpd", [up(p, c2.get(tstr(BH)), tstr(BH), [c2.H, c3.H]), up(p, c1.get(PH("n")), PH("n"), ch3)], "( n C_ N -> %s = %s )" % (KP("( P +o n )"), SH("n")))],
                "%s = %s" % (KP("( P +o n )"), SH("n")))
    sP3, sN3, sV3, sq3, h23 = g3("P e. _om"), g3("N e. _om"), g3("V e. %s" % D2), g3("q e. %s" % D2), g3(H2)
    pn = c3.st("syl2anc", [sP3, sn, p.st("nnacl", [], "( ( P e. _om /\\ n e. _om ) -> ( P +o n ) e. _om )")], "( P +o n ) e. _om")
    e1 = c3.st("syl2anc", [sP3, sn, p.st("nnasuc", [], "( ( P e. _om /\\ n e. _om ) -> ( P +o suc n ) = suc ( P +o n ) )")], "( P +o suc n ) = suc ( P +o n )")
    e1b = c3.st("syl", [e1, p.st("!cong", [], "( ( P +o suc n ) = suc ( P +o n ) -> %s = %s )" % (KP("( P +o suc n )"), KP("suc ( P +o n )")))], "%s = %s" % (KP("( P +o suc n )"), KP("suc ( P +o n )")))
    VPn = "( V ` ( P +o n ) )"
    e2 = c3.st("syl3anc", [c3.st("a1i", [r0], "%s e. %s" % (R0, D2)), sV3, pn, p.st("kppsnoc", [], "( ( %s e. %s /\\ V e. %s /\\ ( P +o n ) e. _om ) -> %s = ( %s KCons %s ) )" % (R0, D2, D2, KP("suc ( P +o n )"), KP("( P +o n )"), VPn))],
               "%s = ( %s KCons %s )" % (KP("suc ( P +o n )"), KP("( P +o n )"), VPn))
    YQ = "( q ` %s )" % KSB("N", "suc n")
    e3 = rsp_at(p, c3, "j", "n", "N", lambda j: "( V ` ( P +o %s ) ) = ( q ` %s )" % (j, KSB("N", "suc %s" % j)), h23, nN)
    e4a = c3.st("syl", [ih, p.st("!cong", [], "( %s = %s -> ( %s KCons %s ) = ( %s KCons %s ) )" % (KP("( P +o n )"), SH("n"), KP("( P +o n )"), VPn, SH("n"), VPn))],
                "( %s KCons %s ) = ( %s KCons %s )" % (KP("( P +o n )"), VPn, SH("n"), VPn))
    e4b = c3.st("syl", [e3, p.st("!cong", [], "( %s = %s -> ( %s KCons %s ) = ( %s KCons %s ) )" % (VPn, YQ, SH("n"), VPn, SH("n"), YQ))], "( %s KCons %s ) = ( %s KCons %s )" % (SH("n"), VPn, SH("n"), YQ))
    e5 = c3.st("syl3anc", [sq3, sN3, nN, p.st("kshcons", [], "( ( q e. %s /\\ N e. _om /\\ n e. N ) -> ( %s KCons %s ) = %s )" % (D2, SH("n"), YQ, SH("suc n")))], "( %s KCons %s ) = %s" % (SH("n"), YQ, SH("suc n")))
    fin = c3.st("eqtrd", [c3.st("eqtrd", [c3.st("eqtrd", [c3.st("eqtrd", [e1b, e2], "%s = ( %s KCons %s )" % (KP("( P +o suc n )"), KP("( P +o n )"), VPn)), e4a],
                                                       "%s = ( %s KCons %s )" % (KP("( P +o suc n )"), SH("n"), VPn)), e4b], "%s = ( %s KCons %s )" % (KP("( P +o suc n )"), SH("n"), YQ)), e5],
                  "%s = %s" % (KP("( P +o suc n )"), SH("suc n")))
    s1 = p.st("ex", [fin], "( %s -> ( suc n C_ N -> %s = %s ) )" % (c2.H, KP("( P +o suc n )"), SH("suc n")))
    s2 = p.st("ex", [s1], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    s3 = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "K")]
    fn = p.st("finds", f + [base, s3], "( K e. _om -> %s )" % PH("K"))
    cf = Ctx(p, KPPSH_H)
    bh = build(p, cf, BH, {})
    r = cf.st("mpd", [bh, cf.st("syl", [cf.get("K e. _om"), fn], PH("K"))], "( K C_ N -> %s )" % KPPSH)
    cf.st("mpd", [cf.get("K C_ N"), r], KPPSH)
    p.done()


def gen_kshcons():
    p = P("kshcons", "Shifting ` q ` past one field fewer is prepending that field's value to the shift past one field more.")
    c = Ctx(p, ("q e. %s" % D2, "N e. _om", "n e. N"))
    sq, sN, nN = c.get("q e. %s" % D2), c.get("N e. _om"), c.get("n e. N")
    YQ = "( q ` %s )" % KSB("N", "suc n")
    M, Mn = KSB("N", "suc n"), KSB("N", "n")
    rg = c.st("syl2anc", [sN, nN, p.st("ksbreg", [], "( ( N e. _om /\\ n e. N ) -> ( %s e. N /\\ %s = n ) )" % (M, KSB("N", "suc %s" % M)))], "( %s e. N /\\ %s = n )" % (M, KSB("N", "suc %s" % M)))
    mo = c.st("syl2anc", [c.st("simpld", [rg], "%s e. N" % M), sN, p.st("elnn", [], "( ( %s e. N /\\ N e. _om ) -> %s e. _om )" % (M, M))], "%s e. _om" % M)
    kn = c.st("syl2anc", [sN, nN, p.st("ksbsucg", [], "( ( N e. _om /\\ n e. N ) -> %s = suc %s )" % (Mn, M))], "%s = suc %s" % (Mn, M))
    mno = c.st("eqeltrd", [kn, c.st("syl", [mo, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (M, M))], "suc %s e. _om" % M)], "%s e. _om" % Mn)
    qf = c.st("syl", [sq, p.st("elmapi", [], "( q e. %s -> q : _om --> LW )" % D2)], "q : _om --> LW")
    # SH(n) e. D2
    c2 = Ctx(p, (c.t, "w e. _om"))
    a2 = c2.st("syl2anc", [up(p, mno, "%s e. _om" % Mn, [c.H, c2.H]), c2.get("w e. _om"), p.st("nnacl", [], "( ( %s e. _om /\\ w e. _om ) -> ( %s +o w ) e. _om )" % (Mn, Mn))], "( %s +o w ) e. _om" % Mn)
    v2 = c2.st("syl2anc", [up(p, qf, "q : _om --> LW", [c.H, c2.H]), a2, p.st("ffvelcdm", [], "( ( q : _om --> LW /\\ ( %s +o w ) e. _om ) -> ( q ` ( %s +o w ) ) e. LW )" % (Mn, Mn))], "( q ` ( %s +o w ) ) e. LW" % Mn)
    fm = p.st("fmptd", [v2, p.st("eqid", [], "%s = %s" % (SH("n"), SH("n")))], "( %s -> %s : _om --> LW )" % (c.H, SH("n")))
    em = c.st("a1i", [p.st("mp2an", [p.st("lwex", [], "LW e. _V"), p.st("omex", [], "_om e. _V"), p.st("elmapg", [], "( ( LW e. _V /\\ _om e. _V ) -> ( %s e. %s <-> %s : _om --> LW ) )" % (SH("n"), D2, SH("n")))],
                                 "( %s e. %s <-> %s : _om --> LW )" % (SH("n"), D2, SH("n")))], "( %s e. %s <-> %s : _om --> LW )" % (SH("n"), D2, SH("n")))
    shD = c.st("mpbird", [fm, em], "%s e. %s" % (SH("n"), D2))
    yL = c.st("syl2anc", [qf, mo, p.st("ffvelcdm", [], "( ( q : _om --> LW /\\ %s e. _om ) -> %s e. LW )" % (M, YQ))], "%s e. LW" % YQ)
    LHS = "( %s KCons %s )" % (SH("n"), YQ)
    lD = c.st("syl2anc", [shD, yL, p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> %s e. %s )" % (SH("n"), D2, YQ, LHS, D2))], "%s e. %s" % (LHS, D2))
    lF = fnom(p, c, LHS, lD)
    rF = c.st("a1i", [p.st("fnmpti", [p.st("fvex", [], "( q ` ( %s +o w ) ) e. _V" % KSB("N", "suc n")), p.st("eqid", [], "%s = %s" % (SH("suc n"), SH("suc n")))], "%s Fn _om" % SH("suc n"))], "%s Fn _om" % SH("suc n"))

    def pi(c3):
        ch = [c.H, c3.H]
        L = lambda lab, st: up(p, lab, st, ch)
        io = c3.get("i e. _om")
        GOAL = "( %s ` i ) = ( %s ` i )" % (LHS, SH("suc n"))
        nz = c3.st("syl", [io, p.st("nn0suc", [], "( i e. _om -> ( i = (/) \\/ E. u e. _om i = suc u ) )")], "( i = (/) \\/ E. u e. _om i = suc u )")
        # i = (/)
        c4 = Ctx(p, (c3.t, "i = (/)"))
        ch4 = ch + [c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        z1 = c4.st("syl2anc", [L4(shD, "%s e. %s" % (SH("n"), D2)), L4(yL, "%s e. LW" % YQ), p.st("kconsv0", [], "( ( %s e. %s /\\ %s e. LW ) -> ( %s ` (/) ) = %s )" % (SH("n"), D2, YQ, LHS, YQ))],
                   "( %s ` (/) ) = %s" % (LHS, YQ))
        z2 = c4.st("a1i", [p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("fvmpt", [p.st("!cong", [], "( w = (/) -> ( q ` ( %s +o w ) ) = ( q ` ( %s +o (/) ) ) )" % (M, M)), p.st("eqid", [], "%s = %s" % (SH("suc n"), SH("suc n"))),
                                                                                         p.st("fvex", [], "( q ` ( %s +o (/) ) ) e. _V" % M)], "( (/) e. _om -> ( %s ` (/) ) = ( q ` ( %s +o (/) ) ) )" % (SH("suc n"), M))],
                                    "( %s ` (/) ) = ( q ` ( %s +o (/) ) )" % (SH("suc n"), M))], "( %s ` (/) ) = ( q ` ( %s +o (/) ) )" % (SH("suc n"), M))
        z3 = c4.st("fveq2d", [c4.st("syl", [L4(mo, "%s e. _om" % M), p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (M, M, M))], "( %s +o (/) ) = %s" % (M, M))], "( q ` ( %s +o (/) ) ) = %s" % (M, YQ))
        z4 = c4.st("eqtr4d", [z1, c4.st("eqtrd", [z2, z3], "( %s ` (/) ) = %s" % (SH("suc n"), YQ))], "( %s ` (/) ) = ( %s ` (/) )" % (LHS, SH("suc n")))
        zr, zrt = rw(p, c4, z4, "( %s ` (/) ) = ( %s ` (/) )" % (LHS, SH("suc n")), c4.st("eqcomd", [c4.get("i = (/)")], "(/) = i"), "(/)", "i")
        assert zrt == GOAL, zrt
        # i = suc u
        c5a = Ctx(p, (c3.t, "u e. _om"))
        c5 = Ctx(p, (c5a.t, "i = suc u"))
        ch5 = ch + [c5a.H, c5.H]
        L5 = lambda lab, st: up(p, lab, st, ch5)
        wo = up(p, c5a.get("u e. _om"), "u e. _om", [c5a.H, c5.H])
        sw = c5.st("syl", [wo, p.st("peano2", [], "( u e. _om -> suc u e. _om )")], "suc u e. _om")
        y1 = c5.st("syl3anc", [L5(shD, "%s e. %s" % (SH("n"), D2)), L5(yL, "%s e. LW" % YQ), wo, p.st("kconsvs", [], "( ( %s e. %s /\\ %s e. LW /\\ u e. _om ) -> ( %s ` suc u ) = ( %s ` u ) )" % (SH("n"), D2, YQ, LHS, SH("n")))],
                   "( %s ` suc u ) = ( %s ` u )" % (LHS, SH("n")))
        y2 = c5.st("syl", [wo, p.st("fvmpt", [p.st("!cong", [], "( w = u -> ( q ` ( %s +o w ) ) = ( q ` ( %s +o u ) ) )" % (Mn, Mn)), p.st("eqid", [], "%s = %s" % (SH("n"), SH("n"))),
                                              p.st("fvex", [], "( q ` ( %s +o u ) ) e. _V" % Mn)], "( u e. _om -> ( %s ` u ) = ( q ` ( %s +o u ) ) )" % (SH("n"), Mn))], "( %s ` u ) = ( q ` ( %s +o u ) )" % (SH("n"), Mn))
        y3 = c5.st("syl", [sw, p.st("fvmpt", [p.st("!cong", [], "( w = suc u -> ( q ` ( %s +o w ) ) = ( q ` ( %s +o suc u ) ) )" % (M, M)), p.st("eqid", [], "%s = %s" % (SH("suc n"), SH("suc n"))),
                                              p.st("fvex", [], "( q ` ( %s +o suc u ) ) e. _V" % M)], "( suc u e. _om -> ( %s ` suc u ) = ( q ` ( %s +o suc u ) ) )" % (SH("suc n"), M))],
                   "( %s ` suc u ) = ( q ` ( %s +o suc u ) )" % (SH("suc n"), M))
        a1 = c5.st("oveq1d", [L5(kn, "%s = suc %s" % (Mn, M))], "( %s +o u ) = ( suc %s +o u )" % (Mn, M))
        a2 = c5.st("syl2anc", [L5(mo, "%s e. _om" % M), wo, p.st("nnsucadd2", [], "( ( %s e. _om /\\ u e. _om ) -> ( suc %s +o u ) = suc ( %s +o u ) )" % (M, M, M))], "( suc %s +o u ) = suc ( %s +o u )" % (M, M))
        a3 = c5.st("syl2anc", [L5(mo, "%s e. _om" % M), wo, p.st("nnasuc", [], "( ( %s e. _om /\\ u e. _om ) -> ( %s +o suc u ) = suc ( %s +o u ) )" % (M, M, M))], "( %s +o suc u ) = suc ( %s +o u )" % (M, M))
        a4 = c5.st("eqtr4d", [c5.st("eqtrd", [a1, a2], "( %s +o u ) = suc ( %s +o u )" % (Mn, M)), a3], "( %s +o u ) = ( %s +o suc u )" % (Mn, M))
        y4 = c5.st("eqtr4d", [c5.st("eqtrd", [c5.st("eqtrd", [y1, y2], "( %s ` suc u ) = ( q ` ( %s +o u ) )" % (LHS, Mn)), c5.st("fveq2d", [a4], "( q ` ( %s +o u ) ) = ( q ` ( %s +o suc u ) )" % (Mn, M))],
                                              "( %s ` suc u ) = ( q ` ( %s +o suc u ) )" % (LHS, M)), y3], "( %s ` suc u ) = ( %s ` suc u )" % (LHS, SH("suc n")))
        yr, yrt = rw(p, c5, y4, "( %s ` suc u ) = ( %s ` suc u )" % (LHS, SH("suc n")), c5.st("eqcomd", [c5.get("i = suc u")], "suc u = i"), "suc u", "i")
        assert yrt == GOAL, yrt
        sr = p.st("rexlimdva", [p.st("ex", [yr], "( %s -> ( i = suc u -> %s ) )" % (c5a.H, GOAL))], "( %s -> ( E. u e. _om i = suc u -> %s ) )" % (c3.H, GOAL))
        return c3.st("mpjaod", [p.st("ex", [zr], "( %s -> ( i = (/) -> %s ) )" % (c3.H, GOAL)), sr, nz], GOAL)
    al = ral_intro(p, c, "x", "i", "_om", lambda x: "( %s ` %s ) = ( %s ` %s )" % (LHS, x, SH("suc n"), x), pi)
    ef = c.st("syl2anc", [lF, rF, p.st("eqfnfv", [], "( ( %s Fn _om /\\ %s Fn _om ) -> ( %s = %s <-> A. x e. _om ( %s ` x ) = ( %s ` x ) ) )" % (LHS, SH("suc n"), LHS, SH("suc n"), LHS, SH("suc n")))],
              "( %s = %s <-> A. x e. _om ( %s ` x ) = ( %s ` x ) )" % (LHS, SH("suc n"), LHS, SH("suc n")))
    c.st("mpbird", [al, ef], "%s = %s" % (LHS, SH("suc n")))
    p.done()


if __name__ == "__main__":
    gen_kshcons()
    gen_kppsh()
    open("k57f.msrc", "w").write("\n".join(kh.L) + "\n")
