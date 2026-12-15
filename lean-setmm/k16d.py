#!/usr/bin/env python3
"""Step 4a (k16, the recursor's value, fourth part): the value of the
recursor ( KVr ) and its typing.  Iterated application stays in ` LW `
( kawlw ); the value of a constant of the declaration applied to
parameters and further arguments ( kvapp ); the value of a minor premise
applied to the fields of a constructor ( kvrmin ); the typing kvrtyp.
Writes k16d.msrc."""
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, trep, rw, eq_sub, up
from k13c import XT, CU, AW, ral_intro, rsp_at
from k16a import BD, DM, LIFT, INSL, RC, UL, PARt, SHv, exl, pi_parts, SPA as SPA_
from k16b import USp, Pp, Qq, Mm, Cs, Fs, Ks, Bs, Cp, Lj, CODs, RSs, CTs, HDs, LB, MNk, GCo, kmn_at, kmn_out, CSs
from k16c import XTl, KIl
from k15b import R0, dpr, FS, FSbody, VC, VCbody, FCfun, TupleDef, FIfun, VI
from k16b import HD_t, MNk as MNkk, NR, RTp, MTp, IDXp, CH, PIT, A1p, As, Is, KBA, LA, QM, MAJs, MAJ2s, BAQ, BODYs, PMB, SVL, VLs, LG, NN, GC, kidx_out, SQ, MNk as MNk_
from k15c import lw1o, G3
from k15d import fd_of, ARGSw as ARGS3, CUS as CUS15
from k13c import AT

SGp = "( j' e. _om |-> ( ( KEv ` ( %s ` j' ) ) ` S ) )" % USp
SGj = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` S ) )" % USp
SGn = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) )" % USp
CUl = lambda e, N, F, r, s, t: "( ( KCu ` %s ) ` <. %s , <. %s , <. %s , <. %s , %s >. >. >. >. )" % (e, N, F, s, r, t)
OUT = lambda Hx, P_, N, K: "( ( KBa ` <. ( ( KBa ` <. <. 2o , <. ( 1st ` %s ) , %s >. >. , %s >. ) ` %s ) , %s >. ) ` (/) )" % (Hx, USp, P_, K, N)


def sg_eqs(p):
    """closed: SGj = SGp , SGn = SGp , USp e. _V"""
    body = lambda v: "( ( KEv ` ( %s ` %s ) ) ` S )" % (USp, v)
    ej = p.st("cbvmptv", [p.st("!cong", [], "( j = j' -> %s = %s )" % (body("j"), body("j'")))], "%s = %s" % (SGj, SGp))
    en = p.st("cbvmptv", [p.st("!cong", [], "( n = j' -> %s = %s )" % (body("n"), body("j'")))], "%s = %s" % (SGn, SGp))
    uv = p.st("elexi", [p.st("kexus", [], "%s e. %s" % (USp, UL))], "%s e. _V" % USp)
    return ej, en, uv


def sgp_d1(p, c, sS):
    ej, en, uv = sg_eqs(p)
    a = c.st("syl2anc", [sS, c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, UL))], "%s e. %s" % (USp, UL)),
                         p.st("kusucl", [], "( ( S e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, USp, UL, SGj, D1))], "%s e. %s" % (SGj, D1))
    return c.st("eqeltrrd", [c.st("a1i", [ej], "%s = %s" % (SGj, SGp)), a], "%s e. %s" % (SGp, D1))


def kawext_inst(p, c, N, Nl, Y, Yl, a, al, b, bl, prem):
    """( H -> AW(a,N,b) = AW(a,N,Y) ) ; prem: ( H -> A. o e. N ( b ` o ) = ( Y ` o ) )"""
    EXB = lambda a_, b_: "( A. o e. %s ( %s ` o ) = ( %s ` o ) -> %s = %s )" % (N, b_, Y, AW(a_, N, b_), AW(a_, N, Y))
    kx = p.st("kawext", [], "( %s e. _om -> ( %s e. %s -> A. a e. _V A. b e. %s %s ) )" % (N, Y, D2, D2, EXB("a", "b")))
    kx1 = c.st("sylc", [Nl, Yl, kx], "A. a e. _V A. b e. %s %s" % (D2, EXB("a", "b")))
    kx2 = c.st("sylc", [c.st("jca", [al, bl], "( %s e. _V /\\ %s e. %s )" % (a, b, D2)), kx1,
                        p.st("rspc2v", [p.st("!cong", [], "( a = %s -> ( %s <-> %s ) )" % (a, EXB("a", "b"), EXB(a, "b"))), p.st("!cong", [], "( b = %s -> ( %s <-> %s ) )" % (b, EXB(a, "b"), EXB(a, b)))],
                             "( ( %s e. _V /\\ %s e. %s ) -> ( A. a e. _V A. b e. %s %s -> %s ) )" % (a, b, D2, D2, EXB("a", "b"), EXB(a, b)))], EXB(a, b))
    return c.st("mpd", [prem, kx2], "%s = %s" % (AW(a, N, b), AW(a, N, Y)))


def kcuapp_inst(p, c, E, El, N, Nl, F, Fl, R, Rl, kps, q, ql, s, sl, t, tl):
    """( H -> AW(KCu(E,N,F,R)(s,t), N, q) = ( F ` q ) )"""
    APB = lambda e, r: "( %s -> A. q e. %s %s = ( %s ` q ) )" % (KPS(e, N), XTl(e, N, r, s, t), AW(CUl(e, N, F, r, s, t), N, "q"), F)
    kca = p.st("kcuapp", [], "( %s e. _om -> ( ( ( %s e. %s /\\ %s e. %s ) /\\ %s e. %s ) -> A. e e. KEx A. r e. %s %s ) )" % (N, s, D1, t, D3, F, FD, D2, APB("e", "r")))
    kca1 = c.st("sylc", [Nl, c.st("jca", [c.st("jca", [sl, tl], "( %s e. %s /\\ %s e. %s )" % (s, D1, t, D3)), Fl], "( ( %s e. %s /\\ %s e. %s ) /\\ %s e. %s )" % (s, D1, t, D3, F, FD)), kca],
                    "A. e e. KEx A. r e. %s %s" % (D2, APB("e", "r")))
    kca2 = c.st("sylc", [c.st("jca", [El, Rl], "( %s e. KEx /\\ %s e. %s )" % (E, R, D2)), kca1,
                         p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (E, APB("e", "r"), APB(E, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (R, APB(E, "r"), APB(E, R)))],
                              "( ( %s e. KEx /\\ %s e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (E, R, D2, D2, APB("e", "r"), APB(E, R)))], APB(E, R))
    al = c.st("mpd", [kps, kca2], "A. q e. %s %s = ( %s ` q )" % (XTl(E, N, R, s, t), AW(CUl(E, N, F, R, s, t), N, "q"), F))
    return rsp_at(p, c, "q", q, XTl(E, N, R, s, t), lambda x: "%s = ( %s ` %s )" % (AW(CUl(E, N, F, R, s, t), N, x), F, x), al, ql)


def kiba_inst(p, c, H, Hv, C, Cl, i, il, r, rl, t="U"):
    """( H -> KI(KBa(<H,C>) at i)(W(S,r,t)) = AW(KI(H)(W(S,r,t)), C, (w |-> r ` (i +o w))) )"""
    BA = "( ( KBa ` <. %s , %s >. ) ` i )" % (H, C)
    BOD = lambda i_, r_: "%s = %s" % (KIl("( ( KBa ` <. %s , %s >. ) ` %s )" % (H, C, i_), r_, "S", t), AW(KIl(H, r_, "S", t), C, "( w e. _om |-> ( %s ` ( %s +o w ) ) )" % (r_, i_)))
    k = p.st("kiba", [Hv], "( %s e. _om -> ( ( S e. %s /\\ %s e. %s ) -> A. i e. _om A. r e. %s %s ) )" % (C, D1, t, D3, D2, BOD("i", "r")))
    k1 = c.st("sylc", [Cl, c.st("jca", [c.get("S e. %s" % D1), c.get("%s e. %s" % (t, D3))], "( S e. %s /\\ %s e. %s )" % (D1, t, D3)), k], "A. i e. _om A. r e. %s %s" % (D2, BOD("i", "r")))
    return c.st("sylc", [c.st("jca", [il, rl], "( %s e. _om /\\ %s e. %s )" % (i, r, D2)), k1,
                         p.st("rspc2v", [p.st("!cong", [], "( i = %s -> ( %s <-> %s ) )" % (i, BOD("i", "r"), BOD(i, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (r, BOD(i, "r"), BOD(i, r)))],
                              "( ( %s e. _om /\\ %s e. %s ) -> ( A. i e. _om A. r e. %s %s -> %s ) )" % (i, r, D2, D2, BOD("i", "r"), BOD(i, r)))], BOD(i, r))


def fvmpt_at(p, c, var, F, body_fn, val, vall, vex, dom="_om"):
    """( H -> ( F ` val ) = body(val) ) for F = ( var e. dom |-> body(var) ); vex: closed label of body(val) e. _V"""
    return c.st("syl", [vall, p.st("fvmpt", [p.st("!cong", [], "( %s = %s -> %s = %s )" % (var, val, body_fn(var), body_fn(val))), p.st("eqid", [], "%s = %s" % (F, F)), vex],
                                   "( %s e. %s -> ( %s ` %s ) = %s )" % (val, dom, F, val, body_fn(val)))], "( %s ` %s ) = %s" % (F, val, body_fn(val)))


# ------------------------------------------------------------------ kawlw
def gen_kawlw():
    p = P("kawlw", "Iterated application of an element of ` LW ` stays in ` LW ` .")
    PH = lambda m: "( R e. %s -> A. b e. LW %s e. LW )" % (D2, AW("b", m, "R"))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, "R e. %s" % D2)

    def pb(c1):
        e0 = c1.st("syl2anc", [c1.st("elexd", [c1.get("a e. LW")], "a e. _V"), c1.get("R e. %s" % D2), p.st("kaw0", [], "( ( a e. _V /\\ R e. %s ) -> %s = a )" % (D2, AW("a", "(/)", "R")))], "%s = a" % AW("a", "(/)", "R"))
        return c1.st("eqeltrd", [e0, c1.get("a e. LW")], "%s e. LW" % AW("a", "(/)", "R"))
    base = ral_intro(p, c0, "b", "a", "LW", lambda b: "%s e. LW" % AW(b, "(/)", "R"), pb)
    c = Ctx(p, (("n e. _om", PH("n")), "R e. %s" % D2))
    sR = c.get("R e. %s" % D2)
    ih = c.st("mpd", [sR, c.get(PH("n"))], "A. b e. LW %s e. LW" % AW("b", "n", "R"))

    def ps(c1):
        ch = [c.H, c1.H]
        sa = c1.get("a e. LW")
        im = c1.st("syl", [sa, p.st("kuima", [], "( a e. LW -> ( a \" { ( R ` n ) } ) e. LW )")], "( a \" { ( R ` n ) } ) e. LW")
        i2 = rsp_at(p, c1, "b", "( a \" { ( R ` n ) } )", "LW", lambda b: "%s e. LW" % AW(b, "n", "R"), up(p, ih, "A. b e. LW %s e. LW" % AW("b", "n", "R"), ch), im)
        ks = c1.st("syl3anc", [c1.st("elexd", [sa], "a e. _V"), c1.get("n e. _om"), c1.get("R e. %s" % D2), p.st("kawsuc", [], "( ( a e. _V /\\ n e. _om /\\ R e. %s ) -> %s = %s )" % (D2, AW("a", "suc n", "R"), AW("( a \" { ( R ` n ) } )", "n", "R")))],
                   "%s = %s" % (AW("a", "suc n", "R"), AW("( a \" { ( R ` n ) } )", "n", "R")))
        return c1.st("eqeltrd", [ks, i2], "%s e. LW" % AW("a", "suc n", "R"))
    al = ral_intro(p, c, "b", "a", "LW", lambda b: "%s e. LW" % AW(b, "suc n", "R"), ps)
    s3 = p.st("ex", [al], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s3], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, ("N e. _om", "R e. %s" % D2, "V e. LW"))
    al2 = cf.st("mpd", [cf.get("R e. %s" % D2), cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], "A. b e. LW %s e. LW" % AW("b", "N", "R"))
    rsp_at(p, cf, "b", "V", "LW", lambda b: "%s e. LW" % AW(b, "N", "R"), al2, cf.get("V e. LW"))
    p.done()


# ------------------------------------------------------------------ kvapp
NPN = "( P +o N )"
VAL = "( ( U ` ( 1st ` H ) ) ` %s ) = %s" % (SGp, CUl("E", NPN, "F", R0, SGp, "V"))
KVAPP_H = (("S e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3),
           (VAL, ("P e. _om", "N e. _om", "E e. KEx"), (KPS("E", NPN), "F e. %s" % FD, "Z e. %s" % XTl("E", NPN, R0, SGp, "V"))),
           (("R e. %s" % D2, "K e. _om"), ("A. o e. N ( R ` o ) = ( Z ` o )", "A. o e. P ( R ` ( K +o o ) ) = ( Z ` ( N +o o ) )")))


def gen_kvapp():
    p = P("kvapp", "The value of a constant applied to ` P ` parameters and ` N ` further arguments, when the constant's value is an iterated lambda, is its body at the valuation of the arguments.")
    c = Ctx(p, KVAPP_H)
    g = c.get
    sS, sU, sV, hv, sP, sN, sE, kpE, sF, zX, sR, sK, a1, a2 = [g(x) for x in ("S e. %s" % D1, "U e. %s" % D3, "V e. %s" % D3, VAL, "P e. _om", "N e. _om", "E e. KEx", KPS("E", NPN), "F e. %s" % FD,
                                                                          "Z e. %s" % XTl("E", NPN, R0, SGp, "V"), "R e. %s" % D2, "K e. _om", "A. o e. N ( R ` o ) = ( Z ` o )", "A. o e. P ( R ` ( K +o o ) ) = ( Z ` ( N +o o ) )")]
    ej, en, uv = sg_eqs(p)
    ICs = "<. 2o , <. ( 1st ` H ) , %s >. >." % USp
    H1 = "( ( KBa ` <. %s , P >. ) ` K )" % ICs
    R0w = "( w e. _om |-> ( R ` ( (/) +o w ) ) )"
    RKw = "( w e. _om |-> ( R ` ( K +o w ) ) )"
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    e1 = kiba_inst(p, c, H1, p.st("fvex", [], "%s e. _V" % H1), "N", sN, "(/)", z0, "R", sR)
    e2 = kiba_inst(p, c, ICs, p.st("opex", [], "%s e. _V" % ICs), "P", sP, "K", sK, "R", sR)
    WR = W("S", "R", "U")
    e3 = c.st("syl", [c.st("3jca", [sS, sR, sU], "( S e. %s /\\ R e. %s /\\ U e. %s )" % (D1, D2, D3)),
                      p.st("kict", [p.st("fvex", [], "( 1st ` H ) e. _V"), uv], "( ( S e. %s /\\ R e. %s /\\ U e. %s ) -> %s = ( ( U ` ( 1st ` H ) ) ` %s ) )" % (D1, D2, D3, KI(ICs, WR), SGn))],
              "%s = ( ( U ` ( 1st ` H ) ) ` %s )" % (KI(ICs, WR), SGn))
    CUV = CUl("E", NPN, "F", R0, SGp, "V")
    e3b = c.st("eqtrd", [c.st("eqtrd", [e3, c.st("a1i", [p.st("fveq2i", [en], "( ( U ` ( 1st ` H ) ) ` %s ) = ( ( U ` ( 1st ` H ) ) ` %s )" % (SGn, SGp))], "( ( U ` ( 1st ` H ) ) ` %s ) = ( ( U ` ( 1st ` H ) ) ` %s )" % (SGn, SGp))],
                                    "%s = ( ( U ` ( 1st ` H ) ) ` %s )" % (KI(ICs, WR), SGp)), hv], "%s = %s" % (KI(ICs, WR), CUV))
    e23 = c.st("eqtrd", [e2, c.st("syl", [e3b, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI(ICs, WR), CUV, AW(KI(ICs, WR), "P", RKw), AW(CUV, "P", RKw)))], "%s = %s" % (AW(KI(ICs, WR), "P", RKw), AW(CUV, "P", RKw)))],
               "%s = %s" % (KI(H1, WR), AW(CUV, "P", RKw)))
    e123 = c.st("eqtrd", [e1, c.st("syl", [e23, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI(H1, WR), AW(CUV, "P", RKw), AW(KI(H1, WR), "N", R0w), AW(AW(CUV, "P", RKw), "N", R0w)))],
                                   "%s = %s" % (AW(KI(H1, WR), "N", R0w), AW(AW(CUV, "P", RKw), "N", R0w)))],
                "%s = %s" % (KI(OUT("H", "P", "N", "K"), WR), AW(AW(CUV, "P", RKw), "N", R0w)))
    # the argument valuations
    sgd = sgp_d1(p, c, sS)
    nP = c.st("syl2anc", [sP, sN, p.st("nnacl", [], "( ( P e. _om /\\ N e. _om ) -> %s e. _om )" % NPN)], "%s e. _om" % NPN)
    zsh = c.st("syl2anc", [c.st("jca", [c.st("3jca", [sgd, c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), sV], "( %s e. %s /\\ %s e. %s /\\ V e. %s )" % (SGp, D1, R0, D2, D3)),
                                        c.st("3jca", [sE, nP, kpE], "( E e. KEx /\\ %s e. _om /\\ %s )" % (NPN, KPS("E", NPN)))],
                                  "( ( %s e. %s /\\ %s e. %s /\\ V e. %s ) /\\ ( E e. KEx /\\ %s e. _om /\\ %s ) )" % (SGp, D1, R0, D2, D3, NPN, KPS("E", NPN))), zX,
                            p.st("kxtshr", [], "( ( ( ( %s e. %s /\\ %s e. %s /\\ V e. %s ) /\\ ( E e. KEx /\\ %s e. _om /\\ %s ) ) /\\ Z e. %s ) -> ( Z e. %s /\\ A. v e. _om ( Z ` ( %s +o v ) ) = ( %s ` v ) ) )" % (
                                SGp, D1, R0, D2, D3, NPN, KPS("E", NPN), XTl("E", NPN, R0, SGp, "V"), D2, NPN, R0))], "( Z e. %s /\\ A. v e. _om ( Z ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, NPN, R0))
    zD = c.st("simpld", [zsh], "Z e. %s" % D2)
    r0d = c.st("syl2anc", [sR, z0, p.st("kshncl", [], "( ( R e. %s /\\ (/) e. _om ) -> %s e. %s )" % (D2, R0w, D2))], "%s e. %s" % (R0w, D2))
    rkd = c.st("syl2anc", [sR, sK, p.st("kshncl", [], "( ( R e. %s /\\ K e. _om ) -> %s e. %s )" % (D2, RKw, D2))], "%s e. %s" % (RKw, D2))
    PZ = PARt("Z", "N")
    pzd = c.st("syl2anc", [zD, sN, p.st("kshncl", [], "( ( Z e. %s /\\ N e. _om ) -> %s e. %s )" % (D2, PZ, D2))], "%s e. %s" % (PZ, D2))

    def q1(c2):
        ch = [c.H, c2.H]
        bN = c2.get("b e. N")
        bo = c2.st("syl2anc", [bN, up(p, sN, "N e. _om", ch), p.st("elnn", [], "( ( b e. N /\\ N e. _om ) -> b e. _om )")], "b e. _om")
        f1 = fvmpt_at(p, c2, "w", R0w, lambda w: "( R ` ( (/) +o %s ) )" % w, "b", bo, p.st("fvex", [], "( R ` ( (/) +o b ) ) e. _V"))
        f2 = c2.st("fveq2d", [c2.st("syl", [bo, p.st("nna0r", [], "( b e. _om -> ( (/) +o b ) = b )")], "( (/) +o b ) = b")], "( R ` ( (/) +o b ) ) = ( R ` b )")
        f3 = rsp_at(p, c2, "o", "b", "N", lambda o: "( R ` %s ) = ( Z ` %s )" % (o, o), up(p, a1, "A. o e. N ( R ` o ) = ( Z ` o )", ch), bN)
        return c2.st("eqtrd", [c2.st("eqtrd", [f1, f2], "( %s ` b ) = ( R ` b )" % R0w), f3], "( %s ` b ) = ( Z ` b )" % R0w)
    pr1 = ral_intro(p, c, "o", "b", "N", lambda o: "( %s ` %s ) = ( Z ` %s )" % (R0w, o, o), q1)

    def q2(c2):
        ch = [c.H, c2.H]
        bP = c2.get("b e. P")
        bo = c2.st("syl2anc", [bP, up(p, sP, "P e. _om", ch), p.st("elnn", [], "( ( b e. P /\\ P e. _om ) -> b e. _om )")], "b e. _om")
        f1 = fvmpt_at(p, c2, "w", RKw, lambda w: "( R ` ( K +o %s ) )" % w, "b", bo, p.st("fvex", [], "( R ` ( K +o b ) ) e. _V"))
        f2 = fvmpt_at(p, c2, "w", PZ, lambda w: "( Z ` ( N +o %s ) )" % w, "b", bo, p.st("fvex", [], "( Z ` ( N +o b ) ) e. _V"))
        f3 = rsp_at(p, c2, "o", "b", "P", lambda o: "( R ` ( K +o %s ) ) = ( Z ` ( N +o %s ) )" % (o, o), up(p, a2, "A. o e. P ( R ` ( K +o o ) ) = ( Z ` ( N +o o ) )", ch), bP)
        return c2.st("eqtr4d", [c2.st("eqtrd", [f1, f3], "( %s ` b ) = ( Z ` ( N +o b ) )" % RKw), f2], "( %s ` b ) = ( %s ` b )" % (RKw, PZ))
    pr2 = ral_intro(p, c, "o", "b", "P", lambda o: "( %s ` %s ) = ( %s ` %s )" % (RKw, o, PZ, o), q2)
    av = lambda x: c.st("a1i", [p.st("fvex", [], "%s e. _V" % x)], "%s e. _V" % x)
    x1 = kawext_inst(p, c, "N", sN, "Z", zD, AW(CUV, "P", RKw), av(AW(CUV, "P", RKw)), R0w, r0d, pr1)
    x2 = kawext_inst(p, c, "P", sP, PZ, pzd, CUV, av(CUV), RKw, rkd, pr2)
    x2b = c.st("syl", [x2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (AW(CUV, "P", RKw), AW(CUV, "P", PZ), AW(AW(CUV, "P", RKw), "N", "Z"), AW(AW(CUV, "P", PZ), "N", "Z")))],
               "%s = %s" % (AW(AW(CUV, "P", RKw), "N", "Z"), AW(AW(CUV, "P", PZ), "N", "Z")))
    cm = c.st("syl2anc", [c.st("3jca", [av(CUV), sP, sN], "( %s e. _V /\\ P e. _om /\\ N e. _om )" % CUV), zD,
                          p.st("kawcmp", [], "( ( ( %s e. _V /\\ P e. _om /\\ N e. _om ) /\\ Z e. %s ) -> %s = %s )" % (CUV, D2, AW(AW(CUV, "P", PZ), "N", "Z"), AW(CUV, NPN, "Z")))],
              "%s = %s" % (AW(AW(CUV, "P", PZ), "N", "Z"), AW(CUV, NPN, "Z")))
    ka = kcuapp_inst(p, c, "E", sE, NPN, nP, "F", sF, R0, c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2)), kpE, "Z", zX, SGp, sgd, "V", sV)
    LHS = KI(OUT("H", "P", "N", "K"), WR)
    s1 = c.st("eqtrd", [e123, x1], "%s = %s" % (LHS, AW(AW(CUV, "P", RKw), "N", "Z")))
    s2 = c.st("eqtrd", [s1, x2b], "%s = %s" % (LHS, AW(AW(CUV, "P", PZ), "N", "Z")))
    s3 = c.st("eqtrd", [s2, cm], "%s = %s" % (LHS, AW(CUV, NPN, "Z")))
    c.st("eqtrd", [s3, ka], "%s = ( F ` Z )" % LHS)
    p.done()


# ------------------------------------------------------------------ kspsuc2, kspex
SPF = "( z e. _V |-> ( 1st ` ( 2nd ` z ) ) )"


def gen_kspsuc2():
    p = P("kspsuc2", "One more step down an application spine takes the head of the previous step.")
    c = Ctx(p, ("E e. KEx", "M e. _om"))
    sE, sM = c.get("E e. KEx"), c.get("M e. _om")
    eV = c.st("elexd", [sE], "E e. _V")
    RC_ = lambda m: "( rec ( %s , E ) ` %s )" % (SPF, m)
    sm = c.st("syl", [sM, p.st("peano2", [], "( M e. _om -> suc M e. _om )")], "suc M e. _om")
    k1 = c.st("syl2anc", [eV, sm, p.st("kspval", [], "( ( E e. _V /\\ suc M e. _om ) -> ( E KSp suc M ) = %s )" % RC_("suc M"))], "( E KSp suc M ) = %s" % RC_("suc M"))
    k2 = c.st("syl", [c.st("syl", [sM, p.st("nnon", [], "( M e. _om -> M e. On )")], "M e. On"), p.st("rdgsuc", [], "( M e. On -> %s = ( %s ` %s ) )" % (RC_("suc M"), SPF, RC_("M")))], "%s = ( %s ` %s )" % (RC_("suc M"), SPF, RC_("M")))
    SPF2 = "( y e. _V |-> ( 1st ` ( 2nd ` y ) ) )"
    cb = p.st("cbvmptv", [p.st("!cong", [], "( z = y -> ( 1st ` ( 2nd ` z ) ) = ( 1st ` ( 2nd ` y ) ) )")], "%s = %s" % (SPF, SPF2))
    k3a = c.st("a1i", [p.st("fveq1i", [cb], "( %s ` %s ) = ( %s ` %s )" % (SPF, RC_("M"), SPF2, RC_("M")))], "( %s ` %s ) = ( %s ` %s )" % (SPF, RC_("M"), SPF2, RC_("M")))
    k3b0 = c.st("a1i", [p.st("ax-mp", [p.st("fvex", [], "%s e. _V" % RC_("M")), p.st("fvmpt", [p.st("!cong", [], "( y = %s -> ( 1st ` ( 2nd ` y ) ) = ( 1st ` ( 2nd ` %s ) ) )" % (RC_("M"), RC_("M"))), p.st("eqid", [], "%s = %s" % (SPF2, SPF2)), p.st("fvex", [], "( 1st ` ( 2nd ` %s ) ) e. _V" % RC_("M"))],
                                                                                          "( %s e. _V -> ( %s ` %s ) = ( 1st ` ( 2nd ` %s ) ) )" % (RC_("M"), SPF2, RC_("M"), RC_("M")))],
                                    "( %s ` %s ) = ( 1st ` ( 2nd ` %s ) )" % (SPF2, RC_("M"), RC_("M")))], "( %s ` %s ) = ( 1st ` ( 2nd ` %s ) )" % (SPF2, RC_("M"), RC_("M")))
    k3b = c.st("eqtrd", [k3a, k3b0], "( %s ` %s ) = ( 1st ` ( 2nd ` %s ) )" % (SPF, RC_("M"), RC_("M")))
    k4 = c.st("syl2anc", [eV, sM, p.st("kspval", [], "( ( E e. _V /\\ M e. _om ) -> ( E KSp M ) = %s )" % RC_("M"))], "( E KSp M ) = %s" % RC_("M"))
    k5 = c.st("fveq2d", [c.st("fveq2d", [k4], "( 2nd ` ( E KSp M ) ) = ( 2nd ` %s )" % RC_("M"))], "( 1st ` ( 2nd ` ( E KSp M ) ) ) = ( 1st ` ( 2nd ` %s ) )" % RC_("M"))
    c.st("eqtr4d", [c.st("eqtrd", [c.st("eqtrd", [k1, k2], "( E KSp suc M ) = ( %s ` %s )" % (SPF, RC_("M"))), k3b], "( E KSp suc M ) = ( 1st ` ( 2nd ` %s ) )" % RC_("M")), k5],
         "( E KSp suc M ) = ( 1st ` ( 2nd ` ( E KSp M ) ) )")
    p.done()


def gen_kspex():
    p = P("kspex", "The steps and the arguments of an application spine of an expression are expressions.")
    SPm = lambda m: "A. o e. %s ( 1st ` ( E KSp o ) ) = 3o" % m
    CON = lambda m: "( ( E KSp %s ) e. KEx /\\ A. o e. %s ( E KAg o ) e. KEx )" % (m, m)
    PH = lambda m: "( ( E e. KEx /\\ %s ) -> %s )" % (SPm(m), CON(m))
    f = [p.st("!cong", [], "( m = %s -> ( %s <-> %s ) )" % (v, PH("m"), PH(v))) for v in ("(/)", "n", "suc n", "N")]
    c0 = Ctx(p, ("E e. KEx", SPm("(/)")))
    R0_ = "( rec ( %s , E ) ` (/) )" % SPF
    k0 = c0.st("syl2anc", [c0.st("elexd", [c0.get("E e. KEx")], "E e. _V"), c0.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"), p.st("kspval", [], "( ( E e. _V /\\ (/) e. _om ) -> ( E KSp (/) ) = %s )" % R0_)], "( E KSp (/) ) = %s" % R0_)
    k0b = c0.st("eqtrd", [k0, c0.st("syl", [c0.get("E e. KEx"), p.st("rdg0g", [], "( E e. KEx -> %s = E )" % R0_)], "%s = E" % R0_)], "( E KSp (/) ) = E")
    b = c0.st("jca", [c0.st("eqeltrd", [k0b, c0.get("E e. KEx")], "( E KSp (/) ) e. KEx"),
                      c0.st("a1i", [p.st("ral0", [], "A. o e. (/) ( E KAg o ) e. KEx")], "A. o e. (/) ( E KAg o ) e. KEx")], CON("(/)"))
    base = b
    c = Ctx(p, (("n e. _om", PH("n")), ("E e. KEx", SPm("suc n"))))
    sn, sE, sp1 = c.get("n e. _om"), c.get("E e. KEx"), c.get(SPm("suc n"))
    spn = c.st("syl", [sp1, p.st("ax-mp", [p.st("sssucid", [], "n C_ suc n"), p.st("ssralv", [], "( n C_ suc n -> ( %s -> %s ) )" % (SPm("suc n"), SPm("n")))], "( %s -> %s )" % (SPm("suc n"), SPm("n")))], SPm("n"))
    ih = c.st("mpd", [c.st("jca", [sE, spn], "( E e. KEx /\\ %s )" % SPm("n")), c.get(PH("n"))], CON("n"))
    skn, agn = c.st("simpld", [ih], "( E KSp n ) e. KEx"), c.st("simprd", [ih], "A. o e. n ( E KAg o ) e. KEx")
    t3 = rsp_at(p, c, "o", "n", "suc n", lambda o: "( 1st ` ( E KSp %s ) ) = 3o" % o, sp1, c.st("syl", [sn, p.st("sucidg", [], "( n e. _om -> n e. suc n )")], "n e. suc n"))
    A_, B_ = "( 1st ` ( 2nd ` ( E KSp n ) ) )", "( 2nd ` ( 2nd ` ( E KSp n ) ) )"
    k3 = c.st("sylc", [skn, t3, p.st("kex3", [], "( ( E KSp n ) e. KEx -> ( ( 1st ` ( E KSp n ) ) = 3o -> ( ( E KSp n ) = <. 3o , <. %s , %s >. >. /\\ ( %s e. KEx /\\ %s e. KEx ) ) ) )" % (A_, B_, A_, B_))],
               "( ( E KSp n ) = <. 3o , <. %s , %s >. >. /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (A_, B_, A_, B_))
    aK, bK = c.st("simprld", [k3], "%s e. KEx" % A_), c.st("simprrd", [k3], "%s e. KEx" % B_)
    ss = c.st("syl2anc", [sE, sn, p.st("kspsuc2", [], "( ( E e. KEx /\\ n e. _om ) -> ( E KSp suc n ) = %s )" % A_)], "( E KSp suc n ) = %s" % A_)
    s1 = c.st("eqeltrd", [ss, aK], "( E KSp suc n ) e. KEx")
    ag = c.st("syl2anc", [c.st("elexd", [sE], "E e. _V"), sn, p.st("kagval", [], "( ( E e. _V /\\ n e. _om ) -> ( E KAg n ) = %s )" % B_)], "( E KAg n ) = %s" % B_)
    agK = c.st("eqeltrd", [ag, bK], "( E KAg n ) e. KEx")

    def pa(c2):
        ch = [c.H, c2.H]
        aS = c2.get("a e. suc n")
        or_ = c2.st("syl", [aS, p.st("elsuci", [], "( a e. suc n -> ( a e. n \\/ a = n ) )")], "( a e. n \\/ a = n )")
        c3 = Ctx(p, (c2.t, "a e. n"))
        l3 = rsp_at(p, c3, "o", "a", "n", lambda o: "( E KAg %s ) e. KEx" % o, up(p, agn, "A. o e. n ( E KAg o ) e. KEx", ch + [c3.H]), c3.get("a e. n"))
        c4 = Ctx(p, (c2.t, "a = n"))
        l4 = c4.st("eqeltrd", [c4.st("oveq2d", [c4.get("a = n")], "( E KAg a ) = ( E KAg n )"), up(p, agK, "( E KAg n ) e. KEx", ch + [c4.H])], "( E KAg a ) e. KEx")
        return c2.st("mpjaodan", [l3, l4, or_], "( E KAg a ) e. KEx")
    al = ral_intro(p, c, "o", "a", "suc n", lambda o: "( E KAg %s ) e. KEx" % o, pa)
    g = c.st("jca", [s1, al], CON("suc n"))
    s2 = p.st("ex", [g], "( ( n e. _om /\\ %s ) -> %s )" % (PH("n"), PH("suc n")))
    st = p.st("ex", [s2], "( n e. _om -> ( %s -> %s ) )" % (PH("n"), PH("suc n")))
    fin = p.st("finds", f + [base, st], "( N e. _om -> %s )" % PH("N"))
    cf = Ctx(p, ("E e. KEx", "N e. _om", SPm("N")))
    cf.st("mpd", [cf.st("jca", [cf.get("E e. KEx"), cf.get(SPm("N"))], "( E e. KEx /\\ %s )" % SPm("N")), cf.st("syl", [cf.get("N e. _om"), fin], PH("N"))], CON("N"))
    p.done()


# ------------------------------------------------------------------ helpers with general level valuations
def xtshr_g(p, c, E, El, N, Nl, kps, R, Rl, X, Xl, s, sl, t, tl):
    concl = "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (X, D2, X, N, R)
    H1 = "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (s, D1, R, D2, t, D3, E, N, KPS(E, N))
    k = p.st("kxtshr", [], "( ( %s /\\ %s e. %s ) -> %s )" % (H1, X, XTl(E, N, R, s, t), concl))
    a = c.st("jca", [c.st("3jca", [sl, Rl, tl], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (s, D1, R, D2, t, D3)), c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N)))], H1)
    return c.st("syl2anc", [a, Xl, k], concl)


def sh_at(p, c, X, N, R, shl, v, vl):
    """( H -> ( X ` ( N +o v ) ) = ( R ` v ) ) from the kxtshr conjunction"""
    al = c.st("simprd", [shl], "A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v )" % (X, N, R))
    return rsp_at(p, c, "v", v, "_om", lambda x: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (X, N, x, R, x), al, vl)


def ral2_inst(p, c, lem, N, Nl, ctx, ctxl, A1, A2, body, a, al, b, bl, hyps=()):
    """lem: ( N e. _om -> ( ctx -> A. e e. A1 A. r e. A2 body(e,r) ) ); returns ( H -> body(a,b) )"""
    k = p.st(lem, list(hyps), "( %s e. _om -> ( %s -> A. e e. %s A. r e. %s %s ) )" % (N, ctx, A1, A2, body("e", "r")))
    k1 = c.st("sylc", [Nl, ctxl, k], "A. e e. %s A. r e. %s %s" % (A1, A2, body("e", "r")))
    return c.st("sylc", [c.st("jca", [al, bl], "( %s e. %s /\\ %s e. %s )" % (a, A1, b, A2)), k1,
                         p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (a, body("e", "r"), body(a, "r"))), p.st("!cong", [], "( r = %s -> ( %s <-> %s ) )" % (b, body(a, "r"), body(a, b)))],
                              "( ( %s e. %s /\\ %s e. %s ) -> ( A. e e. %s A. r e. %s %s -> %s ) )" % (a, A1, b, A2, A1, A2, body("e", "r"), body(a, b)))], body(a, b))


def nnacl_l(p, c, A, Al, B, Bl):
    return c.st("syl2anc", [Al, Bl, p.st("nnacl", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) e. _om )" % (A, B, A, B))], "( %s +o %s ) e. _om" % (A, B))


def elnn_l(p, c, a, al, N, Nl):
    return c.st("syl2anc", [al, Nl, p.st("elnn", [], "( ( %s e. %s /\\ %s e. _om ) -> %s e. _om )" % (a, N, N, a))], "%s e. _om" % a)


# ------------------------------------------------------------------ kvrmin
J = "J"
uD = dpr("D")["u"]
PRP = "( ( KEv ` %s ) ` %s ) = (/)" % (uD, SGp)
fJ, CJ, KJ, BJ, CpJ, LJ, CODJ, RSJ, CTJ, HDJ, LBJ = Fs(J), Cs(J), Ks(J), Bs(J), Cp(J), Lj(J), CODs(J), RSs(J), CTs(J), HDs(J), LB(J)
BCP = BD(CJ, Pp)
NJ = "( %s +o %s )" % (Pp, fJ)
PZ = PARt("Z", Qq)
_FB = FSbody("D", SGp, "T", "Z")
_BODY = _FB[len("LamL o e. %s " % Mm):]
GJZ = "( h e. %s |-> if ( A. i e. %s ( ( KI ` ( %s KAg i ) ) ` <. %s , <. h , T >. >. ) = ( Z ` i ) , 1o , (/) ) )" % (D2, Qq, BJ, SGp)
assert trep(_BODY, "o", J) == CUl(BCP, fJ, GJZ, PZ, SGp, "T")
COND = lambda h: "A. i e. %s ( ( KI ` ( %s KAg i ) ) ` <. %s , <. %s , T >. >. ) = ( Z ` i )" % (Qq, BJ, SGp, h)
FCs = FCfun("D", J, SGp)
CVJ = "if ( %s , (/) , <. J , X >. )" % PRP
AGR = "A. o e. Y ( T ` o ) = ( U ` o )"
NMF = "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (fJ, DM(BCP, "k"))
NMI = "A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o" % (Qq, BJ)
PV = PARt("V", "suc J")
KVRMIN_H = ((("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
             ("D e. _V", ("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. _om" % Mm), "J e. %s" % Mm)),
            (GCo(J), "( U ` %s ) = %s" % (KJ, VC("D", J, "U")), ("Y e. ~P _om", AGR, (NMF, NMI))),
            (("Z e. %s" % D2, "%s e. %s" % (PZ, XTl(CJ, Pp, R0, SGp, "U"))), ("V e. %s" % D2, "%s = %s" % (PV, PZ), "( V ` J ) = O"),
             ("G e. %s" % KIl(MNk(J), "V", "S", "U"), "X e. %s" % CUl(BCP, fJ, GJZ, PZ, SGp, "T"))))
assert OUT("( %s ` J )" % CSs, Pp, fJ, "suc ( %s +o J )" % fJ) == CTJ


def gen_kvrmin():
    p = P("kvrmin", "The value of the minor premise of constructor ` J ` applied to the fields of a constructor value lies in the motive at the indices and that constructor value.")
    c = Ctx(p, KVRMIN_H)
    g = c.get
    sS, sT, sU, sD, sP, sQ, sM, jM = [g(x) for x in ("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3, "D e. _V", "%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. _om" % Mm, "J e. %s" % Mm)]
    gcj, uK, sY, agr, nmf, nmi = g(GCo(J)), g("( U ` %s ) = %s" % (KJ, VC("D", J, "U"))), g("Y e. ~P _om"), g(AGR), g(NMF), g(NMI)
    sZ, pzX, sV, pvz, vJ, sG, sX = [g(x) for x in ("Z e. %s" % D2, "%s e. %s" % (PZ, XTl(CJ, Pp, R0, SGp, "U")), "V e. %s" % D2, "%s = %s" % (PV, PZ), "( V ` J ) = O",
                                                 "G e. %s" % KIl(MNk(J), "V", "S", "U"), "X e. %s" % CUl(BCP, fJ, GJZ, PZ, SGp, "T"))]
    g1 = c.st("simpld", [gcj], "( %s e. KEx /\\ %s e. _om )" % (CJ, fJ))
    g2 = c.st("simprd", [gcj], "( %s e. _om /\\ %s /\\ %s )" % (KJ, KPS(CJ, NJ), "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Qq, BJ)))
    sC, sF = c.st("simpld", [g1], "%s e. KEx" % CJ), c.st("simprd", [g1], "%s e. _om" % fJ)
    kpC, spB = c.st("simp2d", [g2], KPS(CJ, NJ)), c.st("simp3d", [g2], "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Qq, BJ))
    jo = elnn_l(p, c, "J", jM, Mm, sM)
    sj = c.st("syl", [jo, p.st("peano2", [], "( J e. _om -> suc J e. _om )")], "suc J e. _om")
    nj = nnacl_l(p, c, Pp, sP, fJ, sF)
    fjJ = nnacl_l(p, c, fJ, sF, "J", jo)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, UL))], "%s e. %s" % (USp, UL))
    ej, en, uv = sg_eqs(p)
    sgd = sgp_d1(p, c, sS)
    kpCP = c.st("mpd", [kpC, c.st("syl", [c.st("syl2anc", [sP, sF, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, fJ, Pp, NJ))], "%s C_ %s" % (Pp, NJ)),
                                          p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (Pp, NJ, KPS(CJ, NJ), KPS(CJ, Pp)))], "( %s -> %s )" % (KPS(CJ, NJ), KPS(CJ, Pp)))], KPS(CJ, Pp))
    bcpK = c.st("syl3anc", [sC, sP, kpCP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, Pp, KPS(CJ, Pp), BCP))], "%s e. KEx" % BCP)
    kpb = c.st("syl2anc", [c.st("jca", [sC, kpC], "( %s e. KEx /\\ %s )" % (CJ, KPS(CJ, NJ))), c.st("jca", [sP, sF], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ)),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (CJ, KPS(CJ, NJ), Pp, fJ, KPS(BCP, fJ)))], KPS(BCP, fJ))
    bjK = c.st("syl3anc", [sC, nj, kpC, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (CJ, NJ, KPS(CJ, NJ), BJ))], "%s e. KEx" % BJ)
    km = kmn_at(p, c, J, jo, gcj)
    O1 = "( %s e. KEx /\\ %s /\\ ( %s e. KEx /\\ %s e. KEx ) )" % (LJ, KPS(LJ, fJ), MNk(J), CODJ)
    IT2 = lambda o: "( ( 1st ` ( %s KSp %s ) ) = 3o /\\ ( %s KAg %s ) = %s )" % (BD(LJ, fJ), o, BD(LJ, fJ), o, LIFT(INSL("( %s KAg %s )" % (BJ, o), USp), "suc J", fJ))
    O2 = "( %s = %s /\\ A. o e. %s %s )" % (BD(LJ, fJ), LBJ, Qq, IT2("o"))
    o1 = c.st("simp1d", [km], O1)
    lK, kpL, coK = c.st("simp1d", [o1], "%s e. KEx" % LJ), c.st("simp2d", [o1], KPS(LJ, fJ)), c.st("simprd", [c.st("simp3d", [o1], "( %s e. KEx /\\ %s e. KEx )" % (MNk(J), CODJ))], "%s e. KEx" % CODJ)
    sp2 = c.st("simprd", [c.st("simp2d", [km], O2)], "A. o e. %s %s" % (Qq, IT2("o")))
    pzD = c.st("syl2anc", [sZ, sQ, p.st("kshncl", [], "( ( Z e. %s /\\ %s e. _om ) -> %s e. %s )" % (D2, Qq, PZ, D2))], "%s e. %s" % (PZ, D2))
    # GJZ e. FD , values in 1o
    GB = lambda h: "if ( %s , 1o , (/) )" % COND(h)
    ch_ = Ctx(p, (c.t, "g e. %s" % D2))
    GJg = "( g e. %s |-> %s )" % (D2, GB("g"))
    gjd0 = fd_of(p, c, GJg, "g", GB("g"), ch_.st("a1i", [p.st("ifcli", [lw1o(p), p.st("lw0", [], "(/) e. LW")], "%s e. LW" % GB("g"))], "%s e. LW" % GB("g")))
    gjq = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( g = h -> %s = %s )" % (GB("g"), GB("h")))], "%s = %s" % (GJg, GJZ))], "%s = %s" % (GJg, GJZ))
    gjd = c.st("eqeltrrd", [gjq, gjd0], "%s e. %s" % (GJZ, FD))

    def g1o(c2):
        aD = c2.get("a e. %s" % D2)
        f = fvmpt_at(p, c2, "h", GJZ, GB, "a", aD, p.st("ifex", [p.st("1oex", [], "1o e. _V"), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % GB("a")), dom=D2)
        pw = c2.st("a1i", [p.st("ifcli", [p.st("pwid", [p.st("1oex", [], "1o e. _V")], "1o e. ~P 1o"), p.st("0elpw", [], "(/) e. ~P 1o")], "%s e. ~P 1o" % GB("a"))], "%s e. ~P 1o" % GB("a"))
        return c2.st("syl", [c2.st("eqeltrd", [f, pw], "( %s ` a ) e. ~P 1o" % GJZ), p.st("elpwi", [], "( ( %s ` a ) e. ~P 1o -> ( %s ` a ) C_ 1o )" % (GJZ, GJZ))], "( %s ` a ) C_ 1o" % GJZ)
    gsub = ral_intro(p, c, "q", "a", D2, lambda q: "( %s ` %s ) C_ 1o" % (GJZ, q), g1o)
    # kcuinv
    CIb = lambda e, r: "( %s -> A. z e. %s E. q e. %s ( z = ( q KTu %s ) /\\ (/) e. ( %s ` q ) ) )" % (KPS(e, fJ), CUl(e, fJ, GJZ, r, SGp, "T"), XTl(e, fJ, r, SGp, "T"), fJ, GJZ)
    CIc = "( ( %s e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o ) )" % (SGp, D1, D3, GJZ, FD, D2, GJZ)
    ci = ral2_inst(p, c, "kcuinv", fJ, sF, CIc, c.st("jca", [c.st("jca", [sgd, sT], "( %s e. %s /\\ T e. %s )" % (SGp, D1, D3)), c.st("jca", [gjd, gsub], "( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o )" % (GJZ, FD, D2, GJZ))], CIc),
                   "KEx", D2, CIb, BCP, bcpK, PZ, pzD)
    ci2 = c.st("mpd", [kpb, ci], "A. z e. %s E. q e. %s ( z = ( q KTu %s ) /\\ (/) e. ( %s ` q ) )" % (CUl(BCP, fJ, GJZ, PZ, SGp, "T"), XTl(BCP, fJ, PZ, SGp, "T"), fJ, GJZ))
    EXq = lambda z, q: "E. %s e. %s ( %s = ( %s KTu %s ) /\\ (/) e. ( %s ` %s ) )" % (q, XTl(BCP, fJ, PZ, SGp, "T"), z, q, fJ, GJZ, q)
    ci3 = rsp_at(p, c, "z", "X", CUl(BCP, fJ, GJZ, PZ, SGp, "T"), lambda z: EXq(z, "q"), ci2, sX)
    ci4 = c.st("sylib", [ci3, p.st("cbvrexvw", [p.st("!cong", [], "( q = l -> ( ( X = ( q KTu %s ) /\\ (/) e. ( %s ` q ) ) <-> ( X = ( l KTu %s ) /\\ (/) e. ( %s ` l ) ) ) )" % (fJ, GJZ, fJ, GJZ))],
                                                "( %s <-> %s )" % (EXq("X", "q"), EXq("X", "l")))], EXq("X", "l"))
    GOAL = "%s e. ( %s \" { %s } )" % (AT("G", fJ, "X"), AW("O", Qq, "Z"), CVJ)
    c3a = Ctx(p, (c.t, "l e. %s" % XTl(BCP, fJ, PZ, SGp, "T")))
    c3 = Ctx(p, (c3a.t, ("X = ( l KTu %s )" % fJ, "(/) e. ( %s ` l )" % GJZ)))
    ch3 = [c.H, c3a.H, c3.H]
    L3 = lambda lab, st: up(p, lab, st, ch3)
    lX = up(p, c3a.get("l e. %s" % XTl(BCP, fJ, PZ, SGp, "T")), "l e. %s" % XTl(BCP, fJ, PZ, SGp, "T"), [c3a.H, c3.H])
    xe, e0 = c3.get("X = ( l KTu %s )" % fJ), c3.get("(/) e. ( %s ` l )" % GJZ)
    lsh = xtshr_g(p, c3, BCP, L3(bcpK, "%s e. KEx" % BCP), fJ, L3(sF, "%s e. _om" % fJ), L3(kpb, KPS(BCP, fJ)), PZ, L3(pzD, "%s e. %s" % (PZ, D2)), "l", lX, SGp, L3(sgd, "%s e. %s" % (SGp, D1)), "T", c3.get("T e. %s" % D3))
    lD = c3.st("simpld", [lsh], "l e. %s" % D2)
    # the index condition at l
    gl = fvmpt_at(p, c3, "h", GJZ, GB, "l", lD, p.st("ifex", [p.st("1oex", [], "1o e. _V"), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % GB("l")), dom=D2)
    e0b = c3.st("eleqtrd", [e0, gl], "(/) e. %s" % GB("l"))
    c4 = Ctx(p, (c3.t, "-. %s" % COND("l")))
    e4 = c4.st("eleqtrd", [up(p, e0b, "(/) e. %s" % GB("l"), [c3.H, c4.H]), c4.st("iffalsed", [c4.get("-. %s" % COND("l"))], "%s = (/)" % GB("l"))], "(/) e. (/)")
    n4 = c4.st("a1i", [p.st("noel", [], "-. (/) e. (/)")], "-. (/) e. (/)")
    cnd = c3.st("notnotrd", [p.st("pm2.65da", [e4, n4], "( %s -> -. -. %s )" % (c3.H, COND("l")))], COND("l"))
    # l at U, and through the instantiated parameters
    NMH = "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) )" % (SGp, D1, PZ, D2, D3, D3, BCP, fJ, KPS(BCP, fJ), AGR, NMF)
    nmh = c3.st("jca", [c3.st("jca", [c3.st("jca", [L3(sgd, "%s e. %s" % (SGp, D1)), L3(pzD, "%s e. %s" % (PZ, D2))], "( %s e. %s /\\ %s e. %s )" % (SGp, D1, PZ, D2)), c3.st("jca", [c3.get("T e. %s" % D3), c3.get("U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3))],
                                      "( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (SGp, D1, PZ, D2, D3, D3)),
                        c3.st("jca", [c3.st("3jca", [L3(bcpK, "%s e. KEx" % BCP), L3(sF, "%s e. _om" % fJ), L3(kpb, KPS(BCP, fJ))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BCP, fJ, KPS(BCP, fJ))),
                                      c3.st("3jca", [c3.get("Y e. ~P _om"), c3.get(AGR), c3.get(NMF)], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMF))], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (BCP, fJ, KPS(BCP, fJ), AGR, NMF))], NMH)
    xnm = c3.st("syl", [nmh, p.st("kxtnm", [], "( %s -> %s = %s )" % (NMH, XTl(BCP, fJ, PZ, SGp, "T"), XTl(BCP, fJ, PZ, SGp, "U")))], "%s = %s" % (XTl(BCP, fJ, PZ, SGp, "T"), XTl(BCP, fJ, PZ, SGp, "U")))
    lU = c3.st("eleqtrd", [lX, xnm], "l e. %s" % XTl(BCP, fJ, PZ, SGp, "U"))
    KDI = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (CpJ, KPS(CpJ, Pp), Pp, DM(CpJ, "k"), INSL(DM(CJ, "k"), USp), BD(CpJ, Pp), INSL(BCP, USp))
    kdi = c3.st("syl2anc", [c3.st("3jca", [L3(sC, "%s e. KEx" % CJ), c3.get("%s e. _om" % Pp), L3(kpCP, KPS(CJ, Pp))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (CJ, Pp, KPS(CJ, Pp))), L3(us, "%s e. %s" % (USp, UL)),
                            p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (CJ, Pp, KPS(CJ, Pp), USp, UL, KDI))], KDI)
    bcp2 = c3.st("simprd", [c3.st("simp3d", [kdi], "( A. k e. %s %s = %s /\\ %s = %s )" % (Pp, DM(CpJ, "k"), INSL(DM(CJ, "k"), USp), BD(CpJ, Pp), INSL(BCP, USp)))], "%s = %s" % (BD(CpJ, Pp), INSL(BCP, USp)))
    KDB = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (INSL(BCP, USp), KPS(INSL(BCP, USp), fJ), fJ, DM(INSL(BCP, USp), "k"), INSL(DM(BCP, "k"), USp), BD(INSL(BCP, USp), fJ), INSL(BD(BCP, fJ), USp))
    kdb = c3.st("syl2anc", [c3.st("3jca", [L3(bcpK, "%s e. KEx" % BCP), L3(sF, "%s e. _om" % fJ), L3(kpb, KPS(BCP, fJ))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BCP, fJ, KPS(BCP, fJ))), L3(us, "%s e. %s" % (USp, UL)),
                            p.st("kdminsl", [], "( ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s ) -> %s )" % (BCP, fJ, KPS(BCP, fJ), USp, UL, KDB))], KDB)
    ibK, kpib = c3.st("simp1d", [kdb], "%s e. KEx" % INSL(BCP, USp)), c3.st("simp2d", [kdb], KPS(INSL(BCP, USp), fJ))
    BCq = BD(CpJ, Pp)
    bcqK = c3.st("eqeltrd", [bcp2, ibK], "%s e. KEx" % BCq)
    kpbq, _ = rw(p, c3, kpib, KPS(INSL(BCP, USp), fJ), c3.st("eqcomd", [bcp2], "%s = %s" % (INSL(BCP, USp), BCq)), INSL(BCP, USp), BCq)
    INH = "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s )" % (D1, PZ, D2, D3, BCP, fJ, KPS(BCP, fJ), USp, UL)
    SGjU = "( j e. _om |-> ( ( KEv ` ( %s ` j ) ) ` S ) )" % USp
    xin = c3.st("syl", [c3.st("3jca", [c3.st("3jca", [c3.get("S e. %s" % D1), L3(pzD, "%s e. %s" % (PZ, D2)), c3.get("U e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, PZ, D2, D3)),
                                       c3.st("3jca", [L3(bcpK, "%s e. KEx" % BCP), L3(sF, "%s e. _om" % fJ), L3(kpb, KPS(BCP, fJ))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BCP, fJ, KPS(BCP, fJ))), L3(us, "%s e. %s" % (USp, UL))], INH),
                        p.st("kxtinsl", [], "( %s -> %s = %s )" % (INH, XTl(INSL(BCP, USp), fJ, PZ, "S", "U"), XTl(BCP, fJ, PZ, SGjU, "U")))], "%s = %s" % (XTl(INSL(BCP, USp), fJ, PZ, "S", "U"), XTl(BCP, fJ, PZ, SGjU, "U")))
    xin2 = c3.st("eqtrd", [xin, c3.st("a1i", [p.st("ax-mp", [ej, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SGj, SGp, XTl(BCP, fJ, PZ, SGj, "U"), XTl(BCP, fJ, PZ, SGp, "U")))], "%s = %s" % (XTl(BCP, fJ, PZ, SGj, "U"), XTl(BCP, fJ, PZ, SGp, "U")))],
                                      "%s = %s" % (XTl(BCP, fJ, PZ, SGj, "U"), XTl(BCP, fJ, PZ, SGp, "U")))], "%s = %s" % (XTl(INSL(BCP, USp), fJ, PZ, "S", "U"), XTl(BCP, fJ, PZ, SGp, "U")))
    xin3 = c3.st("eqtrd", [c3.st("syl", [bcp2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (BCq, INSL(BCP, USp), XTl(BCq, fJ, PZ, "S", "U"), XTl(INSL(BCP, USp), fJ, PZ, "S", "U")))], "%s = %s" % (XTl(BCq, fJ, PZ, "S", "U"), XTl(INSL(BCP, USp), fJ, PZ, "S", "U"))), xin2],
                 "%s = %s" % (XTl(BCq, fJ, PZ, "S", "U"), XTl(BCP, fJ, PZ, SGp, "U")))
    lq = c3.st("eleqtrrd", [lU, xin3], "l e. %s" % XTl(BCq, fJ, PZ, "S", "U"))
    lq2 = c3.st("eleqtrrd", [lq, c3.st("syl", [c3.get("%s = %s" % (PV, PZ)), p.st("!cong", [], "( %s = %s -> %s = %s )" % (PV, PZ, XTl(BCq, fJ, PV, "S", "U"), XTl(BCq, fJ, PZ, "S", "U")))], "%s = %s" % (XTl(BCq, fJ, PV, "S", "U"), XTl(BCq, fJ, PZ, "S", "U")))],
                 "l e. %s" % XTl(BCq, fJ, PV, "S", "U"))
    MAPp = lambda q: "( v e. _om |-> ( %s ` if ( v e. %s , v , ( suc J +o v ) ) ) )" % (q, fJ)
    LBH = "( ( ( ( S e. %s /\\ V e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc J e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ l e. %s )" % (D1, D2, D3, BCq, fJ, KPS(BCq, fJ), XTl(BCq, fJ, PV, "S", "U"))
    EXp = lambda q: "E. %s e. %s %s = l" % (q, XTl(LJ, fJ, "V", "S", "U"), MAPp(q))
    assert LJ == LIFT(BCq, "suc J", "(/)")
    lb = c3.st("syl", [c3.st("jca", [c3.st("jca", [c3.st("3jca", [c3.st("3jca", [c3.get("S e. %s" % D1), c3.get("V e. %s" % D2), c3.get("U e. %s" % D3)], "( S e. %s /\\ V e. %s /\\ U e. %s )" % (D1, D2, D3)), bcqK, L3(sj, "suc J e. _om")],
                                                                "( ( S e. %s /\\ V e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc J e. _om )" % (D1, D2, D3, BCq)),
                                                       c3.st("jca", [L3(sF, "%s e. _om" % fJ), kpbq], "( %s e. _om /\\ %s )" % (fJ, KPS(BCq, fJ)))],
                                              "( ( ( S e. %s /\\ V e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc J e. _om ) /\\ ( %s e. _om /\\ %s ) )" % (D1, D2, D3, BCq, fJ, KPS(BCq, fJ))), lq2], LBH),
                       p.st("kxtliftb", [], "( %s -> %s )" % (LBH, EXp("q")))], EXp("q"))
    lb2 = c3.st("sylib", [lb, p.st("cbvrexvw", [p.st("!cong", [], "( q = p -> ( %s = l <-> %s = l ) )" % (MAPp("q"), MAPp("p")))], "( %s <-> %s )" % (EXp("q"), EXp("p")))], EXp("p"))
    c5 = Ctx(p, (c3.t, "p e. %s" % XTl(LJ, fJ, "V", "S", "U")))
    c6 = Ctx(p, (c5.t, "%s = l" % MAPp("p")))
    ch6 = [c3.H, c5.H, c6.H]
    L6 = lambda lab, st: up(p, lab, st, ch6)
    L6c = lambda lab, st: up(p, lab, st, [c.H] + ch3[1:] + ch6[1:])
    pX = up(p, c5.get("p e. %s" % XTl(LJ, fJ, "V", "S", "U")), "p e. %s" % XTl(LJ, fJ, "V", "S", "U"), [c5.H, c6.H])
    mp = c6.get("%s = l" % MAPp("p"))
    psh = xtshr_g(p, c6, LJ, L6c(lK, "%s e. KEx" % LJ), fJ, L6c(sF, "%s e. _om" % fJ), L6c(kpL, KPS(LJ, fJ)), "V", c6.get("V e. %s" % D2), "p", pX, "S", c6.get("S e. %s" % D1), "U", c6.get("U e. %s" % D3))
    pD = c6.st("simpld", [psh], "p e. %s" % D2)
    jo6, sF6, sQ6 = L6c(jo, "J e. _om"), L6c(sF, "%s e. _om" % fJ), c6.get("%s e. _om" % Qq)
    # (i) the minor applied to p
    coL = c6.st("sselid", [p.st("kexss", [], "KEx C_ LW"), L6c(coK, "%s e. KEx" % CODJ)], "%s e. LW" % CODJ)
    RCb = lambda e, r: "( %s -> A. q e. %s A. z e. %s %s e. %s )" % (KPS(e, fJ), XTl(e, fJ, r, "S", "U"), KIl(RC(e, fJ, CODJ), r, "S", "U"), AW("z", fJ, "q"), KIl(CODJ, "q", "S", "U"))
    RCc = "( ( S e. %s /\\ U e. %s ) /\\ %s e. LW )" % (D1, D3, CODJ)
    rc1 = ral2_inst(p, c6, "krcapp", fJ, sF6, RCc, c6.st("jca", [c6.st("jca", [c6.get("S e. %s" % D1), c6.get("U e. %s" % D3)], "( S e. %s /\\ U e. %s )" % (D1, D3)), coL], RCc), "KEx", D2, RCb, LJ, L6c(lK, "%s e. KEx" % LJ), "V", c6.get("V e. %s" % D2))
    rc2 = c6.st("mpd", [L6c(kpL, KPS(LJ, fJ)), rc1], "A. q e. %s A. z e. %s %s e. %s" % (XTl(LJ, fJ, "V", "S", "U"), KIl(RC(LJ, fJ, CODJ), "V", "S", "U"), AW("z", fJ, "q"), KIl(CODJ, "q", "S", "U")))
    rc3 = rsp_at(p, c6, "q", "p", XTl(LJ, fJ, "V", "S", "U"), lambda q: "A. z e. %s %s e. %s" % (KIl(RC(LJ, fJ, CODJ), "V", "S", "U"), AW("z", fJ, q), KIl(CODJ, q, "S", "U")), rc2, pX)
    am = rsp_at(p, c6, "z", "G", KIl(RC(LJ, fJ, CODJ), "V", "S", "U"), lambda z: "%s e. %s" % (AW(z, fJ, "p"), KIl(CODJ, "p", "S", "U")), rc3, c6.get("G e. %s" % KIl(MNk(J), "V", "S", "U")))
    # (ii)-(iii) the codomain's value
    WP = W("S", "p", "U")
    SPU = "( S e. %s /\\ p e. %s /\\ U e. %s )" % (D1, D2, D3)
    spu = c6.st("3jca", [c6.get("S e. %s" % D1), pD, c6.get("U e. %s" % D3)], SPU)
    v1 = c6.st("syl", [spu, p.st("kiat", [p.st("fvex", [], "%s e. _V" % RSJ), p.st("fvex", [], "%s e. _V" % CTJ)], "( %s -> %s = ( %s \" { %s } ) )" % (SPU, KI(CODJ, WP), KI(RSJ, WP), KI(CTJ, WP)))],
               "%s = ( %s \" { %s } )" % (KI(CODJ, WP), KI(RSJ, WP), KI(CTJ, WP)))
    BDL = BD(LJ, fJ)
    blK = c6.st("syl3anc", [L6c(lK, "%s e. KEx" % LJ), sF6, L6c(kpL, KPS(LJ, fJ)), p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (LJ, fJ, KPS(LJ, fJ), BDL))], "%s e. KEx" % BDL)
    spL = ral_intro(p, c6, "o", "a", Qq, lambda o: "( 1st ` ( %s KSp %s ) ) = 3o" % (BDL, o),
                    lambda c7: c7.st("simpld", [rsp_at(p, c7, "o", "a", Qq, IT2, up(p, sp2, "A. o e. %s %s" % (Qq, IT2("o")), [c.H] + ch3[1:] + ch6[1:] + [c7.H]), c7.get("a e. %s" % Qq))], "( 1st ` ( %s KSp a ) ) = 3o" % BDL))
    hK = c6.st("syl", [L6c(fjJ, "( %s +o J ) e. _om" % fJ), p.st("kexbv", [], "( ( %s +o J ) e. _om -> %s e. KEx )" % (fJ, HDJ))], "%s e. KEx" % HDJ)
    AU = ARGS3(BDL, "p", "U")
    KRS = "( %s e. KEx /\\ %s = %s )" % (RSJ, KI(RSJ, WP), AW(KI(HDJ, WP), Qq, AU))
    RSH = "( ( %s /\\ %s e. KEx ) /\\ ( %s e. KEx /\\ %s e. _om /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o ) )" % (SPU, HDJ, BDL, Qq, Qq, BDL)
    krs = c6.st("syl", [c6.st("jca", [c6.st("jca", [spu, hK], "( %s /\\ %s e. KEx )" % (SPU, HDJ)), c6.st("3jca", [blK, sQ6, spL], "( %s e. KEx /\\ %s e. _om /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o )" % (BDL, Qq, Qq, BDL))], RSH),
                        p.st("kirs", [], "( %s -> %s )" % (RSH, KRS))], KRS)
    v2 = c6.st("simprd", [krs], "%s = %s" % (KI(RSJ, WP), AW(KI(HDJ, WP), Qq, AU)))
    # (iv) the head is the motive
    h1 = c6.st("syl", [spu, p.st("kibt", [p.st("ovex", [], "( %s +o J ) e. _V" % fJ)], "( %s -> %s = ( p ` ( %s +o J ) ) )" % (SPU, KI(HDJ, WP), fJ))], "%s = ( p ` ( %s +o J ) )" % (KI(HDJ, WP), fJ))
    h2 = sh_at(p, c6, "p", fJ, "V", psh, "J", jo6)
    hv = c6.st("eqtrd", [c6.st("eqtrd", [h1, h2], "%s = ( V ` J )" % KI(HDJ, WP)), c6.get("( V ` J ) = O")], "%s = O" % KI(HDJ, WP))
    # (v) the index arguments
    SPEX = "( ( %s KSp %s ) e. KEx /\\ A. o e. %s ( %s KAg o ) e. KEx )" % (BJ, Qq, Qq, BJ)
    spx = c6.st("syl3anc", [L6c(bjK, "%s e. KEx" % BJ), sQ6, L6c(spB, "A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o" % (Qq, BJ)),
                            p.st("kspex", [], "( ( %s e. KEx /\\ %s e. _om /\\ A. o e. %s ( 1st ` ( %s KSp o ) ) = 3o ) -> %s )" % (BJ, Qq, Qq, BJ, SPEX))], SPEX)
    agK = c6.st("simprd", [spx], "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, BJ))
    SGAa = lambda a: "( %s KAg %s )" % (BJ, a)
    ITw = lambda w: "if ( ( %s KAg %s ) e. KEx , %s , (/) )" % (BDL, w, KIl("( %s KAg %s )" % (BDL, w), "p", "S", "U"))

    def ia(c7):
        ch7 = [c.H] + ch3[1:] + ch6[1:] + [c7.H]
        L7 = lambda lab, st: up(p, lab, st, ch7)
        aQ = c7.get("a e. %s" % Qq)
        ao = elnn_l(p, c7, "a", aQ, Qq, c7.get("%s e. _om" % Qq))
        it = rsp_at(p, c7, "o", "a", Qq, IT2, L7(sp2, "A. o e. %s %s" % (Qq, IT2("o"))), aQ)
        itq = c7.st("simprd", [it], "( %s KAg a ) = %s" % (BDL, LIFT(INSL(SGAa("a"), USp), "suc J", fJ)))
        ak = rsp_at(p, c7, "o", "a", Qq, lambda o: "( %s KAg %s ) e. KEx" % (BJ, o), up(p, agK, "A. o e. %s ( %s KAg o ) e. KEx" % (Qq, BJ), [c6.H, c7.H]), aQ)
        ik = c7.st("syl2anc", [ak, L7(us, "%s e. %s" % (USp, UL)), p.st("kinslex", [], "( ( %s e. KEx /\\ %s e. %s ) -> %s e. KEx )" % (SGAa("a"), USp, UL, INSL(SGAa("a"), USp)))], "%s e. KEx" % INSL(SGAa("a"), USp))
        lk = c7.st("syl3anc", [ik, L7(sj, "suc J e. _om"), L7(sF, "%s e. _om" % fJ), p.st("kliftex", [], "( ( %s e. KEx /\\ suc J e. _om /\\ %s e. _om ) -> %s e. KEx )" % (INSL(SGAa("a"), USp), fJ, LIFT(INSL(SGAa("a"), USp), "suc J", fJ)))],
                   "%s e. KEx" % LIFT(INSL(SGAa("a"), USp), "suc J", fJ))
        bk = c7.st("eqeltrd", [itq, lk], "( %s KAg a ) e. KEx" % BDL)
        f1 = fvmpt_at(p, c7, "w", AU, ITw, "a", ao, p.st("ifex", [p.st("fvex", [], "%s e. _V" % KIl("( %s KAg a )" % BDL, "p", "S", "U")), p.st("0ex", [], "(/) e. _V")], "%s e. _V" % ITw("a")))
        f2 = c7.st("eqtrd", [f1, c7.st("iftrued", [bk], "%s = %s" % (ITw("a"), KIl("( %s KAg a )" % BDL, "p", "S", "U")))], "( %s ` a ) = %s" % (AU, KIl("( %s KAg a )" % BDL, "p", "S", "U")))
        f3 = c7.st("fveq1d", [c7.st("fveq2d", [itq], "( KI ` ( %s KAg a ) ) = ( KI ` %s )" % (BDL, LIFT(INSL(SGAa("a"), USp), "suc J", fJ)))],
                   "%s = %s" % (KIl("( %s KAg a )" % BDL, "p", "S", "U"), KIl(LIFT(INSL(SGAa("a"), USp), "suc J", fJ), "p", "S", "U")))
        SPU7 = up(p, spu, SPU, [c6.H, c7.H])
        f4 = c7.st("syl3anc", [ik, c7.st("jca", [L7(sj, "suc J e. _om"), L7(sF, "%s e. _om" % fJ)], "( suc J e. _om /\\ %s e. _om )" % fJ), SPU7,
                               p.st("kilift", [], "( ( %s e. KEx /\\ ( suc J e. _om /\\ %s e. _om ) /\\ %s ) -> %s = %s )" % (INSL(SGAa("a"), USp), fJ, SPU, KIl(LIFT(INSL(SGAa("a"), USp), "suc J", fJ), "p", "S", "U"), KIl(INSL(SGAa("a"), USp), MAPp("p"), "S", "U")))],
                   "%s = %s" % (KIl(LIFT(INSL(SGAa("a"), USp), "suc J", fJ), "p", "S", "U"), KIl(INSL(SGAa("a"), USp), MAPp("p"), "S", "U")))
        f5 = c7.st("syl", [up(p, mp, "%s = l" % MAPp("p"), [c6.H, c7.H]), p.st("!cong", [], "( %s = l -> %s = %s )" % (MAPp("p"), KIl(INSL(SGAa("a"), USp), MAPp("p"), "S", "U"), KIl(INSL(SGAa("a"), USp), "l", "S", "U")))],
                   "%s = %s" % (KIl(INSL(SGAa("a"), USp), MAPp("p"), "S", "U"), KIl(INSL(SGAa("a"), USp), "l", "S", "U")))
        lD7 = up(p, lD, "l e. %s" % D2, [c3.H, c5.H, c6.H, c7.H])
        SLU = "( S e. %s /\\ l e. %s /\\ U e. %s )" % (D1, D2, D3)
        f6 = c7.st("syl3anc", [ak, L7(us, "%s e. %s" % (USp, UL)), c7.st("3jca", [c7.get("S e. %s" % D1), lD7, c7.get("U e. %s" % D3)], SLU),
                               p.st("kiinsl", [], "( ( %s e. KEx /\\ %s e. %s /\\ %s ) -> %s = %s )" % (SGAa("a"), USp, UL, SLU, KIl(INSL(SGAa("a"), USp), "l", "S", "U"), KIl(SGAa("a"), "l", SGj, "U")))],
                   "%s = %s" % (KIl(INSL(SGAa("a"), USp), "l", "S", "U"), KIl(SGAa("a"), "l", SGj, "U")))
        f7 = c7.st("a1i", [p.st("ax-mp", [ej, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SGj, SGp, KIl(SGAa("a"), "l", SGj, "U"), KIl(SGAa("a"), "l", SGp, "U")))], "%s = %s" % (KIl(SGAa("a"), "l", SGj, "U"), KIl(SGAa("a"), "l", SGp, "U")))],
                   "%s = %s" % (KIl(SGAa("a"), "l", SGj, "U"), KIl(SGAa("a"), "l", SGp, "U")))
        nma = rsp_at(p, c7, "o", "a", Qq, lambda o: "( ( KNm ` ( %s KAg %s ) ) ` Y ) = 1o" % (BJ, o), c7.get(NMI), aQ)
        KMH = "( ( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o ) /\\ ( %s e. %s /\\ l e. %s ) /\\ ( ( T e. %s /\\ U e. %s ) /\\ %s ) )" % (SGAa("a"), SGAa("a"), SGp, D1, D2, D3, D3, AGR)
        f8 = c7.st("syl3anc", [c7.st("3jca", [ak, c7.get("Y e. ~P _om"), nma], "( %s e. KEx /\\ Y e. ~P _om /\\ ( ( KNm ` %s ) ` Y ) = 1o )" % (SGAa("a"), SGAa("a"))),
                               c7.st("jca", [L7(sgd, "%s e. %s" % (SGp, D1)), lD7], "( %s e. %s /\\ l e. %s )" % (SGp, D1, D2)),
                               c7.st("jca", [c7.st("jca", [c7.get("T e. %s" % D3), c7.get("U e. %s" % D3)], "( T e. %s /\\ U e. %s )" % (D3, D3)), c7.get(AGR)], "( ( T e. %s /\\ U e. %s ) /\\ %s )" % (D3, D3, AGR)),
                               p.st("kinmo", [], "( %s -> %s = %s )" % (KMH, KIl(SGAa("a"), "l", SGp, "T"), KIl(SGAa("a"), "l", SGp, "U")))], "%s = %s" % (KIl(SGAa("a"), "l", SGp, "T"), KIl(SGAa("a"), "l", SGp, "U")))
        f9 = rsp_at(p, c7, "i", "a", Qq, lambda i: "( ( KI ` ( %s KAg %s ) ) ` <. %s , <. l , T >. >. ) = ( Z ` %s )" % (BJ, i, SGp, i), up(p, cnd, COND("l"), [c3.H, c5.H, c6.H, c7.H]), aQ)
        e = f2
        for nxt, rhs in ((f3, KIl(LIFT(INSL(SGAa("a"), USp), "suc J", fJ), "p", "S", "U")), (f4, KIl(INSL(SGAa("a"), USp), MAPp("p"), "S", "U")), (f5, KIl(INSL(SGAa("a"), USp), "l", "S", "U")),
                         (f6, KIl(SGAa("a"), "l", SGj, "U")), (f7, KIl(SGAa("a"), "l", SGp, "U"))):
            e = c7.st("eqtrd", [e, nxt], "( %s ` a ) = %s" % (AU, rhs))
        e = c7.st("eqtr4d", [e, f8], "( %s ` a ) = %s" % (AU, KIl(SGAa("a"), "l", SGp, "T")))
        return c7.st("eqtrd", [e, f9], "( %s ` a ) = ( Z ` a )" % AU)
    agz = ral_intro(p, c6, "o", "a", Qq, lambda o: "( %s ` %s ) = ( Z ` %s )" % (AU, o, o), ia)
    # (vi) the constructor applied to the parameters and fields
    sgdU = L6c(sgd, "%s e. %s" % (SGp, D1))
    vcb = c6.st("syl3anc", [c6.get("D e. _V"), c6.st("elexd", [c6.get("J e. %s" % Mm)], "J e. _V"), c6.st("elexd", [c6.get("U e. %s" % D3)], "U e. _V"),
                            p.st("kvcval", [], "( ( D e. _V /\\ J e. _V /\\ U e. _V ) -> %s = %s )" % (VC("D", J, "U"), VCbody("D", J, "U")))], "%s = %s" % (VC("D", J, "U"), VCbody("D", J, "U")))
    CUU = CUl(CJ, NJ, FCs, R0, SGp, "U")
    body_s = CUl(CJ, NJ, FCfun("D", J, "s"), R0, "s", "U")
    vc1 = c6.st("fveq1d", [c6.st("eqtrd", [c6.get("( U ` %s ) = %s" % (KJ, VC("D", J, "U"))), vcb], "( U ` %s ) = %s" % (KJ, VCbody("D", J, "U")))], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (KJ, SGp, VCbody("D", J, "U"), SGp))
    vc2 = fvmpt_at(p, c6, "s", VCbody("D", J, "U"), lambda s_: CUl(CJ, NJ, FCfun("D", J, s_), R0, s_, "U"), SGp, sgdU, p.st("fvex", [], "%s e. _V" % CUU), dom=D1)
    VALh = c6.st("eqtrd", [vc1, vc2], "( ( U ` %s ) ` %s ) = %s" % (KJ, SGp, CUU))
    TUz = "<. J , ( z KTu %s ) >." % fJ
    IFz = "if ( %s , (/) , %s )" % (PRP, TUz)
    cz = Ctx(p, (c6.t, "z e. %s" % D2))
    jl = c6.st("syl", [jo6, p.st("kuomlw", [], "( J e. _om -> J e. LW )")], "J e. LW")
    tl = cz.st("syl2anc", [cz.get("z e. %s" % D2), up(p, sF6, "%s e. _om" % fJ, [c6.H, cz.H]), p.st("ktulw", [], "( ( z e. %s /\\ %s e. _om ) -> ( z KTu %s ) e. LW )" % (D2, fJ, fJ))], "( z KTu %s ) e. LW" % fJ)
    opl = cz.st("syl3anc", [cz.st("a1i", [p.st("lwuniv", [], "LW e. Univ")], "LW e. Univ"), up(p, jl, "J e. LW", [c6.H, cz.H]), tl, p.st("gruop", [], "( ( LW e. Univ /\\ J e. LW /\\ ( z KTu %s ) e. LW ) -> %s e. LW )" % (fJ, TUz))], "%s e. LW" % TUz)
    ifl = cz.st("ifcld", [cz.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW"), opl], "%s e. LW" % IFz)
    assert FCs == "( z e. %s |-> %s )" % (D2, IFz)
    fcD = fd_of(p, c6, FCs, "z", IFz, ifl)
    JH = "( ( ( %s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ ( %s e. %s /\\ l e. %s ) )" % (
        SGp, D1, R0, D2, D3, CJ, KPS(CJ, Pp), Pp, fJ, PZ, XTl(CJ, Pp, R0, SGp, "U"), XTl(BCP, fJ, PZ, SGp, "U"))
    lU6 = up(p, lU, "l e. %s" % XTl(BCP, fJ, PZ, SGp, "U"), ch6)
    lj = c6.st("syl", [c6.st("jca", [c6.st("jca", [c6.st("3jca", [sgdU, L6c(r0, "%s e. %s" % (R0, D2)), c6.get("U e. %s" % D3)], "( %s e. %s /\\ %s e. %s /\\ U e. %s )" % (SGp, D1, R0, D2, D3)),
                                                  c6.st("3jca", [L6c(sC, "%s e. KEx" % CJ), L6c(kpCP, KPS(CJ, Pp)), c6.st("jca", [c6.get("%s e. _om" % Pp), sF6], "( %s e. _om /\\ %s e. _om )" % (Pp, fJ))], "( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) )" % (CJ, KPS(CJ, Pp), Pp, fJ))],
                                         "( ( %s e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (SGp, D1, R0, D2, D3, CJ, KPS(CJ, Pp), Pp, fJ)),
                                   c6.st("jca", [c6.get("%s e. %s" % (PZ, XTl(CJ, Pp, R0, SGp, "U"))), lU6], "( %s e. %s /\\ l e. %s )" % (PZ, XTl(CJ, Pp, R0, SGp, "U"), XTl(BCP, fJ, PZ, SGp, "U")))], JH),
                       p.st("kxtjoin", [], "( %s -> l e. %s )" % (JH, XTl(CJ, NJ, R0, SGp, "U")))], "l e. %s" % XTl(CJ, NJ, R0, SGp, "U"))
    lD6 = up(p, lD, "l e. %s" % D2, ch6)
    lsh6 = up(p, lsh, "( l e. %s /\\ A. v e. _om ( l ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, fJ, PZ), ch6)
    sfj = c6.st("syl", [L6c(fjJ, "( %s +o J ) e. _om" % fJ), p.st("peano2", [], "( ( %s +o J ) e. _om -> suc ( %s +o J ) e. _om )" % (fJ, fJ))], "suc ( %s +o J ) e. _om" % fJ)
    KK = "suc ( %s +o J )" % fJ

    def pf(c7):
        ch7 = [c6.H, c7.H]
        bF = c7.get("b e. %s" % fJ)
        bo = elnn_l(p, c7, "b", bF, fJ, up(p, sF6, "%s e. _om" % fJ, ch7))
        m1 = c7.st("fveq1d", [up(p, mp, "%s = l" % MAPp("p"), ch7)], "( %s ` b ) = ( l ` b )" % MAPp("p"))
        IFp = lambda v: "( p ` if ( %s e. %s , %s , ( suc J +o %s ) ) )" % (v, fJ, v, v)
        m2 = fvmpt_at(p, c7, "v", MAPp("p"), IFp, "b", bo, p.st("fvex", [], "%s e. _V" % IFp("b")))
        m3 = c7.st("fveq2d", [c7.st("iftrued", [bF], "if ( b e. %s , b , ( suc J +o b ) ) = b" % fJ)], "%s = ( p ` b )" % IFp("b"))
        return c7.st("eqtr3d", [c7.st("eqtrd", [m2, m3], "( %s ` b ) = ( p ` b )" % MAPp("p")), m1], "( p ` b ) = ( l ` b )")
    pfl = ral_intro(p, c6, "o", "b", fJ, lambda o: "( p ` %s ) = ( l ` %s )" % (o, o), pf)

    def pp_(c7):
        ch7 = [c6.H, c7.H]
        bP = c7.get("b e. %s" % Pp)
        bo = elnn_l(p, c7, "b", bP, Pp, c7.get("%s e. _om" % Pp))
        sjb = nnacl_l(p, c7, "suc J", up(p, L6c(sj, "suc J e. _om"), "suc J e. _om", ch7), "b", bo)
        a1 = c7.st("syl2anc", [up(p, sF6, "%s e. _om" % fJ, ch7), up(p, jo6, "J e. _om", ch7), p.st("nnasuc", [], "( ( %s e. _om /\\ J e. _om ) -> ( %s +o suc J ) = suc ( %s +o J ) )" % (fJ, fJ, fJ))], "( %s +o suc J ) = suc ( %s +o J )" % (fJ, fJ))
        a2 = c7.st("syl3anc", [up(p, sF6, "%s e. _om" % fJ, ch7), up(p, L6c(sj, "suc J e. _om"), "suc J e. _om", ch7), bo,
                               p.st("nnaass", [], "( ( %s e. _om /\\ suc J e. _om /\\ b e. _om ) -> ( ( %s +o suc J ) +o b ) = ( %s +o ( suc J +o b ) ) )" % (fJ, fJ, fJ))], "( ( %s +o suc J ) +o b ) = ( %s +o ( suc J +o b ) )" % (fJ, fJ))
        a3 = c7.st("eqtr3d", [c7.st("oveq1d", [a1], "( ( %s +o suc J ) +o b ) = ( %s +o b )" % (fJ, KK)), a2], "( %s +o b ) = ( %s +o ( suc J +o b ) )" % (KK, fJ))
        q1 = c7.st("fveq2d", [a3], "( p ` ( %s +o b ) ) = ( p ` ( %s +o ( suc J +o b ) ) )" % (KK, fJ))
        q2 = sh_at(p, c7, "p", fJ, "V", up(p, psh, "( p e. %s /\\ A. v e. _om ( p ` ( %s +o v ) ) = ( V ` v ) )" % (D2, fJ), ch7), "( suc J +o b )", sjb)
        q3 = fvmpt_at(p, c7, "w", PV, lambda w: "( V ` ( suc J +o %s ) )" % w, "b", bo, p.st("fvex", [], "( V ` ( suc J +o b ) ) e. _V"))
        q4 = c7.st("fveq1d", [c7.get("%s = %s" % (PV, PZ))], "( %s ` b ) = ( %s ` b )" % (PV, PZ))
        q5 = sh_at(p, c7, "l", fJ, PZ, up(p, lsh6, "( l e. %s /\\ A. v e. _om ( l ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, fJ, PZ), ch7), "b", bo)
        e = c7.st("eqtrd", [q1, q2], "( p ` ( %s +o b ) ) = ( V ` ( suc J +o b ) )" % KK)
        e = c7.st("eqtr4d", [e, q3], "( p ` ( %s +o b ) ) = ( %s ` b )" % (KK, PV))
        e = c7.st("eqtrd", [e, q4], "( p ` ( %s +o b ) ) = ( %s ` b )" % (KK, PZ))
        return c7.st("eqtr4d", [e, q5], "( p ` ( %s +o b ) ) = ( l ` ( %s +o b ) )" % (KK, fJ))
    ppl = ral_intro(p, c6, "o", "b", Pp, lambda o: "( p ` ( %s +o %s ) ) = ( l ` ( %s +o %s ) )" % (KK, o, fJ, o), pp_)
    VALs = "( ( U ` ( 1st ` ( %s ` J ) ) ) ` %s ) = %s" % (CSs, SGp, CUl(CJ, NJ, FCs, R0, SGp, "U"))
    assert KJ == "( 1st ` ( %s ` J ) )" % CSs
    KVH = (("S e. %s" % D1, "U e. %s" % D3, "U e. %s" % D3),
           (VALs, ("%s e. _om" % Pp, "%s e. _om" % fJ, "%s e. KEx" % CJ), (KPS(CJ, NJ), "%s e. %s" % (FCs, FD), "l e. %s" % XTl(CJ, NJ, R0, SGp, "U"))),
           (("p e. %s" % D2, "%s e. _om" % KK), ("A. o e. %s ( p ` o ) = ( l ` o )" % fJ, "A. o e. %s ( p ` ( %s +o o ) ) = ( l ` ( %s +o o ) )" % (Pp, KK, fJ))))
    kvh = c6.st("3jca", [c6.st("3jca", [c6.get("S e. %s" % D1), c6.get("U e. %s" % D3), c6.get("U e. %s" % D3)], tstr(KVH[0])),
                         c6.st("3jca", [VALh, c6.st("3jca", [c6.get("%s e. _om" % Pp), sF6, L6c(sC, "%s e. KEx" % CJ)], tstr(KVH[1][1])), c6.st("3jca", [L6c(kpC, KPS(CJ, NJ)), fcD, lj], tstr(KVH[1][2]))], tstr(KVH[1])),
                         c6.st("jca", [c6.st("jca", [pD, sfj], tstr(KVH[2][0])), c6.st("jca", [pfl, ppl], tstr(KVH[2][1]))], tstr(KVH[2]))], tstr(KVH))
    ctv = c6.st("syl", [kvh, p.st("kvapp", [], "( %s -> %s = ( %s ` l ) )" % (tstr(KVH), KI(CTJ, WP), FCs))], "%s = ( %s ` l )" % (KI(CTJ, WP), FCs))
    IFl = "if ( %s , (/) , <. J , ( l KTu %s ) >. )" % (PRP, fJ)
    fcl = fvmpt_at(p, c6, "z", FCs, lambda z: "if ( %s , (/) , <. J , ( %s KTu %s ) >. )" % (PRP, z, fJ), "l", lD6,
                   p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("opex", [], "<. J , ( l KTu %s ) >. e. _V" % fJ)], "%s e. _V" % IFl), dom=D2)
    xe6 = up(p, xe, "X = ( l KTu %s )" % fJ, ch6)
    cvq = c6.st("syl", [c6.st("eqcomd", [xe6], "( l KTu %s ) = X" % fJ), p.st("!cong", [], "( ( l KTu %s ) = X -> %s = %s )" % (fJ, IFl, CVJ))], "%s = %s" % (IFl, CVJ))
    ctv2 = c6.st("eqtrd", [c6.st("eqtrd", [ctv, fcl], "%s = %s" % (KI(CTJ, WP), IFl)), cvq], "%s = %s" % (KI(CTJ, WP), CVJ))
    # (vii) assemble the codomain
    oV = c6.st("eqeltrrd", [c6.get("( V ` J ) = O"), c6.st("a1i", [p.st("fvex", [], "( V ` J ) e. _V")], "( V ` J ) e. _V")], "O e. _V")
    auD = c6.st("syl2anc", [spu, c6.st("a1i", [p.st("fvex", [], "%s e. _V" % BDL)], "%s e. _V" % BDL), p.st("kargsd2", [], "( ( %s /\\ %s e. _V ) -> %s e. %s )" % (SPU, BDL, AU, D2))], "%s e. %s" % (AU, D2))
    awz = kawext_inst(p, c6, Qq, sQ6, "Z", c6.get("Z e. %s" % D2), "O", oV, AU, auD, agz)
    k1 = c6.st("eqtrd", [v2, c6.st("syl", [hv, p.st("!cong", [], "( %s = O -> %s = %s )" % (KI(HDJ, WP), AW(KI(HDJ, WP), Qq, AU), AW("O", Qq, AU)))], "%s = %s" % (AW(KI(HDJ, WP), Qq, AU), AW("O", Qq, AU)))],
               "%s = %s" % (KI(RSJ, WP), AW("O", Qq, AU)))
    k2 = c6.st("eqtrd", [k1, awz], "%s = %s" % (KI(RSJ, WP), AW("O", Qq, "Z")))
    k3 = c6.st("eqtrd", [v1, c6.st("imaeq12d", [k2, c6.st("sneqd", [ctv2], "{ %s } = { %s }" % (KI(CTJ, WP), CVJ))], "( %s \" { %s } ) = ( %s \" { %s } )" % (KI(RSJ, WP), KI(CTJ, WP), AW("O", Qq, "Z"), CVJ))],
               "%s = ( %s \" { %s } )" % (KI(CODJ, WP), AW("O", Qq, "Z"), CVJ))
    am2 = c6.st("eleqtrd", [am, k3], "%s e. ( %s \" { %s } )" % (AW("G", fJ, "p"), AW("O", Qq, "Z"), CVJ))
    # (viii) the recursor's application of the minor to the fields
    gV = c6.st("elexd", [c6.get("G e. %s" % KIl(MNk(J), "V", "S", "U"))], "G e. _V")
    ATB = lambda a, b: "%s = %s" % (AT(a, fJ, "( %s KTu %s )" % (b, fJ)), AW(a, fJ, b))
    ka = c6.st("mpd", [sF6, c6.st("a1i", [p.st("kattu", [], "( %s e. _om -> A. a e. _V A. b e. %s %s )" % (fJ, D2, ATB("a", "b")))], "( %s e. _om -> A. a e. _V A. b e. %s %s )" % (fJ, D2, ATB("a", "b")))],
                   "A. a e. _V A. b e. %s %s" % (D2, ATB("a", "b")))
    ka2 = c6.st("sylc", [c6.st("jca", [gV, lD6], "( G e. _V /\\ l e. %s )" % D2), ka,
                         p.st("rspc2v", [p.st("!cong", [], "( a = G -> ( %s <-> %s ) )" % (ATB("a", "b"), ATB("G", "b"))), p.st("!cong", [], "( b = l -> ( %s <-> %s ) )" % (ATB("G", "b"), ATB("G", "l")))],
                              "( ( G e. _V /\\ l e. %s ) -> ( A. a e. _V A. b e. %s %s -> %s ) )" % (D2, D2, ATB("a", "b"), ATB("G", "l")))], ATB("G", "l"))
    at1 = c6.st("syl", [xe6, p.st("!cong", [], "( X = ( l KTu %s ) -> %s = %s )" % (fJ, AT("G", fJ, "X"), AT("G", fJ, "( l KTu %s )" % fJ)))], "%s = %s" % (AT("G", fJ, "X"), AT("G", fJ, "( l KTu %s )" % fJ)))

    def lp(c7):
        b_ = rsp_at(p, c7, "o", "b", fJ, lambda o: "( p ` %s ) = ( l ` %s )" % (o, o), up(p, pfl, "A. o e. %s ( p ` o ) = ( l ` o )" % fJ, [c6.H, c7.H]), c7.get("b e. %s" % fJ))
        return c7.st("eqcomd", [b_], "( l ` b ) = ( p ` b )")
    lpl = ral_intro(p, c6, "o", "b", fJ, lambda o: "( l ` %s ) = ( p ` %s )" % (o, o), lp)
    awp = kawext_inst(p, c6, fJ, sF6, "p", pD, "G", gV, "l", lD6, lpl)
    atv = c6.st("eqtrd", [c6.st("eqtrd", [at1, ka2], "%s = %s" % (AT("G", fJ, "X"), AW("G", fJ, "l"))), awp], "%s = %s" % (AT("G", fJ, "X"), AW("G", fJ, "p")))
    g6 = c6.st("eqeltrd", [atv, am2], GOAL)
    g5 = p.st("rexlimdva", [p.st("ex", [g6], "( %s -> ( %s = l -> %s ) )" % (c5.H, MAPp("p"), GOAL))], "( %s -> ( %s -> %s ) )" % (c3.H, EXp("p"), GOAL))
    g3 = c3.st("mpd", [lb2, g5], GOAL)
    g3a = p.st("ex", [g3], "( %s -> ( ( X = ( l KTu %s ) /\\ (/) e. ( %s ` l ) ) -> %s ) )" % (c3a.H, fJ, GJZ, GOAL))
    g2 = p.st("rexlimdva", [g3a], "( %s -> ( %s -> %s ) )" % (c.H, EXq("X", "l"), GOAL))
    c.st("mpd", [ci4, g2], GOAL)
    p.done()


# ------------------------------------------------------------------ the value of the recursor
def vr_terms(d, s, t, u, x="x'"):
    """the parts of the recursor's value for declaration d, levels s, constants t (old) and u"""
    q = dpr(d)
    P_, Q_, M_ = q["P"], q["Q"], q["M"]
    US = trep(USp, "D", d)
    X1 = "( u' e. _om |-> ( %s ` ( 1o +o u' ) ) )" % x
    HH = "( t' e. _om |-> ( %s ` ( %s +o t' ) ) )" % (X1, Q_)
    ZZ = "( q' e. _om |-> ( %s ` if ( q' e. %s , q' , ( suc %s +o q' ) ) ) )" % (X1, Q_, M_)
    MIN = lambda j: "( %s ` ( KSb ` <. %s , suc %s >. ) )" % (HH, M_, j)
    SG = "( j' e. _om |-> ( ( KEv ` ( %s ` j' ) ) ` %s ) )" % (US, s)
    PR = "( ( KEv ` %s ) ` %s ) = (/)" % (q["u"], SG)
    WIT = "if ( %s , %s , { ( %s ` (/) ) } )" % (PR, FS(d, SG, t, ZZ), x)
    GG = "U_ w' e. %s ( KAt ` <. %s , <. %s , ( 2nd ` w' ) >. >. )" % (WIT, MIN("( 1st ` w' )"), q["f"]("( 1st ` w' )"))
    FR = "( %s e. %s |-> if ( %s e. LW , %s , (/) ) )" % (x, D2, GG, GG)
    NRd = "( %s +o suc ( %s +o suc %s ) )" % (P_, M_, Q_)
    return dict(X1=X1, HH=HH, ZZ=ZZ, MIN=MIN, SG=SG, PR=PR, WIT=WIT, GG=GG, FR=FR, NR=NRd)


def VRbody(d, t, u):
    v = vr_terms(d, "s", t, u)
    return "( s e. %s |-> ( ( KCu ` ( KRt ` %s ) ) ` <. %s , <. %s , <. s , <. %s , %s >. >. >. >. ) )" % (D1, d, v["NR"], v["FR"], R0, u)


def VR(d, t, u):
    return "( KVr ` <. %s , <. %s , %s >. >. )" % (d, t, u)


def gen_kvrdef():
    vr = TupleDef("KVr", "the value of the recursor of ` d ` at constant values ` t ` (without the block) and ` u ` (with it), for ` x = <. d , <. t , u >. >. ` : the iterated lambda over the recursor's binders of the minor premise of the major premise's constructor applied to its fields.",
                  ["D", "T", "U"], VRbody, ["s", "x'", "u'", "t'", "q'", "w'", "j'", "i'"])
    vr.exf = lambda p, b: p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % b)
    vr.emit()


# ------------------------------------------------------------------ the recursor's telescope, taken apart
VTd = vr_terms("D", "S", "T", "U")
VT = vr_terms("D", "S", "T", "U", x="z'")
X1, HH, ZZ, SGd = VT["X1"], VT["HH"], VT["ZZ"], VT["SG"]
assert SGd == SGp
N1 = "( %s +o suc ( %s +o %s ) )" % (Pp, Mm, Qq)
N2 = "( %s +o suc %s )" % (Pp, Mm)
GGp = PARt(HH, "suc %s" % Mm)
MQ_ = "( %s +o suc %s )" % (Mm, Qq)


def rt_facts(p, c):
    g = c.get
    O1, O2, O3, O4, O5 = kidx_out()
    KO = "( ( %s /\\ %s /\\ %s ) /\\ ( %s /\\ %s ) )" % (O1, O2, O3, O4, O5)
    ki = c.st("syl", [g(tstr(HD_t[0])), p.st("kidx", [], "( %s -> %s )" % (tstr(HD_t[0]), KO))], KO)
    o123, o45 = c.st("simpld", [ki], "( %s /\\ %s /\\ %s )" % (O1, O2, O3)), c.st("simprd", [ki], "( %s /\\ %s )" % (O4, O5))
    f = dict(o1=c.st("simp1d", [o123], O1), o2=c.st("simp2d", [o123], O2), o3=c.st("simp3d", [o123], O3), o4=c.st("simpld", [o45], O4), o5=c.st("simprd", [o45], O5))
    R1 = "( %s e. KEx /\\ %s )" % (RTp, KPS(RTp, NR))
    R2 = "( A. k e. %s %s = %s /\\ %s = %s )" % (Pp, DM(RTp, "k"), DM(A1p, "k"), BD(RTp, Pp), PIT)
    R3 = "( %s e. KEx /\\ %s /\\ ( A. k e. %s %s = %s /\\ %s = %s ) )" % (CH, KPS(CH, MQ_), Mm, DM(CH, "k"), MNkk("k"), BD(CH, Mm), IDXp)
    RO = "( %s /\\ %s /\\ %s )" % (R1, R2, R3)
    kr = c.st("syl", [g(tstr(HD_t)), p.st("krtsh", [], "( %s -> %s )" % (tstr(HD_t), RO))], RO)
    r1, r2, r3 = c.st("simp1d", [kr], R1), c.st("simp2d", [kr], R2), c.st("simp3d", [kr], R3)
    f.update(rtK=c.st("simpld", [r1], "%s e. KEx" % RTp), kpRT=c.st("simprd", [r1], KPS(RTp, NR)),
             dmR=c.st("simpld", [r2], "A. k e. %s %s = %s" % (Pp, DM(RTp, "k"), DM(A1p, "k"))), bdR=c.st("simprd", [r2], "%s = %s" % (BD(RTp, Pp), PIT)),
             chK=c.st("simp1d", [r3], "%s e. KEx" % CH), kpCH=c.st("simp2d", [r3], KPS(CH, MQ_)))
    r33 = c.st("simp3d", [r3], "( A. k e. %s %s = %s /\\ %s = %s )" % (Mm, DM(CH, "k"), MNkk("k"), BD(CH, Mm), IDXp))
    f.update(dmC=c.st("simpld", [r33], "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), MNkk("k"))), bdC=c.st("simprd", [r33], "%s = %s" % (BD(CH, Mm), IDXp)))
    f["a1K"] = c.st("simp1d", [f["o1"]], "%s e. KEx" % A1p)
    f["kbaK"], f["kpKBA"], f["kpA1P"] = c.st("simp1d", [f["o2"]], "%s e. KEx" % KBA), c.st("simp2d", [f["o2"]], KPS(KBA, Qq)), c.st("simp3d", [f["o2"]], KPS(A1p, Pp))
    f["laK"], f["kpLA"] = c.st("simp1d", [f["o3"]], "%s e. KEx" % LA), c.st("simp2d", [f["o3"]], KPS(LA, Qq))
    f["idK"], f["kpID"] = c.st("simp1d", [f["o4"]], "%s e. KEx" % IDXp), c.st("simp2d", [f["o4"]], KPS(IDXp, Qq))
    o43 = c.st("simp3d", [f["o4"]], "( A. k e. %s %s = %s /\\ %s = %s )" % (Qq, DM(IDXp, "k"), DM(LA, "k"), BD(IDXp, Qq), PMB))
    f["dmID"], f["bdID"] = c.st("simpld", [o43], "A. k e. %s %s = %s" % (Qq, DM(IDXp, "k"), DM(LA, "k"))), c.st("simprd", [o43], "%s = %s" % (BD(IDXp, Qq), PMB))
    f["mtK"], f["kpIDs"] = c.st("simp1d", [f["o5"]], "%s e. KEx" % MTp), c.st("simp2d", [f["o5"]], KPS(IDXp, "suc %s" % Qq))
    f["pi2K"] = c.st("simp3d", [f["o5"]], "<. 5o , <. %s , %s >. >. e. KEx" % (MAJ2s, SVL))
    BIN = lambda a_, b_: "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (a_, b_, a_, b_, a_, b_)
    f["pitK"] = c.st("simp3d", [c.st("syl2anc", [f["mtK"], f["chK"], p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (MTp, CH, BIN(MTp, CH)))], BIN(MTp, CH))], "%s e. KEx" % PIT)
    return f


def kparxt2_inst(p, c, E, El, N, Nl, K, Kl, kps, R, Rl, X, Xl, s="S", sl=None, t="U", tl=None):
    sl = sl or c.get("%s e. %s" % (s, D1))
    tl = tl or c.get("%s e. %s" % (t, D3))
    H = "( ( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ %s e. %s )" % (s, D1, R, D2, t, D3, E, KPS(E, "( %s +o %s )" % (N, K)), N, K, X, XTl(E, "( %s +o %s )" % (N, K), R, s, t))
    PX = PARt(X, K)
    CON = "( %s e. %s /\\ %s e. %s )" % (PX, XTl(E, N, R, s, t), X, XTl(BD(E, N), K, PX, s, t))
    h = c.st("jca", [c.st("jca", [c.st("3jca", [sl, Rl, tl], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (s, D1, R, D2, t, D3)),
                                   c.st("jca", [c.st("jca", [El, kps], "( %s e. KEx /\\ %s )" % (E, KPS(E, "( %s +o %s )" % (N, K)))), c.st("jca", [Nl, Kl], "( %s e. _om /\\ %s e. _om )" % (N, K))],
                                         "( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) )" % (E, KPS(E, "( %s +o %s )" % (N, K)), N, K))],
                             "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (s, D1, R, D2, t, D3, E, KPS(E, "( %s +o %s )" % (N, K)), N, K)), Xl], H)
    k = c.st("syl", [h, p.st("kparxt2", [], "( %s -> %s )" % (H, CON))], CON)
    return c.st("simpld", [k], "%s e. %s" % (PX, XTl(E, N, R, s, t))), c.st("simprd", [k], "%s e. %s" % (X, XTl(BD(E, N), K, PX, s, t)))


def kxtdm_inst(p, c, E, El, F, Fl, N, Nl, kE, kF, dmq, R, Rl, s="S", sl=None, t="U", tl=None):
    sl = sl or c.get("%s e. %s" % (s, D1))
    tl = tl or c.get("%s e. %s" % (t, D3))
    DMQ = "A. k e. %s %s = %s" % (N, DM(E, "k"), DM(F, "k"))
    H = "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. KEx /\\ %s e. _om ) /\\ ( %s /\\ %s /\\ %s ) )" % (s, D1, R, D2, t, D3, E, F, N, KPS(E, N), KPS(F, N), DMQ)
    h = c.st("3jca", [c.st("3jca", [sl, Rl, tl], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (s, D1, R, D2, t, D3)), c.st("3jca", [El, Fl, Nl], "( %s e. KEx /\\ %s e. KEx /\\ %s e. _om )" % (E, F, N)),
                      c.st("3jca", [kE, kF, dmq], "( %s /\\ %s /\\ %s )" % (KPS(E, N), KPS(F, N), DMQ))], H)
    return c.st("syl", [h, p.st("kxtdm", [], "( %s -> %s = %s )" % (H, XTl(E, N, R, s, t), XTl(F, N, R, s, t)))], "%s = %s" % (XTl(E, N, R, s, t), XTl(F, N, R, s, t)))


def kps_le_n(p, c, E, K, N, Kl, Nl, sslab, kpsN):
    return c.st("mpd", [kpsN, c.st("syl", [sslab, p.st("ssralv", [], "( %s C_ %s -> ( %s -> %s ) )" % (K, N, KPS(E, N), KPS(E, K)))], "( %s -> %s )" % (KPS(E, N), KPS(E, K)))], KPS(E, K))


def eqrw(p, c, lab, old_st, eqlab, a, b):
    """rewrite a -> b in the statement of lab (a = b given by eqlab)"""
    return rw(p, c, lab, old_st, eqlab, a, b)


VRD_H = (HD_t, ("U e. %s" % D3, "z' e. %s" % XTl(RTp, NR, R0, "S", "U")))
D1Ca = "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (X1, XTl(LA, Qq, HH, "S", "U"), HH, XTl(PIT, "suc %s" % Mm, GGp, "S", "U"), GGp, XTl(A1p, Pp, R0, "S", "U"))
D1Cb = "( %s e. %s /\\ %s e. %s /\\ %s )" % (HH, D2, GGp, D2, KPS(PIT, "suc %s" % Mm))
D1C = "( %s /\\ %s )" % (D1Ca, D1Cb)


def gen_kvrd1():
    p = P("kvrd1", "A valuation reached through the recursor's binders, taken apart: the indices and the major premise after the minor premises, the motive and minor premises after the parameters, and the parameters.")
    c = Ctx(p, VRD_H)
    g = c.get
    f = rt_facts(p, c)
    sP, sQ, sM, sU, xX = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("U e. %s" % D3), g("z' e. %s" % XTl(RTp, NR, R0, "S", "U"))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    one = c.st("a1i", [p.st("eqeltri", [p.st("df-1o", [], "1o = suc (/)"), p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("peano2", [], "( (/) e. _om -> suc (/) e. _om )")], "suc (/) e. _om")], "1o e. _om")], "1o e. _om")
    sm = c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
    mq = nnacl_l(p, c, Mm, sM, Qq, sQ)
    smq = c.st("syl", [mq, p.st("peano2", [], "( ( %s +o %s ) e. _om -> suc ( %s +o %s ) e. _om )" % (Mm, Qq, Mm, Qq))], "suc ( %s +o %s ) e. _om" % (Mm, Qq))
    n1 = nnacl_l(p, c, Pp, sP, "suc ( %s +o %s )" % (Mm, Qq), smq)
    n2 = nnacl_l(p, c, Pp, sP, "suc %s" % Mm, sm)
    # NR = N1 + 1o
    a1 = c.st("syl2anc", [sM, sQ, p.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> %s = suc ( %s +o %s ) )" % (Mm, Qq, MQ_, Mm, Qq))], "%s = suc ( %s +o %s )" % (MQ_, Mm, Qq))
    a2 = c.st("oveq2d", [c.st("suceqd", [a1], "suc %s = suc suc ( %s +o %s )" % (MQ_, Mm, Qq))], "%s = ( %s +o suc suc ( %s +o %s ) )" % (NR, Pp, Mm, Qq))
    a3 = c.st("syl2anc", [sP, smq, p.st("nnasuc", [], "( ( %s e. _om /\\ suc ( %s +o %s ) e. _om ) -> ( %s +o suc suc ( %s +o %s ) ) = suc %s )" % (Pp, Mm, Qq, Pp, Mm, Qq, N1))], "( %s +o suc suc ( %s +o %s ) ) = suc %s" % (Pp, Mm, Qq, N1))
    a4 = c.st("syl", [c.st("syl", [n1, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (N1, N1))], "%s e. On" % N1), p.st("oa1suc", [], "( %s e. On -> ( %s +o 1o ) = suc %s )" % (N1, N1, N1))], "( %s +o 1o ) = suc %s" % (N1, N1))
    nr1 = c.st("eqtr4d", [c.st("eqtrd", [a2, a3], "%s = suc %s" % (NR, N1)), a4], "%s = ( %s +o 1o )" % (NR, N1))
    # N1 = N2 + Q
    b1 = c.st("syl2anc", [sM, sQ, p.st("nnsucadd2", [], "( ( %s e. _om /\\ %s e. _om ) -> ( suc %s +o %s ) = suc ( %s +o %s ) )" % (Mm, Qq, Mm, Qq, Mm, Qq))], "( suc %s +o %s ) = suc ( %s +o %s )" % (Mm, Qq, Mm, Qq))
    b2 = c.st("syl3anc", [sP, sm, sQ, p.st("nnaass", [], "( ( %s e. _om /\\ suc %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o ( suc %s +o %s ) ) )" % (Pp, Mm, Qq, N2, Qq, Pp, Mm, Qq))], "( %s +o %s ) = ( %s +o ( suc %s +o %s ) )" % (N2, Qq, Pp, Mm, Qq))
    n12 = c.st("eqtr4d", [c.st("oveq2d", [c.st("eqcomd", [b1], "suc ( %s +o %s ) = ( suc %s +o %s )" % (Mm, Qq, Mm, Qq))], "%s = ( %s +o ( suc %s +o %s ) )" % (N1, Pp, Mm, Qq)), b2], "%s = ( %s +o %s )" % (N1, N2, Qq))
    # step 1
    x1, _ = rw(p, c, xX, "z' e. %s" % XTl(RTp, NR, R0, "S", "U"), nr1, NR, "( %s +o 1o )" % N1)
    kp1, _ = rw(p, c, f["kpRT"], KPS(RTp, NR), nr1, NR, "( %s +o 1o )" % N1)
    X1w = PARt("z'", "1o")
    p1, _ = kparxt2_inst(p, c, RTp, f["rtK"], N1, n1, "1o", one, kp1, R0, r0, "z'", x1)
    cb1 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = u' -> ( z' ` ( 1o +o w ) ) = ( z' ` ( 1o +o u' ) ) )")], "%s = %s" % (X1w, X1))], "%s = %s" % (X1w, X1))
    p1b, _ = rw(p, c, p1, "%s e. %s" % (X1w, XTl(RTp, N1, R0, "S", "U")), cb1, X1w, X1)
    # step 2
    p1c, _ = rw(p, c, p1b, "%s e. %s" % (X1, XTl(RTp, N1, R0, "S", "U")), n12, N1, "( %s +o %s )" % (N2, Qq))
    ss1 = c.st("syl2anc", [n1, one, p.st("nnaword1", [], "( ( %s e. _om /\\ 1o e. _om ) -> %s C_ ( %s +o 1o ) )" % (N1, N1, N1))], "%s C_ ( %s +o 1o )" % (N1, N1))
    kpn1 = kps_le_n(p, c, RTp, N1, "( %s +o 1o )" % N1, n1, None, ss1, kp1)
    kpn1b, _ = rw(p, c, kpn1, KPS(RTp, N1), n12, N1, "( %s +o %s )" % (N2, Qq))
    HHw = PARt(X1, Qq)
    p2, x1i = kparxt2_inst(p, c, RTp, f["rtK"], N2, n2, Qq, sQ, kpn1b, R0, r0, X1, p1c)
    cb2 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = t' -> ( %s ` ( %s +o w ) ) = ( %s ` ( %s +o t' ) ) )" % (X1, Qq, X1, Qq))], "%s = %s" % (HHw, HH))], "%s = %s" % (HHw, HH))
    p2b, _ = rw(p, c, p2, "%s e. %s" % (HHw, XTl(RTp, N2, R0, "S", "U")), cb2, HHw, HH)
    x1j, _ = rw(p, c, x1i, "%s e. %s" % (X1, XTl(BD(RTp, N2), Qq, HHw, "S", "U")), cb2, HHw, HH)
    # step 3
    ss2 = c.st("syl2anc", [n2, sQ, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ ( %s +o %s ) )" % (N2, Qq, N2, N2, Qq))], "%s C_ ( %s +o %s )" % (N2, N2, Qq))
    kpn2 = kps_le_n(p, c, RTp, N2, "( %s +o %s )" % (N2, Qq), n2, None, ss2, kpn1b)
    p3, hhi = kparxt2_inst(p, c, RTp, f["rtK"], Pp, sP, "suc %s" % Mm, sm, kpn2, R0, r0, HH, p2b)
    hhi2, _ = rw(p, c, hhi, "%s e. %s" % (HH, XTl(BD(RTp, Pp), "suc %s" % Mm, GGp, "S", "U")), f["bdR"], BD(RTp, Pp), PIT)
    # step 4
    ss3 = c.st("syl2anc", [sP, sm, p.st("nnaword1", [], "( ( %s e. _om /\\ suc %s e. _om ) -> %s C_ %s )" % (Pp, Mm, Pp, N2))], "%s C_ %s" % (Pp, N2))
    kpP = kps_le_n(p, c, RTp, Pp, N2, sP, n2, ss3, kpn2)
    eqA = kxtdm_inst(p, c, RTp, f["rtK"], A1p, f["a1K"], Pp, sP, kpP, f["kpA1P"], f["dmR"], R0, r0)
    p4 = c.st("eleqtrd", [p3, eqA], "%s e. %s" % (GGp, XTl(A1p, Pp, R0, "S", "U")))
    # step 5
    bc = c.st("syl2anc", [c.st("jca", [f["rtK"], kpP], "( %s e. KEx /\\ %s )" % (RTp, KPS(RTp, Pp))), c.st("jca", [sP, sm], "( %s e. _om /\\ suc %s e. _om )" % (Pp, Mm)),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ suc %s e. _om ) ) -> %s = %s )" % (RTp, KPS(RTp, Pp), Pp, Mm, BD(BD(RTp, Pp), "suc %s" % Mm), BD(RTp, N2)))],
              "%s = %s" % (BD(BD(RTp, Pp), "suc %s" % Mm), BD(RTp, N2)))
    bc2 = c.st("eqtr3d", [bc, c.st("fveq1d", [c.st("fveq2d", [f["bdR"]], "( KBd ` %s ) = ( KBd ` %s )" % (BD(RTp, Pp), PIT))], "%s = %s" % (BD(BD(RTp, Pp), "suc %s" % Mm), BD(PIT, "suc %s" % Mm)))],
               "%s = %s" % (BD(RTp, N2), BD(PIT, "suc %s" % Mm)))
    ks = c.st("syl", [sM, p.st("kbdsuc", [exl(p, MTp), exl(p, CH)], "( %s e. _om -> %s = %s )" % (Mm, BD(PIT, "suc %s" % Mm), BD(CH, Mm)))], "%s = %s" % (BD(PIT, "suc %s" % Mm), BD(CH, Mm)))
    bdN2 = c.st("eqtrd", [c.st("eqtrd", [bc2, ks], "%s = %s" % (BD(RTp, N2), BD(CH, Mm))), f["bdC"]], "%s = %s" % (BD(RTp, N2), IDXp))
    x1k, _ = rw(p, c, x1j, "%s e. %s" % (X1, XTl(BD(RTp, N2), Qq, HH, "S", "U")), bdN2, BD(RTp, N2), IDXp)
    # step 6
    hD = c.st("simpld", [xtshr_g(p, c, RTp, f["rtK"], N2, n2, kpn2, R0, r0, HH, p2b, "S", g("S e. %s" % D1), "U", sU)], "%s e. %s" % (HH, D2))
    eqL = kxtdm_inst(p, c, IDXp, f["idK"], LA, f["laK"], Qq, sQ, f["kpID"], f["kpLA"], f["dmID"], HH, hD)
    p6 = c.st("eleqtrd", [x1k, eqL], "%s e. %s" % (X1, XTl(LA, Qq, HH, "S", "U")))
    gD = c.st("syl2anc", [hD, sm, p.st("kshncl", [], "( ( %s e. %s /\\ suc %s e. _om ) -> %s e. %s )" % (HH, D2, Mm, GGp, D2))], "%s e. %s" % (GGp, D2))
    kpb = c.st("syl2anc", [c.st("jca", [f["rtK"], kpn2], "( %s e. KEx /\\ %s )" % (RTp, KPS(RTp, N2))), c.st("jca", [sP, sm], "( %s e. _om /\\ suc %s e. _om )" % (Pp, Mm)),
                           p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ suc %s e. _om ) ) -> %s )" % (RTp, KPS(RTp, N2), Pp, Mm, KPS(BD(RTp, Pp), "suc %s" % Mm)))], KPS(BD(RTp, Pp), "suc %s" % Mm))
    kpPIT, _ = rw(p, c, kpb, KPS(BD(RTp, Pp), "suc %s" % Mm), f["bdR"], BD(RTp, Pp), PIT)
    c.st("jca", [c.st("3jca", [p6, hhi2, p4], D1Ca), c.st("3jca", [hD, gD, kpPIT], D1Cb)], D1C)
    p.done()


def kvrd1_at(p, c):
    """in a context containing VRD_H's members: labels of the parts of kvrd1"""
    k = c.st("syl", [c.get(tstr(VRD_H)), p.st("kvrd1", [], "( %s -> %s )" % (tstr(VRD_H), D1C))], D1C)
    a, b = c.st("simpld", [k], D1Ca), c.st("simprd", [k], D1Cb)
    return dict(x1L=c.st("simp1d", [a], "%s e. %s" % (X1, XTl(LA, Qq, HH, "S", "U"))), hhP=c.st("simp2d", [a], "%s e. %s" % (HH, XTl(PIT, "suc %s" % Mm, GGp, "S", "U"))),
                gA=c.st("simp3d", [a], "%s e. %s" % (GGp, XTl(A1p, Pp, R0, "S", "U"))), hD=c.st("simp1d", [b], "%s e. %s" % (HH, D2)), gD=c.st("simp2d", [b], "%s e. %s" % (GGp, D2)),
                kpPIT=c.st("simp3d", [b], KPS(PIT, "suc %s" % Mm)))


D2C = "( %s e. %s /\\ %s e. %s )" % (ZZ, XTl(KBA, Qq, GGp, "S", "U"), ZZ, XTl(As, NN, R0, SGp, "U"))


def gen_kvrd2():
    p = P("kvrd2", "The valuation of the type's own binders read off a valuation reached through the recursor's binders: parameters and indices.")
    c = Ctx(p, VRD_H)
    g = c.get
    f = rt_facts(p, c)
    d = kvrd1_at(p, c)
    sS, sP, sQ, sM, sU = g("S e. %s" % D1), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("U e. %s" % D3)
    sm = c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
    MAPx = "( v e. _om |-> ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) )" % (X1, Qq, Mm)
    LFH = "( ( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om ) /\\ ( %s e. _om /\\ %s ) ) /\\ %s e. %s )" % (D1, HH, D2, D3, KBA, Mm, Qq, KPS(KBA, Qq), X1, XTl(LA, Qq, HH, "S", "U"))
    assert LA == LIFT(KBA, "suc %s" % Mm, "(/)")
    lfh = c.st("jca", [c.st("jca", [c.st("3jca", [c.st("3jca", [sS, d["hD"], sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, HH, D2, D3)), f["kbaK"], sm], "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om )" % (D1, HH, D2, D3, KBA, Mm)),
                                    c.st("jca", [sQ, f["kpKBA"]], "( %s e. _om /\\ %s )" % (Qq, KPS(KBA, Qq)))], "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ %s e. KEx /\\ suc %s e. _om ) /\\ ( %s e. _om /\\ %s ) )" % (D1, HH, D2, D3, KBA, Mm, Qq, KPS(KBA, Qq))),
                       d["x1L"]], LFH)
    z0 = c.st("syl", [lfh, p.st("kxtliftf", [], "( %s -> %s e. %s )" % (LFH, MAPx, XTl(KBA, Qq, GGp, "S", "U")))], "%s e. %s" % (MAPx, XTl(KBA, Qq, GGp, "S", "U")))
    cb = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( v = q' -> ( %s ` if ( v e. %s , v , ( suc %s +o v ) ) ) = ( %s ` if ( q' e. %s , q' , ( suc %s +o q' ) ) ) )" % (X1, Qq, Mm, X1, Qq, Mm))], "%s = %s" % (MAPx, ZZ))], "%s = %s" % (MAPx, ZZ))
    z1, _ = rw(p, c, z0, "%s e. %s" % (MAPx, XTl(KBA, Qq, GGp, "S", "U")), cb, MAPx, ZZ)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    JH = "( ( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) ) /\\ ( %s e. %s /\\ %s e. %s ) )" % (D1, R0, D2, D3, A1p, KPS(A1p, Pp), Pp, Qq, GGp, XTl(A1p, Pp, R0, "S", "U"), ZZ, XTl(KBA, Qq, GGp, "S", "U"))
    jh = c.st("jca", [c.st("jca", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [f["a1K"], f["kpA1P"], c.st("jca", [sP, sQ], "( %s e. _om /\\ %s e. _om )" % (Pp, Qq))], "( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) )" % (A1p, KPS(A1p, Pp), Pp, Qq))],
                             "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s /\\ ( %s e. _om /\\ %s e. _om ) ) )" % (D1, R0, D2, D3, A1p, KPS(A1p, Pp), Pp, Qq)),
                      c.st("jca", [d["gA"], z1], "( %s e. %s /\\ %s e. %s )" % (GGp, XTl(A1p, Pp, R0, "S", "U"), ZZ, XTl(KBA, Qq, GGp, "S", "U")))], JH)
    assert KBA == BD(A1p, Pp)
    zA1 = c.st("syl", [jh, p.st("kxtjoin", [], "( %s -> %s e. %s )" % (JH, ZZ, XTl(A1p, NN, R0, "S", "U")))], "%s e. %s" % (ZZ, XTl(A1p, NN, R0, "S", "U")))
    nn = nnacl_l(p, c, Pp, sP, Qq, sQ)
    us = c.st("a1i", [p.st("kexus", [], "%s e. %s" % (USp, UL))], "%s e. %s" % (USp, UL))
    INH = "( ( S e. %s /\\ %s e. %s /\\ U e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ %s e. %s )" % (D1, R0, D2, D3, As, NN, KPS(As, NN), USp, UL)
    inh = c.st("3jca", [c.st("3jca", [sS, r0, sU], "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [g("%s e. KEx" % As), nn, g(KPS(As, NN))], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, NN, KPS(As, NN))), us], INH)
    assert A1p == INSL(As, USp)
    xi = c.st("syl", [inh, p.st("kxtinsl", [], "( %s -> %s = %s )" % (INH, XTl(A1p, NN, R0, "S", "U"), XTl(As, NN, R0, SGj, "U")))], "%s = %s" % (XTl(A1p, NN, R0, "S", "U"), XTl(As, NN, R0, SGj, "U")))
    ej, en, uv = sg_eqs(p)
    xi2 = c.st("eqtrd", [xi, c.st("a1i", [p.st("ax-mp", [ej, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SGj, SGp, XTl(As, NN, R0, SGj, "U"), XTl(As, NN, R0, SGp, "U")))], "%s = %s" % (XTl(As, NN, R0, SGj, "U"), XTl(As, NN, R0, SGp, "U")))],
                                  "%s = %s" % (XTl(As, NN, R0, SGj, "U"), XTl(As, NN, R0, SGp, "U")))], "%s = %s" % (XTl(A1p, NN, R0, "S", "U"), XTl(As, NN, R0, SGp, "U")))
    c.st("jca", [z1, c.st("eleqtrd", [zA1, xi2], "%s e. %s" % (ZZ, XTl(As, NN, R0, SGp, "U")))], D2C)
    p.done()



def kxtpt_inst(p, c, E, El, N, Nl, kps, R, Rl, X, Xl, O, Ol, K, Kl, eql, s="S", t="U"):
    sl, tl = c.get("%s e. %s" % (s, D1)), c.get("%s e. %s" % (t, D3))
    H = "( ( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) /\\ ( %s e. %s /\\ ( %s e. _om /\\ %s e. _om ) /\\ ( %s +o suc %s ) = %s ) )" % (
        s, D1, R, D2, t, D3, E, N, KPS(E, N), X, XTl(E, N, R, s, t), O, K, O, K, N)
    CON = "( %s ` %s ) e. ( %s i^i LW )" % (X, O, KIl(DM(E, K), "( w e. _om |-> ( %s ` ( suc %s +o w ) ) )" % (X, O), s, t))
    h = c.st("jca", [c.st("jca", [c.st("3jca", [sl, Rl, tl], "( %s e. %s /\\ %s e. %s /\\ %s e. %s )" % (s, D1, R, D2, t, D3)), c.st("3jca", [El, Nl, kps], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (E, N, KPS(E, N)))],
                                  "( ( %s e. %s /\\ %s e. %s /\\ %s e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (s, D1, R, D2, t, D3, E, N, KPS(E, N))),
                     c.st("3jca", [Xl, c.st("jca", [Ol, Kl], "( %s e. _om /\\ %s e. _om )" % (O, K)), eql], "( %s e. %s /\\ ( %s e. _om /\\ %s e. _om ) /\\ ( %s +o suc %s ) = %s )" % (X, XTl(E, N, R, s, t), O, K, O, K, N))], H)
    return c.st("syl", [h, p.st("kxtpt", [], "( %s -> %s )" % (H, CON))], CON)


MO = "( %s ` %s )" % (HH, Mm)
OJ = lambda j: "( KSb ` <. %s , suc %s >. )" % (Mm, j)
MINa = VT["MIN"]
YJ = lambda j: "( w e. _om |-> ( %s ` ( suc %s +o w ) ) )" % (HH, OJ(j))
YJc = lambda j: "( c e. _om |-> ( %s ` ( suc %s +o c ) ) )" % (HH, OJ(j))
PZZ = PARt(ZZ, Qq)
MOC = "%s e. ( %s i^i LW )" % (MO, KIl(MTp, GGp, "S", "U"))
JC = lambda j: "( %s e. %s /\\ ( %s e. %s /\\ %s = %s /\\ ( %s ` %s ) = %s ) )" % (MINa(j), KIl(MNkk(j), YJ(j), "S", "U"), YJ(j), D2, PARt(YJ(j), "suc %s" % j), PZZ, YJ(j), j, MO)
D3C = "( %s /\\ A. j e. %s %s )" % (MOC, Mm, JC("j"))


def gen_kvrd3():
    p = P("kvrd3", "The motive and the minor premises of a valuation reached through the recursor's binders, in their binder types.")
    c = Ctx(p, VRD_H)
    g = c.get
    f = rt_facts(p, c)
    d = kvrd1_at(p, c)
    sS, sP, sQ, sM, sU = g("S e. %s" % D1), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("U e. %s" % D3)
    sm = c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    em = c.st("eqtrd", [c.st("syl2anc", [sM, z0, p.st("nnasuc", [], "( ( %s e. _om /\\ (/) e. _om ) -> ( %s +o suc (/) ) = suc ( %s +o (/) ) )" % (Mm, Mm, Mm))], "( %s +o suc (/) ) = suc ( %s +o (/) )" % (Mm, Mm)),
                        c.st("suceqd", [c.st("syl", [sM, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Mm, Mm, Mm))], "( %s +o (/) ) = %s" % (Mm, Mm))], "suc ( %s +o (/) ) = suc %s" % (Mm, Mm))], "( %s +o suc (/) ) = suc %s" % (Mm, Mm))
    GGc = "( c e. _om |-> ( %s ` ( suc %s +o c ) ) )" % (HH, Mm)
    eqc = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = c -> ( %s ` ( suc %s +o w ) ) = ( %s ` ( suc %s +o c ) ) )" % (HH, Mm, HH, Mm))], "%s = %s" % (GGp, GGc))], "%s = %s" % (GGp, GGc))
    hhPc, _ = rw(p, c, d["hhP"], "%s e. %s" % (HH, XTl(PIT, "suc %s" % Mm, GGp, "S", "U")), eqc, GGp, GGc)
    gDc = c.st("eqeltrrd", [eqc, d["gD"]], "%s e. %s" % (GGc, D2))
    mo1 = kxtpt_inst(p, c, PIT, f["pitK"], "suc %s" % Mm, sm, d["kpPIT"], GGc, gDc, HH, hhPc, Mm, sM, "(/)", z0, em)
    o1p, o23 = pi_parts(p, c, PIT, MTp, CH)
    dm0 = c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [c.st("syl", [f["pitK"], p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (PIT, BD(PIT, "(/)"), PIT))], "%s = %s" % (BD(PIT, "(/)"), PIT))], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(PIT, "(/)"), PIT))],
                                    "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(PIT, "(/)"), PIT)), c.st("a1i", [o23], "( 1st ` ( 2nd ` %s ) ) = %s" % (PIT, MTp))], "%s = %s" % (DM(PIT, "(/)"), MTp))
    moc, _ = rw(p, c, mo1, "%s e. ( %s i^i LW )" % (MO, KIl(DM(PIT, "(/)"), GGp, "S", "U")), dm0, DM(PIT, "(/)"), MTp)

    def pj(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        aM = c2.get("a e. %s" % Mm)
        ao = elnn_l(p, c2, "a", aM, Mm, c2.get("%s e. _om" % Mm))
        sa = c2.st("syl", [ao, p.st("peano2", [], "( a e. _om -> suc a e. _om )")], "suc a e. _om")
        ss = c2.st("mpd", [aM, c2.st("syl", [c2.st("syl", [c2.get("%s e. _om" % Mm), p.st("nnord", [], "( %s e. _om -> Ord %s )" % (Mm, Mm))], "Ord %s" % Mm), p.st("ordsucss", [], "( Ord %s -> ( a e. %s -> suc a C_ %s ) )" % (Mm, Mm, Mm))],
                                         "( a e. %s -> suc a C_ %s )" % (Mm, Mm))], "suc a C_ %s" % Mm)
        ex = c2.st("mpbid", [ss, c2.st("syl2anc", [sa, c2.get("%s e. _om" % Mm), p.st("nnawordex", [], "( ( suc a e. _om /\\ %s e. _om ) -> ( suc a C_ %s <-> E. y e. _om ( suc a +o y ) = %s ) )" % (Mm, Mm, Mm))],
                                           "( suc a C_ %s <-> E. y e. _om ( suc a +o y ) = %s )" % (Mm, Mm))], "E. y e. _om ( suc a +o y ) = %s" % Mm)
        c3a = Ctx(p, (c2.t, "y e. _om"))
        c3 = Ctx(p, (c3a.t, "( suc a +o y ) = %s" % Mm))
        ch3 = [c.H, c2.H, c3a.H, c3.H]
        L3 = lambda lab, st: up(p, lab, st, ch3)
        L3b = lambda lab, st: up(p, lab, st, [c2.H, c3a.H, c3.H])
        yo, ey = c3.get("y e. _om"), c3.get("( suc a +o y ) = %s" % Mm)
        ao3, sa3 = L3b(ao, "a e. _om"), L3b(sa, "suc a e. _om")
        k1 = c3.st("syl", [c3.st("eqcomd", [ey], "%s = ( suc a +o y )" % Mm), p.st("!cong", [], "( %s = ( suc a +o y ) -> %s = ( KSb ` <. ( suc a +o y ) , suc a >. ) )" % (Mm, OJ("a")))], "%s = ( KSb ` <. ( suc a +o y ) , suc a >. )" % OJ("a"))
        oy = c3.st("eqtrd", [k1, c3.st("syl2anc", [sa3, yo, p.st("ksbadd", [], "( ( suc a e. _om /\\ y e. _om ) -> ( KSb ` <. ( suc a +o y ) , suc a >. ) = y )")], "( KSb ` <. ( suc a +o y ) , suc a >. ) = y")], "%s = y" % OJ("a"))
        Oo = c3.st("eqeltrrd", [c3.st("eqcomd", [oy], "y = %s" % OJ("a")), yo], "%s e. _om" % OJ("a"))
        e1 = c3.st("eqtrd", [c3.st("syl2anc", [yo, sa3, p.st("nnacom", [], "( ( y e. _om /\\ suc a e. _om ) -> ( y +o suc a ) = ( suc a +o y ) )")], "( y +o suc a ) = ( suc a +o y )"), ey], "( y +o suc a ) = %s" % Mm)
        osa = c3.st("eqtrd", [c3.st("oveq1d", [oy], "( %s +o suc a ) = ( y +o suc a )" % OJ("a")), e1], "( %s +o suc a ) = %s" % (OJ("a"), Mm))
        eqO = c3.st("eqtrd", [c3.st("syl2anc", [Oo, sa3, p.st("nnasuc", [], "( ( %s e. _om /\\ suc a e. _om ) -> ( %s +o suc suc a ) = suc ( %s +o suc a ) )" % (OJ("a"), OJ("a"), OJ("a")))], "( %s +o suc suc a ) = suc ( %s +o suc a )" % (OJ("a"), OJ("a"))),
                              c3.st("suceqd", [osa], "suc ( %s +o suc a ) = suc %s" % (OJ("a"), Mm))], "( %s +o suc suc a ) = suc %s" % (OJ("a"), Mm))
        mn1 = kxtpt_inst(p, c3, PIT, L3(f["pitK"], "%s e. KEx" % PIT), "suc %s" % Mm, L3(sm, "suc %s e. _om" % Mm), L3(d["kpPIT"], KPS(PIT, "suc %s" % Mm)), GGc, L3(gDc, "%s e. %s" % (GGc, D2)), HH, L3(hhPc, "%s e. %s" % (HH, XTl(PIT, "suc %s" % Mm, GGc, "S", "U"))),
                         OJ("a"), Oo, "suc a", sa3, eqO)
        bs = c3.st("syl", [ao3, p.st("kbdsuc", [exl(p, MTp), exl(p, CH)], "( a e. _om -> %s = %s )" % (BD(PIT, "suc a"), BD(CH, "a")))], "%s = %s" % (BD(PIT, "suc a"), BD(CH, "a")))
        dmq = c3.st("fveq2d", [c3.st("fveq2d", [bs], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(PIT, "suc a"), BD(CH, "a")))], "%s = %s" % (DM(PIT, "suc a"), DM(CH, "a")))
        dmc = rsp_at(p, c3, "k", "a", Mm, lambda k: "%s = %s" % (DM(CH, k), MNkk(k)), L3(f["dmC"], "A. k e. %s %s = %s" % (Mm, DM(CH, "k"), MNkk("k"))), L3b(aM, "a e. %s" % Mm))
        dmA = c3.st("eqtrd", [dmq, dmc], "%s = %s" % (DM(PIT, "suc a"), MNkk("a")))
        mn2, _ = rw(p, c3, mn1, "%s e. ( %s i^i LW )" % (MINa("a"), KIl(DM(PIT, "suc a"), YJ("a"), "S", "U")), dmA, DM(PIT, "suc a"), MNkk("a"))
        mn3 = c3.st("elin1d", [mn2], "%s e. %s" % (MINa("a"), KIl(MNkk("a"), YJ("a"), "S", "U")))
        sO = c3.st("syl", [Oo, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (OJ("a"), OJ("a")))], "suc %s e. _om" % OJ("a"))
        yD = c3.st("syl2anc", [L3(d["hD"], "%s e. %s" % (HH, D2)), sO, p.st("kshncl", [], "( ( %s e. %s /\\ suc %s e. _om ) -> %s e. %s )" % (HH, D2, OJ("a"), YJ("a"), D2))], "%s e. %s" % (YJ("a"), D2))
        ycq = c3.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = c -> ( %s ` ( suc %s +o w ) ) = ( %s ` ( suc %s +o c ) ) )" % (HH, OJ("a"), HH, OJ("a")))], "%s = %s" % (YJ("a"), YJc("a")))], "%s = %s" % (YJ("a"), YJc("a")))
        ssa = c3.st("eqtrd", [c3.st("syl2anc", [Oo, sa3, p.st("nnsucadd", [], "( ( %s e. _om /\\ suc a e. _om ) -> ( suc %s +o suc a ) = ( %s +o suc suc a ) )" % (OJ("a"), OJ("a"), OJ("a")))], "( suc %s +o suc a ) = ( %s +o suc suc a )" % (OJ("a"), OJ("a"))), eqO],
                    "( suc %s +o suc a ) = suc %s" % (OJ("a"), Mm))

        def pw(c4):
            ch4 = [c3.H, c4.H]
            L4 = lambda lab, st: up(p, lab, st, ch4)
            wo = c4.get("w e. _om")
            saw = nnacl_l(p, c4, "suc a", L4(sa3, "suc a e. _om"), "w", wo)
            q1 = c4.st("fveq1d", [L4(ycq, "%s = %s" % (YJ("a"), YJc("a")))], "( %s ` ( suc a +o w ) ) = ( %s ` ( suc a +o w ) )" % (YJ("a"), YJc("a")))
            q2 = fvmpt_at(p, c4, "c", YJc("a"), lambda x: "( %s ` ( suc %s +o %s ) )" % (HH, OJ("a"), x), "( suc a +o w )", saw, p.st("fvex", [], "( %s ` ( suc %s +o ( suc a +o w ) ) ) e. _V" % (HH, OJ("a"))))
            a1 = c4.st("syl3anc", [L4(sO, "suc %s e. _om" % OJ("a")), L4(sa3, "suc a e. _om"), wo, p.st("nnaass", [], "( ( suc %s e. _om /\\ suc a e. _om /\\ w e. _om ) -> ( ( suc %s +o suc a ) +o w ) = ( suc %s +o ( suc a +o w ) ) )" % (OJ("a"), OJ("a"), OJ("a")))],
                       "( ( suc %s +o suc a ) +o w ) = ( suc %s +o ( suc a +o w ) )" % (OJ("a"), OJ("a")))
            a2 = c4.st("eqtr3d", [a1, c4.st("oveq1d", [L4(ssa, "( suc %s +o suc a ) = suc %s" % (OJ("a"), Mm))], "( ( suc %s +o suc a ) +o w ) = ( suc %s +o w )" % (OJ("a"), Mm))], "( suc %s +o ( suc a +o w ) ) = ( suc %s +o w )" % (OJ("a"), Mm))
            q3 = c4.st("fveq2d", [a2], "( %s ` ( suc %s +o ( suc a +o w ) ) ) = ( %s ` ( suc %s +o w ) )" % (HH, OJ("a"), HH, Mm))
            smw = nnacl_l(p, c4, "suc %s" % Mm, L4(L3(sm, "suc %s e. _om" % Mm), "suc %s e. _om" % Mm), "w", wo)
            q4 = fvmpt_at(p, c4, "t'", HH, lambda x: "( %s ` ( %s +o %s ) )" % (X1, Qq, x), "( suc %s +o w )" % Mm, smw, p.st("fvex", [], "( %s ` ( %s +o ( suc %s +o w ) ) ) e. _V" % (X1, Qq, Mm)))
            B = c4.st("eqtrd", [c4.st("eqtrd", [c4.st("eqtrd", [q1, q2], "( %s ` ( suc a +o w ) ) = ( %s ` ( suc %s +o ( suc a +o w ) ) )" % (YJ("a"), HH, OJ("a"))), q3], "( %s ` ( suc a +o w ) ) = ( %s ` ( suc %s +o w ) )" % (YJ("a"), HH, Mm)), q4],
                        "( %s ` ( suc a +o w ) ) = ( %s ` ( %s +o ( suc %s +o w ) ) )" % (YJ("a"), X1, Qq, Mm))
            sQ4 = c4.get("%s e. _om" % Qq)
            qw = nnacl_l(p, c4, Qq, sQ4, "w", wo)
            IFq = lambda x: "( %s ` if ( %s e. %s , %s , ( suc %s +o %s ) ) )" % (X1, x, Qq, x, Mm, x)
            r1 = fvmpt_at(p, c4, "q'", ZZ, IFq, "( %s +o w )" % Qq, qw, p.st("fvex", [], "%s e. _V" % IFq("( %s +o w )" % Qq)))
            nq = c4.st("mpbid", [c4.st("syl2anc", [sQ4, wo, p.st("nnaword1", [], "( ( %s e. _om /\\ w e. _om ) -> %s C_ ( %s +o w ) )" % (Qq, Qq, Qq))], "%s C_ ( %s +o w )" % (Qq, Qq)),
                                 c4.st("syl2anc", [c4.st("syl", [sQ4, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Qq, Qq))], "%s e. On" % Qq), c4.st("syl", [qw, p.st("nnon", [], "( ( %s +o w ) e. _om -> ( %s +o w ) e. On )" % (Qq, Qq))], "( %s +o w ) e. On" % Qq),
                                                   p.st("ontri1", [], "( ( %s e. On /\\ ( %s +o w ) e. On ) -> ( %s C_ ( %s +o w ) <-> -. ( %s +o w ) e. %s ) )" % (Qq, Qq, Qq, Qq, Qq, Qq))], "( %s C_ ( %s +o w ) <-> -. ( %s +o w ) e. %s )" % (Qq, Qq, Qq, Qq))],
                       "-. ( %s +o w ) e. %s" % (Qq, Qq))
            r2 = c4.st("fveq2d", [c4.st("iffalsed", [nq], "if ( ( %s +o w ) e. %s , ( %s +o w ) , ( suc %s +o ( %s +o w ) ) ) = ( suc %s +o ( %s +o w ) )" % (Qq, Qq, Qq, Mm, Qq, Mm, Qq))], "%s = ( %s ` ( suc %s +o ( %s +o w ) ) )" % (IFq("( %s +o w )" % Qq), X1, Mm, Qq))
            sm4 = L4(L3(sm, "suc %s e. _om" % Mm), "suc %s e. _om" % Mm)
            t1 = c4.st("syl3anc", [sQ4, sm4, wo, p.st("nnaass", [], "( ( %s e. _om /\\ suc %s e. _om /\\ w e. _om ) -> ( ( %s +o suc %s ) +o w ) = ( %s +o ( suc %s +o w ) ) )" % (Qq, Mm, Qq, Mm, Qq, Mm))], "( ( %s +o suc %s ) +o w ) = ( %s +o ( suc %s +o w ) )" % (Qq, Mm, Qq, Mm))
            t2 = c4.st("syl3anc", [sm4, sQ4, wo, p.st("nnaass", [], "( ( suc %s e. _om /\\ %s e. _om /\\ w e. _om ) -> ( ( suc %s +o %s ) +o w ) = ( suc %s +o ( %s +o w ) ) )" % (Mm, Qq, Mm, Qq, Mm, Qq))], "( ( suc %s +o %s ) +o w ) = ( suc %s +o ( %s +o w ) )" % (Mm, Qq, Mm, Qq))
            t3 = c4.st("oveq1d", [c4.st("syl2anc", [sQ4, sm4, p.st("nnacom", [], "( ( %s e. _om /\\ suc %s e. _om ) -> ( %s +o suc %s ) = ( suc %s +o %s ) )" % (Qq, Mm, Qq, Mm, Mm, Qq))], "( %s +o suc %s ) = ( suc %s +o %s )" % (Qq, Mm, Mm, Qq))],
                       "( ( %s +o suc %s ) +o w ) = ( ( suc %s +o %s ) +o w )" % (Qq, Mm, Mm, Qq))
            t4 = c4.st("eqtr3d", [t1, c4.st("eqtrd", [t3, t2], "( ( %s +o suc %s ) +o w ) = ( suc %s +o ( %s +o w ) )" % (Qq, Mm, Mm, Qq))], "( %s +o ( suc %s +o w ) ) = ( suc %s +o ( %s +o w ) )" % (Qq, Mm, Mm, Qq))
            C = c4.st("eqtrd", [r1, r2], "( %s ` ( %s +o w ) ) = ( %s ` ( suc %s +o ( %s +o w ) ) )" % (ZZ, Qq, X1, Mm, Qq))
            return c4.st("eqtr4d", [c4.st("eqtrd", [B, c4.st("fveq2d", [t4], "( %s ` ( %s +o ( suc %s +o w ) ) ) = ( %s ` ( suc %s +o ( %s +o w ) ) )" % (X1, Qq, Mm, X1, Mm, Qq))], "( %s ` ( suc a +o w ) ) = ( %s ` ( suc %s +o ( %s +o w ) ) )" % (YJ("a"), X1, Mm, Qq)), C],
                                "( %s ` ( suc a +o w ) ) = ( %s ` ( %s +o w ) )" % (YJ("a"), ZZ, Qq))
        c4 = Ctx(p, (c3.t, "w e. _om"))
        pe = p.st("mpteq2dva", [pw(c4)], "( %s -> %s = %s )" % (c3.H, PARt(YJ("a"), "suc a"), PZZ))
        y1 = c3.st("fveq1d", [ycq], "( %s ` a ) = ( %s ` a )" % (YJ("a"), YJc("a")))
        y2 = fvmpt_at(p, c3, "c", YJc("a"), lambda x: "( %s ` ( suc %s +o %s ) )" % (HH, OJ("a"), x), "a", ao3, p.st("fvex", [], "( %s ` ( suc %s +o a ) ) e. _V" % (HH, OJ("a"))))
        y3 = c3.st("fveq2d", [c3.st("eqtrd", [c3.st("syl2anc", [Oo, ao3, p.st("nnsucadd", [], "( ( %s e. _om /\\ a e. _om ) -> ( suc %s +o a ) = ( %s +o suc a ) )" % (OJ("a"), OJ("a"), OJ("a")))], "( suc %s +o a ) = ( %s +o suc a )" % (OJ("a"), OJ("a"))), osa],
                                             "( suc %s +o a ) = %s" % (OJ("a"), Mm))], "( %s ` ( suc %s +o a ) ) = %s" % (HH, OJ("a"), MO))
        yj = c3.st("eqtrd", [c3.st("eqtrd", [y1, y2], "( %s ` a ) = ( %s ` ( suc %s +o a ) )" % (YJ("a"), HH, OJ("a"))), y3], "( %s ` a ) = %s" % (YJ("a"), MO))
        g3 = c3.st("jca", [mn3, c3.st("3jca", [yD, pe, yj], "( %s e. %s /\\ %s = %s /\\ ( %s ` a ) = %s )" % (YJ("a"), D2, PARt(YJ("a"), "suc a"), PZZ, YJ("a"), MO))], JC("a"))
        r = p.st("rexlimdva", [p.st("ex", [g3], "( %s -> ( ( suc a +o y ) = %s -> %s ) )" % (c3a.H, Mm, JC("a")))], "( %s -> ( E. y e. _om ( suc a +o y ) = %s -> %s ) )" % (c2.H, Mm, JC("a")))
        return c2.st("mpd", [ex, r], JC("a"))
    allj = ral_intro(p, c, "j", "a", Mm, JC, pj)
    c.st("jca", [moc, allj], D3C)
    p.done()



def rt_arith(p, c, f):
    """arithmetic on the recursor's binder counts, and KPS of RTp below NR"""
    g = c.get
    sP, sQ, sM = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm)
    one = c.st("a1i", [p.st("eqeltri", [p.st("df-1o", [], "1o = suc (/)"), p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("peano2", [], "( (/) e. _om -> suc (/) e. _om )")], "suc (/) e. _om")], "1o e. _om")], "1o e. _om")
    sm = c.st("syl", [sM, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
    mq = nnacl_l(p, c, Mm, sM, Qq, sQ)
    smq = c.st("syl", [mq, p.st("peano2", [], "( ( %s +o %s ) e. _om -> suc ( %s +o %s ) e. _om )" % (Mm, Qq, Mm, Qq))], "suc ( %s +o %s ) e. _om" % (Mm, Qq))
    n1 = nnacl_l(p, c, Pp, sP, "suc ( %s +o %s )" % (Mm, Qq), smq)
    n2 = nnacl_l(p, c, Pp, sP, "suc %s" % Mm, sm)
    a1 = c.st("syl2anc", [sM, sQ, p.st("nnasuc", [], "( ( %s e. _om /\\ %s e. _om ) -> %s = suc ( %s +o %s ) )" % (Mm, Qq, MQ_, Mm, Qq))], "%s = suc ( %s +o %s )" % (MQ_, Mm, Qq))
    a2 = c.st("oveq2d", [c.st("suceqd", [a1], "suc %s = suc suc ( %s +o %s )" % (MQ_, Mm, Qq))], "%s = ( %s +o suc suc ( %s +o %s ) )" % (NR, Pp, Mm, Qq))
    a3 = c.st("syl2anc", [sP, smq, p.st("nnasuc", [], "( ( %s e. _om /\\ suc ( %s +o %s ) e. _om ) -> ( %s +o suc suc ( %s +o %s ) ) = suc %s )" % (Pp, Mm, Qq, Pp, Mm, Qq, N1))], "( %s +o suc suc ( %s +o %s ) ) = suc %s" % (Pp, Mm, Qq, N1))
    nrs = c.st("eqtrd", [a2, a3], "%s = suc %s" % (NR, N1))
    a4 = c.st("syl", [c.st("syl", [n1, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (N1, N1))], "%s e. On" % N1), p.st("oa1suc", [], "( %s e. On -> ( %s +o 1o ) = suc %s )" % (N1, N1, N1))], "( %s +o 1o ) = suc %s" % (N1, N1))
    nr1 = c.st("eqtr4d", [nrs, a4], "%s = ( %s +o 1o )" % (NR, N1))
    b1 = c.st("syl2anc", [sM, sQ, p.st("nnsucadd2", [], "( ( %s e. _om /\\ %s e. _om ) -> ( suc %s +o %s ) = suc ( %s +o %s ) )" % (Mm, Qq, Mm, Qq, Mm, Qq))], "( suc %s +o %s ) = suc ( %s +o %s )" % (Mm, Qq, Mm, Qq))
    b2 = c.st("syl3anc", [sP, sm, sQ, p.st("nnaass", [], "( ( %s e. _om /\\ suc %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o ( suc %s +o %s ) ) )" % (Pp, Mm, Qq, N2, Qq, Pp, Mm, Qq))], "( %s +o %s ) = ( %s +o ( suc %s +o %s ) )" % (N2, Qq, Pp, Mm, Qq))
    n12 = c.st("eqtr4d", [c.st("oveq2d", [c.st("eqcomd", [b1], "suc ( %s +o %s ) = ( suc %s +o %s )" % (Mm, Qq, Mm, Qq))], "%s = ( %s +o ( suc %s +o %s ) )" % (N1, Pp, Mm, Qq)), b2], "%s = ( %s +o %s )" % (N1, N2, Qq))
    kp1, _ = rw(p, c, f["kpRT"], KPS(RTp, NR), nr1, NR, "( %s +o 1o )" % N1)
    ss1 = c.st("syl2anc", [n1, one, p.st("nnaword1", [], "( ( %s e. _om /\\ 1o e. _om ) -> %s C_ ( %s +o 1o ) )" % (N1, N1, N1))], "%s C_ ( %s +o 1o )" % (N1, N1))
    kpn1 = kps_le_n(p, c, RTp, N1, "( %s +o 1o )" % N1, None, None, ss1, kp1)
    kpn1b, _ = rw(p, c, kpn1, KPS(RTp, N1), n12, N1, "( %s +o %s )" % (N2, Qq))
    ss2 = c.st("syl2anc", [n2, sQ, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ ( %s +o %s ) )" % (N2, Qq, N2, N2, Qq))], "%s C_ ( %s +o %s )" % (N2, N2, Qq))
    kpn2 = kps_le_n(p, c, RTp, N2, "( %s +o %s )" % (N2, Qq), None, None, ss2, kpn1b)
    return dict(one=one, sm=sm, n1=n1, n2=n2, nrs=nrs, nr1=nr1, n12=n12, kp1=kp1, kpn1=kpn1, kpn2=kpn2)


X0 = "( z' ` (/) )"
D4C = "( %s e. ( %s i^i LW ) /\\ %s = ( %s \" { %s } ) )" % (X0, KIl(MAJs, X1, "S", "U"), KIl(BD(RTp, NR), "z'", "S", "U"), AW(MO, Qq, ZZ), X0)


def gen_kvrd4():
    p = P("kvrd4", "The major premise of a valuation reached through the recursor's binders, in its binder type, and the value of the recursor type's body there.")
    c = Ctx(p, VRD_H)
    g = c.get
    f = rt_facts(p, c)
    a = rt_arith(p, c, f)
    d = kvrd1_at(p, c)
    sS, sP, sQ, sM, sU, xX = g("S e. %s" % D1), g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm), g("U e. %s" % D3), g("z' e. %s" % XTl(RTp, NR, R0, "S", "U"))
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    z0 = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    sn1 = c.st("syl", [a["n1"], p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (N1, N1))], "suc %s e. _om" % N1)
    e0 = c.st("eqtr4d", [c.st("syl", [sn1, p.st("nna0r", [], "( suc %s e. _om -> ( (/) +o suc %s ) = suc %s )" % (N1, N1, N1))], "( (/) +o suc %s ) = suc %s" % (N1, N1)), a["nrs"]], "( (/) +o suc %s ) = %s" % (N1, NR))
    nrom = c.st("eqeltrrd", [c.st("eqcomd", [a["nrs"]], "suc %s = %s" % (N1, NR)), sn1], "%s e. _om" % NR)
    # the major premise
    mj1 = kxtpt_inst(p, c, RTp, f["rtK"], NR, nrom, f["kpRT"], R0, r0, "z'", xX, "(/)", z0, N1, a["n1"], e0)
    Xs = "( w e. _om |-> ( z' ` ( suc (/) +o w ) ) )"
    Xo = "( w e. _om |-> ( z' ` ( 1o +o w ) ) )"
    xq1 = c.st("a1i", [p.st("mpteq2i", [p.st("fveq2i", [p.st("oveq1i", [p.st("eqcomi", [p.st("df-1o", [], "1o = suc (/)")], "suc (/) = 1o")], "( suc (/) +o w ) = ( 1o +o w )")], "( z' ` ( suc (/) +o w ) ) = ( z' ` ( 1o +o w ) )")], "%s = %s" % (Xs, Xo))], "%s = %s" % (Xs, Xo))
    xq2 = c.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = u' -> ( z' ` ( 1o +o w ) ) = ( z' ` ( 1o +o u' ) ) )")], "%s = %s" % (Xo, X1))], "%s = %s" % (Xo, X1))
    xq = c.st("eqtrd", [xq1, xq2], "%s = %s" % (Xs, X1))
    mj2, _ = rw(p, c, mj1, "%s e. ( %s i^i LW )" % (X0, KIl(DM(RTp, N1), Xs, "S", "U")), xq, Xs, X1)
    # BD ( RTp , N1 ) = PMB
    bc = c.st("syl2anc", [c.st("jca", [f["rtK"], a["kpn2"]], "( %s e. KEx /\\ %s )" % (RTp, KPS(RTp, N2))), c.st("jca", [a["n2"], sQ], "( %s e. _om /\\ %s e. _om )" % (N2, Qq)),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s = %s )" % (RTp, KPS(RTp, N2), N2, Qq, BD(BD(RTp, N2), Qq), BD(RTp, "( %s +o %s )" % (N2, Qq))))],
              "%s = %s" % (BD(BD(RTp, N2), Qq), BD(RTp, "( %s +o %s )" % (N2, Qq))))
    bc1 = c.st("eqtr4d", [c.st("fveq2d", [a["n12"]], "%s = %s" % (BD(RTp, N1), BD(RTp, "( %s +o %s )" % (N2, Qq)))), bc], "%s = %s" % (BD(RTp, N1), BD(BD(RTp, N2), Qq)))
    # BD ( RTp , N2 ) = IDXp , as in kvrd1
    sm = a["sm"]
    kpP = kps_le_n(p, c, RTp, Pp, N2, None, None, c.st("syl2anc", [sP, sm, p.st("nnaword1", [], "( ( %s e. _om /\\ suc %s e. _om ) -> %s C_ %s )" % (Pp, Mm, Pp, N2))], "%s C_ %s" % (Pp, N2)), a["kpn2"])
    bq = c.st("syl2anc", [c.st("jca", [f["rtK"], kpP], "( %s e. KEx /\\ %s )" % (RTp, KPS(RTp, Pp))), c.st("jca", [sP, sm], "( %s e. _om /\\ suc %s e. _om )" % (Pp, Mm)),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ suc %s e. _om ) ) -> %s = %s )" % (RTp, KPS(RTp, Pp), Pp, Mm, BD(BD(RTp, Pp), "suc %s" % Mm), BD(RTp, N2)))],
              "%s = %s" % (BD(BD(RTp, Pp), "suc %s" % Mm), BD(RTp, N2)))
    bq2 = c.st("eqtr3d", [bq, c.st("fveq1d", [c.st("fveq2d", [f["bdR"]], "( KBd ` %s ) = ( KBd ` %s )" % (BD(RTp, Pp), PIT))], "%s = %s" % (BD(BD(RTp, Pp), "suc %s" % Mm), BD(PIT, "suc %s" % Mm)))],
               "%s = %s" % (BD(RTp, N2), BD(PIT, "suc %s" % Mm)))
    ks = c.st("syl", [sM, p.st("kbdsuc", [exl(p, MTp), exl(p, CH)], "( %s e. _om -> %s = %s )" % (Mm, BD(PIT, "suc %s" % Mm), BD(CH, Mm)))], "%s = %s" % (BD(PIT, "suc %s" % Mm), BD(CH, Mm)))
    bdN2 = c.st("eqtrd", [c.st("eqtrd", [bq2, ks], "%s = %s" % (BD(RTp, N2), BD(CH, Mm))), f["bdC"]], "%s = %s" % (BD(RTp, N2), IDXp))
    bc2 = c.st("eqtrd", [c.st("eqtrd", [bc1, c.st("fveq1d", [c.st("fveq2d", [bdN2], "( KBd ` %s ) = ( KBd ` %s )" % (BD(RTp, N2), IDXp))], "%s = %s" % (BD(BD(RTp, N2), Qq), BD(IDXp, Qq)))], "%s = %s" % (BD(RTp, N1), BD(IDXp, Qq))), f["bdID"]],
               "%s = %s" % (BD(RTp, N1), PMB))
    o1m, o23m = pi_parts(p, c, PMB, MAJs, BODYs)
    dmm = c.st("eqtrd", [c.st("fveq2d", [c.st("fveq2d", [bc2], "( 2nd ` %s ) = ( 2nd ` %s )" % (BD(RTp, N1), PMB))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(RTp, N1), PMB)), c.st("a1i", [o23m], "( 1st ` ( 2nd ` %s ) ) = %s" % (PMB, MAJs))],
               "%s = %s" % (DM(RTp, N1), MAJs))
    mj3, _ = rw(p, c, mj2, "%s e. ( %s i^i LW )" % (X0, KIl(DM(RTp, N1), X1, "S", "U")), dmm, DM(RTp, N1), MAJs)
    # BD ( RTp , NR ) = BODYs
    bn = c.st("syl2anc", [c.st("jca", [f["rtK"], a["kpn1"]], "( %s e. KEx /\\ %s )" % (RTp, KPS(RTp, N1))), c.st("jca", [a["n1"], a["one"]], "( %s e. _om /\\ 1o e. _om )" % N1),
                          p.st("kbdcmp", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ 1o e. _om ) ) -> %s = %s )" % (RTp, KPS(RTp, N1), N1, BD(BD(RTp, N1), "1o"), BD(RTp, "( %s +o 1o )" % N1)))],
              "%s = %s" % (BD(BD(RTp, N1), "1o"), BD(RTp, "( %s +o 1o )" % N1)))
    bn1 = c.st("eqtr4d", [c.st("fveq2d", [a["nr1"]], "%s = %s" % (BD(RTp, NR), BD(RTp, "( %s +o 1o )" % N1))), bn], "%s = %s" % (BD(RTp, NR), BD(BD(RTp, N1), "1o")))
    bn2 = c.st("fveq1d", [c.st("fveq2d", [bc2], "( KBd ` %s ) = ( KBd ` %s )" % (BD(RTp, N1), PMB))], "%s = %s" % (BD(BD(RTp, N1), "1o"), BD(PMB, "1o")))
    b1s = p.st("eqtri", [p.st("fveq2i", [p.st("df-1o", [], "1o = suc (/)")], "%s = %s" % (BD(PMB, "1o"), BD(PMB, "suc (/)"))),
                         p.st("ax-mp", [p.st("peano1", [], "(/) e. _om"), p.st("kbdsuc", [exl(p, MAJs), exl(p, BODYs)], "( (/) e. _om -> %s = %s )" % (BD(PMB, "suc (/)"), BD(BODYs, "(/)")))], "%s = %s" % (BD(PMB, "suc (/)"), BD(BODYs, "(/)")))],
               "%s = %s" % (BD(PMB, "1o"), BD(BODYs, "(/)")))
    QMo = c.st("syl", [nnacl_l(p, c, Qq, sQ, Mm, sM), p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (Qq, Mm, QM))], "%s e. _om" % QM)
    hK = c.st("syl", [QMo, p.st("kexbv", [], "( %s e. _om -> <. (/) , %s >. e. KEx )" % (QM, QM))], "<. (/) , %s >. e. KEx" % QM)
    baK = c.st("syl3anc", [hK, sQ, a["one"], p.st("kbaex", [], "( ( <. (/) , %s >. e. KEx /\\ %s e. _om /\\ 1o e. _om ) -> %s e. KEx )" % (QM, Qq, BAQ))], "%s e. KEx" % BAQ)
    b0K = c.st("syl", [z0, p.st("kexbv", [], "( (/) e. _om -> <. (/) , (/) >. e. KEx )")], "<. (/) , (/) >. e. KEx")
    BIN = "( %s e. KEx /\\ <. 4o , <. %s , <. (/) , (/) >. >. >. e. KEx /\\ <. 5o , <. %s , <. (/) , (/) >. >. >. e. KEx )" % (BODYs, BAQ, BAQ)
    boK = c.st("simp1d", [c.st("syl2anc", [baK, b0K, p.st("kexbin", [], "( ( %s e. KEx /\\ <. (/) , (/) >. e. KEx ) -> %s )" % (BAQ, BIN))], BIN)], "%s e. KEx" % BODYs)
    bdNR = c.st("eqtrd", [c.st("eqtrd", [c.st("eqtrd", [bn1, bn2], "%s = %s" % (BD(RTp, NR), BD(PMB, "1o"))), c.st("a1i", [b1s], "%s = %s" % (BD(PMB, "1o"), BD(BODYs, "(/)")))], "%s = %s" % (BD(RTp, NR), BD(BODYs, "(/)"))),
                          c.st("syl", [boK, p.st("kbd0", [], "( %s e. KEx -> %s = %s )" % (BODYs, BD(BODYs, "(/)"), BODYs))], "%s = %s" % (BD(BODYs, "(/)"), BODYs))], "%s = %s" % (BD(RTp, NR), BODYs))
    # the body's value
    xD = c.st("simpld", [xtshr_g(p, c, RTp, f["rtK"], NR, nrom, f["kpRT"], R0, r0, "z'", xX, "S", sS, "U", sU)], "z' e. %s" % D2)
    WX = W("S", "z'", "U")
    SXU = "( S e. %s /\\ z' e. %s /\\ U e. %s )" % (D1, D2, D3)
    sxu = c.st("3jca", [sS, xD, sU], SXU)
    v1 = c.st("syl", [sxu, p.st("kiat", [exl(p, BAQ), p.st("opex", [], "<. (/) , (/) >. e. _V")], "( %s -> %s = ( %s \" { %s } ) )" % (SXU, KI(BODYs, WX), KI(BAQ, WX), KI("<. (/) , (/) >.", WX)))],
              "%s = ( %s \" { %s } )" % (KI(BODYs, WX), KI(BAQ, WX), KI("<. (/) , (/) >.", WX)))
    v2 = c.st("syl", [sxu, p.st("kibt", [p.st("0ex", [], "(/) e. _V")], "( %s -> %s = %s )" % (SXU, KI("<. (/) , (/) >.", WX), X0))], "%s = %s" % (KI("<. (/) , (/) >.", WX), X0))
    v3 = kiba_inst(p, c, "<. (/) , %s >." % QM, p.st("opex", [], "<. (/) , %s >. e. _V" % QM), Qq, sQ, "1o", a["one"], "z'", xD)
    v4 = c.st("syl", [sxu, p.st("kibt", [p.st("sucex", [p.st("ovex", [], "( %s +o %s ) e. _V" % (Qq, Mm))], "%s e. _V" % QM)], "( %s -> %s = ( z' ` %s ) )" % (SXU, KI("<. (/) , %s >." % QM, WX), QM))], "%s = ( z' ` %s )" % (KI("<. (/) , %s >." % QM, WX), QM))
    # z' ` QM is the motive
    m1 = fvmpt_at(p, c, "t'", HH, lambda x: "( %s ` ( %s +o %s ) )" % (X1, Qq, x), Mm, sM, p.st("fvex", [], "( %s ` ( %s +o %s ) ) e. _V" % (X1, Qq, Mm)))
    qm_ = nnacl_l(p, c, Qq, sQ, Mm, sM)
    m2 = fvmpt_at(p, c, "u'", X1, lambda x: "( z' ` ( 1o +o %s ) )" % x, "( %s +o %s )" % (Qq, Mm), qm_, p.st("fvex", [], "( z' ` ( 1o +o ( %s +o %s ) ) ) e. _V" % (Qq, Mm)))
    o1q = c.st("eqtrd", [c.st("oveq1d", [c.st("a1i", [p.st("df-1o", [], "1o = suc (/)")], "1o = suc (/)")], "( 1o +o ( %s +o %s ) ) = ( suc (/) +o ( %s +o %s ) )" % (Qq, Mm, Qq, Mm)),
                         c.st("eqtrd", [c.st("syl2anc", [z0, qm_, p.st("nnsucadd2", [], "( ( (/) e. _om /\\ ( %s +o %s ) e. _om ) -> ( suc (/) +o ( %s +o %s ) ) = suc ( (/) +o ( %s +o %s ) ) )" % (Qq, Mm, Qq, Mm, Qq, Mm))],
                                                 "( suc (/) +o ( %s +o %s ) ) = suc ( (/) +o ( %s +o %s ) )" % (Qq, Mm, Qq, Mm)),
                                        c.st("suceqd", [c.st("syl", [qm_, p.st("nna0r", [], "( ( %s +o %s ) e. _om -> ( (/) +o ( %s +o %s ) ) = ( %s +o %s ) )" % (Qq, Mm, Qq, Mm, Qq, Mm))], "( (/) +o ( %s +o %s ) ) = ( %s +o %s )" % (Qq, Mm, Qq, Mm))],
                                             "suc ( (/) +o ( %s +o %s ) ) = %s" % (Qq, Mm, QM))], "( suc (/) +o ( %s +o %s ) ) = %s" % (Qq, Mm, QM))],
               "( 1o +o ( %s +o %s ) ) = %s" % (Qq, Mm, QM))
    mo = c.st("eqtrd", [c.st("eqtrd", [m1, m2], "%s = ( z' ` ( 1o +o ( %s +o %s ) ) )" % (MO, Qq, Mm)), c.st("fveq2d", [o1q], "( z' ` ( 1o +o ( %s +o %s ) ) ) = ( z' ` %s )" % (Qq, Mm, QM))], "%s = ( z' ` %s )" % (MO, QM))
    hv = c.st("eqtr4d", [v4, mo], "%s = %s" % (KI("<. (/) , %s >." % QM, WX), MO))
    X1o = "( w e. _om |-> ( z' ` ( 1o +o w ) ) )"
    v5 = c.st("eqtrd", [v3, c.st("syl", [hv, p.st("!cong", [], "( %s = %s -> %s = %s )" % (KI("<. (/) , %s >." % QM, WX), MO, AW(KI("<. (/) , %s >." % QM, WX), Qq, X1o), AW(MO, Qq, X1o)))],
                                  "%s = %s" % (AW(KI("<. (/) , %s >." % QM, WX), Qq, X1o), AW(MO, Qq, X1o)))], "%s = %s" % (KI(BAQ, WX), AW(MO, Qq, X1o)))
    v6 = c.st("eqtrd", [v5, c.st("syl", [xq2, p.st("!cong", [], "( %s = %s -> %s = %s )" % (X1o, X1, AW(MO, Qq, X1o), AW(MO, Qq, X1)))], "%s = %s" % (AW(MO, Qq, X1o), AW(MO, Qq, X1)))], "%s = %s" % (KI(BAQ, WX), AW(MO, Qq, X1)))
    # X1 and ZZ agree below Q
    x1D0 = c.st("syl2anc", [xD, a["one"], p.st("kshncl", [], "( ( z' e. %s /\\ 1o e. _om ) -> %s e. %s )" % (D2, X1o, D2))], "%s e. %s" % (X1o, D2))
    x1D = c.st("eqeltrrd", [xq2, x1D0], "%s e. %s" % (X1, D2))
    z2 = c.st("syl", [c.get(tstr(VRD_H)), p.st("kvrd2", [], "( %s -> %s )" % (tstr(VRD_H), D2C))], D2C)
    zK = c.st("simpld", [z2], "%s e. %s" % (ZZ, XTl(KBA, Qq, GGp, "S", "U")))
    zD = c.st("simpld", [xtshr_g(p, c, KBA, f["kbaK"], Qq, sQ, f["kpKBA"], GGp, d["gD"], ZZ, zK, "S", sS, "U", sU)], "%s e. %s" % (ZZ, D2))
    IFq = lambda x: "( %s ` if ( %s e. %s , %s , ( suc %s +o %s ) ) )" % (X1, x, Qq, x, Mm, x)

    def pq(c2):
        bQ = c2.get("b e. %s" % Qq)
        bo = elnn_l(p, c2, "b", bQ, Qq, c2.get("%s e. _om" % Qq))
        r1 = fvmpt_at(p, c2, "q'", ZZ, IFq, "b", bo, p.st("fvex", [], "%s e. _V" % IFq("b")))
        r2 = c2.st("fveq2d", [c2.st("iftrued", [bQ], "if ( b e. %s , b , ( suc %s +o b ) ) = b" % (Qq, Mm))], "%s = ( %s ` b )" % (IFq("b"), X1))
        return c2.st("eqcomd", [c2.st("eqtrd", [r1, r2], "( %s ` b ) = ( %s ` b )" % (ZZ, X1))], "( %s ` b ) = ( %s ` b )" % (X1, ZZ))
    aq = ral_intro(p, c, "o", "b", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (X1, o, ZZ, o), pq)
    awz = kawext_inst(p, c, Qq, sQ, ZZ, zD, MO, c.st("a1i", [p.st("fvex", [], "%s e. _V" % MO)], "%s e. _V" % MO), X1, x1D, aq)
    bv = c.st("fveq1d", [c.st("fveq2d", [bdNR], "( KI ` %s ) = ( KI ` %s )" % (BD(RTp, NR), BODYs))], "%s = %s" % (KIl(BD(RTp, NR), "z'", "S", "U"), KI(BODYs, WX)))
    bv2 = c.st("eqtrd", [bv, v1], "%s = ( %s \" { %s } )" % (KIl(BD(RTp, NR), "z'", "S", "U"), KI(BAQ, WX), KI("<. (/) , (/) >.", WX)))
    bv3 = c.st("eqtrd", [bv2, c.st("imaeq12d", [c.st("eqtrd", [v6, awz], "%s = %s" % (KI(BAQ, WX), AW(MO, Qq, ZZ))), c.st("sneqd", [v2], "{ %s } = { %s }" % (KI("<. (/) , (/) >.", WX), X0))],
                                               "( %s \" { %s } ) = ( %s \" { %s } )" % (KI(BAQ, WX), KI("<. (/) , (/) >.", WX), AW(MO, Qq, ZZ), X0))],
               "%s = ( %s \" { %s } )" % (KIl(BD(RTp, NR), "z'", "S", "U"), AW(MO, Qq, ZZ), X0))
    c.st("jca", [mj3, bv3], D4C)
    p.done()



# ------------------------------------------------------------------ the recursor's value at a reached valuation
NMFj = lambda j: "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (Fs(j), DM(BD(Cs(j), Pp), "k"))
NMIj = lambda j: "A. o e. %s ( ( KNm ` ( %s KAg o ) ) ` Y ) = 1o" % (Qq, Bs(j))
KVCALL = "A. j e. %s ( U ` %s ) = %s" % (Mm, Ks("j"), VC("D", "j", "U"))
NMA = "A. k e. %s ( ( KNm ` %s ) ` Y ) = 1o" % (NN, DM(As, "k"))
NMJ = "A. j e. %s ( %s /\\ %s )" % (Mm, NMFj("j"), NMIj("j"))
UNIF = "A. j e. %s A. k e. %s %s = %s" % (Mm, Pp, DM(Cs("j"), "k"), DM(As, "k"))
FSz = lambda z: FS("D", SGp, "T", z)
HLE = "( ( %s /\\ -. %s = (/) ) -> A. z e. %s A. a e. %s A. b e. %s a = b )" % (PRP, LG, XTl(As, NN, R0, SGp, "T"), FSz("z"), FSz("z"))
UIV = "( U ` %s ) = %s" % (Is, VI("D", "T"))
KVRPT_H = (VRD_H, ((UIV, KVCALL), ("Y e. ~P _om", AGR, NMA), (NMJ, UNIF, HLE)))
FRx = VTd["FR"]
GGx = VT["GG"]
WITx = VT["WIT"]
PGw = lambda w: "( KAt ` <. %s , <. %s , ( 2nd ` %s ) >. >. )" % (MINa("( 1st ` %s )" % w), Fs("( 1st ` %s )" % w), w)
IMG = lambda v: "( %s \" { %s } )" % (AW(MO, Qq, ZZ), v)
FIp = FIfun("D", SGp, "T")
FSZ = FSz(ZZ)
IFI = "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRP, FSZ, FSZ)
assert GGx == "U_ w' e. %s %s" % (WITx, PGw("w'")), (GGx, PGw("w'"))
assert WITx == "if ( %s , %s , { %s } )" % (PRP, FSZ, X0)


def kvrmin_inst(p, c, m, t, labs):
    """kvrmin at J := m , X := t , Z := ZZ , V := YJ(m) , O := MO , G := MINa(m) ; labs: labels in KVRMIN_H's leaf order"""
    sub = lambda x: trep(trep(trep(trep(trep(trep(x, "J", m), "X", t), "Z", ZZ), "V", YJc(m)), "O", MO), "G", MINa(m))
    Ht = KVRMIN_H

    def mp(x):
        return sub(x) if isinstance(x, str) else tuple(mp(y) for y in x)
    Hs = mp(Ht)
    hl = conj_build_l(p, c, Hs, labs)
    CON = sub("%s e. ( %s \" { %s } )" % (AT("G", fJ, "X"), AW("O", Qq, "Z"), CVJ))
    return c.st("syl", [hl, p.st("kvrmin", [], "( %s -> %s )" % (tstr(Hs), CON))], CON), Hs


def conj_build_l(p, c, t, labs):
    it = iter(labs)

    def go(x):
        if isinstance(x, str):
            return next(it)
        ls = [go(y) for y in x]
        return c.st("jca" if len(x) == 2 else "3jca", ls, tstr(x))
    return go(t)


def leaves(t):
    return [t] if isinstance(t, str) else [y for x in t for y in leaves(x)]


def kvrpt_head(p, c):
    """the shared part of kvrpt: facts at a reached valuation z' (context containing KVRPT_H)"""
    g = c.get
    f = rt_facts(p, c)
    d1 = kvrd1_at(p, c)
    sS, sT, sU, sD, sP, sQ, sM = [g(x) for x in ("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3, "D e. _V", "%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. _om" % Mm)]
    gc, uI, kvc, sY, agr, nma, nmj, unif, hle = [g(x) for x in (GC, UIV, KVCALL, "Y e. ~P _om", AGR, NMA, NMJ, UNIF, HLE)]
    sA, kpA = g("%s e. KEx" % As), g(KPS(As, NN))
    H0 = tstr(VRD_H)
    z2 = c.st("syl", [g(H0), p.st("kvrd2", [], "( %s -> %s )" % (H0, D2C))], D2C)
    d3 = c.st("syl", [g(H0), p.st("kvrd3", [], "( %s -> %s )" % (H0, D3C))], D3C)
    d4 = c.st("syl", [g(H0), p.st("kvrd4", [], "( %s -> %s )" % (H0, D4C))], D4C)
    zK, zA = c.st("simpld", [z2], "%s e. %s" % (ZZ, XTl(KBA, Qq, GGp, "S", "U"))), c.st("simprd", [z2], "%s e. %s" % (ZZ, XTl(As, NN, R0, SGp, "U")))
    moc, allj = c.st("simpld", [d3], MOC), c.st("simprd", [d3], "A. j e. %s %s" % (Mm, JC("j")))
    x0m, bveq = c.st("simpld", [d4], "%s e. ( %s i^i LW )" % (X0, KIl(MAJs, X1, "S", "U"))), c.st("simprd", [d4], "%s = %s" % (KIl(BD(RTp, NR), "z'", "S", "U"), IMG(X0)))
    sgd = sgp_d1(p, c, sS)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    nn = nnacl_l(p, c, Pp, sP, Qq, sQ)
    # z at T
    NMH = "( ( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) ) )" % (SGp, D1, R0, D2, D3, D3, As, NN, KPS(As, NN), AGR, NMA)
    nmh = c.st("jca", [c.st("jca", [c.st("jca", [sgd, r0], "( %s e. %s /\\ %s e. %s )" % (SGp, D1, R0, D2)), c.st("jca", [sT, sU], "( T e. %s /\\ U e. %s )" % (D3, D3))], "( ( %s e. %s /\\ %s e. %s ) /\\ ( T e. %s /\\ U e. %s ) )" % (SGp, D1, R0, D2, D3, D3)),
                       c.st("jca", [c.st("3jca", [sA, nn, kpA], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, NN, KPS(As, NN))), c.st("3jca", [sY, agr, nma], "( Y e. ~P _om /\\ %s /\\ %s )" % (AGR, NMA))], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) /\\ ( Y e. ~P _om /\\ %s /\\ %s ) )" % (As, NN, KPS(As, NN), AGR, NMA))], NMH)
    xnm = c.st("syl", [nmh, p.st("kxtnm", [], "( %s -> %s = %s )" % (NMH, XTl(As, NN, R0, SGp, "T"), XTl(As, NN, R0, SGp, "U")))], "%s = %s" % (XTl(As, NN, R0, SGp, "T"), XTl(As, NN, R0, SGp, "U")))
    zT = c.st("eleqtrrd", [zA, xnm], "%s e. %s" % (ZZ, XTl(As, NN, R0, SGp, "T")))
    zD = c.st("simpld", [xtshr_g(p, c, As, sA, NN, nn, kpA, R0, r0, ZZ, zA, SGp, sgd, "U", sU)], "%s e. %s" % (ZZ, D2))
    x1D = c.st("simpld", [xtshr_g(p, c, LA, f["laK"], Qq, sQ, f["kpLA"], HH, d1["hD"], X1, d1["x1L"], "S", sS, "U", sU)], "%s e. %s" % (X1, D2))
    # FI e. FD
    def pg3(c2):
        ch = [c.H, c2.H]
        aM = c2.get("c e. %s" % Mm)
        gca = rsp_at(p, c2, "j'", "c", Mm, GCo, up(p, gc, GC, ch), aM)
        g1 = c2.st("simpld", [gca], "( %s e. KEx /\\ %s e. _om )" % (Cs("c"), Fs("c")))
        cK, fo_ = c2.st("simpld", [g1], "%s e. KEx" % Cs("c")), c2.st("simprd", [g1], "%s e. _om" % Fs("c"))
        NA = "( %s +o %s )" % (Pp, Fs("c"))
        kpc = c2.st("simp2d", [c2.st("simprd", [gca], "( %s e. _om /\\ %s /\\ %s )" % (Ks("c"), KPS(Cs("c"), NA), SPA_(Bs("c"), Qq)))], KPS(Cs("c"), NA))
        sP2 = c2.get("%s e. _om" % Pp)
        kpcP = kps_le_n(p, c2, Cs("c"), Pp, NA, None, None, c2.st("syl2anc", [sP2, fo_, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs("c"), Pp, NA))], "%s C_ %s" % (Pp, NA)), kpc)
        bK = c2.st("syl3anc", [cK, sP2, kpcP, p.st("kbdex", [], "( ( %s e. KEx /\\ %s e. _om /\\ %s ) -> %s e. KEx )" % (Cs("c"), Pp, KPS(Cs("c"), Pp), BD(Cs("c"), Pp)))], "%s e. KEx" % BD(Cs("c"), Pp))
        kb = c2.st("syl2anc", [c2.st("jca", [cK, kpc], "( %s e. KEx /\\ %s )" % (Cs("c"), KPS(Cs("c"), NA))), c2.st("jca", [sP2, fo_], "( %s e. _om /\\ %s e. _om )" % (Pp, Fs("c"))),
                               p.st("kpsbd", [], "( ( ( %s e. KEx /\\ %s ) /\\ ( %s e. _om /\\ %s e. _om ) ) -> %s )" % (Cs("c"), KPS(Cs("c"), NA), Pp, Fs("c"), KPS(BD(Cs("c"), Pp), Fs("c"))))], KPS(BD(Cs("c"), Pp), Fs("c")))
        return c2.st("3jca", [fo_, bK, kb], "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs("c"), BD(Cs("c"), Pp), KPS(BD(Cs("c"), Pp), Fs("c"))))
    g3 = ral_intro(p, c, "o", "c", Mm, lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o))), pg3)
    FDH = "( ( %s e. %s /\\ T e. %s ) /\\ ( ( D e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s ) )" % (SGp, D1, D3, Qq, Mm, G3)
    fiD = c.st("syl", [c.st("jca", [c.st("jca", [sgd, sT], "( %s e. %s /\\ T e. %s )" % (SGp, D1, D3)), c.st("jca", [c.st("3jca", [sD, sQ, sM], "( D e. _V /\\ %s e. _om /\\ %s e. _om )" % (Qq, Mm)), g3], "( ( D e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s )" % (Qq, Mm, G3))], FDH),
                       p.st("kfifd", [], "( %s -> %s e. %s )" % (FDH, FIp, FD))], "%s e. %s" % (FIp, FD))
    # the value of the major premise's type
    CUSp = trep(CUS15, "S", SGp)
    vi1 = c.st("fveq1d", [uI], "( ( U ` %s ) ` %s ) = ( %s ` %s )" % (Is, SGp, VI("D", "T"), SGp))
    vi2 = c.st("syl3anc", [sgd, sD, c.st("elexd", [sT], "T e. _V"), p.st("kvis", [], "( ( %s e. %s /\\ D e. _V /\\ T e. _V ) -> ( %s ` %s ) = %s )" % (SGp, D1, VI("D", "T"), SGp, CUSp))], "( %s ` %s ) = %s" % (VI("D", "T"), SGp, CUSp))
    assert CUSp == CUl(As, NN, FIp, R0, SGp, "T")
    VALm = c.st("eqtrd", [vi1, vi2], "( ( U ` %s ) ` %s ) = %s" % (Is, SGp, CUSp))
    assert Is == "( 1st ` ( 1st ` D ) )"
    qmo = c.st("syl", [nnacl_l(p, c, Qq, sQ, Mm, sM), p.st("peano2", [], "( ( %s +o %s ) e. _om -> %s e. _om )" % (Qq, Mm, QM))], "%s e. _om" % QM)
    IFq = lambda x: "( %s ` if ( %s e. %s , %s , ( suc %s +o %s ) ) )" % (X1, x, Qq, x, Mm, x)

    def pq(c2):
        bQ = c2.get("c e. %s" % Qq)
        bo = elnn_l(p, c2, "c", bQ, Qq, c2.get("%s e. _om" % Qq))
        r1 = fvmpt_at(p, c2, "q'", ZZ, IFq, "c", bo, p.st("fvex", [], "%s e. _V" % IFq("c")))
        r2 = c2.st("fveq2d", [c2.st("iftrued", [bQ], "if ( c e. %s , c , ( suc %s +o c ) ) = c" % (Qq, Mm))], "%s = ( %s ` c )" % (IFq("c"), X1))
        return c2.st("eqcomd", [c2.st("eqtrd", [r1, r2], "( %s ` c ) = ( %s ` c )" % (ZZ, X1))], "( %s ` c ) = ( %s ` c )" % (X1, ZZ))
    aq = ral_intro(p, c, "o", "c", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (X1, o, ZZ, o), pq)

    def pp_(c2):
        ch = [c.H, c2.H]
        bP = c2.get("c e. %s" % Pp)
        bo = elnn_l(p, c2, "c", bP, Pp, c2.get("%s e. _om" % Pp))
        sQ2, sM2 = c2.get("%s e. _om" % Qq), c2.get("%s e. _om" % Mm)
        qmb = nnacl_l(p, c2, QM, up(p, qmo, "%s e. _om" % QM, ch), "c", bo)
        l1 = fvmpt_at(p, c2, "u'", X1, lambda x: "( z' ` ( 1o +o %s ) )" % x, "( %s +o c )" % QM, qmb, p.st("fvex", [], "( z' ` ( 1o +o ( %s +o c ) ) ) e. _V" % QM))
        qb = nnacl_l(p, c2, Qq, sQ2, "c", bo)
        r1 = fvmpt_at(p, c2, "q'", ZZ, IFq, "( %s +o c )" % Qq, qb, p.st("fvex", [], "%s e. _V" % IFq("( %s +o c )" % Qq)))
        nq = c2.st("mpbid", [c2.st("syl2anc", [sQ2, bo, p.st("nnaword1", [], "( ( %s e. _om /\\ c e. _om ) -> %s C_ ( %s +o c ) )" % (Qq, Qq, Qq))], "%s C_ ( %s +o c )" % (Qq, Qq)),
                             c2.st("syl2anc", [c2.st("syl", [sQ2, p.st("nnon", [], "( %s e. _om -> %s e. On )" % (Qq, Qq))], "%s e. On" % Qq), c2.st("syl", [qb, p.st("nnon", [], "( ( %s +o c ) e. _om -> ( %s +o c ) e. On )" % (Qq, Qq))], "( %s +o c ) e. On" % Qq),
                                               p.st("ontri1", [], "( ( %s e. On /\\ ( %s +o c ) e. On ) -> ( %s C_ ( %s +o c ) <-> -. ( %s +o c ) e. %s ) )" % (Qq, Qq, Qq, Qq, Qq, Qq))], "( %s C_ ( %s +o c ) <-> -. ( %s +o c ) e. %s )" % (Qq, Qq, Qq, Qq))],
                   "-. ( %s +o c ) e. %s" % (Qq, Qq))
        r2 = c2.st("fveq2d", [c2.st("iffalsed", [nq], "if ( ( %s +o c ) e. %s , ( %s +o c ) , ( suc %s +o ( %s +o c ) ) ) = ( suc %s +o ( %s +o c ) )" % (Qq, Qq, Qq, Mm, Qq, Mm, Qq))], "%s = ( %s ` ( suc %s +o ( %s +o c ) ) )" % (IFq("( %s +o c )" % Qq), X1, Mm, Qq))
        sm2 = c2.st("syl", [sM2, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Mm, Mm))], "suc %s e. _om" % Mm)
        smqb = nnacl_l(p, c2, "suc %s" % Mm, sm2, "( %s +o c )" % Qq, qb)
        r3 = fvmpt_at(p, c2, "u'", X1, lambda x: "( z' ` ( 1o +o %s ) )" % x, "( suc %s +o ( %s +o c ) )" % (Mm, Qq), smqb, p.st("fvex", [], "( z' ` ( 1o +o ( suc %s +o ( %s +o c ) ) ) ) e. _V" % (Mm, Qq)))
        # QM + c = suc M + ( Q + c )
        qmn = nnacl_l(p, c2, Qq, sQ2, Mm, sM2)
        t1 = c2.st("syl2anc", [qmn, bo, p.st("nnsucadd2", [], "( ( ( %s +o %s ) e. _om /\\ c e. _om ) -> ( suc ( %s +o %s ) +o c ) = suc ( ( %s +o %s ) +o c ) )" % (Qq, Mm, Qq, Mm, Qq, Mm))], "( %s +o c ) = suc ( ( %s +o %s ) +o c )" % (QM, Qq, Mm))
        t2 = c2.st("syl2anc", [sM2, qb, p.st("nnsucadd2", [], "( ( %s e. _om /\\ ( %s +o c ) e. _om ) -> ( suc %s +o ( %s +o c ) ) = suc ( %s +o ( %s +o c ) ) )" % (Mm, Qq, Mm, Qq, Mm, Qq))], "( suc %s +o ( %s +o c ) ) = suc ( %s +o ( %s +o c ) )" % (Mm, Qq, Mm, Qq))
        t3 = c2.st("syl3anc", [sM2, sQ2, bo, p.st("nnaass", [], "( ( %s e. _om /\\ %s e. _om /\\ c e. _om ) -> ( ( %s +o %s ) +o c ) = ( %s +o ( %s +o c ) ) )" % (Mm, Qq, Mm, Qq, Mm, Qq))], "( ( %s +o %s ) +o c ) = ( %s +o ( %s +o c ) )" % (Mm, Qq, Mm, Qq))
        t4 = c2.st("oveq1d", [c2.st("syl2anc", [sQ2, sM2, p.st("nnacom", [], "( ( %s e. _om /\\ %s e. _om ) -> ( %s +o %s ) = ( %s +o %s ) )" % (Qq, Mm, Qq, Mm, Mm, Qq))], "( %s +o %s ) = ( %s +o %s )" % (Qq, Mm, Mm, Qq))], "( ( %s +o %s ) +o c ) = ( ( %s +o %s ) +o c )" % (Qq, Mm, Mm, Qq))
        t5 = c2.st("suceqd", [c2.st("eqtrd", [t4, t3], "( ( %s +o %s ) +o c ) = ( %s +o ( %s +o c ) )" % (Qq, Mm, Mm, Qq))], "suc ( ( %s +o %s ) +o c ) = suc ( %s +o ( %s +o c ) )" % (Qq, Mm, Mm, Qq))
        t6 = c2.st("eqtr4d", [c2.st("eqtrd", [t1, t5], "( %s +o c ) = suc ( %s +o ( %s +o c ) )" % (QM, Mm, Qq)), t2], "( %s +o c ) = ( suc %s +o ( %s +o c ) )" % (QM, Mm, Qq))
        l2 = c2.st("fveq2d", [c2.st("oveq2d", [t6], "( 1o +o ( %s +o c ) ) = ( 1o +o ( suc %s +o ( %s +o c ) ) )" % (QM, Mm, Qq))], "( z' ` ( 1o +o ( %s +o c ) ) ) = ( z' ` ( 1o +o ( suc %s +o ( %s +o c ) ) ) )" % (QM, Mm, Qq))
        e = c2.st("eqtrd", [l1, l2], "( %s ` ( %s +o c ) ) = ( z' ` ( 1o +o ( suc %s +o ( %s +o c ) ) ) )" % (X1, QM, Mm, Qq))
        rr = c2.st("eqtrd", [c2.st("eqtrd", [r1, r2], "( %s ` ( %s +o c ) ) = ( %s ` ( suc %s +o ( %s +o c ) ) )" % (ZZ, Qq, X1, Mm, Qq)), r3], "( %s ` ( %s +o c ) ) = ( z' ` ( 1o +o ( suc %s +o ( %s +o c ) ) ) )" % (ZZ, Qq, Mm, Qq))
        return c2.st("eqtr4d", [e, rr], "( %s ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (X1, QM, ZZ, Qq))
    ap = ral_intro(p, c, "o", "c", Pp, lambda o: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (X1, QM, o, ZZ, Qq, o), pp_)

    def kvapp_at(R, Rl, K, Kl, a1l, a2l, OUTt):
        Ht = (("S e. %s" % D1, "U e. %s" % D3, "T e. %s" % D3),
              ("( ( U ` ( 1st ` ( 1st ` D ) ) ) ` %s ) = %s" % (SGp, CUSp), ("%s e. _om" % Pp, "%s e. _om" % Qq, "%s e. KEx" % As), (KPS(As, NN), "%s e. %s" % (FIp, FD), "%s e. %s" % (ZZ, XTl(As, NN, R0, SGp, "T")))),
              (("%s e. %s" % (R, D2), "%s e. _om" % K), ("A. o e. %s ( %s ` o ) = ( %s ` o )" % (Qq, R, ZZ), "A. o e. %s ( %s ` ( %s +o o ) ) = ( %s ` ( %s +o o ) )" % (Pp, R, K, ZZ, Qq))))
        hl = conj_build_l(p, c, Ht, [sS, sU, sT, VALm, sP, sQ, sA, kpA, fiD, zT, Rl, Kl, a1l, a2l])
        return c.st("syl", [hl, p.st("kvapp", [], "( %s -> %s = ( %s ` %s ) )" % (tstr(Ht), KIl(OUTt, R, "S", "U"), FIp, ZZ))], "%s = ( %s ` %s )" % (KIl(OUTt, R, "S", "U"), FIp, ZZ))
    assert MAJs == OUT("( 1st ` D )", Pp, Qq, QM) and MAJ2s == OUT("( 1st ` D )", Pp, Qq, Qq)
    mjv = kvapp_at(X1, x1D, QM, qmo, aq, ap, MAJs)
    aqz = ral_intro(p, c, "o", "c", Qq, lambda o: "( %s ` %s ) = ( %s ` %s )" % (ZZ, o, ZZ, o), lambda c2: c2.st("a1i", [p.st("eqid", [], "( %s ` c ) = ( %s ` c )" % (ZZ, ZZ))], "( %s ` c ) = ( %s ` c )" % (ZZ, ZZ)))

    apz = ral_intro(p, c, "o", "c", Pp, lambda o: "( %s ` ( %s +o %s ) ) = ( %s ` ( %s +o %s ) )" % (ZZ, Qq, o, ZZ, Qq, o), lambda c2: c2.st("a1i", [p.st("eqid", [], "( %s ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (ZZ, Qq, ZZ, Qq))], "( %s ` ( %s +o c ) ) = ( %s ` ( %s +o c ) )" % (ZZ, Qq, ZZ, Qq)))
    mj2v = kvapp_at(ZZ, zD, Qq, sQ, aqz, apz, MAJ2s)
    FVz = "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRP, FSz("z"), FSz("z"))
    assert FIp == "( z e. %s |-> %s )" % (D2, FVz)
    fiz = fvmpt_at(p, c, "z", FIp, lambda z: "if ( %s , if ( %s = (/) , (/) , 1o ) , %s )" % (PRP, FSz(z), FSz(z)), ZZ, zD,
                   p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % FSZ), p.st("fvex", [], "%s e. _V" % FSZ)], "%s e. _V" % IFI), dom=D2)
    x0I = c.st("eleqtrd", [c.st("elin1d", [x0m], "%s e. %s" % (X0, KIl(MAJs, X1, "S", "U"))), c.st("eqtrd", [mjv, fiz], "%s = %s" % (KIl(MAJs, X1, "S", "U"), IFI))], "%s e. %s" % (X0, IFI))
    x0L = c.st("elin2d", [x0m], "%s e. LW" % X0)
    # each field tuple of the former, through the minor premise of its constructor
    FB = FSbody("D", SGp, "T", ZZ)
    BOD = FB[len("LamL o e. %s " % Mm):]
    Bm = lambda m: trep(BOD, "o", m)
    fsv = c.st("syl2anc", [c.st("jca", [sD, c.st("elexd", [sgd], "%s e. _V" % SGp)], "( D e. _V /\\ %s e. _V )" % SGp), c.st("jca", [c.st("elexd", [sT], "T e. _V"), c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % ZZ)], "%s e. _V" % ZZ)], "( T e. _V /\\ %s e. _V )" % ZZ),
                           p.st("kfsval", [], "( ( ( D e. _V /\\ %s e. _V ) /\\ ( T e. _V /\\ %s e. _V ) ) -> %s = %s )" % (SGp, ZZ, FSZ, FB))], "%s = %s" % (FSZ, FB))
    UU = "U_ o e. %s ( { o } X. %s )" % (Mm, BOD)
    pzA, _ = kparxt2_inst(p, c, As, sA, Pp, sP, Qq, sQ, kpA, R0, r0, ZZ, zA, SGp, sgd, "U", sU)
    TGT = lambda w: "%s e. %s" % (PGw(w), IMG("if ( %s , (/) , %s )" % (PRP, w)))

    def pw(c2):
        ch2 = [c.H, c2.H]
        L2 = lambda lab, st: up(p, lab, st, ch2)
        eF = c2.get("e e. %s" % FSZ)
        e1 = c2.st("eleqtrd", [c2.st("eleqtrd", [eF, L2(fsv, "%s = %s" % (FSZ, FB))], "e e. %s" % FB), c2.st("a1i", [p.st("df-laml", [], "%s = %s" % (FB, UU))], "%s = %s" % (FB, UU))], "e e. %s" % UU)
        e2 = c2.st("sylib", [e1, p.st("eliun", [], "( e e. %s <-> E. o e. %s e e. ( { o } X. %s ) )" % (UU, Mm, BOD))], "E. o e. %s e e. ( { o } X. %s )" % (Mm, BOD))
        e3 = c2.st("sylib", [e2, p.st("cbvrexvw", [p.st("!cong", [], "( o = m -> ( e e. ( { o } X. %s ) <-> e e. ( { m } X. %s ) ) )" % (BOD, Bm("m")))], "( E. o e. %s e e. ( { o } X. %s ) <-> E. m e. %s e e. ( { m } X. %s ) )" % (Mm, BOD, Mm, Bm("m")))],
                     "E. m e. %s e e. ( { m } X. %s )" % (Mm, Bm("m")))
        c3 = Ctx(p, (c2.t, "m e. %s" % Mm))
        EB = "E. y e. %s e = <. m , y >." % Bm("m")
        e4 = c3.st("a1i", [p.st("ax-mp", [p.st("vex", [], "m e. _V"), p.st("elsnxp", [], "( m e. _V -> ( e e. ( { m } X. %s ) <-> %s ) )" % (Bm("m"), EB))], "( e e. ( { m } X. %s ) <-> %s )" % (Bm("m"), EB))], "( e e. ( { m } X. %s ) <-> %s )" % (Bm("m"), EB))
        ET = "E. t e. %s e = <. m , t >." % Bm("m")
        e5 = c3.st("a1i", [p.st("cbvrexvw", [p.st("!cong", [], "( y = t -> ( e = <. m , y >. <-> e = <. m , t >. ) )")], "( %s <-> %s )" % (EB, ET))], "( %s <-> %s )" % (EB, ET))
        c4a = Ctx(p, (c3.t, "t e. %s" % Bm("m")))
        c4 = Ctx(p, (c4a.t, "e = <. m , t >."))
        ch4 = [c.H, c2.H, c3.H, c4a.H, c4.H]
        L4 = lambda lab, st: up(p, lab, st, ch4)
        mM = up(p, c3.get("m e. %s" % Mm), "m e. %s" % Mm, [c3.H, c4a.H, c4.H])
        tB = up(p, c4a.get("t e. %s" % Bm("m")), "t e. %s" % Bm("m"), [c4a.H, c4.H])
        eq = c4.get("e = <. m , t >.")
        gcm = rsp_at(p, c4, "j'", "m", Mm, GCo, L4(gc, GC), mM)
        kvm = rsp_at(p, c4, "j", "m", Mm, lambda j: "( U ` %s ) = %s" % (Ks(j), VC("D", j, "U")), L4(kvc, KVCALL), mM)
        nmm = rsp_at(p, c4, "j", "m", Mm, lambda j: "( %s /\\ %s )" % (NMFj(j), NMIj(j)), L4(nmj, NMJ), mM)
        unm = rsp_at(p, c4, "j", "m", Mm, lambda j: "A. k e. %s %s = %s" % (Pp, DM(Cs(j), "k"), DM(As, "k")), L4(unif, UNIF), mM)
        jcm = rsp_at(p, c4, "j", "m", Mm, JC, L4(allj, "A. j e. %s %s" % (Mm, JC("j"))), mM)
        g1 = c4.st("simpld", [gcm], "( %s e. KEx /\\ %s e. _om )" % (Cs("m"), Fs("m")))
        cK, fom = c4.st("simpld", [g1], "%s e. KEx" % Cs("m")), c4.st("simprd", [g1], "%s e. _om" % Fs("m"))
        NA = "( %s +o %s )" % (Pp, Fs("m"))
        kpc = c4.st("simp2d", [c4.st("simprd", [gcm], "( %s e. _om /\\ %s /\\ %s )" % (Ks("m"), KPS(Cs("m"), NA), SPA_(Bs("m"), Qq)))], KPS(Cs("m"), NA))
        sP4 = c4.get("%s e. _om" % Pp)
        kpcP = kps_le_n(p, c4, Cs("m"), Pp, NA, None, None, c4.st("syl2anc", [sP4, fom, p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Fs("m"), Pp, NA))], "%s C_ %s" % (Pp, NA)), kpc)
        kpAP = kps_le_n(p, c4, As, Pp, NN, None, None, c4.st("syl2anc", [sP4, c4.get("%s e. _om" % Qq), p.st("nnaword1", [], "( ( %s e. _om /\\ %s e. _om ) -> %s C_ %s )" % (Pp, Qq, Pp, NN))], "%s C_ %s" % (Pp, NN)), c4.get(KPS(As, NN)))
        xq = kxtdm_inst(p, c4, Cs("m"), cK, As, c4.get("%s e. KEx" % As), Pp, sP4, kpcP, kpAP, unm, R0, L4(r0, "%s e. %s" % (R0, D2)), s=SGp, sl=L4(sgd, "%s e. %s" % (SGp, D1)), t="U")
        pzC = c4.st("eleqtrrd", [L4(pzA, "%s e. %s" % (PZZ, XTl(As, Pp, R0, SGp, "U"))), xq], "%s e. %s" % (PZZ, XTl(Cs("m"), Pp, R0, SGp, "U")))
        yq = c4.st("a1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = c -> ( %s ` ( suc %s +o w ) ) = ( %s ` ( suc %s +o c ) ) )" % (HH, OJ("m"), HH, OJ("m")))], "%s = %s" % (YJ("m"), YJc("m")))], "%s = %s" % (YJ("m"), YJc("m")))
        jy1, jy2 = c4.st("simpld", [jcm], "%s e. %s" % (MINa("m"), KIl(MNkk("m"), YJ("m"), "S", "U"))), c4.st("simprd", [jcm], "( %s e. %s /\\ %s = %s /\\ ( %s ` m ) = %s )" % (YJ("m"), D2, PARt(YJ("m"), "suc m"), PZZ, YJ("m"), MO))
        jc1, _ = rw(p, c4, jy1, "%s e. %s" % (MINa("m"), KIl(MNkk("m"), YJ("m"), "S", "U")), yq, YJ("m"), YJc("m"))
        yD1, _ = rw(p, c4, c4.st("simp1d", [jy2], "%s e. %s" % (YJ("m"), D2)), "%s e. %s" % (YJ("m"), D2), yq, YJ("m"), YJc("m"))
        yA1, _ = rw(p, c4, c4.st("simp3d", [jy2], "( %s ` m ) = %s" % (YJ("m"), MO)), "( %s ` m ) = %s" % (YJ("m"), MO), yq, YJ("m"), YJc("m"))
        pq_ = p.st("mpteq2i", [p.st("fveq1i", [p.st("cbvmptv", [p.st("!cong", [], "( w = c -> ( %s ` ( suc %s +o w ) ) = ( %s ` ( suc %s +o c ) ) )" % (HH, OJ("m"), HH, OJ("m")))], "%s = %s" % (YJ("m"), YJc("m")))],
                                                 "( %s ` ( suc m +o w ) ) = ( %s ` ( suc m +o w ) )" % (YJ("m"), YJc("m")))], "%s = %s" % (PARt(YJ("m"), "suc m"), PARt(YJc("m"), "suc m")))
        yP1 = c4.st("eqtr3d", [c4.st("a1i", [pq_], "%s = %s" % (PARt(YJ("m"), "suc m"), PARt(YJc("m"), "suc m"))), c4.st("simp2d", [jy2], "%s = %s" % (PARt(YJ("m"), "suc m"), PZZ))], "%s = %s" % (PARt(YJc("m"), "suc m"), PZZ))
        labs = [c4.get("S e. %s" % D1), c4.get("T e. %s" % D3), c4.get("U e. %s" % D3), c4.get("D e. _V"), sP4, c4.get("%s e. _om" % Qq), c4.get("%s e. _om" % Mm), mM,
                gcm, kvm, c4.get("Y e. ~P _om"), c4.get(AGR), c4.st("simpld", [nmm], NMFj("m")), c4.st("simprd", [nmm], NMIj("m")),
                L4(zD, "%s e. %s" % (ZZ, D2)), pzC, yD1, yP1, yA1,
                jc1, tB]
        km, Hs = kvrmin_inst(p, c4, "m", "t", labs)
        assert leaves(Hs)[-1] == "t e. %s" % Bm("m"), (leaves(Hs)[-1], Bm("m"))
        kmS = "%s e. %s" % (AT(MINa("m"), Fs("m"), "t"), IMG("if ( %s , (/) , <. m , t >. )" % PRP))
        km2, _ = rw(p, c4, km, kmS, c4.st("eqcomd", [eq], "<. m , t >. = e"), "<. m , t >.", "e")
        f1 = c4.st("eqtrd", [c4.st("fveq2d", [eq], "( 1st ` e ) = ( 1st ` <. m , t >. )"), c4.st("a1i", [p.st("op1st", [p.st("vex", [], "m e. _V"), p.st("vex", [], "t e. _V")], "( 1st ` <. m , t >. ) = m")], "( 1st ` <. m , t >. ) = m")], "( 1st ` e ) = m")
        f2 = c4.st("eqtrd", [c4.st("fveq2d", [eq], "( 2nd ` e ) = ( 2nd ` <. m , t >. )"), c4.st("a1i", [p.st("op2nd", [p.st("vex", [], "m e. _V"), p.st("vex", [], "t e. _V")], "( 2nd ` <. m , t >. ) = t")], "( 2nd ` <. m , t >. ) = t")], "( 2nd ` e ) = t")
        q1, t1 = eq_sub(p, c4, f1, "( 1st ` e )", "m", PGw("e"))
        q2, t2 = eq_sub(p, c4, f2, "( 2nd ` e )", "t", t1)
        assert t2 == AT(MINa("m"), Fs("m"), "t"), (t2,)
        g4 = c4.st("eqeltrd", [c4.st("eqtrd", [q1, q2], "%s = %s" % (PGw("e"), t2)), km2], TGT("e"))
        r4 = p.st("rexlimdva", [p.st("ex", [g4], "( %s -> ( e = <. m , t >. -> %s ) )" % (c4a.H, TGT("e")))], "( %s -> ( %s -> %s ) )" % (c3.H, ET, TGT("e")))
        r3 = c3.st("syld", [c3.st("biimpd", [c3.st("bitrd", [e4, e5], "( e e. ( { m } X. %s ) <-> %s )" % (Bm("m"), ET))], "( e e. ( { m } X. %s ) -> %s )" % (Bm("m"), ET)), r4], "( e e. ( { m } X. %s ) -> %s )" % (Bm("m"), TGT("e")))
        r2 = p.st("rexlimdva", [r3], "( %s -> ( E. m e. %s e e. ( { m } X. %s ) -> %s ) )" % (c2.H, Mm, Bm("m"), TGT("e")))
        return c2.st("mpd", [e3, r2], TGT("e"))
    allw = ral_intro(p, c, "w", "e", FSZ, TGT, pw)
    return locals()


def kvrpt_imx(p, ns, cz, Lz):
    """in a context cz containing KVRPT_H, PRP and LG = (/) : IMG(X0) C_ 1o"""
    IMX = IMG(X0)
    d1, f, fiz, mj2v, moc, x0I, x0L, zD, zK = [ns[k_] for k_ in ("d1", "f", "fiz", "mj2v", "moc", "x0I", "x0L", "zD", "zK")]
    PI2 = "<. 5o , <. %s , %s >. >." % (MAJ2s, SVL)
    piL = cz.st("sselid", [p.st("kexss", [], "KEx C_ LW"), Lz(f["pi2K"], "%s e. KEx" % PI2)], "%s e. LW" % PI2)
    RCb = lambda e, r: "( %s -> A. q e. %s A. z e. %s %s e. %s )" % (KPS(e, Qq), XTl(e, Qq, r, "S", "U"), KIl(RC(e, Qq, PI2), r, "S", "U"), AW("z", Qq, "q"), KIl(PI2, "q", "S", "U"))
    RCc = "( ( S e. %s /\\ U e. %s ) /\\ %s e. LW )" % (D1, D3, PI2)
    sQz = cz.get("%s e. _om" % Qq)
    rc1 = ral2_inst(p, cz, "krcapp", Qq, sQz, RCc, cz.st("jca", [cz.st("jca", [cz.get("S e. %s" % D1), cz.get("U e. %s" % D3)], "( S e. %s /\\ U e. %s )" % (D1, D3)), piL], RCc), "KEx", D2, RCb, KBA, Lz(f["kbaK"], "%s e. KEx" % KBA), GGp, Lz(d1["gD"], "%s e. %s" % (GGp, D2)))
    rc2 = cz.st("mpd", [Lz(f["kpKBA"], KPS(KBA, Qq)), rc1], "A. q e. %s A. z e. %s %s e. %s" % (XTl(KBA, Qq, GGp, "S", "U"), KIl(MTp, GGp, "S", "U"), AW("z", Qq, "q"), KIl(PI2, "q", "S", "U")))
    assert MTp == RC(KBA, Qq, PI2)
    rc3 = rsp_at(p, cz, "q", ZZ, XTl(KBA, Qq, GGp, "S", "U"), lambda q: "A. z e. %s %s e. %s" % (KIl(MTp, GGp, "S", "U"), AW("z", Qq, q), KIl(PI2, q, "S", "U")), rc2, Lz(zK, "%s e. %s" % (ZZ, XTl(KBA, Qq, GGp, "S", "U"))))
    rc4 = rsp_at(p, cz, "z", MO, KIl(MTp, GGp, "S", "U"), lambda z: "%s e. %s" % (AW(z, Qq, ZZ), KIl(PI2, ZZ, "S", "U")), rc3, cz.st("elin1d", [Lz(moc, MOC)], "%s e. %s" % (MO, KIl(MTp, GGp, "S", "U"))))
    WZ = W("S", ZZ, "U")
    SZU = "( S e. %s /\\ %s e. %s /\\ U e. %s )" % (D1, ZZ, D2, D3)
    szu = cz.st("3jca", [cz.get("S e. %s" % D1), Lz(zD, "%s e. %s" % (ZZ, D2)), cz.get("U e. %s" % D3)], SZU)
    PIv = "PiL y e. ( %s i^i LW ) %s" % (KI(MAJ2s, WZ), KIl(SVL, "( %s KCons y )" % ZZ, "S", "U"))
    kf = cz.st("syl", [szu, p.st("kift", [exl(p, MAJ2s), exl(p, SVL)], "( %s -> %s = %s )" % (SZU, KI(PI2, WZ), PIv))], "%s = %s" % (KI(PI2, WZ), PIv))
    rc5 = cz.st("eleqtrd", [rc4, kf], "%s e. %s" % (AW(MO, Qq, ZZ), PIv))
    x0m2 = cz.st("elind", [cz.st("eleqtrrd", [Lz(x0I, "%s e. %s" % (X0, IFI)), cz.st("eqtrd", [Lz(mj2v, "%s = ( %s ` %s )" % (KIl(MAJ2s, ZZ, "S", "U"), FIp, ZZ)), Lz(fiz, "( %s ` %s ) = %s" % (FIp, ZZ, IFI))], "%s = %s" % (KI(MAJ2s, WZ), IFI))],
                                         "%s e. %s" % (X0, KI(MAJ2s, WZ))), Lz(x0L, "%s e. LW" % X0)], "%s e. ( %s i^i LW )" % (X0, KI(MAJ2s, WZ)))
    pa = cz.st("syl2anc", [rc5, x0m2, p.st("pilapp", [p.st("!cong", [], "( y = %s -> %s = %s )" % (X0, KIl(SVL, "( %s KCons y )" % ZZ, "S", "U"), KIl(SVL, "( %s KCons %s )" % (ZZ, X0), "S", "U")))],
                                          "( ( %s e. %s /\\ %s e. ( %s i^i LW ) ) -> %s e. %s )" % (AW(MO, Qq, ZZ), PIv, X0, KI(MAJ2s, WZ), IMX, KIl(SVL, "( %s KCons %s )" % (ZZ, X0), "S", "U")))],
               "%s e. %s" % (IMX, KIl(SVL, "( %s KCons %s )" % (ZZ, X0), "S", "U")))
    zc = cz.st("syl2anc", [Lz(zD, "%s e. %s" % (ZZ, D2)), Lz(x0L, "%s e. LW" % X0), p.st("kconscl", [], "( ( %s e. %s /\\ %s e. LW ) -> ( %s KCons %s ) e. %s )" % (ZZ, D2, X0, ZZ, X0, D2))], "( %s KCons %s ) e. %s" % (ZZ, X0, D2))
    SCU = "( S e. %s /\\ ( %s KCons %s ) e. %s /\\ U e. %s )" % (D1, ZZ, X0, D2, D3)
    assert SVL == "<. 1o , %s >." % VLs
    vlv = p.st("ifex", [p.st("opex", [], "<. (/) , (/) >. e. _V"), p.st("opex", [], "<. 4o , (/) >. e. _V")], "%s e. _V" % VLs)
    ks = cz.st("syl", [cz.st("3jca", [cz.get("S e. %s" % D1), zc, cz.get("U e. %s" % D3)], SCU), p.st("kist", [vlv], "( %s -> %s = ( LSort ` ( ( KEv ` %s ) ` S ) ) )" % (SCU, KIl(SVL, "( %s KCons %s )" % (ZZ, X0), "S", "U"), VLs))],
               "%s = ( LSort ` ( ( KEv ` %s ) ` S ) )" % (KIl(SVL, "( %s KCons %s )" % (ZZ, X0), "S", "U"), VLs))
    v0 = cz.st("iftrued", [cz.get("%s = (/)" % LG)], "%s = <. (/) , (/) >." % VLs)
    ev = cz.st("eqtrd", [cz.st("fveq1d", [cz.st("fveq2d", [v0], "( KEv ` %s ) = ( KEv ` <. (/) , (/) >. )" % VLs)], "( ( KEv ` %s ) ` S ) = ( ( KEv ` <. (/) , (/) >. ) ` S )" % VLs),
                         cz.st("syl", [cz.get("S e. %s" % D1), p.st("kev0v", [], "( S e. %s -> ( ( KEv ` <. (/) , (/) >. ) ` S ) = (/) )" % D1)], "( ( KEv ` <. (/) , (/) >. ) ` S ) = (/)")], "( ( KEv ` %s ) ` S ) = (/)" % VLs)
    ls = cz.st("eqtrd", [cz.st("eqtrd", [ks, cz.st("fveq2d", [ev], "( LSort ` ( ( KEv ` %s ) ` S ) ) = ( LSort ` (/) )" % VLs)], "%s = ( LSort ` (/) )" % KIl(SVL, "( %s KCons %s )" % (ZZ, X0), "S", "U")),
                         cz.st("a1i", [p.st("lsort0", [], "( LSort ` (/) ) = 2o")], "( LSort ` (/) ) = 2o")], "%s = 2o" % KIl(SVL, "( %s KCons %s )" % (ZZ, X0), "S", "U"))
    i2o = cz.st("eleqtrd", [pa, ls], "%s e. 2o" % IMX)
    ion = cz.st("syl2anc", [cz.st("a1i", [p.st("2on", [], "2o e. On")], "2o e. On"), i2o, p.st("onelon", [], "( ( 2o e. On /\\ %s e. 2o ) -> %s e. On )" % (IMX, IMX))], "%s e. On" % IMX)
    i1s = cz.st("eleqtrd", [i2o, cz.st("a1i", [p.st("df-2o", [], "2o = suc 1o")], "2o = suc 1o")], "%s e. suc 1o" % IMX)
    i1 = cz.st("mpbird", [i1s, cz.st("syl2anc", [ion, cz.st("a1i", [p.st("1on", [], "1o e. On")], "1o e. On"), p.st("onsssuc", [], "( ( %s e. On /\\ 1o e. On ) -> ( %s C_ 1o <-> %s e. suc 1o ) )" % (IMX, IMX, IMX))],
                                         "( %s C_ 1o <-> %s e. suc 1o )" % (IMX, IMX))], "%s C_ 1o" % IMX)
    return locals()


def gen_kvrpt():
    p = P("kvrpt", "The value of the recursor's body at a valuation reached through the recursor's binders lies in the recursor type's body there.")
    c = Ctx(p, KVRPT_H)
    ns = kvrpt_head(p, c)
    TGT, allw, bveq, f, g, hle, moc, r0, sM, sP, sQ, sS, sU, x0I, zD, zT = [ns[k_] for k_ in ("TGT", "allw", "bveq", "f", "g", "hle", "moc", "r0", "sM", "sP", "sQ", "sS", "sU", "x0I", "zD", "zT")]
    GOAL = "%s e. %s" % (GGx, IMG(X0))
    IMX = IMG(X0)
    # the type case
    cn = Ctx(p, (c.t, "-. %s" % PRP))
    chn = [c.H, cn.H]
    Ln = lambda lab, st: up(p, lab, st, chn)
    npr = cn.get("-. %s" % PRP)
    wn = cn.st("iffalsed", [npr], "%s = { %s }" % (WITx, X0))
    x0F = cn.st("eleqtrd", [Ln(x0I, "%s e. %s" % (X0, IFI)), cn.st("iffalsed", [npr], "%s = %s" % (IFI, FSZ))], "%s e. %s" % (X0, FSZ))
    gn1 = cn.st("iuneq1d", [wn], "%s = U_ w' e. { %s } %s" % (GGx, X0, PGw("w'")))
    gn2 = cn.st("a1i", [p.st("iunxsn", [p.st("fvex", [], "%s e. _V" % X0), p.st("!cong", [], "( w' = %s -> %s = %s )" % (X0, PGw("w'"), PGw(X0)))], "U_ w' e. { %s } %s = %s" % (X0, PGw("w'"), PGw(X0)))], "U_ w' e. { %s } %s = %s" % (X0, PGw("w'"), PGw(X0)))
    tn = rsp_at(p, cn, "w", X0, FSZ, TGT, Ln(allw, "A. w e. %s %s" % (FSZ, TGT("w"))), x0F)
    tn2, _ = rw(p, cn, tn, TGT(X0), cn.st("iffalsed", [npr], "if ( %s , (/) , %s ) = %s" % (PRP, X0, X0)), "if ( %s , (/) , %s )" % (PRP, X0), X0)
    gN = cn.st("eqeltrd", [cn.st("eqtrd", [gn1, gn2], "%s = %s" % (GGx, PGw(X0))), tn2], GOAL)
    # the Prop case
    cp = Ctx(p, (c.t, PRP))
    chp = [c.H, cp.H]
    Lp = lambda lab, st: up(p, lab, st, chp)
    pr = cp.get(PRP)
    wp = cp.st("iftrued", [pr], "%s = %s" % (WITx, FSZ))
    IF2 = "if ( %s = (/) , (/) , 1o )" % FSZ
    x0p = cp.st("eleqtrd", [Lp(x0I, "%s e. %s" % (X0, IFI)), cp.st("iftrued", [pr], "%s = %s" % (IFI, IF2))], "%s e. %s" % (X0, IF2))
    ce = Ctx(p, (cp.t, "%s = (/)" % FSZ))
    e0 = ce.st("eleqtrd", [up(p, x0p, "%s e. %s" % (X0, IF2), [cp.H, ce.H]), ce.st("iftrued", [ce.get("%s = (/)" % FSZ)], "%s = (/)" % IF2)], "%s e. (/)" % X0)
    ne = p.st("pm2.65da", [e0, ce.st("a1i", [p.st("noel", [], "-. %s e. (/)" % X0)], "-. %s e. (/)" % X0)], "( %s -> -. %s = (/) )" % (cp.H, FSZ))
    x01 = cp.st("eleqtrd", [x0p, cp.st("iffalsed", [ne], "%s = 1o" % IF2)], "%s e. 1o" % X0)
    x00 = cp.st("sylib", [x01, p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (X0, X0))], "%s = (/)" % X0)
    TX = lambda w: "%s e. %s" % (PGw(w), IMX)

    def px(c2):
        t1 = rsp_at(p, c2, "w", "e", FSZ, TGT, up(p, allw, "A. w e. %s %s" % (FSZ, TGT("w")), [c.H, cp.H, c2.H]), c2.get("e e. %s" % FSZ))
        q = c2.st("eqtr4d", [c2.st("iftrued", [up(p, pr, PRP, [cp.H, c2.H])], "if ( %s , (/) , e ) = (/)" % PRP), up(p, x00, "%s = (/)" % X0, [cp.H, c2.H])], "if ( %s , (/) , e ) = %s" % (PRP, X0))
        return rw(p, c2, t1, TGT("e"), q, "if ( %s , (/) , e )" % PRP, X0)[0]
    allx = ral_intro(p, cp, "w", "e", FSZ, TX, px)
    nz = cp.st("neqned", [ne], "%s =/= (/)" % FSZ)
    exa = cp.st("sylib", [nz, p.st("n0", [], "( %s =/= (/) <-> E. d d e. %s )" % (FSZ, FSZ))], "E. d d e. %s" % FSZ)
    # large elimination: a subsingleton
    cl = Ctx(p, (cp.t, "-. %s = (/)" % LG))
    chl = [c.H, cp.H, cl.H]
    ss0 = cl.st("mpd", [cl.st("jca", [up(p, pr, PRP, [cp.H, cl.H]), cl.get("-. %s = (/)" % LG)], "( %s /\\ -. %s = (/) )" % (PRP, LG)), up(p, hle, HLE, chl)],
                "A. z e. %s A. a e. %s A. b e. %s a = b" % (XTl(As, NN, R0, SGp, "T"), FSz("z"), FSz("z")))
    ss1 = rsp_at(p, cl, "z", ZZ, XTl(As, NN, R0, SGp, "T"), lambda z: "A. a e. %s A. b e. %s a = b" % (FSz(z), FSz(z)), ss0, up(p, zT, "%s e. %s" % (ZZ, XTl(As, NN, R0, SGp, "T")), chl))
    cla = Ctx(p, (cl.t, "d e. %s" % FSZ))
    chla = chl + [cla.H]
    aF = cla.get("d e. %s" % FSZ)

    def pca(c3):
        s1 = rsp_at(p, c3, "a", "c", FSZ, lambda a: "A. b e. %s %s = b" % (FSZ, a), up(p, ss1, "A. a e. %s A. b e. %s a = b" % (FSZ, FSZ), [cl.H, cla.H, c3.H]), c3.get("c e. %s" % FSZ))
        return rsp_at(p, c3, "b", "d", FSZ, lambda b: "c = %s" % b, s1, up(p, aF, "d e. %s" % FSZ, [cla.H, c3.H]))
    alla = ral_intro(p, cla, "c", "c", FSZ, lambda x: "%s = d" % x, pca)
    sn = cla.st("mpbird", [alla, cla.st("syl", [up(p, nz, "%s =/= (/)" % FSZ, [cp.H, cl.H, cla.H]), p.st("eqsn", [], "( %s =/= (/) -> ( %s = { d } <-> A. c e. %s c = d ) )" % (FSZ, FSZ, FSZ))], "( %s = { d } <-> A. c e. %s c = d )" % (FSZ, FSZ))], "%s = { d }" % FSZ)
    gl1 = cla.st("eqtrd", [cla.st("iuneq1d", [up(p, wp, "%s = %s" % (WITx, FSZ), [cp.H, cl.H, cla.H])], "%s = U_ w' e. %s %s" % (GGx, FSZ, PGw("w'"))), cla.st("iuneq1d", [sn], "U_ w' e. %s %s = U_ w' e. { d } %s" % (FSZ, PGw("w'"), PGw("w'")))],
                      "%s = U_ w' e. { d } %s" % (GGx, PGw("w'")))
    gl2 = cla.st("a1i", [p.st("iunxsn", [p.st("vex", [], "d e. _V"), p.st("!cong", [], "( w' = d -> %s = %s )" % (PGw("w'"), PGw("d")))], "U_ w' e. { d } %s = %s" % (PGw("w'"), PGw("d")))], "U_ w' e. { d } %s = %s" % (PGw("w'"), PGw("d")))
    ta = rsp_at(p, cla, "w", "d", FSZ, TX, up(p, allx, "A. w e. %s %s" % (FSZ, TX("w")), [cp.H, cl.H, cla.H]), aF)
    gla = cla.st("eqeltrd", [cla.st("eqtrd", [gl1, gl2], "%s = %s" % (GGx, PGw("d"))), ta], GOAL)
    gL = cl.st("mpd", [up(p, exa, "E. d d e. %s" % FSZ, [cp.H, cl.H]), p.st("exlimdv", [p.st("ex", [gla], "( %s -> ( d e. %s -> %s ) )" % (cl.H, FSZ, GOAL))], "( %s -> ( E. d d e. %s -> %s ) )" % (cl.H, FSZ, GOAL))], GOAL)
    # small elimination: the motive lands in Prop
    cz = Ctx(p, (cp.t, "%s = (/)" % LG))
    chz = [c.H, cp.H, cz.H]
    Lz = lambda lab, st: up(p, lab, st, chz)
    im = kvrpt_imx(p, ns, cz, Lz)
    i1 = im["i1"]
    czw = Ctx(p, (cz.t, "w' e. %s" % FSZ))
    tw = rsp_at(p, czw, "w", "w'", FSZ, TX, up(p, allx, "A. w e. %s %s" % (FSZ, TX("w")), [cp.H, cz.H, czw.H]), czw.get("w' e. %s" % FSZ))
    tw0 = czw.st("sylib", [czw.st("sseldd", [up(p, i1, "%s C_ 1o" % IMX, [cz.H, czw.H]), tw], "%s e. 1o" % PGw("w'")), p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (PGw("w'"), PGw("w'")))], "%s = (/)" % PGw("w'"))
    gz1 = cz.st("eqtrd", [cz.st("eqtrd", [cz.st("iuneq1d", [up(p, wp, "%s = %s" % (WITx, FSZ), [cp.H, cz.H])], "%s = U_ w' e. %s %s" % (GGx, FSZ, PGw("w'"))), p.st("iuneq2dv", [tw0], "( %s -> U_ w' e. %s %s = U_ w' e. %s (/) )" % (cz.H, FSZ, PGw("w'"), FSZ))],
                                  "%s = U_ w' e. %s (/)" % (GGx, FSZ)), cz.st("a1i", [p.st("iun0", [], "U_ w' e. %s (/) = (/)" % FSZ)], "U_ w' e. %s (/) = (/)" % FSZ)], "%s = (/)" % GGx)
    cza = Ctx(p, (cz.t, "d e. %s" % FSZ))
    ta2 = rsp_at(p, cza, "w", "d", FSZ, TX, up(p, allx, "A. w e. %s %s" % (FSZ, TX("w")), [cp.H, cz.H, cza.H]), cza.get("d e. %s" % FSZ))
    ta0 = cza.st("sylib", [cza.st("sseldd", [up(p, i1, "%s C_ 1o" % IMX, [cz.H, cza.H]), ta2], "%s e. 1o" % PGw("d")), p.st("el1o", [], "( %s e. 1o <-> %s = (/) )" % (PGw("d"), PGw("d")))], "%s = (/)" % PGw("d"))
    e0a = cza.st("eqeltrrd", [ta0, ta2], "(/) e. %s" % IMX)
    e0z = cz.st("mpd", [up(p, exa, "E. d d e. %s" % FSZ, [cp.H, cz.H]), p.st("exlimdv", [p.st("ex", [e0a], "( %s -> ( d e. %s -> (/) e. %s ) )" % (cz.H, FSZ, IMX))], "( %s -> ( E. d d e. %s -> (/) e. %s ) )" % (cz.H, FSZ, IMX))], "(/) e. %s" % IMX)
    gZ = cz.st("eqeltrd", [gz1, e0z], GOAL)
    gP = p.st("pm2.61dan", [gZ, gL], "( %s -> %s )" % (cp.H, GOAL))
    gg = p.st("pm2.61dan", [gP, gN], "( %s -> %s )" % (c.H, GOAL))
    # the value
    mL = c.st("elin2d", [moc], "%s e. LW" % MO)
    awL = c.st("syl3anc", [sQ, zD, mL, p.st("kawlw", [], "( ( %s e. _om /\\ %s e. %s /\\ %s e. LW ) -> %s e. LW )" % (Qq, ZZ, D2, MO, AW(MO, Qq, ZZ)))], "%s e. LW" % AW(MO, Qq, ZZ))
    imL = c.st("syl", [awL, p.st("kuima", [], "( %s e. LW -> %s e. LW )" % (AW(MO, Qq, ZZ), IMX))], "%s e. LW" % IMX)
    ggL = c.st("syl2anc", [imL, gg, p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (IMX, GGx, IMX, GGx))], "%s e. LW" % GGx)
    xD = c.st("simpld", [xtshr_g(p, c, RTp, f["rtK"], NR, c.st("syl2anc", [sP, c.st("syl", [nnacl_l(p, c, Mm, sM, "suc %s" % Qq, c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)),
                                                                                                   p.st("peano2", [], "( ( %s +o suc %s ) e. _om -> suc ( %s +o suc %s ) e. _om )" % (Mm, Qq, Mm, Qq))], "suc ( %s +o suc %s ) e. _om" % (Mm, Qq)),
                                                                                    p.st("nnacl", [], "( ( %s e. _om /\\ suc ( %s +o suc %s ) e. _om ) -> %s e. _om )" % (Pp, Mm, Qq, NR))], "%s e. _om" % NR),
                                     f["kpRT"], R0, r0, "z'", g("z' e. %s" % XTl(RTp, NR, R0, "S", "U")), "S", sS, "U", sU)], "z' e. %s" % D2)
    IFG = "if ( %s e. LW , %s , (/) )" % (GGx, GGx)
    GGd = VTd["GG"]
    IFGd = "if ( %s e. LW , %s , (/) )" % (GGd, GGd)
    assert FRx == "( x' e. %s |-> %s )" % (D2, IFGd)
    ifL = c.st("ifcld", [ggL, c.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "%s e. LW" % IFG)
    fv1 = c.st("fvmptd3", [p.st("eqid", [], "%s = %s" % (FRx, FRx)), p.st("!cong", [], "( x' = z' -> %s = %s )" % (IFGd, IFG)), xD, ifL], "( %s ` z' ) = %s" % (FRx, IFG))
    fv2 = c.st("eqtrd", [fv1, c.st("iftrued", [ggL], "%s = %s" % (IFG, GGx))], "( %s ` z' ) = %s" % (FRx, GGx))
    c.st("eleqtrrd", [c.st("eqeltrd", [fv2, gg], "( %s ` z' ) e. %s" % (FRx, IMX)), bveq], "( %s ` z' ) e. %s" % (FRx, KIl(BD(RTp, NR), "z'", "S", "U")))
    p.done()



# ------------------------------------------------------------------ kvrtyp
SEMH = ((UIV, KVCALL), ("Y e. ~P _om", AGR, NMA), (NMJ, UNIF, HLE))
KVRTYP_H = (HD_t, "U e. %s" % D3, SEMH)
VRS = "( %s ` S )" % VR("D", "T", "U")
KRT = "( KRt ` D )"


def gen_kvrtyp():
    p = P("kvrtyp", "The value of the recursor of an inductive declaration lies in the value of the recursor type, at constant values ` U ` that give the type former and the constructors their values, under semantic hypotheses on the declaration.")
    c = Ctx(p, KVRTYP_H)
    g = c.get
    f = rt_facts(p, c)
    sS, sT, sU, sD = g("S e. %s" % D1), g("T e. %s" % D3), g("U e. %s" % D3), g("D e. _V")
    bodys = lambda s_: CUl(KRT, NR, vr_terms("D", s_, "T", "U")["FR"], R0, s_, "U")
    vrv = c.st("syl3anc", [sD, c.st("elexd", [sT], "T e. _V"), c.st("elexd", [sU], "U e. _V"), p.st("kvrval", [], "( ( D e. _V /\\ T e. _V /\\ U e. _V ) -> %s = %s )" % (VR("D", "T", "U"), VRbody("D", "T", "U")))],
               "%s = %s" % (VR("D", "T", "U"), VRbody("D", "T", "U")))
    assert VRbody("D", "T", "U") == "( s e. %s |-> %s )" % (D1, bodys("s"))
    v1 = c.st("fveq1d", [vrv], "%s = ( %s ` S )" % (VRS, VRbody("D", "T", "U")))
    v2 = fvmpt_at(p, c, "s", VRbody("D", "T", "U"), bodys, "S", sS, p.st("fvex", [], "%s e. _V" % bodys("S")), dom=D1)
    vS = c.st("eqtrd", [v1, v2], "%s = %s" % (VRS, bodys("S")))
    kr = c.st("syl", [sD, p.st("krtp", [], "( D e. _V -> %s = %s )" % (KRT, RTp))], "%s = %s" % (KRT, RTp))
    vS2, _ = rw(p, c, vS, "%s = %s" % (VRS, bodys("S")), kr, KRT, RTp)
    CUV = CUl(RTp, NR, FRx, R0, "S", "U")
    # FR e. FD
    GGd = VTd["GG"]
    IFGd = "if ( %s e. LW , %s , (/) )" % (GGd, GGd)
    cx = Ctx(p, (c.t, "x' e. %s" % D2))
    cy = Ctx(p, (cx.t, "%s e. LW" % GGd))
    cn = Ctx(p, (cx.t, "-. %s e. LW" % GGd))
    ifl = p.st("ifclda", [cy.get("%s e. LW" % GGd), cn.st("a1i", [p.st("lw0", [], "(/) e. LW")], "(/) e. LW")], "( %s -> %s e. LW )" % (cx.H, IFGd))
    frD = fd_of(p, c, FRx, "x'", IFGd, ifl)
    # every reached valuation
    H0 = tstr(KVRPT_H)

    def pz(c2):
        hl = conj_build_l(p, c2, KVRPT_H, [c2.get(x) for x in leaves(KVRPT_H)])
        return c2.st("syl", [hl, p.st("kvrpt", [], "( %s -> ( %s ` z' ) e. %s )" % (H0, FRx, KIl(BD(RTp, NR), "z'", "S", "U")))], "( %s ` z' ) e. %s" % (FRx, KIl(BD(RTp, NR), "z'", "S", "U")))
    BQ = lambda q: "( %s ` %s ) e. %s" % (FRx, q, KIl(BD(RTp, NR), q, "S", "U"))
    allq = ral_intro(p, c, "q", "z'", XTl(RTp, NR, R0, "S", "U"), BQ, pz)
    KCb = lambda e, r: "( ( %s /\\ A. q e. %s ( %s ` q ) e. %s ) -> %s e. %s )" % (KPS(e, NR), XTl(e, NR, r, "S", "U"), FRx, KIl(BD(e, NR), "q", "S", "U"), CUl(e, NR, FRx, r, "S", "U"), KIl(e, r, "S", "U"))
    KCc = "( ( S e. %s /\\ U e. %s ) /\\ %s e. %s )" % (D1, D3, FRx, FD)
    sP, sQ, sM = g("%s e. _om" % Pp), g("%s e. _om" % Qq), g("%s e. _om" % Mm)
    nrom = c.st("syl2anc", [sP, c.st("syl", [nnacl_l(p, c, Mm, sM, "suc %s" % Qq, c.st("syl", [sQ, p.st("peano2", [], "( %s e. _om -> suc %s e. _om )" % (Qq, Qq))], "suc %s e. _om" % Qq)),
                                            p.st("peano2", [], "( ( %s +o suc %s ) e. _om -> suc ( %s +o suc %s ) e. _om )" % (Mm, Qq, Mm, Qq))], "suc ( %s +o suc %s ) e. _om" % (Mm, Qq)),
                            p.st("nnacl", [], "( ( %s e. _om /\\ suc ( %s +o suc %s ) e. _om ) -> %s e. _om )" % (Pp, Mm, Qq, NR))], "%s e. _om" % NR)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    kc = ral2_inst(p, c, "kcutyp", NR, nrom, KCc, c.st("jca", [c.st("jca", [sS, sU], "( S e. %s /\\ U e. %s )" % (D1, D3)), frD], KCc), "KEx", D2, KCb, RTp, f["rtK"], R0, r0)
    ct = c.st("mpd", [c.st("jca", [f["kpRT"], allq], "( %s /\\ A. q e. %s ( %s ` q ) e. %s )" % (KPS(RTp, NR), XTl(RTp, NR, R0, "S", "U"), FRx, KIl(BD(RTp, NR), "q", "S", "U"))), kc], "%s e. %s" % (CUV, KIl(RTp, R0, "S", "U")))
    t1 = c.st("eqeltrd", [vS2, ct], "%s e. %s" % (VRS, KIl(RTp, R0, "S", "U")))
    t2, _ = rw(p, c, t1, "%s e. %s" % (VRS, KIl(RTp, R0, "S", "U")), c.st("eqcomd", [kr], "%s = %s" % (RTp, KRT)), RTp, KRT)
    p.done()


if __name__ == "__main__":
    gen_kawlw()
    gen_kvapp()
    gen_kspsuc2()
    gen_kspex()
    gen_kvrmin()
    gen_kvrdef()
    gen_kvrd1()
    gen_kvrd2()
    gen_kvrd3()
    gen_kvrd4()
    gen_kvrpt()
    gen_kvrtyp()
    open("k16d.msrc", "w").write("\n".join(kh.L) + "\n")
