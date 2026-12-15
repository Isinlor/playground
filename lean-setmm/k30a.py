#!/usr/bin/env python3
"""Step 4b (k30, the iota rules with recursive calls), first part:
iterated lambdas over two telescopes at two starting valuations are equal
when the binders' domains take equal values at valuations reached with
equal tuples and the bodies agree at valuations reached through all the
binders with equal tuples ( ` kcutr ` ).  Induction on the number of
binders, generalized over both telescopes and both starting valuations
(the second pair is quantified inside the conclusion of ` TInd ` ).
Writes k30a.msrc."""
import inspect
import io
import re
import tokenize
import kh
from kh import P
from kind import Ctx, tstr
from k13b import D1, D2, D3, FD, W, KI, KPS, up, trep
import k13c
from k13c import XT, CU, TInd, Pi, rsp_at, xt0, cu0
from k16a import DM
from k16d import kps_le_n


def _pi_for(v):
    """the class Pi of k13c with the telescope's variable e renamed to v inside its string literals"""
    src = inspect.getsource(Pi)
    out = []
    for tok in tokenize.generate_tokens(io.StringIO(src).readline):
        if tok.type == tokenize.STRING:
            tok = tok._replace(string=re.sub(r"(?<=[\s\"'])e(?=[\s\"'])", v, tok.string))
        out.append(tok)
    code = tokenize.untokenize(out).replace("class Pi:", "class PiV:", 1)
    ns = dict(vars(k13c))
    exec(code, ns)
    return ns["PiV"]


PiA = _pi_for("a")

CTX_T = (("S e. %s" % D1, "T e. %s" % D3), ("F e. %s" % FD, "G e. %s" % FD))


def TUE(q, h, k):
    return "( %s KTu %s ) = ( %s KTu %s )" % (q, k, h, k)


def DAGB(e, f, k, r, u):
    return "( %s -> %s = %s )" % (TUE("q", "h", k), KI(DM(e, k), W("S", "q", "T")), KI(DM(f, k), W("S", "h", "T")))


def DAG(e, f, r, u, N):
    """the binders' domains agree at valuations reached with equal tuples"""
    return "A. o e. %s A. q e. %s A. h e. %s %s" % (N, XT(e, "o", r), XT(f, "o", u), DAGB(e, f, "o", r, u))


def FAGB(N):
    return "( %s -> ( F ` q ) = ( G ` h ) )" % TUE("q", "h", N)


def FAG(e, f, r, u, N):
    """the bodies agree at valuations reached through all binders with equal tuples"""
    return "A. q e. %s A. h e. %s %s" % (XT(e, N, r), XT(f, N, u), FAGB(N))


def ANTE_T(e, f, r, u, N):
    return (KPS(f, N), DAG(e, f, r, u, N), FAG(e, f, r, u, N))


def ANTE(e, f, r, u, N):
    return tstr(ANTE_T(e, f, r, u, N))


def CONCL(e, r, N):
    return "A. f e. KEx A. u e. %s ( %s -> %s = %s )" % (D2, ANTE(e, "f", r, "u", N), CU(e, N, "F", r), CU("f", N, "G", "u"))


KCUTR_H = (CTX_T, (("E e. KEx", "N e. _om", KPS("E", "N")), ("Z e. KEx", KPS("Z", "N")), (("R e. %s" % D2, "V e. %s" % D2), (DAG("E", "Z", "R", "V", "N"), FAG("E", "Z", "R", "V", "N")))))
KCUTR_C = "%s = %s" % (CU("E", "N", "F", "R"), CU("Z", "N", "G", "V"))


def tu0eq(p, c, a, b):
    """( H -> ( a KTu (/) ) = ( b KTu (/) ) ) for set variables a , b"""
    k0 = lambda x: p.st("ax-mp", [p.st("vex", [], "%s e. _V" % x), p.st("ktu0", [], "( %s e. _V -> ( %s KTu (/) ) = (/) )" % (x, x))], "( %s KTu (/) ) = (/)" % x)
    ta = c.st("a1i", [k0(a)], "( %s KTu (/) ) = (/)" % a)
    tb = c.st("a1i", [k0(b)], "( %s KTu (/) ) = (/)" % b)
    return c.st("eqtr4d", [ta, tb], TUE(a, b, "(/)"))


def in_xt0(p, c, x, xl, r, rl):
    """( H -> r e. XT(x, (/), r) )"""
    xe = xt0(p, c, x, xl, r, rl)
    return c.st("eleqtrrd", [c.st("a1i", [p.st("snid", [p.st("vex", [], "%s e. _V" % r)], "%s e. { %s }" % (r, r))], "%s e. { %s }" % (r, r)), xe], "%s e. %s" % (r, XT(x, "(/)", r)))


def rsp_self(p, c, v, dom, body, lab_all, lab_in):
    """from ( H -> A. v e. dom body ) and ( H -> v e. dom ) get ( H -> body )"""
    rs = p.st("rsp", [], "( A. %s e. %s %s -> ( %s e. %s -> %s ) )" % (v, dom, body, v, dom, body))
    return c.st("mpd", [lab_in, c.st("syl", [lab_all, rs], "( %s e. %s -> %s )" % (v, dom, body))], body)


def x5eq(p, c, x, X5, eXl, t_x):
    """( H -> t_x = t_x[x := X5] ) where t_x = ( ( head ` x ) ` arg )"""
    from k13b import trep
    t_X = trep(t_x, x, X5)
    return c.st("syl", [eXl, p.st("!cong", [], "( %s = %s -> %s = %s )" % (x, X5, t_x, t_X))], "%s = %s" % (t_x, t_X)), t_X


def xeq_at(p, c, x, X5, eXl, A, B, R, Rl, N, Nl):
    """( H -> XT(x, suc N, R) = U_ y e. DOM XT(B, N, ( R KCons y )) )"""
    SRT = "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R, D2, D3)
    srt = c.st("3jca", [c.get("S e. %s" % D1), Rl, c.get("T e. %s" % D3)], SRT)
    DOM = "( %s i^i LW )" % KI(A, W("S", R, "T"))
    IU = "U_ y e. %s %s" % (DOM, XT(B, N, "( %s KCons y )" % R))
    e0, xtX = x5eq(p, c, x, X5, eXl, XT(x, "suc %s" % N, R))
    i = p.st("kxtsuc", [p.st("fvex", [], "%s e. _V" % A), p.st("fvex", [], "%s e. _V" % B)], "( ( %s e. _om /\\ %s ) -> %s = %s )" % (N, SRT, xtX, IU))
    e1 = c.st("syl", [c.st("jca", [Nl, srt], "( %s e. _om /\\ %s )" % (N, SRT)), i], "%s = %s" % (xtX, IU))
    return c.st("eqtrd", [e0, e1], "%s = %s" % (XT(x, "suc %s" % N, R), IU)), IU, DOM


def lift_tail(p, c, x, X5, eXl, A, B, Bl, R, Rl, yD, yL, N, Nl, kpB, q, ql):
    """from q e. XT(B, N, ( R KCons y )): ( H -> q e. XT(x, suc N, R) ) and ( H -> ( q ` N ) = y )"""
    RK = "( %s KCons y )" % R
    xq, IU, DOM = xeq_at(p, c, x, X5, eXl, A, B, R, Rl, N, Nl)
    s1 = c.st("syl", [yD, p.st("ssiun2", [], "( y e. %s -> %s C_ %s )" % (DOM, XT(B, N, RK), IU))], "%s C_ %s" % (XT(B, N, RK), IU))
    qX = c.st("eleqtrrd", [c.st("sseldd", [s1, ql], "%s e. %s" % (q, IU)), xq], "%s e. %s" % (q, XT(x, "suc %s" % N, R)))
    rk = c.st("syl2anc", [Rl, yL, p.st("kconscl", [], "( ( %s e. %s /\\ y e. LW ) -> %s e. %s )" % (R, D2, RK, D2))], "%s e. %s" % (RK, D2))
    H = "( ( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) ) /\\ %s e. %s )" % (D1, RK, D2, D3, B, N, KPS(B, N), q, XT(B, N, RK))
    h = c.st("jca", [c.st("jca", [c.st("3jca", [c.get("S e. %s" % D1), rk, c.get("T e. %s" % D3)], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, RK, D2, D3)),
                                  c.st("3jca", [Bl, Nl, kpB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (B, N, KPS(B, N)))],
                         "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, RK, D2, D3, B, N, KPS(B, N))), ql], H)
    SH = "( %s e. %s /\\ A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v ) )" % (q, D2, q, N, RK)
    sh = c.st("syl", [h, p.st("kxtshr", [], "( %s -> %s )" % (H, SH))], SH)
    z = c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om")
    v0 = rsp_at(p, c, "v", "(/)", "_om", lambda v: "( %s ` ( %s +o %s ) ) = ( %s ` %s )" % (q, N, v, RK, v), c.st("simprd", [sh], "A. v e. _om ( %s ` ( %s +o v ) ) = ( %s ` v )" % (q, N, RK)), z)
    na = c.st("syl", [Nl, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (N, N, N))], "( %s +o (/) ) = %s" % (N, N))
    k0 = c.st("a1i", [p.st("mp2an", [p.st("vex", [], "%s e. _V" % R), p.st("vex", [], "y e. _V"),
                                     p.st("kconsv0", [], "( ( %s e. _V /\\ y e. _V ) -> ( %s ` (/) ) = y )" % (R, RK))], "( %s ` (/) ) = y" % RK)], "( %s ` (/) ) = y" % RK)
    qN = c.st("eqtrd", [c.st("eqtr3d", [c.st("fveq2d", [na], "( %s ` ( %s +o (/) ) ) = ( %s ` %s )" % (q, N, q, N)), v0], "( %s ` %s ) = ( %s ` (/) )" % (q, N, RK)), k0], "( %s ` %s ) = y" % (q, N))
    return qX, qN


def tusuc(p, c, q, N, Nl):
    """( H -> ( q KTu suc N ) = <. ( q ` N ) , ( q KTu N ) >. )"""
    return c.st("syl", [Nl, p.st("mpan", [p.st("vex", [], "%s e. _V" % q), p.st("ktusuc", [], "( ( %s e. _V /\\ %s e. _om ) -> ( %s KTu suc %s ) = <. ( %s ` %s ) , ( %s KTu %s ) >. )" % (q, N, q, N, q, N, q, N))],
                                 "( %s e. _om -> ( %s KTu suc %s ) = <. ( %s ` %s ) , ( %s KTu %s ) >. )" % (N, q, N, q, N, q, N))], "( %s KTu suc %s ) = <. ( %s ` %s ) , ( %s KTu %s ) >." % (q, N, q, N, q, N))


def dm_suc(p, c, x, X5, eXl, A, B, k, kl):
    """( H -> DM(x, suc k) = DM(B, k) )"""
    bdx = "( ( KBd ` %s ) ` suc %s )" % (x, k)
    e0, bdX = x5eq(p, c, x, X5, eXl, bdx)
    e1 = c.st("syl", [kl, p.st("kbdsuc", [p.st("fvex", [], "%s e. _V" % A), p.st("fvex", [], "%s e. _V" % B)], "( %s e. _om -> %s = ( ( KBd ` %s ) ` %s ) )" % (k, bdX, B, k))], "%s = ( ( KBd ` %s ) ` %s )" % (bdX, B, k))
    bd = c.st("eqtrd", [e0, e1], "%s = ( ( KBd ` %s ) ` %s )" % (bdx, B, k))
    return c.st("fveq2d", [c.st("fveq2d", [bd], "( 2nd ` %s ) = ( 2nd ` ( ( KBd ` %s ) ` %s ) )" % (bdx, B, k))], "%s = %s" % (DM(x, "suc %s" % k), DM(B, k)))


def dm_0(p, c, x, xl):
    """( H -> DM(x, (/)) = ( 1st ` ( 2nd ` x ) ) )"""
    kb = c.st("syl", [xl, p.st("kbd0", [], "( %s e. KEx -> ( ( KBd ` %s ) ` (/) ) = %s )" % (x, x, x))], "( ( KBd ` %s ) ` (/) ) = %s" % (x, x))
    return c.st("fveq2d", [c.st("fveq2d", [kb], "( 2nd ` ( ( KBd ` %s ) ` (/) ) ) = ( 2nd ` %s )" % (x, x))], "%s = ( 1st ` ( 2nd ` %s ) )" % (DM(x, "(/)"), x))


def _cbv_at(p, st, i, v, nv):
    """( st <-> st[v := nv] ) where v is bound by the i-th quantifier of the prefix of st
    (A. v0 e. A0 A. v1 e. A1 ... body), through cbvralvw and ralbii / ralbidv for the outer ones"""
    # peel i quantifiers
    pre = []
    rest = st
    for _ in range(i):
        assert rest.startswith("A. ")
        t = rest.split()
        var = t[1]
        assert t[2] == "e."
        # domain: up to the start of the next quantifier body; find by balanced scan
        j = 3
        depth = 0
        while True:
            w = t[j]
            if w in ("(", "<.", "{"):
                depth += 1
            elif w in (")", ">.", "}"):
                depth -= 1
            j += 1
            if depth == 0:
                break
        dom = " ".join(t[3:j])
        pre.append((var, dom))
        rest = " ".join(t[j:])
    t = rest.split()
    assert t[0] == "A." and t[1] == v
    inner_st = rest
    inner_new = trep(rest, v, nv)
    # the inner quantifier: A. v e. A ph <-> A. nv e. A ph'
    j = 3
    depth = 0
    while True:
        w = t[j]
        if w in ("(", "<.", "{"):
            depth += 1
        elif w in (")", ">.", "}"):
            depth -= 1
        j += 1
        if depth == 0:
            break
    body = " ".join(t[j:])
    lab = p.st("cbvralvw", [p.st("!cong", [], "( %s = %s -> ( %s <-> %s ) )" % (v, nv, body, trep(body, v, nv)))], "( %s <-> %s )" % (inner_st, inner_new))
    cur_o, cur_n = inner_st, inner_new
    for var, dom in reversed(pre):
        cur_o2, cur_n2 = "A. %s e. %s %s" % (var, dom, cur_o), "A. %s e. %s %s" % (var, dom, cur_n)
        lab = p.st("ralbii", [lab], "( %s <-> %s )" % (cur_o2, cur_n2))
        cur_o, cur_n = cur_o2, cur_n2
    return lab


def gen_kcutr():
    p = P("kcutr", "Iterated lambdas over two telescopes at two valuations are equal when the domains of the binders agree at valuations reached with equal tuples and the bodies agree at valuations reached through all ` N ` binders with equal tuples.")
    ti = TInd(p, CTX_T, lambda e, r, N: KPS(e, N), CONCL)
    FU = ("f e. KEx", "u e. %s" % D2)
    # ---------------- base
    c = ti.base_ctx()
    cfu = Ctx(p, (c.t, FU))
    c1 = Ctx(p, (cfu.t, ANTE_T("e", "f", "r", "u", "(/)")))
    ch = [c.H, cfu.H, c1.H]
    L = lambda lab, st: up(p, lab, st, ch)
    sE, sR = L(c.get("e e. KEx"), "e e. KEx"), L(c.get("r e. %s" % D2), "r e. %s" % D2)
    sF, sU = c1.get("f e. KEx"), c1.get("u e. %s" % D2)
    fag = c1.get(FAG("e", "f", "r", "u", "(/)"))
    rin, uin = in_xt0(p, c1, "e", sE, "r", sR), in_xt0(p, c1, "f", sF, "u", sU)
    a1 = rsp_at(p, c1, "q", "r", XT("e", "(/)", "r"), lambda q: "A. h e. %s ( %s -> ( F ` %s ) = ( G ` h ) )" % (XT("f", "(/)", "u"), TUE(q, "h", "(/)"), q), fag, rin)
    a2 = rsp_at(p, c1, "h", "u", XT("f", "(/)", "u"), lambda h: "( %s -> ( F ` r ) = ( G ` %s ) )" % (TUE("r", h, "(/)"), h), a1, uin)
    fr = c1.st("mpd", [tu0eq(p, c1, "r", "u"), a2], "( F ` r ) = ( G ` u )")
    ce, cf = cu0(p, c1, "e", sE, "F", "r", sR), cu0(p, c1, "f", sF, "G", "u", sU)
    b1 = c1.st("eqtr4d", [c1.st("eqtrd", [ce, fr], "%s = ( G ` u )" % CU("e", "(/)", "F", "r")), cf], "%s = %s" % (CU("e", "(/)", "F", "r"), CU("f", "(/)", "G", "u")))
    b2 = p.st("ex", [b1], "( %s -> ( %s -> %s = %s ) )" % (cfu.H, ANTE("e", "f", "r", "u", "(/)"), CU("e", "(/)", "F", "r"), CU("f", "(/)", "G", "u")))
    base = ti.base_close(p.st("ralrimivva", [b2], "( %s -> %s )" % (c.H, CONCL("e", "r", "(/)"))))
    # ---------------- step (the second telescope and its valuation are a , b here; the
    # induction hypothesis binds f , u , renamed to c , d before instantiation; the inner
    # quantifiers are introduced through j , x , z , as the context binds o , q , h , k)
    c = ti.step_ctx()
    pi = Pi(ti, c)
    AB = ("a e. KEx", "b e. %s" % D2)
    cab = Ctx(p, (c.t, AB))
    c1 = Ctx(p, (cab.t, ANTE_T("e", "a", "r", "b", "suc n")))
    pf = PiA(ti, c1)
    ch = [c.H, cab.H, c1.H]
    L = lambda lab, st: up(p, lab, st, ch)
    A1, B1, A2, B2 = pi.A1, pi.B1, pf.A1, pf.B1
    X5e, X5f = pi.X5, pf.X5
    sR, sU = L(c.get("r e. %s" % D2), "r e. %s" % D2), c1.get("b e. %s" % D2)
    sE, sF = L(pi.sE, "e e. KEx"), pf.sE
    sN = c1.get("n e. _om")
    eXe, eXf = L(pi.eX, "e = %s" % X5e), pf.eX
    bKe, bKf = L(pi.bK, "%s e. KEx" % B1), pf.bK
    kpe, kpf = L(pi.kps_tail(), KPS(B1, "n")), pf.kps_tail()
    dag, fag = c1.get(DAG("e", "a", "r", "b", "suc n")), c1.get(FAG("e", "a", "r", "b", "suc n"))
    cue = L(pi.cueq("F", "r", c.get("r e. %s" % D2))[0], "%s = LamL y e. %s %s" % (CU("e", "suc n", "F", "r"), pi.DOM("r"), CU(B1, "n", "F", "( r KCons y )")))
    cuf = pf.cueq("G", "b", sU)[0]
    DOMe, DOMf = pi.DOM("r"), pf.DOM("b")
    RK, UK = "( r KCons y )", "( b KCons y )"
    LAMe = "LamL y e. %s %s" % (DOMe, CU(B1, "n", "F", RK))
    LAMf = "LamL y e. %s %s" % (DOMf, CU(B2, "n", "G", UK))
    # the domains of the first binder
    z0 = c1.st("syl", [c1.st("syl", [sN, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n"), p.st("0elsuc", [], "( Ord n -> (/) e. suc n )")], "(/) e. suc n")
    d0 = rsp_at(p, c1, "o", "(/)", "suc n", lambda o: "A. q e. %s A. h e. %s %s" % (XT("e", o, "r"), XT("a", o, "b"), DAGB("e", "a", o, "r", "b")), dag, z0)
    rin, uin = in_xt0(p, c1, "e", sE, "r", sR), in_xt0(p, c1, "a", sF, "b", sU)
    D0 = lambda q, h: "( %s -> %s = %s )" % (TUE(q, h, "(/)"), KI(DM("e", "(/)"), W("S", q, "T")), KI(DM("a", "(/)"), W("S", h, "T")))
    d1 = rsp_at(p, c1, "q", "r", XT("e", "(/)", "r"), lambda q: "A. h e. %s %s" % (XT("a", "(/)", "b"), D0(q, "h")), d0, rin)
    d2 = rsp_at(p, c1, "h", "b", XT("a", "(/)", "b"), lambda h: D0("r", h), d1, uin)
    d3 = c1.st("mpd", [tu0eq(p, c1, "r", "b"), d2], "%s = %s" % (KI(DM("e", "(/)"), W("S", "r", "T")), KI(DM("a", "(/)"), W("S", "b", "T"))))
    ke = c1.st("fveq1d", [c1.st("fveq2d", [dm_0(p, c1, "e", sE)], "( KI ` %s ) = ( KI ` %s )" % (DM("e", "(/)"), A1))], "%s = %s" % (KI(DM("e", "(/)"), W("S", "r", "T")), KI(A1, W("S", "r", "T"))))
    kf = c1.st("fveq1d", [c1.st("fveq2d", [dm_0(p, c1, "a", sF)], "( KI ` %s ) = ( KI ` %s )" % (DM("a", "(/)"), A2))], "%s = %s" % (KI(DM("a", "(/)"), W("S", "b", "T")), KI(A2, W("S", "b", "T"))))
    kae = c1.st("eqtrd", [c1.st("eqtr3d", [ke, d3], "%s = %s" % (KI(A1, W("S", "r", "T")), KI(DM("a", "(/)"), W("S", "b", "T")))), kf], "%s = %s" % (KI(A1, W("S", "r", "T")), KI(A2, W("S", "b", "T"))))
    deq = c1.st("ineq1d", [kae], "%s = %s" % (DOMe, DOMf))
    # pointwise: the induction hypothesis at B1 , B2 , ( r KCons y ) , ( b KCons y )
    c2 = Ctx(p, (c1.t, "y e. %s" % DOMe))
    ch2 = ch + [c2.H]
    L2 = lambda lab, st: up(p, lab, st, [c1.H, c2.H])
    yDe = c2.get("y e. %s" % DOMe)
    yDf = c2.st("eleqtrd", [yDe, L2(deq, "%s = %s" % (DOMe, DOMf))], "y e. %s" % DOMf)
    rk, yL = pi.rkcons(c2, ch2, "r", L2(sR, "r e. %s" % D2), yDe)
    uk = c2.st("syl2anc", [L2(sU, "b e. %s" % D2), yL, p.st("kconscl", [], "( ( b e. %s /\\ y e. LW ) -> %s e. %s )" % (D2, UK, D2))], "%s e. %s" % (UK, D2))
    ihc = pi.ih(c2, ch2, RK, rk, [])
    BODY = lambda f_, u_: "( %s -> %s = %s )" % (ANTE(B1, f_, RK, u_, "n"), CU(B1, "n", "F", RK), CU(f_, "n", "G", u_))
    ALLcd = "A. c e. KEx A. d e. %s %s" % (D2, BODY("c", "d"))
    cbv = p.st("cbvral2vw", [p.st("!cong", [], "( f = c -> ( %s <-> %s ) )" % (BODY("f", "u"), BODY("c", "u"))), p.st("!cong", [], "( u = d -> ( %s <-> %s ) )" % (BODY("c", "u"), BODY("c", "d")))],
               "( %s <-> %s )" % (CONCL(B1, RK, "n"), ALLcd))
    ihcd = c2.st("sylib", [ihc, cbv], ALLcd)
    r2s = p.st("rspc2v", [p.st("!cong", [], "( c = %s -> ( %s <-> %s ) )" % (B2, BODY("c", "d"), BODY(B2, "d"))),
                          p.st("!cong", [], "( d = %s -> ( %s <-> %s ) )" % (UK, BODY(B2, "d"), BODY(B2, UK)))],
               "( ( %s e. KEx /\\ %s e. %s ) -> ( %s -> %s ) )" % (B2, UK, D2, ALLcd, BODY(B2, UK)))
    ihb = c2.st("sylc", [c2.st("jca", [L2(bKf, "%s e. KEx" % B2), uk], "( %s e. KEx /\\ %s e. %s )" % (B2, UK, D2)), ihcd, r2s], BODY(B2, UK))

    def ral_ctx(cc, binders):
        """nested contexts adding the binders one by one"""
        cur, hs = cc, []
        for b_ in binders:
            cur = Ctx(p, (cur.t, b_))
            hs.append(cur)
        return cur, hs

    def close_ral(inner_lab, hs, outer, binders, body, names):
        """( hs[-1].H -> body ) -> ( outer.H -> A. ... body ), the binders renamed to names at the end"""
        lab, st = inner_lab, body
        ctxs = [outer] + hs[:-1]
        for cc, b_ in reversed(list(zip(ctxs, binders))):
            v, dom = b_.split(" e. ", 1)
            st = "A. %s e. %s %s" % (v, dom, st)
            lab = p.st("ralrimiva", [lab], "( %s -> %s )" % (cc.H, st))
        # rename from the innermost binder outwards inside the prefix
        vs = [b_.split(" e. ", 1)[0] for b_ in binders]
        cur = st
        for i in reversed(range(len(vs))):
            v, nv = vs[i], names[i]
            nxt = trep(cur, v, nv)
            # cbv on the i-th quantifier: build it bottom-up through the outer prefix
            lab = outer.st("sylib", [lab, _cbv_at(p, cur, i, v, nv)], nxt)
            cur = nxt
        return lab, cur

    # domain agreement for the tails
    bk = ["j e. n", "x e. %s" % XT(B1, "j", RK), "z e. %s" % XT(B2, "j", UK)]
    c3, hs = ral_ctx(c2, bk)
    TJ = TUE("x", "z", "j")
    c4 = Ctx(p, (c3.t, TJ))
    L4 = lambda lab, st: up(p, lab, st, [c2.H] + [x_.H for x_ in hs] + [c4.H])
    L14 = lambda lab, st: L4(L2(lab, st), st)
    kn, ql, hl, te = c4.get("j e. n"), c4.get("x e. %s" % XT(B1, "j", RK)), c4.get("z e. %s" % XT(B2, "j", UK)), c4.get(TJ)
    sN4 = L14(sN, "n e. _om")
    ko = c4.st("syl2anc", [kn, sN4, p.st("elnn", [], "( ( j e. n /\\ n e. _om ) -> j e. _om )")], "j e. _om")
    ordn = c4.st("syl", [sN4, p.st("nnord", [], "( n e. _om -> Ord n )")], "Ord n")
    sk = c4.st("mpbid", [kn, c4.st("syl", [ordn, p.st("ordsucelsuc", [], "( Ord n -> ( j e. n <-> suc j e. suc n ) )")], "( j e. n <-> suc j e. suc n )")], "suc j e. suc n")
    kss = c4.st("syl2anc", [ordn, kn, p.st("ordelss", [], "( ( Ord n /\\ j e. n ) -> j C_ n )")], "j C_ n")
    kpek = kps_le_n(p, c4, B1, "j", "n", None, None, kss, L14(kpe, KPS(B1, "n")))
    kpfk = kps_le_n(p, c4, B2, "j", "n", None, None, kss, L14(kpf, KPS(B2, "n")))
    yL4 = L4(yL, "y e. LW")
    qX, qk = lift_tail(p, c4, "e", X5e, L14(eXe, "e = %s" % X5e), A1, B1, L14(bKe, "%s e. KEx" % B1), "r", L14(sR, "r e. %s" % D2), L4(yDe, "y e. %s" % DOMe), yL4, "j", ko, kpek, "x", ql)
    hX, hk = lift_tail(p, c4, "a", X5f, L14(eXf, "a = %s" % X5f), A2, B2, L14(bKf, "%s e. KEx" % B2), "b", L14(sU, "b e. %s" % D2), L4(yDf, "y e. %s" % DOMf), yL4, "j", ko, kpfk, "z", hl)
    pr = c4.st("opeq12d", [c4.st("eqtr4d", [qk, hk], "( x ` j ) = ( z ` j )"), te], "<. ( x ` j ) , ( x KTu j ) >. = <. ( z ` j ) , ( z KTu j ) >.")
    tsk = c4.st("eqtr4d", [c4.st("eqtrd", [tusuc(p, c4, "x", "j", ko), pr], "( x KTu suc j ) = <. ( z ` j ) , ( z KTu j ) >."), tusuc(p, c4, "z", "j", ko)], TUE("x", "z", "suc j"))
    dk = rsp_at(p, c4, "o", "suc j", "suc n", lambda o: "A. q e. %s A. h e. %s %s" % (XT("e", o, "r"), XT("a", o, "b"), DAGB("e", "a", o, "r", "b")), L14(dag, DAG("e", "a", "r", "b", "suc n")), sk)
    DBq = lambda q_, h_: "( %s -> %s = %s )" % (TUE(q_, h_, "suc j"), KI(DM("e", "suc j"), W("S", q_, "T")), KI(DM("a", "suc j"), W("S", h_, "T")))
    i1 = rsp_at(p, c4, "q", "x", XT("e", "suc j", "r"), lambda q_: "A. h e. %s %s" % (XT("a", "suc j", "b"), DBq(q_, "h")), dk, qX)
    i2 = rsp_at(p, c4, "h", "z", XT("a", "suc j", "b"), lambda h_: DBq("x", h_), i1, hX)
    dv = c4.st("mpd", [tsk, i2], "%s = %s" % (KI(DM("e", "suc j"), W("S", "x", "T")), KI(DM("a", "suc j"), W("S", "z", "T"))))
    de_ = c4.st("fveq1d", [c4.st("fveq2d", [dm_suc(p, c4, "e", X5e, L14(eXe, "e = %s" % X5e), A1, B1, "j", ko)], "( KI ` %s ) = ( KI ` %s )" % (DM("e", "suc j"), DM(B1, "j")))],
                "%s = %s" % (KI(DM("e", "suc j"), W("S", "x", "T")), KI(DM(B1, "j"), W("S", "x", "T"))))
    df_ = c4.st("fveq1d", [c4.st("fveq2d", [dm_suc(p, c4, "a", X5f, L14(eXf, "a = %s" % X5f), A2, B2, "j", ko)], "( KI ` %s ) = ( KI ` %s )" % (DM("a", "suc j"), DM(B2, "j")))],
                "%s = %s" % (KI(DM("a", "suc j"), W("S", "z", "T")), KI(DM(B2, "j"), W("S", "z", "T"))))
    dkv = c4.st("eqtrd", [c4.st("eqtr3d", [de_, dv], "%s = %s" % (KI(DM(B1, "j"), W("S", "x", "T")), KI(DM("a", "suc j"), W("S", "z", "T")))), df_],
                "%s = %s" % (KI(DM(B1, "j"), W("S", "x", "T")), KI(DM(B2, "j"), W("S", "z", "T"))))
    DBj = "( %s -> %s = %s )" % (TJ, KI(DM(B1, "j"), W("S", "x", "T")), KI(DM(B2, "j"), W("S", "z", "T")))
    dex = p.st("ex", [dkv], "( %s -> %s )" % (c3.H, DBj))
    dagT, dst = close_ral(dex, hs, c2, bk, DBj, ["o", "q", "h"])
    assert dst == DAG(B1, B2, RK, UK, "n"), (dst, DAG(B1, B2, RK, UK, "n"))
    # body agreement for the tails
    bq = ["x e. %s" % XT(B1, "n", RK), "z e. %s" % XT(B2, "n", UK)]
    c3, hs = ral_ctx(c2, bq)
    TN = TUE("x", "z", "n")
    c4 = Ctx(p, (c3.t, TN))
    L4 = lambda lab, st: up(p, lab, st, [c2.H] + [x_.H for x_ in hs] + [c4.H])
    L14 = lambda lab, st: L4(L2(lab, st), st)
    ql, hl, te = c4.get("x e. %s" % XT(B1, "n", RK)), c4.get("z e. %s" % XT(B2, "n", UK)), c4.get(TN)
    sN4, yL4 = L14(sN, "n e. _om"), L4(yL, "y e. LW")
    qX, qk = lift_tail(p, c4, "e", X5e, L14(eXe, "e = %s" % X5e), A1, B1, L14(bKe, "%s e. KEx" % B1), "r", L14(sR, "r e. %s" % D2), L4(yDe, "y e. %s" % DOMe), yL4, "n", sN4, L14(kpe, KPS(B1, "n")), "x", ql)
    hX, hk = lift_tail(p, c4, "a", X5f, L14(eXf, "a = %s" % X5f), A2, B2, L14(bKf, "%s e. KEx" % B2), "b", L14(sU, "b e. %s" % D2), L4(yDf, "y e. %s" % DOMf), yL4, "n", sN4, L14(kpf, KPS(B2, "n")), "z", hl)
    pr = c4.st("opeq12d", [c4.st("eqtr4d", [qk, hk], "( x ` n ) = ( z ` n )"), te], "<. ( x ` n ) , ( x KTu n ) >. = <. ( z ` n ) , ( z KTu n ) >.")
    tsn = c4.st("eqtr4d", [c4.st("eqtrd", [tusuc(p, c4, "x", "n", sN4), pr], "( x KTu suc n ) = <. ( z ` n ) , ( z KTu n ) >."), tusuc(p, c4, "z", "n", sN4)], TUE("x", "z", "suc n"))
    Fq = lambda q_, h_: "( %s -> ( F ` %s ) = ( G ` %s ) )" % (TUE(q_, h_, "suc n"), q_, h_)
    i1 = rsp_at(p, c4, "q", "x", XT("e", "suc n", "r"), lambda q_: "A. h e. %s %s" % (XT("a", "suc n", "b"), Fq(q_, "h")), L14(fag, FAG("e", "a", "r", "b", "suc n")), qX)
    i2 = rsp_at(p, c4, "h", "z", XT("a", "suc n", "b"), lambda h_: Fq("x", h_), i1, hX)
    fv = c4.st("mpd", [tsn, i2], "( F ` x ) = ( G ` z )")
    FBj = "( %s -> ( F ` x ) = ( G ` z ) )" % TN
    fex = p.st("ex", [fv], "( %s -> %s )" % (c3.H, FBj))
    fagT, fst = close_ral(fex, hs, c2, bq, FBj, ["q", "h"])
    assert fst == FAG(B1, B2, RK, UK, "n"), (fst, FAG(B1, B2, RK, UK, "n"))
    ant = c2.st("3jca", [L2(kpf, KPS(B2, "n")), dagT, fagT], ANTE(B1, B2, RK, UK, "n"))
    eqy = c2.st("mpd", [ant, ihb], "%s = %s" % (CU(B1, "n", "F", RK), CU(B2, "n", "G", UK)))
    # the lambdas
    xp = c2.st("xpeq2d", [eqy], "( { y } X. %s ) = ( { y } X. %s )" % (CU(B1, "n", "F", RK), CU(B2, "n", "G", UK)))
    UUe = "U_ y e. %s ( { y } X. %s )" % (DOMe, CU(B1, "n", "F", RK))
    UUm = "U_ y e. %s ( { y } X. %s )" % (DOMe, CU(B2, "n", "G", UK))
    UUf = "U_ y e. %s ( { y } X. %s )" % (DOMf, CU(B2, "n", "G", UK))
    iu = p.st("iuneq2dv", [xp], "( %s -> %s = %s )" % (c1.H, UUe, UUm))
    iu2 = c1.st("iuneq1d", [deq], "%s = %s" % (UUm, UUf))
    le = c1.st("a1i", [p.st("df-laml", [], "%s = %s" % (LAMe, UUe))], "%s = %s" % (LAMe, UUe))
    lf = c1.st("a1i", [p.st("df-laml", [], "%s = %s" % (LAMf, UUf))], "%s = %s" % (LAMf, UUf))
    lam = c1.st("eqtr4d", [c1.st("eqtrd", [c1.st("eqtrd", [le, iu], "%s = %s" % (LAMe, UUm)), iu2], "%s = %s" % (LAMe, UUf)), lf], "%s = %s" % (LAMe, LAMf))
    g = c1.st("eqtr4d", [c1.st("eqtrd", [cue, lam], "%s = %s" % (CU("e", "suc n", "F", "r"), LAMf)), cuf], "%s = %s" % (CU("e", "suc n", "F", "r"), CU("a", "suc n", "G", "b")))
    BAB = lambda f_, u_: "( %s -> %s = %s )" % (ANTE("e", f_, "r", u_, "suc n"), CU("e", "suc n", "F", "r"), CU(f_, "suc n", "G", u_))
    s1 = p.st("ex", [g], "( %s -> %s )" % (cab.H, BAB("a", "b")))
    s2 = p.st("ralrimivva", [s1], "( %s -> A. a e. KEx A. b e. %s %s )" % (c.H, D2, BAB("a", "b")))
    cb2 = p.st("cbvral2vw", [p.st("!cong", [], "( a = f -> ( %s <-> %s ) )" % (BAB("a", "b"), BAB("f", "b"))), p.st("!cong", [], "( b = u -> ( %s <-> %s ) )" % (BAB("f", "b"), BAB("f", "u")))],
               "( A. a e. KEx A. b e. %s %s <-> %s )" % (D2, BAB("a", "b"), CONCL("e", "r", "suc n")))
    s3 = c.st("sylib", [s2, cb2], CONCL("e", "r", "suc n"))
    fin = ti.finish(base, ti.step_close(s3))
    # ---------------- instance
    cf = Ctx(p, KCUTR_H)
    al = cf.st("mpd", [cf.get(tstr(CTX_T)), cf.st("syl", [cf.get("N e. _om"), fin], ti.PH("N"))], ti.ALL("N", "e", "r"))
    B = lambda e, r: ti.body(e, r, "N")
    r2 = cf.st("sylc", [cf.st("jca", [cf.get("E e. KEx"), cf.get("R e. %s" % D2)], "( E e. KEx /\\ R e. %s )" % D2), al,
                        p.st("rspc2v", [p.st("!cong", [], "( e = E -> ( %s <-> %s ) )" % (B("e", "r"), B("E", "r"))), p.st("!cong", [], "( r = R -> ( %s <-> %s ) )" % (B("E", "r"), B("E", "R")))],
                             "( ( E e. KEx /\\ R e. %s ) -> ( %s -> %s ) )" % (D2, ti.ALL("N", "e", "r"), B("E", "R")))], B("E", "R"))
    r3 = cf.st("mpd", [cf.get(KPS("E", "N")), r2], CONCL("E", "R", "N"))
    BD2 = lambda f_, u_: "( %s -> %s = %s )" % (ANTE("E", f_, "R", u_, "N"), CU("E", "N", "F", "R"), CU(f_, "N", "G", u_))
    r4 = cf.st("sylc", [cf.st("jca", [cf.get("Z e. KEx"), cf.get("V e. %s" % D2)], "( Z e. KEx /\\ V e. %s )" % D2), r3,
                        p.st("rspc2v", [p.st("!cong", [], "( f = Z -> ( %s <-> %s ) )" % (BD2("f", "u"), BD2("Z", "u"))), p.st("!cong", [], "( u = V -> ( %s <-> %s ) )" % (BD2("Z", "u"), BD2("Z", "V")))],
                             "( ( Z e. KEx /\\ V e. %s ) -> ( %s -> %s ) )" % (D2, CONCL("E", "R", "N"), BD2("Z", "V")))], BD2("Z", "V"))
    a3 = cf.st("3jca", [cf.get(KPS("Z", "N")), cf.get(DAG("E", "Z", "R", "V", "N")), cf.get(FAG("E", "Z", "R", "V", "N"))], ANTE("E", "Z", "R", "V", "N"))
    cf.st("mpd", [a3, r4], KCUTR_C)
    p.done()


if __name__ == "__main__":
    gen_kcutr()
    open("k30a.msrc", "w").write("\n".join(kh.L) + "\n")
