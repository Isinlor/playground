#!/usr/bin/env python3
"""Stage E3-E5: the prelude.  Exact types of Eq, Iff, Nonempty (with
constructors and recursors), Quot (Lean4Lean Theory/Quot.lean) and the three
axioms; one model ( KPre ` G ) of all of them (G a choice function on LW);
the computation rules.  Writes k7.msrc."""
import kh
from kh import P, IV, VS, D1, D2, D3, Z0, LV, OMM, Cj, ctx, cget, proj
from kpre import *

L = kh.L
z, p0, p1 = ZL, PA(0), PA(1)
PROP = SRT(z)
B0, B1, B2, B3, B4, B5 = (BV(i) for i in range(6))
REL = lambda a: PI(a, PI(BV(a[1] + 1) if a[0] == "b" else a, PROP))  # a -> a -> Prop for a bound var a

FA = ["x0", "x1", "x'", 'x"', "y0", "y1", "y'", 'y"', "xL", "xO"]
FB = ["z0", "z1", "z'", 'z"', "w0", "w1", "w'", 'w"', "yL", "yO"]
FC = ["t0", "t1", "t'", 't"', "u0", "u1", "u'", 'u"', "p0", "p1"]
FD = ["q0", "q1", "q'", 'q"', "r0", "r1", "r'", 'r"', "k0", "k1"]

EQ, REFL, EREC, IFF, INTRO, IREC, NE, NEI, NREC, QUOT, QMK, QLIFT, QIND, PEXT, QSND, CHOICE = range(16)


def eqt(lv, A, a, b):
    return apps(CN(EQ, [lv]), A, a, b)


# relation type  alpha -> alpha -> Prop  where alpha is bound variable i in the current context
def relty(i):
    return PI(BV(i), PI(BV(i + 1), PROP))


SPEC = {}
SPEC[EQ] = dict(name="Eq", nlev=1, fam=FA,
                ty=PI(SRT(p0), PI(B0, PI(B1, PROP))),
                body=lambda n: "if ( %s = %s , 1o , (/) )" % (n[1], n[2]))
SPEC[REFL] = dict(name="Eq.refl", nlev=1, fam=FB,
                  ty=PI(SRT(p0), PI(B0, eqt(p0, B1, B0, B0))),
                  body=lambda n: "(/)")
SPEC[EREC] = dict(name="Eq.rec", nlev=2, fam=FC,
                  ty=PI(SRT(p1), PI(B0, PI(PI(B1, PI(eqt(p1, B2, B1, B0), SRT(p0))),
                                         PI(apps(B0, B1, apps(CN(REFL, [p1]), B2, B1)),
                                            PI(B3, PI(eqt(p1, B4, B3, B0), apps(B3, B1, B0))))))),
                  body=lambda n: n[3])
SPEC[IFF] = dict(name="Iff", nlev=0, fam=FA,
                 ty=PI(PROP, PI(PROP, PROP)),
                 body=lambda n: "if ( ( PiL e0 e. ( %s i^i LW ) %s =/= (/) /\\ PiL e0 e. ( %s i^i LW ) %s =/= (/) ) , 1o , (/) )" % (n[0], n[1], n[1], n[0]))
SPEC[INTRO] = dict(name="Iff.intro", nlev=0, fam=FB,
                   ty=PI(PROP, PI(PROP, PI(PI(B1, B1), PI(PI(B1, B3), apps(CN(IFF, []), B3, B2))))),
                   body=lambda n: "(/)")
SPEC[IREC] = dict(name="Iff.rec", nlev=1, fam=FC,
                  ty=PI(PROP, PI(PROP, PI(PI(apps(CN(IFF, []), B1, B0), SRT(p0)),
                                          PI(PI(PI(B2, B2), PI(PI(B2, B4), apps(B2, apps(CN(INTRO, []), B4, B3, B1, B0)))),
                                             PI(apps(CN(IFF, []), B3, B2), apps(B2, B0)))))),
                  body=lambda n: "( ( %s \" { (/) } ) \" { (/) } )" % n[3])
SPEC[NE] = dict(name="Nonempty", nlev=1, fam=FA,
                ty=PI(SRT(p0), PROP),
                body=lambda n: "if ( %s = (/) , (/) , 1o )" % n[0])
SPEC[NEI] = dict(name="Nonempty.intro", nlev=1, fam=FB,
                 ty=PI(SRT(p0), PI(B0, apps(CN(NE, [p0]), B1))),
                 body=lambda n: "(/)")
SPEC[NREC] = dict(name="Nonempty.rec", nlev=1, fam=FC,
                  ty=PI(SRT(p0), PI(PI(apps(CN(NE, [p0]), B0), PROP),
                                    PI(PI(B1, apps(B1, apps(CN(NEI, [p0]), B2, B0))),
                                       PI(apps(CN(NE, [p0]), B2), apps(B2, B0))))),
                  body=lambda n: "(/)")
SPEC[QUOT] = dict(name="Quot", nlev=1, fam=FA,
                  ty=PI(SRT(p0), PI(relty(0), SRT(p0))),
                  body=lambda n: "( %s LQt %s )" % (n[0], n[1]))
SPEC[QMK] = dict(name="Quot.mk", nlev=1, fam=FB,
                 ty=PI(SRT(p0), PI(relty(0), PI(B1, apps(CN(QUOT, [p0]), B2, B1)))),
                 body=lambda n: "( %s LQm <. %s , %s >. )" % (n[0], n[1], n[2]))
SPEC[QLIFT] = dict(name="Quot.lift", nlev=2, fam=FC,
                   ty=PI(SRT(p0), PI(relty(0), PI(SRT(p1), PI(PI(B2, B1),
                       PI(PI(B3, PI(B4, PI(apps(B4, B1, B0), eqt(p1, B4, apps(B3, B2), apps(B3, B1))))),
                          PI(apps(CN(QUOT, [p0]), B4, B3), B3)))))),
                   body=lambda n: "U_ k' e. if ( %s = (/) , { (/) } , %s ) ( %s \" { k' } )" % (n[5], n[5], n[3]))
SPEC[QIND] = dict(name="Quot.ind", nlev=1, fam=FC,
                  ty=PI(SRT(p0), PI(relty(0), PI(PI(apps(CN(QUOT, [p0]), B1, B0), PROP),
                      PI(PI(B2, apps(B1, apps(CN(QMK, [p0]), B3, B2, B0))),
                         PI(apps(CN(QUOT, [p0]), B3, B2), apps(B2, B0)))))),
                  body=lambda n: "(/)")
SPEC[PEXT] = dict(name="propext", nlev=0, fam=FC,
                  ty=PI(PROP, PI(PROP, PI(apps(CN(IFF, []), B1, B0), eqt(SU(z), PROP, B2, B1)))),
                  body=lambda n: "(/)")
SPEC[QSND] = dict(name="Quot.sound", nlev=1, fam=FC,
                  ty=PI(SRT(p0), PI(relty(0), PI(B1, PI(B2, PI(apps(B2, B1, B0),
                      eqt(p0, apps(CN(QUOT, [p0]), B4, B3), apps(CN(QMK, [p0]), B4, B3, B2), apps(CN(QMK, [p0]), B4, B3, B1))))))),
                  body=lambda n: "(/)")
SPEC[CHOICE] = dict(name="Classical.choice", nlev=1, fam=FC,
                    ty=PI(SRT(p0), PI(apps(CN(NE, [p0]), B0), B1)),
                    body=lambda n: "( G ` %s )" % n[0])

TM = "( KPre ` G )"
LVALS = lambda Zs, nl: ["( %s ` %s )" % (Zs, NUM(j)) for j in range(nl)]

# ------------------------------------------------------------------ level lists
LISTS = {}


def list_id(ls):
    if ls not in LISTS:
        LISTS[ls] = "kpl%d" % len(LISTS)
    return LISTS[ls]


def lvmem(p, l):
    """|- enc_l(l) e. ( KLv ` _om )"""
    E = enc_l(l)
    if l[0] == "z":
        a = p.st("omex", [], "_om e. _V")
        b = p.st("pwid", [a], "_om e. ~P _om")
        c = p.st("kulvz", [], "( _om e. ~P _om -> %s e. %s )" % (E, LV))
        return p.st("ax-mp", [b, c], "%s e. %s" % (E, LV))
    if l[0] == "p":
        a = p.st("omex", [], "_om e. _V")
        b = p.st("pwid", [a], "_om e. ~P _om")
        n = nn_lab(p, l[1])
        c = p.st("kulvp", [], "( ( _om e. ~P _om /\\ %s e. _om ) -> %s e. %s )" % (NUM(l[1]), E, LV))
        return p.st("mp2an", [b, n, c], "%s e. %s" % (E, LV))
    if l[0] == "s":
        a = p.st("omex", [], "_om e. _V")
        b = p.st("pwid", [a], "_om e. ~P _om")
        m = lvmem(p, l[1])
        c = p.st("kulvs", [], "( ( _om e. ~P _om /\\ %s e. %s ) -> %s e. %s )" % (enc_l(l[1]), LV, E, LV))
        return p.st("mp2an", [b, m, c], "%s e. %s" % (E, LV))
    raise ValueError(l)


def gen_list(ls):
    lid = list_id(ls)
    U = enc_list(ls)
    # U e. OMM
    p = P(lid + "u", "A concrete list of levels is a list of levels.")
    body = "<. (/) , (/) >."
    zl = lvmem(p, ZL)
    cur = zl
    for k in reversed(range(len(ls))):
        mk = lvmem(p, ls[k])
        nb = "if ( i = %s , %s , %s )" % (NUM(k), enc_l(ls[k]), body)
        cur = p.st("ifcli", [mk, cur], "%s e. %s" % (nb, LV))
        body = nb
    a = p.st("a1i", [cur], "( i e. _om -> %s e. %s )" % (body, LV))
    b = p.st("eqid", [], "%s = %s" % (U, U))
    c = p.st("fmpti", [b, a], "%s : _om --> %s" % (U, LV))
    d1 = p.st("fvex", [], "%s e. _V" % LV)
    d2 = p.st("omex", [], "_om e. _V")
    d = p.st("elmap", [d1, d2], "( %s e. %s <-> %s : _om --> %s )" % (U, OMM, U, LV))
    p.st("mpbir", [c, d], "%s e. %s" % (U, OMM))
    p.done()
    LVS = "( n e. _om |-> ( ( KEv ` ( %s ` n ) ) ` S ) )" % U
    p = P(lid + "cl", "Evaluating a concrete list of levels gives a level assignment.")
    H = "S e. %s" % D1
    Hn = "( %s /\\ n e. _om )" % H
    a = p.st(lid + "u", [], "%s e. %s" % (U, OMM))
    b = p.st("elmapi", [], "( %s e. %s -> %s : _om --> %s )" % (U, OMM, U, LV))
    c = p.st("ax-mp", [a, b], "%s : _om --> %s" % (U, LV))
    c2 = p.st("a1i", [c], "( %s -> %s : _om --> %s )" % (Hn, U, LV))
    d = p.st("simpr", [], "( %s -> n e. _om )" % Hn)
    e = p.st("ffvelcdmd", [c2, d], "( %s -> ( %s ` n ) e. %s )" % (Hn, U, LV))
    f = p.st("simpl", [], "( %s -> S e. %s )" % (Hn, D1))
    g = p.st("kevom", [], "( ( S e. %s /\\ ( %s ` n ) e. %s ) -> ( ( KEv ` ( %s ` n ) ) ` S ) e. _om )" % (D1, U, LV, U))
    h = p.st("syl2anc", [f, e, g], "( %s -> ( ( KEv ` ( %s ` n ) ) ` S ) e. _om )" % (Hn, U))
    i = p.st("fmpttd", [h], "( %s -> %s : _om --> _om )" % (H, LVS))
    j1 = p.st("omex", [], "_om e. _V")
    j2 = p.st("a1i", [j1], "( %s -> _om e. _V )" % H)
    j = p.st("elmapd", [j2, j2], "( %s -> ( %s e. %s <-> %s : _om --> _om ) )" % (H, LVS, D1, LVS))
    p.st("mpbird", [i, j], "( %s -> %s e. %s )" % (H, LVS, D1))
    p.done()
    for k in range(len(ls)):
        N = NUM(k)
        p = P(lid + "v%d" % k, "A value of an evaluated concrete list of levels.")
        H = "S e. %s" % D1
        a1 = p.st("!cong", [], "( n = %s -> ( ( KEv ` ( %s ` n ) ) ` S ) = ( ( KEv ` ( %s ` %s ) ) ` S ) )" % (N, U, U, N))
        a2 = p.st("eqid", [], "%s = %s" % (LVS, LVS))
        a3 = p.st("fvex", [], "( ( KEv ` ( %s ` %s ) ) ` S ) e. _V" % (U, N))
        a4 = p.st("fvmpt", [a1, a2, a3], "( %s e. _om -> ( %s ` %s ) = ( ( KEv ` ( %s ` %s ) ) ` S ) )" % (N, LVS, N, U, N))
        n0 = nn_lab(p, k)
        a5 = p.st("ax-mp", [n0, a4], "( %s ` %s ) = ( ( KEv ` ( %s ` %s ) ) ` S )" % (LVS, N, U, N))
        # ( U ` N ) = L_k
        bodyk = "<. (/) , (/) >."
        for kk in reversed(range(len(ls))):
            bodyk = "if ( i = %s , %s , %s )" % (NUM(kk), enc_l(ls[kk]), bodyk)
        IFN = bodyk.replace("i = ", "%s = " % N)
        b1 = p.st("!cong", [], "( i = %s -> %s = %s )" % (N, bodyk, IFN))
        b2 = p.st("eqid", [], "%s = %s" % (U, U))
        # IFN e. _V : it is a class of the form if ( .. , <. .. >. , .. ) -- ifex over opex
        def ifex_of(s):
            tk = s.split()
            if tk[0] != "if":
                return p.st("opex", [], "%s e. _V" % s)
            # if ( ph , A , B )
            j0 = 2
            # find ', ' at depth 0 after condition
            dpt = 0
            parts = []
            start = 2
            for jj in range(2, len(tk) - 1):
                t = tk[jj]
                if t in ("(", "{", "<."):
                    dpt += 1
                elif t in (")", "}", ">."):
                    dpt -= 1
                elif t == "," and dpt == 0:
                    parts.append(" ".join(tk[start:jj]))
                    start = jj + 1
            parts.append(" ".join(tk[start:len(tk) - 1]))
            la = ifex_of(parts[1])
            lb = ifex_of(parts[2])
            return p.st("ifex", [la, lb], "%s e. _V" % s)
        b4 = ifex_of(IFN)
        b5 = p.st("fvmpt", [b1, b2, b4], "( %s e. _om -> ( %s ` %s ) = %s )" % (N, U, N, IFN))
        b6 = p.st("ax-mp", [nn_lab(p, k), b5], "( %s ` %s ) = %s" % (U, N, IFN))
        cur = b6
        rest = IFN
        for kk in range(k + 1):
            # rest = if ( N = NUM(kk) , A , B )
            cond = "%s = %s" % (N, NUM(kk))
            Ak = enc_l(ls[kk])
            Bk = rest[len("if ( %s , %s , " % (cond, Ak)):-2]
            if kk < k:
                ne = p.st("1n0", [], "1o =/= (/)") if (k, kk) == (1, 0) else None
                assert ne, "only lists of length <= 2"
                c1 = p.st("ifnefalse", [], "( %s =/= %s -> %s = %s )" % (N, NUM(kk), rest, Bk))
                c2 = p.st("ax-mp", [ne, c1], "%s = %s" % (rest, Bk))
                cur = p.st("eqtri", [cur, c2], "( %s ` %s ) = %s" % (U, N, Bk))
                rest = Bk
            else:
                c0 = p.st("eqid", [], "%s = %s" % (N, N))
                c1 = p.st("iftrue", [], "( %s = %s -> %s = %s )" % (N, N, rest, Ak))
                c2 = p.st("ax-mp", [c0, c1], "%s = %s" % (rest, Ak))
                cur = p.st("eqtri", [cur, c2], "( %s ` %s ) = %s" % (U, N, Ak))
        d1 = p.st("fveq2i", [cur], "( KEv ` ( %s ` %s ) ) = ( KEv ` %s )" % (U, N, enc_l(ls[k])))
        d2 = p.st("fveq1i", [d1], "( ( KEv ` ( %s ` %s ) ) ` S ) = ( ( KEv ` %s ) ` S )" % (U, N, enc_l(ls[k])))
        d3 = p.st("eqtri", [a5, d2], "( %s ` %s ) = ( ( KEv ` %s ) ` S )" % (LVS, N, enc_l(ls[k])))
        d4 = p.st("a1i", [d3], "( %s -> ( %s ` %s ) = ( ( KEv ` %s ) ` S ) )" % (H, LVS, N, enc_l(ls[k])))
        ev = Ev(p, "S", TM, {}, None, [])
        cx = Cx(p, None, H, None)
        cx.add(H, p.st("id", [], "( %s -> %s )" % (H, H)))
        le, val = ev.evlev(cx, ls[k])
        p.st("eqtrd", [d4, le], "( %s -> ( %s ` %s ) = %s )" % (H, LVS, N, val))
        p.done()
    return lid


def list_val(l, Sx):
    """value of KEv l at Sx (as produced by evlev)"""
    t = l[0]
    if t == "z":
        return "(/)"
    if t == "p":
        return "( %s ` %s )" % (Sx, NUM(l[1]))
    if t == "s":
        return "suc %s" % list_val(l[1], Sx)
    raise ValueError(l)


def lists_cb(ls):
    lid = list_id(ls)
    return {"cl": lid + "cl", "v": [(lid + "v%d" % k, (lambda l: (lambda Sx: list_val(l, Sx)))(ls[k])) for k in range(len(ls))]}


def collect_lists(e, acc):
    if e[0] == "c":
        if e[2] not in acc:
            acc.append(e[2])
    elif e[0] in ("a", "l", "P"):
        collect_lists(e[1], acc)
        collect_lists(e[2], acc)


# ------------------------------------------------------------------ bodies by dry evaluation
CONSTS = {}
BODYT = {}   # k -> template string in z (level values "( z ` N )")


def const_info(k):
    nl = SPEC[k]["nlev"]
    tmpl = BODYT[k]

    def body(vals):
        s = tmpl
        for j in range(nl):
            s = s.replace("( z ` %s )" % NUM(j), "@V%d@" % j)
        for j in range(nl):
            s = s.replace("@V%d@" % j, vals[j])
        return s
    return dict(nlev=nl, body=body, kpv="kpv%d" % k)


def dry_tele(ty, fam, Sx="z"):
    d = Dry()
    ev = Ev(d, Sx, TM, CONSTS, lists_cb, fam)
    H0 = "( %s e. %s /\\ f e. %s )" % (Sx, D1, D2)
    cx = Cx(d, None, H0, "f")
    for st in ["%s e. %s" % (Sx, D1), "f e. %s" % D2, "%s e. %s" % (TM, D3)]:
        cx.add(st, "x")
    ev.ev(cx, ty, ("top",))
    return ev


for k in range(16):
    sp = SPEC[k]
    ev = dry_tele(sp["ty"], sp["fam"])
    names = [v for (v, D, ch) in ev.tele]
    s = sp["body"](names)
    for (v, D, ch) in reversed(ev.tele):
        s = "LamL %s e. %s %s" % (v, D, s)
    BODYT[k] = s
    CONSTS[k] = const_info(k)


def WG(k, g="G"):
    b = BODYT[k].replace("( G `", "( %s `" % g)
    return "( z e. %s |-> if ( %s e. LW , %s , (/) ) )" % (D1, b, b)


DEF = "( %s X. { (/) } )" % D1


def KPV(k, g="G"):
    return "( KPv%d ` %s )" % (k, g)


def CHAIN(m, g="G"):
    s = DEF
    for k in reversed(range(16)):
        s = "if ( %s = %s , %s , %s )" % (m, NUM(k), KPV(k, g), s)
    return s


MPT = lambda g: "( m e. _om |-> %s )" % CHAIN("m", g)


# ------------------------------------------------------------------ generic lemmas
def kexgen(p, e):
    """|- enc(e) e. KEx"""
    E = enc(e)
    t = e[0]
    if t == "b":
        n = nn_lab(p, e[1])
        a = p.st("kexbv", [], "( %s e. _om -> %s e. KEx )" % (NUM(e[1]), E))
        return p.st("ax-mp", [n, a], "%s e. KEx" % E)
    if t == "S":
        m = lvmem(p, e[1])
        a = p.st("kexso", [], "( %s e. %s -> %s e. KEx )" % (enc_l(e[1]), LV, E))
        return p.st("ax-mp", [m, a], "%s e. KEx" % E)
    if t == "c":
        n = nn_lab(p, e[1])
        U = enc_list(e[2])
        u = p.st(list_id(e[2]) + "u", [], "%s e. %s" % (U, OMM))
        a = p.st("kexco", [], "( ( %s e. _om /\\ %s e. %s ) -> %s e. KEx )" % (NUM(e[1]), U, OMM, E))
        return p.st("mp2an", [n, u, a], "%s e. KEx" % E)
    A, B = enc(e[1]), enc(e[2])
    la = kexgen(p, e[1])
    lb = kexgen(p, e[2])
    tri = "( <. 3o , <. %s , %s >. >. e. KEx /\\ <. 4o , <. %s , %s >. >. e. KEx /\\ <. 5o , <. %s , %s >. >. e. KEx )" % (A, B, A, B, A, B)
    a = p.st("kexbin", [], "( ( %s e. KEx /\\ %s e. KEx ) -> %s )" % (A, B, tri))
    b = p.st("mp2an", [la, lb, a], tri)
    rule = {"a": "simp1i", "l": "simp2i", "P": "simp3i"}[t]
    return p.st(rule, [b], "%s e. KEx" % E)


def lt_lab(p, j, k, memo):
    """|- N_j e. N_k  (j < k)"""
    if (j, k) in memo:
        return memo[(j, k)]
    Nk1 = NUM(k - 1)
    if k - 1 == j:
        a = p.st("elexi", [nn_lab(p, j)], "%s e. _V" % NUM(j))
        b = p.st("sucid", [a], "%s e. suc %s" % (NUM(j), NUM(j)))
    else:
        c = lt_lab(p, j, k - 1, memo)
        b = p.st("ax-mp", [c, p.st("elelsuc", [], "( %s e. %s -> %s e. suc %s )" % (NUM(j), Nk1, NUM(j), Nk1))], "%s e. suc %s" % (NUM(j), Nk1))
    if k <= 9:
        d = p.st("df-%so" % k, [], "%s = suc %s" % (NUM(k), Nk1))
        r = p.st("eleqtrri", [b, d], "%s e. %s" % (NUM(j), NUM(k)))
    else:
        r = b
    memo[(j, k)] = r
    return r


def ne_lab(p, k, j, memo):
    """|- N_k =/= N_j  (j < k)"""
    a = lt_lab(p, j, k, memo)
    b = p.st("elneq", [], "( %s e. %s -> %s =/= %s )" % (NUM(j), NUM(k), NUM(j), NUM(k)))
    c = p.st("ax-mp", [a, b], "%s =/= %s" % (NUM(j), NUM(k)))
    return p.st("necomi", [c], "%s =/= %s" % (NUM(k), NUM(j)))


def ifex_lab(p, s):
    """|- s e. _V for s an if-chain of WG's ending in DEF"""
    tk = s.split()
    if tk[0] == "if":
        dpt, parts, start = 0, [], 2
        for jj in range(2, len(tk) - 1):
            t = tk[jj]
            if t in ("(", "{", "<."):
                dpt += 1
            elif t in (")", "}", ">."):
                dpt -= 1
            elif t == "," and dpt == 0:
                parts.append(" ".join(tk[start:jj]))
                start = jj + 1
        parts.append(" ".join(tk[start:len(tk) - 1]))
        return p.st("ifex", [ifex_lab(p, parts[1]), ifex_lab(p, parts[2])], "%s e. _V" % s)
    if s == DEF:
        a = p.st("ovex", [], "%s e. _V" % D1)
        b = p.st("snex", [], "{ (/) } e. _V")
        return p.st("xpex", [a, b], "%s e. _V" % DEF)
    if s.startswith("( KPv"):
        return p.st("fvex", [], "%s e. _V" % s)
    raise ValueError(s[:80])


def gen_kpre(k):
    p = P("kpre%d" % k, "The prelude model at the name of %s ." % SPEC[k]["name"], ["kpre%d.1 |- G e. _V" % k])
    a1 = p.st("!cong", [], "( g = G -> %s = %s )" % (MPT("g"), MPT("G")))
    a2 = p.st("df-kpre", [], "KPre = ( g e. _V |-> %s )" % MPT("g"))
    a3a = p.st("omex", [], "_om e. _V")
    a3 = p.st("mptex", [a3a], "%s e. _V" % MPT("G"))
    a4 = p.st("fvmpt", [a1, a2, a3], "( G e. _V -> %s = %s )" % (TM, MPT("G")))
    a5 = p.st("ax-mp", ["kpre%d.1" % k, a4], "%s = %s" % (TM, MPT("G")))
    N = NUM(k)
    a6 = p.st("fveq1i", [a5], "( %s ` %s ) = ( %s ` %s )" % (TM, N, MPT("G"), N))
    CN_ = CHAIN(N)
    b1 = p.st("!cong", [], "( m = %s -> %s = %s )" % (N, CHAIN("m"), CN_))
    b2 = p.st("eqid", [], "%s = %s" % (MPT("G"), MPT("G")))
    b3 = ifex_lab(p, CN_)
    b4 = p.st("fvmpt", [b1, b2, b3], "( %s e. _om -> ( %s ` %s ) = %s )" % (N, MPT("G"), N, CN_))
    b5 = p.st("ax-mp", [nn_lab(p, k), b4], "( %s ` %s ) = %s" % (MPT("G"), N, CN_))
    cur = p.st("eqtri", [a6, b5], "( %s ` %s ) = %s" % (TM, N, CN_))
    rest = CN_
    memo = {}
    for j in range(k + 1):
        Wj = KPV(j)
        pre = "if ( %s = %s , %s , " % (N, NUM(j), Wj)
        assert rest.startswith(pre)
        Bj = rest[len(pre):-2]
        if j < k:
            ne = ne_lab(p, k, j, memo)
            c1 = p.st("ifnefalse", [], "( %s =/= %s -> %s = %s )" % (N, NUM(j), rest, Bj))
            c2 = p.st("ax-mp", [ne, c1], "%s = %s" % (rest, Bj))
            cur = p.st("eqtri", [cur, c2], "( %s ` %s ) = %s" % (TM, N, Bj))
            rest = Bj
        else:
            c0 = p.st("eqid", [], "%s = %s" % (N, N))
            c1 = p.st("iftrue", [], "( %s = %s -> %s = %s )" % (N, N, rest, Wj))
            c2 = p.st("ax-mp", [c0, c1], "%s = %s" % (rest, Wj))
            cur = p.st("eqtri", [cur, c2], "( %s ` %s ) = %s" % (TM, N, Wj))
    d1 = p.st("!cong", [], "( g = G -> %s = %s )" % (WG(k, "g"), WG(k, "G")))
    d2 = p.st("df-kpv%d" % k, [], "KPv%d = ( g e. _V |-> %s )" % (k, WG(k, "g")))
    d3a = p.st("ovex", [], "%s e. _V" % D1)
    d3 = p.st("mptex", [d3a], "%s e. _V" % WG(k, "G"))
    d4 = p.st("fvmpt", [d1, d2, d3], "( G e. _V -> %s = %s )" % (KPV(k), WG(k)))
    d5 = p.st("ax-mp", ["kpre%d.1" % k, d4], "%s = %s" % (KPV(k), WG(k)))
    p.st("eqtri", [cur, d5], "( %s ` %s ) = %s" % (TM, N, WG(k)))
    p.done()


def gen_kpwcl(k):
    p = P("kpwcl%d" % k, "The (guarded) value of %s is an assignment of values to level assignments." % SPEC[k]["name"], ["kpwcl%d.1 |- G e. _V" % k])
    b = BODYT[k]
    H = "z e. %s" % D1
    I = "if ( %s e. LW , %s , (/) )" % (b, b)
    a1 = p.st("simpr", [], "( ( %s /\\ %s e. LW ) -> %s e. LW )" % (H, b, b))
    a2 = p.st("lw0", [], "(/) e. LW")
    a3 = p.st("a1i", [a2], "( ( %s /\\ -. %s e. LW ) -> (/) e. LW )" % (H, b))
    a4 = p.st("ifclda", [a1, a3], "( %s -> %s e. LW )" % (H, I))
    a5 = p.st("eqid", [], "%s = %s" % (WG(k), WG(k)))
    a6 = p.st("fmpti", [a5, a4], "%s : %s --> LW" % (WG(k), D1))
    a7 = p.st("lwex", [], "LW e. _V")
    a8 = p.st("ovex", [], "%s e. _V" % D1)
    a9 = p.st("elmap", [a7, a8], "( %s e. ( LW ^m %s ) <-> %s : %s --> LW )" % (WG(k), D1, WG(k), D1))
    b1 = p.st("mpbir", [a6, a9], "%s e. ( LW ^m %s )" % (WG(k), D1))
    d1 = p.st("!cong", [], "( g = G -> %s = %s )" % (WG(k, "g"), WG(k, "G")))
    d2 = p.st("df-kpv%d" % k, [], "KPv%d = ( g e. _V |-> %s )" % (k, WG(k, "g")))
    d3a = p.st("ovex", [], "%s e. _V" % D1)
    d3 = p.st("mptex", [d3a], "%s e. _V" % WG(k, "G"))
    d4 = p.st("fvmpt", [d1, d2, d3], "( G e. _V -> %s = %s )" % (KPV(k), WG(k)))
    d5 = p.st("ax-mp", ["kpwcl%d.1" % k, d4], "%s = %s" % (KPV(k), WG(k)))
    p.st("eqeltri", [d5, b1], "%s e. ( LW ^m %s )" % (KPV(k), D1))
    p.done()


def gen_kprecl():
    p = P("kprecl", "The prelude model is an assignment of values to names.", ["kprecl.1 |- G e. _V"])
    a1 = p.st("!cong", [], "( g = G -> %s = %s )" % (MPT("g"), MPT("G")))
    a2 = p.st("df-kpre", [], "KPre = ( g e. _V |-> %s )" % MPT("g"))
    a3a = p.st("omex", [], "_om e. _V")
    a3 = p.st("mptex", [a3a], "%s e. _V" % MPT("G"))
    a4 = p.st("fvmpt", [a1, a2, a3], "( G e. _V -> %s = %s )" % (TM, MPT("G")))
    a5 = p.st("ax-mp", ["kprecl.1", a4], "%s = %s" % (TM, MPT("G")))
    WM = "( LW ^m %s )" % D1
    d1 = p.st("lw0", [], "(/) e. LW")
    d2 = p.st("fconst6g", [], "( (/) e. LW -> %s : %s --> LW )" % (DEF, D1))
    d3 = p.st("ax-mp", [d1, d2], "%s : %s --> LW" % (DEF, D1))
    d4 = p.st("lwex", [], "LW e. _V")
    d5 = p.st("ovex", [], "%s e. _V" % D1)
    d6 = p.st("elmap", [d4, d5], "( %s e. %s <-> %s : %s --> LW )" % (DEF, WM, DEF, D1))
    cur = p.st("mpbir", [d3, d6], "%s e. %s" % (DEF, WM))
    s = DEF
    for k in reversed(range(16)):
        w = p.st("kpwcl%d" % k, ["kprecl.1"], "%s e. %s" % (KPV(k), WM))
        s2 = "if ( m = %s , %s , %s )" % (NUM(k), KPV(k), s)
        cur = p.st("ifcli", [w, cur], "%s e. %s" % (s2, WM))
        s = s2
    e1 = p.st("a1i", [cur], "( m e. _om -> %s e. %s )" % (s, WM))
    e2 = p.st("eqid", [], "%s = %s" % (MPT("G"), MPT("G")))
    e3 = p.st("fmpti", [e2, e1], "%s : _om --> %s" % (MPT("G"), WM))
    e4 = p.st("ovex", [], "%s e. _V" % WM)
    e5 = p.st("omex", [], "_om e. _V")
    e6 = p.st("elmap", [e4, e5], "( %s e. %s <-> %s : _om --> %s )" % (MPT("G"), D3, MPT("G"), WM))
    e7 = p.st("mpbir", [e3, e6], "%s e. %s" % (MPT("G"), D3))
    p.st("eqeltri", [a5, e7], "%s e. %s" % (TM, D3))
    p.done()


def gen_kpex(k):
    p = P("kpex%d" % k, "The type of %s is an expression." % SPEC[k]["name"])
    kexgen(p, SPEC[k]["ty"])
    p.done()


FINAL = {}


def gen_kpt(k):
    sp = SPEC[k]
    p = P("kpt%d" % k, "The value of %s lies in the value of its type." % sp["name"], ["kpt%d.1 |- G e. _V" % k])
    if k == CHOICE:
        H0 = "( %s /\\ ( S e. %s /\\ R e. %s ) )" % (CHHYP, D1, D2)
        cx = Cx(p, None, H0, "R")
        cx.add("S e. %s" % D1, p.st("simprl", [], "( %s -> S e. %s )" % (H0, D1)))
        cx.add("R e. %s" % D2, p.st("simprr", [], "( %s -> R e. %s )" % (H0, D2)))
        cx.add(CHHYP, p.st("simpl", [], "( %s -> %s )" % (H0, CHHYP)))
    else:
        H0 = "( S e. %s /\\ R e. %s )" % (D1, D2)
        cx = Cx(p, None, H0, "R")
        cx.add("S e. %s" % D1, p.st("simpl", [], "( %s -> S e. %s )" % (H0, D1)))
        cx.add("R e. %s" % D2, p.st("simpr", [], "( %s -> R e. %s )" % (H0, D2)))
    kc = p.st("kprecl", ["kpt%d.1" % k], "%s e. %s" % (TM, D3))
    cx.add("%s e. %s" % (TM, D3), p.st("a1i", [kc], "( %s -> %s e. %s )" % (H0, TM, D3)))
    ev = Ev(p, "S", TM, CONSTS, lists_cb, sp["fam"], "kpt%d.1" % k)
    leq, sem = ev.ev(cx, sp["ty"], ("top",))
    names = [v for (v, D, ch) in ev.tele]
    body = sp["body"](names)
    chn, cod = ev.cod
    lab = FINAL[k](p, ev, chn, body, cod)
    cur_b, cur_c = body, cod
    for i in reversed(range(len(ev.tele))):
        v, D, ch = ev.tele[i]
        parent = ev.tele[i - 1][2] if i > 0 else cx
        r = p.st("ralrimiva", [lab], "( %s -> A. %s e. %s %s e. %s )" % (parent.H, v, D, cur_b, cur_c))
        dv0 = p.st("lwex", [], "LW e. _V")
        dv1 = p.st("inex2", [dv0], "%s e. _V" % D)
        dv = p.st("a1i", [dv1], "( %s -> %s e. _V )" % (parent.H, D))
        lp = p.st("lamlpi", [], "( ( %s e. _V /\\ A. %s e. %s %s e. %s ) -> LamL %s e. %s %s e. PiL %s e. %s %s )" % (D, v, D, cur_b, cur_c, v, D, cur_b, v, D, cur_c))
        cur_b = "LamL %s e. %s %s" % (v, D, cur_b)
        cur_c = "PiL %s e. %s %s" % (v, D, cur_c)
        lab = p.st("syl2anc", [dv, r, lp], "( %s -> %s e. %s )" % (parent.H, cur_b, cur_c))
    assert cur_c == sem, (cur_c[:200], sem[:200])
    assert cur_b == CONSTS[k]["body"](LVALS("S", sp["nlev"])), (cur_b[:200],)
    p.st("eleqtrrd", [lab, leq], "( %s -> %s e. %s )" % (H0, cur_b, IV(enc(sp["ty"]), VS("S", "R", TM))))
    p.done()


def gen_kplw(k):
    sp = SPEC[k]
    Bz = CONSTS[k]["body"](LVALS("Z", sp["nlev"]))
    TY = enc(sp["ty"])
    VZ = VS("Z", Z0, TM)
    p = P("kplw%d" % k, "The value of %s lies in ` LW ` ." % sp["name"], ["kplw%d.1 |- G e. _V" % k])
    H = ("( %s /\\ Z e. %s )" % (CHHYP, D1)) if k == CHOICE else ("Z e. %s" % D1)
    a0 = p.st("kzcl", [], "( %s e. %s /\\ %s e. %s )" % (Z0, D1, Z0, D2))
    a1 = p.st("simpri", [a0], "%s e. %s" % (Z0, D2))
    if k == CHOICE:
        a2 = p.st("kpt%d" % k, ["kplw%d.1" % k], "( ( %s /\\ ( Z e. %s /\\ %s e. %s ) ) -> %s e. %s )" % (CHHYP, D1, Z0, D2, Bz, IV(TY, VZ)))
        a2b = p.st("simpr", [], "( %s -> Z e. %s )" % (H, D1))
        a2c = p.st("simpl", [], "( %s -> %s )" % (H, CHHYP))
        a2d = p.st("jca", [a2b, p.st("a1i", [a1], "( %s -> %s e. %s )" % (H, Z0, D2))], "( %s -> ( Z e. %s /\\ %s e. %s ) )" % (H, D1, Z0, D2))
        a3 = p.st("syl2anc", [a2c, a2d, a2], "( %s -> %s e. %s )" % (H, Bz, IV(TY, VZ)))
    else:
        a2 = p.st("kpt%d" % k, ["kplw%d.1" % k], "( ( Z e. %s /\\ %s e. %s ) -> %s e. %s )" % (D1, Z0, D2, Bz, IV(TY, VZ)))
        a3 = p.st("mpan2", [a1, a2], "( %s -> %s e. %s )" % (H, Bz, IV(TY, VZ)))
    b0 = p.st("kpex%d" % k, [], "%s e. KEx" % TY)
    b1 = p.st("kprecl", ["kplw%d.1" % k], "%s e. %s" % (TM, D3))
    b2 = p.st("a1i", [a1], "( %s -> %s e. %s )" % (H, Z0, D2))
    b3 = p.st("a1i", [b1], "( %s -> %s e. %s )" % (H, TM, D3))
    b4 = p.st("simpr", [], "( %s -> Z e. %s )" % (H, D1)) if k == CHOICE else p.st("id", [], "( %s -> %s )" % (H, H))
    b5 = p.st("3jca", [b4, b2, b3], "( %s -> ( Z e. %s /\\ %s e. %s /\\ %s e. %s ) )" % (H, D1, Z0, D2, TM, D3))
    b6 = p.st("kilw", [], "( ( %s e. KEx /\\ ( Z e. %s /\\ %s e. %s /\\ %s e. %s ) ) -> %s e. LW )" % (TY, D1, Z0, D2, TM, D3, IV(TY, VZ)))
    b7 = p.st("sylancr", [b0, b5, b6], "( %s -> %s e. LW )" % (H, IV(TY, VZ)))
    b8 = p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (IV(TY, VZ), Bz, IV(TY, VZ), Bz))
    p.st("syl2anc", [b7, a3, b8], "( %s -> %s e. LW )" % (H, Bz))
    p.done()


def gen_kpv(k):
    sp = SPEC[k]
    Bz = CONSTS[k]["body"](LVALS("Z", sp["nlev"]))
    Bzz = BODYT[k]
    N = NUM(k)
    p = P("kpv%d" % k, "The prelude model's value of %s at a level assignment." % sp["name"], ["kpv%d.1 |- G e. _V" % k])
    H = ("( %s /\\ Z e. %s )" % (CHHYP, D1)) if k == CHOICE else ("Z e. %s" % D1)
    I = "if ( %s e. LW , %s , (/) )" % (Bz, Bz)
    Iz = "if ( %s e. LW , %s , (/) )" % (Bzz, Bzz)
    a1 = p.st("kpre%d" % k, ["kpv%d.1" % k], "( %s ` %s ) = %s" % (TM, N, WG(k)))
    a2 = p.st("fveq1i", [a1], "( ( %s ` %s ) ` Z ) = ( %s ` Z )" % (TM, N, WG(k)))
    e1 = p.st("kplw%d" % k, ["kpv%d.1" % k], "( %s -> %s e. LW )" % (H, Bz))
    e2 = p.st("iftrue", [], "( %s e. LW -> %s = %s )" % (Bz, I, Bz))
    e3 = p.st("syl", [e1, e2], "( %s -> %s = %s )" % (H, I, Bz))
    e4 = p.st("eqeltrd", [e3, e1], "( %s -> %s e. LW )" % (H, I))
    f1 = p.st("eqidd", [], "( %s -> %s = %s )" % (H, WG(k), WG(k)))
    f2a = p.st("!cong", [], "( z = Z -> %s = %s )" % (Iz, I))
    f2b = p.st("simpr", [], "( ( %s /\\ z = Z ) -> z = Z )" % H)
    zin = p.st("simpr", [], "( %s -> Z e. %s )" % (H, D1)) if k == CHOICE else None
    f2 = p.st("syl", [f2b, f2a], "( ( %s /\\ z = Z ) -> %s = %s )" % (H, Iz, I))
    f3 = zin if k == CHOICE else p.st("id", [], "( %s -> %s )" % (H, H))
    f4 = p.st("fvmptd", [f1, f2, f3, e4], "( %s -> ( %s ` Z ) = %s )" % (H, WG(k), I))
    f5 = p.st("eqtrd", [f4, e3], "( %s -> ( %s ` Z ) = %s )" % (H, WG(k), Bz))
    p.st("eqtrid", [a2, f5], "( %s -> ( ( %s ` %s ) ` Z ) = %s )" % (H, TM, N, Bz))
    p.done()


# ------------------------------------------------------------------ final facts
def fin_eq(p, ev, ch, body, cod):
    a = p.st("leqprop", [], "%s e. 2o" % body)
    b = p.st("lsort0", [], "( LSort ` (/) ) = 2o")
    c = p.st("eleqtrri", [a, b], "%s e. ( LSort ` (/) )" % body)
    assert cod == "( LSort ` (/) )", cod
    return p.st("a1i", [c], "( %s -> %s e. %s )" % (ch.H, body, cod))


def fin_refl(p, ev, ch, body, cod):
    v = ev.tele[1][0]
    assert cod == "if ( %s = %s , 1o , (/) )" % (v, v), cod
    a = p.st("eqid", [], "%s = %s" % (v, v))
    b = p.st("iftrue", [], "( %s = %s -> %s = 1o )" % (v, v, cod))
    c = p.st("ax-mp", [a, b], "%s = 1o" % cod)
    d = p.st("0lt1o", [], "(/) e. 1o")
    e = p.st("eleqtrri", [d, c], "(/) e. %s" % cod)
    return p.st("a1i", [e], "( %s -> (/) e. %s )" % (ch.H, cod))


FINAL[EQ] = fin_eq
FINAL[REFL] = fin_refl


# ------------------------------------------------------------------ helpers for final facts
def split_bind(st, kw):
    tk = st.split()
    assert tk[0] == kw, st[:80]
    v = tk[1]
    j = term_end(tk, 3)
    return v, " ".join(tk[3:j]), " ".join(tk[j:])


def pil_app(p, H, F, PI_, X, lF, lX):
    w, D, C = split_bind(PI_, "PiL")
    C2 = subst(C, w, X)
    h = p.st("!cong", [], "( %s = %s -> %s = %s )" % (w, X, C, C2))
    a = p.st("pilapp", [h], "( ( %s e. %s /\\ %s e. %s ) -> ( %s \" { %s } ) e. %s )" % (F, PI_, X, D, F, X, C2))
    return p.st("syl2anc", [lF, lX, a], "( %s -> ( %s \" { %s } ) e. %s )" % (H, F, X, C2)), C2


def beta_(p, H, LAM, X, lX):
    v, D, B = split_bind(LAM, "LamL")
    B2 = subst(B, v, X)
    h = p.st("!cong", [], "( %s = %s -> %s = %s )" % (v, X, B, B2))
    a = p.st("lamlbeta", [h], "( %s e. %s -> ( %s \" { %s } ) = %s )" % (X, D, LAM, X, B2))
    return p.st("syl", [lX, a], "( %s -> ( %s \" { %s } ) = %s )" % (H, LAM, X, B2)), B2


def inLW(p, H, X, A, lA, lW):
    return p.st("elind", [lA, lW], "( %s -> %s e. ( %s i^i LW ) )" % (H, X, A))


def strip(p, H, X, A, lab):
    """from ( H -> X e. ( A i^i LW ) ) get ( H -> X e. A ), ( H -> X e. LW )"""
    a = p.st("elin1d", [lab], "( %s -> %s e. %s )" % (H, X, A))
    b = p.st("elin2d", [lab], "( %s -> %s e. LW )" % (H, X))
    return a, b


def bfact(ev, ch, i):
    v, D, _ = ev.tele[i]
    return v, D[2:-len(" i^i LW )")], ch.need("%s e. %s" % (v, D))


def gen_generic():
    p = P("kpelif", "Membership in a proposition that is true exactly when ph holds.")
    I = "if ( ph , 1o , (/) )"
    a1 = p.st("iftrue", [], "( ph -> %s = 1o )" % I)
    a2 = p.st("eleq2d", [a1], "( ph -> ( A e. %s <-> A e. 1o ) )" % I)
    a3 = p.st("el1o", [], "( A e. 1o <-> A = (/) )")
    a4 = p.st("bitrdi", [a2, a3], "( ph -> ( A e. %s <-> A = (/) ) )" % I)
    a5 = p.st("biimpa", [a4], "( ( ph /\\ A e. %s ) -> A = (/) )" % I)
    a6 = p.st("simpl", [], "( ( ph /\\ A e. %s ) -> ph )" % I)
    a7 = p.st("jca", [a6, a5], "( ( ph /\\ A e. %s ) -> ( ph /\\ A = (/) ) )" % I)
    a8 = p.st("ex", [a7], "( ph -> ( A e. %s -> ( ph /\\ A = (/) ) ) )" % I)
    b1 = p.st("iffalse", [], "( -. ph -> %s = (/) )" % I)
    b2 = p.st("eleq2d", [b1], "( -. ph -> ( A e. %s <-> A e. (/) ) )" % I)
    b3 = p.st("noel", [], "-. A e. (/)")
    b4 = p.st("mtbiri", [b3, b2], "( -. ph -> -. A e. %s )" % I)
    b5 = p.st("pm2.21d", [b4], "( -. ph -> ( A e. %s -> ( ph /\\ A = (/) ) ) )" % I)
    p.st("pm2.61i", [a8, b5], "( A e. %s -> ( ph /\\ A = (/) ) )" % I)
    p.done()
    p = P("kpelif2", "Membership in a proposition that is true exactly when ph fails.")
    I = "if ( ph , (/) , 1o )"
    a1 = p.st("iffalse", [], "( -. ph -> %s = 1o )" % I)
    a2 = p.st("eleq2d", [a1], "( -. ph -> ( A e. %s <-> A e. 1o ) )" % I)
    a3 = p.st("el1o", [], "( A e. 1o <-> A = (/) )")
    a4 = p.st("bitrdi", [a2, a3], "( -. ph -> ( A e. %s <-> A = (/) ) )" % I)
    a5 = p.st("biimpa", [a4], "( ( -. ph /\\ A e. %s ) -> A = (/) )" % I)
    a6 = p.st("simpl", [], "( ( -. ph /\\ A e. %s ) -> -. ph )" % I)
    a7 = p.st("jca", [a6, a5], "( ( -. ph /\\ A e. %s ) -> ( -. ph /\\ A = (/) ) )" % I)
    a8 = p.st("ex", [a7], "( -. ph -> ( A e. %s -> ( -. ph /\\ A = (/) ) ) )" % I)
    b1 = p.st("iftrue", [], "( ph -> %s = (/) )" % I)
    b2 = p.st("eleq2d", [b1], "( ph -> ( A e. %s <-> A e. (/) ) )" % I)
    b3 = p.st("noel", [], "-. A e. (/)")
    b4 = p.st("mtbiri", [b3, b2], "( ph -> -. A e. %s )" % I)
    b5 = p.st("pm2.21d", [b4], "( ph -> ( A e. %s -> ( -. ph /\\ A = (/) ) ) )" % I)
    p.st("pm2.61i", [b5, a8], "( A e. %s -> ( -. ph /\\ A = (/) ) )" % I)
    p.done()
    p = P("kp2ne", "A true proposition contains the empty set.")
    H = "( P e. 2o /\\ P =/= (/) )"
    a1 = p.st("simpr", [], "( %s -> P =/= (/) )" % H)
    a2 = p.st("n0", [], "( P =/= (/) <-> E. w w e. P )")
    a3 = p.st("sylib", [a1, a2], "( %s -> E. w w e. P )" % H)
    a4 = p.st("lprfin", [], "( ( P e. 2o /\\ w e. P ) -> (/) e. P )")
    a5 = p.st("adantlr", [a4], "( ( %s /\\ w e. P ) -> (/) e. P )" % H)
    p.st("exlimddv", [a3, a5], "( %s -> (/) e. P )" % H)
    p.done()
    p = P("kp2in", "A proposition consists of elements of ` LW ` .")
    a1 = p.st("lw2oel", [], "( ( P e. 2o /\\ w e. P ) -> w e. LW )")
    a2 = p.st("ex", [a1], "( P e. 2o -> ( w e. P -> w e. LW ) )")
    a3 = p.st("ssrdv", [a2], "( P e. 2o -> P C_ LW )")
    a4 = p.st("dfss2", [], "( P C_ LW <-> ( P i^i LW ) = P )")
    p.st("sylib", [a3, a4], "( P e. 2o -> ( P i^i LW ) = P )")
    p.done()
    p = P("kpsom", "A level assignment takes natural-number values.")
    H = "( S e. %s /\\ A e. _om )" % D1
    a1 = p.st("simpl", [], "( %s -> S e. %s )" % (H, D1))
    a2 = p.st("elmapi", [], "( S e. %s -> S : _om --> _om )" % D1)
    a3 = p.st("syl", [a1, a2], "( %s -> S : _om --> _om )" % H)
    a4 = p.st("simpr", [], "( %s -> A e. _om )" % H)
    p.st("ffvelcdmd", [a3, a4], "( %s -> ( S ` A ) e. _om )" % H)
    p.done()


def lw_of(p, H, X, lmem_inter):
    return p.st("elin2d", [lmem_inter], "( %s -> %s e. LW )" % (H, X))


def lwel_(p, H, A, X, lA, lX):
    a = p.st("lwel", [], "( ( %s e. LW /\\ %s e. %s ) -> %s e. LW )" % (A, X, A, X))
    return p.st("syl2anc", [lA, lX, a], "( %s -> %s e. LW )" % (H, X))


def prop_of_sort0(p, H, X, lab):
    """( H -> X e. ( LSort ` (/) ) ) -> ( H -> X e. 2o )"""
    a = p.st("lsort0", [], "( LSort ` (/) ) = 2o")
    return p.st("eleqtrdi", [lab, a], "( %s -> %s e. 2o )" % (H, X))


def fin_erec(p, ev, ch, body, cod):
    H = ch.H
    t0, t1, tp, tpp, u0, u1 = [v for (v, D, c) in ev.tele]
    _, Du1, l_u1 = bfact(ev, ch, 5)
    _, Dm, l_m = bfact(ev, ch, 3)
    a1 = p.st("elin1d", [l_u1], "( %s -> %s e. %s )" % (H, u1, Du1))
    a2 = p.st("kpelif", [], "( %s e. %s -> ( %s = %s /\\ %s = (/) ) )" % (u1, Du1, t1, u0, u1))
    a3 = p.st("syl", [a1, a2], "( %s -> ( %s = %s /\\ %s = (/) ) )" % (H, t1, u0, u1))
    e1 = p.st("simpld", [a3], "( %s -> %s = %s )" % (H, t1, u0))
    e2 = p.st("simprd", [a3], "( %s -> %s = (/) )" % (H, u1))
    e3 = p.st("eqcomd", [e1], "( %s -> %s = %s )" % (H, u0, t1))
    s1 = p.st("sneqd", [e3], "( %s -> { %s } = { %s } )" % (H, u0, t1))
    s2 = p.st("imaeq2d", [s1], "( %s -> ( %s \" { %s } ) = ( %s \" { %s } ) )" % (H, tp, u0, tp, t1))
    s3 = p.st("sneqd", [e2], "( %s -> { %s } = { (/) } )" % (H, u1))
    s4 = p.st("imaeq12d", [s2, s3], "( %s -> %s = ( ( %s \" { %s } ) \" { (/) } ) )" % (H, cod, tp, t1))
    m1 = p.st("elin1d", [l_m], "( %s -> %s e. %s )" % (H, tpp, Dm))
    return p.st("eleqtrrd", [m1, s4], "( %s -> %s e. %s )" % (H, body, cod))


def fin_iff(p, ev, ch, body, cod):
    a = p.st("1oel2o", [], "1o e. 2o")
    b = p.st("0el2o", [], "(/) e. 2o")
    c = p.st("ifcli", [a, b], "%s e. 2o" % body)
    d = p.st("lsort0", [], "( LSort ` (/) ) = 2o")
    e = p.st("eleqtrri", [c, d], "%s e. ( LSort ` (/) )" % body)
    return p.st("a1i", [e], "( %s -> %s e. %s )" % (ch.H, body, cod))


def pil_rename(p, PI_, nv):
    """|- PI_ = PI_' with the binder renamed to nv"""
    w, D, C = split_bind(PI_, "PiL")
    C2 = subst(C, w, nv)
    h = p.st("!cong", [], "( %s = %s -> %s = %s )" % (w, nv, C, C2))
    PI2 = "PiL %s e. %s %s" % (nv, D, C2)
    return p.st("kupilcbv", [h], "%s = %s" % (PI_, PI2)), PI2


def to_alpha(p, H, X, Q, P_, lab):
    """( H -> X e. Q ) -> ( H -> X e. P_ ) where P_ is Q with its binder renamed"""
    if Q == P_:
        return lab
    w = split_bind(P_, "PiL")[0]
    r, Q2 = pil_rename(p, Q, w)
    assert Q2 == P_, (Q2, P_)
    return p.st("eleqtrdi", [lab, r], "( %s -> %s e. %s )" % (H, X, P_))


def fin_intro(p, ev, ch, body, cod):
    H = ch.H
    cond = cod[len("if ( "):cod.index(" , 1o , (/) )")]
    Ps = [c[:-len(" =/= (/)")] for c in cond[2:-2].split(" /\\ ")]
    labs = []
    for i, P_ in zip((2, 3), Ps):
        v, Q, lab = bfact(ev, ch, i)
        a = p.st("elin1d", [lab], "( %s -> %s e. %s )" % (H, v, Q))
        a2 = to_alpha(p, H, v, Q, P_, a)
        labs.append(p.st("syl", [a2, p.st("ne0i", [], "( %s e. %s -> %s =/= (/) )" % (v, P_, P_))], "( %s -> %s =/= (/) )" % (H, P_)))
    c = p.st("jca", labs, "( %s -> %s )" % (H, cond))
    d = p.st("iftrue", [], "( %s -> %s = 1o )" % (cond, cod))
    e = p.st("syl", [c, d], "( %s -> %s = 1o )" % (H, cod))
    f = p.st("0lt1o", [], "(/) e. 1o")
    g = p.st("a1i", [f], "( %s -> (/) e. 1o )" % H)
    return p.st("eleqtrrd", [g, e], "( %s -> (/) e. %s )" % (H, cod))


def pil2o(p, H, PI_, cod_lab):
    """( H -> C e. 2o ) for the constant codomain C of PI_ -> ( H -> PI_ e. 2o )"""
    r0, PI2 = pil_rename(p, PI_, "j0")
    w, D, C = split_bind(PI2, "PiL")
    x = p.st("adantr", [cod_lab], "( ( %s /\\ %s e. %s ) -> %s e. 2o )" % (H, w, D, C))
    r = p.st("ralrimiva", [x], "( %s -> A. %s e. %s %s e. 2o )" % (H, w, D, C))
    q = p.st("pilprop", [], "( A. %s e. %s %s e. 2o -> %s e. 2o )" % (w, D, C, PI2))
    q2 = p.st("syl", [r, q], "( %s -> %s e. 2o )" % (H, PI2))
    return p.st("eqeltrid", [r0, q2], "( %s -> %s e. 2o )" % (H, PI_))


def fin_irec(p, ev, ch, body, cod):
    H = ch.H
    t0, t1, tp, tpp, u0 = [v for (v, D, c) in ev.tele]
    _, Du0, l_u0 = bfact(ev, ch, 4)
    _, Dint, l_int = bfact(ev, ch, 3)
    _, D0, l_t0 = bfact(ev, ch, 0)
    _, D1_, l_t1 = bfact(ev, ch, 1)
    a1 = p.st("elin1d", [l_u0], "( %s -> %s e. %s )" % (H, u0, Du0))
    cond = Du0[len("if ( "):Du0.index(" , 1o , (/) )")]
    a2 = p.st("kpelif", [], "( %s e. %s -> ( %s /\\ %s = (/) ) )" % (u0, Du0, cond, u0))
    a3 = p.st("syl", [a1, a2], "( %s -> ( %s /\\ %s = (/) ) )" % (H, cond, u0))
    cA, cB = cond[2:-2].split(" /\\ ")
    a4 = p.st("simpld", [a3], "( %s -> %s )" % (H, cond))
    nA = p.st("simpld", [a4], "( %s -> %s )" % (H, cA))
    nB = p.st("simprd", [a4], "( %s -> %s )" % (H, cB))
    u0z = p.st("simprd", [a3], "( %s -> %s = (/) )" % (H, u0))
    PA_ = cA[:-len(" =/= (/)")]
    PB_ = cB[:-len(" =/= (/)")]
    p0_ = prop_of_sort0(p, H, t0, p.st("elin1d", [l_t0], "( %s -> %s e. ( LSort ` (/) ) )" % (H, t0)))
    p1_ = prop_of_sort0(p, H, t1, p.st("elin1d", [l_t1], "( %s -> %s e. ( LSort ` (/) ) )" % (H, t1)))
    lw0h = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( %s -> (/) e. LW )" % H)
    w1, Q1in, rest = split_bind(Dint, "PiL")
    Q1 = Q1in[2:-len(" i^i LW )")]
    zs = []
    for (P_, cl, nl) in ((PA_, p1_, nA), (PB_, p0_, nB)):
        P2 = pil2o(p, H, P_, cl)
        z = p.st("kp2ne", [], "( ( %s e. 2o /\\ %s =/= (/) ) -> (/) e. %s )" % (P_, P_, P_))
        zs.append(p.st("syl2anc", [P2, nl, z], "( %s -> (/) e. %s )" % (H, P_)))
    # rename to the binders of the intro domain
    zA = zs[0]
    wq = split_bind(Q1, "PiL")[0]
    r1, Q1b = pil_rename(p, PA_, wq)
    assert Q1b == Q1, (Q1b, Q1)
    zA2 = p.st("eleqtrdi", [zA, r1], "( %s -> (/) e. %s )" % (H, Q1))
    zAi = inLW(p, H, "(/)", Q1, zA2, lw0h)
    m0 = p.st("elin1d", [l_int], "( %s -> %s e. %s )" % (H, tpp, Dint))
    m1, C1 = pil_app(p, H, tpp, Dint, "(/)", m0, zAi)
    w2, Q2in, rest2 = split_bind(C1, "PiL")
    Q2 = Q2in[2:-len(" i^i LW )")]
    wq2 = split_bind(Q2, "PiL")[0]
    r2, Q2b = pil_rename(p, PB_, wq2)
    assert Q2b == Q2, (Q2b, Q2)
    zB2 = p.st("eleqtrdi", [zs[1], r2], "( %s -> (/) e. %s )" % (H, Q2))
    zBi = inLW(p, H, "(/)", Q2, zB2, lw0h)
    F1 = "( %s \" { (/) } )" % tpp
    m2, C2 = pil_app(p, H, F1, C1, "(/)", m1, zBi)
    inner = C2[len("( %s \" { " % tp):-len(" } )")]
    # inner = ( ( LamL z' e. D' LamL z" e. D'' (/) " { (/) } ) " { (/) } )
    LAM = inner[4:inner.index(" \" { (/) } ) \" { (/) } )")]
    v1, Dv1, B1 = split_bind(LAM, "LamL")
    v2, Dv2, B2 = split_bind(B1, "LamL")
    assert B2 == "(/)"
    g1 = p.st("laml0", [], "%s = (/)" % B1)
    g2 = p.st("!cong", [], "( %s = (/) -> %s = LamL %s e. %s (/) )" % (B1, LAM, v1, Dv1))
    g3 = p.st("ax-mp", [g1, g2], "%s = LamL %s e. %s (/)" % (LAM, v1, Dv1))
    g4 = p.st("laml0", [], "LamL %s e. %s (/) = (/)" % (v1, Dv1))
    g5 = p.st("eqtri", [g3, g4], "%s = (/)" % LAM)
    g6 = p.st("imaeq1i", [g5], "( %s \" { (/) } ) = ( (/) \" { (/) } )" % LAM)
    g7 = p.st("0ima", [], "( (/) \" { (/) } ) = (/)")
    g8 = p.st("eqtri", [g6, g7], "( %s \" { (/) } ) = (/)" % LAM)
    g9 = p.st("imaeq1i", [g8], "%s = ( (/) \" { (/) } )" % inner)
    g10 = p.st("eqtri", [g9, g7], "%s = (/)" % inner)
    g11 = p.st("sneqi", [g10], "{ %s } = { (/) }" % inner)
    g12 = p.st("imaeq2i", [g11], "%s = ( %s \" { (/) } )" % (C2, tp))
    g13 = p.st("eleqtrdi", [m2, g12], "( %s -> %s e. ( %s \" { (/) } ) )" % (H, body, tp))
    h1 = p.st("sneqd", [u0z], "( %s -> { %s } = { (/) } )" % (H, u0))
    h2 = p.st("imaeq2d", [h1], "( %s -> %s = ( %s \" { (/) } ) )" % (H, cod, tp))
    return p.st("eleqtrrd", [g13, h2], "( %s -> %s e. %s )" % (H, body, cod))


def fin_ne(p, ev, ch, body, cod):
    a = p.st("lnonempty", [], "%s e. 2o" % body)
    b = p.st("lsort0", [], "( LSort ` (/) ) = 2o")
    c = p.st("eleqtrri", [a, b], "%s e. ( LSort ` (/) )" % body)
    return p.st("a1i", [c], "( %s -> %s e. %s )" % (ch.H, body, cod))


def fin_nei(p, ev, ch, body, cod):
    H = ch.H
    z0, z1 = [v for (v, D, c) in ev.tele]
    _, A, l1 = bfact(ev, ch, 1)
    a = p.st("elin1d", [l1], "( %s -> %s e. %s )" % (H, z1, z0))
    b = p.st("ne0i", [], "( %s e. %s -> %s =/= (/) )" % (z1, z0, z0))
    c = p.st("syl", [a, b], "( %s -> %s =/= (/) )" % (H, z0))
    d = p.st("ifnefalse", [], "( %s =/= (/) -> %s = 1o )" % (z0, cod))
    e = p.st("syl", [c, d], "( %s -> %s = 1o )" % (H, cod))
    f = p.st("0lt1o", [], "(/) e. 1o")
    g = p.st("a1i", [f], "( %s -> (/) e. 1o )" % H)
    return p.st("eleqtrrd", [g, e], "( %s -> (/) e. %s )" % (H, cod))


def fin_nrec(p, ev, ch, body, cod):
    H = ch.H
    t0, t1, tp, tpp = [v for (v, D, c) in ev.tele]
    _, D0, l0 = bfact(ev, ch, 0)
    _, D1_, l1 = bfact(ev, ch, 1)
    _, D2_, l2 = bfact(ev, ch, 2)
    _, D3_, l3 = bfact(ev, ch, 3)
    a1 = p.st("elin1d", [l3], "( %s -> %s e. %s )" % (H, tpp, D3_))
    a2 = p.st("kpelif2", [], "( %s e. %s -> ( -. %s = (/) /\\ %s = (/) ) )" % (tpp, D3_, t0, tpp))
    a3 = p.st("syl", [a1, a2], "( %s -> ( -. %s = (/) /\\ %s = (/) ) )" % (H, t0, tpp))
    n1 = p.st("simpld", [a3], "( %s -> -. %s = (/) )" % (H, t0))
    n2 = p.st("df-ne", [], "( %s =/= (/) <-> -. %s = (/) )" % (t0, t0))
    n3 = p.st("sylibr", [n1, n2], "( %s -> %s =/= (/) )" % (H, t0))
    z = p.st("simprd", [a3], "( %s -> %s = (/) )" % (H, tpp))
    # the motive at (/) is a proposition
    i1 = p.st("ifnefalse", [], "( %s =/= (/) -> %s = 1o )" % (t0, D3_))
    i2 = p.st("syl", [n3, i1], "( %s -> %s = 1o )" % (H, D3_))
    i3 = p.st("0lt1o", [], "(/) e. 1o")
    i4 = p.st("a1i", [i3], "( %s -> (/) e. 1o )" % H)
    i5 = p.st("eleqtrrd", [i4, i2], "( %s -> (/) e. %s )" % (H, D3_))
    lw0 = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( %s -> (/) e. LW )" % H)
    i6 = inLW(p, H, "(/)", D3_, i5, lw0)
    m1 = p.st("elin1d", [l1], "( %s -> %s e. %s )" % (H, t1, D1_))
    m2, C = pil_app(p, H, t1, D1_, "(/)", m1, i6)
    m3 = prop_of_sort0(p, H, "( %s \" { (/) } )" % t1, m2)
    # an element of the proposition
    HB = "( %s /\\ k1 e. %s )" % (H, t0)
    b0 = p.st("simpr", [], "( %s -> k1 e. %s )" % (HB, t0))
    b1 = p.st("elin2d", [l0], "( %s -> %s e. LW )" % (H, t0))
    b2 = p.st("adantr", [b1], "( %s -> %s e. LW )" % (HB, t0))
    b3 = lwel_(p, HB, t0, "k1", b2, b0)
    b4 = inLW(p, HB, "k1", t0, b0, b3)
    b5 = p.st("adantr", [p.st("elin1d", [l2], "( %s -> %s e. %s )" % (H, tp, D2_))], "( %s -> %s e. %s )" % (HB, tp, D2_))
    b6, C6 = pil_app(p, HB, tp, D2_, "k1", b5, b4)
    b7 = p.st("adantr", [m3], "( %s -> ( %s \" { (/) } ) e. 2o )" % (HB, t1))
    b8 = p.st("lprfin", [], "( ( ( %s \" { (/) } ) e. 2o /\\ ( %s \" { k1 } ) e. ( %s \" { (/) } ) ) -> (/) e. ( %s \" { (/) } ) )" % (t1, tp, t1, t1))
    b9 = p.st("syl2anc", [b7, b6, b8], "( %s -> (/) e. ( %s \" { (/) } ) )" % (HB, t1))
    n4 = p.st("n0", [], "( %s =/= (/) <-> E. k1 k1 e. %s )" % (t0, t0))
    n5 = p.st("sylib", [n3, n4], "( %s -> E. k1 k1 e. %s )" % (H, t0))
    c1 = p.st("exlimddv", [n5, b9], "( %s -> (/) e. ( %s \" { (/) } ) )" % (H, t1))
    c2 = p.st("sneqd", [z], "( %s -> { %s } = { (/) } )" % (H, tpp))
    c3 = p.st("imaeq2d", [c2], "( %s -> %s = ( %s \" { (/) } ) )" % (H, cod, t1))
    return p.st("eleqtrrd", [c1, c3], "( %s -> (/) e. %s )" % (H, cod))


def sort_level(p, H, lS):
    """( H -> ( S ` (/) ) e. _om )"""
    a = p.st("peano1", [], "(/) e. _om")
    b = p.st("a1i", [a], "( %s -> (/) e. _om )" % H)
    c = p.st("kpsom", [], "( ( S e. %s /\\ (/) e. _om ) -> ( S ` (/) ) e. _om )" % D1)
    return p.st("syl2anc", [lS, b, c], "( %s -> ( S ` (/) ) e. _om )" % H)


def fin_quot(p, ev, ch, body, cod):
    H = ch.H
    x0, x1 = [v for (v, D, c) in ev.tele]
    _, D0, l0 = bfact(ev, ch, 0)
    lS = ch.need("S e. %s" % D1)
    n = sort_level(p, H, lS)
    a = p.st("elin1d", [l0], "( %s -> %s e. %s )" % (H, x0, D0))
    v0 = p.st("vex", [], "%s e. _V" % x0)
    v1 = p.st("vex", [], "%s e. _V" % x1)
    b = p.st("lqtsort", [v0, v1], "( ( ( S ` (/) ) e. _om /\\ %s e. %s ) -> %s e. %s )" % (x0, D0, body, D0))
    return p.st("syl2anc", [n, a, b], "( %s -> %s e. %s )" % (H, body, cod))


def fin_qmk(p, ev, ch, body, cod):
    H = ch.H
    z0, z1, zp = [v for (v, D, c) in ev.tele]
    _, D2_, l2 = bfact(ev, ch, 2)
    a = p.st("elin1d", [l2], "( %s -> %s e. %s )" % (H, zp, z0))
    vs = [p.st("vex", [], "%s e. _V" % v) for v in (z0, z1, zp)]
    b = p.st("lqmel", vs, "( %s e. %s -> %s e. %s )" % (zp, z0, body, cod))
    return p.st("syl", [a, b], "( %s -> %s e. %s )" % (H, body, cod))


FINAL[EREC] = fin_erec
FINAL[IFF] = fin_iff
FINAL[INTRO] = fin_intro
FINAL[IREC] = fin_irec
FINAL[NE] = fin_ne
FINAL[NEI] = fin_nei
FINAL[NREC] = fin_nrec
FINAL[QUOT] = fin_quot
FINAL[QMK] = fin_qmk


def lqt_in_sort(p, H, A, F, lS, lAsort):
    """( H -> ( A LQt F ) e. ( LSort ` ( S ` (/) ) ) )"""
    n = sort_level(p, H, lS)
    va = p.st("vex", [], "%s e. _V" % A)
    vf = p.st("vex", [], "%s e. _V" % F)
    D0 = "( LSort ` ( S ` (/) ) )"
    b = p.st("lqtsort", [va, vf], "( ( ( S ` (/) ) e. _om /\\ %s e. %s ) -> ( %s LQt %s ) e. %s )" % (A, D0, A, F, D0))
    return p.st("syl2anc", [n, lAsort, b], "( %s -> ( %s LQt %s ) e. %s )" % (H, A, F, D0)), n


def fin_qlift(p, ev, ch, body, cod):
    H = ch.H
    t0, t1, tp, tpp, u0, u1 = [v for (v, D, c) in ev.tele]
    _, D0, l0 = bfact(ev, ch, 0)
    _, Dr, lr = bfact(ev, ch, 1)
    _, Db, lb = bfact(ev, ch, 2)
    _, Df, lf = bfact(ev, ch, 3)
    _, Dh, lh = bfact(ev, ch, 4)
    _, Dq, lq = bfact(ev, ch, 5)
    t0lw = p.st("elin2d", [l0], "( %s -> %s e. LW )" % (H, t0))
    tplw = p.st("elin2d", [lb], "( %s -> %s e. LW )" % (H, tp))
    fpi = p.st("elin1d", [lf], "( %s -> %s e. %s )" % (H, tpp, Df))
    hpi = p.st("elin1d", [lh], "( %s -> %s e. %s )" % (H, u0, Dh))
    lw0h = p.st("a1i", [p.st("lw0", [], "(/) e. LW")], "( %s -> (/) e. LW )" % H)
    # respect: A. d1 e. t0 A. d' e. t0 ( (/) e. ( ( t1 " { d1 } ) " { d' } ) -> ( t" " { d1 } ) = ( t" " { d' } ) )
    R12 = "( ( %s \" { d1 } ) \" { d' } )" % t1
    EQ12 = "( %s \" { d1 } ) = ( %s \" { d' } )" % (tpp, tpp)
    HD = "( %s /\\ ( d1 e. %s /\\ d' e. %s ) )" % (H, t0, t0)
    HR = "( %s /\\ (/) e. %s )" % (HD, R12)
    up = lambda lab, st: p.st("adantr", [p.st("adantr", [lab], "( %s -> %s )" % (HD, st))], "( %s -> %s )" % (HR, st))
    d1 = p.st("simplrl", [], "( %s -> d1 e. %s )" % (HR, t0))
    dd2 = p.st("simplrr", [], "( %s -> d' e. %s )" % (HR, t0))
    t0lwR = up(t0lw, "%s e. LW" % t0)
    d1i = inLW(p, HR, "d1", t0, d1, lwel_(p, HR, t0, "d1", t0lwR, d1))
    dd2i = inLW(p, HR, "d'", t0, dd2, lwel_(p, HR, t0, "d'", t0lwR, dd2))
    hR = up(hpi, "%s e. %s" % (u0, Dh))
    k1, C1 = pil_app(p, HR, u0, Dh, "d1", hR, d1i)
    F1 = "( %s \" { d1 } )" % u0
    k2, C2 = pil_app(p, HR, F1, C1, "d'", k1, dd2i)
    F2 = "( %s \" { d' } )" % F1
    z0 = p.st("simpr", [], "( %s -> (/) e. %s )" % (HR, R12))
    z1 = inLW(p, HR, "(/)", R12, z0, up(lw0h, "(/) e. LW"))
    k3, C3 = pil_app(p, HR, F2, C2, "(/)", k2, z1)
    # C3 = ( ( LamL x1 e. ( t' i^i LW ) LamL x' e. ... " { ( t" " { d1 } ) } ) " { ( t" " { d' } ) } )
    fR = up(fpi, "%s e. %s" % (tpp, Df))
    tplwR = up(tplw, "%s e. LW" % tp)
    vals = []
    for d, di in (("d1", d1i), ("d'", dd2i)):
        e1, Ce = pil_app(p, HR, tpp, Df, d, fR, di)
        e2 = lwel_(p, HR, tp, "( %s \" { %s } )" % (tpp, d), tplwR, e1)
        vals.append(inLW(p, HR, "( %s \" { %s } )" % (tpp, d), tp, e1, e2))
    LAM = C3[4:C3.index(" \" { ( %s \" { d1 } ) } ) \" { ( %s \" { d' } ) } )" % (tpp, tpp))]
    b1, L2 = beta_(p, HR, LAM, "( %s \" { d1 } )" % tpp, vals[0])
    b2 = p.st("imaeq1d", [b1], "( %s -> %s = ( %s \" { ( %s \" { d' } ) } ) )" % (HR, C3, L2, tpp))
    b3, L3 = beta_(p, HR, L2, "( %s \" { d' } )" % tpp, vals[1])
    b4 = p.st("eqtrd", [b2, b3], "( %s -> %s = %s )" % (HR, C3, L3))
    b5 = p.st("eleqtrd", [k3, b4], "( %s -> ( %s \" { (/) } ) e. %s )" % (HR, F2, L3))
    b6 = p.st("kpelif", [], "( ( %s \" { (/) } ) e. %s -> ( %s /\\ ( %s \" { (/) } ) = (/) ) )" % (F2, L3, EQ12, F2))
    b7 = p.st("syl", [b5, b6], "( %s -> ( %s /\\ ( %s \" { (/) } ) = (/) ) )" % (HR, EQ12, F2))
    b8 = p.st("simpld", [b7], "( %s -> %s )" % (HR, EQ12))
    b9 = p.st("ex", [b8], "( %s -> ( (/) e. %s -> %s ) )" % (HD, R12, EQ12))
    RESP = "A. d1 e. %s A. d' e. %s ( (/) e. %s -> %s )" % (t0, t0, R12, EQ12)
    b10 = p.st("ralrimivva", [b9], "( %s -> %s )" % (H, RESP))
    # q is a class
    qa = p.st("elin1d", [lq], "( %s -> %s e. ( %s LQt %s ) )" % (H, u1, t0, t1))
    v0 = p.st("vex", [], "%s e. _V" % t0)
    v1 = p.st("vex", [], "%s e. _V" % t1)
    LQM = "( %s LQm <. %s , d0 >. )" % (t0, t1)
    qb = p.st("lqtel", [v0, v1], "( %s e. ( %s LQt %s ) -> E. d0 e. %s %s = %s )" % (u1, t0, t1, t0, u1, LQM))
    qc = p.st("syl", [qa, qb], "( %s -> E. d0 e. %s %s = %s )" % (H, t0, u1, LQM))
    HB = "( %s /\\ ( d0 e. %s /\\ %s = %s ) )" % (H, t0, u1, LQM)
    c1 = p.st("simprl", [], "( %s -> d0 e. %s )" % (HB, t0))
    c2 = p.st("simprr", [], "( %s -> %s = %s )" % (HB, u1, LQM))
    c3 = p.st("adantr", [b10], "( %s -> %s )" % (HB, RESP))
    vf = p.st("vex", [], "%s e. _V" % tpp)
    vd = p.st("vex", [], "d0 e. _V")
    LIFT = "U_ k' e. if ( %s = (/) , { (/) } , %s ) ( %s \" { k' } )" % (LQM, LQM, tpp)
    c4 = p.st("lqlift", [v0, v1, vf, vd], "( ( %s /\\ d0 e. %s ) -> %s = ( %s \" { d0 } ) )" % (RESP, t0, LIFT, tpp))
    c5 = p.st("syl2anc", [c3, c1, c4], "( %s -> %s = ( %s \" { d0 } ) )" % (HB, LIFT, tpp))
    c6 = p.st("!cong", [], "( %s = %s -> %s = %s )" % (u1, LQM, body, LIFT))
    c7 = p.st("syl", [c2, c6], "( %s -> %s = %s )" % (HB, body, LIFT))
    c8 = p.st("eqtrd", [c7, c5], "( %s -> %s = ( %s \" { d0 } ) )" % (HB, body, tpp))
    t0lwB = p.st("adantr", [t0lw], "( %s -> %s e. LW )" % (HB, t0))
    d0i = inLW(p, HB, "d0", t0, c1, lwel_(p, HB, t0, "d0", t0lwB, c1))
    fB = p.st("adantr", [fpi], "( %s -> %s e. %s )" % (HB, tpp, Df))
    c9, C9 = pil_app(p, HB, tpp, Df, "d0", fB, d0i)
    c10 = p.st("eqeltrd", [c8, c9], "( %s -> %s e. %s )" % (HB, body, cod))
    return p.st("rexlimddv", [qc, c10], "( %s -> %s e. %s )" % (H, body, cod))


def fin_qind(p, ev, ch, body, cod):
    H = ch.H
    t0, t1, tp, tpp, u0 = [v for (v, D, c) in ev.tele]
    _, D0, l0 = bfact(ev, ch, 0)
    _, Db, lb = bfact(ev, ch, 2)
    _, Dm, lm = bfact(ev, ch, 3)
    _, Dq, lq = bfact(ev, ch, 4)
    t0lw = p.st("elin2d", [l0], "( %s -> %s e. LW )" % (H, t0))
    qa = p.st("elin1d", [lq], "( %s -> %s e. ( %s LQt %s ) )" % (H, u0, t0, t1))
    v0 = p.st("vex", [], "%s e. _V" % t0)
    v1 = p.st("vex", [], "%s e. _V" % t1)
    LQM = "( %s LQm <. %s , d0 >. )" % (t0, t1)
    qb = p.st("lqtel", [v0, v1], "( %s e. ( %s LQt %s ) -> E. d0 e. %s %s = %s )" % (u0, t0, t1, t0, u0, LQM))
    qc = p.st("syl", [qa, qb], "( %s -> E. d0 e. %s %s = %s )" % (H, t0, u0, LQM))
    HB = "( %s /\\ ( d0 e. %s /\\ %s = %s ) )" % (H, t0, u0, LQM)
    c1 = p.st("simprl", [], "( %s -> d0 e. %s )" % (HB, t0))
    c2 = p.st("simprr", [], "( %s -> %s = %s )" % (HB, u0, LQM))
    t0lwB = p.st("adantr", [t0lw], "( %s -> %s e. LW )" % (HB, t0))
    d0i = inLW(p, HB, "d0", t0, c1, lwel_(p, HB, t0, "d0", t0lwB, c1))
    mB = p.st("adantr", [p.st("elin1d", [lm], "( %s -> %s e. %s )" % (H, tpp, Dm))], "( %s -> %s e. %s )" % (HB, tpp, Dm))
    e1, C1 = pil_app(p, HB, tpp, Dm, "d0", mB, d0i)
    qB = p.st("adantr", [lq], "( %s -> %s e. %s )" % (HB, u0, "( ( %s LQt %s ) i^i LW )" % (t0, t1)))
    c2b = p.st("eleq1d", [c2], "( %s -> ( %s e. ( ( %s LQt %s ) i^i LW ) <-> %s e. ( ( %s LQt %s ) i^i LW ) ) )" % (HB, u0, t0, t1, LQM, t0, t1))
    e2 = p.st("mpbid", [qB, c2b], "( %s -> %s e. ( ( %s LQt %s ) i^i LW ) )" % (HB, LQM, t0, t1))
    bB = p.st("adantr", [p.st("elin1d", [lb], "( %s -> %s e. %s )" % (H, tp, Db))], "( %s -> %s e. %s )" % (HB, tp, Db))
    e3, C3 = pil_app(p, HB, tp, Db, LQM, bB, e2)
    e4 = prop_of_sort0(p, HB, "( %s \" { %s } )" % (tp, LQM), e3)
    e5 = p.st("lprfin", [], "( ( ( %s \" { %s } ) e. 2o /\\ ( %s \" { d0 } ) e. ( %s \" { %s } ) ) -> (/) e. ( %s \" { %s } ) )" % (tp, LQM, tpp, tp, LQM, tp, LQM))
    e6 = p.st("syl2anc", [e4, e1, e5], "( %s -> (/) e. ( %s \" { %s } ) )" % (HB, tp, LQM))
    e7 = p.st("sneqd", [c2], "( %s -> { %s } = { %s } )" % (HB, u0, LQM))
    e8 = p.st("imaeq2d", [e7], "( %s -> %s = ( %s \" { %s } ) )" % (HB, cod, tp, LQM))
    e9 = p.st("eleqtrrd", [e6, e8], "( %s -> (/) e. %s )" % (HB, cod))
    return p.st("rexlimddv", [qc, e9], "( %s -> (/) e. %s )" % (H, cod))


def eq3beta(p, H, cod, labs):
    """cod = ( ( ( LAM " { A } ) " { B } ) " { C } ) with membership labels for A, B, C;
    returns ( H -> cod = if ( B = C , 1o , (/) ) ) and the if-term"""
    tk = cod.split()
    # peel: cod = ( X " { C } ) etc.
    def peel(t):
        tt = t.split()
        assert tt[0] == "("
        j = term_end(tt, 1)
        X = " ".join(tt[1:j])
        assert tt[j] == '"' and tt[j + 1] == "{"
        Y = " ".join(tt[j + 2:-2])
        return X, Y
    X2, C = peel(cod)
    X1, B = peel(X2)
    LAM, A = peel(X1)
    b1, L1 = beta_(p, H, LAM, A, labs[0])
    i1 = p.st("imaeq1d", [b1], "( %s -> %s = ( %s \" { %s } ) )" % (H, X2, L1, B))
    b2, L2 = beta_(p, H, L1, B, labs[1])
    i2 = p.st("eqtrd", [i1, b2], "( %s -> %s = %s )" % (H, X2, L2))
    i3 = p.st("imaeq1d", [i2], "( %s -> %s = ( %s \" { %s } ) )" % (H, cod, L2, C))
    b3, L3 = beta_(p, H, L2, C, labs[2])
    return p.st("eqtrd", [i3, b3], "( %s -> %s = %s )" % (H, cod, L3)), L3, (A, B, C)


def fin_pext(p, ev, ch, body, cod):
    H = ch.H
    t0, t1, tp = [v for (v, D, c) in ev.tele]
    _, D0, l0 = bfact(ev, ch, 0)
    _, D1_, l1 = bfact(ev, ch, 1)
    _, Dh, lh = bfact(ev, ch, 2)
    n0 = p.st("peano1", [], "(/) e. _om")
    s1 = p.st("lsortel", [], "( (/) e. _om -> ( LSort ` (/) ) e. ( LSort ` suc (/) ) )")
    s2 = p.st("ax-mp", [n0, s1], "( LSort ` (/) ) e. ( LSort ` suc (/) )")
    s3 = p.st("lwsort", [], "( (/) e. _om -> ( LSort ` (/) ) e. LW )")
    s4 = p.st("ax-mp", [n0, s3], "( LSort ` (/) ) e. LW")
    s5 = inLW(p, H, "( LSort ` (/) )", "( LSort ` suc (/) )", p.st("a1i", [s2], "( %s -> ( LSort ` (/) ) e. ( LSort ` suc (/) ) )" % H), p.st("a1i", [s4], "( %s -> ( LSort ` (/) ) e. LW )" % H))
    e1, IFT, (A, B, C) = eq3beta(p, H, cod, [s5, l0, l1])
    a1 = p.st("elin1d", [lh], "( %s -> %s e. %s )" % (H, tp, Dh))
    cond = Dh[len("if ( "):Dh.index(" , 1o , (/) )")]
    a2 = p.st("kpelif", [], "( %s e. %s -> ( %s /\\ %s = (/) ) )" % (tp, Dh, cond, tp))
    a3 = p.st("syl", [a1, a2], "( %s -> ( %s /\\ %s = (/) ) )" % (H, cond, tp))
    a4 = p.st("simpld", [a3], "( %s -> %s )" % (H, cond))
    p0_ = prop_of_sort0(p, H, t0, p.st("elin1d", [l0], "( %s -> %s e. ( LSort ` (/) ) )" % (H, t0)))
    p1_ = prop_of_sort0(p, H, t1, p.st("elin1d", [l1], "( %s -> %s e. ( LSort ` (/) ) )" % (H, t1)))
    i0 = p.st("kp2in", [], "( %s e. 2o -> ( %s i^i LW ) = %s )" % (t0, t0, t0))
    i0b = p.st("syl", [p0_, i0], "( %s -> ( %s i^i LW ) = %s )" % (H, t0, t0))
    i1 = p.st("kp2in", [], "( %s e. 2o -> ( %s i^i LW ) = %s )" % (t1, t1, t1))
    i1b = p.st("syl", [p1_, i1], "( %s -> ( %s i^i LW ) = %s )" % (H, t1, t1))
    cA, cB = cond[2:-2].split(" /\\ ")
    PA_ = cA[:-len(" =/= (/)")]
    PB_ = cB[:-len(" =/= (/)")]
    w = split_bind(PA_, "PiL")[0]
    NA = "PiL %s e. %s %s =/= (/)" % (w, t0, t1)
    NB = "PiL %s e. %s %s =/= (/)" % (w, t1, t0)
    q1 = p.st("!cong", [], "( ( %s i^i LW ) = %s -> ( %s <-> %s ) )" % (t0, t0, cA, NA))
    q2 = p.st("!cong", [], "( ( %s i^i LW ) = %s -> ( %s <-> %s ) )" % (t1, t1, cB, NB))
    q3 = p.st("syl", [i0b, q1], "( %s -> ( %s <-> %s ) )" % (H, cA, NA))
    q4 = p.st("syl", [i1b, q2], "( %s -> ( %s <-> %s ) )" % (H, cB, NB))
    q5 = p.st("anbi12d", [q3, q4], "( %s -> ( %s <-> ( %s /\\ %s ) ) )" % (H, cond, NA, NB))
    q6 = p.st("mpbid", [a4, q5], "( %s -> ( %s /\\ %s ) )" % (H, NA, NB))
    q7 = p.st("propextlem", [], "( ( %s e. 2o /\\ %s e. 2o ) -> ( ( %s /\\ %s ) -> %s = %s ) )" % (t0, t1, NA, NB, t0, t1))
    q8 = p.st("syl2anc", [p0_, p1_, q7], "( %s -> ( ( %s /\\ %s ) -> %s = %s ) )" % (H, NA, NB, t0, t1))
    q9 = p.st("mpd", [q6, q8], "( %s -> %s = %s )" % (H, t0, t1))
    r1 = p.st("iftrue", [], "( %s = %s -> %s = 1o )" % (t0, t1, IFT))
    r2 = p.st("syl", [q9, r1], "( %s -> %s = 1o )" % (H, IFT))
    r3 = p.st("eqtrd", [e1, r2], "( %s -> %s = 1o )" % (H, cod))
    r4 = p.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "( %s -> (/) e. 1o )" % H)
    return p.st("eleqtrrd", [r4, r3], "( %s -> (/) e. %s )" % (H, cod))


def fin_qsnd(p, ev, ch, body, cod):
    H = ch.H
    t0, t1, tp, tpp, u0 = [v for (v, D, c) in ev.tele]
    _, D0, l0 = bfact(ev, ch, 0)
    _, Dr, lr = bfact(ev, ch, 1)
    _, Da, la = bfact(ev, ch, 2)
    _, Db, lb = bfact(ev, ch, 3)
    _, Dh, lh = bfact(ev, ch, 4)
    lS = ch.need("S e. %s" % D1)
    QT = "( %s LQt %s )" % (t0, t1)
    t0s = p.st("elin1d", [l0], "( %s -> %s e. ( LSort ` ( S ` (/) ) ) )" % (H, t0))
    q1, nS = lqt_in_sort(p, H, t0, t1, lS, t0s)
    q2 = p.st("lsortlw", [], "( ( ( S ` (/) ) e. _om /\\ %s e. ( LSort ` ( S ` (/) ) ) ) -> %s e. LW )" % (QT, QT))
    q3 = p.st("syl2anc", [nS, q1, q2], "( %s -> %s e. LW )" % (H, QT))
    q4 = inLW(p, H, QT, "( LSort ` ( S ` (/) ) )", q1, q3)
    vs = {v: p.st("vex", [], "%s e. _V" % v) for v in (t0, t1, tp, tpp)}
    mems = []
    for (x, lx) in ((tp, la), (tpp, lb)):
        xa = p.st("elin1d", [lx], "( %s -> %s e. %s )" % (H, x, t0))
        M = "( %s LQm <. %s , %s >. )" % (t0, t1, x)
        m1 = p.st("lqmel", [vs[t0], vs[t1], vs[x]], "( %s e. %s -> %s e. %s )" % (x, t0, M, QT))
        m2 = p.st("syl", [xa, m1], "( %s -> %s e. %s )" % (H, M, QT))
        m3 = lwel_(p, H, QT, M, q3, m2)
        mems.append(inLW(p, H, M, QT, m2, m3))
    e1, IFT, (A, B, C) = eq3beta(p, H, cod, [q4] + mems)
    # r t' t" holds
    r0 = p.st("elin1d", [lr], "( %s -> %s e. %s )" % (H, t1, Dr))
    r1, C1 = pil_app(p, H, t1, Dr, tp, r0, la)
    r2, C2 = pil_app(p, H, "( %s \" { %s } )" % (t1, tp), C1, tpp, r1, lb)
    RAB = "( ( %s \" { %s } ) \" { %s } )" % (t1, tp, tpp)
    r3 = prop_of_sort0(p, H, RAB, r2)
    h1 = p.st("elin1d", [lh], "( %s -> %s e. %s )" % (H, u0, RAB))
    h2 = p.st("lprfin", [], "( ( %s e. 2o /\\ %s e. %s ) -> (/) e. %s )" % (RAB, u0, RAB, RAB))
    h3 = p.st("syl2anc", [r3, h1, h2], "( %s -> (/) e. %s )" % (H, RAB))
    xa = p.st("elin1d", [la], "( %s -> %s e. %s )" % (H, tp, t0))
    xb = p.st("elin1d", [lb], "( %s -> %s e. %s )" % (H, tpp, t0))
    s1 = p.st("lqmsound", [vs[t0], vs[t1], vs[tp], vs[tpp]], "( ( %s e. %s /\\ %s e. %s /\\ (/) e. %s ) -> %s = %s )" % (tp, t0, tpp, t0, RAB, B, C))
    s2 = p.st("syl3anc", [xa, xb, h3, s1], "( %s -> %s = %s )" % (H, B, C))
    r4 = p.st("iftrue", [], "( %s = %s -> %s = 1o )" % (B, C, IFT))
    r5 = p.st("syl", [s2, r4], "( %s -> %s = 1o )" % (H, IFT))
    r6 = p.st("eqtrd", [e1, r5], "( %s -> %s = 1o )" % (H, cod))
    r7 = p.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "( %s -> (/) e. 1o )" % H)
    return p.st("eleqtrrd", [r7, r6], "( %s -> (/) e. %s )" % (H, cod))


CHHYP = "A. o e. LW ( o =/= (/) -> ( G ` o ) e. o )"


def fin_choice(p, ev, ch, body, cod):
    H = ch.H
    t0, t1 = [v for (v, D, c) in ev.tele]
    _, D0, l0 = bfact(ev, ch, 0)
    _, Dh, lh = bfact(ev, ch, 1)
    a1 = p.st("elin1d", [lh], "( %s -> %s e. %s )" % (H, t1, Dh))
    a2 = p.st("kpelif2", [], "( %s e. %s -> ( -. %s = (/) /\\ %s = (/) ) )" % (t1, Dh, t0, t1))
    a3 = p.st("syl", [a1, a2], "( %s -> ( -. %s = (/) /\\ %s = (/) ) )" % (H, t0, t1))
    a4 = p.st("simpld", [a3], "( %s -> -. %s = (/) )" % (H, t0))
    a5 = p.st("df-ne", [], "( %s =/= (/) <-> -. %s = (/) )" % (t0, t0))
    a6 = p.st("sylibr", [a4, a5], "( %s -> %s =/= (/) )" % (H, t0))
    t0lw = p.st("elin2d", [l0], "( %s -> %s e. LW )" % (H, t0))
    c1 = p.st("!cong", [], "( o = %s -> ( ( o =/= (/) -> ( G ` o ) e. o ) <-> ( %s =/= (/) -> ( G ` %s ) e. %s ) ) )" % (t0, t0, t0, t0))
    c2 = p.st("rspcv", [c1], "( %s e. LW -> ( %s -> ( %s =/= (/) -> ( G ` %s ) e. %s ) ) )" % (t0, CHHYP, t0, t0, t0))
    c3 = ch.need(CHHYP)
    c4 = p.st("sylc", [t0lw, c3, c2], "( %s -> ( %s =/= (/) -> ( G ` %s ) e. %s ) )" % (H, t0, t0, t0))
    return p.st("mpd", [a6, c4], "( %s -> %s e. %s )" % (H, body, cod))


FINAL[QLIFT] = fin_qlift
FINAL[QIND] = fin_qind
FINAL[PEXT] = fin_pext
FINAL[QSND] = fin_qsnd
FINAL[CHOICE] = fin_choice

if __name__ == "__main__":
    import sys
    numeral_lemmas(L, 15)
    gen_generic()
    lists = []
    for k in range(16):
        collect_lists(SPEC[k]["ty"], lists)
    for ls in lists:
        gen_list(ls)
    for k in range(16):
        gen_kpex(k)
    allv = set(["g", "m", "z", "k'"] + FA + FB + FC + FD + INNER)
    L.extend([
        "$( The model of the prelude.  ` ( KPre `` g ) ` gives each prelude name the",
        "   value of its constant at every level assignment (guarded to stay in ` LW ` );",
        "   g is a choice function, used for ` Classical.choice ` . $)",
        "$c KPre %s $." % " ".join("KPv%d" % k for k in range(16)),
        "$( Extend class notation with the values of the prelude constants. $)",
    ] + ["ckpv%d $a class KPv%d $." % (k, k) for k in range(16)] + [
        "${",
        "  $d %s $." % " ".join(sorted(allv)),
    ] + ["  $( Define the value of %s in the prelude model. $)\n  df-kpv%d $a |- KPv%d = ( g e. _V |-> %s ) $." % (SPEC[k]["name"], k, k, WG(k, "g")) for k in range(16)] + [
        "$}",
        "$( Extend class notation with the prelude model. $)",
        "ckpre $a class KPre $.",
        "${",
        "  $d %s $." % " ".join(sorted(allv)),
        "  $( Define the prelude model. $)",
        "  df-kpre $a |- KPre = ( g e. _V |-> %s ) $." % MPT("g"),
        "$}",
        ""])
    for k in range(16):
        gen_kpre(k)
        gen_kpwcl(k)
    gen_kprecl()
    for k in sorted(FINAL):
        gen_kpt(k)
        gen_kplw(k)
        gen_kpv(k)
    open("k7.msrc", "w").write("\n".join(L) + "\n")
    print("ok", len(L))
