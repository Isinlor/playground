#!/usr/bin/env python3
"""Step 4d (k60, first part): the elements of a Step 4a former's value, for
a declaration without indices and any number of constructors (P2 of
DESIGN4d.md for Step 4a; k57c's kstel is the case of one constructor).
kstbj: constructor ` J ` 's part of the field sets at a valuation of the
parameters is the curried set of its field tuples.  kfsel: an element ` X `
of the former applied to its parameters (at a valuation ` Q ` reached
through them) is, for some constructor ` o ` and some valuation ` q `
reached through ` o ` 's fields, ` (/) ` when the former's sort is zero at
the level valuation and ` <. o , ( q KTu f_o ) >. ` otherwise.  kfsin:
conversely, every constructor's value at a valuation reached through its
fields is an element of the former applied to its parameters.
Writes k60a.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up, rw, trep
from k13c import ral_intro, rsp_at
from k15b import R0, FS, FSbody
from k15c import G3
from k16a import BD
from k16b import Pp, Qq, Mm, Cs, Fs, Is, As
from k16c import XTl
from k20c import UIV
import k57a
import k57c as K7
from k57c import SPS, EVU, FSQ, FSB, IFQ, ONE, KSTSPS_H, KSTSPS, pp_kps
from kasm import apply
del kh.L[:]

PQ = "( %s +o %s )" % (Pp, Qq)
PRE = "LamL o e. %s " % Mm
assert FSB.startswith(PRE)
Bo = FSB[len(PRE):]
BJ = trep(Bo, "o", "J")
CUJ = lambda J: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. Q , T >. >. >. >. )" % (BD(Cs(J), Pp), Fs(J), ONE)
XQJ = lambda J: XTl(BD(Cs(J), Pp), Fs(J), "Q", "S", "T")
KSTBJ_H = (("S e. %s" % D1, "T e. %s" % D3), ("D e. _V", "%s = (/)" % Qq), "Q e. %s" % D2)
KSTBJ = "%s = %s" % (BJ, CUJ("J"))
CVo = lambda o, q: "if ( %s = (/) , (/) , <. %s , ( %s KTu %s ) >. )" % (EVU, o, q, Fs(o))
KFSEL_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
           (("D e. _V", "%s e. _om" % Qq, "%s e. _om" % Mm), (UIV, "%s = (/)" % Qq), ("%s e. KEx" % As, "%s e. _om" % Pp, KPS(As, PQ))),
           (G3, "Q e. %s" % XTl(As, Pp, R0, "S", "T"), "X e. %s" % KI(SPS, W("S", "Q", "U"))))
KFSEL = "E. c' e. %s E. q e. %s X = %s" % (Mm, XQJ("c'"), CVo("c'", "q"))
KFSIN_H = KFSEL_H[:2] + ((G3, "Q e. %s" % XTl(As, Pp, R0, "S", "T"), ("J e. %s" % Mm, "Z e. %s" % XQJ("J"))),)
KFSIN = "%s e. %s" % (CVo("J", "Z"), KI(SPS, W("S", "Q", "U")))


def gen_kstbj():
    p = P("kstbj", "Constructor ` J ` 's part of the field sets of a declaration without indices, at a valuation of the parameters, is the curried set of its field tuples.")
    c = Ctx(p, KSTBJ_H)
    sS, sT, sD, q0, qD = [c.get(x) for x in k57a.leaves_of(KSTBJ_H)]
    head = "( ( KCu ` %s ) ` <. %s , <. " % (BD(Cs("J"), Pp), Fs("J"))
    assert BJ.startswith(head) and BJ.endswith(" , T >. >. >. >. )")
    G0, PAR = BJ[len(head):-len(" , T >. >. >. >. )")].split(" , <. S , <. ")
    G0z = G0.replace(" e. %s ( " % Qq, " e. (/) ( ", 1)
    assert G0z != G0 and G0.startswith("( h e. ")
    g0a = c.st("syl", [q0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qq, G0, G0z))], "%s = %s" % (G0, G0z))
    RALQ = G0z.split("if ( ", 1)[1].rsplit(" , 1o , (/) ) )", 1)[0]
    assert RALQ.startswith("A. i e. (/) ")
    it = p.st("ax-mp", [p.st("ral0", [], RALQ), p.st("iftrue", [], "( %s -> if ( %s , 1o , (/) ) = 1o )" % (RALQ, RALQ))], "if ( %s , 1o , (/) ) = 1o" % RALQ)
    g0b = c.st("a1i", [p.st("mpteq2i", [it], "%s = %s" % (G0z, ONE))], "%s = %s" % (G0z, ONE))
    g0 = c.st("eqtrd", [g0a, g0b], "%s = %s" % (G0, ONE))
    PARz = PAR.replace("( Q ` ( %s +o w ) )" % Qq, "( Q ` ( (/) +o w ) )")
    assert PARz != PAR
    pa1 = c.st("syl", [q0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qq, PAR, PARz))], "%s = %s" % (PAR, PARz))
    QW = "( w e. _om |-> ( Q ` w ) )"
    pa2 = c.st("a1i", [p.st("mpteq2ia", [p.st("fveq2d", [p.st("nna0r", [], "( w e. _om -> ( (/) +o w ) = w )")], "( w e. _om -> ( Q ` ( (/) +o w ) ) = ( Q ` w ) )")], "%s = %s" % (PARz, QW))], "%s = %s" % (PARz, QW))
    qf = c.st("syl", [qD, p.st("elmapi", [], "( Q e. %s -> Q : _om --> LW )" % D2)], "Q : _om --> LW")
    qfn = c.st("syl", [qf, p.st("ffn", [], "( Q : _om --> LW -> Q Fn _om )")], "Q Fn _om")
    pa3 = c.st("sylib", [qfn, p.st("dffn5", [], "( Q Fn _om <-> Q = %s )" % QW)], "Q = %s" % QW)
    pa = c.st("eqtr4d", [c.st("eqtrd", [pa1, pa2], "%s = %s" % (PAR, QW)), pa3], "%s = Q" % PAR)
    B1 = BJ.replace(G0, ONE)
    ba = c.st("syl", [g0, p.st("!cong", [], "( %s = %s -> %s = %s )" % (G0, ONE, BJ, B1))], "%s = %s" % (BJ, B1))
    bb = c.st("syl", [pa, p.st("!cong", [], "( %s = Q -> %s = %s )" % (PAR, B1, CUJ("J")))], "%s = %s" % (B1, CUJ("J")))
    c.st("eqtrd", [ba, bb], KSTBJ)
    p.done()


def gen_kfsel():
    p = P("kfsel", "An element of the former of a declaration without indices, applied to its parameters, is some constructor's value at a valuation reached through its fields: ` (/) ` for a sort that is zero, else the constructor's index paired with the tuple of field values.")
    c = Ctx(p, KFSEL_H)
    g = c.get
    sS, sT, sU, sD, sQq, sM, uiv, q0, sA, sP, kpA, g3, qX, xS = [g(x) for x in k57a.leaves_of(KFSEL_H)]
    sps = apply(p, c, "kstsps", KSTSPS_H, KSTSPS, {})
    xin = c.st("eleqtrd", [xS, sps], "X e. %s" % IFQ)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    kpP = pp_kps(p, c, q0, sP, kpA)
    SRT = "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, As, Pp, KPS(As, Pp))
    srt = c.st("jca", [c.st("3jca", [sS, r0, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [sA, sP, kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp)))], SRT)
    qsh = c.st("syl2anc", [srt, qX, p.st("kxtshr", [], "( ( %s /\\ Q e. %s ) -> ( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) ) )" % (SRT, XTl(As, Pp, R0, "S", "T"), D2, Pp, R0))],
               "( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, Pp, R0))
    qD = c.st("simpld", [qsh], "Q e. %s" % D2)
    fsv = c.st("syl2anc", [c.st("jca", [sD, c.st("elexd", [sS], "S e. _V")], "( D e. _V /\\ S e. _V )"), c.st("jca", [c.st("elexd", [sT], "T e. _V"), c.st("elexd", [qD], "Q e. _V")], "( T e. _V /\\ Q e. _V )"),
                           p.st("kfsval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Q e. _V ) ) -> %s = %s )" % (FSQ, FSB))], "%s = %s" % (FSQ, FSB))
    from k24b import one_fd
    ofd = one_fd(p, c)
    c2 = Ctx(p, (c.t, "q e. %s" % D2))
    fv1 = c2.st("syl", [c2.get("q e. %s" % D2), p.st("fvmpt", [p.st("!cong", [], "( h = q -> 1o = 1o )"), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                                   "( q e. %s -> ( %s ` q ) = 1o )" % (D2, ONE))], "( %s ` q ) = 1o" % ONE)
    ss1 = c2.st("eqsstrd", [fv1, c2.st("a1i", [p.st("ssid", [], "1o C_ 1o")], "1o C_ 1o")], "( %s ` q ) C_ 1o" % ONE)
    al1 = p.st("ralrimiva", [ss1], "( %s -> A. q e. %s ( %s ` q ) C_ 1o )" % (c.H, D2, ONE))
    CT = "( ( S e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o ) )" % (D1, D3, ONE, FD, D2, ONE)
    ct = c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), c.st("jca", [ofd, al1], "( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o )" % (ONE, FD, D2, ONE))], CT)
    G3B = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o)))
    assert G3 == "A. o e. %s %s" % (Mm, G3B("o"))

    def elfs(cc, ch, wl, Wn):
        """( cc.H -> E. o e. Mm E. q e. XQ(o) Wn = <. o , ( q KTu f_o ) >. ) from ( cc.H -> Wn e. FSQ ); ch the chain from c to cc"""
        L = lambda lab, st: up(p, lab, st, ch)
        O = "( 1st ` %s )" % Wn
        wB = cc.st("eleqtrd", [wl, L(fsv, "%s = %s" % (FSQ, FSB))], "%s e. %s" % (Wn, FSB))
        B1 = trep(Bo, "o", O)
        DEC = "( %s = <. %s , ( 2nd ` %s ) >. /\\ ( %s e. %s /\\ ( 2nd ` %s ) e. %s ) )" % (Wn, O, Wn, O, Mm, Wn, B1)
        dec = cc.st("syl", [wB, p.st("lamlinv", [p.st("!cong", [], "( o = %s -> %s = %s )" % (O, Bo, B1))], "( %s e. %s -> %s )" % (Wn, FSB, DEC))], DEC)
        d2 = cc.st("simprd", [dec], "( %s e. %s /\\ ( 2nd ` %s ) e. %s )" % (O, Mm, Wn, B1))
        oM = cc.st("simpld", [d2], "%s e. %s" % (O, Mm))
        sb = cc.st("simprd", [d2], "( 2nd ` %s ) e. %s" % (Wn, B1))
        kb = apply(p, cc, "kstbj", KSTBJ_H, "%s = %s" % (B1, CUJ(O)), {"Q e. %s" % D2: L(qD, "Q e. %s" % D2)})
        sbo = cc.st("eleqtrd", [sb, kb], "( 2nd ` %s ) e. %s" % (Wn, CUJ(O)))
        g3o = rsp_at(p, cc, "o", O, Mm, G3B, L(g3, G3), oM)
        sF, bK, kpB = cc.st("simp1d", [g3o], "%s e. _om" % Fs(O)), cc.st("simp2d", [g3o], "%s e. KEx" % BD(Cs(O), Pp)), cc.st("simp3d", [g3o], KPS(BD(Cs(O), Pp), Fs(O)))
        NF = Fs(O)
        CUr = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (e, NF, ONE, r)
        BODY = lambda e, r: "( %s -> A. z e. %s E. q e. %s ( z = ( q KTu %s ) /\\ (/) e. ( %s ` q ) ) )" % (KPS(e, NF), CUr(e, r), XTl(e, NF, r, "S", "T"), NF, ONE)
        ki = p.st("kcuinv", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (NF, CT, D2, BODY("e", "r")))
        al = cc.st("sylc", [sF, L(ct, CT), ki], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
        BC = BD(Cs(O), Pp)
        r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (BC, BODY("e", "r"), BODY(BC, "r"))), p.st("!cong", [], "( r = Q -> ( %s <-> %s ) )" % (BODY(BC, "r"), BODY(BC, "Q")))],
                   "( ( %s e. KEx /\\ Q e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (BC, D2, D2, BODY("e", "r"), BODY(BC, "Q")))
        b1 = cc.st("sylc", [cc.st("jca", [bK, L(qD, "Q e. %s" % D2)], "( %s e. KEx /\\ Q e. %s )" % (BC, D2)), al, r2], BODY(BC, "Q"))
        XQ = XQJ(O)
        assert XQ == XTl(BC, NF, "Q", "S", "T") and CUr(BC, "Q") == CUJ(O)
        PZ = lambda z: "E. q e. %s ( %s = ( q KTu %s ) /\\ (/) e. ( %s ` q ) )" % (XQ, z, NF, ONE)
        inv = cc.st("mpd", [kpB, b1], "A. z e. %s %s" % (CUJ(O), PZ("z")))
        e1 = rsp_at(p, cc, "z", "( 2nd ` %s )" % Wn, CUJ(O), PZ, inv, sbo)
        TU = lambda q: "( 2nd ` %s ) = ( %s KTu %s )" % (Wn, q, NF)
        e2 = cc.st("syl", [e1, p.st("reximi", [p.st("simpl", [], "( ( %s /\\ (/) e. ( %s ` q ) ) -> %s )" % (TU("q"), ONE, TU("q")))], "( %s -> E. q e. %s %s )" % (PZ("( 2nd ` %s )" % Wn), XQ, TU("q")))],
                   "E. q e. %s %s" % (XQ, TU("q")))
        PAIRo = lambda w, o, q: "%s = <. %s , ( %s KTu %s ) >." % (w, o, q, Fs(o))
        c5a = Ctx(p, (cc.t, "q e. %s" % XQ))
        c5 = Ctx(p, (c5a.t, TU("q")))
        ch5 = [cc.H, c5a.H, c5.H]
        de = up(p, cc.st("simpld", [dec], "%s = <. %s , ( 2nd ` %s ) >." % (Wn, O, Wn)), "%s = <. %s , ( 2nd ` %s ) >." % (Wn, O, Wn), ch5)
        pr = c5.st("opeq2d", [c5.get(TU("q"))], "<. %s , ( 2nd ` %s ) >. = <. %s , ( q KTu %s ) >." % (O, Wn, O, NF))
        wq = c5.st("eqtrd", [de, pr], PAIRo(Wn, O, "q"))
        im = p.st("ex", [wq], "( %s -> ( %s -> %s ) )" % (c5a.H, TU("q"), PAIRo(Wn, O, "q")))
        eq = cc.st("mpd", [e2, p.st("reximdva", [im], "( %s -> ( E. q e. %s %s -> E. q e. %s %s ) )" % (cc.H, XQ, TU("q"), XQ, PAIRo(Wn, O, "q")))], "E. q e. %s %s" % (XQ, PAIRo(Wn, O, "q")))
        EXO = lambda o: "E. q e. %s %s" % (XQJ(o), PAIRo(Wn, o, "q"))
        rx = p.st("rspcev", [p.st("!cong", [], "( c' = %s -> ( %s <-> %s ) )" % (O, EXO("c'"), EXO(O)))], "( ( %s e. %s /\\ %s ) -> E. c' e. %s %s )" % (O, Mm, EXO(O), Mm, EXO("c'")))
        return cc.st("syl2anc", [oM, eq, rx], "E. c' e. %s %s" % (Mm, EXO("c'"))), PAIRo, EXO
    PROP = "%s = (/)" % EVU
    IN2 = "if ( %s = (/) , (/) , 1o )" % FSQ
    GOAL_IN = lambda o, q: "X = %s" % CVo(o, q)
    # the type case
    ct_ = Ctx(p, (c.t, "-. %s" % PROP))
    cht = [c.H, ct_.H]
    xf = ct_.st("eleqtrd", [up(p, xin, "X e. %s" % IFQ, cht), ct_.st("iffalsed", [ct_.get("-. %s" % PROP)], "%s = %s" % (IFQ, FSQ))], "X e. %s" % FSQ)
    et, PAIRo, EXO = elfs(ct_, cht, xf, "X")
    c6a = Ctx(p, (ct_.t, "c' e. %s" % Mm))
    c6b = Ctx(p, (c6a.t, "q e. %s" % XQJ("c'")))
    c6 = Ctx(p, (c6b.t, PAIRo("X", "c'", "q")))
    cv6 = c6.st("iffalsed", [up(p, ct_.get("-. %s" % PROP), "-. %s" % PROP, [ct_.H, c6a.H, c6b.H, c6.H])], "%s = <. c' , ( q KTu %s ) >." % (CVo("c'", "q"), Fs("c'")))
    x6 = c6.st("eqtr4d", [c6.get(PAIRo("X", "c'", "q")), cv6], GOAL_IN("c'", "q"))
    i6 = p.st("reximdva", [p.st("ex", [x6], "( %s -> ( %s -> %s ) )" % (c6b.H, PAIRo("X", "c'", "q"), GOAL_IN("c'", "q")))],
              "( %s -> ( E. q e. %s %s -> E. q e. %s %s ) )" % (c6a.H, XQJ("c'"), PAIRo("X", "c'", "q"), XQJ("c'"), GOAL_IN("c'", "q")))
    i6b = p.st("reximdva", [i6], "( %s -> ( E. c' e. %s E. q e. %s %s -> %s ) )" % (ct_.H, Mm, XQJ("c'"), PAIRo("X", "c'", "q"), KFSEL))
    tcase = ct_.st("mpd", [et, i6b], KFSEL)
    # the Prop case
    cp = Ctx(p, (c.t, PROP))
    chp = [c.H, cp.H]
    x1 = cp.st("eleqtrd", [up(p, xin, "X e. %s" % IFQ, chp), cp.st("iftrued", [cp.get(PROP)], "%s = %s" % (IFQ, IN2))], "X e. %s" % IN2)
    c7 = Ctx(p, (cp.t, "%s = (/)" % FSQ))
    x7 = c7.st("eleqtrd", [up(p, x1, "X e. %s" % IN2, [cp.H, c7.H]), c7.st("iftrued", [c7.get("%s = (/)" % FSQ)], "%s = (/)" % IN2)], "X e. (/)")
    nx = c7.st("a1i", [p.st("noel", [], "-. X e. (/)")], "-. X e. (/)")
    ne = p.st("pm2.65da", [x7, nx], "( %s -> -. %s = (/) )" % (cp.H, FSQ))
    nz = cp.st("sylibr", [ne, p.st("df-ne", [], "( %s =/= (/) <-> -. %s = (/) )" % (FSQ, FSQ))], "%s =/= (/)" % FSQ)
    x2 = cp.st("eleqtrd", [x1, cp.st("iffalsed", [ne], "%s = 1o" % IN2)], "X e. 1o")
    x0 = cp.st("sylib", [x2, p.st("el1o", [], "( X e. 1o <-> X = (/) )")], "X = (/)")
    exw = cp.st("sylib", [nz, p.st("n0", [], "( %s =/= (/) <-> E. e' e' e. %s )" % (FSQ, FSQ))], "E. e' e' e. %s" % FSQ)
    c8 = Ctx(p, (cp.t, "e' e. %s" % FSQ))
    ch8 = [c.H, cp.H, c8.H]
    ef, PAIRo, _ = elfs(c8, ch8, c8.get("e' e. %s" % FSQ), "e'")
    c9a = Ctx(p, (c8.t, "c' e. %s" % Mm))
    c9b = Ctx(p, (c9a.t, "q e. %s" % XQJ("c'")))
    c9 = Ctx(p, (c9b.t, PAIRo("e'", "c'", "q")))
    ch9 = [cp.H, c8.H, c9a.H, c9b.H, c9.H]
    cv9 = c9.st("iftrued", [up(p, cp.get(PROP), PROP, ch9)], "%s = (/)" % CVo("c'", "q"))
    x9 = c9.st("eqtr4d", [up(p, x0, "X = (/)", ch9), cv9], GOAL_IN("c'", "q"))
    i9 = p.st("reximdva", [p.st("ex", [x9], "( %s -> ( %s -> %s ) )" % (c9b.H, PAIRo("e'", "c'", "q"), GOAL_IN("c'", "q")))],
              "( %s -> ( E. q e. %s %s -> E. q e. %s %s ) )" % (c9a.H, XQJ("c'"), PAIRo("e'", "c'", "q"), XQJ("c'"), GOAL_IN("c'", "q")))
    i9b = p.st("reximdva", [i9], "( %s -> ( E. c' e. %s E. q e. %s %s -> %s ) )" % (c8.H, Mm, XQJ("c'"), PAIRo("e'", "c'", "q"), KFSEL))
    r8 = c8.st("mpd", [ef, i9b], KFSEL)
    pcase = cp.st("mpd", [exw, p.st("exlimdv", [p.st("ex", [r8], "( %s -> ( e' e. %s -> %s ) )" % (cp.H, FSQ, KFSEL))], "( %s -> ( E. e' e' e. %s -> %s ) )" % (cp.H, FSQ, KFSEL))], KFSEL)
    p.st("pm2.61dan", [pcase, tcase], "( %s -> %s )" % (c.H, KFSEL))
    p.done()


def gen_kfsin():
    p = P("kfsin", "Every constructor's value at a valuation reached through its fields lies in the former of a declaration without indices applied to its parameters (the converse of ~ kfsel ).")
    c = Ctx(p, KFSIN_H)
    g = c.get
    sS, sT, sU, sD, sQq, sM, uiv, q0, sA, sP, kpA, g3, qX, jM, zX = [g(x) for x in k57a.leaves_of(KFSIN_H)]
    sps = apply(p, c, "kstsps", KSTSPS_H, KSTSPS, {})
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    kpP = pp_kps(p, c, q0, sP, kpA)
    SRT = "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, As, Pp, KPS(As, Pp))
    srt = c.st("jca", [c.st("3jca", [sS, r0, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [sA, sP, kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp)))], SRT)
    qsh = c.st("syl2anc", [srt, qX, p.st("kxtshr", [], "( ( %s /\\ Q e. %s ) -> ( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) ) )" % (SRT, XTl(As, Pp, R0, "S", "T"), D2, Pp, R0))],
               "( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, Pp, R0))
    qD = c.st("simpld", [qsh], "Q e. %s" % D2)
    fsv = c.st("syl2anc", [c.st("jca", [sD, c.st("elexd", [sS], "S e. _V")], "( D e. _V /\\ S e. _V )"), c.st("jca", [c.st("elexd", [sT], "T e. _V"), c.st("elexd", [qD], "Q e. _V")], "( T e. _V /\\ Q e. _V )"),
                           p.st("kfsval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Q e. _V ) ) -> %s = %s )" % (FSQ, FSB))], "%s = %s" % (FSQ, FSB))
    from k24b import one_fd
    ofd = one_fd(p, c)
    G3B = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o)))
    assert G3 == "A. o e. %s %s" % (Mm, G3B("o"))
    g3j = rsp_at(p, c, "o", "J", Mm, G3B, g3, jM)
    sF, bK, kpB = c.st("simp1d", [g3j], "%s e. _om" % Fs("J")), c.st("simp2d", [g3j], "%s e. KEx" % BD(Cs("J"), Pp)), c.st("simp3d", [g3j], KPS(BD(Cs("J"), Pp), Fs("J")))
    NF, BC, XQ = Fs("J"), BD(Cs("J"), Pp), XQJ("J")
    assert XQ == XTl(BC, NF, "Q", "S", "T")
    CUr = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (e, NF, ONE, r)
    assert CUr(BC, "Q") == CUJ("J")
    BODY = lambda e, r: "( %s -> A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s ) )" % (KPS(e, NF), XTl(e, NF, r, "S", "T"), ONE, NF, CUr(e, r))
    CT = "( ( S e. %s /\\ T e. %s ) /\\ %s e. %s )" % (D1, D3, ONE, FD)
    ct = c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), ofd], CT)
    ku = p.st("kcutu", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (NF, CT, D2, BODY("e", "r")))
    al = c.st("sylc", [sF, ct, ku], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (BC, BODY("e", "r"), BODY(BC, "r"))), p.st("!cong", [], "( r = Q -> ( %s <-> %s ) )" % (BODY(BC, "r"), BODY(BC, "Q")))],
               "( ( %s e. KEx /\\ Q e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (BC, D2, D2, BODY("e", "r"), BODY(BC, "Q")))
    b1 = c.st("sylc", [c.st("jca", [bK, qD], "( %s e. KEx /\\ Q e. %s )" % (BC, D2)), al, r2], BODY(BC, "Q"))
    PZ = lambda q: "( (/) e. ( %s ` %s ) -> ( %s KTu %s ) e. %s )" % (ONE, q, q, NF, CUJ("J"))
    inv = c.st("mpd", [kpB, b1], "A. q e. %s %s" % (XQ, PZ("q")))
    e1 = rsp_at(p, c, "q", "Z", XQ, PZ, inv, zX)
    SRZ = "( ( S e. %s /\\ Q e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, D2, D3, BC, NF, KPS(BC, NF))
    srz = c.st("jca", [c.st("3jca", [sS, qD, sT], "( S e. %s /\\ Q e. %s /\\ T e. %s )" % (D1, D2, D3)), c.st("3jca", [bK, sF, kpB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BC, NF, KPS(BC, NF)))], SRZ)
    zsh = c.st("syl2anc", [srz, zX, p.st("kxtshr", [], "( ( %s /\\ Z e. %s ) -> ( Z e. %s /\\ A. v e. _om ( Z ` ( %s +o v ) ) = ( Q ` v ) ) )" % (SRZ, XQ, D2, NF))],
               "( Z e. %s /\\ A. v e. _om ( Z ` ( %s +o v ) ) = ( Q ` v ) )" % (D2, NF))
    zD = c.st("simpld", [zsh], "Z e. %s" % D2)
    fv1 = c.st("syl", [zD, p.st("fvmpt", [p.st("!cong", [], "( h = Z -> 1o = 1o )"), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                 "( Z e. %s -> ( %s ` Z ) = 1o )" % (D2, ONE))], "( %s ` Z ) = 1o" % ONE)
    z1 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), fv1], "(/) e. ( %s ` Z )" % ONE)
    tu = c.st("mpd", [z1, e1], "( Z KTu %s ) e. %s" % (NF, CUJ("J")))
    kb = apply(p, c, "kstbj", KSTBJ_H, KSTBJ, {"Q e. %s" % D2: qD})
    tb = c.st("eleqtrrd", [tu, kb], "( Z KTu %s ) e. %s" % (NF, BJ))
    PR = "<. J , ( Z KTu %s ) >." % NF
    ol = p.st("opellaml", [p.st("!cong", [], "( o = J -> %s = %s )" % (Bo, BJ))], "( ( J e. %s /\\ ( Z KTu %s ) e. %s ) -> %s e. %s )" % (Mm, NF, BJ, PR, FSB))
    pb = c.st("syl2anc", [jM, tb, ol], "%s e. %s" % (PR, FSB))
    pq = c.st("eleqtrrd", [pb, fsv], "%s e. %s" % (PR, FSQ))
    PROP = "%s = (/)" % EVU
    IN2 = "if ( %s = (/) , (/) , 1o )" % FSQ
    KIX = KI(SPS, W("S", "Q", "U"))
    # the type case
    ct_ = Ctx(p, (c.t, "-. %s" % PROP))
    cht = [c.H, ct_.H]
    np_ = ct_.get("-. %s" % PROP)
    cvt = ct_.st("iffalsed", [np_], "%s = %s" % (CVo("J", "Z"), PR))
    ift = ct_.st("iffalsed", [np_], "%s = %s" % (IFQ, FSQ))
    m1 = ct_.st("eqeltrd", [cvt, ct_.st("eleqtrrd", [up(p, pq, "%s e. %s" % (PR, FSQ), cht), ift], "%s e. %s" % (PR, IFQ))], "%s e. %s" % (CVo("J", "Z"), IFQ))
    tcase = ct_.st("eleqtrrd", [m1, up(p, sps, KSTSPS, cht)], KFSIN)
    # the Prop case
    cp = Ctx(p, (c.t, PROP))
    chp = [c.H, cp.H]
    pp_ = cp.get(PROP)
    cvp = cp.st("iftrued", [pp_], "%s = (/)" % CVo("J", "Z"))
    ifp = cp.st("iftrued", [pp_], "%s = %s" % (IFQ, IN2))
    nz = cp.st("ne0d", [up(p, pq, "%s e. %s" % (PR, FSQ), chp)], "%s =/= (/)" % FSQ)
    nz2 = cp.st("neneqd", [nz], "-. %s = (/)" % FSQ)
    in1 = cp.st("iffalsed", [nz2], "%s = 1o" % IN2)
    e0 = cp.st("eleqtrrd", [cp.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), in1], "(/) e. %s" % IN2)
    e1p = cp.st("eleqtrrd", [e0, ifp], "(/) e. %s" % IFQ)
    e2p = cp.st("eqeltrd", [cvp, e1p], "%s e. %s" % (CVo("J", "Z"), IFQ))
    pcase = cp.st("eleqtrrd", [e2p, up(p, sps, KSTSPS, chp)], KFSIN)
    p.st("pm2.61dan", [pcase, tcase], "( %s -> %s )" % (c.H, KFSIN))
    p.done()


if __name__ == "__main__":
    gen_kstbj()
    gen_kfsel()
    gen_kfsin()
    open("k60a.msrc", "w").write("\n".join(kh.L) + "\n")
