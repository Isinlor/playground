#!/usr/bin/env python3
"""Step 4e (k57, third part): the elements of a structure's value.  For a
declaration with one constructor and no indices, whose former has the
value of 4a's model, an element ` X ` of the former applied to the
parameters (at a valuation ` Q ` reached through the parameters) is the
constructor's value at some valuation reached through the constructor's
fields: ` (/) ` when the former's sort is zero at the level valuation, else
` <. (/) , ( q KTu f ) >. ` ( kstel ).  Writes k57c.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
from k13b import FD, W, KI, KPS, up, rw, trep
from k13c import ral_intro, rsp_at
from k15b import R0, FIfun, FS, FSbody
from k15c import G3
from k16a import BD
from k16b import Pp, Qq, Mm, Cs, Fs, Ks, Is, As, US1
from k16c import XTl
from k20c import UIV
import k57a
from kasm import apply
del kh.L[:]

PQ = "( %s +o %s )" % (Pp, Qq)
C0, NF = Cs("(/)"), Fs("(/)")
BC = BD(C0, Pp)
SPS = "( ( KBa ` <. <. 2o , <. %s , %s >. >. , %s >. ) ` (/) )" % (Is, US1, Pp)
UU = "( 2nd ` ( ( KBd ` %s ) ` %s ) )" % (As, PQ)
EVU = "( ( KEv ` %s ) ` S )" % UU
FI = FIfun("D", "S", "T")
CV = lambda q: "if ( %s = (/) , (/) , <. (/) , ( %s KTu %s ) >. )" % (EVU, q, NF)
KSTEL_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
           (("D e. _V", "%s e. _om" % Qq, "%s e. _om" % Mm), (UIV, "%s = 1o" % Mm, "%s = (/)" % Qq), ("%s e. KEx" % As, "%s e. _om" % Pp, KPS(As, PQ))),
           (G3, "Q e. %s" % XTl(As, Pp, R0, "S", "T"), "X e. %s" % KI(SPS, W("S", "Q", "U"))))
KSTEL = "E. q e. %s X = %s" % (XTl(BC, NF, "Q", "S", "T"), CV("q"))


FSQ = FS("D", "S", "T", "Q")
FSB = FSbody("D", "S", "T", "Q")
IFQ = "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVU, FSQ, FSQ)
PRE = "LamL o e. %s " % Mm
assert FSB.startswith(PRE)
Bo = FSB[len(PRE):]
B0 = trep(Bo, "o", "(/)")
ONE = "( h e. %s |-> 1o )" % D2
CUO = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. Q , T >. >. >. >. )" % (BC, NF, ONE)
XQ = XTl(BC, NF, "Q", "S", "T")
KSTSPS_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
            (("D e. _V", "%s e. _om" % Qq, "%s e. _om" % Mm), (UIV, "%s = (/)" % Qq), ("%s e. KEx" % As, "%s e. _om" % Pp, KPS(As, PQ))),
            (G3, "Q e. %s" % XTl(As, Pp, R0, "S", "T")))
KSTSPS = "%s = %s" % (KI(SPS, W("S", "Q", "U")), IFQ)
KSTB0_H = (("S e. %s" % D1, "T e. %s" % D3), ("D e. _V", "%s = (/)" % Qq), "Q e. %s" % D2)
KSTB0 = "( %s = %s /\\ %s = %s )" % (FSQ, FSB, B0, CUO)


def gen_kstsps():
    p = P("kstsps", "The former of a declaration without indices applied to its parameters, at a valuation reached through them: the constructor fields (Type) or their nonemptiness (Prop).")
    c = Ctx(p, KSTSPS_H)
    g = c.get
    sS, sT, sU, sD, sQq, sM, uiv, q0, sA, sP, kpA, g3, qX = [g(x) for x in k57a.leaves_of(KSTSPS_H)]
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    # P + Q = P
    pq1 = c.st("oveq2d", [q0], "%s = ( %s +o (/) )" % (PQ, Pp))
    pq = c.st("eqtrd", [pq1, c.st("syl", [sP, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Pp, Pp, Pp))], "( %s +o (/) ) = %s" % (Pp, Pp))], "%s = %s" % (PQ, Pp))
    kpP, _ = rw(p, c, kpA, KPS(As, PQ), pq, PQ, Pp)
    # the former's value at S
    a1 = c.st("fveq1d", [uiv], "( ( U ` %s ) ` S ) = ( ( KVi ` <. D , T >. ) ` S )" % Is)
    CUQ = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (As, PQ, FI, R0)
    CUP = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (As, Pp, FI, R0)
    a2 = c.st("syl3anc", [sS, sD, c.st("elexd", [sT], "T e. _V"), p.st("kvis", [], "( ( S e. %s /\\ D e. _V /\\ T e. _V ) -> ( ( KVi ` <. D , T >. ) ` S ) = %s )" % (D1, CUQ))],
              "( ( KVi ` <. D , T >. ) ` S ) = %s" % CUQ)
    RST = "<. %s , <. S , <. %s , T >. >. >." % (FI, R0)
    a3 = c.st("fveq2d", [c.st("opeq1d", [pq], "<. %s , %s >. = <. %s , %s >." % (PQ, RST, Pp, RST))], "%s = %s" % (CUQ, CUP))
    hv = c.st("eqtrd", [c.st("eqtrd", [a1, a2], "( ( U ` %s ) ` S ) = %s" % (Is, CUQ)), a3], "( ( U ` %s ) ` S ) = %s" % (Is, CUP))
    HFI = "( ( S e. %s /\\ T e. %s ) /\\ ( ( D e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s ) )" % (D1, D3, Qq, Mm, G3)
    fd = c.st("syl", [c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), c.st("jca", [c.st("3jca", [sD, sQq, sM], "( D e. _V /\\ %s e. _om /\\ %s e. _om )" % (Qq, Mm)), g3],
                                                                                                         "( ( D e. _V /\\ %s e. _om /\\ %s e. _om ) /\\ %s )" % (Qq, Mm, G3))], HFI),
                      p.st("kfifd", [], "( %s -> %s e. %s )" % (HFI, FI, FD))], "%s e. %s" % (FI, FD))
    SRT = "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, As, Pp, KPS(As, Pp))
    srt = c.st("jca", [c.st("3jca", [sS, r0, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [sA, sP, kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp)))], SRT)
    qsh = c.st("syl2anc", [srt, qX, p.st("kxtshr", [], "( ( %s /\\ Q e. %s ) -> ( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) ) )" % (SRT, XTl(As, Pp, R0, "S", "T"), D2, Pp, R0))],
               "( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, Pp, R0))
    qD = c.st("simpld", [qsh], "Q e. %s" % D2)

    def q1(c2):
        ch = [c.H, c2.H]
        bP = c2.get("b e. %s" % Pp)
        bo = c2.st("syl2anc", [bP, up(p, sP, "%s e. _om" % Pp, ch), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (Pp, Pp))], "b e. _om")
        return c2.st("fveq2d", [c2.st("syl", [bo, p.st("nna0r", [], "( b e. _om -> ( (/) +o b ) = b )")], "( (/) +o b ) = b")], "( Q ` ( (/) +o b ) ) = ( Q ` b )")
    ag = ral_intro(p, c, "o", "b", Pp, lambda o: "( Q ` ( (/) +o %s ) ) = ( Q ` %s )" % (o, o), q1)
    H1 = tuple_inst(k57a.KVAPP1_H, {"U": "U", "V": "T", "H": Is, "E": As, "N": Pp, "F": FI, "Z": "Q", "R": "Q", "K": "(/)"})
    facts = {"( ( U ` %s ) ` S ) = %s" % (Is, CUP): hv, "%s e. %s" % (FI, FD): fd, "Q e. %s" % D2: qD, "(/) e. _om": c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"),
             "A. o e. %s ( Q ` ( (/) +o o ) ) = ( Q ` o )" % Pp: ag, KPS(As, Pp): kpP}
    OUTS = "( ( KBa ` <. <. 2o , <. %s , %s >. >. , %s >. ) ` (/) )" % (Is, US1, Pp)
    assert OUTS == SPS
    kv = c.st("syl", [build_t(p, c, H1, facts), p.st("kvapp1", [p.st("fvex", [], "%s e. _V" % Is)], "( %s -> %s = ( %s ` Q ) )" % (tstr(H1), KI(SPS, W("S", "Q", "U")), FI))],
              "%s = ( %s ` Q )" % (KI(SPS, W("S", "Q", "U")), FI))
    fz = lambda z: "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVU, FS("D", "S", "T", z), FS("D", "S", "T", z))
    fv = c.st("syl", [qD, p.st("fvmpt", [p.st("!cong", [], "( z = Q -> %s = %s )" % (fz("z"), IFQ)), p.st("eqid", [], "%s = %s" % (FI, FI)),
                                         p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % FSQ), p.st("fvex", [], "%s e. _V" % FSQ)], "%s e. _V" % IFQ)],
                                  "( Q e. %s -> ( %s ` Q ) = %s )" % (D2, FI, IFQ))], "( %s ` Q ) = %s" % (FI, IFQ))
    c.st("eqtrd", [kv, fv], KSTSPS)
    p.done()


def gen_kstb0():
    p = P("kstb0", "The constructor fields of a declaration without indices, and those of its constructor ` (/) ` , at a valuation of the parameters.")
    c = Ctx(p, KSTB0_H)
    sS, sT, sD, q0, qD = [c.get(x) for x in k57a.leaves_of(KSTB0_H)]
    fsv = c.st("syl2anc", [c.st("jca", [sD, c.st("elexd", [sS], "S e. _V")], "( D e. _V /\\ S e. _V )"), c.st("jca", [c.st("elexd", [sT], "T e. _V"), c.st("elexd", [qD], "Q e. _V")], "( T e. _V /\\ Q e. _V )"),
                           p.st("kfsval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ Q e. _V ) ) -> %s = %s )" % (FSQ, FSB))], "%s = %s" % (FSQ, FSB))
    head = "( ( KCu ` %s ) ` <. %s , <. " % (BC, NF)
    assert B0.startswith(head) and B0.endswith(" , T >. >. >. >. )")
    G0, PAR = B0[len(head):-len(" , T >. >. >. >. )")].split(" , <. S , <. ")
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
    B0b = B0.replace(G0, ONE)
    b0a = c.st("syl", [g0, p.st("!cong", [], "( %s = %s -> %s = %s )" % (G0, ONE, B0, B0b))], "%s = %s" % (B0, B0b))
    b0b = c.st("syl", [pa, p.st("!cong", [], "( %s = Q -> %s = %s )" % (PAR, B0b, CUO))], "%s = %s" % (B0b, CUO))
    b0 = c.st("eqtrd", [b0a, b0b], "%s = %s" % (B0, CUO))
    c.st("jca", [fsv, b0], KSTB0)
    p.done()


def gen_kstel():
    p = P("kstel", "An element of the former of a declaration with one constructor and no indices, applied to its parameters, is the constructor's value at a valuation reached through its fields: ` (/) ` for a sort that is zero, else the constructor's index ` (/) ` paired with the tuple of field values.")
    c = Ctx(p, KSTEL_H)
    g = c.get
    sS, sT, sU, sD, sQq, sM, uiv, m1, q0, sA, sP, kpA, g3, qX, xS = [g(x) for x in k57a.leaves_of(KSTEL_H)]
    sps = apply(p, c, "kstsps", KSTSPS_H, KSTSPS, {})
    xin = c.st("eleqtrd", [xS, sps], "X e. %s" % IFQ)
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    kpP = pp_kps(p, c, q0, sP, kpA)
    SRT = "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, As, Pp, KPS(As, Pp))
    srt = c.st("jca", [c.st("3jca", [sS, r0, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [sA, sP, kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp)))], SRT)
    qsh = c.st("syl2anc", [srt, qX, p.st("kxtshr", [], "( ( %s /\\ Q e. %s ) -> ( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) ) )" % (SRT, XTl(As, Pp, R0, "S", "T"), D2, Pp, R0))],
               "( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, Pp, R0))
    qD = c.st("simpld", [qsh], "Q e. %s" % D2)
    kb = apply(p, c, "kstb0", KSTB0_H, KSTB0, {"Q e. %s" % D2: qD})
    fsv = c.st("simpld", [kb], "%s = %s" % (FSQ, FSB))
    b0 = c.st("simprd", [kb], "%s = %s" % (B0, CUO))
    # the constructor ` (/) ` 's shapes
    z1 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), m1], "(/) e. %s" % Mm)
    G3B = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o)))
    g30 = rsp_at(p, c, "o", "(/)", Mm, G3B, g3, z1)
    sF, bK, kpB = c.st("simp1d", [g30], "%s e. _om" % NF), c.st("simp2d", [g30], "%s e. KEx" % BC), c.st("simp3d", [g30], KPS(BC, NF))
    # kcuinv at ONE and Q
    from k24b import one_fd
    ofd = one_fd(p, c)
    c2 = Ctx(p, (c.t, "q e. %s" % D2))
    fv1 = c2.st("syl", [c2.get("q e. %s" % D2), p.st("fvmpt", [p.st("!cong", [], "( h = q -> 1o = 1o )"), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                                   "( q e. %s -> ( %s ` q ) = 1o )" % (D2, ONE))], "( %s ` q ) = 1o" % ONE)
    ss1 = c2.st("eqsstrd", [fv1, c2.st("a1i", [p.st("ssid", [], "1o C_ 1o")], "1o C_ 1o")], "( %s ` q ) C_ 1o" % ONE)
    al1 = p.st("ralrimiva", [ss1], "( %s -> A. q e. %s ( %s ` q ) C_ 1o )" % (c.H, D2, ONE))
    CUr = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (e, NF, ONE, r)
    BODY = lambda e, r: "( %s -> A. z e. %s E. q e. %s ( z = ( q KTu %s ) /\\ (/) e. ( %s ` q ) ) )" % (KPS(e, NF), CUr(e, r), XTl(e, NF, r, "S", "T"), NF, ONE)
    CT = "( ( S e. %s /\\ T e. %s ) /\\ ( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o ) )" % (D1, D3, ONE, FD, D2, ONE)
    ki = p.st("kcuinv", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (NF, CT, D2, BODY("e", "r")))
    ct = c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), c.st("jca", [ofd, al1], "( %s e. %s /\\ A. q e. %s ( %s ` q ) C_ 1o )" % (ONE, FD, D2, ONE))], CT)
    al = c.st("sylc", [sF, ct, ki], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (BC, BODY("e", "r"), BODY(BC, "r"))), p.st("!cong", [], "( r = Q -> ( %s <-> %s ) )" % (BODY(BC, "r"), BODY(BC, "Q")))],
               "( ( %s e. KEx /\\ Q e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (BC, D2, D2, BODY("e", "r"), BODY(BC, "Q")))
    b1 = c.st("sylc", [c.st("jca", [bK, qD], "( %s e. KEx /\\ Q e. %s )" % (BC, D2)), al, r2], BODY(BC, "Q"))
    PZ = lambda z: "E. q e. %s ( %s = ( q KTu %s ) /\\ (/) e. ( %s ` q ) )" % (XQ, z, NF, ONE)
    inv = c.st("mpd", [kpB, b1], "A. z e. %s %s" % (CUO, PZ("z")))
    PAIR = lambda w, q: "%s = <. (/) , ( %s KTu %s ) >." % (w, q, NF)

    def elfs(cc, ch, wl, Wn):
        """( cc.H -> E. q e. XQ Wn = <. (/) , ( q KTu NF ) >. ) from ( cc.H -> Wn e. FSQ ); ch the chain of contexts from c to cc"""
        L = lambda lab, st: up(p, lab, st, ch)
        wB = cc.st("eleqtrd", [wl, L(fsv, "%s = %s" % (FSQ, FSB))], "%s e. %s" % (Wn, FSB))
        B1 = trep(Bo, "o", "( 1st ` %s )" % Wn)
        DEC = "( %s = <. ( 1st ` %s ) , ( 2nd ` %s ) >. /\\ ( ( 1st ` %s ) e. %s /\\ ( 2nd ` %s ) e. %s ) )" % (Wn, Wn, Wn, Wn, Mm, Wn, B1)
        dec = cc.st("syl", [wB, p.st("lamlinv", [p.st("!cong", [], "( o = ( 1st ` %s ) -> %s = %s )" % (Wn, Bo, B1))], "( %s e. %s -> %s )" % (Wn, FSB, DEC))], DEC)
        d2 = cc.st("simprd", [dec], "( ( 1st ` %s ) e. %s /\\ ( 2nd ` %s ) e. %s )" % (Wn, Mm, Wn, B1))
        f1 = cc.st("eleqtrd", [cc.st("simpld", [d2], "( 1st ` %s ) e. %s" % (Wn, Mm)), L(m1, "%s = 1o" % Mm)], "( 1st ` %s ) e. 1o" % Wn)
        f0 = cc.st("sylib", [f1, p.st("el1o", [], "( ( 1st ` %s ) e. 1o <-> ( 1st ` %s ) = (/) )" % (Wn, Wn))], "( 1st ` %s ) = (/)" % Wn)
        sb = cc.st("simprd", [d2], "( 2nd ` %s ) e. %s" % (Wn, B1))
        sb0 = cc.st("eleqtrd", [sb, cc.st("syl", [f0, p.st("!cong", [], "( ( 1st ` %s ) = (/) -> %s = %s )" % (Wn, B1, B0))], "%s = %s" % (B1, B0))], "( 2nd ` %s ) e. %s" % (Wn, B0))
        sbo = cc.st("eleqtrd", [sb0, L(b0, "%s = %s" % (B0, CUO))], "( 2nd ` %s ) e. %s" % (Wn, CUO))
        e1 = rsp_at(p, cc, "z", "( 2nd ` %s )" % Wn, CUO, PZ, L(inv, "A. z e. %s %s" % (CUO, PZ("z"))), sbo)
        TU = lambda q: "( 2nd ` %s ) = ( %s KTu %s )" % (Wn, q, NF)
        e2 = cc.st("syl", [e1, p.st("reximi", [p.st("simpl", [], "( ( %s /\\ (/) e. ( %s ` q ) ) -> %s )" % (TU("q"), ONE, TU("q")))], "( %s -> E. q e. %s %s )" % (PZ("( 2nd ` %s )" % Wn), XQ, TU("q")))],
                   "E. q e. %s %s" % (XQ, TU("q")))
        c5a = Ctx(p, (cc.t, "q e. %s" % XQ))
        c5 = Ctx(p, (c5a.t, TU("q")))
        ch5 = [cc.H, c5a.H, c5.H]
        de = up(p, cc.st("simpld", [dec], "%s = <. ( 1st ` %s ) , ( 2nd ` %s ) >." % (Wn, Wn, Wn)), "%s = <. ( 1st ` %s ) , ( 2nd ` %s ) >." % (Wn, Wn, Wn), ch5)
        f05 = up(p, f0, "( 1st ` %s ) = (/)" % Wn, ch5)
        pr = c5.st("syl2anc", [f05, c5.get(TU("q")), p.st("opeq12", [], "( ( ( 1st ` %s ) = (/) /\\ %s ) -> <. ( 1st ` %s ) , ( 2nd ` %s ) >. = <. (/) , ( q KTu %s ) >. )" % (Wn, TU("q"), Wn, Wn, NF))],
                   "<. ( 1st ` %s ) , ( 2nd ` %s ) >. = <. (/) , ( q KTu %s ) >." % (Wn, Wn, NF))
        wq = c5.st("eqtrd", [de, pr], PAIR(Wn, "q"))
        im = p.st("ex", [wq], "( %s -> ( %s -> %s ) )" % (c5a.H, TU("q"), PAIR(Wn, "q")))
        return cc.st("mpd", [e2, p.st("reximdva", [im], "( %s -> ( E. q e. %s %s -> E. q e. %s %s ) )" % (cc.H, XQ, TU("q"), XQ, PAIR(Wn, "q")))], "E. q e. %s %s" % (XQ, PAIR(Wn, "q")))
    PROP = "%s = (/)" % EVU
    IN2 = "if ( %s = (/) , (/) , 1o )" % FSQ
    # the type case
    ct_ = Ctx(p, (c.t, "-. %s" % PROP))
    cht = [c.H, ct_.H]
    xf = ct_.st("eleqtrd", [up(p, xin, "X e. %s" % IFQ, cht), ct_.st("iffalsed", [ct_.get("-. %s" % PROP)], "%s = %s" % (IFQ, FSQ))], "X e. %s" % FSQ)
    et = elfs(ct_, cht, xf, "X")
    c6a = Ctx(p, (ct_.t, "q e. %s" % XQ))
    c6 = Ctx(p, (c6a.t, PAIR("X", "q")))
    cv6 = c6.st("iffalsed", [up(p, ct_.get("-. %s" % PROP), "-. %s" % PROP, [ct_.H, c6a.H, c6.H])], "%s = <. (/) , ( q KTu %s ) >." % (CV("q"), NF))
    x6 = c6.st("eqtr4d", [c6.get(PAIR("X", "q")), cv6], "X = %s" % CV("q"))
    tcase = ct_.st("mpd", [et, p.st("reximdva", [p.st("ex", [x6], "( %s -> ( %s -> X = %s ) )" % (c6a.H, PAIR("X", "q"), CV("q")))],
                                     "( %s -> ( E. q e. %s %s -> E. q e. %s X = %s ) )" % (ct_.H, XQ, PAIR("X", "q"), XQ, CV("q")))], KSTEL)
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
    ef = elfs(c8, ch8, c8.get("e' e. %s" % FSQ), "e'")
    c9a = Ctx(p, (c8.t, "q e. %s" % XQ))
    c9 = Ctx(p, (c9a.t, PAIR("e'", "q")))
    ch9 = [cp.H, c8.H, c9a.H, c9.H]
    cv9 = c9.st("iftrued", [up(p, cp.get(PROP), PROP, ch9)], "%s = (/)" % CV("q"))
    x9 = c9.st("eqtr4d", [up(p, x0, "X = (/)", ch9), cv9], "X = %s" % CV("q"))
    r8 = c8.st("mpd", [ef, p.st("reximdva", [p.st("ex", [x9], "( %s -> ( %s -> X = %s ) )" % (c9a.H, PAIR("e'", "q"), CV("q")))],
                                  "( %s -> ( E. q e. %s %s -> %s ) )" % (c8.H, XQ, PAIR("e'", "q"), KSTEL))], KSTEL)
    pcase = cp.st("mpd", [exw, p.st("exlimdv", [p.st("ex", [r8], "( %s -> ( e' e. %s -> %s ) )" % (cp.H, FSQ, KSTEL))], "( %s -> ( E. e' e' e. %s -> %s ) )" % (cp.H, FSQ, KSTEL))], KSTEL)
    p.st("pm2.61dan", [pcase, tcase], "( %s -> %s )" % (c.H, KSTEL))
    p.done()


KSTCV_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
           (("D e. _V", "%s e. _om" % Qq, "%s e. _om" % Mm), (UIV, "%s = 1o" % Mm, "%s = (/)" % Qq), ("%s e. KEx" % As, "%s e. _om" % Pp, KPS(As, PQ))),
           (G3, "Q e. %s" % XTl(As, Pp, R0, "S", "T"), "q e. %s" % XQ))
KSTCV = "%s e. %s" % (CV("q"), KI(SPS, W("S", "Q", "U")))


def gen_kstcv():
    p = P("kstcv", "The constructor's value at a valuation reached through its fields lies in the former of a declaration with one constructor and no indices applied to its parameters.")
    c = Ctx(p, KSTCV_H)
    g = c.get
    sS, sT, sU, sD, sQq, sM, uiv, m1, q0, sA, sP, kpA, g3, qX, qq = [g(x) for x in k57a.leaves_of(KSTCV_H)]
    sps = apply(p, c, "kstsps", KSTSPS_H, KSTSPS, {})
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    kpP = pp_kps(p, c, q0, sP, kpA)
    SRT = "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, As, Pp, KPS(As, Pp))
    srt = c.st("jca", [c.st("3jca", [sS, r0, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [sA, sP, kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp)))], SRT)
    qsh = c.st("syl2anc", [srt, qX, p.st("kxtshr", [], "( ( %s /\\ Q e. %s ) -> ( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) ) )" % (SRT, XTl(As, Pp, R0, "S", "T"), D2, Pp, R0))],
               "( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, Pp, R0))
    qD = c.st("simpld", [qsh], "Q e. %s" % D2)
    kb = apply(p, c, "kstb0", KSTB0_H, KSTB0, {"Q e. %s" % D2: qD})
    fsv = c.st("simpld", [kb], "%s = %s" % (FSQ, FSB))
    b0 = c.st("simprd", [kb], "%s = %s" % (B0, CUO))
    z1 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), m1], "(/) e. %s" % Mm)
    G3B = lambda o: "( %s e. _om /\\ %s e. KEx /\\ %s )" % (Fs(o), BD(Cs(o), Pp), KPS(BD(Cs(o), Pp), Fs(o)))
    g30 = rsp_at(p, c, "o", "(/)", Mm, G3B, g3, z1)
    sF, bK, kpB = c.st("simp1d", [g30], "%s e. _om" % NF), c.st("simp2d", [g30], "%s e. KEx" % BC), c.st("simp3d", [g30], KPS(BC, NF))
    # the tuple of q lies in the constructor's fields
    from k24b import one_fd
    ofd = one_fd(p, c)
    SRB = "( ( S e. %s /\\ Q e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, D2, D3, BC, NF, KPS(BC, NF))
    srb = c.st("jca", [c.st("3jca", [sS, qD, sT], "( S e. %s /\\ Q e. %s /\\ T e. %s )" % (D1, D2, D3)), c.st("3jca", [bK, sF, kpB], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (BC, NF, KPS(BC, NF)))], SRB)
    qd2 = c.st("simpld", [c.st("syl2anc", [srb, qq, p.st("kxtshr", [], "( ( %s /\\ q e. %s ) -> ( q e. %s /\\ A. v e. _om ( q ` ( %s +o v ) ) = ( Q ` v ) ) )" % (SRB, XQ, D2, NF))],
                                    "( q e. %s /\\ A. v e. _om ( q ` ( %s +o v ) ) = ( Q ` v ) )" % (D2, NF))], "q e. %s" % D2)
    on = c.st("syl", [qd2, p.st("fvmpt", [p.st("!cong", [], "( h = q -> 1o = 1o )"), p.st("eqid", [], "%s = %s" % (ONE, ONE)), p.st("1oex", [], "1o e. _V")],
                                         "( q e. %s -> ( %s ` q ) = 1o )" % (D2, ONE))], "( %s ` q ) = 1o" % ONE)
    z0 = c.st("eleqtrrd", [c.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), on], "(/) e. ( %s ` q )" % ONE)
    CUr = lambda e, r: "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (e, NF, ONE, r)
    PHq = "( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s )" % (ONE, NF, CUO)
    BODY = lambda e, r: "( %s -> A. q e. %s ( (/) e. ( %s ` q ) -> ( q KTu %s ) e. %s ) )" % (KPS(e, NF), XTl(e, NF, r, "S", "T"), ONE, NF, CUr(e, r))
    CT = "( ( S e. %s /\\ T e. %s ) /\\ %s e. %s )" % (D1, D3, ONE, FD)
    kt = p.st("kcutu", [], "( %s e. _om -> ( %s -> A. e e. KEx A. r e. %s %s ) )" % (NF, CT, D2, BODY("e", "r")))
    al = c.st("sylc", [sF, c.st("jca", [c.st("jca", [sS, sT], "( S e. %s /\\ T e. %s )" % (D1, D3)), ofd], CT), kt], "A. e e. KEx A. r e. %s %s" % (D2, BODY("e", "r")))
    r2 = p.st("rspc2v", [p.st("!cong", [], "( e = %s -> ( %s <-> %s ) )" % (BC, BODY("e", "r"), BODY(BC, "r"))), p.st("!cong", [], "( r = Q -> ( %s <-> %s ) )" % (BODY(BC, "r"), BODY(BC, "Q")))],
               "( ( %s e. KEx /\\ Q e. %s ) -> ( A. e e. KEx A. r e. %s %s -> %s ) )" % (BC, D2, D2, BODY("e", "r"), BODY(BC, "Q")))
    b1 = c.st("mpd", [kpB, c.st("sylc", [c.st("jca", [bK, qD], "( %s e. KEx /\\ Q e. %s )" % (BC, D2)), al, r2], BODY(BC, "Q"))], "A. q e. %s %s" % (XQ, PHq))
    ph = c.st("mpd", [qq, c.st("syl", [b1, p.st("rsp", [], "( A. q e. %s %s -> ( q e. %s -> %s ) )" % (XQ, PHq, XQ, PHq))], "( q e. %s -> %s )" % (XQ, PHq))], PHq)
    TQ = "( q KTu %s )" % NF
    tin = c.st("mpd", [z0, ph], "%s e. %s" % (TQ, CUO))
    tb0 = c.st("eleqtrrd", [tin, b0], "%s e. %s" % (TQ, B0))
    OPT = "<. (/) , %s >." % TQ
    sn0 = p.st("snid", [p.st("0ex", [], "(/) e. _V")], "(/) e. { (/) }")
    op = c.st("mpbird", [c.st("jca", [c.st("a1i", [sn0], "(/) e. { (/) }"), tb0], "( (/) e. { (/) } /\\ %s e. %s )" % (TQ, B0)),
                         c.st("a1i", [p.st("opelxp", [], "( %s e. ( { (/) } X. %s ) <-> ( (/) e. { (/) } /\\ %s e. %s ) )" % (OPT, B0, TQ, B0))], "( %s e. ( { (/) } X. %s ) <-> ( (/) e. { (/) } /\\ %s e. %s ) )" % (OPT, B0, TQ, B0))],
              "%s e. ( { (/) } X. %s )" % (OPT, B0))
    IU = "U_ o e. %s ( { o } X. %s )" % (Mm, Bo)
    ss = c.st("syl", [z1, p.st("ssiun2s", [p.st("!cong", [], "( o = (/) -> ( { o } X. %s ) = ( { (/) } X. %s ) )" % (Bo, B0))], "( (/) e. %s -> ( { (/) } X. %s ) C_ %s )" % (Mm, B0, IU))],
              "( { (/) } X. %s ) C_ %s" % (B0, IU))
    dfl = c.st("a1i", [p.st("df-laml", [], "%s = %s" % (FSB, IU))], "%s = %s" % (FSB, IU))
    fsin = c.st("eleqtrrd", [c.st("eleqtrrd", [c.st("sseldd", [ss, op], "%s e. %s" % (OPT, IU)), dfl], "%s e. %s" % (OPT, FSB)), fsv], "%s e. %s" % (OPT, FSQ))
    PROP = "%s = (/)" % EVU
    IN2 = "if ( %s = (/) , (/) , 1o )" % FSQ
    ct_ = Ctx(p, (c.t, "-. %s" % PROP))
    cht = [c.H, ct_.H]
    np_ = ct_.get("-. %s" % PROP)
    t1 = ct_.st("iffalsed", [np_], "%s = %s" % (CV("q"), OPT))
    t2 = ct_.st("iffalsed", [np_], "%s = %s" % (IFQ, FSQ))
    tcase = ct_.st("eleqtrrd", [ct_.st("eqeltrd", [t1, up(p, fsin, "%s e. %s" % (OPT, FSQ), cht)], "%s e. %s" % (CV("q"), FSQ)), t2], "%s e. %s" % (CV("q"), IFQ))
    cp = Ctx(p, (c.t, PROP))
    chp = [c.H, cp.H]
    pp_ = cp.get(PROP)
    u1 = cp.st("iftrued", [pp_], "%s = (/)" % CV("q"))
    u2 = cp.st("iftrued", [pp_], "%s = %s" % (IFQ, IN2))
    nz = cp.st("syl", [up(p, fsin, "%s e. %s" % (OPT, FSQ), chp), p.st("ne0i", [], "( %s e. %s -> %s =/= (/) )" % (OPT, FSQ, FSQ))], "%s =/= (/)" % FSQ)
    nz2 = cp.st("sylib", [nz, p.st("df-ne", [], "( %s =/= (/) <-> -. %s = (/) )" % (FSQ, FSQ))], "-. %s = (/)" % FSQ)
    u3 = cp.st("iffalsed", [nz2], "%s = 1o" % IN2)
    u4 = cp.st("eleqtrrd", [cp.st("a1i", [p.st("0lt1o", [], "(/) e. 1o")], "(/) e. 1o"), u3], "(/) e. %s" % IN2)
    pcase = cp.st("eleqtrrd", [cp.st("eqeltrd", [u1, u4], "%s e. %s" % (CV("q"), IN2)), u2], "%s e. %s" % (CV("q"), IFQ))
    both = p.st("pm2.61dan", [pcase, tcase], "( %s -> %s e. %s )" % (c.H, CV("q"), IFQ))
    c.st("eleqtrrd", [both, sps], KSTCV)
    p.done()


def pp_kps(p, c, q0, sP, kpA):
    pq1 = c.st("oveq2d", [q0], "%s = ( %s +o (/) )" % (PQ, Pp))
    pq = c.st("eqtrd", [pq1, c.st("syl", [sP, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Pp, Pp, Pp))], "( %s +o (/) ) = %s" % (Pp, Pp))], "%s = %s" % (PQ, Pp))
    return rw(p, c, kpA, KPS(As, PQ), pq, PQ, Pp)[0]




def tuple_inst(t, m):
    from kasm import tinst
    return tinst(t, m)


def build_t(p, c, t, facts):
    from kasm import build
    return build(p, c, t, facts)


if __name__ == "__main__":
    gen_kstsps()
    gen_kstb0()
    gen_kstel()
    gen_kstcv()
    open("k57c.msrc", "w").write("\n".join(kh.L) + "\n")
