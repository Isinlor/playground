#!/usr/bin/env python3
"""v2 (k92, seventh part): the elements of a Step 4b former applied to its
parameters, for a declaration without indices.  kstspsb: the former
applied to its parameters (at a valuation ` Q ` reached through them at
the witness ` T ` ), when the model gives the former the value ` KVib ` at
` T ` , is ` KVib ` 's body at ` Q ` (k57c's ` kstsps ` for Step 4b;
` kvapp1 ` , ` kvibs ` , ` kfibfd ` ).  kcyz: without indices, the coherent
trees with the root index values of ` Q ` are the coherent trees at ` Q `
( ` krxval ` , ` mpt0 ` , ` rabid2 ` ).  kstcob: both together, when the
former's sort is not zero at the level valuation.  Writes k92g.msrc."""
import kh
from kh import P, D1, D2, D3
from kind import Ctx, tstr
import kasm
from k13b import FD, W, KI, KPS, up
from k13c import ral_intro
from k15b import R0, dpr
from k16b import Pp, Qq, Mm, As
from k16c import XTl
from k24a import FIb, CY, CO, PAR, RX, ROOT, VIB
from k24b import G3, G3R
import k57a
from k57c import SPS, EVU, PQ, pp_kps, tuple_inst, build_t
from k91a import IVB
del kh.L[:]

FI = FIb("D", "S", "T")
CYQ = CY("D", "S", "T", "Q")
IFQ = "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVU, CYQ, CYQ)
IVBD = IVB("D", "T", "U")
KSTSPSB_H = (("S e. %s" % D1, "T e. %s" % D3, "U e. %s" % D3),
             (("D e. _V", "%s e. _om" % Qq, "%s e. _om" % Mm), (IVBD, "%s = (/)" % Qq), ("%s e. KEx" % As, "%s e. _om" % Pp, KPS(As, PQ))),
             ((G3, G3R), "Q e. %s" % XTl(As, Pp, R0, "S", "T")))
KSTSPSB = "%s = %s" % (KI(SPS, W("S", "Q", "U")), IFQ)
COQ = CO("D", "S", "T", "Q")
KCYZ_H = (("S e. %s" % D1, "T e. %s" % D3, "D e. _V"), ("%s = (/)" % Qq, "Q e. %s" % D2))
KCYZ = "%s = %s" % (CYQ, COQ)
KSTCOB_H = (KSTSPSB_H, "-. %s = (/)" % EVU)
KSTCOB = "%s = %s" % (KI(SPS, W("S", "Q", "U")), COQ)
assert dpr("D")["u"] in EVU and dpr("D")["I"] in IVBD


def q_d2(p, c, sS, sT, q0, sA, sP, kpA, qX):
    """( c.H -> Q e. D2 ) from Q reached through the parameters"""
    r0 = c.st("a1i", [p.st("kr0", [], "%s e. %s" % (R0, D2))], "%s e. %s" % (R0, D2))
    kpP = pp_kps(p, c, q0, sP, kpA)
    SRT = "( ( S e. %s /\\ %s e. %s /\\ T e. %s ) /\\ ( %s e. KEx /\\ %s e. _om /\\ %s ) )" % (D1, R0, D2, D3, As, Pp, KPS(As, Pp))
    srt = c.st("jca", [c.st("3jca", [sS, r0, sT], "( S e. %s /\\ %s e. %s /\\ T e. %s )" % (D1, R0, D2, D3)), c.st("3jca", [sA, sP, kpP], "( %s e. KEx /\\ %s e. _om /\\ %s )" % (As, Pp, KPS(As, Pp)))], SRT)
    qsh = c.st("syl2anc", [srt, qX, p.st("kxtshr", [], "( ( %s /\\ Q e. %s ) -> ( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) ) )" % (SRT, XTl(As, Pp, R0, "S", "T"), D2, Pp, R0))],
               "( Q e. %s /\\ A. v e. _om ( Q ` ( %s +o v ) ) = ( %s ` v ) )" % (D2, Pp, R0))
    return c.st("simpld", [qsh], "Q e. %s" % D2)


def gen_kstspsb():
    p = P("kstspsb", "The former of a declaration with recursive fields and without indices applied to its parameters, at a valuation reached through them at the witness: the coherent trees there (Type) or their nonemptiness (Prop).")
    c = Ctx(p, KSTSPSB_H)
    g = c.get
    sS, sT, sU, sD, sQq, sM, ivb, q0, sA, sP, kpA, g3, g3r, qX = [g(x) for x in k57a.leaves_of(KSTSPSB_H)]
    pq1 = c.st("oveq2d", [q0], "%s = ( %s +o (/) )" % (PQ, Pp))
    pq = c.st("eqtrd", [pq1, c.st("syl", [sP, p.st("nna0", [], "( %s e. _om -> ( %s +o (/) ) = %s )" % (Pp, Pp, Pp))], "( %s +o (/) ) = %s" % (Pp, Pp))], "%s = %s" % (PQ, Pp))
    kpP = pp_kps(p, c, q0, sP, kpA)
    I_ = dpr("D")["I"]
    a1 = c.st("fveq1d", [ivb], "( ( U ` %s ) ` S ) = ( %s ` S )" % (I_, VIB("D", "T")))
    CUQ = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (As, PQ, FI, R0)
    CUP = "( ( KCu ` %s ) ` <. %s , <. %s , <. S , <. %s , T >. >. >. >. )" % (As, Pp, FI, R0)
    a2 = c.st("syl3anc", [sS, sD, c.st("elexd", [sT], "T e. _V"), p.st("kvibs", [], "( ( S e. %s /\\ D e. _V /\\ T e. _V ) -> ( %s ` S ) = %s )" % (D1, VIB("D", "T"), CUQ))],
              "( %s ` S ) = %s" % (VIB("D", "T"), CUQ))
    RST = "<. %s , <. S , <. %s , T >. >. >." % (FI, R0)
    a3 = c.st("fveq2d", [c.st("opeq1d", [pq], "<. %s , %s >. = <. %s , %s >." % (PQ, RST, Pp, RST))], "%s = %s" % (CUQ, CUP))
    hv = c.st("eqtrd", [c.st("eqtrd", [a1, a2], "( ( U ` %s ) ` S ) = %s" % (I_, CUQ)), a3], "( ( U ` %s ) ` S ) = %s" % (I_, CUP))
    HFD = "( ( S e. %s /\\ T e. %s /\\ D e. _V ) /\\ ( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) /\\ %s ) /\\ ( ( %s /\\ %s ) /\\ %s e. _om ) )" % (D1, D3, As, Pp, Qq, KPS(As, PQ), G3, G3R, Mm)
    hfd = c.st("3jca", [c.st("3jca", [sS, sT, sD], "( S e. %s /\\ T e. %s /\\ D e. _V )" % (D1, D3)),
                        c.st("jca", [c.st("3jca", [sA, sP, sQq], "( %s e. KEx /\\ %s e. _om /\\ %s e. _om )" % (As, Pp, Qq)), kpA], "( ( %s e. KEx /\\ %s e. _om /\\ %s e. _om ) /\\ %s )" % (As, Pp, Qq, KPS(As, PQ))),
                        c.st("jca", [c.st("jca", [g3, g3r], "( %s /\\ %s )" % (G3, G3R)), sM], "( ( %s /\\ %s ) /\\ %s e. _om )" % (G3, G3R, Mm))], HFD)
    fd = c.st("syl", [hfd, p.st("kfibfd", [], "( %s -> %s e. %s )" % (HFD, FI, FD))], "%s e. %s" % (FI, FD))
    qD = q_d2(p, c, sS, sT, q0, sA, sP, kpA, qX)

    def q1(c2):
        ch = [c.H, c2.H]
        bP = c2.get("b e. %s" % Pp)
        bo = c2.st("syl2anc", [bP, up(p, sP, "%s e. _om" % Pp, ch), p.st("elnn", [], "( ( b e. %s /\\ %s e. _om ) -> b e. _om )" % (Pp, Pp))], "b e. _om")
        return c2.st("fveq2d", [c2.st("syl", [bo, p.st("nna0r", [], "( b e. _om -> ( (/) +o b ) = b )")], "( (/) +o b ) = b")], "( Q ` ( (/) +o b ) ) = ( Q ` b )")
    ag = ral_intro(p, c, "o", "b", Pp, lambda o: "( Q ` ( (/) +o %s ) ) = ( Q ` %s )" % (o, o), q1)
    H1 = tuple_inst(k57a.KVAPP1_H, {"U": "U", "V": "T", "H": I_, "E": As, "N": Pp, "F": FI, "Z": "Q", "R": "Q", "K": "(/)"})
    facts = {"( ( U ` %s ) ` S ) = %s" % (I_, CUP): hv, "%s e. %s" % (FI, FD): fd, "Q e. %s" % D2: qD, "(/) e. _om": c.st("a1i", [p.st("peano1", [], "(/) e. _om")], "(/) e. _om"),
             "A. o e. %s ( Q ` ( (/) +o o ) ) = ( Q ` o )" % Pp: ag, KPS(As, Pp): kpP}
    kv = c.st("syl", [build_t(p, c, H1, facts), p.st("kvapp1", [p.st("fvex", [], "%s e. _V" % I_)], "( %s -> %s = ( %s ` Q ) )" % (tstr(H1), KI(SPS, W("S", "Q", "U")), FI))],
              "%s = ( %s ` Q )" % (KI(SPS, W("S", "Q", "U")), FI))
    fz = lambda z: "if ( %s = (/) , if ( %s = (/) , (/) , 1o ) , %s )" % (EVU, CY("D", "S", "T", z), CY("D", "S", "T", z))
    assert FI == "( z e. %s |-> %s )" % (D2, fz("z"))
    fv = c.st("syl", [qD, p.st("fvmpt", [p.st("!cong", [], "( z = Q -> %s = %s )" % (fz("z"), IFQ)), p.st("eqid", [], "%s = %s" % (FI, FI)),
                                         p.st("ifex", [p.st("ifex", [p.st("0ex", [], "(/) e. _V"), p.st("1oex", [], "1o e. _V")], "if ( %s = (/) , (/) , 1o ) e. _V" % CYQ),
                                                       p.st("rabex", [p.st("fvex", [], "%s e. _V" % CO("D", "S", "T", PAR("D", "Q")))], "%s e. _V" % CYQ)], "%s e. _V" % IFQ)],
                                  "( Q e. %s -> ( %s ` Q ) = %s )" % (D2, FI, IFQ))], "( %s ` Q ) = %s" % (FI, IFQ))
    c.st("eqtrd", [kv, fv], KSTSPSB)
    p.done()


def gen_kcyz():
    p = P("kcyz", "Without indices, the coherent trees at a valuation whose root index values are those of the valuation are the coherent trees at the valuation.")
    c = Ctx(p, KCYZ_H)
    g = c.get
    sS, sT, sD = g("S e. %s" % D1), g("T e. %s" % D3), g("D e. _V")
    q0, qD = g("%s = (/)" % Qq), g("Q e. %s" % D2)
    PQv = PAR("D", "Q")
    PARz = "( w e. _om |-> ( Q ` ( (/) +o w ) ) )"
    assert PQv == "( w e. _om |-> ( Q ` ( %s +o w ) ) )" % Qq
    pa1 = c.st("syl", [q0, p.st("!cong", [], "( %s = (/) -> %s = %s )" % (Qq, PQv, PARz))], "%s = %s" % (PQv, PARz))
    QW = "( w e. _om |-> ( Q ` w ) )"
    pa2 = c.st("a1i", [p.st("mpteq2ia", [p.st("fveq2d", [p.st("nna0r", [], "( w e. _om -> ( (/) +o w ) = w )")], "( w e. _om -> ( Q ` ( (/) +o w ) ) = ( Q ` w ) )")], "%s = %s" % (PARz, QW))], "%s = %s" % (PARz, QW))
    qf = c.st("syl", [qD, p.st("elmapi", [], "( Q e. %s -> Q : _om --> LW )" % D2)], "Q : _om --> LW")
    qfn = c.st("syl", [qf, p.st("ffn", [], "( Q : _om --> LW -> Q Fn _om )")], "Q Fn _om")
    pa3 = c.st("sylib", [qfn, p.st("dffn5", [], "( Q Fn _om <-> Q = %s )" % QW)], "Q = %s" % QW)
    pa = c.st("eqtr4d", [c.st("eqtrd", [pa1, pa2], "%s = %s" % (PQv, QW)), pa3], "%s = Q" % PQv)
    COP = CO("D", "S", "T", PQv)
    RXt = lambda t: RX("D", "S", "T", PQv, ROOT(t))
    QI = "( i e. %s |-> ( Q ` i ) )" % Qq
    COND = lambda t: "%s = %s" % (RXt(t), QI)
    assert CYQ == "{ t e. %s | %s }" % (COP, COND("t"))
    QI0 = "( i e. (/) |-> ( Q ` i ) )"
    qi = c.st("eqtrd", [c.st("syl", [q0, p.st("mpteq1", [], "( %s = (/) -> %s = %s )" % (Qq, QI, QI0))], "%s = %s" % (QI, QI0)),
                        c.st("a1i", [p.st("mpt0", [], "%s = (/)" % QI0)], "%s = (/)" % QI0)], "%s = (/)" % QI)
    sV, tV = c.st("elexd", [sS], "S e. _V"), c.st("elexd", [sT], "T e. _V")
    pV = c.st("a1i", [p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % PQv)], "%s e. _V" % PQv)

    def pt(c2):
        ch = [c.H, c2.H]
        L = lambda lab, st: up(p, lab, st, ch)
        rV = c2.st("a1i", [p.st("uniex", [p.st("ax-mp", [p.st("vex", [], "x e. _V"), p.st("imaexg", [], "( x e. _V -> ( x \" { (/) } ) e. _V )")], "( x \" { (/) } ) e. _V")], "%s e. _V" % ROOT("x"))], "%s e. _V" % ROOT("x"))
        RXB = "( i e. %s |-> %s )" % (Qq, krx_body(ROOT("x")))
        rv = c2.st("syl2anc", [c2.st("jca", [L(sD, "D e. _V"), L(sV, "S e. _V")], "( D e. _V /\\ S e. _V )"),
                               c2.st("3jca", [L(tV, "T e. _V"), L(pV, "%s e. _V" % PQv), rV], "( T e. _V /\\ %s e. _V /\\ %s e. _V )" % (PQv, ROOT("x"))),
                               p.st("krxval", [], "( ( ( D e. _V /\\ S e. _V ) /\\ ( T e. _V /\\ %s e. _V /\\ %s e. _V ) ) -> %s = %s )" % (PQv, ROOT("x"), RXt("x"), RXB))], "%s = %s" % (RXt("x"), RXB))
        RXB0 = "( i e. (/) |-> %s )" % krx_body(ROOT("x"))
        r0 = c2.st("eqtrd", [c2.st("syl", [L(q0, "%s = (/)" % Qq), p.st("mpteq1", [], "( %s = (/) -> %s = %s )" % (Qq, RXB, RXB0))], "%s = %s" % (RXB, RXB0)),
                             c2.st("a1i", [p.st("mpt0", [], "%s = (/)" % RXB0)], "%s = (/)" % RXB0)], "%s = (/)" % RXB)
        return c2.st("eqtr4d", [c2.st("eqtrd", [rv, r0], "%s = (/)" % RXt("x")), L(qi, "%s = (/)" % QI)], COND("x"))
    al = ral_intro(p, c, "t", "x", COP, COND, pt)
    e1 = c.st("sylibr", [al, p.st("rabid2", [], "( %s = %s <-> A. t e. %s %s )" % (COP, CYQ, COP, COND("t")))], "%s = %s" % (COP, CYQ))
    e2 = c.st("syl", [pa, p.st("!cong", [], "( %s = Q -> %s = %s )" % (PQv, COP, COQ))], "%s = %s" % (COP, COQ))
    c.st("eqtr3d", [e1, e2], KCYZ)
    p.done()


def krx_body(A):
    """the body of ` krxval ` 's map at the parameter valuation PAR ( D , Q ) and the root A"""
    from k24a import RXbody
    full = RXbody("D", "S", "T", PAR("D", "Q"), A)
    head = "( i e. %s |-> " % Qq
    assert full.startswith(head) and full.endswith(" )")
    return full[len(head):-2]


def gen_kstcob():
    p = P("kstcob", "The former of a declaration with recursive fields and without indices, whose sort is not zero at the level valuation, applied to its parameters at a valuation reached through them at the witness: the coherent trees there.")
    c = Ctx(p, KSTCOB_H)
    g = c.get
    sS, sT, sU, sD, sQq, sM, ivb, q0, sA, sP, kpA, g3, g3r, qX = [g(x) for x in k57a.leaves_of(KSTSPSB_H)]
    qD = q_d2(p, c, sS, sT, q0, sA, sP, kpA, qX)
    e1 = kasm.apply(p, c, "kstspsb", KSTSPSB_H, KSTSPSB, {})
    e2 = c.st("iffalsed", [g("-. %s = (/)" % EVU)], "%s = %s" % (IFQ, CYQ))
    e3 = kasm.apply(p, c, "kcyz", KCYZ_H, KCYZ, {"Q e. %s" % D2: qD})
    c.st("eqtrd", [c.st("eqtrd", [e1, e2], "%s = %s" % (KI(SPS, W("S", "Q", "U")), CYQ)), e3], KSTCOB)
    p.done()


if __name__ == "__main__":
    gen_kstspsb()
    gen_kcyz()
    gen_kstcob()
    open("k92g.msrc", "w").write("\n".join(kh.L) + "\n")
