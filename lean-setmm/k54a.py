#!/usr/bin/env python3
"""Step 4e (k54, first part): the eta entry of a structure.  df-ket prints
k54tpl's template: ( ( r KEt d ) ` w ) is the pair of the two sides and the
type of the eta equation of the structure described by ` d ` , with recursor
name ` r ` and field levels ` w ` ; the entry added with the structure is
<. L , ( ( r KEt d ) ` w ) >. .  ketval: its value at classes.  Writes
k54a.msrc."""
import kh
from kh import P
from kind import Ctx
from k13b import trep
import k54tpl as E
del kh.L[:]

BODY = "<. %s , <. %s , %s >. >." % (E.LHS.pr(), E.RHS.pr(), E.TY.pr())
WD = "( ( KLv ` _om ) ^m _om )"
DF_KET = "KEt = ( r e. _V , d e. _V |-> ( w e. %s |-> %s ) )" % (WD, BODY)
SEQPRE = "( k' e. _om , y' e. _V |->"


def gen_defs():
    kh.L.extend(("""$c KEt $.
$( Extend class notation with the eta entry of a structure. $)
cket $a class KEt $.
${
  $d r d w i' j' k' y' $.
  $( Define the eta equation of the structure described by ` d ` , with
     recursor name ` r ` and the levels ` w ` of its fields' sorts
     ( ` ( ( r KEt d ) `` w ) ` , the left side, the right side and the
     type): ` fun params s => s ` and ` fun params s => mk params
     ( proj_0 s ) ... ( proj_(n-1) s ) ` at ` forall params , S params ->
     S params ` , where ` proj_k s ` is the recursor at level ` ( w `` k ) `
     applied to the parameters, the motive ` fun x => ` (field ` k ` 's
     domain with the earlier fields replaced by their projections of
     ` x ` ), the minor premise ` fun fields => field_k ` and ` s ` .  The
     telescope and the application are built together by a ` seqom ` over
     the fields.  ` k54tpl.py ` types both sides on Lean's structures. $)
  df-ket $a |- %s $.
$}
""" % DF_KET).split("\n"))


def seq_span(T):
    """the seqom ( MP , INIT ) subterm of T: ( MP , INIT , the whole span )"""
    tk = T.split()
    from kpre import term_end
    for a in range(len(tk)):
        if tk[a] == "seqom":
            e = term_end(tk, a + 1)
            inner = tk[a + 2:e - 1]
            m = term_end(inner, 0)
            assert inner[m] == ","
            return " ".join(inner[:m]), " ".join(inner[m + 1:]), " ".join(tk[a:e])
    raise ValueError("no seqom")


def subst_v(p, T, v, V):
    """( v = V -> T = T[V/v] ) for T with one seqom ( MP , INIT ) mentioning v"""
    MP, IN, SQ = seq_span(T)
    MP2, IN2 = trep(MP, v, V), trep(IN, v, V)
    SQ2 = "seqom ( %s , %s )" % (MP2, IN2)
    g1 = p.st("!cong", [], "( %s = %s -> %s = %s )" % (v, V, MP, MP2))
    g2 = p.st("!cong", [], "( %s = %s -> %s = %s )" % (v, V, IN, IN2))
    sq = p.st("syl2anc", [g1, g2, p.st("seqomeq12", [], "( ( %s = %s /\\ %s = %s ) -> %s = %s )" % (MP, MP2, IN, IN2, SQ, SQ2))], "( %s = %s -> %s = %s )" % (v, V, SQ, SQ2))
    T1 = T.replace(SQ, SQ2)
    g3 = p.st("syl", [sq, p.st("!cong", [], "( %s = %s -> %s = %s )" % (SQ, SQ2, T, T1))], "( %s = %s -> %s = %s )" % (v, V, T, T1))
    TV = trep(T, v, V)
    assert trep(T1, v, V) == TV
    g4 = p.st("!cong", [], "( %s = %s -> %s = %s )" % (v, V, T1, TV))
    return p.st("eqtrd", [g3, g4], "( %s = %s -> %s = %s )" % (v, V, T, TV)), TV


def gen_ketval():
    p = P("ketval", "The value of the eta entry of a structure.")
    c = Ctx(p, ("R e. _V", "D e. _V", "W e. %s" % WD))
    MT = "( w e. %s |-> %s )" % (WD, BODY)

    def under_w(lab, v, V, B, B2):
        return p.st("mpteq2dv", [lab], "( %s = %s -> ( w e. %s |-> %s ) = ( w e. %s |-> %s ) )" % (v, V, WD, B, WD, B2))
    br, BR = subst_v(p, BODY, "r", "R")
    er, MR = under_w(br, "r", "R", BODY, BR), "( w e. %s |-> %s )" % (WD, BR)
    bd, BDD = subst_v(p, BR, "d", "D")
    ed, MD = under_w(bd, "d", "D", BR, BDD), "( w e. %s |-> %s )" % (WD, BDD)
    ov = p.st("ovmpo", [er, ed, p.st("df-ket", [], DF_KET), p.st("mptex", [p.st("ovex", [], "%s e. _V" % WD)], "%s e. _V" % MD)],
              "( ( R e. _V /\\ D e. _V ) -> ( R KEt D ) = %s )" % MD)
    o1 = c.st("syl2anc", [c.get("R e. _V"), c.get("D e. _V"), ov], "( R KEt D ) = %s" % MD)
    BD_ = MD[len("( w e. %s |-> " % WD):-2]
    ew, BW = subst_v(p, BD_, "w", "W")
    f1 = c.st("syl", [c.get("W e. %s" % WD), p.st("fvmpt", [ew, p.st("eqid", [], "%s = %s" % (MD, MD)), p.st("opex", [], "%s e. _V" % BW)],
                                                "( W e. %s -> ( %s ` W ) = %s )" % (WD, MD, BW))], "( %s ` W ) = %s" % (MD, BW))
    c.st("eqtrd", [c.st("fveq1d", [o1], "( ( R KEt D ) ` W ) = ( %s ` W )" % MD), f1], "( ( R KEt D ) ` W ) = %s" % BW)
    p.done()


if __name__ == "__main__":
    gen_defs()
    gen_ketval()
    open("k54a.msrc", "w").write("\n".join(kh.L) + "\n")
