#!/usr/bin/env python3
"""Step 4e (k56, first part): projection constants and the entries of a
structure.  Prints k56tpl's templates as definitions:

  ( ( D KPy N ) ` K )   the type of projection ` K ` of the structure ` D `
                        with projection names ` N ` ;
  ( ( D KPr N ) ` K )   the reduction entry of projection ` K ` (left side,
                        right side, type);
  ( D KEe N )           the eta entry (left side, right side, type);
  ( KVp ` <. D , <. N , <. K , U >. >. >. )
                        the value of projection ` K ` in the model: at each
                        level valuation, the iterated lambda over the
                        parameters and ` s ` of the ` K ` -th component of
                        the field tuple of ` s ` (the first component of
                        ` ( 2nd ` s ) ` after ` K ` steps of ` 2nd ` ).

and their values at classes (kpyval, kprval, keeval, kvpval).  Writes
k56a.msrc."""
import kh
from kh import P, D1, D2
from kind import Ctx
from k13b import trep
from k15b import TupleDef, R0
import k56tpl as E
from k54a import subst_v
del kh.L[:]


def tsub(s, m):
    """replace the tokens of the template's variables"""
    return " ".join(m.get(t, t) for t in s.split())


PYb = E.PY.pr()
PRb = "<. %s , <. %s , %s >. >." % (E.PRL.pr(), E.PRR.pr(), E.PRY.pr())
EEb = "<. %s , <. %s , %s >. >." % (E.EL.pr(), E.ER.pr(), E.EY.pr())
DF_KPY = "KPy = ( d e. _V , n e. _V |-> ( k e. _om |-> %s ) )" % PYb
DF_KPR = "KPr = ( d e. _V , n e. _V |-> ( k e. _om |-> %s ) )" % PRb
DF_KEE = "KEe = ( d e. _V , n e. _V |-> %s )" % EEb
PPd = lambda D: "( 1st ` ( 1st ` ( 2nd ` %s ) ) )" % D
SEQ2 = lambda z, K: "( seqom ( ( i' e. _om , y' e. _V |-> ( 2nd ` y' ) ) , ( 2nd ` ( %s ` (/) ) ) ) ` %s )" % (z, K)
CMP = lambda z, K: "( 1st ` %s )" % SEQ2(z, K)
FPf = lambda K: "( z e. %s |-> if ( %s e. LW , %s , (/) ) )" % (D2, CMP("z", K), CMP("z", K))
VPbody = lambda D, N, K, U: "( s e. %s |-> ( ( KCu ` ( ( %s KPy %s ) ` %s ) ) ` <. suc %s , <. %s , <. s , <. %s , %s >. >. >. >. ) )" % (
    D1, D, N, K, PPd(D), FPf(K), R0, U)


def gen_defs():
    kh.L.extend(("""$c KPy KPr KEe $.
$( Extend class notation with the type of a projection constant. $)
ckpy $a class KPy $.
$( Extend class notation with the reduction entry of a projection. $)
ckpr $a class KPr $.
$( Extend class notation with the eta entry of a structure. $)
ckee $a class KEe $.
${
  $d d n k a' i' $.
  $( Define the type of projection ` k ` of the structure described by
     ` d ` , with projection names ` n ` ( ` ( ( d KPy n ) `` k ) ` ):
     ` forall params ( s : S params ) , ` the domain of field ` k ` of the
     constructor with its parameters instantiated by the bound variables
     and its first ` k ` fields by ` ( n `` j ) params s ` , ` j < k `
     (k14's ` KTy ` ).  ` k56tpl.py ` compares it with Lean's projections. $)
  df-kpy $a |- %s $.
$}
${
  $d d n k i' $.
  $( Define the reduction entry of projection ` k ` of the structure ` d `
     with projection names ` n ` : ` fun params fields => ( n `` k ) params
     ( mk params fields ) ` , ` fun params fields => field_k ` and their
     type ` forall params fields , ` (the domain of field ` k ` lifted over
     the later fields). $)
  df-kpr $a |- %s $.
$}
${
  $d d n i' j' y' $.
  $( Define the eta entry of the structure ` d ` with projection names
     ` n ` : ` fun params s => s ` , ` fun params s => mk params
     ( ( n `` 0 ) params s ) ... ( ( n `` ( f - 1 ) ) params s ) ` and their
     type ` forall params , S params -> S params ` . $)
  df-kee $a |- %s $.
$}
""" % (DF_KPY, DF_KPR, DF_KEE)).split("\n"))
    vp = TupleDef("KVp", "the value of projection ` k ` of the structure ` d ` with projection names ` n ` at constant values ` u ` , for ` x = <. d , <. n , <. k , u >. >. >. ` : at each level valuation, the iterated lambda over the parameters and ` s ` of the ` k ` -th component of the field tuple of ` s ` .",
                  ["D", "N", "K", "U"], VPbody, ["s", "z", "i'", "y'"])
    vp.exf = lambda p, b: p.st("mptex", [p.st("ovex", [], "%s e. _V" % D1)], "%s e. _V" % b)
    vp.emit()


def mpo_val(p, c, lab, df, body, Dv, Nv, inner=None):
    """( c.H -> ( D OP N ) [ ` K ] = body[D,N,K] ) for OP = ( d e. _V , n e. _V |-> ( k e. _om |-> body ) ) (inner)
    or ( d e. _V , n e. _V |-> body )"""
    op = df.split()[0]

    def sub1(B, v, V):
        if "seqom" in B.split():
            return subst_v(p, B, v, V)
        BV_ = trep(B, v, V)
        return p.st("!cong", [], "( %s = %s -> %s = %s )" % (v, V, B, BV_)), BV_
    if inner is None:
        bd, BD_ = sub1(body, "d", Dv)
        bn, BN = sub1(BD_, "n", Nv)
        ov = p.st("ovmpo", [bd, bn, p.st(lab, [], df), p.st("opex", [], "%s e. _V" % BN)],
                  "( ( %s e. _V /\\ %s e. _V ) -> ( %s %s %s ) = %s )" % (Dv, Nv, Dv, op, Nv, BN))
        return c.st("syl2anc", [c.get("%s e. _V" % Dv), c.get("%s e. _V" % Nv), ov], "( %s %s %s ) = %s" % (Dv, op, Nv, BN))
    Kv = inner
    MT = lambda B: "( k e. _om |-> %s )" % B

    def under_k(lb, v, V, B, B2):
        return p.st("mpteq2dv", [lb], "( %s = %s -> %s = %s )" % (v, V, MT(B), MT(B2)))
    bd, BD_ = sub1(body, "d", Dv)
    ed = under_k(bd, "d", Dv, body, BD_)
    bn, BN = sub1(BD_, "n", Nv)
    en = under_k(bn, "n", Nv, BD_, BN)
    ov = p.st("ovmpo", [ed, en, p.st(lab, [], df), p.st("mptex", [p.st("omex", [], "_om e. _V")], "%s e. _V" % MT(BN))],
              "( ( %s e. _V /\\ %s e. _V ) -> ( %s %s %s ) = %s )" % (Dv, Nv, Dv, op, Nv, MT(BN)))
    o1 = c.st("syl2anc", [c.get("%s e. _V" % Dv), c.get("%s e. _V" % Nv), ov], "( %s %s %s ) = %s" % (Dv, op, Nv, MT(BN)))
    bk, BK = sub1(BN, "k", Kv)
    ex = p.st("opex", [], "%s e. _V" % BK) if BK.startswith("<. ") else p.st("fvex", [], "%s e. _V" % BK)
    f1 = c.st("syl", [c.get("%s e. _om" % Kv), p.st("fvmpt", [bk, p.st("eqid", [], "%s = %s" % (MT(BN), MT(BN))), ex],
                                                    "( %s e. _om -> ( %s ` %s ) = %s )" % (Kv, MT(BN), Kv, BK))], "( %s ` %s ) = %s" % (MT(BN), Kv, BK))
    return c.st("eqtrd", [c.st("fveq1d", [o1], "( ( %s %s %s ) ` %s ) = ( %s ` %s )" % (Dv, op, Nv, Kv, MT(BN), Kv)), f1],
                "( ( %s %s %s ) ` %s ) = %s" % (Dv, op, Nv, Kv, BK))


def gen_vals():
    for lab, df, body, desc in (("kpyval", DF_KPY, PYb, "The type of a projection constant."),
                                ("kprval", DF_KPR, PRb, "The reduction entry of a projection.")):
        p = P(lab, desc)
        c = Ctx(p, ("D e. _V", "N e. _V", "K e. _om"))
        mpo_val(p, c, "df-" + lab[:3], df, body, "D", "N", inner="K")
        p.done()
    p = P("keeval", "The eta entry of a structure.")
    c = Ctx(p, ("D e. _V", "N e. _V"))
    mpo_val(p, c, "df-kee", DF_KEE, EEb, "D", "N")
    p.done()


def PY(D, N, K):
    return tsub(PYb, {"d": D, "n": N, "k": K})


def PR(D, N, K):
    return tsub(PRb, {"d": D, "n": N, "k": K})


def EE(D, N):
    return tsub(EEb, {"d": D, "n": N})


if __name__ == "__main__":
    gen_defs()
    gen_vals()
    open("k56a.msrc", "w").write("\n".join(kh.L) + "\n")
