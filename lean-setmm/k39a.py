#!/usr/bin/env python3
"""Step 4c (k39): the recursors of a mutual inductive block: the type of the
recursor of former ` t ` ( KMrt ), the right sides of the rules with the
recursive calls ( KMrh ), their left sides ( KMrl ) and types ( KMry ).
The templates are in k39tpl.py, which interprets them on Lean's exports
(build.sh runs it on mut_small.ndjson, five mutual blocks, and on the
single blocks of rec_small.ndjson and classical_em.ndjson).  Writes
k39a.msrc."""
import re
import kh
import k39tpl as MT
from k15b import TupleDef


def KTGbody(D, N):
    return "( seqom ( ( o e. _om , a e. _V |-> if ( ( 1st ` ( ( 1st ` %s ) ` o ) ) = %s , o , a ) ) , (/) ) ` dom ( 1st ` %s ) )" % (D, N, D)


def gen_ktg():
    d = TupleDef("KTg", "the last former of the mutual block ` d ` named ` n ` ( ` (/) ` if there is none), for ` x = <. d , n >. ` .",
                 ["D", "N"], KTGbody, ["o", "a"])
    d.exf = lambda p, b: p.st("fvex", [], "%s e. _V" % b)
    d.emit()


def gen_defs():
    gen_ktg()
    defs = (MT.DF_KMRT, MT.DF_KMRH, MT.DF_KMRL, MT.DF_KMRY)
    toks = sorted(set(t for s in defs for t in s.split() if re.fullmatch(r"[a-z]'?", t)))
    kh.L.extend(("""$c KMrt KMrh KMrl KMry $.
$( Extend class notation with the recursor types of a mutual inductive
   block. $)
ckmrt $a class KMrt $.
$( Extend class notation with the right sides of their rules. $)
ckmrh $a class KMrh $.
$( Extend class notation with the left sides of those rules. $)
ckmrl $a class KMrl $.
$( Extend class notation with the types of those rules. $)
ckmry $a class KMry $.
${
  $d %s $.
  $( Define the type of the recursor of former ` t ` of the mutual inductive
     block ` d ` = ` <. TS , <. <. P , LG >. , CS >. >. ` (the formers
     ` TS : e |-> <. I_e , <. A_e , Q_e >. >. ` , the constructors in block order
     ` CS : j |-> <. K_j , <. C_j , <. F_j , O_j >. >. >. ` with their owners),
     following Lean4Lean's ` mkRecInfos ` : parameters, one motive per former,
     one minor premise per constructor, the indices of former ` t ` , major
     premise.  The minor premise of a constructor binds its fields and then
     one induction hypothesis per recursive field (a field whose domain
     mentions a former of the block), ` forall ys , motive_e idx' ( field ys ) `
     for the field's domain ` forall ys , I_e params idx' ` . $)
  df-kmrt $a |- %s $.
  $( Define the right side of the rule of constructor ` j ` for the recursors
     named ` r ` ( ` e |-> R_e ` ) of ` d ` ( ` mkRecRules ` ):
     ` fun params motives minors fields => minor_j fields ihs ` , with
     ` fun ys => R_e params motives minors idx' ( field ys ) ` for each
     recursive field with target former ` e ` . $)
  df-kmrh $a |- %s $.
  $( Define the left side of that rule: ` fun params motives minors fields =>
     R_O params motives minors indices_j ( c_j params fields ) ` with ` O `
     the owner of constructor ` j ` . $)
  df-kmrl $a |- %s $.
  $( Define the type of that rule: ` forall params motives minors fields ,
     motive_O indices_j ( c_j params fields ) ` . $)
  df-kmry $a |- %s $.
$}""" % ((" ".join(toks),) + defs)).split("\n"))


if __name__ == "__main__":
    gen_defs()
    open("k39a.msrc", "w").write("\n".join(kh.L) + "\n")
