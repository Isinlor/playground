#!/usr/bin/env python3
"""Step 4b (k23, first part): the recursor of a single inductive declaration
with recursive fields: its type ( KRtr ), the right sides of its rules with
the recursive calls ( KRhr ), their left sides ( KRlr ) and types ( KRyr ).
The templates are in k23tpl.py, which interprets them on Lean's exports
(build.sh runs it on rec_small.ndjson: Nat, List, Nat.le, Acc, List.Mem,
List.Perm, Relation.TransGen, Acc.below).  Writes k23a.msrc."""
import kh
import k23tpl as RT


def gen_defs():
    kh.L.extend(("""$c KRtr KRhr KRlr KRyr $.
$( Extend class notation with the recursor type of an inductive declaration
   with recursive fields. $)
ckrtr $a class KRtr $.
$( Extend class notation with the right sides of that recursor's rules. $)
ckrhr $a class KRhr $.
$( Extend class notation with the left sides of those rules. $)
ckrlr $a class KRlr $.
$( Extend class notation with the type of those rules. $)
ckryr $a class KRyr $.
${
  $d r d j k y i e w n $.
  $( Define the type of the recursor of the inductive declaration ` d ` (one
     type former, recursive fields allowed), following Lean4Lean's
     ` mkRecInfos ` : parameters, motive, one minor premise per constructor,
     indices, major premise.  The minor premise of a constructor binds its
     fields and then one induction hypothesis per recursive field (a field
     whose domain mentions the type former), in field order:
     ` forall ys , motive idx' ( field ys ) ` for the field's domain
     ` forall ys , I params idx' ` .  A ` seqom ` over the fields carries the
     number of induction hypotheses so far and their binder chain. $)
  df-krtr $a |- %s $.
  $( Define the right side of rule ` j ` of the recursor named ` r ` of ` d `
     ( ` mkRecRules ` ): ` fun params motive minors fields => minor_j fields
     ihs ` , with ` fun ys => r params motive minors idx' ( field ys ) ` for
     each recursive field. $)
  df-krhr $a |- %s $.
  $( Define the left side of that rule:
     ` fun params motive minors fields => r params motive minors indices_j
     ( c_j params fields ) ` . $)
  df-krlr $a |- %s $.
  $( Define the type of that rule:
     ` forall params motive minors fields , motive indices_j
     ( c_j params fields ) ` . $)
  df-kryr $a |- %s $.
$}""" % (RT.DF_KRTR, RT.DF_KRHR, RT.DF_KRLR, RT.DF_KRYR)).split("\n"))


if __name__ == "__main__":
    gen_defs()
    open("k23a.msrc", "w").write("\n".join(kh.L) + "\n")
