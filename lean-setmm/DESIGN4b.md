# Step 4b: single inductive types with recursive fields

## Scope

A field of a constructor is recursive when its domain is a telescope
`forall (ys : Bs), I params idx'` ending in the type former applied to the
parameters (the kernel's `isRecArgument`). Survey of Init (Lean 4.36.0,
`lexp_init/inds.ndjson`): 58 single, non-nested recursive blocks, 40 of them
Props; Prop with large elimination only `Acc` and `Acc.below`; no mutual
blocks; one nested block (`Lean.Syntax`, for 4d).

Restrictions, met by all 58 (checked by `gen4b.py`):

* R0: the domain of a recursive field is literally such a telescope (the
  kernel whnf's it first; none of Init's needs reduction).
* R1: no later field domain and no index argument of the result type
  mentions an earlier recursive field (as a bound variable). Lean allows
  it; strict positivity only restricts occurrences of `I`.

R1 makes the non-recursive data of a constructor value independent of its
recursive arguments, which the model needs for the size bound below. In the
Metamath statements R1 is phrased with lifts: the domain is
`KLift` of an expression with one bound variable fewer, so `kilift` gives
the independence of the interpretation from that variable.

## Recursor (`gen4b.py`, `k23tpl.py`, done)

Minor premise `j`: `forall fields, forall ihs, motive idx_j (c_j params fields)`, one
`ih_k : forall ys, motive idx'_k (field_k ys)` per recursive field, in field
order. Rule `j`: `minor_j fields (fun ys, rec params motive minors idx'_k
(field_k ys)) ...`. Agrees with Lean's export on all 604 single non-nested
blocks of Init (the 546 non-recursive ones reduce to `gen4a.py`). The
Metamath templates (`k23tpl.py`: `df-krtr`, `df-krhr`, `df-krlr`,
`df-kryr`) give the same recursor types and right sides on all 604; both
sides of every rule type-check against the rule type and the kernel's iota
step takes left to right on 576 of them; the other 28 are non-recursive
structures whose argument types need the unfolding of definitions, which
the Python checker does not do (`k17tpl.py` fails on the same 28).

## Model

Level valuation `s`, parameter valuation `p`.

* `u` nonzero at `s`: trees. Labels `A_p` = constructor tags with the
  values of the non-recursive fields: `LamL o e. M` of the field
  telescope's `KCu` with no index condition, at constant values that give
  the former the constant value `1o` (as if it were a true proposition).
  Then a recursive field `forall ys, I params idx'` has the single value `(/)`
  (the trace-encoded function into `1o`), the non-recursive fields do not
  see the former (names) nor the recursive values (R1, `kiind`), so the
  labels are the constructor values with `(/)` at the recursive
  positions; branching `G_p(a)` = the recursive positions
  `k` of the label's constructor with the values of their `ys`. The trees
  are layer 1's W-type `( A_p LWt G_p )` (`lwtu`: in the universe of its
  arguments, by the entry-set coding, so no cardinal arithmetic). The
  value at index `y` is the set of coherent trees with root index `y`:
  coherence (a child at `(k, ys)` has root index `idx'_k(label, ys)`) is
  the least subset of the W-type closed under the constructor, a subset of
  a set in the universe.
* `u` zero at `s`: truth of nonemptiness, as in 4a.
* Constructor `j` at fields: the tree with the label of the non-recursive
  fields and children `(k, ys) |-> field_k(ys)`; typed by the coherence of
  the children (the recursive fields' values are coherent trees with the
  right root indices).
* Recursor, Type case: layer 1's W recursion (`frecs`, `lwreq`):
  `rec(sup(a, f)) = minor_j(fields(a, f), fun (k, ys). rec(f(k, ys)))`.
* Recursor, Prop with large elimination (`Acc`): by the elimination
  criterion the label is determined by the index; well-founded recursion on
  the true indices along `y' <- y` when `y' = idx'_k(fields(y), ys)` (as
  layer 1's `l4a` does for `Acc`).
* Recursor, Prop with small elimination: value `(/)`; the motive is true at
  every true index by induction over the least fixed point.

## Plan

Universe bound: the W-type is in `U_u` when the labels and every
branching set are (`lwtu`). Labels: `kcugru` with the field domains in
`U_u` (the admissibility bound of 4a; the recursive fields' value set is
`1o`). Branching: the `ys` domains must be in `U_u`, which the bound on the
whole field type does not give (a Pi-set with an empty codomain carries no
information on its domain); admissibility states a derivable sort `<= u`
for each `ys` domain, as Lean's inference of the field's sort computes it
from these (`imax`).

1. (done, k23a) Metamath definitions of the recursor type and rules with induction
   hypotheses (`KRt`, `KRh`, `KRl`, `KRy` generalised; the recursive
   positions are those whose domain mentions `I`, the number of `ys` the
   least `n` with a non-Pi body), checked against Lean by a template script
   on a small export with recursive blocks (Nat, List, Acc, Nat.le).
2. Independence from a variable the expression does not mention (done,
   `kiind` from `kilift`); telescopes with recursive positions.
3. Values of the type former (W-type, coherence) and the constructors,
   with typing.
4. Recursor values (the three regimes) with typing.
5. Iota rules with recursive calls.
6. Closedness and names of the new terms.
7. Environment step, admissibility (R0, R1, positivity), `KEnvD`, its
   consistency.

## Constructor typing (`kvcbtyp`, done)

Lemmas, in order: `kcocl` (k24e), `kzrxt` (k24f), `kvqeq` (k24g),
`kxtsplit` (k24h), `klabcb` (k24i: the label of the constructor's tree is a
label over the parameters with valuation `ZR z`), `kspfi` (k24j: the value
of a spine headed by the former at arguments in its binder domains),
`krcself` (k24k: replacing the codomain after `N` binders by the body after
`N` binders gives the expression back, so `krcapp` applies a recursive
field's value to the branch's values), `kvyxt` (k24l: a branch is a
recursive position with the tuple of `KVy`, reached through that
position's binders), `kxtfld`, `kpvpos`, `kutagr` (k24m), `kfcbfd`, `kcymk`
(k24o), `kzrd2` (k24p), then in k28p: `kblsh`, `kchcb` (the child at a
branch lies in the former's body at the valuation `W` of the field's
codomain arguments; `W` has the constructor's parameters and the index
values the branch asks), `kvcbtyp`. In the Prop case the constructor's value is `(/)` and the former's
body is `1o` iff some coherent tree has the root index values; one is built
from children chosen by `ac6sg` among the coherent trees the branches ask
for (nonempty since the recursive field values lie in them).

Bound-variable hygiene: `ZR z` and the label bind `v`, as do the shifts
inside `KBr`; lemma instances with `v` bound around a class (`kvyxt`,
`kbrlw`) take the alpha-renamed label (bound `u`) and the shift written with
`w`, converted back by `cbvmptv`.

Semantic hypotheses of `kvcbtyp`, to be discharged in the environment
step: those of `klabcb` (`HSEM`: non-recursive field domains take the same
value at `U` and at `KUt` with the recursive positions blanked; recursive
field domains contain `(/)` there), for every reached valuation the same
for the recursive fields, for every parameters' valuation: the branch
tuple sets at the earlier fields at `U` and at their blanking at `KUt`
agree (`HBR`), the branch valuation rebased onto the blanking is reached
there (`HB1`), the codomain's index arguments agree at both (`HCOD`), the
shape of the
result type and of each recursive field's codomain (the former at the
identity level instantiation applied to the parameters as bound variables
and to index arguments whose names lie in `Y`, `SPJ`, `SPK`), the typing of
those arguments in the former's binder domains (`TYJ`, `TYK`), and the
independence of the result type's index arguments from the recursive
positions (`SRX`).

`KVcb ` <. D , <. J , <. T , U >. >. >.`: the iterated lambda over the
constructor's binders at `U` (which gives the former its value
`KVib ` <. D , T >.`) of the tree built at `T`. At a valuation `z` reached
through the binders at `U`:

* label: `z'` = `z` with `(/)` at the recursive positions is reached through
  the fields at `KUt ` <. D , T >.` (non-recursive domains: same value at
  `z'` and `KUt` as at `z` and `U`; recursive domains contain `(/)` since
  `KTf` applied to the codomain's arguments is `1o`), so the label is in
  `KLb` (`kcutu`), and `KVq` of it is `z'` (`kvqxt` uniqueness);
* children: at a branch `<. k , ys >.` the recursive field applied to the
  values `ys` (`KAw`) lies in the former's value at the codomain's
  arguments, i.e. in the coherent trees with those root index values,
  which are the values `KCx` asks;
* closure of `KCo` under the constructor (`kcocl`, from its definition as
  the intersection of the closed subsets of the W-type);
* root index values: those of the constructor's result type.

The semantic hypotheses, to be discharged in the environment step: (a) the
non-recursive field domains, the binders and codomain arguments of the
recursive fields, and the result type's index arguments do not depend on
the recursive positions (R1; from `kiind` by position) nor on the values at
names other than those of `E` (`kinmo`); (b) the codomain arguments of each
recursive field lie in the former's binder domains (typing, as `TJ` for
the result type; the kernel gets it by inversion of the field type's
typing).

## Recursor values (plan, refined 2026-11-29)

One definition for the three regimes, as `KVr` in 4a: the iterated
lambda over the recursor's binders (`KRtr D`, `NR = P + 1 + M + Q + 1`) of

    B(x') = U_ t e. WITB(x') ( TREES LWr <. F(x') , t >. )

with `TREES = ( LB LWt BR )` at the parameter valuation read off `x'`,
`WITB(x') = { x' ` (/) }` (Type) or the coherent trees whose root index
values are those of `x'` (Prop), and the step
`F = LamL a e. LB LamL h e. LW LamL r e. LW VAL(a, h, r)`, so that
`lwreq` gives `rec ( a LWm h ) = VAL ( a , h , LamL i ( rec ( h " { i } ) ) )`.
`VAL` applies the minor premise of `a`'s constructor `J` (`KAw`) to

* the fields, as a valuation `FV`: a non-recursive field is the label's
  valuation (`KVq a`) at its position; recursive field `k` is the `KCu`
  over its domain's binders of `q |-> h " { <. k , q KTu NY_k >. }`, or
  `(/)` in the Prop case;
* the induction hypotheses, appended by a second `seqom` over the fields
  that runs in step with the one in `df-krtr`:
  `IA(suc e) = if rec(e) ( IA(e) KCons IH(e) ) IA(e)`, `IA(0) = FV`, with
  `IH(e)` the `KCu` over the induction hypothesis's binders of
  `q |-> r " { <. e , q KTu NY_e >. }`.

Typing (`kvrbtyp`): `kcutyp` reduces it to `B(x')` in the recursor type's
body (the motive at the indices and the major premise). By `kcoind`, for
every coherent tree `t`, `rec t` lies in the motive at `t`'s root index
values and at `t` (Type) or `(/)` (Prop):

1. the minor premise's shape (`kmnr`): its first `f_J` binder types are
   the lifted field domains, the next `NR_J` those of the induction
   hypotheses, by induction along the inner `seqom` (`kseqf`: after `n`
   fields the chain has `RR(n) = 1st S(n)` binders, the one at `RR(e)` the
   induction hypothesis of recursive field `e`);
2. `FV` is reached through the field binders (non-recursive fields from
   the label as in `klabcb`, recursive ones by `kcutyp` and coherence),
   and `IA(f)` through the induction hypotheses' binders on top of it
   (induction along the two `seqom`s, `kxtsnoc`, `kcutyp` with the
   induction hypothesis at the children);
3. `krcapp` twice and `kawcmp`: the application lies in the minor's
   codomain, the motive at the constructor's index arguments and at the
   constructor applied to the fields; that application is `t` again
   (`KVcb` at `FV`: the label is rebuilt from `KVq a`, each child from
   `kcuapp`, `kvyxt`), or `(/)` in the Prop case.

Then: Type, `WITB` is the major premise; Prop with large elimination, all
trees with the same root index values have the same `rec` (induction,
with labels determined by the index values: a semantic hypothesis from
`LEC`, as `khle` in 4a); Prop with small elimination, every value is in
a proposition, so the union is `(/)`.

Reuse: `kseq`, `krtp`, `krtsh` and `kvrd1`-`kvrd4` (k16) depend on the
minor premises only through their template; they are regenerated for
`KRtr` by running the k16 generators with the template of `df-krtr` and
renamed lemmas (`kseqr`, `krtrp`, `krtrsh`, `kvrbd1`-`kvrbd4`), with `kmnr`
in place of `kmn`.

Iota rules: `lwreq` at the tree of a constructor value, with the fields
recovered from that tree (`kcueta` for the recursive ones).

In development for the next build (k25): `kcoind` (induction over `KCo`), `kcuext` (`KCu`
depends only on the body's values at the valuations reached), `kcueta`
(a value of a product over `N` binders is the `KCu` of its `KAw`
applications). Layout of the recursor's valuation `x'` (from `df-krtr`):
`x' ` (/)`` the major premise, positions `1 .. Q` the indices (last first),
then the `M` minor premises (minor `j` at `Q + M - j`), the motive, the
parameters. The arguments of minor `j` form a valuation over its `f_j`
fields and `NR_j` induction hypotheses (last IH at `(/)`); a recursive field
`i` is `KCu` over its domain's binders at `SH ( KVq a , KSb <. f , i >. )`
and `KUt` (the branches' binder sets), which the typing relates to the
binder sets at `U` by `HBR`; this needs a lemma that `KCu` depends only on
the set of reached valuations (by induction, an empty sub-domain adds
nothing to `LamL`).

## Recursor values: definition and typing route (2026-11-29, k28)

Definition (`k28a.py`, `df-kvrb`, with `df-ksq` = the chain state `SQF`
of `df-krtr` and `df-kih` = an induction hypothesis's type, so that the
body stays near 24k characters). At the recursor's valuation `x'`:

* `ZL` (constructor context): the fields' valuation on top of the
  parameters `PZ`, by `seqom` over the fields: a non-recursive field is
  `KVq a` at its position; a recursive field `e` (`e e. KRp`) is `(/)`
  (Prop) or the `KCu` over its domain's `KNy` binders, at levels `SG` and
  constants `U`, of `q |-> f " { <. e , q KTu KNy > }` (the children).
* `FVS` (minor context): the unique `p` reached through the minor's first
  `f` binders `Lj` from `YJ(J)` whose `MAPp` (drop the `J + 1` entries of
  the minors and the motive after the fields) is `ZL` (`kxtliftb` gives
  existence; uniqueness by the shift).
* `IAS`: `seqom` over the fields from `FVS`, pushing for each recursive
  field (`-. NOREC`, the test of `df-krtr`'s chain) the `KCu` over the
  `KIh` type's binders of the children's values `g " { <. e , ... > }`.
* `VAL = KAw ( MIN(J) , f + 1st KSq(f) , IAS )`; `MREL` sends a coherent
  tree to the motive at its root index values and at the tree ( `(/)` in
  the Prop case), any other tree to `LW`; `WITB` is the major premise
  (Type) or the type former's set `CY` at the indices (Prop).

Typing, lemma by lemma:

1. `kcoinv` (done): children of a coherent tree are coherent with the
   root index values their branches ask.
2. `kawlw2` (done): `KAw` of a value in `LW` is in `LW` at any valuation
   (the step's value at a non-coherent tree).
3. `kwrcl` (done): generic typing of `LWr` for a step of the shape of
   `KVrb`'s (from `lwrclg`, binders renamed to meet its `$d`).
4. `kzlxt` (done): `ZL` is reached through the constructor's field binders at
   `U`, with `ZL` blanked at the recursive positions equal to `KVq a`
   shifted (induction over the fields).
5. `kfvs` (done, generic in the expression `E`, the count `N`, the lift
   `L` and the target `W`): `FVS` is reached through `Lj` with
   `MAPp FVS = ZL`. Used with `E` the INSL'd field telescope at the
   recursor's levels `s`: `kbdinsl` and `kxtinsl` carry `kzlxt`'s
   membership (at `SG ( s )`) over, and the base is the parameters'
   valuation shifted (`YJ ( J )` from `suc J` on).
6. `kias` (done, k28i, k28j, k28k): `IAS` is reached through the chain
   `CHJ` from `FVS`. `kias` is the bookkeeping (induction on the fields
   with `kseqf`, `kseqfs`, `kiassuc`, `kxtsnoc`, `kdmrc`, `kxtdm`), given
   `HI`: each induction hypothesis's value lies in its type at every
   valuation reached before it. `HI` is discharged by `kihall` from
   `kihv` (for one recursive field: `kcutyp` and `kculw` over the IH's
   binders, the IH an expression by `kihk` = `kihex` at the field's
   domain), `kihq` (the IH's body at a valuation `Q` reached through its
   binders holds `g " { <. K , ( Q KTu NY ) >. }`: `Q` is read back by
   `kxtbk` and `kihbase` as a valuation `V` of the field's domain at the
   type's levels on top of `ZLn ( K )`; `kchild` gives the branch, the
   child and its index values; the motive variable's value is `O`
   (`W2`), the index arguments' values are the child's root index values
   (`kilift`, `kiinsl`, `kinmo`, `kawext`), the field applied to its
   binders is the child (Type, `kcuapp`) or `(/)` (Prop, `kawe`)), and
   `knrrp` (a field that mentions the type former is in `KRp`). The
   context of `kihall`: `kzlxt`'s (`KZL_CTX`), the recursor's levels `s`
   with `SG ( s ) = S`, the children's values `G e. LW` with
   `HG : A. b e. BRX ( G " { b } ) e. MOTV ( F " { b } )`, and `W` (the
   minor's field valuation `FVS`) with `MAPp W = ZL` (`W1`) and the
   motive's value at `f + J` (`W2`).
7. `kzltree` (done, k28l): the constructor's value `FCb` at `ZL` is
   `if ( PR , (/) , ( X LWm F ) )`: the shift of `ZL` past the fields is
   `Z`, its label is `X` (`kzlxt`'s blanking, `kvqxt`, `klbval`/`lamlinv`),
   and at a branch `y` the field's value applied to the branch valuation
   `KVy` is `F " { y }`: `HBR` moves the branch tuple to a valuation reached
   at `U` over `ZLn ( k )` (`kxtio`), where `kcuapp` applies, and
   `kawext` with `ktuinj` relates it to `KVy`. Hypotheses: `KZL_CTX`,
   `HBR : A. k e. RPJ A. r e. XTh ( k , U ) KCu ( dom_k ) ( NY , ONE , S , r , U ) = KCu ( dom_k ) ( NY , ONE , S , BL ( r , k ) , KUt )`,
   and `LamL y e. BRX ( F " { y } ) = F` (`pileta`).
8. `kvrbmin` (done, k28m): `VAL e. MOTV ( X LWm F )`. The minor
   premise's value `M` (in `KI ( MNRk ( J ) )` at `V`) is applied through
   the field binders to `W` and through the chain to `IAS` (`krcapp`
   twice, `kmn`, `kmnr`, `kihall`), joined by `kawcmp`; `RESJ` at `IAS`
   is evaluated: the motive variable is `O` (`W2`), the index arguments
   are the tree's root index values (`kilift` twice, `kiinsl`, `kinmo`
   twice with `kutagr`, `SRX` at `ZL`, `krxval`, `kbdcmp`, `kawext`), and
   the constructor applied to parameters and fields is `FCb` at `ZL`
   (`kicv`, `kvcbval`, `kawcmp`, `kcuapp`, `kxtjoin`, `kfcbfd`), the tree
   (`kzltree`). Extra hypotheses: `V e. D2`, `W e. KXt ( Lj ) ( f , s , V , U )`,
   `M e. KI ( MNRk ( J ) ) ( s , V , U )`, `Ks ( J ) e. _om`,
   `( U ` Ks ( J ) ) = KVcb ( D , J , T , U )`, `SPJ` and `SRX` (as in
   `kvcbtyp`).
9. `kvrbrec` (done, k28n): every tree's recursion value lies in the
   relation `MREL` at that tree. `kvrbcoh` discharges `kvrbmin` at a
   coherent tree with `W` the definition's iota `FVS`: the children are
   trees in `LW` (`kwtlw`, `kbrlw`, `pileta`, `kulaml`), coherent
   (`kcoinv`), and their values lie in the motive (`lamlbeta` on `MREL`);
   `FVS` comes from `kfvs` with `kzlxt` carried over the level
   instantiation (`kbdinsl`, `kdminsl`, `kxtinsl`) and the base shifted past
   the minor premises and the motive (`ksbinvg`); its entry `f + J` is the
   motive. `kvrbstep` adds the non-coherent case (`kawlw2`, with `ksqom`:
   the chain's count is a natural number). `kvrbrec` is `kwrcl` with the
   per-constructor hypotheses quantified over the constructors. Generic in
   the levels `S` (with `SG ( s ) = S`), the parameters' valuation `Z` and
   the recursor's values `H` before the major premise (minor premises,
   motive, parameters, with `H ( suc M + n ) = Z ( n )`). The definition's
   own binders were renamed (`v0`, `w0`, `y0` in `MAPp`, `PZ`, `YJ`) so that
   `FVS`, `PZ` and `YJ` can be substituted into the generic lemmas, whose
   hypotheses bind `v` and `w` with `$d` against `W` and `Z`.
10. `kvrbpt`, `kvrbtyp` (done, k28o): the recursor's valuation `z'` is
   taken apart by k27g's `kvgd1`-`kvgd4` at `G = MNRF` (`krtrg`). `kvrbctx`
   builds `kvrbrec`'s context at `z'`: `S = SG ( s )`, `Z = PZ`, `H = HH`
   (`H ( suc M + n ) = PZ ( n )` by arithmetic on `z'`), the constructors'
   parameter domains (`UNIF`, `kxtdm`), the minor premises in their types
   (`kvgd3`, `MNRF ` j = MNRk ( j )`, `YJ` up to the bound variable).
   `kvrbcy`: every tree in `CY` at the indices goes into the motive at the
   indices (`kvrbrec`, `lamlbeta` on `MREL`, `kawext` with the tree's
   root index values). `kvrbpt` puts the major premise in the type
   former's value (`kvibs`, `kfibfd`, `kvapp`) and follows `kvrpt`'s three
   regimes (k16d's `kvrpt_imx` runs at the levels `s` with the 4b type
   former); `kvrbtyp` is `kcutyp` with its bound variables renamed (the
   step binds `e`, `r`, `k`, `q`), and derives `MNRF ` k e. KEx` from `kmnr`.
   Semantic hypotheses of `kvrbtyp`: `GC`, `G3R`, `CLA`, `UIV` (the type
   former's value), `UTD3`, `Y` with `AGR` and `NMA`, `-. I e. Y`, `UNIF`,
   `HLEb` (large elimination from Prop: `CY` is a subsingleton), and for
   every parameters' valuation `z` and constructor `m`: `NMP`, `HSEM`,
   `HR0`, `HB1`, `HCOD`, `SPK`, `TYK`, `HBR`, `UK` (the constructors'
   values), `SPJ`, `SRX`; and `MK` for every constructor (the induction
   hypotheses are expressions).

Semantic hypotheses for 4-8 (partial valuations `g` reached through the
first fields at `U`; to be discharged in the environment step): `HSEM`
(non-recursive field domains equal at `U` and at `KUt` with the
recursive positions blanked, as in `kvcbtyp`), `HR0` (recursive field
domains at `KUt` are subsets of `1o`, so labels hold `(/)` there), `HBR'`
(the branch tuple sets `KCu ( dom_k ) ( KNy , ONE )` equal at `g`, `U`
and at the blanked `g`, `KUt`), `HCOD` (the codomain's index arguments
take equal values at valuations reached at `U` and at `KUt` that share
the branch's values), `SPK`, `TYK`, `UIV` (as in `kchcb`).

Resolved (k28p): k24's `kchcb` and `kvcbtyp` assumed `HBR` as an equation
between `KXt` sets over different bases (the base at `U` holds the
recursive fields' values, the blanked base `(/)`), unsatisfiable when a
recursive field with a nonempty value precedes another (binary trees).
k28p proves both from `kchild`: the branch's tuple lies in the branch tuple
set at the blanked earlier fields at `KUt`, hence (`HBR`, `kblsh`) at the
earlier fields at `U`; `kxtio` gives the valuation `IO` reached there with
that tuple, where `krcapp` applies the recursive field; the child at the
label's branch valuation is the same (`kawext`, `ktuinj`), and `kchild`
with `HB1`, `HCOD`, `TYK` at `IO` gives the codomain's valuation `W`.

## Iota rules (plan, 2026-11-30, k30)

Rule `J` (k23tpl): telescope `TELR(Y)` over the parameters, the motive, the
minor premises (the chain of `df-krtr`) and the fields of `J`; left side
`KPl(TELR(LB))`, `LB` the recursor applied to the parameters, the motive,
the minor premises, the indices of `J`'s result type and the constructor
applied to the fields (as in 4a); right side `KPl(TELR(XR))`, `XR` the
minor premise of `J` applied to the fields and then, for each recursive
field `e`, to `IHT_e = fun ys => rec params motive minors idx'_e (field_e ys)`
(a `seqom` over the fields); type `TELR(YB)`.

As in 4a (`kiota`), `kipl`, `kcurc` and `kcutyp` reduce the rule to a
valuation `r'` reached through the rule's binders and the valuation `n'`
of the recursor's index binders matching the result type's indices
(`kioz`): (i) `WG(LB) = WG(XR)`, (ii) `WG(LB) e. WG(YB)`.

1. (done, k30a) `kcutr`: iterated lambdas over two telescopes at two
   starting valuations are equal when the binders' domains agree at
   valuations reached with equal tuples and the bodies agree at
   valuations reached through all the binders with equal tuples
   (induction on the number of binders, generalized over both
   telescopes and both valuations).
2. (done, k30b) `krlrval`, `krhrval`, `kryrval`: the definitions at `D`,
   `J`, `R`, with the chain of the minor premises written as k27f's
   `SEQFG` at `G = MNRF` (`kseqrg`); `ktelg`: k17a's `ktel` for a
   recursor type with minor premises `( G ` k )` (`krtgsh`, `kseqg`).
3. (done, k30c) `kcbtree`: at a valuation of the constructor's binders, a coherent tree
   with the constructor's label and the fields' root index values, equal
   to the constructor's value in the Type case (k28p's `kvcbtyp` with
   the tree kept: the explicit children in the Type case, children chosen
   by `ac6sg` in the Prop case).
4. (done, k30d) `kvrbtr`: at a valuation `z` of the recursor's binders and a coherent
   tree `t0` with the indices of `z` as root index values, equal to the
   major premise in the Type case: the body of `KVrb` at `z` is
   `TREES LWr <. FST , t0 >.` (Type: `WITB = { t0 }`; Prop with large
   elimination: `CY` at the indices is `{ t0 }` by `HLEb`; Prop with small
   elimination: every value lies in a proposition, so both are `(/)`).
   `lwreq` gives `VAL(X, F, G)` for `t0 = X LWm F`.
5. The left side at `r'`: `WG(LB)` is `KVrb`'s body at `z' = n' KCons MV`
   (done, k30e: `kvrbap` for any recursor application whose arguments'
   values form a valuation reached through `KRtr`'s binders), `MV` the
   constructor's value at the fields; (ii) from `kvrbpt`. Done: `r'`
   taken apart into `G1`, the fields and the constructor's valuation
   `ZC` (k30f, `kiozc`); the recursor's valuation `z'` with the index
   values `Z0j` and the major premise `MV` (k30g, `kiozz`); the W
   recursion at `( X LWm F )` is `VAL` (k30h, `kvrbeq`).
6. The right side at `r'`: induction along the fields in step with
   `IAS`'s `seqom` (`kawsnoc`): `WG(XR) = KAw(MIN(J), fJ + NRV, IAS)`
   once `ZL(X, F)` is the fields' valuation of `r'` (non-recursive fields
   from the label, recursive ones by `kcueta`, or `(/)` in the Prop case;
   `FVS` is then `r'`'s fields over `YJ(J)` by the uniqueness of the
   iota). Done (k30i, `kiorhs`), given `FVS` agreeing with `r'` on the
   fields, the tests for an induction hypothesis agreeing ( `knmdl` ,
   k30j) and each induction hypothesis's value equal to `IHV`. The
   induction hypotheses agree by `kcutr`: the domains of `IHT_e`'s
   binders at `r'` and of `KIh`'s binders at `IAS`'s state are the
   field's domain read at the same valuation (done, k30j: `kdagl` for
   two lifts of a level instance with equal read-back bases, `kbkg` for
   the binder count and body, `kdmlk`), and the bodies are the recursor
   at the child (steps 4 and 5 at the child's valuation; `kcbtree` now
   also gives, for every branch, the child's coherence at the branch's
   index values and, in the Type case, its equality with the field
   applied to the branch's values). Done for the bodies (k30o,
   `kihfag`, with `kihrb`, `kiagll`, `khhg`). Done for one field (k30q,
   `kioih`): `kcutr` at `E := KRc ( BKq )` (the right side's induction
   hypothesis is `KPl` of it, `kiocod`) and `Z := IHm`, the binder types
   by `kdagl` moved to these telescopes by `kdagrc`, the bodies by
   `kihbr` (the branch from the state's side) and `kihfag`. Its
   hypotheses on the fields' valuation `E` (`FVW`, `FVP`, `W1`, `W2`),
   on the state `IAS ( K )` (in `D2`, shift `HSH`), on `G` (`G e. LW`,
   `HG`, `GREC`: the W recursion at the children) and the k28 context at
   the constructor's tree are discharged in the per-valuation assembly.
7. The per-valuation rule at `r'` (next, k30r and on), split like k17's
   `kioval`/`kiola`, with the existentials opened by `rexlimdva`:
   (a) `kiozc` takes `r'` apart (`G1`, `ZC`, `SHZ = GP`); `kcbtree` at
   `S := SG ( s )`, `z := ZC` gives `g e. MBX` with `PHf ( g )` (the tree
   `TRF ( g ) = LABZ LWm LamL y e. BX ( g ` y )` coherent at the
   codomain's index values `Z0j`, equal to the constructor's value when
   `-. E0`, and `CHG ( g )`); `kiozz` at `X := Z0j`, `A :=` the
   constructor's value gives `z'`.
   (b) Left side, with `g` and `z'` in the context (the top-level copy of
   the last part of `kihfag`): `kvrbap` (`W := r'`, `K := fJ`, the
   codomain spine and `MAJt`; `ZSH` from `XS` and `G1`'s definition,
   `ZIX` from the codomain's index arguments at `r'` against `Z0j`, `Z0`
   the major premise's value), `kvrbtr` at `W := TRF ( g )`, `khhg` and
   the parameters, then `kvrbeq` at `X := LABZ`, `F := LamL y e. BX
   ( g ` y )`, `G := LG`, `H := G1`, `Z := SHZ`: `WG ( LB ) = VALX`.
   (c) Right side: `kiorhs` at `S := s`, `X := FVS`, `W := r'`, with
   `kiotst` for `NMQ`, `kioih` for every recursive field (`knrrp` turns
   `-. NOREC` into `K e. RPJ`) and `FVW`. `kioih`'s hypotheses: the k28
   context at `S := SG`, `Z := SHZf`, `X := LABZf`, `F := LamL ...` (as in
   `kvrbcoh`: `pileta`, `kcoinv` from the tree's coherence, `kfvs` for
   `FVS`'s `W1`, `W2`), `HG` and `G e. LW` (`kvrbcoh`'s derivation from
   `GPI`), `GREC` (`lamlbeta` on `LG`), `CHGA` and `LABL` from `kcbtree`,
   the state `IAS ( K )` from `kias` at `K` (done, k30r: `kihhi`,
   `kiask`; `kvrbfv` gives `kvrbcoh`'s facts), and `FVW`, `FVP` from
   `W1` once `ZL` agrees with `r'` on the fields (non-recursive fields
   from the label by `kzlxt`, recursive ones through `kcueta`, `(/)` in
   the Prop case) and from `ZL`'s shift with `PRM` below the fields. Then `VALX = WG ( XR )` since the
   minor premise's value `H ` ( KSb ` <. M , suc J >. )` is `FKV` at
   `H := G1`.
   (d) Typing: `WG ( LB ) e. WG ( YB )` from `kvrbpt` at `z'`.
   Context bridges still to write: `kcbtree`'s hypotheses `KVCB_H` (the
   per-constructor semantic facts quantified over the constructor's
   parameter valuations) from `SEM`'s `PJS` (quantified over the type's
   parameter valuations; the first `P` binder types agree, `kxtdm`); the
   k28 context at the rule (`KVFV_H`, `KZL_CTX` at `S := SG`,
   `Z := SHZf`, `X := LABZf`, `F := LamL y e. BX ( g ` y )`, `G := LG`,
   `H := G1`) from `kvrbctx` at `z'` with `khhg` (`HH = G1`, `PZ = SHZ`),
   `FPI` by `lamlpi`, `GPI` from `kvrbrec` at the children, `COHX` from
   `kcbtree`.
   The fields' agreement (done, k30s, `kzlw`): induction along the fields `n`
   with `ZLn ( n )` equal to the constructor's valuation cut at `n`.
   Non-recursive `n`: `FLDg`'s label entry is `ZC`'s (the label's tuple,
   `kvqxt`). Recursive `n`, Type case: `FLDg = KCU ( dmK ( n ) , NYK ( n ) ,
   CHF ( n ) , SG , ZLn ( n ) , U )`; at a reached `q` the child
   `F " { <. n , ( q KTu NY ) >. }` is `A ` <. n , ... >.` (`lamlbeta`), which is
   `CH` there (`CHB`), the field applied to the branch values (`kvyxt`,
   `kawext`): `kcutr` on the same telescope (`kxteq` for the bodies) moves
   `CHF ( n )` to `( h |-> KAw ( t , NY , h ) )` and `kcueta` gives the
   field's value `t` (in its type at `ZLn ( n )` by the induction).
   Prop case: both entries are `(/)` (`FLDg` blanks them; the field's
   type is a proposition: `kchild` gives its body's value `FI ` Wq` at
   every reached valuation, which is `(/)` or `1o` in the Prop case, and
   `kiprop` makes the product over the field's binders a proposition).
8. Done (k30t - k30x, 2026-11-30). Steps 7 (a)-(d) as planned, with
   these changes found while writing them:
   * the k28 lemmas fix the bound variables of their statements, and their
     disjoint-variable conditions forbid substituting terms that contain
     them: `kvrbrec` and `kvrbeq` forbid `f` and `v` in `Z`, `kvrbfv` forbids
     `y` in `F`, and several forbid `b`, `e`, `y` in `G`. So the left side
     stays in `z'`'s names (`PZ`, `HH`, the label with bound `v`, the
     children `LamL y e. BX ( A ` y )`), the right side uses `kioih`'s
     names (`SHZf`, `LABZf`, children `LamL d e. BXf ( A ` d )`), the two
     meet at `VALf` by rewriting, and the children's values `G` stay a
     variable: `kiovz` introduces a set variable `g'` with `g' = LG` by
     `isseti` and removes it by `exlimdv`;
   * `GPI` (`G e. PiL i e. ...`) cannot come from `lamlpi` over `i`
     because the step function `FST` binds `i`; `kiogp` takes `lamlpi`
     over a fresh variable, `pileta` for `LamL i e. BRX ( G " { i } ) = G`,
     and `lamlpi` again over `i` with the body `G " { i }`;
   * three semantic hypotheses join `SEM` for the environment step: `TYJ`
     (the result type's index arguments in the former's binder domains,
     already a hypothesis of `kvcbtyp`), `HSRC` (a recursive field's
     domain contains `(/)` at the blanked valuations: the domain is a
     product into the former applied to arguments, `1o` at `KUt`, so
     `pilprf` gives it), and `SPKp` (the shape of the recursive fields'
     codomains, also inside `PJS`, needed outside any valuation for
     `kxrex`).
   Next: closedness and names of the rule terms (k18c, k18d with the k30
   terms), then the environment step.
9. Closedness of the rule terms and the rule at every tail (done, k30y,
   k30z, k31a, 2026-11-30), k18b/k18c with the k30 terms, under `CLH` (k18b: the
   declaration's type and constructor types closed). As planned, with
   these changes: the closedness lemmas take the declaration's shape alone
   (`HD_t`, `G3R`, `SPKp` or, for the recursor type, `SPKA`: `SPKp` at
   every constructor), so `kihs` reruns k28k's `kihk` there and adds
   `kclih`, and `kclihr` reruns `kiotex`'s construction with `S`, `T`
   in the roles of `s`, `U`; the recursor type is closed generically
   (`kclrtg`, minor premises `( G ` k )` closed below `P + 1 + k`) and at
   `MNRF` (`kclrtr`, which also gives `GG`); `kclseq` closes the chain of
   induction hypotheses by induction along the fields. `kiotrf` has
   `kiotr`'s hypotheses, `SPKA` and `CLH`:
   (a) `kclmnr`: minor premise `J` of `KRtr` (`kmnr`'s shape: the lifted
       fields, then one induction hypothesis type per recursive field,
       `IHm`, then the motive at the codomain) closed below `P + 1 + J`
       (k18b's `kclmn`; the induction hypothesis types by `kihex`'s shape:
       binder types the lifted field domain's, closed by `kcllift` of the
       field domain, which `CLH` and `kclbd` close below `P + K`; the
       codomain the motive applied to the codomain's arguments and to the
       field applied to the binders);
   (b) `kclrtr`: `KRtr D` closed (k18b's `kclrt` with `kclmnr`);
   (c) `kcltlr`: `TELR ( Y )` closed when `Y` is closed below `NL`
       (k18c's `kcltl` with `kclrtr`, `ktelg`);
   (d) `kclxr`: `XRr` closed below `NL` (induction along the fields as in
       `kxrex`; the induction hypothesis term `IHT ( K ) = KPl ( RCq ) ` NE`
       by `kiotex`'s construction: `kclpl`, `kclrc` with the binder types
       `BKq` (two lifts of the field domain, `kcllift` twice, `cl_insl`)
       and the body `CODR` (`kclrs` with the head `HDK` = the recursor
       constant at the binders, `kclba`, and the spine `CB` closed by
       `kclrc`'s decomposition of `BKq`; the field `FLD` a bound variable
       below `NL + NE`));
   (e) `kclrlr`, `kclrhr`, `kclryr` (k18c's `kclrl`, `kclrh`, `kclry` with
       `TELR`, `krlrval`, `krhrval`, `kryrval`); `kiotrf`: `kiotr` at every
       tail by `kdefcl0` (k18c's `kiotaf`).
   Next: the environment step: discharge `SEM`, `TYJ`, `HSRC`, `SPKA`
   from the declaration's admissibility (positivity, `kiind` by position,
   `kinmo`, the field types' typing).
10. Names of the rule terms (done, k31b, k31c): k19b/k19c with the k30
   terms, as step 9 with `NM` for `CL` (`knmih`, `kihn`, `knmseq`,
   `knmmnr`, `knmrtg`, `knmrtr`, `knmtlr`, `knmryr`, `knmrlr`, `knmihr`,
   `knmxr`, `knmrhr`). The recursor constant on the right side contributes
   its name `R` ( `R e. M` ).

## Environment step (plan, 2026-11-30, k32 and on)

The 4a route (k20-k22) with the 4b values. `KEnvD`: the least family
containing `KEnvC`'s base and closed under 4a's step and a step for
declarations with recursive fields, which adds the type former, the
constructors, the recursor with induction hypotheses `KRtr D` and the
rules `KRlr`, `KRhr`, `KRyr`. Consistency as `kenvccons`: the invariant
(scoped, a model, closed entries) is kept by both steps.

E1. Values depend only on the names their types mention (k20a's
    `kvcnm`, `kvrnm`): the recursor's value `KVrb ` <. D , <. T , U >. >.`
    at `U` and at the assignment without the recursor's own entry agree
    (the recursor type mentions only the declaration's names, k31b);
    likewise the constructors' values `KVcb` (`kvcbnm`: `kcunm` on the
    constructor type, as `kvcnm`). `kvrbnm` is harder: `U` also occurs
    inside the body `FRB` (the fields' valuation `FVS` through `KXT` of the
    lifted fields, the field values `FLD` and the induction hypotheses'
    values `IHV` through `KCu`), under the binders of the W recursion's
    step, where the valuations are arbitrary sets. Route: `kcudn`/`kxtdn`
    ( `KCu ` E` and `KXt ` E` are empty outside their argument domain,
    from the `frecs` equation), so `kcunm2`/`kxtnm2` hold for arbitrary
    `F`, `R`, `S` (both sides empty outside the domain); `kseqomb`
    (two `seqom` iterations agree up to `N` when their steps agree below
    `N`), since the steps only make sense at field positions (names of
    `IHe` and `DMc` only there, `kihn`); then `FRB ( U ) = FRB ( V )` by
    `mpteq2dva`, `iuneq2dv`, `lameq2dva` (three binders), `riotaeqbidv`,
    and `kcunm` at the outer `KCu ` ( KRtr ` D )`.
    Done (k32a, k32b): `kcudn`, `kxtdn`, `kcunm2`, `kxtnm2`, `kseqomb`
    (bound variables `h'`, `k'`, absent from `KVrb`'s body), `kvcbnm`,
    `kiasnm`, `kvrbnm` (`KVrb ` <. D , <. T , U >. >. = KVrb ` <. D , <. T ,
    V >. >.` when `U`, `V` agree on `Y`, the declaration's types mention
    only names in `Y`: `NMH` at `Y`, with `HD_t`, `G3R`, `SPKA`). As built: `kiasnm` (the
    induction hypotheses' state `IAS` at a generic constructor `J e. M`:
    `kseqomb` on the steps, `FVS` by `riotaeqbidv` with `kxtnm2` and
    `ZL` by `kseqomb` with `kcunm2` at the recursive fields' domains,
    `IHV` by `kcunm2` with `kihn`'s names), then `kvrbnm` (`klbel` for
    `1st ` a e. M`, `lameq2dva` three times).
E2. (next, k33) The model of the extended environment under semantic
    hypotheses (k20c). The four typing lemmas have 62 distinct leaf
    hypotheses (`kvibtyp` 13, `kvcbtyp` 30, `kvrbtyp` 33, `kiotrf` 45),
    26 of them depending on the level valuation (`S` or `s`); the context
    of `kindmodr` takes the level-independent ones as they are and the
    others under `A. l' e. D1` (the recursor's levels `s` give the type's
    `SG ( s )`, as `kindl` does in 4a), the per-constructor ones under
    `A. j e. M`; build the context's leaf list programmatically from the
    lemmas' hypotheses and check that every leaf is covered (normalize
    `s` to `S`; drop `S e. D1`, `J e. M`, `T e. D3` (from `T KMod E`,
    `kmodd3`); derived leaves such as `Cs ( J ) e. KEx`, `RTG2 e. KEx`,
    `GG` may stay as hypotheses and be discharged in E5). The constructor
    entries need `A. j e. M ( U ` Ks ( j ) ) = KVcb ` <. D , <. j , <. T ,
    U >. >. >.` (4a's `KVCALL`), the recursor's `URb`. k20c's `kindx1`,
    `kindx2` are 4a-specific (entries with `KRt`, rules `KRl`/`KRh`/`KRy`):
    write `kindx1r`, `kindx2r` with `KRtr` and `KRlr`/`KRhr`/`KRyr`, then
    `kindmodr` (with k20b's `kmodagr`, `kmodx1`, `kmodx2`).
    Done (k33a): the context `KINDR_H` (`L0` 29 leaves, `PERJ` 6
    per-constructor leaves, `SEMSR` with 15 level leaves and 9
    level-and-constructor leaves), `kindir`, `kindcr`, `kindrr` (closedness
    of `KRtr` through `kclrtr`), `kindlr` (`kiotrf` per constructor and
    level), `kindx1r`, `kindx2r` (k20c's with the 4b entries and rules),
    `kindmodr` (at `Y = dom ( 1st ` E )`: `U KMod EXTR`, the environment
    extended by the type former, the constructors, the recursor `KRtr D`
    and the rules `KRlr`, `KRhr`, `KRyr`), each entry at every level
    valuation and every tail (closed types, `kdefcl0`). E2 done.
E3. Existence and scoping (k20d, k20e): the assignment `U` (former,
    constructors, recursor), names fresh and distinct; constructor types'
    names among the old names and the former's (`knmcs` with the
    recursive fields' domains, which mention the former).
    Done (k33b). The semantic hypotheses that mention the assignment can
    no longer be hypotheses about a given `U`, which is now built; they are
    stated for every assignment `g'` that agrees with `T` on the old names
    and gives the former the value `KVib ` <. D , T >.` (`HSEM`, over all
    levels and, for the constructor leaves, all constructors); the three
    level leaves without the assignment stay as `SEMT`; the leaf that gives
    the constructors their values at every parameters' valuation follows
    from the construction (`ukz_fact`). Bound variables of the built
    assignments (`p'`, `d'`, `b'`, `f'`, `h'`, `r'`) are absent from all the
    lemmas' statements, so substitution needs no renaming. Built:
    `kupdp`, `kupdf` (k20d's `kupd` with those bound variables); `kindu1r`
    (the constructors at `KVcb ` <. D , <. j , <. T , V >. >. >.` over a
    base `V`); `knmcsr` (constructor types' names: binder domains' names
    in `X`, the result type's index arguments' names in `Y`); `kspkm` (the
    shape condition `SPKA` with the names of the recursive fields' index
    arguments in a larger set); `kindur`: `U0` (the former at `T`), `U1`
    (the constructors at `U0`), `UU` (the recursor at `U1`), typing at
    `U0`/`UU` through `HSEM` gives values in `LW`, `kvcbnm` at
    `Y u. { I }` and `kvrbnm` at `YP` (old names, former, constructors)
    move the values to `UU`; `kindexr` (`E. l l KMod EXTR`); `kindscpr`
    (`EXTR e. KScp`, with `Y C_ dom ( 1st ` E )`; the rule terms' names
    from k31's `knmrlr`, `knmrhr`, `knmryr`, the recursor type's from
    `knmrtr`). New admissibility leaves: `NMCR` (constructors' binder
    domains mention old names and the former), the freshness leaves.
E4. Admissibility for recursive declarations, `ADMR`: 4a's conditions
    and
    * shape of the recursive fields (`SPKA`): a field whose domain
      mentions the former is a Pi telescope ending in the former applied
      to the parameters (as bound variables) and to index arguments that
      mention only the old names (strict positivity, Lean's
      `checkPositivity` for a single inductive);
    * R1: the non-recursive fields' domains, the recursive fields' binder
      domains and codomain arguments, and the result type's index
      arguments do not depend on an earlier recursive field: at each such
      position `k` the expression is `KLift ` <. A , <. 1o , k' >. >.` of
      some `A` (`k'` the de Bruijn index of field `k` there); `kiind`
      gives the independence, by induction over the recursive positions
      for the blanked valuations `BL`;
    * universe bounds of the recursive fields' binder domains (a
      derivable sort `<= u`, as Lean's `imax` inference computes the
      field's sort from them), with 4a's bounds for the field domains;
    * typing of the recursive fields' codomain index arguments in the
      former's index domains (`TYK`; Lean gets it from the field type's
      typing by inversion), and of the result type's (`TJ`, as in 4a);
    * the elimination criterion as in 4a (Lean's
      `elimOnlyAtUniverseZero`), which for a Prop with recursive fields
      makes every field a Prop or an index.
E5. Discharge (k21): `SPKA`, `SPJ`, `UNIF`, `GC`, `G3`, `G3R`, `CLH`
    are syntactic (admissibility or shapes); `NMP` from `UNIF` and the
    former type's names; `HSEM`, `HB1`, `HCOD`, `HBR` from the names
    (`kinmo`: `U` and `KUt` differ only at the former's name) and R1
    (`kiind` by position); `HR0`, `HSRC` from the recursive fields'
    shape (at `KUt` the former is the constant `1o`, `pilprf`); `TYK`,
    `TYJ` and `G4b` from derivable judgments (k21a's `kderxt`); `HLEb`
    (coherent trees of a Prop with large elimination are unique) by
    induction over the W-type: the label is determined by the index
    (fields are Props or indices) and the children by the label's
    branches; `UIV`, `UK`, `UTD3`, `AGR` from the assignment.
E6. `KEnvD`, `kenvdstep`, `kenvdcons`, `kenvcd` ( `KEnvC C_ KEnvD` ),
    `kenvdadd`; a smoke test on Nat (the recursive analogue of k29).

### E5 refined plan (2026-11-30)

The semantic leaves of `kindexr`'s context, by kind (k33b's `L0X`, `LJX`,
`SEMT`, `HSEM`):
* structural, from the declaration's shape with existing lemmas: `UTD3`,
  `MKALL`, `GGb` and k31a's two recursor-shape leaves; at the reached
  parameter valuations `z` the leaves without `z` (`NMP`, `SPK`, `SPJ`);
  `IOF`'s leaf `( U ` I ) ` ... = KCu ...` from `UIV` and `kvibval`;
* independence of the blanking (`SNR`/`HSEMp`, `HBR`, `HB1`, `HCOD`,
  `SRX`): general lemmas
  - `kblind`: a class function `F` on valuations with
    `F ` R = F ` R'` whenever `R'` is `R` changed at one recursive
    position below `i` has `F ` BL ( h , i ) = F ` h` (finite induction
    over the positions);
  - per position, for `E = KLift ` <. 1o , C >.` of some `A`: the value
    (`kiind`), the binder domains at depth `N` (`kdmliftc` twice: the
    reindexed valuations agree), hence by `kxtrb` (reached valuations
    rebased onto a base whose binder domains agree pointwise stay reached)
    and `kcurb` (iterated lambdas over such binders agree) the branch
    tuple sets and the rebased branch valuations;
  - `U` against `KUt`: they agree on `Y` (`kutagr`, `-. I e. Y`), and the
    non-recursive domains, the recursive fields' binder domains and all
    index arguments mention only `Y` (`kinmo`, `kxtnm2`, `kcunm2`);
* the recursive field domains at `KUt` (`HR0`, `SRC`, `HSRC`): at `KUt`
  the former is `KTf`, the iterated lambda into `1o`, so the field's
  codomain is `1o` and its Pi is a subset of `1o` containing `(/)`;
* typing (`TYJ`, `TYK`, k31a's index typing): from derivable judgments as
  4a's `ktypx` (k21a's `kderxt`);
* universe bounds (`G4b`, the former's body in `LW ^m ( LW ^m _om )`):
  4a's `kubs` with the recursive fields' binder domains;
* `HLEb`: uniqueness of coherent trees of a large-eliminating Prop, by
  induction over the trees.
New admissibility leaves (E4): R1 for the fields' domains and the result
type's index arguments (a lift at each earlier recursive position), the
recursive fields' binder domains mention only old names, the derivable
judgments for `TYJ`/`TYK`/universe bounds, Lean's elimination criterion.
Done (k34a-k34e): `kblind` (blanking induction over a class function
`F` of valuations, the update at a position written as k23's `kiind`
does), `kbliv` (the value of an expression that is a lift over each
recursive position), `krbcons`, `krb0`, `kxtrb` (rebased reached
valuations, by `kxtsnoc` induction), `kcurb` (iterated lambdas into
`1o`: `kcuinv`, `kcutu`, `ktueq`), `ksbge`, `krbd2`, `krbupd`, `krbid`,
`krbbl` (blanking the base of a rebased valuation, via `kblind` on
`b |-> KI ( E , RB ( G , O , b ) )`), `ksnr` (k24's `SNR`, from `NMNRJ`
and `R1AJ`), `krpss`, `krecz` (k28's `HB1p`, `HBRp`, `HCODp` at a
parameter valuation `Z`, from `G3R`, `SPKp`, `NMRBJ`, `R1BJ`, `R1CJ`),
`ksrx` (k24's `SRXa`, from `R1DJ`). The R1 leaves are stated per
constructor `J`: `R1AJ` (field domains, lifts at earlier recursive
positions), `R1BJ` (recursive fields' binder domains, offset by the
binder), `R1CJ` (their codomain index arguments, offset by `KNy`),
`R1DJ` (the result type's index arguments); names: `NMNRJ`
(non-recursive field domains in `Y`), `NMRBJ` (recursive fields' binder
domains in `Y`). Remaining E5 leaves: `HR0`/`SRC`/k30's `HSRC` (the
recursive field domains at `KUt`: `pilprop`, `pilprf` over the telescope,
the codomain `1o` by `kcuapp` once the index arguments are typed),
typing (`TYJ`, `TYK`, k31a's index typing), universe bounds (`G4b`,
`FIB e. FD`), `HLEb`, and the structural ones (`UTD3` by `kutd3`,
`MKALL` as in k30y's `kclmnr`, `GGb`, `RTG2 e. KEx` and `KPS` by
`krtgsh`, the leaves at reached parameter valuations without them).
Done (k35a): `kmkj` (k30y's `kclmnr` up to the induction hypotheses),
`kmkall` (`MKALL`), `krtgx` (`GGb`, `RTG2 e. KEx`, `KPS ( RTG2 , NR )`).

Remaining E5 route (typing, Props at `KUt`, universes, `HLEb`):
T1. `E_I = <. ( ( 1st ` E ) u. { <. I , <. L , A >. >. } ) , ( 2nd ` E ) >.`
    (the environment with the former added, where Lean checks the
    constructor types). `KUt KMod E_I`: `kmodagr` (`kutagr`, `I` fresh),
    `kmodx1` with the entry `KTf ` s e. KI ( A , s , f , KUt )`
    (`kcutyp` with body `ONE`, `1o` in every sort value; `A` closed and
    its names old, so the tail and the assignment do not matter).
T2. Universe bounds (`G4b`) at `KUt` through k21a's `kderxt` from
    derivable sort judgments in `E_I` (4a's `UBH`, `kubs`, with the
    recursive fields' binder domains); `FIB e. FD` by k24's `kfibfd`.
T3. `HLEb` by `kcoind` (induction over coherent trees) with 4a's `LEC`
    (`khle1` for the label: fields are proofs or indices).
T4. `kvibtyp` at `T`, then `U KMod E_I` (`kmodagr`, `kmodx1`, `UIV`).
T5. `TYJ`, k31a's index typing: `kderxt` at `U` for judgments in `E_I`
    in the constructor's context (4a's `TJ`); values at `T` by `kinmo`.
    `TYK`: the same in the context `( C_J`'s first `P + k` binders,
    then `dom_k`'s `KNy` binders ) (an expression `KRc ` C_J ` <. P + k ,
    dom_k >.`, `kxtcmp`, `kxtdm`).
T6. `SRC`, k30's `HSRC`: `dom_k` at `KUt` at the blanked valuation is a
    Pi telescope (`pilprf` per binder) over the former's spine, whose
    value is `1o` by `kspfi`/`kcuapp` once the index arguments are typed
    (`TYK` moved to the blanked base by `krecz`'s rebasing equalities).
    `HR0`: the same with `pilprop` (the spine's value is in `2o` at every
    valuation: `KAw` of an iterated lambda into `1o`).
T7. The final assembly `kindexar` (E4's `ADMR` in place of the semantic
    leaves; the leaves at reached parameter valuations by `ral_intro` as
    k33b's `ukz_fact`), then E6.

Done (k35b-k35e): T1 `kutmod`, T4 `kumod`; T5 as generic lemmas: `knmty`
(the instantiated binder types mention only names in `Y`), `ktyg` (index
typing at a model, read at constants agreeing on `Y`, from derivable
judgments in the context of `N` binders), `ktyk` (the same in the context
`KRc ` E ` <. N + K , B >.`, through `kxtrc`); T2 `kubg` (one derivable sort
judgment below the former's level) and `kg4b` (k33b's `LS0` first leaf,
the leaves `UBF`/`UBR` with the condition `( KEv ` LV ) ` s =/= (/)`, as
Lean's `is_geq` check implies whenever the level is not syntactically
zero); `FIB e. FD` is `kfibfd` itself; T6 `SRC` (`ksrc`: induction over the
fields; at field `K`, `kzrxk` reaches the blanked valuation at `KUt` from
the hypotheses below `K`, `ktyk` at the model `KUt` types the codomain's
index arguments, `kspfi` gives the codomain the value `1o`, `kprft` puts
`(/)` in the telescope) and `HR0` (`khr0`, through `kspone` and
`kiprop`). The typing leaves are now admissibility leaves: `DERK` for
every constructor and recursive field (the codomain's arguments in the
context of the earlier binders and the field's own binders), the result
type's arguments in the constructor's context; `NM` of the index arguments
comes from `SPK`. Remaining: T3 (`HLEb`), T7, E4, E6.

Done (k35f-k37b, 2026-11-30): T3 `khleb` (k35f: `khle1g` for the label,
`khlel` for the children, by `kcoind`); T7 in k36: `kls0` (the level
leaves), `klsjall` (the per-constructor leaves at every assignment that
agrees with the constants on the old names and gives the former its
value), `klsus` (the leaves at the former's parameter valuations `z` and
constructors `m`: `NMP` from `UNIF` and the former's binder names, `SNR`
by `ksnr` with its bound variable renamed, `HB1`/`HCOD`/`HBR` by `krecz`,
`TYK` by `ktyk` at the parameter valuation moved into the constructor's
parameter tuples by `kxtdm`, `SRX` by `ksrx`, `HR0` by `khr0`, `UIV` by
`kvibval`, all at the type's levels `SGp`), `klsx` (`HSEM`) and
`kindexar`: under `KADM` (the leaves of `kindexr`'s context without the
semantic ones, with `UBF`, `UBR`, `LEC` and the R1, name and typing
leaves added) the extended environment has a model. E4: `ADMR` (k37a) is
`KADM` without the model `T KMod E`, `E e. KScp` and `Y e. ~P _om`
(these come from the environment) and without the four leaves that
`kmkall` and `krtgx` derive from the others (`MKALL`, the minor premises
are expressions, `RTG2 e. KEx`, `KPS ( RTG2 , NR )`); conditions are stated per constructor
under `A. j e. M` and per recursive field under `A. k e. KRp`. E6 (k37):
`kextevr`, `kextclr` (the extension is an environment with closed
entries, from `kclrtr`, `kclrlr`, `kclrhr`, `kclryr`), `kenvdstep` (the
invariant of `kenvcstep` is kept, with `kindscpr` and `kindexar`),
`df-kenvd` (the least family closed under `KEnvC`'s steps and the step for
declarations with recursive fields), `kenvdss`, `kenvdind`, `kenvdcons`,
`kenvcd`, `kenvdadd`, `kenvdadda`. k38: `kadmnat`, `kenvdnat`,
`kconsnat` (Nat satisfies `ADMR`; its one derivation, the field type
`Nat : Sort 1` in the environment with Nat added, is built from
`kdrconstdf` with its setvars instantiated by `vtocl`). Step 4b is
complete.
