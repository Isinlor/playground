# Step 4d: nested inductive blocks (plan)

## What the kernel does

A block is nested when a constructor's field mentions an existing inductive
`J` applied to parameters `Ds` that mention a former of the block (`J Ds is`,
for example `Array Syntax` in `Lean.Syntax.node`). Lean's kernel
(`inductive.cpp`: `elim_nested_inductive_fn`, `restore_nested`,
`environment::add_inductive`) does not have rules of its own for this:

1. Elimination. For each new occurrence `J Ds` (compared up to structural
   equality, the block's parameters as free variables; `Ds` may not mention
   the fields) it adds one auxiliary former for every former `J'` of `J`'s
   mutual block: `J'`'s type at the occurrence's levels with its first
   parameters instantiated by `Ds`, abstracted over the block's parameters,
   with `J'`'s constructors copied the same way. The occurrence becomes the
   auxiliary former applied to the block's parameters and the indices. The
   auxiliary constructors are processed in turn (a queue), so occurrences
   inside them (`List Syntax` inside `Array.mk`) become auxiliary formers
   too.
2. The auxiliary block is checked and its recursors built as for any mutual
   block (Step 4c).
3. Restoring. The environment gets the original formers, their
   constructors with the auxiliary formers replaced by the occurrences, and
   the recursors of all formers (the auxiliary ones renamed `main.rec_1`,
   `main.rec_2`, ... in creation order) with their types and rules restored:
   an auxiliary former applied to parameters `As` becomes `J' Ds` at `As`,
   an auxiliary constructor becomes `J'`'s constructor applied to `Ds` at
   `As`. The auxiliary formers and constructors are not added; the rules of
   `main.rec_k` are keyed by `J'`'s constructors.

## The transcription (`gen4d.py`, done)

`gen4d.py` does the three stages in pure de Bruijn form (the auxiliary
block by the kernel's algorithm, its recursors by `gen4c.py`, the
restoration) and compares the restored recursors with the export. Init
(Lean 4.36.0) has one nested block, `Lean.Syntax` (through `Array Syntax`,
whose constructor makes `List Syntax` a second auxiliary former): the
types and all rules of `Lean.Syntax.rec`, `rec_1` (on `Array Syntax`) and
`rec_2` (on `List Syntax`) agree (`initcheck.sh`).

## The model (plan, revised 2026-12-01)

The environment after a nested step is `E'` = `E` plus the original formers
and constructors and the restored recursors and rules. The auxiliary block
passes Step 4c's checks at `E` (the kernel checks exactly that), so
`E_aux` = `E` plus the auxiliary block has Step 4c's model `T_aux`
(coherent trees). `E'` is not an extension of `E_aux`: in `E'` the field of
`Syntax.node` lies in `[[ Array Syntax ]]`, the value of the old former
`Array` at the new former's value, not in the auxiliary former's value.

The model of `E'` (revised: the new formers keep the auxiliary trees):

* the original formers' values are their values in `T_aux` (coherent
  trees of the auxiliary block);
* `to_old_k`, for each auxiliary former `A_k` standing for `J_k Ds_k`,
  sends a tree of `A_k` to the old value `[[J_k]]` at `[[Ds_k]]`: by
  recursion on the trees, a tree with label `<. j , t >.` (constructor `j`
  copies `J_k`'s constructor `o`) and children `g` goes to `cv_J(o, t'')`,
  `t''` being `t` with the recursive fields filled from `to_old` of the
  children (as functions of the binder values); fields whose type is an
  original former keep their trees;
* `to_old_k` is a bijection: injective by induction on the trees and P3
  for `J_k`'s values, surjective by induction on the rank of the old values
  and P2 for them (a field of `cv_J(o, t)` has a smaller rank, so the
  fields that lie in other auxiliary formers' targets are covered by the
  induction, whatever the order of the auxiliary formers);
* an original constructor's value applies the auxiliary constructor to the
  fields with `to_old`'s inverse on the fields of auxiliary type;
* a restored recursor's value is the auxiliary recursor's value at the
  motives composed with `to_old` (motives of auxiliary formers), the minor
  premises with their auxiliary fields mapped by `to_old`, and the major
  premise mapped by `to_old`'s inverse (restored recursors of auxiliary
  formers, whose major premise lies in `[[ J_k Ds_k ]]`).

The typing of the new constants and the restored rules then reduce to Step
4c's (`kmvrbtyp`, `kmvcbtyp`, the iota rules of k44) through the shape
lemmas of the recursor type (`kmrtgsh`, `kmvgd1`-`kmvgd4`, generic in the
motive types `H` and the minor premises `G`), applied to the restored `H`
and `G`, with the field conversions above.

P1 (constructor values ignore the parameters) is not needed in this form.
P2 and P3 are needed for the old blocks used in a nesting, which are
recorded:

* `KEnvG` holds pairs `<. E , B >.`, `B` a set of recorded blocks (Step
  4a, 4b and structure declarations of one former without indices); the
  invariant is a model `t` of `E` whose values on each recorded block's
  constants are the step's canonical ones (4a: `KVi`, `KVc` at
  `<. D , t >.`; 4b: `KVib`, `KVcb`), with the block's entries in `E`;
* every step keeps the invariant: the canonical values at the extended
  model equal those at `t` (the models agree on the block's names, which
  its types mention only);
* P2 and P3 are lemmas on the canonical values: Step 4a (`kfsel`, the
  pair and `KTu` injective on reached valuations), Step 4b (every coherent
  tree is its constructor's tree, `kzlw`, `kzltree`; `LWm` injective).

Pieces, in order:

1. P2 and P3 for Step 4a's and Step 4b's canonical values.
2. Agreement of the canonical values under models agreeing on the block's
   names; `KEnvG` with its invariant and closure under the existing steps.
3. The auxiliary block as data of the declaration: the step takes the
   nested block, the auxiliary block and the occurrence map; admissibility
   asks that the auxiliary block passes `ADMM`, that restoring it gives the
   nested block's constructor types (a syntactic restoration `KRst`, a
   definition printed from `gen4d.py`'s), and that each auxiliary former
   with its constructors is a recorded old block's at the occurrence's
   arguments.
4. `to_old`, its equations and bijectivity.
5. The typing of the new constants and the restored rules in the model
   above.
6. The step, closure of `KEnvG`, consistency; a smoke test on a small
   nested block through `List` (and `Lean.Syntax`'s encoding as k53 does
   for a mutual block).

Restriction R0/R1 (Step 4b) applies to the auxiliary block as to any block.

## The interface `to_old` needs

Scope of the first version: nested occurrences `J Ds` where `J` is a single
former without indices declared by Step 4a or 4b (or by a structure step,
whose inductive part is Step 4a's): `Option`, `Prod`, `Array`, `List`. This
covers `Lean.Syntax` (through `Array` and `List`). Nesting through mutual,
indexed or nested formers comes later.

For such a `J` with model values written `[[J]](X)` (the former applied to
parameter values `X`, as `KI` of the spine at a valuation) the construction
uses, for each constructor `o` of `J` with `f_o` fields:

* a value function `cv_J(o, t)` of the field tuple `t = ( q KTu f_o )`,
  independent of the parameters: Step 4a's `<. o , t >.`; Step 4b's
  W-tree `( <. o , t' >. LWm g )` (`t'` the tuple with the recursive fields
  cleared, `g` the children read off the recursive fields);
* the constructor's value at a valuation `q` of parameters and fields is
  `cv_J(o, ( q KTu f_o ))` when the sort is not zero at the level valuation
  (P1; for Step 4a this is `KVc`'s body, `kvapp1`);
* the elements of `[[J]](X)` are exactly the `cv_J(o, ( q KTu f_o ))` for
  `q` reached through `o`'s fields at `X` (P2; Step 4a: `kfsval`,
  `kcuinv`, as `kstel` does for one constructor; Step 4b: the W-type's
  coherent trees), with an induction principle for Step 4b (W-type
  induction);
* `cv_J` is injective in `o` and `t` (P3: the pair, `KTu`'s injectivity on
  reached valuations, `LWm`'s injectivity).

`to_old` is then defined on the auxiliary block's coherent trees (Step
4c's `KMco`, labels `<. j , t >.` with the recursive fields cleared and
children for the recursive positions): a tree of an auxiliary constructor
that copies `J`'s constructor `o` goes to `cv_J(o, t'')`, where `t''` is
`t` with each recursive field of auxiliary type filled by `to_old` of the
children (as a function of the field's binder values) and each field of an
original former's type filled by the child itself. P1 above holds for the
constructions so far but is not used by this model.

## Progress and next steps (2026-12-01)

Done (k60, in the build from milestone 64):

* k60a: `kstbj`, `kfsel` (P2 for Step 4a: every element of the former at
  its parameters is some constructor's value `CVo` at a valuation reached
  through its fields), `kfsin` (the converse).
* k60b: the models of the steps with their witness's facts, for the
  record of blocks: `kindexg`, `kindexag` (Step 4a: agreement with the
  given model on `dom ( 1st ` E )`, `UIV`, `KVCALL`, the recursor's
  value), `kmodsg` (structures, from `kmods` with a `strong` flag in
  k57u), `kindexrg`, `kindexarg` (Step 4b, `strong` flag in k33b's
  `gen_kindexr`), `kmindexrg`, `kmindexarg` (Step 4c, `strong` flag in
  k48b's `gen_kmindexr`); `kdefagr` (after milestone 64): the model of a
  definition or opaque declaration (k6b's `TP`, the update at the new
  name) agrees with the given one on the environment's names.

The record (to be fixed once the core below shows which syntactic facts of
a recorded block it needs): `REC ( e , B , t )` for every `d e. B` there are
`t0 , t1 e. D3` and `y C_ dom ( 1st ` e )` with the names of `d`'s types in
`y`, `t0` and `t1` agreeing with `t` on `y`, `( t ` J_d ) = ( KVi ` <. d ,
t0 >. )`, `( t ` c_j ) = ( KVc ` <. d , <. j , t1 >. >. )` (a Step 4a step
gives `t0` = the old model, `t1` = the new one), the former and
constructor names in `dom ( 1st ` e )`, and `d`'s syntactic facts (as in
`KFSEL_H`). The step lemmas then keep `REC` by agreement alone.

Core, in order:

1. `KRst` (restoration; k61a defines it with genk's `Rec`, recursion
   equations `krstb` ... `krstfp`; k61b: `kex2`, `krstid`), by recursion on expressions with a map from the
   auxiliary formers' and constructors' names to templates (the occurrence
   `J Ds` abstracted over the block's parameters): an application spine
   headed by a mapped name with exactly the parameters as arguments
   becomes the template at the constant's levels (`KInsL`) instantiated
   at the restored arguments (`KInst`, last argument first); everything
   else is structural. `gen4d.py` transcribes `KRst` as printed (`krst`,
   `templates`) and checks that it gives the kernel's restoration on all
   10 terms of `Lean.Syntax`'s recursors (types and rules).
   Decision for the restored recursors: their types and rules are not
   computed as `KRst` of Step 4c's terms inside Metamath (that needs `KRst`
   to commute with `KRc`, `KLift`, `KInsL`, `KInst`, each an induction
   with the spine case). They are defined as Step 4c's construction from
   the motive types `H`, the minor premises `G` and the major premise,
   each restored by `KRst` where it sits (`kmrtgsh`'s shape with `H`, `G`
   replaced and the major premise's type a parameter), and a Python check
   compares the printed definitions with `gen4d.py`'s restored recursors
   on `Lean.Syntax` and `mut_small`-style nested tests, as k39tpl does for
   Step 4c. `KRst` itself is still needed for the constructor types in
   the admissibility (piece 2) and for the pieces `H`, `G`.
2. Admissibility of a nested declaration: the auxiliary block passes
   `ADMM`; `KRst` of the auxiliary block's original constructor types
   are the nested block's; each auxiliary former and constructor maps to a
   recorded block's former and constructor at the occurrence's arguments
   (`KRst` of the auxiliary constructor type is the old constructor type
   instantiated at `Ds`).
3. The field relation: a field type of an auxiliary constructor is either
   free of the block's names (`KRst` leaves it, its value agrees) or a
   recursive telescope ending in a former's spine (`KRst` restores the
   codomain); its values correspond by composing with `to_old` on
   auxiliary codomains.
4. `to_old` on the auxiliary block's coherent trees (W-recursion, k42's
   `KMvrb` pattern), its equation, bijectivity (`kfsel`, `kfsin`, pair
   injectivity, tree induction `kmcoind`, rank induction for
   surjectivity).
5. The values of the new constants and the typing (k43's `kmvrbtyp`,
   `kmvcbtyp` with the shape lemmas `kmrtgsh`, `kmvgd1`-`kmvgd4` at the
   restored `H`, `G`), then the iota rules (k44's chain at the restored
   rule telescope).
6. The nested step on `YC` with the record, `KEnvG`, consistency, smoke
   test (a block nested through a recorded Step 4a former such as
   `Option`; `Lean.Syntax` needs Step 4b's `List` recorded too, so P2 and
   P3 for Step 4b's trees and its record come after).

### `to_old` in Step 4c's encoding (spec for the next piece)

The auxiliary block `D = <. TS , <. <. P , LG >. , CS >. >.` (k40a's
format: `TS ` e = <. I_e , <. A_e , Q_e >. >.`, `CS ` j = <. K_j , <. C_j ,
<. F_j , O_j >. >. >.`) lists the original formers first (`e < n0`), then
the auxiliary ones; the occurrence data gives, for an auxiliary former `e`,
the recorded block `d_e` (Step 4a, no indices) and for each auxiliary
constructor `j` of `e` the constructor index `o_j` of `d_e` it copies.
A tree of the block is `( a LWm g )` with label `a = <. j , t >.` (`KMlb`:
`t` the tuple of field values with the recursive positions `KMrp` cleared)
and children `g` at the branches `KMbr` (a recursive position with a
valuation of its binders); its root is `<. O_j , idx >.`.

`KTo` (to be defined by recursion on rank, like `KMvrb` but without minor
premises): for a tree whose label's constructor `j` belongs to an
auxiliary former,

    KTo ( a LWm g ) = <. o_j , ( q KTu F_j ) >.     (the sort not zero; else (/))

where `q` is the fields' valuation built from the label and the children
(k42's `kmzl` pattern) with each child at a branch of a recursive position
whose target former (`KTg`) is auxiliary replaced by `KTo` of it; children
of an original former's type are kept. For a tree of an original former
`KTo` is not used (those trees are the new formers' values).

Facts to prove: `KTo` maps the trees of auxiliary former `e` (at the
parameters `Z`) into `[[ J_e ]]` at `[[ Ds_e ]]` (`kfsin` with the field
relation of core 3); it is injective (pair injectivity, `KTu` on reached
valuations, tree induction `kmcoind` for the children); it is onto (`kfsel`
and induction on the rank of the old value: the fields of
`<. o , ( q KTu f ) >.` have smaller rank, so a field lying in another
auxiliary former's target is covered).

How to build it: as `KMvrb` is (k42a's `mvrbg`): layer 1's W recursion
`( TREES LWr <. FST , t >. )` with `FST = LamL a e. LBX LamL f e. PiL ...
LamL g e. PiL ... VAL`; for `KTo` the step `VAL` is
`<. o_j , ( ZL' KTu F_j ) >.` (or `(/)` at a zero sort), `ZL'` being k42a's
fields' valuation `ZL` with `FLD`'s recursive case reading `g` (the
recursion's values) at branches whose target former is auxiliary and `f`
(the children) otherwise. Its equation comes from the W recursion's
equation as `kmvrbeq` (k44) gets it; `kmzlw` and `kmchild` give the fields
and children of a tree. P3 for Step 4a is `opth` with `ktuinj` (equal
tuples have equal fields); no lemma of its own.

Also in place: `gen4d.py` transcribes `KRst` (`krst`, `templates`) and
checks it against the kernel's restoration (10 terms of `Lean.Syntax`).

Done after milestone 64: `KTo` defined (k62a: `df-kto`, `ktoval`; its
argument is the right-nested tuple `<. D , <. S , <. T , <. Z , <. N ,
<. M , W >. >. >. >. >. >.`, built with k42a's `mvrbg` at `SGo = S`,
`PZo = Z`; the recursion values' codomain is written
`( ( TREES X. LW ) " { ( f " { i } ) } )` so that layer 1's typing `kwrcl`
applies with `R = ( TREES X. LW )`, and the step's value is
`if ( VAL0 e. LW , VAL0 , (/) )`, so it lies in `LW` by construction).
k62b: `ktov` (the value as the W recursion, the tuple's projections
simplified), `ktolw` (every tree's value lies in `LW`, by `kwrcl`),
`ktoeq` (the equation at a tree `( X LWm F )` with a class variable `G =
LamL x e. ( BRX " { X } ) ( KTo ` <. ... , ( F " { x } ) >. )` for the
children's conversions, as k44h's `kmvrbeq`: substituting the lambda
itself under the fields' binder `q'` violates `mpteq12dv`'s `$d`). Next:
at a coherent tree of an auxiliary former, `VAL0` is
`<. o_J , ( q KTu F_J ) >.` with `q` reached through the recorded
constructor's fields at `[[ Ds ]]` (so in `LW` and the guard drops):
needs the auxiliary constructor's field types related to the recorded
constructor's (core 3) and the children's conversions in the recorded
former's value (induction, `kmcoind`).

### The nested declaration's data and admissibility (draft)

Data: the auxiliary block `D` in Step 4c's format (original formers first,
`n0` of them, then the auxiliary ones in the kernel's order), its
recursor names and level counts as for a mutual block, and for each
auxiliary former `e`: a recorded block `d_e` (in the record `B`), the
occurrence's level list `us_e` (in the block's level parameters) and
arguments `Ds_e` (expressions over the block's parameters). The auxiliary
constructors of `e` copy `d_e`'s constructors in order, so the constructor
map is `o_j = j - j_e` with `j_e` the first constructor of `e`.

Checks (beyond `ADMM` of `D` at `E` and fresh names):

* `A_e` is `d_e`'s former type at `us_e` with its parameters instantiated
  by `Ds_e` (`KInsL`, `KInst` chain), behind the block's parameters;
* `KRst ( C_j )` is `d_e`'s constructor `o_j`'s type at `us_e` with its
  parameters instantiated by `Ds_e`, behind the block's parameters;
* `d_e` has no indices (`Q = (/)`), and the recorded facts (`REC`).

The step adds the original formers with `D`'s types, the original
constructors with `KRst ( C_j )`, the restored recursors (templates) and
rules. Semantics of instantiation: `kiinst`, `kiinsd`, `kiinsl` (the value
of an instantiated expression is the value at the extended valuation).

### The model of the nested step, concretely (plan, 2026-12-01 late)

Notation: `T` the old model (`T KMod E`), `U` Step 4c's model of `E_aux`
(`kmindexarg`: `U` agrees with `T` on `dom ( 1st ` E )`, canonical values
`KMvi`, `KMvc`, `KMvrb` on the auxiliary block's names), `t'` the model of
`E'` to build: `T` on `dom ( 1st ` E )`, `U` on the original formers,
and for an original constructor `K_j` the curried function over the binders
of `KRst ( C_j )` that applies `U ( K_j )` to the fields with the fields of
an auxiliary type converted by `KTo`'s inverse; the restored recursors
likewise from `U`'s recursors (motives composed with `KTo`, major premises
converted by `KTo`'s inverse).

v1 restriction (holds for `Lean.Syntax`): a field whose type mentions an
auxiliary former is exactly an auxiliary former applied to the block's
parameters (no binders before it, no indices: the recorded blocks have
none). Then a binder of `KRst ( C_j )` is either the same as `C_j`'s
(no auxiliary name: `krstid`, values agree by `kinmo` since `t'` and `U`
agree on the old names and the original formers) or `J Ds` against `A_e
params`, where `KI` at `t'` is `[[ J ]]` at `[[ Ds ]]` (`kfsel`, `kfsin`
through the record) and at `U` the auxiliary former's trees; `KTo` is the
bijection between them.

The one transport lemma to write (`kxtcv`): for two telescopes of the same
length (the binder types `B1 k` at `t1` and `B2 k` at `t2`), a set `P` of
converted positions, and maps `g` (a bijection from `KI ( B2 k )` onto
`KI ( B1 k )` at related valuations for `k e. P`), with every other binder
having equal values at related valuations: the valuations reached through
the first telescope are exactly the images of those reached through the
second under `g` at the positions in `P` (identity elsewhere). Related
valuations: equal off `P`, `g`-related on `P`. Everything else (the
constructors' typing, the recursors' minor premises and motives, the
rules) then compares values pointwise with `ktoeq`.


### Transport lemmas and the v1 plan (2026-12-02)

Done (k63a, k63b): `CV ( K , z )` (written out) converts a valuation of `K`
binders, position `i` (binder `KSb ` <. K , suc i >.`) sent through
`( G ` binder )`. `kcvcons` (one more binder), `krexiunsn` (existential
over a union of singletons), `kxtcnv` (global: when every binder's values
in the target telescope at converted valuations are the images of the
source's, the reached valuations correspond), `kpfsuc` (the valuation of
the first `M + 1` binders read off a reached valuation, `PF`, conses the
value of binder `M`), `kxtcnvi` (pointwise: a reached valuation of the
source whose converted values lie in the target's binder domains at the
converted earlier values converts to a reached valuation of the target).
The pointwise form is what the tree inductions use (the children of one
tree are the induction hypothesis, not all trees).

v1 scope: nested occurrences through recorded Step 4a blocks (no
indices); a field of an auxiliary constructor that mentions a block former
is a block former applied to the block's parameters (no binders before
it); later binders do not mention such fields. `Lean.Syntax` also needs
Step 4b's `List` recorded and `KTo`'s value for a Step 4b old former (the
W-tree form), after v1.

Pieces for v1:

* B. `KTo`'s fields' valuation is `CV ( fJ , ZL )` of k42d's `ZL` (the
  children at the recursive fields) with `( G ` k )` the conversion
  `w |-> KTo ` <. ... , w >.` at a recursive field whose target former is
  auxiliary and `_I` otherwise (induction on the fields as `kmzlxt`;
  `kcvcons` for the step; at a 0-binder field `kcu0` reads the child).
* C. The field relation: binder `k` of the restored constructor type
  (after the block's parameters) at the new model and a valuation `w`
  has the value of the recorded constructor's binder `k` at the old model
  and the parameters `[[ Ds ]]` read at `w` (`kiinst`/`kiinsd` along
  `KRst`'s instantiation chain, `kinmo` for the agreement of the models);
  an auxiliary-typed binder's restored value is the recorded former's
  value at `[[ Ds ]]`, the auxiliary one the auxiliary trees.
* D. `KTo` maps a coherent tree of an auxiliary former into the recorded
  former's value (`kmcoind`, B, C, `kxtcnvi`, `kfsin`), is injective
  (`kmcoind`, `opth`, `ktuinj`), onto (induction on the rank of the old
  value with `kfsel`; the preimage valuation by `kxtcnvi` with the
  inverse maps; the tree from Step 4c's constructor value).
* E. The model `t'` and the typing of the original formers and
  constructors (the constructor value converts the restored fields by
  `KTo`'s inverse, `kxtcnvi`, then applies the auxiliary constructor's
  value).
* F. Restored recursors: values, typing, iota rules.
* G. The step, `REC`, `KEnvG`, smoke test (a block nested through
  `Option`).

Done after that (k64a): `kfldcv` (one field: `KTo`'s value of field `K` at a
tree is `( GG ` K )` of k42d's field value, both in `LW`; at a 0-binder
recursive field `kcu0` reads the child at the branch `<. K , (/) >.`, and
with an auxiliary target `G` (the children's conversions) gives `KTo` of the
child) and `kzlcv` (the valuations: `KTo`'s fields' valuation is
`CV ( fJ , ZL )` under `GG`; `GG ` k` is `w |-> KTo ` <. ... , w >.` on `LW`
at a recursive field with an auxiliary target outside a proposition, and
`( _I |` LW )` elsewhere; `kcvcons` now takes any sets).

The field relation, made syntactic (refined v1, 2026-12-02): the fields of
an auxiliary constructor that mention a block former come last (true of
`Lean.Syntax`'s `node`, of `List.cons`'s and `Array.mk`'s copies, and of a
block nested through `Option`). Then the converted valuation agrees with
the source below the first such field, and every converted field's domain
is a former spine lifted past the earlier fields, whose value reads only
the parameters. The declaration then carries, per field, the facts the
model needs, checked syntactically (and in Python against the kernel's
translation): for an auxiliary constructor `J` copying the recorded
constructor `o` at `Ds`, field `k` of `J` is `o`'s field `k` with `o`'s
parameters instantiated by `Ds` (lifted past the earlier fields) when it
mentions no block former, and a lifted auxiliary former spine `A_e params`
whose restored counterpart is `J_e Ds_e` otherwise; for an original
constructor, its declared field `k` is the auxiliary block's when that
mentions no auxiliary former, and the restored spine otherwise. The values
follow from `kiinst`/`kiinsd` (instantiation), lifting, and `kinmo`
(models agreeing on the names a domain mentions), without a general
semantic lemma for `KRst`.

`kxtcnvr` (k64b): the pointwise transport onto another base `Q` and level
valuation `L` (the converted valuation rebased onto `Q`, `RB` of k34b). The
comparison of an auxiliary constructor's fields with the recorded
constructor's uses it with `Q = ( Z KCons [[ D ]] )`.

v1 also takes the recorded blocks with one parameter (`Option`, `List`,
`Array`) and sorts that are never zero (a successor level: `Lean.Syntax`,
and `Option`, `List`, `Array` at `Type u`). One parameter makes the
instantiation a single `KInst` at the field depth `k`, whose value is
`kiinst`'s, and the valuation `kiinst` builds at `k` is exactly `WR ( k )`
of `kxtcnvr` with `Q = ( Z KCons [[ D ]] )` (the first `k` values, then the
argument's value, then `Z`). The per-field facts of the declaration become:
a field `k` of `J` that mentions no block former is
`KInst ( KInsL ( DM_o ( k ) ) us ) <. D , k >.`; a field with a block former
is `KLift ( SPINE_e' ) <. k , (/) >.` and the same instantiation of `o`'s
field is `KLift ( TEMPLATE_e' ) <. k , (/) >.`; the template is
`KInst ( KInsL ( SPd ) us' ) <. D' , (/) >.` with `SPd` the recorded former
applied to its parameter (the term `kfsin`'s value is read at). With them
the `into` direction is: `kmcoind` over the class of trees whose conversion
(for an auxiliary root) lies in the template's value at `Z`; at a tree,
`ktoeq`, `kzlcv`, `kmzlxt`, then `kxtcnvr` (per field: `kxtfld`, the
facts above with `kiinst`, `kiinsl`, `kilift`, `kinmo`, and the induction
hypothesis at an auxiliary field), then `kfsin` and `ktueq`.

Done (k64c): `kfldins` (the value of `KInst ( KInsL ( B ) Y ) <. D , K >.` at a
valuation whose shift by `K` is `Z` is `B`'s value at the instantiated
levels and the valuation rebased onto `( Z KCons [[ D ]] )`: `kiinst`,
`kilift`, `kiinsl`, and the pointwise identification with `RB`) and
`kliftsh` (a lifted expression's value at a valuation with shift `Z` is the
value at `Z`). These are the per-field facts' semantics. `ktueqrb` (after
milestone 66): a rebased valuation's tuple of its first `N` values is the
original's.

Next: the `into` theorem. Its tree step needs k42d's `KZL_CTX` at every
label of the closure in `kmcoind`; k44's `kmvrbrec`/`kmvrbstep` discharge
the same context from the block-level hypotheses and are the pattern to
follow.

#### The `into` theorem (spec for the next piece)

Context: the block-level hypotheses of k42n's `kmvrbrec` (`KVR_H`: `HA0`,
`HN0`, and `PJALL`, k42d's per-constructor facts quantified over the
constructors `m e. Mm`) at the parameters `Z`, and the nested data:
`N` (the original formers come first), `M` (auxiliary constructor to
recorded constructor), and per auxiliary former `e`: the recorded block
`d_e` with `kfsin`'s hypotheses (its record), the argument `D_e`, the
levels `us_e`, the template `TP_e = KInst ( KInsL ( SPd ) us_e ) <. D_e ,
(/) >.`; per auxiliary constructor `m` of `e` copying `o = M ( m )`: the
fields mentioning a block former come last and have no binders, and
field `k` is `KInst ( KInsL ( DM_o ( k ) ) us_e ) <. D_e , k >.` (no block
former) or `KLift ( SPINE_e' ) <. k , (/) >.` with the same instantiation of
`DM_o ( k )` equal to `KLift ( TP_e' ) <. k , (/) >.`; the block's sort and
the recorded blocks' sorts are never zero.

Claim: `COt C_ H` with `H = { w | ( -. ( 1st ` ROOT ( w ) ) e. N ->
KTo ( w ) e. ( ( KI ` TP_( 1st ` ROOT ( w ) ) ) ` <. S , <. Z , U >. >. ) ) }`.

Proof: `kmcoind`; at a label `a` with children `g ` b` in `H`: `ktoeq`
(with `G` the lambda of the children's conversions), `kzlcv` (k42d's
`KZL_CTX` at `a` from `PJALL` as `kmvrbrec` does), `kmzlxt` (k42d's
valuation is reached through `a`'s constructor's fields at `U`),
`kxtcnvr` with target `o`'s fields at the levels `us_e` from
`( Z KCons [[ D_e ]] )` (per field: `kxtfld`, then `kfldins` for a field
without block formers and `kliftsh` with the induction hypothesis for an
auxiliary one), `kfsin` at the record of `d_e`, `ktueq` (the rebased
valuation's first `f` values are the converted ones), and `kfldins` at
depth `(/)` for `TP_e`'s value.

Done (k65, 2026-12-02): `kseqpos` (in a sequence of valuations each
consing one value, binder `K` of the `N`-th holds the value consed at step
`K`), `kcvid` (conversion by identities), `kf42ch` (k42d's value of a
0-binder recursive field is the child at `<. K , (/) >.`), `ktoinfn`,
`ktoinfa` (the per-field hypothesis of `kxtcnvr`: a field without a block
former, unconverted, lies in `O`'s field instantiated; an auxiliary field
is the child, whose conversion lies in the template's value), and `ktoin1`
(`into` at one tree: `ktoeq`, `kzlcv`, `kxtcnvr`, `ktueqrb`, `kfsin`,
`kfldins` at depth `(/)`). `kxtcnvr`'s per-field hypothesis may now assume
the converted earlier values form a valuation in `LW` (its induction has
it). `GG` binds `k'` and `w'` (free of `kxtcnvr`'s bound variables).

`ktoin1`'s context: k64a's `KZLCV_H`; k65b's `NF` (the per-field facts
`C1`-`C3`, the children's conversions `C4`, the argument `A`, the levels
`I` and `L`, the block not a proposition, `O`'s field telescope `BO` an
expression with binder tags); k65c's `NG` (`kfsin`'s hypotheses for `E` at
`L` with both models `U`, `( Z KCons [[ A ]] )` reached through `E`'s
parameter, `F` a family of trees, `( M ` J ) = O`, equal field counts,
`E` not a proposition at `L`, the template of `J`'s former, which is an
expression). Next: the assembly over all coherent trees with `kmcoind`
(k42n's `kmvrbrec` shows how `KZL_CTX` comes from the block-level
hypotheses at every label), then injectivity and onto.

Done (k66-k67, 2026-12-02): `ktoin` (k66b): `COt C_ HS` with `HS` the
trees whose conversion lies in the template's value of their former when
that former is auxiliary; the context is `kmvrbrec`'s block-level
hypotheses (`HA0`, `HN0`, `PJALL`), `N`, `M`, `CEX` (the templates of the
auxiliary formers are expressions), the block not a proposition, and the
nested data of `ktoin1`'s context that mention the constructor, quantified
as `A. m e. Mm ( -. ( Os ` m ) e. N -> ... )` with the recorded block
`( W ` e )`, levels `( V ` e )` and argument `( R ` e )` of each former `e`.
`ktoin1` now also gives `KTo`'s value at the tree as the pair
`<. ( M ` J ) , ( CVG KTu fJ ) >.`. `tree_kto` (Python) assembles
`ktoin1`'s context at any label whose children are coherent trees in `HS`;
`ktoin1` binds `y` apart from `F`, so the children's lambda is taken with
bound `z` (`cbvlamlv`).

`ktoinj` (k67c): `COt C_ HI`, `HI` the trees `w` with an auxiliary former
such that every coherent tree `v` with the same former and conversion is
`w`. Hypothesis `MINJ`: auxiliary constructors of one former copy distinct
recorded constructors. Step: decompose the other tree (`lwtinv`,
`kmcoinv`), both conversions as pairs (`tree_kto`), the same constructor
(`opth`, `MINJ`), then `ktoinj1` (k67b: per field, `kzlfv` gives the field
value as the child at `<. t , (/) >.` or the label's value, `GG` converts
an auxiliary child and is the identity elsewhere, the induction hypothesis
gives equal children at auxiliary fields, `kvqrec` the label's value `(/)`
at recursive fields; `ktueq`, `kmvqxt`, `kmlbop` give equal labels), and
`kbr0all` (every branch is `<. k , (/) >.`) with `lamleq` the same children.

Next: onto. For a value `u` of the recorded former `J_e` at `[[ Ds_e ]]`
(`kfsel`: `u = <. o , ( q KTu f ) >.` with `q` reached through `o`'s
fields), a preimage tree: the label `<. j , t >.` with `j` the auxiliary
constructor of `e` copying `o` (needs `M` onto the recorded constructors
per former), `t` the fields of `q` that mention no block former and `(/)`
at the recursive ones, children the preimages of `q`'s auxiliary fields
(induction on rank: a field value has smaller rank than `u`) and `q`'s
fields of original formers' types themselves (they lie in the original
formers' tree sets, the model's values). The tree is coherent (its
children's root indices: the auxiliary block has no indices in v1) and
converts to `u` (`ktoin1`'s value equation and `ktueq`).

#### Onto, concretely (plan, 2026-12-02)

Claim, by induction on the rank of `u` (`tfis2` on `( rank ` u )`, with
`ktuelrk`/`rankopel2`, k68a: a field value has smaller rank than the value):
for every auxiliary former `e` and `u` in `e`'s template value at `Z`
there is a coherent tree `X` with `RF ( X ) = e` and `KTo ( X ) = u`.
v1 adds: the block has no parameters (`VNP`), its formers no indices
(`VNI`), and the auxiliary constructors of a former cover the recorded
constructors (`MSURJ`).

* `u` lies in the recorded former's value at `<. L_e , ( Z KCons [[ A_e ]] ) >.`
  (`kfldins` at depth `(/)`, as at the end of `ktoin1`); `kfsel` gives the
  recorded constructor `o` and the reached valuation `q` with
  `u = <. o , ( q KTu f_o ) >.`; `MSURJ` an auxiliary constructor `m` of
  `e` with `( M ` m ) = o`.
* The fields valuation `W` of `m` at `U`: `kxtcnvr` with the roles
  reversed (source `o`'s fields at base `( Z KCons [[ A_e ]] )` and levels
  `L_e`, target `m`'s fields at base `Z` and levels `S`; conversion the
  identity at fields without a block former, the preimage
  `( iota X ... )` at auxiliary fields, existence by the induction
  hypothesis and uniqueness by `ktoinj`). Per field: a field without a
  block former has only such fields before it (`C3`), so `kcvid`,
  `kfldins` and `C1` identify its domain with `o`'s at `q`'s prefix
  (`kxtfld` on `q`); an auxiliary field's domain at `U` is the coherent
  trees of its target former (`krecdom`, k68b, done), which hold the
  preimage.
* `kontree` (next): at a fields valuation `W` of constructor `J` at `U`,
  Step 4c's constructor tree (`kmcbtree`: coherent, root former `Os ( J )`;
  `kmlabcb`: its label is a label) has fields valuation `W` (`kmzlw`, as
  k44s's `kmiorc` does), so `tree_kto` gives its conversion
  `<. ( M ` J ) , ( CVG ( fJ , W ) KTu fJ ) >.`. Context: `KTOIN_H`, `VNP`,
  `OWN`, and the constructor-typing facts of `kmcbtree`'s context that
  `PJALL` lacks (`HSEM`, `TYJa`, `HBRm`, `HB1m`, `HCODm`, `TYKm`), which
  Step 4c's admissibility provides for every constructor.
* `CVG ( fJ , W )` agrees with `q` on the fields (the conversion of the
  preimage is the field value, elsewhere the identity), so `ktueq` gives
  `KTo` of the tree `= u`.

Pieces: k68a (ranks, done), k68b (`krecdom`, done), `kontree`, the
reversed per-field facts, the induction step and the assembly.

Done (k68-k69, 2026-12-02): `kontree` (k68c): at a fields valuation `B`
of an auxiliary constructor `J` at `U` (no parameters), Step 4c's
constructor tree (`kmcbtree` at `B`, `kmlabcb`) is a coherent tree of
`J`'s former; `tree_kto` gives its conversion and `kmzlw` the fields'
valuation `B` read off it, so `KTo` of the tree is
`<. ( M ` J ) , ( CVG ( fJ , B ) KTu fJ ) >.`. The label is taken with a
binder no template binds (Step 4c's label binds `v`, which the templates
bind around the constructor), and `kmzlw` with the children's lambda
binding `z`. k69a: `krbsh`, `krbrb`, `kpfsh` (rebasing and prefix
valuations), `kmrx0` (no indices: a root index value is its former with
`(/)`), `konpre` (the restricted description of the unique preimage tree,
by `ktoinj`). k69b: the preimage map `GI` (`k' |->` the description at an
auxiliary field, `( _I |` LW )` elsewhere) and the per-field facts of
`kxtcnvr` with the roles of k65 reversed: `kontoqa` (an auxiliary field's
value lies in the target's template value, has smaller rank, so has a
preimage), `kontofa` (it lies in the field's domain: `krecdom`, `kmrx0`),
`kontofn` (`kcvid`, `kfldins`, `krbrb`), `kontog` (`GG` undoes `GI`).
k69c: `konto1`, one value `<. O , ( Q KTu fO ) >.` with the induction
hypothesis below `( Q KTu fJ )`: `kxtcnvr` gives the fields valuation `W`
of `J`, `kontree` (through a quantified valuation, the conversion's binder
renamed apart from `CVG`'s) and `kontog`, `ktueq` the value. k69d:
`konih` (the hypothesis below a smaller rank), `konto2` (the step:
`kfldins` at depth `(/)`, `kfsel`, `MSURJ`, `konto1`); k69e: `konto`
(`tfis2` on the rank, with the block's hypotheses inside the induction
formula so no context binds its variables). The block-level hypotheses
of `konto`: `ktoin`'s, `MINJ`, `MSURJ`, `VNI`, `VNP`, `kontree`'s
constructor facts quantified over the auxiliary constructors, and the
nested data of each auxiliary former (`kfsel`'s and `kfldins`'s at the
former, quantified over the auxiliary formers).

So `KTo` restricted to the coherent trees of an auxiliary former is a
bijection onto its template's value (v1). Next (E): the model of the
original formers and constructors (the constructor value through `KTo`'s
inverse on the auxiliary fields) and their typing; then the restored
recursors (F) and the step (G).

Done (k70, 2026-12-02): E's typing of the original constructors. k70a:
`kmvcbfc` (the body of a Step 4c constructor's value lies in its result
type's value at every valuation of its binders: `kmvcbtyp`'s generator run
up to `kcutyp`), `kcodom` (with no parameters and indices, a constructor's
result type has the coherent trees of its owner with no index values as
value at every valuation, as `krecdom`). k70b: `kontcfa`, `kontcfn`, the
per-field facts of `kxtcnvr` from an original constructor's declared type
`X` (fields per `CN1`: the auxiliary constructor's field when not
auxiliary, `CN2`: the lifted template of the target former otherwise) to
the auxiliary constructor's telescope, by `GI` (an auxiliary field's value
is a template value, so `konto` and `konpre` give its preimage). k70c:
`kfvlwd`, `kontyp`: the curried function over `X`'s fields whose body at
`h` is the auxiliary constructor's body `FCx` at `GI`'s conversion of `h`
(rebased onto `Z`) lies in `X`'s value (`kcutyp`, `kxtcnvr`, `kmvcbfc`,
`kcodom` at both valuations, the declared result type `CODX`).

Next (F), the restored recursors, by transport rather than a port of k43:
the restored recursor type is `KRst` of the auxiliary one, so it has
`kmrtgsh`'s shape at the restored motive types and minor premises
(`KRst` is structural on `Pi`). Its value is the curried function over its
binders whose body at a valuation `v'` is `KMvrb`'s body at `conv ( v' )`:
motives of auxiliary formers composed with `KTo`, minor premises composed
with `KTo` on the auxiliary fields, the major premise of an auxiliary
former sent through `GI`. Typing: `kcutyp`, with `conv ( v' )` reached
through the auxiliary recursor's binders (per binder: motive types as
function sets, a minor premise's own telescope transported the other way
by `ktoin`, `kontree` for its result at an auxiliary constructor and
`kontyp`'s body for an original one) and the codomains equal
(`KTo ( GI ( x ) ) = x`). The iota rules: the restored constructor
application's value (the recorded constructor's pair, or the original
constructor's body) sent through `GI` is the auxiliary constructor's tree.

Done (k71, 2026-12-02): `kcuconv` (k71a: an element `G` of one product,
applied to the converted valuations of another telescope whose codomain
takes the same values, gives through `KCu` an element of that telescope's
product) and `krstsem` (k71b: with no parameters `KRst` replaces the mapped
constants by their closed templates and is structural elsewhere, so the
value of a restored expression at constant values `T` is the expression's
value at `T` updated at the mapped names by the templates' values; `krstmd`:
the updated values are constant values).

Decision for F (revised): the restored recursor types and rules are
literally `KRst` of Step 4c's (as the kernel computes them, and as
`gen4d.py` checks), and `krstsem` evaluates them as the auxiliary block's
terms at the updated constant values `TT` (auxiliary formers and
constructors at their templates' values, everything else the new model's).
So the typing of the restored recursor of former `e` compares the same
expression `( D KMrt e )` at two constant valuations: `TT` and the
auxiliary model, whose recursor value lies in it (Step 4c's model). The
restored recursor's value is `kcuconv`'s `KCu` with `C` the conversion of
the recursor's valuations: motives of auxiliary formers composed with
`KTo`, minor premises transported by `kcuconv` again over their own
telescopes (fields of auxiliary type by `KTo`, induction hypotheses
unchanged), the major premise of an auxiliary former by `GI`. The
conversion of a binder may depend on the whole source valuation (the minor
premises' domains depend on the motives): `kxtcnvr`'s `G` is taken as a
term in the source valuation. No `KRst` commutation lemma (`krstbd`) and
no restored templates are needed. With `P = Q = 0` and recursive fields
without binders the binder types simplify (`krc0`, `kba0`, `krs0`): a
motive type is `Pi` over the former's constant into a sort, an induction
hypothesis applies one bound variable to another, the major premise's
type is the former's constant.

Done (k72, 2026-12-02): `kmrtz` (k72a: with `P = Q = 0` the recursor type
`( D KMrt E )` has the motive types `<. 5o , <. I_t , Sort >. >.`, the minor
premises `( MNRF ` j )`, the constant of `E` as binder types, and body
`motive E` applied to the major premise, after `suc ( n +o m )` binders);
`kcvseq` (k72b: when binder `b`'s conversion is `( F ` b )` at the converted
and rebased earlier values, `kxtcnvr`'s converted prefixes are the recursion
`CVS` consing each converted value, so `G` is defined from `CVS`; the minor
premises' conversion needs the converted motives in its base, and the minor
premise's value does not visibly ignore the earlier minor premises).

Next: `krcvm` (a motive converted by `y |-> LamL x e. trees ( y " { KTo x } )`
lies in the motive type at the auxiliary model, under `HM1`: `KTo` maps the
trees of an auxiliary former into its constant's value at `V`, and `HM2`:
`V` and the auxiliary model agree on the original formers), the major
premise's conversion (`GI`), the minor premises' conversion (`kcuconv` over
the minor premise's telescope: fields of auxiliary type by `KTo`, the
induction hypotheses unchanged; the induction hypotheses' values with
`P = Q = 0` and no binders apply one bound variable to another; the
codomain through the constructors' values, hypothesis `HC`), then the
recursor's typing by `kxtcnvr` with `G` from `kcvseq` and `kcuconv`.

Done (k72c-k74b, 2026-12-06): `kmotv`, `krcvm`, `krcvmb` (k72c: with no
indices a motive type's value is `PiL` over the former's constant into a
sort; the converted motive `MCV ( t , y ) = if ( t e. N , y , LamL x e.
trees ( y " { KTo x } ) )` lies in the motive type at the auxiliary model
under `HM1`, `HM2`, and applying it to a tree gives `y` at the tree's
conversion). `krcvnx`, `krcvn` (k73a: a minor premise's telescope of `H`
binders, the first `F` fields with the auxiliary ones `X` last, the rest
induction hypotheses: its value at base `B` and `V` gives through `KCu`
and the conversion `CJ` (fields in `X` by `KTo`) a value at base `A` and
`U`, from per-binder facts A1, A2, B1, B2 and the codomain C1). `krcvn2`
(k73b: B2 and C1 from facts that do not mention the bases: the base `A`
holds the converted motives of `B` (BR), the induction hypotheses' targets
(PQ, IHR), the codomain (CD) and the constructor's values (HC)). `krecty`
(k74a): the restored recursor of former `E`, `KCu` of the auxiliary
recursor's value `G` at the converted valuations `CT`, lies in the
recursor type at the constant values `V`; the conversion of binder `k`
(`FF`) is `MCV` at a motive, `L` at the major premise (an inverse of
`KTo`, HJ), and `Y'` at a minor premise, read at the converted prefix
(`kcvseq`); the minor premise types are a class function `W` (kmrtz:
`MNRF`), which keeps the statement small. `krectyb` (k74b): `Y'` is
`krcvn2`'s map `YT` and HN becomes `krcvn2`'s hypotheses for every
constructor (`PCF`, with the constructor data as class functions `H'`,
`F'`, `X'`, `W'`, `P'`, `Q'`, `O'`, `K'`).

Next: the facts `PCF`, `HMT`, `HJ`, `G e. ...` and kmrtz's `Z1`-`Z5` for a
nested block in v1, from the auxiliary block's admissibility (Step 4c) and
the nested data (k65-k70): a minor premise's fields are the constructor's
fields lifted over the motives and the earlier minor premises (`kmmn`),
its induction hypotheses apply the target's motive to the field (`kmihk`),
its codomain applies the owner's motive to the constructor at the fields;
A1 by locality of the field types and agreement of `U` and `V` off the
auxiliary names, A2 by `ktoin`, HC by `kontree` (auxiliary owner) and the
original constructors' values (k70), HJ by `konto`/`konpre`, HM1 by `ktoin`
and HM2 by the model's choice of the original formers' values. Then the
iota rules and the step.

Done (k75, 2026-12-06): `kmch0`, `kmch1` (the chain of induction
hypotheses when the recursive fields come last: start `S0` before them,
then count `M` and the induction hypothesis of field `A +o r` as binder
`r`); `kmnrz` (the minor premise of constructor `J` in v1: `F +o M`
binders, the fields' domains lifted over the motives and earlier minor
premises, the induction hypotheses `<. 3o , <. motive , field >. >.`, the
body applying the owner's motive to the constructor at the fields);
`kiliftag` (a lifted term closed at its cut point is local below it);
`kpcj` (krcvn2's facts for one constructor: A1 by closedness and names in
the agreement set `Y` of `U` and `V`, A2 by `HM1` at the auxiliary
fields' targets, B1/PQ/IHR from the induction hypotheses' shape, CD from
the body, with `HC` and the owner as hypotheses); `kpcf` (PCF from
`kpcj`'s hypotheses for every constructor, the data as class functions of
`j`). v1 restriction added: in each constructor the recursive fields come
last and the auxiliary ones after the original ones.

Next: the model facts for a nested block (`HMT`: `ktoin` and the model's
choice of the original formers' values; `HJ`: `konto`/`konpre`; the
auxiliary recursor's value in its type: Step 4c's `kmvrbtyp`; `HC`:
`kontree` and the original constructors' values) and kpcj's
per-constructor hypotheses from the auxiliary block's admissibility; then
the iota rules and the step.

### Remaining plan for F and G (2026-12-06)

F1. Model facts in a nested context (the new model `T'` agrees with the
auxiliary model `U` on the original formers and with the base on the old
names; `TT` is `T'` updated at the auxiliary names by their templates):
`HM1` at an auxiliary former from `ktoin` (the template value at `U`
equals `TT`'s at the former's name: the template mentions old names only,
`kinmo`, and is closed, `kiclo`); `HM2` at an original former from the
model's choice; `HJ` at an auxiliary former `E` with `L` the preimage map
of k69b (`konto`, `konpre`); the auxiliary recursor's value in its type at
`U` (Step 4c's `kmvrbtyp`); `HC` at an auxiliary owner from `kontree`, at
an original owner from the original constructors' values (k70) and
`KTo ( GI ( x ) ) = x`.

F2. kpcj's per-constructor hypotheses from the auxiliary block's
admissibility (`ADMM`'s semantic consequences, k49-k51) and the v1
conditions of the nested declaration: the contiguous recursive fields,
each the constant of a former of the block with the block's level list
(`SPKp` with no binders, `kmtgih`), the auxiliary fields last
(`C3`), the fields' closedness and names (Step 4c's `KCl`, `KNm` facts),
`Y` the old names with the original formers' names.

F3. The restored iota rules: by `krstsem` a restored rule is Step 4c's
rule evaluated at `TT`; its left side is `KCu` of `G` at the converted
valuation, where the major premise converts (`GI` of the template value
of an auxiliary constructor, or the original constructor's body) to the
auxiliary constructor's tree, so Step 4c's iota (`kmiotrf`) gives the
converted minor premise at the converted fields and induction hypotheses,
which `krcvn2`'s map turns back into the original minor premise at the
original fields and the restored recursor's values.

G. The step: `T'` defined (original formers: `U`'s values; original
constructors: k70's values; restored recursors: `krecty`'s values),
the entries hold (formers: Step 4c's typing; constructors: `kontyp`;
recursors: `krectyb` with F1, F2; rules: F3), scoping, the admissibility
predicate of a nested declaration (the auxiliary block passes `ADMM`, the
restoration gives the declared constructor types, the auxiliary formers
copy recorded blocks at their occurrences, and the v1 conditions),
`KEnvG` and its closure, consistency, and a smoke test through `Option`.

F3 in detail (plan, 2026-12-06). Step 4c's rule terms (k39tpl): the left
side `KPl` of the rule telescope over `rec_O` applied to the parameters,
motives, minor premises and the major premise `K_j` applied to the
fields; the right side `KPl` over the minor premise `j` applied to the
fields and, for each recursive field, the induction hypothesis
`rec_tg` applied to the motives, minor premises and the field; the type
the owner's motive at the major premise. Pieces:
1. `krecap`: for `q` reached through `RT`'s binders at `V`,
   `KAw ( KCUR , <. NS , q >. ) = KAw ( G , <. NS , ( CT ` q ) >. )`
   (`kcuapp`, the `LW` guard by the value's membership).
2. `krecw` (the restored recursor's recursion): when the major premise of
   `q` is constructor `j`'s value at fields `f`, the value is the minor
   premise of `q` applied to `f` and the induction hypotheses, each the
   restored recursor of its target at `q` with the field as major premise.
   Proof: `krecap`; the converted major premise is the auxiliary
   constructor's tree at the converted fields (`HC`, `konpre`); Step 4c's
   recursion at a tree (`kmvrbtr`, `kmvrbrec`); the converted minor
   premise's value is the original minor premise at the back-converted
   fields (`krcvn2`'s `NCV`, `kcuapp`); the conversions of the motives and
   minor premises do not depend on the former (the prefixes `CVS ( k )`,
   `k e. NFM`, of `CT_O` and `CT_tg` agree).
3. The rule at a valuation of its binders at `TT`: the left side by
   `krecw`, the right side by Step 4c's `kmiorhs` at the constant values
   `TT` (it is generic in them), with the induction hypotheses' values
   from `krecap` at the targets.
4. The rule at `R0` and at every tail (as `kmiotr`, `kmiotrf`), then
   through `krstsem` at `T'`.

Done (k76-k78, F3 in progress). `krecap` (piece 1). Route chosen for the
restored rule at the restored constant values `V` (the per-valuation step
of a copy of k44x's `kmiotr`): convert a valuation `r'` of the rule's
binders at `V` to one at the auxiliary model `U` (`krcnv`, with the rule
telescope `T0` as `E`), apply Step 4c's `kmiov` at `U` there, and transfer
each side back:
- left side: `kapptr` (from `kappsp` at both sides and `krecap`); its
  hypothesis on the converted recursor valuation comes from `kctval`,
  `kcnvval`, `kcvsag` (positions after the major premise) and the major
  premise relation (from `kpcj`'s `HC` at the minor premise's valuation
  and `ktoinj`, as `L'` is `KTo`'s inverse);
- type: `ktytr`;
- right side (remaining): the value of the right side in v1 as the minor
  premise applied to the fields and the induction hypotheses' values
  (own lemma `kxrv1`, modeled on `kmiorhs` but without `IHV`), at `V` with
  base `r'` and at `U` with base `RB ( CNV r' , F , a )` (`a` the
  converted prefix at the minor premise); that valuation is reached through
  the minor premise's telescope at `U` (`kxtrl` for the fields, `kxtseq` for
  the induction hypotheses, `kxtjoin`), so `kcuapp` evaluates the converted
  minor premise (`YT`) there; the induction hypotheses' terms (with no
  binders in v1: `KNy` is `(/)`, `kpl0`, `krc0`) by `kapptr` at their
  targets; the converted fields convert back by `KTo`.
Then: the restored `kmiotr` (copy of k44x's assembly with the new
per-valuation step), `kmiotrf` (tails), and `krstsem` to `T'`.

Right side done (k78d-k78f): `kxrv1` (the count of recursive fields is
`G`; `R` in `XRm` is the map of recursor names), `kawty`, `kysrb`,
`kyspos`, and `krhstr`: given the induction hypotheses' values `H` equal
at both sides, `( K ` FK )` the converted minor premise (k73a's `NCV`
with k74b's bound variables), the valuation `YS2` (the values `H` consed
onto `RB ( K , F , Q )`) reached through the minor premise's telescope at
`U`, and the field relation (`KTo` of an auxiliary field of `K` is `C`'s,
the other fields equal), the right side's value at `V` and `C` is its
value at `U` and `K`. Left for the per-valuation step: the induction
hypotheses' values (each induction hypothesis term is an `APPt` instance
once `KNy` is `(/)`: `kpl0`, `krc0`, then `kapptr` with `krecap` at the
target), the reachedness of `YS2` (`kxtrl`, `kxtseq` with `kawty` for the
induction hypotheses' typing, `kxtjoin`), the reachedness of the left
side's argument valuation at `V` (needs the original constructors' typing,
`kontyp`), and `HCT` for the left side (`kctval`, `kcnvval`, `kcvsag`).

Per-valuation step, decomposition (plan, 2026-12-06, after k79a). Names:
`r'` the rule valuation at `V` (reached through `T0` at `B0`), `cr'` =
`CNV ( r' )` (`krcnv`, instantiating its `R` (count of recursive fields)
by `G`; `XRm` uses `R` for the recursor names), `PF ( W )` = `( w e.
_om |-> ( W ` ( F +o w ) ) )` the motives and minor premises read off a
rule valuation, `ZVg ( W , m )` = `( PF ( W ) KCons m )` (k78g).
1. `kxtcons` (one more binder, from `kxtsnoc`); `kzvx`: `ZVg ( r' , m )`
   is reached through `RT_E`'s `NS` binders at `B0`, `V` when `m` lies in
   the former `E`'s value at `V` (`kxtsplit` for the prefix of `r'`,
   `kxtdm` from `T0`'s first `NFM` binders to `RT_E`'s, `kxtcons`).
2. Left side: `kapptr` at `R := ( R ` OJ )`, `K := F`, `M := MAJm`,
   `W := r'`, `W' := cr'`, `Y := ( CT_OJ ` ZVg ( r' , P ) )` with `P` the
   major premise's value at `V`; `HVR`: the restored recursor's value;
   `HRC`: `krecap` at `OJ` (needs `kzvx`, i.e. the original constructor's
   typing at `V`, `kontyp`); `HCT`: `kargag` with `Q` the major premise's
   value at `U` and `JCV ( P ) = Q` from `HC` and `ktoinj`.
3. Induction hypotheses (each recursive field `A +o r`, target `TG0`):
   `kiht0`, `kbdy0`, then `kapptr` at `R := ( R ` TG0 )`,
   `K := ( (/) +o F )` (rewrite to `F`), `M := M0` (the field's variable),
   `krecap` at `TG0` with `kzvx` (the field's typing at `V` from `r'`'s
   reachedness, `kxtfld`), `kargag` at `TG0` with `P`, `Q` the field's
   values in `r'`, `cr'` (`kcnvval` at the field: `FCV`; `( A +o e ) e. X
   <-> -. TG0 e. N` from krcnv's hypotheses).
4. Right side: `krhstr` with `H` the induction hypotheses' values at `V`,
   `HIU` from 3, `NCVH` from `kcnvval` at the minor premise position
   (`NCr`, `YT` by `fvmpt`), `FLD` from `kcnvval` at the fields and
   `ktoinj`, `REACH` from `kxtrl` (fields), `kxtseq` (induction
   hypotheses, typed at `U` by the auxiliary recursor's typing and
   `kawty`), `kxtjoin`.
5. Type: `ktytr`. Step 4c's `kmiov` at `U` on `cr'` (k44x's `kio`), then
   `KV1`, `KV2` at `V` by the transfers.

Done (k79a-k79e): `kiht0`, `kbdy0`, `kxtcons`, `kzvx`, `kctd2`, `kcnvd2`,
`klhstr` (pieces 2's transfer with `krecap`, `kargag`, `kapptr`, given
`ZVX`: the argument valuation is reached at `V`, and `JQ`: the major
premise converts by `JCV`), `kihtr` (piece 3 given `kiht0`'s, `kbdy0`'s and
`klhstr`'s hypotheses at the target `TG0` of the field `I`, with
`G := ( ( U ` ( R ` TG0 ) ) ` s )`, `L := ( L' ` TG0 )`).
Next: the per-valuation step's context. Former facts as one family
`A. t1 e. dom ( 1st ` D ) KRECTY_H [ E := t1 , G := ( ( U ` ( R ` t1 ) )
` s ) , L := ( L' ` t1 ) ]` with the restored values `( ( V ` ( R ` t1 ) )
` s ) = KCUR [ ... ]`; krcnv's hypotheses with `E := T0`; Step 4c's
`KIOTR_H` at `U` (for `kio`). Pieces: (i) the induction hypotheses' values
agree, for every `r e. G` (`kihtr` at `I := ( A +o r )`; `ZVX` by `kzvx`
with the field's typing at `V` from `kxtfld`; `JQ` from `kcnvval` at the
field and krcnv's `( A +o e ) e. X <-> -. TG e. N`); (ii) the left side
(`klhstr` at `OJ`; `ZVX` needs the original constructor's typing at `V`;
`JQ` from `HC` and `ktoinj`); (iii) the right side (`krhstr`, its `REACH`
from `kxtrl`, `kxtseq`, `kawty`, `kxtjoin`); (iv) the assembly with `kio`
at `cr'` and `ktytr`.

Done (k79f-k79j): `kfldtg`, `kfldv`, `kfldjq`, `km0v`, and `krihall`
(piece (i)): the induction hypotheses' values agree, from the former
family `FAM` (`A. t1 e. dom ( 1st ` D )` krecty's hypotheses at `t1` with
`G := ( ( U ` ( R ` t1 ) ) ` s )`, `L := ( L' ` t1 )`, the restored
value `( ( V ` ( R ` t1 ) ) ` s )`, no indices, `( R ` t1 ) e. _om`),
`DMAGF` (the rule telescope `E` and every recursor type agree on the first
`NFM` binder types), and per recursive field `( A +o e )`, `e e. G`: its
type in the lifted field telescope `LFJ` and in `E` is the constant
`<. 2o , <. ( B ` e ) , USp >. >.`, krcnv's `X`/`N` relation and inverse
conversion's typing, `( B ` e )` names the target `( KTg ` <. D , ( B ` e )
>. )`, which is a former of the block. Next: (ii) the left side.

Done (k79k): `krlhs` (piece (ii)), given `HMAJ` (the major premise's value
at `V` lies in the owner's value) and `HJQ` (its conversion by `JCV`);
both are facts about the original constructor's value (`kontyp`, `HC`).
Piece (iii), `krhstr`'s hypotheses, analysis: `krhstr`'s `E`, `Q`, `B`
are the minor premise's telescope `MNj ( J )`, the converted prefix
`a = CVSr ( w0 , ( NF +o J ) )` and the prefix `PFr ( w0 , ( NF +o J ) )`
(`kcnvval` at the minor premise's position gives `NCr`, i.e. `( Y' ` <. J ,
<. a , <. PFr , y >. >. >. )`, and `YT` by `fvmpt` gives k73a's `NCV`
with k74b's bound variables); needs `( H' ` J ) = ( F +o G )`,
`( X' ` J ) = X`. `REACH`: the fields by `kxtrl` (`A := BD ( T0 , NFM )`,
`C` the inserted constructor type, `K := NFM`, `L := ( NF +o J )`, `DME`
from the minor premise's shape); the induction hypotheses by `kxtseq`,
whose `HV` compares (a) the induction hypothesis' value at `U`: `kihty`
(planned): by `kappsp` at `U` and `kawty` with the auxiliary recursor's
typing, it lies in `( ( K ` ( F +o ( Mm +o KSb <. NF , suc TG0 >. ) ) ) "
{ ( K ` KS1 ) } )`, `K = CNV ( w0 )`; with (b) the minor premise's
induction hypothesis binder domain at `YS2 ( r )` (kpcj's `B1`):
`( ( a ` ( c +o ( P ` c ) ) ) " { ( a ` KSb <. c , suc ( W ` c ) >. ) } )`
at `c = F +o r`, which is `( ( Q ` ( P ` c ) ) " { ( K ` KSb <. F , suc ( W
` c ) >. ) } )` (`kyspos`, `krbsh`); so `( W ` c ) = A +o r` and
`( Q ` ( P ` c ) )` is the converted motive of `TG0`, the entry of `CNV (
w0 )` at `F +o ( Mm +o KSb <. NF , suc TG0 >. )` (the converted prefixes
agree on the motives: `kcvseq`'s entries).

Done (k79l-k79n): `kihty`, `kcvsent`, `kihtyall` (the induction
hypotheses' values at `U` on a valuation `K` reached through the rule's
binders lie in `( ( K ` ( F +o ( Mm +o KSb <. NF , suc TGK >. ) ) ) "
{ ( K ` KSb <. F , suc ( A +o r ) >. ) } )`). Next for `REACH`: the minor
premise's induction hypothesis domains (kpcj's `B1` at `c = F +o r`,
with `( W ` c ) = A +o r` and `( Q ` ( P ` c ) )` the converted motive:
`kcvsent` at `K := ( NF +o J )`, `O := ( J +o KSb <. NF , suc TGK >. )`
against `kcnvval` at `F +o ( Mm +o KSb <. NF , suc TGK >. )`), then
`kxtseq` and `kxtrl`, `kxtjoin`.

Done (k79o, k79p): `kreach` (`REACH` from `kxtrl`'s hypotheses for the
fields and, per induction hypothesis `r`, the minor premise's domain
`( ( a ` ( ( F +o r ) +o ( P ` r ) ) ) " { ( a ` KSb <. ( F +o r ) , suc
( A +o r ) >. ) } )` and the value's typing `( ( Q ` ( P ` r ) ) " { ( K `
KSb <. F , suc ( A +o r ) >. ) } )`), `kmoteq` (with kpcj's `PQ`,
`( P ` c ) = J +o KSb <. NF , suc ( Q ` c ) >.`, `( Q ` P ( r ) )` is the
motive in `kihtyall`'s typing). Next: `krrhs`, the right side at a rule
valuation (`krhstr` with `NCVH` from `kcnvval` at `FK` and `YT`, `FLD`
from `kcnvval` at the fields and `KTo` of the inverse conversion, `REACH`
from `kreach`, `kihtyall`, `kmoteq`, kpcj's `B1`, `PQ`), then the
assembly.

Done (k79q, k79r): `kncv` (`NCVH`; needs `Y' = YT`, `( H' ` J ) =
( F +o G )`, `( X' ` J ) = X`, the minor premise's telescope `( W ` J )`
an expression with `F +o G` Pi binders), `kfldkt` (`FLD`; the auxiliary
fields are recursive fields whose targets are auxiliary, krcnv's
`A. k e. X -. k e. A`). Next: `krrhs`, `krhstr` with these, `kreach`
(kxtrl's hypotheses, kpcj's `B1` and `PQ` at `c = F +o r` with
`( W' ` J ) ` c = A +o r` and `( Q' ` J ) ` c = TGK ( r )`), `kihtyall`,
`kmoteq`, `krihall`; then the per-valuation step.

Done (k79s): `krrhs` (piece (iii)): the right side's value at `V` on `w0`
is its value at `U` on `CNV ( w0 )`. Context: krcnv's hypotheses with
`R := G`, krihall's extras, kncv's extras, `CNV ( w0 )`'s reachedness at
`U`, the minor premise's `DME`, its description (`B1` and `WPQ` with
`( W' ` J )`, `( P' ` J )`, `( Q' ` J )` and the domain
`( ( F +o G ) \ F )`), and `TRA`, `TRR`, `IHK`, `XRm e. KEx`. Technique
note: `kreach`, `krhstr`, `kihtyall` and `kxtshr` carry distinct variable
conditions between their class variables and bound variables that occur in
`CNV ( w0 )`, `CVSr`, `PFr` and `IHT` (`u`, `v`, `q`, ...), so those terms
cannot be substituted directly; `krrhs` works under `k1 = CNV ( w0 )`,
`q1 = CVSr ( .. )`, `g1 = PFr ( .. )`, `h1 = HV` (set variables), rewrites
the facts about the terms into facts about the variables, and eliminates
the equations at the end by `expcom`, `vtocleg`, `ax-mp` with the terms'
sethood. The per-valuation step will need the same for `kio` at `CNV`.
Next: the per-valuation step (`krcnv`, `kio` at `U`, `krlhs`, `krrhs`,
`ktytr`).

Done (k79t, k79u): `kcnvmot` (`( CNV ( w0 ) ` KSb <. NLr , suc I >. ) =
MCV ( I , ( w0 ` KSb <. NLr , suc I >. ) )` for `I e. NF`; `ktytr`'s `HMO`
after `KSb <. NLr , suc OJ >. = FMm`), `krio` (the per-valuation step:
from `UALL`, the rule at `U` at every valuation reached through `E` at
`U`, and krrhs's context with `OJ e. dom ( 1st ` D )`, `CODm`, `MAJm`,
`HMAJ`, `HJQ`, the rule at `V` at `w0`: `KV1`, `KV2`). Next: the restored
`kmiotr` (k44x's assembly at `V` with `krio` as the per-valuation step;
`UALL` from k44x's `kio` at `U` for every `r'`; `E := T0`, `NLr = NL`
with `Pp = (/)`; the set-variable technique for `T0`, whose bound
variables clash with the lemmas' distinct variable conditions).

Done (k79v-k79x): `kmiogen` (k44x's `kmiotr` proof with `kio` replaced by
the hypothesis `PVALL`, the rule at every valuation in `XT0`, and
`XRm e. KEx` as a hypothesis; generic in the model), `kmiouall` (`PVALL`
at `U` from `kmiozc`, `kmalle`, `kmiov`), `krmiotr` (the restored rule at
`V` at `R0`: `kmiogen` at `V`, `PVALL` at `V` by `krio` at every rule
valuation, `UALL` from `PVALL` at `U` with `E = T0` and `NL = NLr` from
`Pp = (/)`; the major premise facts as `HMQ`, for every rule valuation),
`krmiotrf` (every tail, k45f's closedness). `V` is `TT` of the plan: `T'`
updated at the auxiliary names by their templates. Next: `krstsem`'s link
(the restored rule terms at `T'` are the auxiliary rule terms at `V`),
then F1 (`HMQ`: `kontyp` for `HMAJ`, `HC` and `ktoinj` for `HJQ`; the
model facts), F2, G.

Done (k79y, k80a-k80c): `krmiorst` (the restored rule's `KRst` terms at
`T'`, with `V = TT ( M' , T' )`; `krstsem` with a fresh level variable, as
its `TT` binds `s`), `kmajv` (the major premise's value is `KAw` of the
constructor's value on the fields), `kcjys` (krhstr's `( CJ ` YS2 ) = RB (
YS1 , F +o G , B )`), `khmq` (`HMAJ` and `HJQ` at one rule valuation from
the minor premise's `HC` at `YS2`, `HM1`/`HM2` at the owner, and `HJI`:
`( L' ` OJ )` inverts `KTo` on the owner's values at `U`, from `ktoinj` in
F1). Technique note: statements with `CNV ( w0 )` inside a binder `u`
(as in `RB ( CNV ( w0 ) , .. )`) cannot be produced by the congruence
engine (`mpteq12dv` needs `u` absent from the equation); keep such facts
in the set-variable form. Next: F1/F2/G (the model facts and
per-constructor facts from the nested declaration's data; the model `T'`;
the step).

### G, the nested step (plan, 2026-12-06 night)

Model. `U` Step 4c's model of `E_aux` (`kmindexarg`, canonical values on
the auxiliary block's names, `T` elsewhere). `T'`: `U` updated at the
original constructors' names by k70's values (`kontyp`'s curried `FCN`)
and at the recursors' names `( R ` t )` by the restored values (`KCUR` at
`TT`, a fixpoint-free definition: `KCUR` mentions `V` only through the
auxiliary recursors' values, which are `U`'s). `M'` the templates (the
auxiliary formers' and constructors' names to the old constants at the
occurrences' arguments); `V = TT ( M' , T' )`.

Entries of `E'` at `T'` (the analog of k48a's `kmindir`, `kmindcr`,
`kmindrr`, `kmindlr`, then `kmodagr`, `kmodx1`, `kmodx2`):
* original formers: Step 4c's typing at `U`, names agreement;
* original constructors: `kontyp` at `U`, names agreement, closedness for
  every tail;
* recursors: `krectyb` at `V`, `krstsem`, closedness;
* rules: `krmiorst`, for every `J` and level valuation; its hypotheses per
  `J` from the per-constructor data (`PCF`, `WPQ`, the counts `A`, `G`,
  the targets `B`, the auxiliary fields `X`, the minor premise's binder
  facts), per level valuation from the models (`FAM`, `HMT`, `HN`, `HJ`,
  `HJI`), `HMQ` by `khmqall`, the rule telescope's facts at `T0`
  (`kmtel`'s), `PVALL` at `U` by `kmiouall`.

Per-`J` data as maps over `dom ( 2nd ` ( 2nd ` D ) )`: `A' ` j`, `G' ` j`,
`B' ` j`, `X' ` j` (already `H'`, `F'`, `W'`, `P'`, `Q'`, `O'`, `K'` in
`PCF`); the nested context `NCTX` quantifies `krmiorst`'s per-`J` leaves
over `j` and its per-level leaves over `s`. Sources: F1 (model facts at
`U`, `V`, `T'`: `ktoin`, `konto`, `ktoinj`, `kontree`, `kmvrbtyp`), F2
(`kpcj` from `kmnrz` and `ADMM`'s semantic consequences), the
admissibility predicate of a nested declaration (`ADMN`: `ADMM` of the
auxiliary block, the restoration and occurrence checks, the v1
conditions), then the step `knstep`, `KEnvG`, consistency.

Done (k80f, k80g): `kaxu` (v1: an auxiliary former's value at `U` is the
set of its coherent trees, `REC0` at `Z = R0`), `kaxuall`, `khm1`, `khj`,
`khji` in `konto`'s context with `Z = R0` and `L'` the preimage map
`( t e. dom ( 1st ` D ) |-> ( y e. LW |-> ( iota_ x e. AX ( U , t ) KTo ( x )
= y ) ) )`: `KTo` maps `AX ( U , t )` into the template's value, every
template value in `LW` is `KTo` of its preimage (`konto`, `kmrx0`), the
preimage of `KTo ( h )` is `h` (`ktoinj`, `riota2`, `reu6i`).

### G in detail (plan, 2026-12-07)

The model, in two stages (the restored recursors' values read `V` only
through the binder domains of the recursor types, which mention no
recursor names, so `kcunm` moves them between the stages):
* `T1` = `U` updated at the original constructors' names by `kontyp`'s
  curried values; `V1 = TT ( M' , T1 )`;
* `T'` = `T1` updated at the recursor names `( R ` t )` by
  `( s e. D1 |-> KCUR )` with `V1` in `KCUR`'s model place;
  `V = TT ( M' , T' )`; `kcunm` gives `KCUR` at `V1` = at `V`.
`Y` = `dom ( 1st ` E ) u.` the original formers' names (where `U`, `T'`
and `V` agree). `Z` is `R0` throughout.

Pieces:
G1. Model objects: `T1`, `T'`, `V1`, `V` in `D3`; the agreements (`T'` =
    `U` off the new constructor and recursor names, `V` = `T'` off
    `dom M'`); `V` at an auxiliary former's name is the template's value
    (`kinmo`: the template mentions old names only), at an auxiliary
    constructor's name the constructor template's value.
G2. Rules: `krmiorsth`'s 89 leaves for every `J` and level valuation from
    the nested context `NCTX` (syntactic facts of `D` and the per-`J`
    witness maps, the model facts of G1 and F1).
G3. Recursors: `krectyb` at every former (its `FAM` part), `krstsem`.
G4. Original constructors: `kontyp`; original formers: Step 4c's typing.
G5. Old entries by agreement; `T' KMod E'` (as k48a's `kmindmodr`).
G6. Scoping of `E'`: names of `KRst` terms (a `krstex`-style induction:
    the templates mention old names, the auxiliary names disappear).
G7. `ADMN` (the nested declaration's data: the auxiliary block, recursor
    names, level counts, `N`, the constructor map `M`, per auxiliary former
    the recorded block, level list and argument, per constructor the
    witness maps; checks: `ADMM` of the auxiliary block, freshness of the
    auxiliary names, the occurrence and v1 conditions), `NCTX` from it with
    `kmindexarg`'s model, the step `knstep`.
G8. `REC` (for every recorded block `d`: its syntactic facts, names in
    `dom ( 1st ` e )`, `( t ` J_d ) = ( KVi ` <. d , t >. )`), `kviagr`
    (`KVi` depends only on the values at the block's names), `KEnvG` on
    pairs `<. e , b >.` (KEnvF's clauses with Step 4a and structure steps
    recording their block, plus the nested clause), closure, consistency,
    smoke test (a block nested through `Option`).

Done (k82b-k83e, 2026-12-07): `kgt` (both model updates stay in the model
class, with their values at the original constructors, the restored
recursors, and unchanged elsewhere), `kgv` (`V = TT ( M' , T' )`: agrees
with `U` on the old names and the original formers' names, an auxiliary
former's name takes its template's value at every level valuation).
`khmv`: `khm1`/`khj` with `V`'s values (`QTP`, `QM2`) in place of the
templates' values. `ksemsa`: krmall0's per-level leaves 15 (`HMT`), 30,
32 (`HJI` at the owner) and 38 (`PFH`) from `khmv`, `khji` and the rule
telescope's binder facts. `ktoin` and everything built on its context
now use `PJL0`, k42n's per-constructor block hypotheses without the minor
premises' typing `MJh` (the only hypothesis that mentioned the recursor's
values `H`, which `KTo` does not use; otherwise the nested step would have
to exhibit such values). `kontrees`: `kontree` with the tree named, the
body `FCx` of Step 4c's constructor value at the fields' valuation.
`kliftz`: lifting by zero is the identity. `khci`: HC's first part (at a
minor premise valuation `e` at `U`, the fields `FV ( e )` rebased onto
`R0` are a valuation of the constructor's fields, the constructor's value
applied to `FV ( e )` is `FCx` there, a value of the owner at `U`).

Next for HC: (ii) an auxiliary owner: `KTo` of the body is
`<. ( M ` J ) , ( CVG ( fJ , B ) KTu fJ ) >.` (`kontrees`), and the
restored model's value at the auxiliary constructor's name is its
template's value (the recorded constructor at the occurrence's levels
applied to its argument; needs the recorded block's constructor values in
the old model, `KVc`, the analogue of konto's `KVi` hypothesis), whose
application to the converted fields is `<. ( M ` J ) , ( FVC KTu fJ ) >.`;
`CVG ( fJ , B )` and `FVC` agree below `fJ` (`X` is the set of auxiliary
fields: the per-constructor `XNe` facts and `X` disjoint from the
non-recursive fields). (iii) an original owner: the restored value is
`VCJ` (`kgt`), whose application is `FCN` at the converted fields, the
auxiliary constructor's body at `GI` of them, and `GI` undoes `KTo` on the
auxiliary fields (`khji`). Then HN from PCF (`kpcf`, `krcvn2` as in
`krectyb`), FAM, 47, PVALL (`kmiouall`), the assembly of krmall0's
hypotheses over all level valuations and constructors.

Done (k84a-k84h, 2026-12-07): HC. `ktoin1s`/`kontrees2` (the tree's
conversion with `ZHYP`, the converted fields rebased onto the argument's
value, reached through the recorded constructor's fields), `kctv` (the
restored value at an auxiliary constructor's name, its template's value,
applied to the converted fields rebased that way is the recorded pair),
`kfvc` (krmall0's conversion `FVC` of a minor premise valuation agrees
with `CVG` of the rebased fields below `fJ`), `khcii` (HC (ii)). For (iii):
`kontgfa`/`kontgfn`/`kontgx` (`GG` converts a valuation of the auxiliary
constructor's fields into one of the declared type `X`'s fields, the
reverse of `kontcfa`/`kontcfn`), `kontgif`/`kontgi` (`GI` undoes `GG`, so
`WH` of the converted valuation is the valuation; bound variables renamed,
since the cong engine and `krbrb`'s `$d` refuse a term with a binder of
the same name nested inside), `kgvc` (`V` at an original constructor's name
is `VCJ`), `kfcnfd`, `khciii`, `khc` (HC for one constructor, with the
hypotheses particular to each kind of owner assumed under the owner's
kind). Pitfall: `CVG`, `CVI` and `WH` use `trep` on the token `G`, so
their argument must not contain `G` (the minor premise's `HH = fJ +o G`
does): build with `tinst ( CVG ( fJ , "Q" ) , { "Q" : term } )`.
Remaining SEMS leaves: 16 HN, 36 FAM, 47, 74 PVALL.

Done (k85a-k85g, 2026-12-07): `khnp` (leaf 16), `kgt2`/`kttag` (the two
model stages agree off the recursors' names), `kmrtnm` (the recursor
type's names), `krvr` (`V` at a recursor's name is `KCUR` at `V`), `kfam`
(leaf 36), `ksemj` (all ten per-level leaves for one constructor at one
level valuation), `ksemall` (krmall0's `SEMSALL`, with `L' = ( L" ` s )`).
Naming of the final context (`knames.py`): krmall0's names (`M0`); konto's
recorded blocks, level lists, arguments and Step 4c's old names are `W"`,
`V"`, `R"`, `Y"`; konto's restored model `V0` is `V`; the minor premise
map `W1` is `( KMmn ` D )`; kpcf's `A'`, `B'`, `R'` are krmall0's `A"`,
`B"`, `G"`. Three things to keep in mind for the rest of the assembly:
(1) a lemma's `$d` between a class variable and `s` forbids instantiating
that class variable with a term in `s` (khci/khciii evaluated their
`s`-bound values at `S` with `fvmpt`; their bound variables are now `s1`);
(2) introducing `A. s` needs a context without `s` even bound, so the
final context spells the level-dependent facts as `A. s0 e. D1 ...` and
the values with bound level variables renamed (`TT` with `w1`, `s1`);
(3) the cong engine refuses to substitute a term containing a variable that
is bound around the occurrence (nested binders of the same name), and
`kalpha` renames only binders with no other binder on the path.
Next: krmall0's other hypotheses (the 22 Step 4c block facts, the 10
global facts, `PJWALL`), krmall0 at every level valuation, then the model
of the nested step satisfies the restored iota rules.
`kniota` (k85h): the restored iota rules of every constructor at every
level valuation, from an `s`-free context of about 200 facts (krmall0's
Step 4c block facts, global facts, `PJWALL`, and `ksemall`'s hypotheses).
Next: the restored recursors' typing (`krectyb` at every former with
`kfam`), the original constructors' typing (`kontyp`), the formers' typing,
the old entries, `T' KMod E'`; then the context's discharge from `ADMN`.

Done (k86a-k86c, 2026-12-07): the entries of `E'` and `T' KMod E'`.
`EXTN` (k86c) is `E` with the original formers (`e e. N`, their types in
`D`, level count `L`), the original constructors (`ORC`, declared types
`( C" ` j )`), the restored recursor of every former (type
`( ( KRst ` ( D KMrt e ) ) ` <. (/) , M' >. )`, level count `K"`) and the
restored iota rule of every constructor (its three terms restored the same
way). `knrent` (recursors: `knrty` = krecty at each former with `kfam`'s
facts, `kvrr`, `krstss` = krstsem at the level valuation `s` itself, since
krstsem has `$d S s`), `kncent` (original constructors: `kontyp` at `U` with
`S := s`, `kinmo`, closedness), `knfent` (original formers, from their
entries at `U`), `knx1`, `knx2` (from `kniota`, `ralcom`), `knmod`
(`kmodagr`, `kmodx1`, `kmodx2`; `T'` agrees with `T` on `dom ( 1st ` E )`
through `U`, `kagyn`). `kquant.py`: quantifying a lemma's context over the
level valuations and a set of constructors (k85g's loop made generic).
The union of the contexts is 241 facts (the leaves of `KNMOD_H`,
`KIOTA_H`, `KNRENT_H`, `KNCENT_H`, `KNFENT_H`, `KAGYN_H`): about
145 syntactic (in `D`, `N`, `M`, `C`, `C"`, `M'`, `W"`, `V"`, `R"`, the
per-constructor maps), 82 of the rest literally Step 4c's facts at `U`
(k48a's `ALL`, with `S` at a level valuation or `SGN`, `J` at a
constructor), the others the definitions of `T1`, `T'`, `V`, `L"`, `Z`, the
recorded blocks' facts (`REC`), the arguments' typing, and facts derived
from these.

G7 plan (2026-12-07): (1) `kmindexrh`: Step 4c's model with all its facts
exported (k48b's `gen_kmindexr` with `PERJ`, `PERE`, `SEMSR` at `U` in the
conclusion); (2) `Z := R0`, `Y" := dom ( 1st ` E )`, and `T1`, `T'`, `V`,
`L"` given by their definitions through existential elimination (setvars
for them, `T' KMod EXTN` then `E. l l KMod EXTN`); (3) the syntactic facts
as the nested declaration's admissibility conditions where Step 4c's
admissibility does not already give them; (4) the semantic facts from
(1), `REC` and the arguments' typing (the judgment's soundness at `U`).

G7 status (2026-12-07): `kmindexrh` (k87a); the final context's 239
members (after `kfam` stopped listing krecty's `HMT`, `HN`) are: 34 Step
4c admissibility facts (`kn4c.recipe` "CTX"), 82 Step 4c facts at `U`
(k87b: `kn4g*` split `PERJ`/`PERE`/`SEMSR` into one statement per fact,
`kn4j`/`kn4e`/`kn4e13`/`kn4e14`/`kn4al` instantiate them), the rest from
"needed facts" (k87c, `kplan.py`): 174 needed facts, 140 syntactic (to be
the nested declaration's conditions or derived from `ADMM`) and 34 semantic.
Done among the semantic ones (k87d `kn4u`): `T e. D3`, the agreement of `T`
and `U`, the original formers' and the recursors' entries at `U` (from
`U KMod EXTM`, its bound `j` renamed since `kmodbr` has `$d E j`), `R0` in the
constructors' parameters' valuations. Left: the model construction (`T1`,
`T'`, `V`, `L"` and kgt/kgv/kgvc facts, their values in `LW`), `HR0` at
`KMut` (two forms; at `SGN ( s0 )` from Step 4c's `HSEMx` at `U`, at `s0`
needs `kmhr0`), the recorded blocks (`REC`: `U` at a recorded block's former
and constructor names), the arguments' typing (four forms), and `PCF`'s
semantic parts (`A1`, `A2`, `B1`, `IHR`, `CD` from `kpcj`, `HC` from `khc`).
Pitfall: the planner's needs use canonical bound variables (`s0`, `j1`,
`t1`, ...); a fact stated with others is converted by `knpren*`.

Done (k87d-k87k, 2026-12-07): G7, the nested step `knstep`.
Semantic needs: `kn4u` (k87d); `kndef` (k87f: the four definitions,
`kgt`/`kgt2`/`kgv`/`kgvc`/`kgvk`, with `kt1d` for `T1 e. D3` alone, since
`kvrt` needs it before `kgt`); `knhmr`, `knhc`, `knpcf` (k87g, the minor
premises' facts through `kpcjn`/`kpcfn`, versions of `kpcj`/`kpcf` without
the constructor fact `HC`, because `khc` needs `A2`, one of their
conclusions); `kvinm`/`kfsnm` (k87h: `KVi` depends only on the constants of
the declaration's types) and `knrec` (the recorded blocks' formers and
constructors at `U` from their values at `T`, which the environment's
invariant must give); `knarg` (k87i: the arguments' typing from a
derivable judgment at `U KMod E`) and `knhr0` (`kmhr0` at every level
valuation and at `SGN` of one).  `knfin` (k87j) applies everything in an
order computed from the lemmas' hypotheses (each lemma once all its
semantic hypotheses are conclusions of earlier ones), in deduction form
with antecedent `( ( ph /\ ps ) /\ ch )`: conditions, Step 4c's model's
facts, the definitions.  `knbody`/`knstep` (k87k): the definitions are
eliminated in the order `L"`, `T1`, `T'`, `V` (each may mention the earlier
ones), Step 4c's model by `rexlimdva`.  `knstep`'s hypotheses (about 230,
`( ph -> A )`) are the nested declaration's conditions: Step 4c's
admissibility of the auxiliary block (`KMADM`), the syntactic facts of the
auxiliary block and of the nested data (per-constructor maps, templates
` M' `, recorded blocks ` W" ` with levels ` V" ` and arguments ` R" `), the
definitions of the per-constructor maps (`H'`, `F'`, `K'`, `O'`), the
arguments' typing judgments, and `REC`: for every recorded block, its
syntactic facts, its names in `dom ( 1st ` E )`, and `T`'s values at its
former and constructors (`KVi`, `KVc`).

Next: G6 (`EXTN e. KScp`), then G8 (the environment invariant with `REC`,
the nested clause of the environment relation, consistency, smoke test).

Done (k87m-k88e, 2026-12-07): G6 and most of G8.  `kndscp` (`EXTN e. KScp`
through `kscpext` with the names `YN`: the old names, the original formers'
and constructors' names and the recursors' names; `krstnm` for the restored
terms), `kndcl` (closed entries, `krstcl`, `kclext`), `kndev` (`EXTN` is an
environment; the recursors' level count `K"` must be a natural number).
`knfin`/`knbody`/`knstep` now also conclude that the new model agrees with
the old one on `dom ( 1st ` E )`.  The record: `REC ( Y , B , T )` (k88a),
every recorded block (Step 4a's form) with a set of names it mentions among
`Y`, its names declared, and canonical values at `T`; `krecag` (kept by an
agreeing model), `krecun`, `krec4a` (Step 4a records its block).  The
invariant `YG` (k88c): pairs `<. e , b >.` with `e` in KEnvF's invariant,
`b C_ KBLK` (blocks as sets of a fixed shape, so `YG` is a set) and a model
of `e` keeping the record.  Steps on `YG` in deduction form (`( ph -> A )`):
`knenvestep` (nested, conditions `ADMNG`: the T-dependent conditions of
`knstep` replaced by "the recorded block of every auxiliary former is in the
record"), `kyg4a`, `kyg4ar`, `kyg4b`, `kygm`, `kygs`, `kygdef`, `kygbase`.
Pitfall: in a deduction-form lemma every variable it generalizes or
eliminates gets `$d v ph`, so the use site's antecedent must avoid it; the
lemmas use `g1`, `h1`, `u0`, absent from every environment, record and
condition.
Next: `KEnvG` (the environment relation on pairs: KEnvF with the empty record,
then the eight steps), `kenvgss`, `kenvgind`, `kenvgcons`, `kenvfg`,
closure lemmas; smoke test.

Done (k88f, k89a, 2026-12-07): `KEnvG` with its closure and consistency
(`kenvgcons`), and two corrections found while planning the smoke test.
(1) The nested clause asked for templates mentioning old names only and
for the occurrence's argument to be typed in `E`. Every real nested
occurrence has an argument that mentions a former of the block (the
kernel treats `Option A` with `A` free of the block as an ordinary field),
so no real nested block could pass. Now the templates may mention the old
names and the original formers' names (`YNEW`, where `T'` and Step 4c's
model `U` agree: `kagyn`, moved to k82c with `kynpw`), and the argument is
typed in Step 4c's extension `EXTM` (where the original formers are
declared), whose model `U` gives its value directly (`knarg`, without
`kmodagr`). An aux constructor's field of an original former's type (the
`T` in `Option.some : T -> OptT`) converts by the identity, which is right
because the original formers keep Step 4c's values.
(2) knstep used one class variable `M` for Step 4c's level count of the
auxiliary recursors (`M e. _om`, `EXTM`) and for konto's constructor map
(`( M ` j )`). For a natural number `M`, `( M ` j ) = (/)` (no ordered
pairs inside), so with `MINJ`/`MSURJ` only containers with one constructor
could pass. Step 4c's level count is now `M"` in knfin/knstep (`kn4u`,
`knarg`, `kmindexrh` instantiated at `M"`), a separate clause variable
(`m0`) in `KEnvG`.
Smoke test, part 1 (k89a): Lean's `Option` at the prelude: `kadmopt` (the
4a admissibility, the first with a universe parameter and a parameter: the
evaluator now types bound variables in a context with `kdrlk0`/`kdrlks`/
`kdrbvar` and evaluates `KSp`, `KAg`, `KTl`, `KTy`, `KInst`, `KBa` and the
identity level list at a level list), `kenvgopt` (in `KEnvG` with Option's
block recorded), `kconsopt`.
Part 2 (k89b): `inductive T | node : Option T -> T` at k89a's
environment. Data: formers T (20) and the auxiliary copy of `Option T`
(22); constructors T.node (21), the copies of none (23) and some (24);
recursors 25, 26; `L = (/)`, `M" = K" = 1o`, `N = { (/) }`; constructor map
1 -> 0, 2 -> 1; `W"` Option's block, `V"` the level list 0, `R"` the
constant T; templates `Option.{0} T`, `@Option.none.{0} T`,
`@Option.some.{0} T` (evaluator normal forms); `C"` of T.node
`Option.{0} T -> T`; per-constructor maps (fields 1, 0, 1; no
non-recursive fields; recursive targets 22 for node, 20 for some;
auxiliary-target positions `{ 0 }` for node). `kadmnesth` proves the 224
leaves of `ADMNG` under the hypothesis `D = DN` (the block stays a class
variable in the statements; with `D` written out the proof source was
520 MB, mostly copies of `DN` inside the recursor-type template, now 71
MB and 1.4 MB of compressed proofs). The evaluator (k89a's, as `AdN2`)
learned `KMrt` (k39b's template at `D` as written, valued through the
hypothesis), `seqom` iteration, `KMtl`, `KMmn`, Pi counts, quantifiers
over finite sets, `{ x e. A | ph }` and differences, constants in unions
of ranges and singletons, and alpha-renamed maps (`cbvmptv`). Leaf 197
quantifies over a lift amount `r e. _om` (the IH types of the recursive
fields at every lift) and 12 leaves over a level valuation
`s0 e. ( _om ^m _om )`: `kadmnestr` and `kadmnestv` prove them at a class
variable `Z` with hypothesis `Z e. _om` (resp. a valuation: `kusucl`,
`kevsv`), using `kliftcp` for lifts of constants by `Z` and `kexbv` with
`nnacl` for indices that mention `Z`; `kadmnesth` gets the quantified
leaves by `elimel`, `dedth`, `rgen` and `ralcom`. `kenvgnesth` applies
`kenvgaddn` (k89a's environment rewritten with explicit entries:
`rnmptpr`, `cbvmptv` for the rules' map binding `a'`, as `kenvgaddn` has
`$d E j`); `kenvgnest` instantiates the hypothesis by `eqid`;
`kconsnest`: no closed term has type `forall p : Prop , p` there.
Pitfall: `kenvgaddn` has `$d` between its class variables and most
setvars (`$d E j`, `$d D y`, ...), so the data use bound variables outside
that list (b, h, a', i, y, z).

## v2: containers with recursive fields (plan, 2026-12-07)

v1 (k60-k89) admits nested occurrences through recorded Step 4a blocks:
`Option`, `Prod`, structures. Init's one nested block, `Lean.Syntax`,
nests through `Array` (a structure whose field is a `List`) and `List`
(Step 4b, recursive). v2 lets the recorded block of an auxiliary former
be a Step 4b block. What changes is the value function of the container's
constructors (DESIGN4d's `cv_J`): for Step 4b it is the W-tree
`( <. o , t' >. LWm g )` (`t'` the fields with the recursive positions
cleared, `g` the children at the branches of the recursive fields), the
former's value at the parameters is the set of coherent trees ( `KVib` ),
and the constructor's value is `KVcb`.

Pieces:

* A. Records of Step 4b blocks. A new class `KEnvH` beside `KEnvG`, whose
  record holds tagged blocks (`<. (/) , D >.` for Step 4a, `<. 1o , D >.`
  for Step 4b), with `KEnvG`'s pairs mapped in; the invariant asks the
  model to give a Step 4b block's former and constructors `KVib`, `KVcb`.
  Needs: `KVib` depends only on the values at the names the block's types
  mention (`kvibnm`, as `kvinm`; `kvcbnm` exists), the record kept by
  agreeing models (`krecag` for both tags), the recording step for Step 4b
  (`kindexarg` gives the canonical values), and a smoke test (Lean's `List`
  recorded at the prelude, as k89a for `Option`).
* B. P2 and P3 for Step 4b: every coherent tree of the former at its
  parameters is a constructor's W-tree at a valuation reached through the
  constructor's fields (with the children coherent at the recursive
  fields' codomains), and `LWm` is injective on labels and children.
* C. `KTo` for a Step 4b container: a tree of an auxiliary constructor `J`
  copying `o` goes to `( <. o , t'' >. LWm g'' )`, `t''` the label with the
  container's recursive positions cleared and the auxiliary-typed
  non-recursive fields converted, `g''` the conversions of the auxiliary
  children at the container's recursive positions. `KTo` into, injective
  and onto (as k65-k69, with W-tree induction `kcoind` for the container
  side), the constructors' values and typing (k70), the restored
  recursors (k71-k79: the conversion of motives and minor premises is
  unchanged; the major premise's conversion is the new `KTo`).
* D. The nested step in `KEnvH`, consistency, and the smoke test
  `Lean.Syntax` (its auxiliary block, the occurrences `Array Syntax` and
  `List Syntax`, both containers recorded).

The v1 restrictions that `Lean.Syntax` meets already: no parameters, the
fields that mention a block former come last, no indices. Order: A, then
B, then C and D.

Progress (2026-12-08): piece A without its smoke test is in k91a-k91e.
The record of a Step 4b block does not need `KVib` to depend only on
the names the block's types mention (no `kvibnm`): it asks for a witness
`s0`, constant values that agree with the model on the names the
constructors' types mention outside the former's name, with the former's
value `KVib` at `s0` and the constructors' values `KVcb` at `s0` and the
model. A model that agrees with the given one on the declared names keeps
the witness (`kvcbnm` moves the constructors' values from the old model to
the new one), and the recording step takes the old model as the witness
(`kindexarg`). `KEnvH` holds triples `<. <. e , b >. , q >.` with the
Step 4a record `b` and the Step 4b record `q`; its nested step is still
v1's (auxiliary formers' blocks in `b`); piece D adds the clause for Step
4b containers.

### Piece C, concretely (plan, 2026-12-08)

The conversion for a Step 4b container needs no new data in the record.
`KTo2` takes one more argument, the set `K` of auxiliary formers whose
recorded block is a Step 4b block, and its step at a label of an
auxiliary constructor `J` of a former `e e. K` copying the recorded
constructor `o = ( M ` J )` is

    ( <. o , ( ZL' KTu fJ ) >. LWm LamL y e. ( ( KRp ` <. d_e , o >. ) X. { (/) } ) ( g ` y ) )

with `ZL'` k42d's field valuation where a recursive field whose target is
`e` itself (the container's own recursion) has the value `(/)`; every
other field is converted as in v1 (an auxiliary target through `g`, an
original one through `f`). In v1's restriction (the auxiliary block's
recursive fields have no binders) both blocks branch only at
`<. k , (/) >.`, so the children are `g` restricted to the container's
recursive positions; `KBr` (which reads the witness model) appears only in
the proofs, where `KBr " { label }` is shown to be
`( KRp ` <. d_e , o >. ) X. { (/) }`. For `e` outside `K` the step is v1's.

Into: the converted tree of a former `e e. K` lies in `KVib`'s value at
the record's witness `s0`, i.e. in the coherent trees `KCo` at the
parameters `[[ Ds_e ]]` (no indices, sort never zero): `kcocl` with the
label in `KLb` (the converted fields lie in the container's field types
at `KUt ( d_e , s0 )`: the record's agreement of `s0` with the model on
the names the constructors' types mention outside the former, `kvcbnm`'s
shape facts) and the children in `KCo` (induction hypothesis). Injective:
`lwmroot2` and `lwmfun` give equal labels and children, then v1's
per-field argument. Onto: induction over the container's coherent trees
(`kcoind`) instead of v1's rank induction (`kcoinv` gives the children).
The original constructors' values and typing (k70) and the restored
recursors (k71-k79) use the conversion through its bijection facts and
its value at a tree; they are regenerated for `KTo2` with the value
equation split by `e e. K`.

The work is written as new parts (k92 on) beside v1's k62-k88, so that
v1 keeps building while v2 grows; `KTo2` at `K = (/)` is v1's step, and
once v2's nested clause is in `KEnvH`, v1's clause becomes its case
`K = (/)`.

Refinement (2026-12-08, after k92a-k92d): `KTw` is defined (k92a; its
children are read by images, `( g " { y } )`, as layer 1's W recursion
passes them), with `ktwv`, `ktwlw`, `ktweq` (k92b), the fields' valuation
with an abstract conversion `Q` of the children (`kfldcw`, `kzlcw`, k92c:
the family `GW` sends a field whose target is the constructor's own former
to `(/)`), and `kbrz` (k92d: a Step 4b label whose recursive fields have no
binders branches exactly at `<. k , (/) >.` for its recursive positions).

Into, for a former with a Step 4b container, goes through the model's
typing rather than through the coherent trees: the nested step's model `U`
types the container's constructor `c_O` (it is a model of the old
environment, which declared `c_O`), and the record gives
`( U ` c_O ) = ( KVcb ` <. E , <. O , <. s0 , U >. >. >. )`, so the
constructor's body `FCb ( E , O , S , s0 )` at a valuation `z` reached
through `C_O`'s binders at `U` lies in the value of `C_O`'s result type,
which is the container's former applied to the parameters. `KTw` of the
tree is that body at `z_c = CV ( fJ , ZN )` under the family `GQ` that
converts every auxiliary child by `Q` (v1's `GG`): the label is
`LAB ( E , O , z_c )`, because `ZR` blanks exactly the container's
recursive positions, where `GW` has `(/)`, and agrees with `CV` under `GW`
elsewhere; the branches are `kbrz`'s; the children `CHV` at a branch
`<. k , (/) >.` read `z_c` at field `k`, the converted child. That
`z_c` is reached through `C_O`'s binders is v1's argument (`kxtcnvr` with
the per-field facts, `Q` in place of `KTo`). The record's witness `s0`
enters only through `FCb`'s labels and branches, so into needs no facts
about `KUt ( E , s0 )`; onto does (a coherent tree's label is reached
through `O`'s fields at `KUt ( E , s0 )`, `klbel`), where the record's
agreement of `s0` with `U` on the names `O`'s fields mention outside the
former moves the non-recursive fields to `U`.

Needed in the v2 nested data, per auxiliary constructor `J` of a former
with a Step 4b container: its recursive fields whose target is its own
former are exactly the container's recursive positions of `M ` J`
(`SELF ( D , J ) = ( KRp ` <. W" ` e , M ` J >. )`), and the container's
recursive fields have no binders (v1).

Progress (2026-12-08, k92e-k92k, dev-built on lean.mm, not registered):
`kf42cw` (k92e); `kqinfn`, `kqinfa` (k92f: v1's per-field into facts with
the abstract conversion `Q`, family `GQ`); `kstspsb`, `kcyz`, `kstcob`
(k92g: a Step 4b former without indices applied to its parameters, at a
valuation reached at the witness, is the coherent trees there when its
sort is not zero); `kzrw` (k92h: blanking the container's recursive
positions in the `GQ`-converted valuation gives the `GW`-converted one,
when `SELF ( D , J ) = KRp ( E , O )`); `klbin` (k92i: a valuation reached
through a constructor's fields at `KUt` gives a label); `krx0`, `kcx0`,
`ktwin1b` (k92j: into at a tree of a former with a Step 4b container);
`kcvwq`, `ktwin1a` (k92k: into at a tree of a former without one, v1's
case, `SELF = (/)`).

Into for a Step 4b container went through the coherent trees after all
(`kcocl`), not through the model's typing: the typing route needs the
environment's entries of the container's constructors and the
constructors' parameter binders, neither of which is in the record, while
the coherent-tree route needs only the record's `KVib` value and two
semantic facts at the parameter valuation, k24f's `SNR` and `SRC` (the
non-recursive field domains agree at `U` and at the blanking at `KUt`; the
recursive ones contain `(/)` at `KUt`), which `ktwin1b` takes as
hypotheses. Onto needs `SNR` as well (a label's valuation at `KUt` moved to
`U`). Both are to be discharged in the nested step from syntactic facts
added to the record at the Step 4b step: k34d's `ksnr` needs the names of
the non-recursive domains (CB4 and `KRp`'s definition give them) and the
lift facts `R1AJ` (in `KADM_L`, to be recorded); `SRC` with recursive
fields without binders and no indices reduces to `KUt`'s value of the
former at the parameters (1o), from the shape of the recursive fields'
domains (to be recorded or required by the nested step). `ktwin1b` also
takes the parameters reached at the witness, `QQ e. KXt ( A_E ) ( P_E ) ( L
, R0 , W )`, which needs the former type's names in the record.

Injectivity (k92m, k92n): `ktwinj1` is k67b's `ktoinj1` with `GW` and one
more hypothesis, the children at the fields targeting the own former agree;
`ktwinj` splits on the former being in `K`: two images that are trees have
equal roots (`lwmroot2`, `opth`: the same recorded constructor, by `MINJ`
the same constructor, and the same `GW`-converted fields) and equal
children (`lwmfun`: the images under `Q` of the children at the own-former
fields agree, so the children do by the induction hypothesis); two images
that are pairs are v1's case with `kcvwq`.

Onto for a former `x e. K` (plan): by v1's rank induction (`tfis2`); a value
`y` of `x`'s template at `Z` is a coherent tree of the container at the
parameter valuation (`kstcob`), so `y = ( a LWm F )` with `a` a label and
coherent children (`lwtinv`, `kcoinv`); `klbel`/`kvqxt` give `a`'s
constructor `O'` and valuation `v` at `KUt` (blanked at `O'`'s recursive
positions); `MSURJ` an auxiliary constructor `J` of `x` with `M ` J = O'`.
`J`'s fields valuation `W` at `U` comes from a variant of `kxtcnvr` whose
per-field hypothesis also gets the converted earlier fields reached at `U`
(needed for `SNR`): at a field targeting `x` the preimage of the child at
`<. k , (/) >.` (rank below `y`: `X LWm F = { <. (/) , X >. } u. ( { 1o } X. F )`),
at another auxiliary field the preimage of `v`'s value (in the target's
template by `SNR` and `C2`), elsewhere `v`'s value (in `J`'s domain by
`SNR` and `C1`). Step 4c's constructor tree at `W` (`kontree`) is a
coherent tree of `x`, and `ktwin1b` writes its image as a tree whose label
is `a` (field by field: `(/)` at the recursive positions on both sides,
elsewhere `GW` undoes the preimages) and whose children are `F`'s (`kbrz`).

Onto (k92o, k93a-k93l, 2026-12-08). The plan above needed two changes.
First, a W-tree's child need not have smaller rank than the tree: the
child `F " { b }` is not a member of `( a LWm F )`, only its elements are
(members of members of the tree), so a tree whose child has a limit rank
has that rank too (`krkch` gives at most; `krklab`: the label is
smaller). v1's rank induction (`tfis2`) stays the outer induction, and for
a former in `K` the step (`konto2w`) runs an induction over the
container's coherent trees (`kcoind`) for the class of trees of rank at
most the value's that have a preimage: at a tree, the children are in the
class (rank at most the tree's), the label's values have smaller rank than
the tree (outer hypothesis, `konihw`). Second, the per-field hypothesis of
k69b (an induction hypothesis on ranks) is replaced by the preimages
themselves at each recursive field of the auxiliary constructor (`PRQ`,
k93b), which the step supplies by rank (v1's case and the label's values)
or by the inner induction (the children).

The tree's fields valuation at `U` comes from the label's valuation `v`
at `KUt` (`kvqxt`) by `kzrxtr`, the reverse of `kzrxt`: fill the recursive
positions with the children (their domains at `U` are the own former's
template value, `kfldkic`, which is the container's coherent trees,
`kstcob`); the non-recursive values move from `KUt` to `U` by `SNR` at the
filled prefix (reached at `U` by the induction), and blanking gives `v`
back because `v` is `(/)` at the recursive positions: the recursive
domains at `KUt` lie in `1o` (`SR1`, a third semantic hypothesis beside
`SNR` and `SRC`, true because `KUt` gives the former the iterated lambda
into `1o`). Then v1's argument (`kontow`: `kxtcnvr` reversed with `GI`
taking `KTw`'s preimages, `GQ` taking them back) gives the auxiliary
constructor's valuation, and Step 4c's constructor tree at it converts to
the tree (`kontreeb`; `kontreea` for a former without a container).
In `kontob2` the container's witness is a variable of its own (`H`),
since the block-level hypotheses use `W` for the record map.

k70-k83 for `KTw` (k94-k98, 2026-12-08). v1's generators k70b-k83b are
copied by a converter that replaces `KTo` by `KTw`, renames each theorem
whose statement mentions `KTo` (a `w` appended), maps the imports to the
copies, and renames the statement variable `K` where `KTw`'s argument `K`
(the formers with a Step 4b container) would clash (to `K1`, or `C` for
k73b's constructor constant); theorems whose statements do not mention
`KTo` are not copied. The model facts F1 (k80g) come from `ktwin`,
`ktwinj`, `kontw` in `kontw`'s context. The constructor fact `HC` at an
auxiliary owner splits on the owner being in `K`. Without a container it
is v1's argument (`kontreesa`, `kctvw` with the family `GQ`). With one,
the restored value at the auxiliary constructor's name is the template's
value, the record's `KVcb` of the recorded constructor at the witness
applied to the parameters; at the converted fields rebased onto the
parameters it is the body `FCb`, the W-tree whose label is the blanked
converted fields (`kzrw`: the `GW`-converted fields), whose branches are
`( SELF X. { (/) } )` (`kbrz`, the label lying in the labels at the
witness, exported by `ktwin1bs`) and whose child at a branch, a recursive
field without binders, is the converted field's value, the image under `Q`
of the fields' value (`kchv0`, `kctvbt`); this is `KTw`'s value at the
tree (`kontreesb`). `kfvcw` relates the restored rules' conversion of the
minor premise's fields (by `KTw`) to `GQ`'s through the hypothesis
`QDEF : Q = ( j' e. _V |-> KTw ( j' ) )`, which the nested step meets by
taking `Q` to be that map (`QTW`, `QLW` then hold).

### Piece D and the rest of C (plan, 2026-12-08 evening)

Done after k98g: the constructor fact at an original owner (k98h-k98j:
`kontgfaw`, `kontgfnw`, `kontgxw`, `kontgifw`, `kontgiw`, `kgvcw`,
`kfcnfdw`, `khciiiw`; k84e-k84g with k93b's preimage family `GI`, k92f's
`GQ` and `QTW`), and `khcw` (k98k), the whole fact `HC` with the owner's
three cases (original; auxiliary without, with a Step 4b container).

Remaining for C, the final assembly k85-k87 for `KTw`. Its lemmas are
mechanical copies except for the names of the final context (`knames`):
`KTWIN_H` brings `K` (the formers with a Step 4b container, also `KTw`'s
argument), `Q` (met by `QDEF`), `B` (the witness map, whose name clashes
with krmall0's `B` and is renamed like v1's `W`, `V`, `R`, `Y`) and `C`
(the templates, as in v1). The per-former facts for a former in `K`
(k92l's `NLB`) become hypotheses of the final step.

Piece D: the nested step in `KEnvH` with Step 4b containers.

* The record gives, for an auxiliary former whose occurrence's block is
  recorded as a Step 4b block, the witness `s0` with the former's value
  `KVib` at `s0` and the constructors' values `KVcb` at `s0` and the model
  (`krec4b`, k91), which are the `UKVB`-style facts of `kctvb` and `NLB`'s
  second leaf.
* `SNR` (the non-recursive fields' domains at `U` and at `KUt` agree at a
  valuation and its blanking), `SRC` (the recursive domains at `KUt`
  contain `(/)`) and `SR1` (they lie in `1o`) from syntactic facts of the
  recorded block: `SNR` by `ksnr` (k34d) from the names the non-recursive
  domains mention (none of the block's own former) and the witness's
  agreement with the model on those names; `SRC` and `SR1` from `KUt`'s
  value at the former (the iterated lambda into `1o`) and the shape of the
  recursive fields' domains (the former applied to the parameters, no
  binders, no indices).
* The nested data per auxiliary constructor `J` of a former in `K`:
  `SELF ( D , J ) = KRp ( E , M ` J )`, no binders in the recursive fields,
  the parameters reached at the witness (the occurrence's argument's value
  lies in the container's parameter type at `s0`), sort not zero.
* `KEnvH`'s nested clause for blocks whose auxiliary formers' blocks are
  recorded in either part of the record, its closure and consistency, and
  the smoke test `Lean.Syntax` (with `List` recorded as a Step 4b block and
  `Array` as a structure over it).

### The final assembly for `KTw` (2026-12-08, late)

Done: k98h-k98k (`HC` at an original owner, `khcw`), k99a-k99i (k85-k86's
theorems that mention `KTo`, for `KTw`), k100a-k100e (k87c-k87g over v2's
final context, `kqmapw`).

* `Q` cannot stay a variable of the final context: the lemmas of an
  original constructor use `KTw` at the level valuation `s`, those of the
  auxiliary constructors at its block's levels `SGN ( s )`, and the final
  context quantifies over `s`. `knamesw` instantiates `Q` with its value
  `QM = ( j' e. _V |-> KTw ( ... j' ) )` at each lemma's level list, so
  `QDEF` is an identity (`eqid`) and `QTW`, `QLW` are facts about `QM`,
  proved for every `s0` by `kqmapw` (`fvmpt`, `ktwlw`).
* kontw's witness map `B` is `S"` in the final names (`WIT`), apart from
  krmall0's targets `B`; `MAPKW` for the lemmas stated in kontw's names.
* The guard `-. O e. N` of v1's per-former facts splits into
  `( -. O e. N /\ -. O e. K )` and `( -. O e. N /\ O e. K )`. kgvk's fact
  covers both (`kndefw` strengthens the guard). For Step 4c's model `U`
  (`a"` in `knfin`), the facts at a former in `K` are: its value
  `KVib ( W , S" )`, its constructors' values `KVcb ( W , j , S" , U )`,
  and the occurrence's argument at `U` in the parameter's domain at the
  witness `S"`. They mention `U`, so they are not conditions: as `knrec`,
  `knrecw` derives them from the record's facts at the old model `T`
  (agreement on the old names; `kvcbnm` for `KVcb`), and `knargw` from
  `knarg`'s fact at `U` with the parameter domain's value at `U` equal to
  its value at the witness (the witness agrees with `T` on the names the
  block's types mention outside its former's name, k91a's `REC4b`).
  The not-`K` halves are `knrec`'s and `knarg`'s facts with the guard
  strengthened.

Then (k100f-k100j, after the milestone): `knrecw` (k100f), `knargw` (k100g)
as above; `ksrcw` (k100h): `SNR`, `SRC`, `SR1` at Step 4c's model, at the
occurrence's argument and the recorded constructor `( M ` j1 )`, are
instances of their forms for every level valuation `l1`, constructor `d1` of
the recorded block, parameter valuation `z1` at the witness and model `u1`
that agrees with `T` on the old names; those forms mention neither `U` nor
the argument, so they are conditions of the nested step. `knfinw`,
`knbodyw`, `knstepw` (k100i, k100j): k87j, k87k with these lemmas. The
conditions of `knstepw` differ from `knstep`'s in 75 members: `K e. _V`,
`T e. D3`, the record's facts split by the guard (`KVi`, `KVc` for the
formers outside `K`; `KVib`, `KVcb` at `S"`, `kvcbnm`'s shape facts for
those in `K`), the parameter domain at the witness (`XEQk`, `NMSAk`), the
three general forms of `ksrcw`, and the syntactic facts of the recorded
blocks for both kinds. Piece D derives them from `KEnvH`'s record (Step 4a
part for the formers outside `K`, Step 4b part with a chosen witness map
for those in `K`).

### Piece D, the record of Step 4b blocks (plan, 2026-12-08, night)

`knstepw`'s conditions for a former in `K` mention the witness `S"` (the
record's facts at the old model, the parameter domain at the witness, the
general forms of `SNR`, `SRC`, `SR1`). `kyhnw` chooses `S"` from `REC4b`
(finite choice over the auxiliary formers in `K`) and needs, for each
recorded Step 4b block `d` with witness `s0` and names `y0`, the semantic
hypotheses at any model `u1` that agrees with `T` on the old names. Step 4b
derives them from the block's admissibility (k36b's `klsja`, with `T` the
old model and `U` the new one: `KADM_H`, `S`, `U`, the agreement on the old
names and `( U ` I ) = KVib ( D , T )`). So the record keeps the
admissibility: `BODY4b` gains `E. e1 E. l1 E. r1 ( dom ( 1st ` e1 ) =
( y0 \ { I } ) /\ <. e1 , <. d , <. l1 , r1 >. >. >. e. KAdmR )`, with
`KAdmR` (a new definition) the class of the tuples that pass `ADMR`
(k37b), the environment `e1` of the block's declaration; `krec4b` gives it
with `e1 = E` (`dom ( 1st ` E ) = ( YI \ { I } )`, the name being fresh),
`krec4bag` and `krec4bun` carry it. Then, at a former in `K`:

* `SNR`, `SRC` from `klsja` at `E := e1`, `T := s0`, `U := u1`, with the
  parameter valuations at `u1` and at `s0` the same (`kxtnm`: the parameter
  domains mention names of `e1`, where `s0` and `u1` agree);
* `SR1` (the recursive domains at `KUt` lie in `1o`): new, from `KUt`'s
  value at the former and the recursive fields' shape in `ADMR`;
* `XEQk`: `kxtnm` at the old model and the witness;
* the syntactic conditions of `knstepw` at a former in `K` from `ADMR`.

The smoke test (`Lean.Syntax` over `Array` over `List`) then needs only the
syntactic conditions at the formers outside `K` and the record of `List`
(k91f) with its admissibility.

### Piece D done (k101, 2026-12-08, night)

`ADM4` keeps, besides `KAdmR`, that the witness is a model of the block's
environment `e1` and that `e1` is scoped (`krec4b` has both: the witness is
the model before the block). k101a: `kgenu` at k36b's `KLSJA_H` (klsjall's
`SNR`, `SRC` at the constructor and k35e's `khr0` for `SR1`, with the
parameter valuation moved from the witness to the assignment by `kxtnm`
and to the constructor's binders by `kxtdm`); `kgensw` brings them into
k100h's general forms (an assignment agreeing with the old model on the
old names agrees with the witness on `e1`'s names and gives the former
`KVib` at the witness) and adds `XEQk`. k101b: `krec4bk` from `REC4b`'s
body (`e1` and the admissibility's level count and recursor name renamed
apart and eliminated). k101c: `krecwn` (the formers outside `K`), `kchw`
(the witnesses as one function, `ac6sg`, with `r19.37zv` for the formers
outside `K`), `kyhnw` (knstepw with the old model `g1` and the chosen
function; the rest as `kyhn`). `ADMNGW` is `knstepw`'s conditions without
the twelve semantic ones, with `WBCn`, `WBCk` (the formers' blocks in the
record of Step 4a resp. Step 4b blocks) and `K" e. _om`. k91d's tenth
clause uses `kyhnw`, so k91d-k91f are built after k101c (k92-k101 do not
use them).

Smoke test (k101d): `inductive T | node : List T -> T` at k91f's
environment. The data are k89b's for `Option` with List's names, the
auxiliary former in `K = { 1o }`, and the copy of cons with two recursive
fields. The evaluator is k89b's (copied with `inspect` and rebased over
k91f's, which evaluates `KRp` of List's constructors) with a few additions:
the rewriting by `KRc` at the recursive positions, a constant's typing in a
nonempty context, comprehensions over the empty set and inclusions of
singletons. All 268 leaves of `ADMNGW` evaluate; `kenvhnl` and `kconsnl`
close the test through `kenvhaddn2`. Lean's `Lean.Syntax` still needs
`Array` as a container: a structure, whose step does not record a block.

### Structures as containers (k102, 2026-12-08, night)

The structure step (`KEnvF`'s, with projections and the eta and reduction
entries) did not record its block, so `Array` could not be a container.
k102a adds the recording: the structure's model (`kmodsg`) agrees with the
old model on the old names and gives the former and the constructor their
canonical values, which is what a record needs (`krec4a0`: k88b's `krec4a`
without the recursor's value, at the names of 4a's extension; `krecdss`
moves the record to the names of the extension with the projections).
`kyhsr` is the invariant step, `KEnvH` gets an eleventh clause and
`kenvhaddsr`. k102b records Lean's `Array` at List's environment (the
evaluator learned the typing of a constant that is not the environment's
last entry, and computes judgments at an environment without a bound `i`
before converting them, as k91f does for the prelude). The nested test
through `Array` (two auxiliary formers, `Array T` with its block among the
Step 4a blocks and `List T` among the Step 4b blocks) comes next.

Done (k102c): `inductive T | node : Array T -> T` passes `ADMNGW` (all 268
conditions) and is in `KEnvH`. The per-constructor data follow from the
conditions: `X'` the fields whose target is an auxiliary former (leaf
"( A" +o e ) e. X' <-> -. KTg ( B" ` e ) e. N"), `H'` the fields and
their induction hypotheses, `W'`, `Q'` the field and the target former of
each induction hypothesis, `P'` = `j1 +o ( #formers - ( Q' + 1 ) )`. Two
things needed care: the nested clause has `$d E` with the bound variables
of the structure step's extension (`j`, `j'`, `k`), so the environment is
written out (singleton ranges by `fmptsng`, `rnsnop`; the `seqom` maps'
first variable renamed by `cbvmpo1vw2`); and k29's rewriting did not see
the second variable of a two-place map as bound, so k102c's evaluator uses
a copy of `rewrite` that does. `M'`'s domain, the five auxiliary names, is
a union of a triple and a pair (`ralunb`, `elun`, `unss`, `prssi`).

## v3: nested declarations with parameters (plan, 2026-12-08, late)

Goal: lift v1's `VNP` (the auxiliary block has no parameters), so that
for instance `inductive Tree (a : Type u) | node : a -> List (Tree a) ->
Tree a` is admitted. The kernel's auxiliary block then has the block's
parameters `a` for all its formers (`Tree a` and the copy of
`List (Tree a)`); the occurrence's argument `Tree a` mentions the block's
parameter, which `gen4d.py` already handles (the arguments may mention the
parameters as free variables, not other bound variables).

What already holds at a general parameter valuation `Z`: `KTo` into
(`ktoin`, k66b) and injective (`ktoinj`, k67), the per-field semantics
(`kfldins`, `kliftsh`, k64c: rebasing onto `( Z KCons [[ D ]] )`), Step
4c's model of the auxiliary block (k39-k53 take any number of
parameters).

What assumes no parameters (`VNP`, `R0` as the parameters' valuation,
`kxt0r`), by piece:
* onto: `krecdom`, `kcodom` (a field's or a result type's value at `U`
  is the target former's body at the empty argument list), `kontree`,
  `kontoqa`-`kontog`, `konto1`, `konto2` (k68-k69);
* the original constructors: `kmvcbfc`, `kontcfa`, `kontcfn`, `kontyp`
  (k70; with parameters the declared type has the parameters as leading
  binders and the value is curried over them first);
* restoration: `krstmd`, `krstsem` (k71b; with parameters `KRst` replaces
  a spine headed by an auxiliary name with exactly `P` arguments,
  `krstspn`);
* recursor and rule shapes: `kmrtz` (k72a), `krtel` (k81a), the IH and
  rule lemmas built on them (k73-k80);
* the constructor fact: `khci`, `kctv`, `khcii`, `khciii` (k83e-k84g;
  fields rebased onto the parameters' valuation instead of `R0`);
* the step: `kn4u`, `kgvk`, `kndm`-`kndef`, `knarg`, `knhr0` (k86-k87),
  the final context (`kn4c.py`: the per-level facts become facts per level
  valuation and parameter valuation reached through the parameters'
  telescope), `ADMNG`'s condition 42 (`( 1st ` ( 1st ` ( 2nd ` D ) ) ) =
  (/)`) and the leaves written for `P = 0` (the major premise's type, the
  motives' and minor premises' binder types, 220, 261 and the like);
* v2's copies (k92-k101) follow from v1's generators by the converters.

About 50 theorems assume `P = 0` directly and several hundred are
regenerated from them. Order: (1) the data and `ADMNG` with parameters,
checked in Python on `Tree` against `gen4d.py` and Lean's export; (2) onto
at `Z`; (3) the original constructors; (4) restoration and recursor
shapes; (5) rules; (6) the step with the parameters' valuations
quantified; (7) the smoke test on `Tree` through `List`. The other v1
restrictions (formers without indices, the fields that mention the block
last, containers with one parameter) are separate generalizations.

Step (1), Python side, done: `nest_small.lean` (exported as
`nest_small.ndjson`) has six nested blocks, the three of the smoke tests
(through `Option`, `List`, `Array`), `NTree a` with a parameter, `PT`
through `Prod` (two parameters) and `FT` with a nested field before a
non-nested one; `gen4d.py` agrees with Lean on all six (types, recursors,
rules, and `KRst` gives the kernel's restoration on all 32 terms), and
`build.sh` runs it.


v3 notes (2026-12-08, late). The recursive fields' spine facts already
carry the parameters: `SPKb` (k42h) states that the spine's arguments
`Q + w`, `w < P`, are the bound variables `( NY + k ) + w`, and k42c's
`kmchild` proves, in Step 4c's general context, that the field's value at
a reached valuation `V` is `FI ( Wq )` with `PAR ( Wq ) = Z` (the
parameters' part of the arguments' valuation is the label's parameters).
So `krecdom` for v3 is `kmchild`'s spine part (`kmspfi` with `kgsh`,
`kgkx`, the names of the arguments, `TYKb` for their typing, `kpvpos`)
without the branch and label facts, followed by k68b's last steps with
`Q = 0` (no indices: `REC0` at `Z`). The plan is to extract that part of
`kmchild` as its own lemma first, then generalize k68b-k69 (onto) on it.

v3 step (2) done (k103a-k103b, dev-built). `kmspz`: `kmchild`'s spine part
in Step 4c's context (the codomain's value at a binder valuation reached
from earlier values reached from `Z` is `FI ( Wq )` with `PAR ( Wq ) = Z`).
`krecdomp`: `krecdom` at `Z` (`REC0` at `Z`). `kontreep`: `kontree` with
the fields valuation joined to the parameters' by `kxtjoin` (k68c's
generator with a `v3` flag; v1's output unchanged). k103b loads k69b-k69e
as variants (`kvar.py`: a module's source with checked replacements) without
`VNP`: `kontofap` uses `krecdomp` through a fresh set variable for the
earlier values (`krecdomp` has `$d H` with its bound variables, which the
converted values reuse), and `konto1p` takes `kxtcnvr2` (k93a) so that the
per-field step has the rebased earlier values as a fields valuation reached
from `Z`; `kontop` is `konto` without `VNP`.

v3 step (3) done (k103c-k103d, dev-built). `kresx`: with no indices, a
constructor's result type (its former applied to the parameters) has the
same value at two valuations with the same shift by the fields (`kisp`,
`kict`, `kawext`; no typing needed). `kcodomp` (the result type's value at
Step 4c's binder valuations, extracted from `kmvcbtyp`) is not used yet.
k103d loads k70b-k70c as variants: `kontcfap`, `kontcfnp` (as `kontofap`,
with `kontop`), and `kontypp`, whose `X` is the declared type's body after
the parameters, a telescope over the fields reached from `Z` (as v1's
`kontyp` already was): `kxtcnvr2`, `kxtjoin` for `kmvcbfc`'s domain and
`kresx` in place of the two `kcodom` steps.

v3 step (4), the restoration with parameters (analysis, 2026-12-08).
`krstsem` (k71b, `N = (/)`) compares a restored expression at `T` with the
expression at `T` updated at the template names by the templates' values.
With `N = P > 0`, `KRst` replaces a spine headed by a template name with
exactly `P` arguments by the template instantiated at the restored
arguments (`krstspn`: spines with fewer arguments keep their shape); Lean's
restoration asserts that every occurrence has at least `P` arguments.
Two difficulties:
* the updated constant value of a template name must make the spine's
  value the template's value at the arguments' values. A curried
  function over the parameters' domains (`KCu`) does this only for
  arguments in those domains (`kcuapp`), and a curried function over all
  of `LW` is not in `LW` (constant values must lie in `D3`);
* an occurrence with fewer than `P` arguments keeps the template name, so
  the comparison needs a hypothesis excluding it.
Plan: state the hypothesis as "no template name remains after the
restoration" (`( ( KNm ` ( ( KRst ` A ) ` <. P , M >. ) ) ` dom M ) = 1o`,
with the existing names predicate), and the semantic side relative to a
valuation whose parameter part is fixed: in the expressions that occur
(the auxiliary recursors' types and rules, built by Step 4c's
constructions), every template name is applied to the parameters' bound
variables, whose values are the parameters' valuation `Z` at every
valuation reached below the parameters' binders. So `krstsemp` would read:
at valuations `f` whose values at the parameters' positions (relative to
the binder depth) are `Z`, with `Z` reached through the parameters'
telescope, the restored expression's value at `T` is the expression's
value at `T` updated by the curried templates (`KCu` over the parameters),
provided every template name occurs applied to exactly those bound
variables. That proviso is a syntactic property of Step 4c's generated
terms; stating it needs either a new recursive predicate (with recursion
equations from k61a's template generator) or a direct description of the
generated terms' occurrences. The second keeps the definitions as they
are and follows the recursor's construction (k72a `kmrtz`, k81a `krtel`).

Refined plan for (4) (2026-12-08, night). A new recursive predicate
`KPa` (genk's `Rec`, as `KNm` and `KCl`): `( ( KPa ` A ) ` <. d , <. P ,
<. m , L >. >. >. ) = 1o` when every application spine in `A` headed by a
constant named in `m` has exactly the parameters as its first `P`
arguments, that is, with exactly `P` arguments the spine's arguments
`( A KAg i )` , `i < P` , are the bound variables `d + i` ( `d` the binder
depth, incremented under binders, as in `SPJ`), its head's levels are `L`
(the occurrence's level list, the block's levels in the term's level
context), and no such constant occurs with fewer arguments (a bare one
with `P > 0` gives `(/)` ). Recursion: bound variables and sorts `1o`; a
constant named in `m` gives `1o` only when `P = (/)` ; an application
spine matching `KRst`'s condition checks its arguments and levels, any
other application both parts; binders the type at `d` and the body at
`suc d` . Then `krstsemp`, by induction on the expression as `krstsem`:
for `d e. _om` and a valuation `f` whose shift by `d` is reached through
the parameters' telescope `PT` at the level valuation `LV ( L , S )` ,
`KPa = 1o` gives `KI ( KRst A ) at T = KI ( A ) at TT_P` , where `TT_P`
updates each template name `c` to `s |-> KCu` over `PT` of `h |-> KI ( M c )
at s , h` . The matching spine's case: `kiinsl` and the instantiation
semantics on the restoring side, `kisp` , `kawext` and `kcuapp` on the
other (the arguments' values are the shift, which is typed). Binders keep
the shift (`suc d` with the extended valuation). The aux recursors' types
and rules satisfy `KPa` by construction; at first `KPa` of the generated
terms is a condition of `ADMNG` (checked per instance, like the other
conditions), to be derived from Step 4c's constructions later.

Finding (2026-12-08, night): `df-krst` (k61a) restores a matching spine
by instantiating `bvar 0` of the template at the restored arguments one at
a time, from the last argument (`seqom` of `KInst` at `(/)` ). The
arguments are not lifted, so with `N >= 2` an argument's loose bound
variables are lowered by the later steps and can collide with the
template's remaining parameters: the template `Prod (bvar 1) (bvar 0)`
at the arguments `bvar 1 , bvar 0` (the parameters at depth 0) gives
`Prod (bvar 1) (bvar 1)` instead of itself. Lean's restoration substitutes
all parameters at once (`instantiateRev`), as `gen4d.py` does
(`subst_open`); `gen4d.py`'s `krst` transcribes `df-krst` with that
simultaneous substitution, so the build's check (32 terms, blocks with at
most one parameter) does not see the difference. With `N = (/)` (v1) and
`N = 1o` the two agree, so nothing proved so far is affected. v3 with two
or more parameters needs the simultaneous form: a substitution of a list
of arguments for `bvar d` ... (`subst_open`, with its semantics lemma by
induction as `kiinst`), and `df-krst`'s matching case through it
(`krstap` changes; `krstid`, `krstspn`, `krstex`, `krstsem`, k87l and
k87n use it at `N = (/)` , where both forms give the template at the
levels).

k104 (dev-built): `KPo` (k104a, the definition and its 18 recursion
equations; `defcheck.py` accepts it), `krstmd1`, `kfcofd`, `kshfcons`,
`krstsem1` (k104b): with one parameter (`N = 1o` , where `df-krst`'s
instantiation is right), when `KPo` holds at depth `d` and the
valuation's shift by `d` is reached through the first binder of `X` at the
levels `L` , the restored expression's value at `T` is the expression's
value at `TT1` ( `T` updated at `dom M` by `s |-> KCu` over that binder of
the template's values). The matching spine: `kiinst0` , `kiinsl` ,
`kiclo` on the restoring side; `kiat` , `kict` , `kawsuc` , `kaw0` ,
`kcuapp` on the other. So v3 proceeds with one parameter first (NTree);
two or more wait for the simultaneous substitution.

### v3 steps (4)-(6) on v2's chain, general P (plan, 2026-12-09)

Since v2's nested step (` KTw ` , k92-k101) covers v1's containers as
well, v3 generalizes v2's chain, not v1's. The parameters' count stays
general (` P ` ); only the restoration's semantics needs ` P = 1o ` for now
(` krstsem1 ` ). The transformation of each v2 lemma:
* the base of the recursor's and the rules' valuations below the
  parameters, ` B0 = R0 ` in v1/v2, becomes the parameters' valuation ` Z `
  (reached through the parameters' telescope); ` KTw ` is already at ` Z ` ;
* the recursor type ` RT ` becomes its body after the parameters,
  ` RT1 = ( ( KBd ` RT ) ` P ) ` (kmrtzp: its binder types and body);
* a former's value ` AX ( X , t ) ` becomes the former's value applied to
  the parameters, ` ( KAw ` <. ( ( X ` I_t ) ` S ) , <. P , Z >. >. ) i^i LW `
  (kmotvp: the motive type's value at a valuation whose shift by ` t ` is
  ` Z ` );
* hypotheses quantified over arbitrary valuations whose terms mention an
  auxiliary former or a parameter (k95b's ` A1 ` , ` A2 ` ) are restricted to
  valuations whose shift by the binder is the base, whose own shift past
  the motives and minor premises is ` Z ` ;
* the auxiliary recursor's value ` G ` is applied to ` Z ` first; the
  restored recursor's value over ` RT ` 's ` P +o NS ` binders is, at each
  parameters' valuation, the v2 value over ` RT1 ` (` kcuapp ` , ` kcuext ` ).
Done: kmrtzp (k105a), kmotvp, krcvmwp, krcvmbwp (k105b), the minor
premises' conversion and krectywp (k105c-k105f), the minor premises'
facts (k106a-k106f), the rule chain at a parameters' valuation up to
kriowp (k106g-k107d). Further changes found on the way:
* a recursor constant applied as in a rule (k44e's ` APPt ` ) is its
  value applied to the ` P +o NS ` arguments; past the motives and minor
  premises the argument valuation is ` Z ` , so the first ` P ` steps give
  the constant's value applied to ` Z ` ( ` kawcmp ` , ` kawext ` ;
  ` kapptrp ` , ` kihtyp ` ): the rule chain takes as hypotheses the
  restored and auxiliary recursors' values applied to ` Z ` ;
* a field's domain refers to the parameters, so v2's closedness at the
  field ( ` kiclo ` ) is replaced by the equality of the unlifted prefixes
  (they agree below the field and both are ` Z ` past it: ` krcnvwp ` ,
  ` kxtrlp ` , whose bases must agree past the lifts);
* a set variable bound inside a term substituted for a class variable
  clashes with the lemma's distinct variable conditions when the lemma
  quantifies the same variable ( ` kfapz ` 's shift with a shifted
  valuation written with ` w ` ): such terms are first renamed
  ( ` cbvmptv ` ).
Done next (k107e-k107j, dev-built): the restored rule (k96z-k97f).
` krmiotrwp ` splits a rule valuation reached at ` V ` into the
parameters' valuation ` ZS ` (its entries past the first ` NLr ` binders,
renamed by ` cbvmptv ` so that its bound variable does not clash) and the
rest, and applies ` kriowp ` with ` Z := ZS ` ; the facts of ` kriowp ` that
mention ` Z ` are hypotheses for every parameters' valuation reached at
` V ` ( ` A. f1 e. XTZ ( V ) ... ` ), and ` UALL ` comes from ` PVALL ` by
` kxtjoin ` . The restoration with one parameter at the rule terms: the
rule's sides are lambdas and its type a product over the parameter (the
hypotheses ` ( 1st ` RL ) = 4o ` , ` ( 1st ` RY ) = 5o ` , the binder type
without template names, ` KPo ` of the body at depth ` (/) ` , and the
binder type's values those of the parameter's binder of ` O ` at the
occurrence levels ` L ` ), so ` krstbl1 ` / ` krstbf1 ` give the restored
value at the tail ` R0 ` ( ` krstsem1 ` on the body at ` R0 ` extended by a
value of the binder type, ` kxt0r ` , ` kxtcons ` ; ` kinmo ` needs its
bound variable ` o ` absent from the updated values, so ` TT1 ` is renamed
first), and ` krstcl1 ` ( ` krstcl ` with ` N = 1o ` : a restored spine is
the template instantiated at the restored argument, closed by
` kclinst ` ) moves it to every tail ( ` kdefcl0 ` ). ` khmqwp ` is k97d with
` kmajvp ` (the major premise is the constructor applied to the
parameters' values, here ` Z ` because both valuations are ` Z ` past their
binders) and k105d's ` HC ` at the converted prefix ( ` kcvsshwp ` );
` khmqallwp ` splits each rule valuation as ` krmiotrwp ` does.
Next: the model facts of ` KTw ` with parameters (k97g-k97l): k97g uses
` kaxu ` (k80f, ` P = (/) ` : an auxiliary former's value at ` U ` is its
coherent trees) and ` kontow ` (k93k, with ` VNP ` ); with parameters the
former's value applied to ` Z ` is the coherent trees at ` Z ` (as
` krecdomp ` , k103a) and ` KTw ` onto at ` Z ` needs k93b, k93d, k93h,
k93i, k93k without ` VNP ` (k103b's changes for ` KTo ` , plus the Step 4b
containers' trees, ` kontreea ` , at ` Z ` ). Then the instantiation for the
nested step (k97h) with the rule terms' shape hypotheses discharged from
the recursor construction, and the step (k98-k101).

Done next (k107k-k107p, dev-built): ` KTw ` onto at a parameters'
valuation and the model facts at ` Z ` . k93b-k93l loaded as variants
without ` VNP ` (kvar.py, k103b's pattern for ` KTo ` ): kontofawp uses
` krecdomp ` with the per-field hypothesis giving a fields valuation reached
from ` Z ` ( ` kxtcnvr2 ` in kontowp); kontreeap and kontreebp join the
fields valuation to the parameters' ( ` kxtjoin ` , k103a's ` V3JOIN ` with
` H ` for ` B ` ) where v2 used ` Z = R0 ` ; the rest (konto1ap, kontob1p,
kfldkicp, kontob2p, konto2wp, kontwp) only drop ` VNP ` from the contexts
( ` konihw ` is reused). kaxup (k107n): a former's value at ` U ` applied to
a valuation ` Z ` reached through its parameter binders is its coherent
trees at ` Z ` ( ` kcuapp ` on ` KMvi ` 's ` KCu ` ). k97g as a variant
(k107o: kaxuallwp, khm1wp, khjwp, khjiwp) with ` AX ` applied to ` Z ` and
the hypothesis that ` Z ` is reached through every former's parameter
binders. khmvwp (k107p): k97k with the hypothesis ` QTPZ ` (an auxiliary
former's value at ` V0 ` applied to ` Z ` is its template's value at ` Z ` ).
Next: k97h (krmall0w) for v3: krmiorsthwp's 104 hypotheses split into the
global facts, the per-constructor syntactic facts (now with the rule
terms' shape for the restoration: leaves 92-103), the per-level and
per-parameters'-valuation model facts (the ` A. f1 e. XTZ ( V ) ` leaves
46-54) and the restoration data ( ` V = TT1 ` , ` O ` , ` L ` ).

Correction (k107e, k107j): ` kriowp ` 's hypotheses mention the minor
premises' conversion ` Y' ` ( ` Y' = YT ` , and ` YT ` mentions ` Z ` ) and
the preimage map ` L' ` (at ` Z ` ), so quantifying them over every
parameters' valuation as they were would ask one ` Y' ` to be ` YT ` at
every ` Z ` . Both are now families indexed by the parameters' valuation:
in the quantified hypotheses and in ` HMQ ` , ` Y' ` and ` L' ` are
` ( Y' ` f1 ) ` and ` ( L' ` f1 ) ` (k107e's ` ZM ` ), and ` kriowp ` /
` khmqwp ` are applied with ` ( Y' ` ZS ) ` , ` ( L' ` ZS ) ` .
krmall0wp (k107q): k97h at v3. The 104 hypotheses of krmiorsthwp are
grouped as in k97h (index lists ` I_L0 ` , ` I_G ` , ` I_PJW ` , ` I_SEM ` ,
` I_CTX ` , ` I_EQ ` ); ` E ` is ` ( KBd ` ( KMtl ` <. D , J >. ) ) ` at ` P `
(leaf 73 from ` kmtlval ` ), ` Y' ` stays a variable (its defining
equation is a per-level fact at every parameters' valuation), and the
per-level facts are stated unfolded ( ` T0 ` , since the rule telescope
occurs both folded, as ` E ` , and unfolded, in the parameters'
valuations' domain).
Plan for the rest of v3's step (k97i-k101 at P):
* the model ` T' ` (k97i): the recursor of former ` t ` gets
  ` ( s e. D1 |-> ( ( KCu ` RT_t ) ` <. P , <. ( f2 e. D2 |-> KCUR_v2 ( f2 ) ) , <. s , <. R0 , T1 >. >. >. >. ) ) ` ,
  the v2 restored value with ` Z := f2 ` curried over the parameter
  binders, so that applied to a parameters' valuation it is the v2 value
  there ( ` kcuapp ` ; the restored value is in ` LW ` by ` kculw ` );
  the original constructors' values are curried over the parameters and
  the fields ( ` kontypp ` , k103d, at each parameters' valuation); ` V `
  updates ` T1 ` by the curried templates ( ` TT1 ` with a fixed ` O ` whose
  first binder is the block's parameter type);
* the per-level facts at every parameters' valuation (k97l at P,
  ` khmvwp ` , ` khjiwp ` at ` Z := f1 ` ): needs ` Z ` reached through every
  former's parameter binders from ` f1 ` reached through the rule
  telescope's (the parameters' types are the same terms: ` kxtdm ` with
  ` kxtnm2 ` for the constant values), and ` QTPZ ` from ` V ` 's definition
  ( ` kcuapp ` );
* the constructor facts (k98 at P), the step (k99-k101) with ` ADMNGW `
  without ` VNP ` and with the rule terms' shape hypotheses (leaves 92-103:
  ` ( 1st ` RL ) = 4o ` , no template name in the parameter's type, ` KPo `
  of the bodies, the binder type's values) as conditions checked per
  instance, as ` ADMNG ` 's other conditions are.

Build (2026-12-09): the build assembled ` lean.mm ` from all sources at
the end, which needed every part's expanded source on disk at once (about
26 GB with k107). It now builds ` lean.mm ` from the sources before k60,
removes the generated ones, and then generates, expands and builds the
k60 parts in chunks of 60, each chunk's sources built on top of
` lean.mm ` ( ` LEANMM ` , as the dev builds do) and appended to it.
