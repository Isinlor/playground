# Step 4c: mutual inductive blocks

## Scope

A mutual block declares `n >= 2` type formers `I_0 ... I_{n-1}` together.
The kernel (`checkInductiveTypes`, `checkConstructors` in Lean4Lean's
`Inductive/Add.lean`, ported in `recgen.py`) requires:

* the same level parameters and the same `P` parameters for all formers
  (the parameter domains are compared up to definitional equality; here,
  as in 4a and 4b, symbol for symbol), each former with its own number
  `Q_d` of indices and its own index domains;
* all formers in the same universe `Sort u`;
* each constructor of `I_d` ends in `I_d params idx`; a recursive field is a
  telescope ending in some `I_e params idx'` of the block (strict
  positivity: no former occurs in the binder domains or in `idx'`).

Elimination: a block in `Prop` with more than one former eliminates only
into `Prop` (`isLargeEliminator` returns false for `n > 1` unless the level
is never zero).

Init (Lean 4.36.0) has no mutual block. Lean's core library and Mathlib
have some, and the kernel turns a nested block into a mutual one
(`ElimNestedInductive`), so Step 4d rests on this step.

Test data: `mut_small.lean` (exported with `leanexport Mut -- ...` from
Lean 4.36.0 as `mut_small.ndjson`) has five mutual blocks: `Even`/`Odd` (Prop,
one index), `Tree`/`Forest` (one parameter), `A`/`B` (an index of type
`Bool`, a recursive field with a binder `Nat -> A`), `P1`/`P2`/`P3` (three
formers, two universe parameters, two parameters, indices on two of them,
recursive fields with binders), `Q1`/`Q2` (Prop without indices, small
elimination only).

Restrictions, as in 4b and now for every former of the block: R0 (the
domain of a recursive field is literally such a telescope) and R1 (no later
field domain and no index argument of the result type mentions an earlier
recursive field).

## Recursors (`gen4c.py`, done)

Recursor `d` takes the parameters, one motive per former (`motive_e`, over
`I_e`'s indices and a major premise of `I_e`), one minor premise per
constructor of the block (block order: `I_0`'s constructors, then `I_1`'s,
...), then `I_d`'s indices and the major premise. The minor premise of
constructor `j` (of former `d_j`) has an induction hypothesis
`forall ys, motive_{e_k} idx'_k (field_k ys)` per recursive field `k` with
target `e_k`, in field order; its conclusion is `motive_{d_j} idx_j
(c_j params fields)`. Recursor `d` has one rule per constructor of `I_d`;
its right side applies the minor premise to the fields and, per recursive
field, `fun ys, rec_{e_k} params motives minors idx'_k (field_k ys)`.

`gen4c.py` builds these in pure de Bruijn form and agrees with Lean's
export on all 12 blocks of `mut_small.ndjson` (the five mutual ones and the
seven single ones they mention) and on Init's 604 single non-nested blocks
(for `n = 1` it is `gen4b.py`). `recgen.py` (the port of `Add.lean`) agrees
on the same blocks.

## Plan

M1. Encoding of a block: `D = <. TS , <. <. P , L >. , CS >. >.` with
    `TS : d |-> <. I_d , <. A_d , Q_d >. >.` (`d e. n`), the large-elimination
    flag `L`, and `CS : j |-> <. K_j , <. C_j , <. F_j , d_j >. >. >.` the
    constructors in block order with their owners. Recursor names
    `RS : d |-> R_d`.
M2. (Done, k39: definitions `df-kmrt` ... `df-kmry` and the Metamath smoke
    test `k39b.py`.) The target former of a recursive field is found by a
    `seqom` over the formers comparing their names with the name heading
    the field's codomain (after the codomain's applications, counted as the
    least `q` with a non-application head, `knapval`). Metamath templates from
    `gen4c.py`'s construction (as `k23tpl.py` from
    `gen4b.py`): the recursor types `df-kmrt`, the rule right sides
    `df-kmrh`, left sides `df-kmrl`, rule types `df-kmry`; a Python reader
    checks the printed definitions against `mut_small.ndjson`, and a
    Metamath smoke test evaluates them on `Even`/`Odd` and `Tree`/`Forest`
    (as k26b).
M3. (Done, k40.) Model of the formers: one W-type for the whole block. A label is a
    constructor value with `(/)` at the recursive positions (as in 4b,
    computed at constant values giving every former the value `1o`);
    branches are the recursive positions with the values of their `ys`;
    the root of a tree is `<. d , idx >.`; coherence is the least subset
    closed under the constructors (a child at `(k, ys)` has root
    `<. e_k , idx'_k >.`). The value of `I_d` at the parameters and `idx`
    is the set of coherent trees with root `<. d , idx >.`. In `Prop` at a
    level valuation where `u` is zero: truth of nonemptiness, as the least
    family of truth values closed under the constructors.
M4. (Begun, k41: the minor premises' structure.) Recursor values: W recursion on the block's trees, the motive chosen by
    the root's tag. Large elimination from `Prop` does not occur for
    `n > 1`; small elimination by induction over coherent trees.
M5. Typing of the values (the analogues of `kvibtyp`, `kvcbtyp`,
    `kvrbtyp`), the iota rules at every tail, the names, the environment
    step with semantic hypotheses, their discharge from the admissibility
    conditions `ADMM`, the environments `KEnvE` (closed under the steps of
    `KEnvD` and the mutual step) and their consistency, and a Metamath
    check that `Even`/`Odd` satisfy `ADMM`.

## M3 progress (k40) and the porting method

k40a defines the model (`KMtf`, `KMut`, `KMlb`, `KMrp`, `KMvq`, `KMbr`,
`KMvy`, `KMrx`, `KMcx`, `KMco`, `KMvi`, `KMvc`) as k24a's definitions with:
every former's name sent to its true-proposition value (`KMut`, the former
found by `KTg`, k39a); a field is recursive when its domain mentions any
former's name (`KNm` against `_om \ ran ( o e. dom TS |-> I_o )`); the root of
a label is `<. O_j , indices >.` and the root a branch asks is
`<. KTg ` <. d , NAME >. , indices' >.` with `NAME` the name heading the
recursive field's codomain; the value of former `E` (`KMvi`) is the set of
coherent trees with root `<. E , idx >.`. k39's templates now print the
target former as `KTg` (one definition shared by the recursors and the
model). k40b: `ktgel`, `ktgid` (distinct names), `kmutd3`.

The 4b generators are ported mechanically by a one-time script (not part
of the package; its output, the k40 generators, is): the needed top-level definitions are copied from
the k24 generator, k40a's functions are imported under k24a's names (`MLB
as LB`, ...), per-former constants are bound to a class variable `E`
(`Aa = A_E`, `Qq = Q_E`, `uu = u_E`), the 4b former conditions in hypothesis
tuples are replaced by `KMut ` <. D , T >. e. D3` (`UTD3`, from `kmutd3`),
and every 4b lemma whose statement mentions `D` is renamed `k...` ->
`km...` (203 names plus the 12 value lemmas). Statements
that change in meaning (the root pair in `kmcymk`, `kmutagr`) are edited
by hand. Generic lemmas (no `D`) are reused as they are.

## M4 progress (k41, k42)

k41 ports k27 with the terms of `k41h.py` (k27h's builders for `df-kmrt`,
checked against `k39tpl.py`): the constructor's telescope is lifted over the
`n` motives and the earlier minor premises (`( n +o J )`), an induction
hypothesis applies the motive of its target `KTg ` <. D , NAME >.` at offset
`KSb ` <. n , suc e >.` (hypothesis `MO e. _om` until the target is known to
be a former), the minor premise applies its owner's motive. Bound variables
of the printed `df-kmrt`: `i k y e w n` are primed as in 4b, the name's
application count `q` becomes `q1` (`m1` when the binder count is `m'`) and
the formers' index `o` becomes `p1` (primed names other than these clash with
4b's generators). `kmidx`: 4a's `kidx` for former `E` (index telescope
lifted by `n +o m`, motive type lifted by `E`). `kmrtgsh`: the shape of a
recursor type with motive types `( H ` e )` and minor premises `( G ` k )`
(4b's single motive becomes a chain, `kseqg` at `H` and `n`). `kmrtrp`,
`kmrtrg`: `( D KMrt E )` with renamed bound variables, as that shape at the
maps of the motive types (`c'`) and minor premises (`a'`).

k42a defines the recursor's value `KMvrb` (with `KMsq`, `KMih`) as k28a's
`KVrb` with: positions of a valuation reached through `KMrt`'s binders
(`mvr_terms`: major, indices of `E`, minors, motives, parameters; motive `e`
at `( HH ` ( m +o KSb ` <. n , suc e >. ) )`, the former's binders `ZZ` skip
`m +o n` entries), the relation `MREL` choosing the motive and index count
by the root's tag, the Prop test of the root's former (labels: of the
constructor's owner), the major premise's witnesses `MCY` at `E`, and the
minor premise's field valuation skipping `( n +o J )` entries.

k42b `kmcoinv`; k42h holds k24n's semantic-hypothesis terms per
recursive field `k` with its target `TGk ( k )` (spine `SPKb` with the
target's name and `P + Q_target` arguments, argument types `TYKb` from the
target's type, per-target `CLAk`, `UIVk`, `NIk` and universal `CLA`, `UIV`,
`NI`, `TGF`); k42c `kmchild` (k28c's `kchild` at the target, the asked root
`<. TGk ( K ) , idx >.`). The name's application count in k40a's model terms
is `q1` (it was `q`, which 4b's generators bind around these terms).

k42d-k42n port k28d-k28n: each module is k28's code with the lemma names
mapped to their 4c names and the term changes below applied. The
changes beyond renaming:

* the minor premise's context skips `( n +o J )` entries (4b: `suc J`);
  the motive of former `e` is at `( ( f +o J ) +o KSb ` <. n , suc e >. )`
  there, with value `MOm ( e ) = ( O ` ( m +o KSb ` <. n , suc e >. ) ) )`
  (hypothesis `W2`, quantified over the formers with the bound variable
  `e1`, since the valuation substituted for `W` binds `e`); `O` becomes
  the recursor's values before the major premise (`HH`), so the motives'
  values are k42a's `MOf` literally;
* `kmtgih`: the target former of an induction hypothesis (read off its
  lifted and instantiated domain) is the field's target `TGk ( K )`;
* the motive at a tree is the motive of its root's former, at that
  former's index count (`MOTVg` with `TAGw`); the root of a coherent child
  is `<. TGk ( K ) , idx >.`, of the tree built by constructor `J`
  `<. O ( J ) , idx >.` (hypothesis `OWN`: owners are formers; `SPJ`: the
  constructor's codomain is headed by its owner's name);
* `TGF` is per constructor (it quantifies over `J`'s recursive fields),
  so `kmvrbrec` takes it among the per-constructor hypotheses;
* `kmihv` is used at a variable count `r1` and then instantiated at the
  chain's count: its statement keeps `R` apart from `q1`, the bound
  variable of the targets' names, which the chain's count contains;
* `kmqom`: every set's index count is a natural number.

## M4 progress (k43): the recursors' typing

k43a takes apart a valuation reached through the binders of `KMrt`'s shape
(`kmvgd1`-`kmvgd4`, from k27g's `kvgd*`): the major premise sits at 0,
the indices after it, then the minor premises (`Mm`), the motives (`NF`,
motive `e` at `KSb ` <. NF , suc e >.`), the parameters. The parameter
binders of former `E`'s type are matched with those of former `(/)`'s
(hypothesis `PARU`, used by `kmvgd2`).

k43b-k43e port k28o:
* `kmvrbctx` instantiates `kmvrbrec`'s context at such a valuation; the
  general conditions `GC` carry each constructor's codomain spine at its
  owner's index count; the semantic per-constructor hypotheses are stated
  for every parameters' valuation of `E`'s type (`PJS`);
* `kmvrbcy`: at a coherent tree in `MCY` (root `<. E , idx >.`) the root's
  tag is `E` (`op1stg`), so the motive chosen by the tag is `E`'s;
* `kmvapp` is 4a's `kvapp` re-run (by `exec` of its generator) with the
  block's universe levels; `kmvrbfi`, `kmvrbx0` give the type former's
  body and the major premise in it;
* `kmvrbimx` (small elimination): `E`'s motive type is the index telescope
  lifted over the `E` motives bound before it (`LM`), so the indices are
  carried into it by `kxtliftb` at the valuation `SHEy` of the binders
  before motive `E`; the parameters there agree with `GGp`
  (`ksbinvg`: `suc E + KSb ` <. NF , suc E >. = NF`);
* `kmvrbpt`, `kmvrbtyp` as in 4b, with the hypotheses `INM` (the formers'
  names are numbers), `MKALL` (`kmmnr`'s recursive-field conditions of
  every constructor) and `E e. NF`; the motive types `( MTF ` e )` are
  expressions by `kmidx` at each former.

k43f-k43g port k28p: `kmchcb` reads the child at a branch off `kmchild`
at the branch's target former `TGk ( 1st ` y )` (its facts from
`target_facts`), and states that the child's parameters' valuation is a
valuation; `kmvcbtyp` puts the tree built by constructor `J` in the
coherent trees of `J`'s owner `O ( J )` (`kmcymk` at `E := O ( J )`), each
child in those of its own target former. The owner's facts come from
`OWN`, `FORM`, `CLA`, `UIV` (`owner_facts`).

## M5 progress (k44): the iota rules

The rule terms `KMry`, `KMrl`, `KMrh` of k39 share `KMrt`'s prefix: the
parameters, the chain of the `n` motive types, the chain of the minor
premises. k44a states their values with those chains written with
k41g's maps (`MTF`, `MNRF`), the renamings proved once as standalone
lemmas. k44b gives the telescope's shape: binder counts `SPM = ( P + n ) +
M` before the fields and `NL = SPM + f_J` in all; the fields' domains are
lifted over `n + M` binders (k17a's `klfsp` with the lift count `L` in
place of `suc L`).

k44c-k44e port k30c-k30e by the same source transformations applied to
k43g's `kmvcbtyp` and k43d's `kmvrbpt` (`kmcbtree`, `kmvrbtr`), and
k30e's `kvrbap` with the recursor named `R` of former `E` applied to
`( P + n ) + M` arguments (`kmvrbap`).

k44f-k44g port k30f-k30g (`kmiozc`, `kmiozz`); the motive map `H` is a
hypothesis name there, so the given values are called `V`.

k44h-k44n port k30h-k30p. The generic lemmas of k30j and k30m (lifts,
levels and spines) are used as they are. In `kmihfag` the induction
hypothesis of field `K` calls the recursor of the field's target former:
the recursor-side lemmas (`kmiozz`, `kmvrbap`, `kmvrbtr`, `kmhhg`) are
used at a former `E` with the hypothesis that `E` is the target
`TGk ( K )`, and the facts about the constructor's tree's child, stated at
the branch's target `TGy ( B )`, are moved to `E` by rewriting.

k44o-k44q port k30q-k30s. The right side's induction hypothesis names its
target by the head of its lifted domain (`kmtgrl`, `kmtgih` at the rule's
lifts), and its recursor is named `( R ` E )` with `R` the map from formers
to recursor names; the fields' valuation of the minor premise's context is
called `C` there, since `E` is the target former and `O` the motive map.

k44r-k44x port k30t-k30x. The rule-level lemmas are at the owner
`O ( J )` of constructor `J`, with the recursor named `( R ` O ( J ) )`.
The induction hypotheses need the per-former facts at each recursive
field's target, so `kmiovr` and the lemmas above it take a hypothesis
`ALLE` stating those facts for every former; each use proves its
conclusion for a fresh former `g'` equal to the target and instantiates
`g'` at the target afterwards, since the target `TGk ( l )` binds `q1`
and cannot replace a variable that has a disjointness condition with
`q1`. One of those facts is the membership of the parameters, motives
and minor premises `H` of the valuation in the first binders of the
former's recursor type; `kmrtgrc` shows those binders are the same for
every former (the recursor type with its body replaced is the telescope
of the parameters and the two chains), and `kmalle` derives `ALLE` from
`ALLEp` (the facts without `H`) and `H`'s membership at the owner. The
rule at the tail `R0` (`kmiotr`) then takes `ALLEp`, the targets'
membership `TGF` and `R e. _V` besides the 4b-style hypotheses.

## M5 progress (k45, k46): closedness and names of the rule terms

k45 ports k30y-k30z and k31a. The closedness depths of a mutual block:
the parameters `P`, then the `n` motives, then the `M` minor premises; minor
premise `J` is closed below `( P + n ) + J` and the motive type of former
`E` below `P + E` (`kmclmt`). The head of an induction hypothesis in a minor
premise is the motive of the field's target, at offset `n` plus the
target's motive offset, which `ksbreg` puts below `n` (`kmclih`, from
k41c's `kmihex`; `kmihs` from the block's shape, with the target's facts
from `FORM` and `TGF`); `kmclmnr` closes minor premise `J` and `kmclrtr`
the recursor type of every former `E` at `MTF`, `MNRF`, together with its
shape hypotheses (`kmrtgsh`'s context), from the closedness of the formers'
and constructors' types (`CLAA`, `CLCA`) and the per-constructor
hypotheses quantified over the constructors (`TGFA`, `SPKA`). With these,
`kmcltl`, `kmclry`, `kmclrl` close the telescope, the type and the left
side of rule `J` at the owner `O ( J )`; `kmclihr` (k44w's `kmiotex` with a
closedness tail), `kmclxr`, `kmclrh` the right side, whose induction
hypotheses call the recursors `( R ` e )` (`RA`: every recursor name is a
number). `kmiotrf` then gives rule `J` at every tail (`kdefcl0` with
`kmiotr` at `R0`).

k46 ports k31b-k31c in the same way for the names: the minor premises,
the motive types and the recursor types mention only the names of the
formers' and constructors' types, the formers' names `I_e` (`ISA`) and the
constructors' names `K_j` (`KSA`); the rule terms also the recursors'
names (`RAM`).

Then: the environment step (k32-k33's analogues: the values depend only
on the names their types mention, the model of the extended environment),
the discharge of its semantic hypotheses from the admissibility
conditions (k34-k36), and the environments with mutual blocks (k37).

## M5 progress (k47, k48): the environment step

k47 ports k32: the constructors' values `KMvc` (`kmvcbnm`), the index
arguments of a recursive field (`kmiasnm`) and the recursors' values
`KMvrb` (`kmvrbnm`) are the same at two assignments that agree on the names
the block's types mention.

k48 ports k33. The hypotheses of the per-former, per-constructor and
typing lemmas used by the model (k40d's `kmvibtyp`, k43g's `kmvcbtyp`, k43e's
`kmvrbtyp`, k45f's `kmiotrf`) are collected and sorted by the variables
they mention: none of `S`, `J`, `E` (`L0`), the former `E` only (`LE`),
the level valuation `S` and `E` (`LSE`), the constructor `J` only (`LJ`),
`S` and `J` (`LSJ`); a leaf about the constructor's owner `O ( J )` that is
an instance of a per-former leaf is not repeated in `LJ`, it is derived by
`rsp` at the owner. The per-former leaves are quantified over a fresh
variable, the per-constructor ones over `j`, the level ones over `l'`
(`PERE`, `PERJ`, `SEMSR`). `kmindir`, `kmindcr`, `kmindrr`, `kmindlr` give
the entries of the formers, the constructors, the recursors and the iota
rules at an assignment `U` with the block's values, and `kmindmodr` makes
`U` a model of the extended environment `EXTM` when it agrees with a model
`T` of `E` on `dom ( 1st ` E )`.

`kmindur` builds such an assignment in three stages, each changing the
previous one at an injective family of fresh names (`kmupdi`, `kmupdc`,
`kmupdr`): the formers' names get `KMvi` at `T` (`U0`), the constructors'
names `KMvc` at `U0` (`U1`), the recursors' names `KMvrb` at `U1` (`UU`).
A value computed at an earlier stage equals the one at `UU` because the
later stages change only names outside those the types mention: the
constructors' types mention the old names `Y` and the formers' names
(`NMCR`, names in `YI`), the recursors' types also the constructors' names
(`YC`); `kmvcbnm` and `kmvrbnm` then give the equalities (the shape
condition `SPKA` is moved to the larger name set by `kmspkm`). The
semantic hypotheses that mention the assignment are stated for every
assignment that agrees with `T` on `Y` and gives the formers their values
(`HSEM`), the others at every level valuation (`SEMT`). `kmindexr`: the
environment extended by a block that meets these hypotheses has a model;
`kmindscpr`: it is scoped, every new type, rule side and rule type
mentioning only names in `YR` (the old names and the block's three
families of names), which lie in the extended environment's domain (k46's
lemmas at `YR`).

Next: the discharge of the semantic hypotheses (`PEREX`, `PERJX`, `SEMT`,
`HSEM`) from the admissibility conditions (k34-k36), and the environments
with mutual blocks (k37).

## Plan for the discharge (k49-k52)

The semantic leaves of `kmindexr`'s context correspond one to one to 4b's
(k33b's `LS0`, `LSU`, `LSJ`), stated per former `E` instead of for the one
former:

* `LSE0` (`SEMT`, at every level valuation, per former): (0) every former's
  sort has the value of former `(/)`'s sort (new: Lean requires one result
  universe for the block); (1) the universe bound of the constructor fields
  (`kg4b`); (2) at most one coherent tree per root when the block is a
  `Prop` with large elimination (`khleb`); (3) the former's body as a
  function (`kmfibfd`, k40f, no admissibility needed).
* `LSEU` (in `HSEM`, at every assignment `U` that agrees with `T` and gives
  the formers their values, per former, at its parameter valuations): the
  ports of k36c's `klsua`-`klsus` (one leaf more: the constructors' values
  are quantified over every constructor, not only those of `E`).
* `LSJU` (in `HSEM`, per constructor): the ports of k36b's `klsja`-`klsjc`
  (`kmsnr`, `kmrecz`, `kmsrx` in k49, `kmsrc` and the typing of the index
  arguments from derivable judgments).

Leaf (2) is discharged without porting k35f: Lean's kernel allows large
elimination for a block of more than one former only when the result level
is never zero (`elim_only_at_universe_zero`), so the mutual admissibility
conditions `ADMM` require `-. L = (/)` to imply that the sort's value is
nonempty at every level valuation, which makes (2) vacuous. Leaf (0) comes
from `ADMM` requiring the formers' sort expressions to be equal.

Modules: k49 (k34d-k34e: `kmsnr`, `kmrpss`, `kmrecz`, `kmsrx`), k50 (k35a,
k35b, k35d, k35e: the derived expression facts, `KMut` as a model of `E`
with the formers added, `kmg4b`, the recursive fields' domains at `KMut`),
k51 (k36: assembly, `kmindexar`), k52 (k37: `ADMM`, the environments with
mutual blocks and their consistency).

Most 4b lemmas are stated per constructor `J` and per recursive field `K`;
in 4c the former of `J` and the target of `K` become tags `d_J`, `e_K`,
and the single motive becomes `motive_{d_J}` / `motive_{e_K}`. The
generators of k23-k38 are to be generalized in that way rather than
rewritten.

## M5 progress (k49-k52): the discharge and the environments

k49-k51 follow the plan above. `kmindexar` (k51c) proves that the
environment extended by a mutual block has a model from `KMADM` (the leaves
of `kmindexr` without the semantic hypotheses `SEMT`, `HSEM`, plus the new
level leaves `SORTEQ`, `UBF0`, `UBR0`, `LGE` and the per-constructor leaves
of k51b); `kmls0` gives `SEMT`, `kmlsx` gives `HSEM`.

k52 ports k35a and k37. `ADMM` is `KMADM` without the model `T KMod E`,
the scoping `E e. KScp`, `dom ( 1st ` E ) e. ~P _om` (from `E e. EV`) and
the expression facts that k52b derives from the other leaves, plus
`(/) e. dom ( 1st ` D )` (the block has a former, as in Lean): `kmmkall`
(the induction hypotheses, `MKALL`, from the first part of `kmclmnr`),
`kmrtgx` (the minor premises `GG2`, the motives `GH2` and former `(/)`'s
type at the motives' levels with its parameter binders, from `kmclrtr` at
former `(/)`), `kmperex` (the per-former leaves `PEREX` from those without
the recursor type's facts, which `kmclrtr` and `kmrtgsh` give at every
former). This takes `ADMM` from about 210,000 to about 35,000 characters.

One variable clash needed care. `CLEf ( EXTM )` binds `d`, `e`, `f`, `s`,
`v`, and `EXTM` binds `e` (the formers' ranges) and `j` (the constructors'
ranges). Metamath's `$d` conditions are about occurrences, bound or free,
so neither `ralrimivvva` (the bound variables must not occur in the
hypotheses, which quantify over `e`) nor the equality theorems for
`z = EXTM` under `A. e` apply. `kmextclr` therefore concludes `CLEq ( EXTM )`,
the same statement with bound variables outside every term involved, and
`kmenvestep` reads membership in `YC` through `kclecbq` ( `CLEf ( z ) <->
CLEq ( z )` at a setvar `z`, then `rabbii` ) and through `cbvrabv` for the
bound `e` of `PGS`.

`KEnvE` ( `df-kenve` ) is the intersection of the subsets of `EV` that are
closed under the steps of `KEnvD` and under admissible mutual blocks;
`kenvess` shows the scoped environments with a model and closed entries
form such a set (`kyccl`, `kenvdstep`, `kmenvestep`), which gives
`kenveind` and `kenvecons`. The recursor names `r0` of a mutual block are a
function from formers to names, so `INDM` quantifies over all `r0`, not
over `_om` as `INDR` does.

## M6: ADMM on a real block (k53)

`kadmq` evaluates `ADMM` at Lean's block `Q1`, `Q2` (both in `Prop`, no
parameters, no indices, no large elimination; `Q1.a : Q1`,
`Q1.b : Q2 -> Q1`, `Q2.c : Q1 -> Q2`) at the prelude, with names 16-22.
The encoding is k39b's `enc_block` of the export with k38's two changes of
notation: the maps bind `y` (`kmrpval` and `ktgval` keep `D` distinct from
`x`), and the formers' level lists inside the constructor types are written
`( z e. _om |-> <. 4o , z >. )` (the block has no level parameters, so this
and the export's list denote the same Lean term). k38's evaluator is
extended by `KMrp`, `KTg` (unfolded by `ktgval`, then the `seqom`), the
number of applications along a spine (`knapval`, through `cbvrabv`), `KSb`
on numerals, name sets built from unions, differences, singletons and
ranges of maps on numerals (membership by `elun`, `eldif`, `elsn`,
`elrnmpt`; inclusion in `_om` by `unss`, `difss`, `snssi`, `rnmptss`),
the disjointness of the prelude's names from the formers' names (`disjr`,
`ralrnmptw`), and the formers' entries in the environment with the formers
added (`elrnmpt`), which the constant rule `kdrconstdf` needs for the
fields' universe bounds. `kenveq` and `kconsq` follow by `kenveadd` and
`kenvecons` from `KPrl e. KEnvE` (`kenvbpre`, `kenvbc`, `kenvcd`,
`kenvde`).
