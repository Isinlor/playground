# lean-setmm: proving Lean 4 consistent, in Metamath

In one sentence: the goal is a proof, checked by Metamath from the axioms of
set theory, that Lean 4's logic with its three standard axioms cannot prove
`False`. Most of Lean 4 is covered so far; the main gap is nested inductive
types with parameters (see [What is not done yet](#what-is-not-done-yet)).

The first part of this file explains the goal and the state of the project
in plain terms. The [Reference](#reference) part after it states the
theorems, the encodings and the rules in full.

## The goal

[Lean 4](https://lean-lang.org/) is a proof assistant. People write
mathematical proofs and programs in it, and Lean's kernel checks every proof
against a fixed set of typing rules. On top of those rules Lean's logic has
three axioms:

* `propext`: two propositions that imply each other are equal;
* `Quot.sound`: in a quotient type, related elements are equal;
* `Classical.choice`: from a proof that a type is nonempty, you get an
  element of it.

A theorem checked by Lean is only as reliable as these rules and axioms. If
they were inconsistent, some term would have type `False`, Lean would then
accept a proof of any statement whatsoever, and a Lean-checked theorem would
tell you nothing.

The goal of the project is a proof that this cannot happen:

> No closed term has type `False` in any environment that Lean's rules
> admit, with `propext`, `Quot.sound` and `Classical.choice` assumed.

Here `False` is written as `forall A : Prop, A` (a proof of it proves every
proposition), and an *environment* is the list of declarations (definitions,
inductive types, axioms) that Lean has accepted so far.

The proof is written in [Metamath](https://us.metamath.org/) on top of
[set.mm](https://github.com/metamath/set.mm), Metamath's main library of
mathematics. Its foundation is ZFC set theory plus the Tarski-Grothendieck
axiom, which provides the very large sets (Grothendieck universes) needed to
model Lean's hierarchy of types `Type 0 : Type 1 : Type 2 : ...`.

## Why prove it outside Lean

* A consistency proof carried out inside Lean is circular: if Lean were
  inconsistent, it could prove any statement, its own consistency included.
* Metamath proofs are checked by small programs that share nothing with
  Lean: `metamath` (written in C) and `metamath-knife` (written in Rust).
  Anyone can rerun them on `lean.mm`.
* The existing paper proof (Carneiro's 2019 thesis) is about Lean 3. It does
  not cover two features of Lean 4: nested inductive types (for example a
  tree whose children are a `List` of trees) and eta for structures.
* The other mechanized results (con-leche, Bresolin and Mamino's comparison
  of Lean with ZFC, Lean4Lean) are written in Lean. They serve here as
  cross-checks, never as steps of the argument. Lean4Lean's soundness proof
  is also not finished.

## How the proof works

It is the standard way to show that a logic is consistent: build a model in
which every rule holds and `False` does not.

1. **Build a model in set theory.** Each Lean type is interpreted as a set
   and each term as an element of it. `Prop` is interpreted as the
   two-element set {false, true} = {∅, {∅}}, so all proofs of a proposition
   are the same object (proof irrelevance). `Type 0`, `Type 1`, ... are
   interpreted as Grothendieck universes. `False` is interpreted as the
   empty set. This follows Werner's and Miquel and Werner's set-theoretic
   models of type theory.
2. **Write Lean's rules down as a definition.** Terms are encoded as sets
   (de Bruijn indices, one tag per kind of term), and the typing rules
   define the class of derivable judgments: `G |- t : A` (in context `G`,
   term `t` has type `A`) and `G |- t == u : A` (`t` and `u` are
   definitionally equal).
3. **Prove soundness.** Every derivable judgment is true in the model
   (`ldersound`, `ksound`). This is most of the work: one lemma per rule,
   and for each kind of inductive type, a construction of the type, its
   constructors and its recursor in the model.
4. **Conclude consistency.** If a term `t` had type `False`, soundness would
   put the value of `t` in the empty set, which is impossible. The three
   axioms are true in the model, so assuming them changes nothing.

The model interprets terms directly, not typing derivations. So the proof
does not need the "unique typing" theorem that Carneiro's construction
depends on, whose informal proof is the least certain part of the paper
argument.

## Two versions of the result

`lean.mm` contains two formalizations of Lean's rules, each proved
consistent.

| | Version 1: layers 1-3 (`l*` files) | Version 2: the Lean4Lean layer (`k*` files) |
|---|---|---|
| Rules | 124 rules written for this project, with explicit substitutions | Lean4Lean's typing judgment `VEnv.IsDefEq` (13 rules, plus 2 for looking up a variable in the context), transcribed rule for rule |
| Inductive types | a fixed list built into the rules: `Eq`, `Nonempty`, `Quot`, `W`, `PSigma`, `PSum`, `ULift`, `False`, `Acc`, `Iff` | declared in the environment and checked the way Lean's kernel checks them |
| Universe levels | concrete numbers | level variables (universe polymorphism) |
| Main theorems | `lconsistent`, `lconsax`, `lconsax3w` | `kconsistent`, `kenvacons` ... `kenvhcons` |

Version 1 follows Carneiro's reduction: in Lean 3 every inductive type can be
built from W-types and a short fixed list of inductive types, so by his paper
argument the consistency of a system with only those types gives the
consistency of Lean 3.

Version 2 is closer to Lean 4 as it is used.
[Lean4Lean](https://github.com/digama0/lean4lean) is Carneiro's formal
description of Lean 4's kernel, written in Lean; the `k*` files transcribe it.
The theorems then quantify over environments built by the same steps a real
Lean development takes: definitions, inductive types, structures, and so on.
Lean4Lean does not yet state rules for inductive types, so those follow the
kernel's code (ported in Lean4Lean's `Inductive/Add.lean`) and Carneiro's
thesis.

## How far it has got

Version 2 proves consistency for a sequence of classes of environments.
The first three admit only definitions and opaque declarations and differ in
where they start and in what they ask of a definition. From `KEnvB` on, each
class contains the previous one and admits one more kind of declaration. For
most steps, a real declaration from Lean is encoded and proved to belong to
the class.

| Class | Consistency theorem | Environments built by | Checked on |
|---|---|---|---|
| `KEnv` | `kenvcons` | definitions and opaque declarations, starting from the empty environment | |
| `KEnvA` | `kenvacons` | the same, starting from Lean's prelude: `Eq`, `Iff`, `Nonempty`, `Quot` and the three axioms with their exact types | the prelude's types against Lean 4.36.0's output, symbol for symbol |
| `KEnvB` | `kenvbcons` | the same, asking of a definition only what Lean4Lean asks (a fresh name, a body of the stated type); `KEnvA` also assumed that the body is closed and uses only declared names, `KEnvB` proves it | |
| `KEnvC` | `kenvccons` | + inductive types without recursive fields (like `Bool`, `Or`, `Exists`) | `True` (`kconstrue`) |
| `KEnvD` | `kenvdcons` | + inductive types with recursive fields (like `Nat`, `List`) | `Nat` (`kconsnat`) |
| `KEnvE` | `kenvecons` | + mutual inductive types | a block of two mutual types exported from Lean (`kconsq`) |
| `KEnvF` | `kenvfcons` | + structures, with projections and structure eta | `PUnit` (`kconspunit`) |
| `KEnvG` | `kenvgcons` | + nested inductive types through a non-recursive container | `Option`, then `inductive T \| node : Option T -> T` (`kconsopt`, `kconsnest`) |
| `KEnvH` | `kenvhcons` | + nested inductive types through a recursive container or a structure | `List`, `Array`, then `inductive T \| node : Array T -> T`, nested the way Lean's `Lean.Syntax` is (`kconslist`, `kconsnl`, `kconsarr`, `kconsna`) |

## What is not done yet

* **Nested inductive types with parameters**, such as
  `inductive Tree (a : Type) | node : a -> List (Tree a) -> Tree a`, and
  nested types whose container is a mutual block. The case with one
  parameter is in progress (`k103`-`k107`).
* **A proof that the rules match Lean's kernel.** The match is checked by
  reading the sources side by side and by comparing with Lean's own exported
  output: the prelude, the recursors of the inductive types in Lean's core
  library `Init` (in Python), and six declarations (in Metamath). Proofs
  exported from Lean are not replayed through the formal rules.
* **Small differences in the checks on inductive declarations.** A few
  admissibility conditions are stricter than the kernel's (for example,
  parameter types must be syntactically equal, where the kernel accepts
  definitionally equal ones). All 604 single, non-nested inductive types in
  Lean 4.36.0's `Init` pass them.
* **Version 1 only:** universe levels are numbers; there is no `let`, no
  literals and no definitions; and set.mm's complex-number axioms enter
  through numerals used as syntax tags.

The full list is under [Not covered](#not-covered). The roadmap and the
status of each step are in [`TODO.md`](TODO.md).

## What you have to trust

* The axioms of set.mm: ZFC plus Tarski-Grothendieck (and set.mm's
  complex-number axioms, in version 1 only).
* The Metamath checkers `metamath` and `metamath-knife`.
* The definitions in `lean.mm`. Every new axiom-like statement (`$a`) is
  either syntax or the definition of a new symbol, and `defcheck.py` checks
  that each definition has a form that adds nothing new about old symbols.
  This part has failed once: until 2026-11-30, 123 generated definitions
  lacked distinct-variable conditions (`$d`) and `lean.mm` could prove
  falsity. An external review found it, and it is fixed.
* That the rules, as defined, describe what Lean's kernel does (see above).

Not trusted: the Python and Rust generators and tools (a bug in them
produces a proof that fails to check, never a wrong theorem), and Lean
itself.

## Verify or rebuild

`lean.mm` is 116 MB, over GitHub's file size limit, so this repository
stores it compressed as `lean.mm.xz`. From this folder:

    xz -dk lean.mm.xz
    metamath-knife --verify lean.mm
    metamath "read lean.mm" "verify proof *" exit

`lean.mm` loads `set.mm` from the same folder.

To rebuild `lean.mm` from its sources, run `sh build.sh`. It needs Python 3
and about 16 GB of free disk, uses the Rust version of the tools in `rust/`
when `cargo` is installed, and writes a file byte-identical to the shipped
one.

## What is in this folder

| Files | Contents |
|---|---|
| `lean.mm.xz` | the result: the Metamath database (unpacks to `lean.mm`), which includes `set.mm` and adds 3069 theorems |
| `set.mm` | Metamath's set theory library at the pinned commit |
| `build.sh` | rebuilds `lean.mm` from the sources and runs the checks |
| `l*.src`, `l*.msrc`, `gen*.py`, `rules_ext*.py`, `l9y.py` | version 1: proof sources (`.msrc` files use macros and are expanded to `.src`) and generators of the rules |
| `k*.py` | version 2: Python programs that write the proofs of stages `k1`-`k107`; `k<N>spec.py` writes stage N from its parts `k<N>a.py`, `k<N>b.py`, ... |
| `tool/`, `rust/`, `wrapmm.py` | the compiler that turns proof sources into Metamath proofs and can search for lemmas (in Python, and the same in Rust) |
| `defcheck.py` | the check on definitions |
| `lexp.py`, `recgen.py`, `initadm.py`, `initcheck.sh`, `ksmoke.py`, `*.ndjson`, `*.lean`, `INDS.ndjson.xz` | comparisons with declarations exported from Lean 4.36.0 |
| `TODO.md` | goal, motivation, roadmap and status |
| `DESIGN4a.md` ... `DESIGN4e.md` | design notes for inductive types: non-recursive (a), recursive (b), mutual (c), nested (d), structures and projections (e) |

## Terms used in the reference

* **Judgment**: a statement of the type system, such as `G |- t : A`.
* **Context**: the local variables and hypotheses `G` a judgment is made in.
* **Environment**: the global declarations (constants, inductive types,
  axioms) that terms can refer to.
* **Recursor**: the elimination principle Lean generates for an inductive
  type (such as `Nat.rec`); **iota rule**: its computation rule on a
  constructor.
* **Admissibility**: the conditions the kernel checks before it accepts an
  inductive declaration (fresh names, positivity, universe bounds, ...).
* **Prelude**: the declarations every environment starts with here: `Eq`,
  `Iff`, `Nonempty`, `Quot` and the three axioms.
* **Export**: Lean's machine-readable dump of an environment
  (`lean4export` NDJSON), used to compare the transcription with Lean.
* **Layer / stage**: a group of source files; `l1`-`l9` build version 1,
  `k1`-`k107` build version 2.
* In Metamath, `$a` introduces an axiom or definition, `$p` a proved
  theorem, and `$d` requires two variables to be distinct.

# Reference

## Overview of `lean.mm`

`lean.mm` includes `set.mm` (commit 806509385370b29fe8b1723804777ac21b1ce194)
and adds 3069 theorems. Every new `$a` statement is a syntax declaration or a
definition of a fresh constant. `build.sh` checks the definitions with
`defcheck.py` (from an external review): the left side is one new
constructor applied to distinct variables, the right side uses only earlier
constructors, and every dummy variable is a bound setvar with a `$d` against
every other variable of the definition. Axioms used: ZFC plus
Tarski-Grothendieck (set.mm's `ax-groth`), plus set.mm's complex-number
axioms, which enter only in layers 1-3, through numerals like `; 1 0` used
as syntax tags (the layer-k main theorems do not use them).

Correction (2026-11-30): earlier versions generated the 123 rule-class
definitions `df-lr*` and `df-lder` without `$d` conditions on their bound
variables, so instances identifying two of them were further axioms and
`lean.mm` proved `F.` (found by an external review, with a 40-step
derivation). `gen7.py` now emits the `$d` conditions; no proof used an
unintended instance, so every theorem statement is unchanged.

This folder is self-contained: `lean.mm` includes `set.mm`, which ships next
to it (set.mm commit 806509385370b29fe8b1723804777ac21b1ce194, sha256
9c4bcad276eab5f8b17b231a4543cfe185c19c95cfb7940780dd1de265610c12).

Verify, from this folder:

    metamath-knife --verify lean.mm
    metamath "read lean.mm" "verify proof *" exit

Rebuild from sources: `sh build.sh` (Python 3; with `cargo` on the PATH the
worksheet compiler and the expander run as the Rust program in `rust/`, which
writes the same files, and `MMRS_PYTHON=1 sh build.sh` uses the Python tools). It regenerates
`lean.mm` from the `*.src`, `*.msrc` and `gen*.py` files; the result is
byte-identical to the shipped `lean.mm`. The first run caches a parse of
set.mm in `tool/`. The worksheet compiler `tool/mmtool.py` can search for
lemmas (step label `?`, or `LABEL ?` to choose a lemma's premises);
`tool/applyfix.py` writes found steps back into the sources, so the shipped
sources build without any search. The roadmap is in `TODO.md`.

## Main theorems

* `ldersound`   `LDer C_ LV`: every derivable judgment is valid in the model.
* `lconsisg`    In any context with an environment in the model, no term is
                derivably a proof of `forall A : Prop, A`.
* `lconsistent` `forall A : Prop, A` is derivably a proposition in the empty
                context, and no term is derivably a proof of it.
* `lconsax`     For every context `g e. LAx` (any finite list of the three
                axioms, at any universe levels), no term is derivably a
                proof of `forall A : Prop, A` in `g`.
* `lconsax3`    The same, for the context
                `propext, Quot.sound.{k}, Classical.choice.{k}`, every
                `k e. _om`.
* `lconsax3w`   That context is derivable (`[[JCTX G3]] e. LDer`), and no
                term is derivably a proof of `forall A : Prop, A` in it.
                The axiom encodings have sorts in every derivable context
                (`lpety`, `lqsty`, `lchty`, derivations written by
                `l9y.py`), so the theorem is about well-formed assumptions.

Lean4Lean layer (universe-polymorphic, pure de Bruijn, Lean4Lean's
`VEnv.IsDefEq`; definitions, opaque declarations, the prelude with Eq,
Iff, Nonempty, Quot and the three axioms connected; inductive
declarations with one type former, also with recursive fields, mutual
blocks, structures and nested blocks):

* `ksound`      `( T KMod E -> ( KDer ` E ) C_ { j e. LW | ... } )`: every
                judgment derivable in environment `E` holds in every model
                `T` of `E`.
* `kcons`       In an environment with a model, no term has type
                `forall p : Prop, p` in the empty context.
* `kconsistent` The same for the empty environment.
* `kenvcons`    `( E e. KEnv -> -. ... e. ( KDer ` E ) )`: the same for every
                environment reachable from the empty one by definitions and
                opaque declarations (`KEnv`, closed under both steps by
                `kenv0`, `kenvdef`).
* `kenvacons`   `( E e. KEnvA -> -. ... e. ( KDer ` E ) )`: the same for every
                environment reachable by definitions and opaque declarations
                from a scoped part of the prelude `KPrl` (Eq, Iff, Nonempty
                with recursors and computation rules, Quot as in Lean4Lean,
                propext, Quot.sound, Classical.choice with their exact
                types); `kenvapre`: `KPrl e. KEnvA`.
* `kenvbcons`   `( E e. KEnvB -> -. ... e. ( KDer ` E ) )`: the same for every
                environment built from (a scoped part of) the prelude by
                Lean4Lean's declaration rules alone: a definition or opaque
                declaration `c : a := b` needs `c` fresh and `b : a`
                derivable in the empty context (`VDefVal.WF`). Closedness and
                scope of `a` and `b`, assumed in `KEnvA`, are derived:
                `kderclo` (Lean4Lean's `IsDefEq.closedN'` for the empty
                context, with the analogous statement for constants) and
                `kenvbss` (`KEnvB C_ KEnvA`); `kenvbpre`: `KPrl e. KEnvB`.
* `kenvccons`   `( E e. KEnvC -> -. ... e. ( KDer ` E ) )`: the same for every
                environment built from (a scoped part of) the prelude by
                definitions, opaque declarations and single inductive
                declarations without recursive fields (any number of
                parameters and indices, any universe, both elimination
                regimes) that pass the admissibility checks: fresh distinct
                names, the shapes of the kernel's `checkInductiveTypes` and
                `checkConstructors`, closed types mentioning only declared
                names, derivable universe bounds of the fields, the large
                elimination criterion, derivable typing of the result
                type's index arguments. The extension adds the type former,
                the constructors, the recursor of `mkRecInfos` and the iota
                rules of `mkRecRules`. `kenvbc`: `KEnvB C_ KEnvC`;
                `kenvcadd`: `KEnvC` is closed under the inductive step.
* `kenvdcons`   `( E e. KEnvD -> -. ... e. ( KDer ` E ) )`: the same for every
                environment built by the steps of `KEnvC` and by single
                inductive declarations with recursive fields (any number of
                parameters, indices and constructors, recursive fields with
                binders, strictly positive) that pass the admissibility
                checks `ADMR`: 4a's conditions, the shape of the recursive
                fields (the former applied to the parameters and to index
                arguments over old names), the R1 condition (no field
                domain or index argument depends on an earlier recursive
                field), derivable universe bounds of the fields and of the
                recursive fields' binder domains, derivable typing of the
                index arguments, Lean's elimination criterion. The
                extension adds the type former, the constructors, the
                recursor with induction hypotheses of `mkRecInfos` and the
                iota rules of `mkRecRules`. `kenvcd`: `KEnvC C_ KEnvD`;
                `kenvdadd`, `kenvdadda`: `KEnvD` is closed under both
                inductive steps.
* `kenvecons`   `( E e. KEnvE -> -. ... e. ( KDer ` E ) )`: the same for every
                environment built by the steps of `KEnvD` and by mutual
                blocks (several type formers with common parameters, each
                with its own indices; constructors whose recursive fields
                target any former of the block) that pass the admissibility
                checks `ADMM`: fresh distinct names for the formers,
                constructors and recursors, the shapes of the formers,
                constructors and recursive fields, closed types mentioning
                only declared names and the block's names, the formers'
                sorts equal (Lean's single result universe), the universe
                bounds of the fields, large elimination only for a sort that
                is never `Prop` (Lean's `elim_only_at_universe_zero` for
                blocks of several formers), the typing of the index
                arguments, a nonempty block. As for `ADMR`, the expression
                facts about the induction hypotheses, minor premises,
                motives and recursor types are derived, not assumed
                (`kmmkall`, `kmrtgx`, `kmperex`).
                `kenvde`: `KEnvD C_ KEnvE`; `kenveadd`, `kenveaddr`,
                `kenveadda`: `KEnvE` is closed under the three inductive
                steps. `ADMM` is not yet checked on a real mutual block
                (k38 does that for `ADMR` and Nat).
* `kenvfcons`   `( E e. KEnvF -> -. ... e. ( KDer ` E ) )`: the same for every
                environment built by the steps of `KEnvE` and by structure
                declarations that pass the admissibility checks `ADMS`
                (4a's checks for the inductive type, one constructor, no
                indices, a sort that is not syntactically `Prop`, and
                distinct projection names not declared after the type).
                The extension adds, besides 4a's type former, constructor,
                recursor and iota rule, one constant per field (the
                projection, with type
                `forall params ( s : S params ) , F_k [ p_j params s / field_j ]`),
                the projection reduction entries
                `p_k params ( mk params fields ) == field_k` and the eta
                entry `s == mk params ( p_0 params s ) ...`, which for a
                structure without fields is Lean's unit-like rule.
                `kenvef`: `KEnvE C_ KEnvF`; `kenvfadd`, `kenvfadde`,
                `kenvfaddr`, `kenvfadda`: `KEnvF` is closed under the four
                kinds of declarations.
* `kenvgcons`   `( <. E , B >. e. KEnvG -> -. ... e. ( KDer ` E ) )`: the same
                for every environment built by the steps of `KEnvF` and by
                nested inductive declarations, each environment paired
                with a record `B` of declared blocks (inductive
                declarations with one type former that recorded their
                block). A nested declaration is admitted when its auxiliary
                mutual block passes `ADMM` and the nested data pass the
                checks `ADMNG` (the auxiliary formers' recorded blocks in
                the record, with their levels and arguments; the
                constructor templates, recursive-field maps and
                occurrence conditions of `gen4d.py`); the extension adds
                the original formers and constructors, the recursors
                restored by `KRst` from the auxiliary block's recursors
                and the restored iota rules. `kenvfg`: `KEnvF` with the
                empty record is in `KEnvG`; `kenvgadd*`: `KEnvG` is closed
                under the eight kinds of declarations (with
                `kenvgadd4ar` recording a block). `kconsopt`: the
                prelude extended by Lean's `Option` with its block recorded
                (`kenvgopt`, from `kadmopt`, the first admissibility proof
                for a declaration with a universe parameter and a
                parameter). `kconsnest`: the nested declaration
                `inductive T | node : Option T -> T` through it (k89b).
* `kenvhcons`   `( <. <. E , B >. , Q >. e. KEnvH -> -. ... e. ( KDer ` E ) )`:
                the same for every environment built by the steps of
                `KEnvG`, by single inductive declarations with recursive
                fields that record their block in a second record `Q`
                (Step 4b blocks), by structures that record their block
                in `B` (k102a), and by nested declarations whose
                auxiliary formers' blocks are recorded Step 4a blocks (in
                `B`) or Step 4b blocks (in `Q`, the formers in a set `K`):
                `ADMNGW` asks the syntactic checks of `ADMNG` and the
                blocks in the records; what the model needs of a Step 4b
                container comes from its record. `kenvgh`: `KEnvG` with
                the empty `Q` is in `KEnvH`; `kenvhadd*`: closure under the
                eleven kinds of declarations. `kconslist`: the prelude
                extended by Lean's `List`, its block recorded (k91f);
                `kconsnl`: the nested declaration
                `inductive T | node : List T -> T` through it (k101d).
                `kconsarr`: List's environment extended by Lean's
                structure `Array`, its block recorded (k102b); `kconsna`:
                the nested declaration `inductive T | node : Array T -> T`
                through it, nested as Init's `Lean.Syntax` (k102c).
* `kconstrue`   The prelude extended by Lean's `True` is in `KEnvC`
                (`kenvctrue`, from `kadmtrue`: the admissibility clause holds
                for the encoded declaration) and so is consistent.
* `kconsnat`    The prelude extended by Lean's `Nat` (from the export, with
                the recursor `Nat.rec` and its two iota rules) is in `KEnvD`
                (`kenvdnat`, from `kadmnat`: all 37 conditions of `ADMR` hold
                for the encoded declaration) and so is consistent.
* `kconsq`      The prelude extended by Lean's mutual block `Q1`, `Q2` (from
                the export, with both recursors and the three iota rules) is
                in `KEnvE` (`kenveq`, from `kadmq`: all 42 conditions of
                `ADMM` hold for the encoded block) and so is consistent.
* `kconspunit`  The prelude extended by Lean's `PUnit` (from the export, a
                structure-like type with large elimination), with its eta
                entry, is in `KEnvF` (`kenvfpunit`, from `kadmpunit`: `ADMS`
                holds for the encoded declaration with no projection names)
                and so is consistent.
* `kdr*`        Each of the 15 rules (Lean4Lean's 13 `IsDefEq` rules and 2
                `Lookup` rules) as a derivation lemma for `( KDer ` E )`,
                without the `e. LW` guards of `df-kder`.

Statements are printed with the syntax fully expanded into tagged sets. The
generator sources (`*.msrc`) write them with macros, e.g.

    lconsax  |- ( g e. LAx -> -. [[JTY g e [[FALSE]]]] e. LDer )
    FALSE  = [[PI [[SORT (/)]] [[Q]]]]                       forall A : Prop, A

## What has to be trusted

The Python generators and the worksheet compiler are not trusted: a bug in
them gives a proof that fails to verify, never a wrong theorem. What the
checkers do not check is the `$a` statements: syntax declarations, which add
no theorems, and definitions, which are conservative when they are
well-formed. `defcheck.py` checks the latter mechanically (it reads
metamath-knife's parse trees, so `build.sh` runs it when `metamath-knife` is
on the path). What remains is reading: that the definitions and the rule
system say what the comments claim, and, for the Lean4Lean layer, that they
match Lean's kernel (see "Not covered").

## Syntax

De Bruijn terms with explicit substitutions, encoded as `<. tag , data >.`:
0 nil context, 1 context extension, 2..4 identity/weakening/composition of
substitutions and extension `<s,t>`, 5 `q` (last variable), 6 `t[s]`,
7 `Sort n`, 8 `Pi A B`, 9 `fun`, 10 application. Extension formers use tag
`CC` with a subtag: `Eq t u`, `Eq.refl t`, `Nonempty a`, `Nonempty.intro u`,
`Nonempty.rec f h`, `cast m h`, `Quot a c`, `Quot.mk a c t`,
`Quot.lift f q`, `Quot.ind k q`, `W a b`, `W.mk x f`, `W.rec h w`,
`PSigma a b`, `PSigma.mk j e`, `PSigma.rec h t`, `PSum a b`, `PSum.inl j`,
`PSum.inr j`, `PSum.rec h e t`, `ULift a`, `ULift.up j`, `ULift.rec h t`,
`False`, `False.rec c t`, `Acc a r x`, `Acc.intro x h`, `Acc.rec a r h x`,
`Iff a b`, `Iff.intro m u`, `Iff.rec h t`.

## The rule system (124 rules)

Notation: `G.A` context extension, `q` last variable, `p` weakening,
`t[s]` explicit substitution, `<s,t>` substitution extension, levels are
natural numbers, `Prop = Sort 0`.

Core (32, `gen7.py`, `rules_extra.py`):
contexts and substitutions (cnil, ccons, sid, swk, scomp, sext); typing
(tvar, tsub, tsort `Sort n : Sort (n+1)`, tpi with `imax`, tlam, tapp, tconv);
definitional equality (erefl, esym, etrans, econv, ebeta, eeta, epirr
definitional proof irrelevance, congruence for Pi, fun, application and
substitution, and the computation rules of explicit substitution).

Eq, Nonempty, Quot (12, `rules_ext2.py`):

    eqform    G |- a : Sort n, G |- t : a, G |- u : a  ==>  G |- Eq t u : Prop
    eqrefl    G |- t : a  ==>  G |- Eq.refl t : Eq t t
    eqcast    G |- m : c[<id,a>], G |- h : Eq a b  ==>  G |- cast m h : c[<id,b>]
    eqiota    G |- m : c[<id,a>], G |- h : Eq a a  ==>  G |- cast m h == m
    neform    G |- a : Sort n  ==>  G |- Nonempty a : Prop
    neintro   G |- u : a  ==>  G |- Nonempty.intro u : Nonempty a
    nerec     G |- M : Prop, G.a |- f : M[p], G |- h : Nonempty a
                ==>  G |- Nonempty.rec f h : M
    qform     G |- a : Sort n, G |- c : a -> a -> Prop  ==>  G |- Quot a c : Sort n
    qmk       ... G |- t : a  ==>  G |- Quot.mk a c t : Quot a c
    qlift     G |- f : a -> b, G |- e : (respects c f), G |- q : Quot a c
                ==>  G |- Quot.lift f q : b
    qliota    ...  ==>  G |- Quot.lift f (Quot.mk a c t) == f t : b
    qind      G.(Quot a c) |- m : Prop, G.a |- k : m[<p, Quot.mk a c q>],
              G |- q : Quot a c  ==>  G |- Quot.ind k q : m[<id,q>]

Substitution into the extension formers (25, `gen7s.py` writes `rules_ext3.py`):
`(Eq t u)[s] == Eq t[s] u[s]`, and likewise for Nonempty, Quot, Quot.mk,
Quot.lift, cast, W, W.mk, W.rec, the ten PSigma, PSum and ULift formers,
False, False.rec, Acc, Acc.rec, Iff and Iff.rec. (Proof formers such as Eq.refl need no such rule: both
sides are proofs of the same proposition, so `epirr` identifies them.)

W-types (4, `rules_ext4.py`):

    wform   G |- a : Sort m, G |- b : a -> Sort n  ==>  G |- W a b : Sort (max 1 m n)
    wmk     ... G |- x : a, G |- f : b x -> W a b  ==>  G |- W.mk x f : W a b
    wrec    ... G |- c : W a b -> Sort k,
            G |- h : forall (x : a) (f : b x -> W a b) (g : forall y, c (f y)), c (W.mk x f),
            G |- w : W a b  ==>  G |- W.rec h w : c w
    wiota   ... G |- W.rec h (W.mk x f) == h x f (fun y => W.rec h (f y)) : c (W.mk x f)

False, PSigma, PSum, ULift (16, `rules_ext5.py`). All recursors take a
dependent motive into any sort, as Lean's do.

    empform   G ctx  ==>  G |- False : Prop
    emprec    G |- c : False -> Sort k, G |- t : False  ==>  G |- False.rec c t : c t
    sigform   G |- a : Sort m, G |- b : a -> Sort n  ==>  G |- PSigma a b : Sort (max 1 m n)
    sigmk     ... G |- j : a, G |- e : b j  ==>  G |- PSigma.mk j e : PSigma a b
    sigrec    ... G |- c : PSigma a b -> Sort k,
              G |- h : forall (x : a) (y : b x), c (PSigma.mk x y),
              G |- t : PSigma a b  ==>  G |- PSigma.rec h t : c t
    sigiota   ...  ==>  G |- PSigma.rec h (PSigma.mk j e) == h j e : c (PSigma.mk j e)
    sumform   G |- a : Sort m, G |- b : Sort n  ==>  G |- PSum a b : Sort (max 1 m n)
    suminl    ... G |- j : a  ==>  G |- PSum.inl j : PSum a b      (suminr alike)
    sumrec    ... G |- c : PSum a b -> Sort k,
              G |- h : forall x : a, c (inl x), G |- e : forall y : b, c (inr y),
              G |- t : PSum a b  ==>  G |- PSum.rec h e t : c t
    sumiotal  ...  ==>  G |- PSum.rec h e (inl j) == h j : c (inl j)   (sumiotar alike)
    ulform    G |- a : Sort m  ==>  G |- ULift a : Sort (max 1 m l)
    ulup      G |- j : a  ==>  G |- ULift.up j : ULift a
    ulrec     ... G |- c : ULift a -> Sort k, G |- h : forall x : a, c (up x),
              G |- t : ULift a  ==>  G |- ULift.rec h t : c t
    uliota    ...  ==>  G |- ULift.rec h (up j) == h j : c (up j)

`ulform` accepts any sort for `a`, so it also covers `PLift`.

Acc (4, `rules_ext6.py`). `RT a` is `a -> a -> Prop`; the motive is
`c : forall x : a, Acc a r x -> Sort k`; the minor premise has Lean's type
`forall (x : a) (h : forall y, r y x -> Acc a r y),
(forall y (p : r y x), c y (h y p)) -> c x (Acc.intro x h)`.

    accform   G |- a : Sort m, G |- r : RT a, G |- x : a  ==>  G |- Acc a r x : Prop
    accintro  ... G |- h : forall y : a, r y x -> Acc a r y
              ==>  G |- Acc.intro x h : Acc a r x
    accrec    ... G |- c : (motive), G |- h : (minor premise), G |- x : a,
              G |- t : Acc a r x  ==>  G |- Acc.rec a r h x : c x t
    acciota   ... G |- e : forall y : a, r y x -> Acc a r y
              ==>  G |- Acc.rec a r h x == h x e (fun y p => Acc.rec a r h y)
                   : c x (Acc.intro x e)

The recursor term omits the major premise (a proof, so its value carries no
information), and the computation rule fires for any proof `e` that the
predecessors are accessible. This gives more definitional equalities than
Lean's kernel, which reduces `Acc.rec` only on a literal `Acc.intro`; Lean's
derivations translate into this system by dropping the major premise, so
consistency here implies consistency of the Lean rules.

Iff (4, `rules_ext9.py`). Iff is a structure in Prop whose fields are
propositions, so Lean lets its recursor eliminate into any sort.

    iffform   G |- a : Prop, G |- b : Prop  ==>  G |- Iff a b : Prop
    iffintro  ... G |- m : a -> b, G |- u : b -> a  ==>  G |- Iff.intro m u : Iff a b
    iffrec    ... G |- c : Iff a b -> Sort k,
              G |- h : forall (m : a -> b) (u : b -> a), c (Iff.intro m u),
              G |- t : Iff a b  ==>  G |- Iff.rec h t : c t
    iffiota   ...  ==>  G |- Iff.rec h (Iff.intro m u) == h m u : c (Iff.intro m u)

Dependent eliminators (3, `rules_ext8.py`): Lean's `Eq.rec` with a motive
`c : forall b : a, Eq t b -> Sort k`, as a second typing of `cast m h`
(`eqdrec`), with its computation rule on `Eq.refl` (`eqdiota`); and
`Nonempty.rec` with a motive `c : Nonempty a -> Prop` (`nedrec`).

Congruence for the extension formers (24, `gen7s.py` writes `rules_ext7.py`):
for each former `X` with arguments `a1 .. an`, from `G |- ai == ai' : Ti`
and `G |- X : b` infer `G |- X == X' : b`. Proof formers (Eq.refl,
Nonempty.intro, Acc.intro, ...) need none: `epirr` identifies proofs of the
same proposition.

## The axioms (`l9x.msrc`)

    TPE    = forall a b : Prop, Iff a b -> Eq a b
    TQS(k) = forall (A : Sort k) (r : A -> A -> Prop) (x y : A),
               r x y -> Eq (Quot.mk A r x) (Quot.mk A r y)
    TCH(k) = forall (A : Sort k), Nonempty A -> A

`LAx` is the least class containing the empty context and closed under
extension by `TPE`, `TQS(k)`, `TCH(k)` for `k e. _om`. Each type is inhabited
in the model (`lpeinh`, `lqsinh`, `lchinh`), so every context in `LAx` has an
environment (`laxne`), and `lconsisg` gives `lconsax`.

## Layers

* l1-l4: the semantic model (Miquel-Werner trace encoding; Prop = 2o, higher
  sorts are Grothendieck universes above _om). Typing rules, beta, eta, proof
  irrelevance, Eq, Nonempty, quotients, and the three axioms hold.
* l4w, l4w2: W-types in the model. A code is a set of entries: the root entry
  `<(/), a>` and the children's entries tagged with `1o` and paired with
  their branch, so codes lie in a set built from the labels and branches by
  recursion over _om, and the W-type is in the universe of its arguments
  (`lwtu`). Constructor (`lwtcl`), induction (`lwtind`), inversion,
  well-foundedness of the subtree relation (`lwtfr`), the recursor by
  well-founded recursion (`lwrval`), its equation (`lwreq`) and its typing
  (`lwrcl`).
* l5, l5x: syntax as tagged sets; interpretation `LI` by well-founded
  recursion; meanings of the extension formers (`LSx`, quotient operations
  `LQe`, `LQt`, `LQm`).
* l6, l6x: judgment validity `LV`, environments, evaluation lemmas.
* l6w: W-rule helpers, including the value of the minor-premise type of the
  recursor (`levwrecty`).
* l6s: PSigma, PSum, ULift and False in the model. `PSigma a b` is the set of
  pairs `<x, y>` with `y e. ( b " { x } )`, `PSum a b` is
  `( { (/) } X. a ) u. ( { 1o } X. b )`, `ULift` is the identity (the
  model's universes are cumulative), and `False` is `(/)`. Both sums lie in
  the sort `max 1 m n` (`lsigsort`, `lsumsort`, via `lsortmax`); recursor
  typing (`lsigrec`, `lsumrec`) and evaluation of the new terms.
* l4a: the accessible part `( A LAc F )` of the relation given by a model
  function `F` into Prop (the least subset closed under "all predecessors
  are in it"), its closure, induction, inversion (`lacinv`) and
  well-foundedness (`lacfr`); the recursor `LAr` by well-founded recursion
  on the accessible part, its equation (`lareq`) and its typing for a
  motive depending on the element and the proof (`larcl`).
* l6a: evaluation of the Acc formers and of the types in their rules,
  including the minor premise type (`levamin`).
* l6i: function types between propositions (`levfun`, `lpropimp`) and the
  minor premise type of the Iff recursor.
* l7 (l7, l7x, l7y, l7z, l7w, l7s, l7a, l7c, l7e, l7i): one semantic
  soundness lemma per rule (`lsem*`); l7z (substitution) and l7c
  (congruence) are generated.
* l8 (generated): rule classes `LR*`, `LRules`, derivability `LDer`,
  soundness, derivation lemmas `lder*`.
* l9: consistency and a derivation of `|- (forall A : Prop, A) : Prop`.
* l9x: the axiom types, `LAx`, `lconsax`, `lconsax3`.
* l9y (generated by `l9y.py`): derivations in `LDer` that the axiom types
  have sorts in every derivable context (`lpety`, `lqsty`, `lchty`) and that
  the context of `lconsax3` is derivable (`lax3ctx`, `lconsax3w`). The
  generator applies the rule lemmas `lder*` with the judgments and levels
  it computes; the checkers check every step.

## The Lean4Lean layer (k1-k26)

Source pinned: Lean4Lean commit 23fd0341e823a332ce5df21a1897c8afcbf34471.
Syntax tags are finite ordinals, so this layer does not use the
complex-number axioms.

* k1: universe levels `<. (/) , (/) >.` (zero), `<. 1o , l >.` (succ),
  `<. 2o , <. a , b >. >.` (max), `<. 3o , <. a , b >. >.` (imax),
  `<. 4o , i >.` (param i); `KLv` (levels with parameters in a set,
  `VLevel.WF`), `KEv` (evaluation under `s : _om --> _om`), `KInL`
  (instantiation by a list, a function from `_om`), `kevinl` (`eval_inst`).
  Recursive definitions are generated by `genk.py` with `frecs` on rank.
* k2: expressions `KEx` (bvar, sort, const, app, lam, forallE tagged
  `(/)` to `5o`), induction schema `kexi`, `KLift` (`liftN`), `KInst`
  (`inst`), `KInsL` (`instL`), `KCl` (`ClosedN`), closure of `KEx` under them.
* k3: the interpretation `( ( KI ` e ) ` <. s , <. rho , eta >. >. )` with
  `rho : _om --> LW` for bound variables (`( rho KCons y )` adds a binder) and
  `eta` giving each constant a value at every level assignment; `kilift`,
  `kiinst`, `kiinsl` (the model commutes with `liftN`, `inst`, `instL`),
  `kilw` (values lie in `LW`).
* k4: contexts `KCtx` (tagged lists) and satisfaction `KSat`.
* k5 (`genkd.py`, `k5cores.py`): `KMod` (models of an environment
  `<. constants , defeqs >.`), `KDer` (Lean4Lean's 13 `IsDefEq` rules and the
  2 `Lookup` rules, rule names as in Lean4Lean), one semantic core `ksem*` per rule,
  `ksound`, `kcons`, `kconsistent`. TODO.md lists where the transcription
  relaxes Lean4Lean's side conditions; each relaxation admits more
  derivations, so consistency here implies consistency of Lean4Lean's
  judgment.
* k6 (`k6a.py`, `k6b.py`, helpers in `kh.py`): locality of the
  interpretation (`kiclo`: a closed expression ignores the bound-variable
  values, `kinmo`: an expression depends only on the constants it mentions,
  tracked by `KNm`); scoped environments `KScp`; `kdefmod` (a model of `E`
  updated at a fresh name by the value of a closed, well-typed, scoped
  definition is a model of the extended environment, with the equation
  `c = value` at the identity level parameters), `kopqmod` (the same
  without the equation); `KEnv` and `kenvcons`. `kmodupd`, `kmodadd1`,
  `kmodadd2` (`k6c.py`) update a model at a fresh name and add entries
  that hold in it, for assembling the model of a prelude.
* k7-k9 (`kpre.py`, `k7spec.py`, `k8spec.py`, `k9spec.py`): the prelude.
  `kpre.py` evaluates `KI` on concrete closed expressions and emits the
  proof. k7: the model `( KPre `` g )` and one lemma `kpt*` per constant
  (its value lies in its type); k8: the computation rules `kpd*`; k9: the
  environment `KPrl`, `kpremod`, `kprlmod`, `kprlscp`, `KEnvA`,
  `kenvacons`. `lexp.py` reads a lean4export file and checks the 16
  prelude types and the three recursor rules against `prelude.ndjson`,
  exported from Lean 4.36.0 (`build.sh` runs the check; 0 differences).
* k10 (`k10spec.py`): `kdr*`, the rules as derivation lemmas.
* k11 (`kind.py`, `k11a.py`-`k11e.py`): ClosedN and constants under
  `liftN`, `inst`, `instL` (`kcllift`, `kclinst`, `kclinsl`, `kclmono`,
  `knmlift`, `knminst`, `knminsl`, `knmss`, by induction on `KEx`);
  well-formed contexts `KCg` (Lean4Lean's `CtxClosed`, with a bound on the
  constants); one core `kcsem*` per rule and `kcsound` (in an environment
  with closed, scoped entries, a judgment in a well-formed context is
  closed below the context's length and mentions only declared constants);
  `kderclo`; the prelude's entries are closed (`kpcl1`, `kpcl2`, by a
  proof-producing evaluator of `KCl`); `KEnvB`, `kenvbss`, `kenvbcons`.
* k12 (`k12spec.py`, `k12tpl.py`): Step 4a syntax. Functions on
  expressions (`KBd`, `KRc`, `KRs`, `KPl`, `KBa`, `KSb`) and the recursor
  type `KRt` and rule right-hand sides `KRh` of an inductive declaration
  without recursive fields. `k12tpl.py` prints both definitions from
  templates and interprets the templates in Python; `recgen.py` (Lean4Lean's
  recursor construction) and `gen4a.py` (its de Bruijn form) are the
  reference. On Lean 4.36.0's Init: `recgen.py` reproduces 604 of 605
  recursors, the templates 546 of 546 non-recursive ones; `build.sh` runs
  all three on `classical_em.ndjson` (the closure of `Classical.em`).
* k13 (`k13a.py`-`k13c.py`, `k13spec.py`): Step 4a, semantics of
  telescopes, the tools for the model of a block (`DESIGN4a.md` describes
  that model). `KXt` (the bound-variable values reached through the first
  `n` binders of an expression) and `KCu` (the iterated lambda of the model
  over them, with a given body); `KAw` (iterated application of the model),
  `KTu` (the tuple of the last `n` values of a valuation), `KAt`
  (application to the components of a tuple). Lemmas, each by induction on
  the number of binders over all expressions and starting valuations
  (class `TInd` in `k13c.py`): `kcutyp` (the iterated lambda lies in the
  product when its body lies in the codomain at every reached valuation),
  `kcuapp` (applied to a reached valuation it gives the body there),
  `krcapp` (the same for any element of a product `KRc`), `kxtsh`, `kxtcmp`
  (shift and composition of reached valuations), `kiba` (value of a spine
  `KBa`), `kipl` (value of `KPl`), `kcutu`, `kattu`, `kculw`, `kbdex`.
* k14 (`k14a.py`-`k14e.py`, `k14spec.py`): Step 4a, telescope facts used to
  type the constructors. `KTl` (the context of the first `k` binder
  domains), `KSp`/`KAg` (function part and arguments of an application
  spine), `KTy` (the type of a head after instantiating `k` binders by the
  arguments, as the kernel's type inference does), `KPv` (a valuation with
  values prepended). `kxtsnoc` (reached valuations through `k + 1` binders),
  `kxtsat` (they satisfy the binder context), `kisp` (value of a spine),
  `kclbd`, `kcldom` (closedness under binders), `kbdinst` (instantiation
  commutes with taking bodies), `kiinsd` (value of an instantiation at
  depth `M`), `kity0`, `kity`: arguments typed by the instantiated domains
  have values forming a valuation reached through the binders of the head's
  type.
* k15 (`k15a.py`-`k15d.py`, `k15spec.py`): Step 4a, the values of an
  inductive declaration's type former and constructors. `KFs` (the tagged
  field tuples whose index arguments evaluate to given indices), `KVi` (the
  type former: the iterated lambda over the former's binders of `KFs`, or of
  its nonemptiness for a Prop), `KVc` (constructor `j`: the iterated lambda
  over its binders of `<. j , fields >.`, or `(/)` for a Prop). `kvityp`: the
  former's value lies in the value of its type, given a universe bound on
  the field domains; `kvctyp`: a constructor's value lies in the value of its
  type, at constant values that give the former its `KVi` value and agree
  with the old ones on the constants of the fields and index arguments,
  given the shape of the constructor's result type and the semantic content
  of its argument typing (both to be discharged from the admissibility
  checks). Helpers: `kcugru` (universe bounds of `KCu`), `kawext`, `kxtnm`
  (reached valuations depend only on the constants of the binder domains),
  `kxteq`, `kppat`, `ktulw`.
* k16 (`k16a.py`-`k16d.py`, `k16spec.py`): Step 4a, the recursor's value.
  Syntax (k16a, k16b): bodies and binder types of `KLift`, `KInsL`, `KRc`
  (`kbdlift`, `kdmlift`, `kdminsl`, `kdmrc`), spines of lifted and
  instantiated expressions (`kspls`, `kspis`) and the value of `KRs`
  (`kirs`), and the shape of the recursor type: the chain of minor premises
  (`kseq`), each minor premise (`kmn`), the indices and major premise
  (`kidx`), and the whole telescope (`krtsh`). Semantics (k16c): reached
  valuations are equal for binders with equal values (`kxteqv`, `kxtdm`),
  through instantiated levels (`kxtinsl`) and lifted binders (`kxtliftf`,
  `kxtliftb`), joined along two parts (`kxtjoin`), each value in its
  binder type (`kxtpt`), and elements of iterated lambdas with values in
  `1o` (`kcuinv`). The value (k16d): `KVr` (the iterated lambda over the
  recursor's binders of the minor premise of the major premise's
  constructor applied to its fields; for a Prop, of the unique field tuple
  or, under small elimination, of any of them). `kvapp` (a constant of the
  declaration applied to parameters and arguments), `kvrmin` (a minor
  premise applied to the fields of a constructor value lies in the motive
  at the indices and that value), `kvrd1`-`kvrd4` (a valuation reached
  through the recursor's binders taken apart), `kvrpt`, and `kvrtyp`: the
  recursor's value lies in the value of the recursor type, at constant
  values that give the former and the constructors their values, given
  the constructors' parameter domains equal to the former's, the names of
  the binder domains and index arguments, and (Prop with large
  elimination) at most one field tuple for each index valuation.
* k17 (`k17a.py`-`k17d.py`, `k17spec.py`, `k17tpl.py`): Step 4a, the iota
  rules. `KRl` (left side of rule `j` of the recursor named `r`:
  `fun params motive minors fields => r params motive minors indices
  (c_j params fields)`) and `KRy` (its type) are templates printed as
  `df-krl` and `df-kry` and interpreted by `k17tpl.py`, which types both
  sides of every rule with recgen's checker and checks that the kernel's
  iota step takes the left side's body to the right side's on the
  declarations of an export. Syntax (k17a): the values of `KRh`, `KRl`,
  `KRy` (`krhval`, `krlval`, `kryval`), replacing a body twice (`krcidem`,
  `krcrc`), the lifted result type of a constructor (`klfsp`) and the rule
  telescope (`ktel`, `ktel0`). Semantics (k17b-k17d): iterated lambdas over
  expressions that differ after their first binders are equal when their
  bodies agree on the reached valuations (`kcurc`); the recursor's body at
  a valuation whose major premise is a constructor value is that
  constructor's minor premise applied to the fields (`kvrio`, `kvriof`);
  from a valuation of the rule's binders, the fields as a valuation of the
  constructor, its result type's indices, and a matching valuation of the
  recursor's index telescope (`kioz`); the left side's body then takes the
  value of the right side's, in the type's body (`kioval`, `kiola`).
  `kiota`: rule `j` holds in the model at the tail `R0` (the two sides
  have equal values, lying in the value of the type), at constant values
  that give the former, the constructors and the recursor their values,
  under the hypotheses of `kvrtyp` and the typing of the constructor's
  index arguments (`IXH`, the content of the admissibility check for the
  constructor's result type).
* k18 (`k18a.py`-`k18d.py`, `k18spec.py`, `karith.py`): Step 4a,
  closedness of the iota rules. Generic lemmas (k18a): an expression with
  `N` leading binder types is closed below `I` iff the domain of each
  binder `o` is closed below `I + o` and the body below `I + N`
  (`kcltel`), the same for a replaced body (`kclrc`), a closed head applied
  to bound variables below `I` (`kclba`), a spine with a replaced head
  (`kclrs`), binder types turned into lambdas (`kclpl`, `kplex`).
  `karith.py` proves the equalities and inequalities of natural-number
  sums that the depths need, by normalizing both sides. The recursor type
  of a declaration whose type and constructor types are closed is closed
  (`kclmn` for the minor premises, `kclrt`). The left side, the right side
  and the type of rule `j` are closed expressions (`kcltl`, `kclrl`,
  `kclrh`, `kclry`), so their values do not depend on the tail
  (`kdefcl0`) and `kiotaf` gives rule `j` at every tail: the model
  condition of `KMod` for the rule, under the hypotheses of `kiota`. The
  hypothesis `IXH` of `kiota` follows from the typing of the arguments of
  the constructor's result type in the type's instantiated binder domains,
  the hypothesis `kvctyp` already makes (`kixh`, through `kity`), so
  `kiotat` states the rule at every tail without `IXH`.
* k19 (`k19a.py`-`k19c.py`, `k19spec.py`): Step 4a, the constant names of
  the declaration's terms (`( ( KNm ` e ) ` M ) = 1o`: every constant of
  `e` is in `M`). Generic lemmas (k19a) through a telescope (`knmtel`), a
  replaced body (`knmrc`), a run of bound variables (`knmba`), a spine
  with a replaced head (`knmrs`), binder types turned into lambdas
  (`knmpl`). The recursor type mentions only the names of the
  declaration's types, the type former and the constructors (`knmmn`,
  `knmrt`); the left side of each rule also the recursor (`knmtl`,
  `knmrl`, `knmrh`, `knmry`).
* k20 (`k20a.py`-`k20e.py`, `k20spec.py`, `kasm.py`): Step 4a, the
  environment step. The values of the constructors and the recursor depend
  only on the constants their binder domains mention (`kcunm`, `kvcnm`,
  `kvrnm`). A model of a scoped environment stays a model under an
  assignment agreeing with it on the declared names (`kmodagr`); adding
  constant entries or definitional equalities that hold keeps a model
  (`kmodx1`, `kmodx2`). An assignment that agrees with a model `T` of `E`
  on `E`'s names and gives the type former, the constructors and the
  recursor their values satisfies the entries of all three (`kindi`,
  `kindc`, `kindr`) and the iota rules (`kindl`), for every level
  valuation, under the semantic hypotheses of `kvityp`, `kvctyp` and
  `kvrtyp` (the latter's taken at the instantiated levels of the rules);
  so it is a model of `E` extended by the declaration's constants and
  rules (`kindx1`, `kindx2`, `kindmod`). Such an assignment exists when
  the names are fresh and distinct (`kindu`, built in `kindu1` and `kupd`
  from the values made total by `kwlw`): the constructors' values
  depend only on old names (`kvcnm`), and the recursor's only on old
  names, the former's and the constructors', which `knmcs` (with the
  spine lemmas `knmsp`, `ksbre`, `kargnm`) and `knmrt` establish. Hence
  the extended environment has a model (`kindex`) and is scoped
  (`kindscp`). `kasm.py` assembles hypothesis trees from labelled facts.
* k21 (`k21a.py`-`k21c.py`, `k21spec.py`): Step 4a, the semantic
  hypotheses from the admissibility checks. A judgment derivable in a
  model's environment, in the context of the first binder domains of an
  expression, holds at every valuation reached through those binders
  (`kderxt`, from `ksound` and `kxtsat`); so the typing of a constructor's
  index arguments (`ktypx`) and the universe bounds of the fields
  (`kubs`: each field's type has a derivable sort `v` with `v <= u` at
  every level valuation, or `u` is zero) hold in the model. For a former
  that can be a Prop and eliminates into every sort, the kernel's criterion
  (at most one constructor, every field a Prop or an index of the result
  type: `elimOnlyAtUniverseZero`) gives at most one field tuple per index
  valuation (`khle1`, `khle`). With these, `ksems` proves the semantic
  hypotheses of `kindex`; `kindexa` is `kindex` under the admissibility
  conditions.
* k22 (`k22a.py`, `k22b.py`, `k22spec.py`): Step 4a, the environments with
  inductive declarations. `KEnvC` (`df-kenvc`): least set of environments
  containing the scoped sub-environments of `KPrl` and closed under
  definitions, opaque declarations and admissible inductive declarations.
  The extension is an environment (`kextev`) with closed entries
  (`kextcl`); the invariant (scoped, a model, closed entries) is kept by
  each step (`kenvcstep`), so `KEnvC` is contained in the class of
  environments with the invariant (`kenvcss`, `kenvcind`) and every member
  is consistent (`kenvccons`). `kenvbc`, `kenvcadd`.
* k23 (`k23a.py`, `k23b.py`, `k23spec.py`; `k23tpl.py`, `gen4b.py`):
  Step 4b, recursive fields. The recursor with induction hypotheses as
  Metamath definitions (`df-krtr`, `df-krhr`, `df-krlr`, `df-kryr`) from
  templates that give Lean's recursor types and rule right sides on all
  604 single non-nested blocks of Init (`rec_small.ndjson` in the build:
  Nat, List, Nat.le, Acc, List.Mem, List.Perm, Relation.TransGen,
  Acc.below); `gen4b.py`, a pure de Bruijn construction, agrees with them.
  The value of an expression lifted over a variable does not depend on it
  (`kiind`).
* k24 (`k24a.py`-`k24p.py`, `k24spec.py`): Step 4b, the model of the type
  former (`DESIGN4b.md`). Trees are Step 1's W-types over labels
  (constructor tags with field tuples, the former read as a true
  proposition so that recursive fields hold `(/)`) and branching (recursive
  positions with the values of their binders); the former's value is the
  set of coherent trees (each child's root index values are those its
  branch asks) with matching root index values, or its truth. Labels,
  branching sets and the W-type lie in `LW` and in the universe of the
  former's sort under bounds on the domains (`klbu`, `kbru`, `kwtu`), so
  the former's value lies in its type (`kvibtyp`). A constructor's value
  is the iterated lambda over its binders of the tree whose label carries
  the fields (`(/)` at the recursive positions, `klabcb`) and whose children
  are the recursive fields applied to the branches' values (`kchcb`, in
  k28p); it lies in the constructor's type (`kvcbtyp`, in k28p), the Prop
  case by choosing coherent children (`ac6sg`), under semantic hypotheses
  on the field domains and on the arguments of the result type and of the
  recursive fields' codomains, to be discharged in the environment step.
* k25 (`k25a.py`-`k25c.py`, `k25spec.py`): toward the recursor's value
  for recursive fields. Induction over the coherent trees (`kcoind`); the
  iterated lambda `KCu` depends only on its body's values at the
  valuations it reaches (`kcuext`); a value of an iterated product over `N`
  binders is the `KCu` of its applications (`kcueta`, eta for iterated
  lambdas).
* k26 (`ksmoke.py`, `k26a.py`, `k26b.py`): Step 5 smoke tests of the
  recursor definitions against Lean's export. For True, Eq and Or
  (`df-krt`, `df-krh`) and for Nat, List and Acc (`df-krtr`, `df-krhr`),
  theorems such as `ksmkNatrt` state that the definition at the encoded
  declaration equals a closed normal form; their proofs, written by a
  proof-producing evaluator from the equation lemmas of `KBd`, `KRc`,
  `KRs`, `KPl`, `KBa`, `KSb`, `KLift`, `KInsL`, `KInL`, `KNm` and set.mm's
  `seqom`, evaluate the printed definitions themselves. After the build,
  `k26a.py --check lean.mm` and `k26b.py --check lean.mm` read the proved
  statements back from `lean.mm` and compare them with the export's
  recursor types and rule right sides. This catches drift between the
  templates' Python interpretation, which `k12tpl.py` and `k23tpl.py`
  check on all of Init, and the Metamath text of the `df-*` definitions.
* k27 (`k27a.py`-`k27h.py`, `k27spec.py`): Step 4b, the recursor with
  induction hypotheses taken apart: the chain of induction hypotheses in a
  minor premise (`kseqfs`, `kseqf`), the induction hypotheses (`kihex`) and
  minor premises (`kmnr`) of `df-krtr`, and the shape of `KRtr` and of the
  valuations reached through it (`krtgsh`, `krtrg`).
* k28 (`k28a.py`-`k28p.py`, `k28spec.py`): Step 4b, the recursor's value
  with induction hypotheses. `df-kvrb` (with `df-ksq`, the
  chain state, and `df-kih`, an induction hypothesis's type), the
  coherence of children (`kcoinv`), the generic typing of layer 1's W
  recursion (`kwrcl`), the children at a branch (`kchild`), the fields'
  valuation built from a label and its children (`kzlxt`, `kzlm`, `kzlsuc`,
  `kzlsh`), the valuation of a minor premise's field binders (`kfvs`),
  valuations through lifts and instantiations (`kxtliftc`, `kxtbk`), the
  valuation of the induction hypotheses' binders (`kias`) and the typing of
  each induction hypothesis's value (`kihq`: the IH's body at a reached
  valuation holds the child's recursion value; `kihv`, `kihall`), and the
  constructor's value at the fields' valuation (`kzltree`: the tree with
  the label and the children, Type, or `(/)`, Prop), and the step of the
  recursion at a coherent tree (`kvrbmin`: the minor premise applied to
  the fields and the induction hypotheses lies in the motive at the tree;
  `kvrbcoh` with the field valuation the definition's iota; `kvrbstep`,
  in `LW` at a non-coherent tree), the recursion's typing at every
  tree (`kvrbrec`), and the recursor's typing: at a valuation reached
  through `KRtr`'s binders the context of `kvrbrec` holds (`kvrbctx`),
  every coherent tree with the major premise's indices goes into the
  motive (`kvrbcy`), the body's value lies in the body's type in the three
  regimes (`kvrbpt`), and the value of the recursor with induction
  hypotheses lies in the value of its type (`kvrbtyp`), under semantic
  hypotheses on the declaration listed in `DESIGN4b.md`. k28p proves the
  constructors' children and typing (`kchcb`, `kvcbtyp`) again with the
  semantic hypotheses of the recursor's typing: k24's version assumed an
  equation between binder sets over different bases, which fails once a
  recursive field with a value precedes another; now only the branch tuple
  sets agree (`HBR`), the branch is moved onto the earlier fields at `U`
  (`kxtio`, `kblsh`) and `kchild` reads off the codomain's valuation.
* k29 (`k29.py`): admissibility on a real declaration. `kadmtrue` proves
  the admissibility clause of `kenvcadd` (all 28 conditions) for Lean's
  `True` at the prelude, with a proof-producing evaluator of the printed
  clause (closed subterms rewritten to values by the equation lemmas, the
  rest decided); `kenvctrue`: the prelude extended by True is in `KEnvC`;
  `kconstrue`: that environment is consistent. This shows the clause, as
  printed, is satisfiable by a real declaration.
* k30 (`k30a.py`-`k30z.py`, `k30spec.py`) and k31 (`k31a.py`,
  `k31spec.py`): Step 4b, the iota rules with recursive calls. The rule
  definitions at a declaration (`krlrval`, `krhrval`, `kryrval`) and the
  shape of the rule telescope (`ktelg`); at a valuation of the rule's
  binders the major premise is the constructor's coherent tree (`kcbtree`,
  `kiocb`), the left side's value is the recursion at that tree
  (`kiovl`), the right side's is the minor premise applied to the fields
  and to the induction hypotheses' values (`kiovr`, through `kioih` per
  field), and the two agree and lie in the rule type's value (`kiov`);
  the rule at the tail `R0` (`kiotr`). The minor premises and the
  recursor type are closed (`kclmnr`, `kclrtr`), so are the rule's
  telescope, type, left and right sides (`kcltlr`, `kclryr`, `kclrlr`,
  `kclrhr`), and the rule holds at every tail (`kiotrf`), under semantic
  hypotheses on the declaration listed in `DESIGN4b.md`. k31b-k31c: the
  names the minor premises, the recursor type and the rule terms mention
  (`knmmnr`, `knmrtr`, `knmtlr`, `knmryr`, `knmrlr`, `knmrhr`).
* k32 (`k32a.py`, `k32b.py`, `k32spec.py`): Step 4b, the environment step,
  first part: the values of the constructors and of the recursor with
  induction hypotheses depend only on the values of the names the
  declaration's types mention (`kvcbnm`, `kvrbnm`, through `kcunm2`,
  `kxtnm2` at arbitrary arguments, `kseqomb` and `kiasnm`).
* k33 (`k33a.py`, `k33b.py`, `k33spec.py`): Step 4b, the environment step,
  second part: the extended environment's entries and rules hold at an
  assignment that gives the type former, the constructors and the recursor
  with induction hypotheses their values (`kindir`, `kindcr`, `kindrr`,
  `kindlr`, `kindmodr`); such an assignment exists, built in three stages
  (`kupdp`, `kindu1r`, `kupdf`, `kindur`, with the constructor types'
  names from `knmcsr` and the recursive fields' shape at more names from
  `kspkm`), so the extended environment has a model under semantic
  hypotheses stated for every assignment agreeing with the old one on the
  old names (`kindexr`) and is scoped (`kindscpr`).
* k34 (`k34a.py` - `k34e.py`, `k34spec.py`), k35 (`k35a.py` -
  `k35f.py`, `k35spec.py`): Step 4b, discharging the semantic hypotheses: blanking the recursive positions of a valuation one at a time
  (`kblind`, `kbliv`), rebasing reached valuations (`kxtrb`, `kcurb`,
  `krbbl`), the non-recursive field domains (`ksnr`), the recursive
  fields' rebased branch valuations, branch tuple sets and codomain index
  values (`krecz`), the result type's index arguments (`ksrx`), from the
  R1 condition (lifts over the earlier recursive positions) and the names
  of the fields' types; the induction hypotheses, the minor premises and
  the recursor type are expressions (`kmkall`, `krtgx`); the constant
  values `KUt` and an assignment giving the former its value are models
  of the environment with the former added (`kutmod`, `kumod`); typing of
  index arguments from judgments derivable there, read at constants that
  agree on the names the arguments and the instantiated binder types
  mention (`knmty`, `ktyg`, `ktyk`); universe bounds from derivable sort
  judgments (`kubg`, `kg4b`); the recursive fields' domains at `KUt`: the
  blanked valuations are reached through the earlier fields (`kzrxk`),
  the domains contain `(/)` (`kprft`, `ksrcp`, `ksrc`, by induction over
  the fields) and are subsets of `1o` (`kspone`, `khr0`); large
  elimination from a Prop with recursive fields: at most one coherent tree
  per root index valuation (`khle1g`, `khlel`, `khleb`, by induction over
  the trees).
* k36 (`k36a.py` - `k36c.py`, `k36spec.py`): Step 4b, assembly: the level
  leaves of `kindexr`'s context (`kls0s`, `kls0`), the per-constructor
  semantic leaves at every assignment that agrees with the constants and
  gives the former its value (`klsja` - `klsjall`), the leaves at the
  former's parameter valuations (`klsua` - `klsus`), the semantic
  hypothesis (`klsx`), and `kindexar`: the environment extended by an
  admissible declaration with recursive fields has a model.
* k37 (`k37a.py`, `k37b.py`, `k37spec.py`): Step 4b, the environments
  `KEnvD` (`df-kenvd`): the extension is an environment with closed
  entries (`kextevr`, `kextclr`), the invariant (scoped, a model, closed
  entries) is kept by the step (`kenvdstep`), so every environment of
  `KEnvD` has a model (`kenvdss`, `kenvdind`) and is consistent
  (`kenvdcons`); `kenvcd`, `kenvdadd`, `kenvdadda`.
* k39 (`k39a.py`, `k39spec.py`; `k39tpl.py`, `gen4c.py`): Step 4c,
  mutual blocks, the recursors as Metamath definitions: the type of the
  recursor of each former (`df-kmrt`), the rules' right sides with the
  recursive calls to the recursor of the field's target former
  (`df-kmrh`), their left sides (`df-kmrl`) and types (`df-kmry`), from
  templates that `k39tpl.py` interprets on Lean's exports (all 12 blocks of
  `mut_small.ndjson`, five of them mutual, and Init's single blocks: both
  sides of every rule typed against the rule type, the kernel's iota step
  taking one to the other); `gen4c.py`, a pure de Bruijn construction,
  agrees with them. `k39b.py` evaluates `df-kmrt` and `df-kmrh` in Metamath
  on the mutual blocks `Tree`/`Forest`, `A`/`B` and `Q1`/`Q2` (`ksmm*`: 16
  statements, one per recursor type and per rule) and checks the proved
  normal forms against the export after the build, as k26 does for
  Steps 4a and 4b. The target former of a recursive field is `KTg`
  (`df-ktg`, `ktgval`): the last former of the block with the name heading
  the field's codomain, shared by the recursor definitions and the model.
* k40 (`k40a.py`-`k40g.py`, `k40spec.py`): Step 4c, the model of a mutual
  block (`DESIGN4c.md`, M3), ported from k24 (method in `DESIGN4c.md`).
  Definitions `df-kmtf` ... `df-kmvc`: one W-type for the block, labels
  are constructor tags in block order with their fields, every former's
  name read as a true proposition (`KMut`); a field is recursive when its
  domain mentions any former of the block (`KMrp`); the root of a label is
  its constructor's owner paired with the index values (`KMrx`), and a
  branch asks of its child the root `<. KTg ` <. d , NAME >. , idx' >.`
  (`KMcx`); the value of former `E` is the set of coherent trees with root
  `<. E , idx >.` (`KMvi`), or its truth. `ktgel`, `ktgid` (`KTg` finds a
  former from its name; the former itself when names are distinct),
  `kmutd3`, the labels and branching (`kmlbel`, `kmvqxt`, `kmlblw`,
  `kmlbu`, `kmbrim`, `kmbrlw`, `kmbru`), the W-type (`kmwtlw`, `kmwtu`),
  and `kmvibtyp`: the value of former `E` lies in the value of its type.
  Then the constructors' trees: coherence and closure (`kmcoss`,
  `kmcocl`, `kmcymk` with the root pair), blanking the recursive positions
  (`kmzrcons`, `kmzrxt`, `kmzrd2`), the label of a constructor's tree
  (`kmlabcb`), spines headed by a former's name (`kmspfi`), branches
  (`kmvyxt`, `kmchlw`), the bodies of the values (`kmvibs`, `kmfibfd`,
  `kmfcbfd`), `kmutagr`.
* k41 (`k41h.py`, `k41a.py`-`k41g.py`, `k41spec.py`): Step 4c, M4 begun:
  the structure of `df-kmrt` ported from k27 with the terms of `k41h.py`
  (checked there against `k39tpl.py`): the constructor's binders lifted
  over the motives and the earlier minor premises (`kmmn`, from 4a's
  `kmn`), the chain of induction hypotheses (`kmmpfm`, `kmseqfs`,
  `kmseqf`), an induction hypothesis applying the motive of its field's
  target former (`kmihex`), a minor premise applying the motive of its
  constructor's owner (`kmmnr`), induction over the coherent trees
  (`kmcoind`), `kmexus`; the index telescope of former `E` (`kmidx`), the
  shape of a recursor type with motive types `( H ` e )` and minor
  premises `( G ` k )` (`kmrtgsh`), and `KMrt` in that shape (`kmrtrp`,
  `kmrtrg`).
* k42 (`k42h.py`, `k42a.py`-`k42n.py`, `k42spec.py`): Step 4c, M4: the
  value of the recursors of a mutual block, ported from k28.
  `df-kmsq`, `df-kmih`, `df-kmvrb` (k42a): the motive of former `e` sits
  at `KSb ` <. n , suc e >.` after the minor premises, the relation of
  the recursion sends a coherent tree to the motive of its root's former.
  The children of a label (`kmchild`, at the target former of the branch's
  recursive field), the fields' valuation (`kmzlstep`, `kmzlxt`, `kmzlm`,
  `kmzlsuc`, `kmzlsh`), the induction hypotheses' binders (`kmiassuc`,
  `kmias`, `kmihbase`, `kmbkdom`); `kmtgih`: the target former read off
  an induction hypothesis's lifted and instantiated domain is the
  field's target (`KInsL` and `KLift` keep a spine's head constant);
  `kmihq`, `kmihk`, `kmihv`, `kmihall`, `kmnrrp`: the induction
  hypotheses at the children's values; `kmzltree`: the constructor's
  value at the fields' valuation is the tree; `kmvrbmin`: the minor
  premise applied to the fields and the induction hypotheses lies in the
  motive of the tree's root former (the constructor's owner, hypothesis
  `OWN`); `kmvrbcoh`, `kmsqom`, `kmvrbstep`, `kmvrbrec`: the recursion
  of `KMvrb` sends every tree into the relation of the recursion at that
  tree; `kmqom`.
* k43 (`k43a.py`-`k43g.py`, `k43spec.py`): Step 4c, M4: the typing of
  the recursors' and constructors' values of a mutual block, from k27g,
  k28o and k28p. A
  valuation reached through the binders of `KMrt`'s shape (`kmrtgsh`,
  motive types `( H ` e )`) taken apart (`kmvgd1`-`kmvgd4`: the indices
  and the major premise, the motives and minor premises, the parameters;
  each motive and minor premise in its binder type; the body's value,
  the motive of `E` at the indices and the major premise; hypothesis
  `PARU`: the parameter binders of every former's type are those of
  former `(/)`'s). `kmvrbctx`: the context of `kmvrbrec` at such a
  valuation; `kmvrbcy`: the recursion's value at every coherent tree with
  root former `E` and the major premise's indices lies in `E`'s motive;
  `kmvapp` (4a's `kvapp` at the block's levels), `kmvrbfi`, `kmvrbx0`;
  `kmvrbimx`: with small elimination the motive applied to the indices
  and the major premise lies in `1o` (the motive's type lives over the
  `E` motives bound before it, so the indices are carried into its
  lifted index telescope, `kxtliftb`); `kmvrbpt`; `kmvrbtyp`: the value
  of `KMvrb` at a level valuation lies in the value of `( D KMrt E )`,
  under the semantic hypotheses (the formers' names are numbers, the
  constructors' recursive fields' conditions of `kmmnr`). `kmblsh`,
  `kmchcb`: the child at a branch of the tree built by constructor `J` is
  a coherent tree of the branch's target former with the parameters and
  the index values the branch asks; `kmvcbtyp`: the value of `KMvc` at a
  level valuation lies in the value of the constructor's type (the tree
  is a coherent tree of `J`'s owner, `kmcymk`; with small elimination the
  children only witness nonemptiness).
* k44 (`k44a.py`-`k44x.py`, `k44spec.py`): Step 4c, M5, the iota rules
  of a mutual block. The values of the rule terms (`kmryval`,
  `kmrlval`, `kmrhval`) with the chains of the motive types and of the
  minor premises written with k41g's maps `MTF`, `MNRF` (the renamings
  `kmrsqn`, `kmrsqm`, `kmrsqng`, `kmrsqmg`); `kmlfsp` (k17a's `klfsp` at
  the block's levels, lifted over `L` binders); `kmtel`: the rule
  telescope is the recursor type of `J`'s owner with the body after the
  parameters, the `n` motives and the minor premises replaced by the
  lifted fields of `J` and `Y`; `kmcbtree` (k30c's `kcbtree`): at a
  valuation of constructor `J`'s binders, a coherent tree of `J`'s owner
  built from its label, equal to the constructor's value in the Type case,
  each child a coherent tree of its branch's target former; `kmvrbtr`
  (k30d's `kvrbtr`): the body of the recursor's value of former `E` at a
  valuation of its type's binders is the W recursion at a coherent tree
  with root `<. E , idx >.` that is the major premise in the Type case;
  `kmvrbap` (k30e's `kvrbap`): the value of the recursor of `E` applied to
  arguments read off a valuation is that body at the valuation they make.
  `kmiozc` (k30f's `kiozc`): a valuation of rule `J`'s binders taken
  apart into the parameters, motives and minor premises of the owner's
  recursor type, the fields, and the constructor's valuation, the
  parameter binder types moved from former `(/)`'s to the owner's
  (`PARU`) and to `J`'s (`UNIF`); `kmiozz` (k30g's `kiozz`): a valuation
  of the recursor type's binders with given parameters, motives, minor
  premises, indices and major premise (`kxtliftb` over the `n + M`
  motives and minor premises). `kmvrbeq` (k30h's `kvrbeq`): the W
  recursion at a tree is the step at its label, children and their
  values; `kmxrsuc`, `kmiorhs` (k30i): the right side's body of rule `J`
  at a valuation is the minor premise applied to the fields and the
  induction hypotheses' values; `kmiotst`: the right side and the minor
  premise test the same fields for an induction hypothesis; `kmhhg`,
  `kmihrb`, `kmihbr` (k30l, k30n, k30p); `kmihfag` (k30o's `kihfag`):
  the body of the right side's induction hypothesis of a recursive field
  at a valuation of its binders is the W recursion at the constructor's
  tree's child at the branch with that valuation's tuple, with the
  recursor of the field's target former (hypothesis `( KTg ` ... ) = E`;
  the child's facts are moved to `E`). `kmtgrl`: the right side's
  induction hypothesis names the field's target former (`kmtgih` at the
  rule's lifts); `kmiocod`, `kmiodag`, `kmiofag`, `kmioih` (k30q): the
  right side's induction hypothesis of a recursive field has the value of
  the recursor's step for that field (`kcutr`); `kmihhi`, `kmiask`,
  `kmvrbfv` (k30r); `kmzlw` (k30s's `kzlw`): the fields' valuation built
  from a label and its children is the valuation they were read off.
  `kmiocb`, `kmiomv` (k30t), `kmiorc`, `kmiovr` (k30u), `kmiozix`,
  `kmiovl`, `kmiogp`, `kmiovt` (k30v), `kmiovz`, `kmiovg`, `kmiov` (k30w):
  at a valuation `r'` of the binders of rule `J`, at the owner `O ( J )`
  of `J` with the recursor named `( R ` O ( J ) )`, both sides' bodies
  have the same value, in the value of the type's body. The induction
  hypothesis of a recursive field uses the recursor of its target former,
  whose facts come from a hypothesis `ALLE` stating them for every former
  (proved for a fresh former `g'` and instantiated at the target).
  `kmrtgrc`: the parameters, motives and minor premises of every former's
  recursor type are the same telescope; `kmalle`: so `ALLE` follows from
  the facts without the valuation (`ALLEp`) and its membership at the
  owner. `kmiotex`, `kmxrex` (k30x): the right side's body is an
  expression; `kmtelg0`, `kmiotr` (k17d's `ktel0`, `kiota`): rule `J`
  holds at the tail `R0`, the left and right sides having the same value,
  in the value of the rule's type.
* k45 (`k45a.py`-`k45f.py`, `k45spec.py`): Step 4c, M5, the closedness
  of a mutual block's rule terms (k30y, k30z, k31a for a mutual block).
  `kmclrtg`: a recursor type with motive types `( H ` k )` closed below
  `P + k` and minor premises `( G ` k )` closed below `( P + n ) + k` is
  closed; `kmclmt`: the motive type of former `E`; `kmclih`, `kmihs`,
  `kmclseq`, `kmclmnr`: the induction hypotheses and minor premise `J`
  (the induction hypothesis's head, the motive of the field's target, at
  that target's motive offset below `n`); `kmclrtr`: the recursor type of
  every former at `MTF`, `MNRF` is closed and its shape hypotheses hold
  when the formers' and constructors' types are closed; `kmcltl`,
  `kmclry`, `kmclrl`: the telescope, the type and the left side of rule
  `J`; `kmclihr`, `kmclxr`, `kmclrh`: the right side, whose induction
  hypotheses call the recursors `( R ` e )`; `kmiotrf`: rule `J` holds at
  every tail (`kdefcl0` with `kmiotr`).
* k46 (`k46a.py`, `k46b.py`, `k46spec.py`): Step 4c, M5, the names of a
  mutual block's minor premises, recursor types and rule terms (k31b,
  k31c for a mutual block): `kmnmih`, `kmihn`, `kmnmseq`, `kmnmmnr`,
  `kmnmmt`, `kmnmrtg`, `kmnmrtr`, `kmnmtl`, `kmnmry`, `kmnmrl`,
  `kmnmihr`, `kmnmxr`, `kmnmrh`: they mention only the names of the
  formers' and constructors' types, the formers' and constructors' names
  and the recursors' names.
* k47 (`k47a.py`, `k47b.py`, `k47spec.py`): Step 4c, M5, the values of a
  mutual block depend only on the assignment at the names its types
  mention (k32a, k32b for a mutual block): `kmvcbnm` (the constructors'
  values), `kmiasnm` (the index arguments of a recursive field) and
  `kmvrbnm` (the recursors' values): two assignments that agree on such
  names give the same values.
* k48 (`k48a.py`, `k48b.py`, `k48c.py`, `k48spec.py`): Step 4c, M5, the
  environment extended by a mutual block (k33a, k33b for a mutual block).
  `kmindir`, `kmindcr`, `kmindrr`, `kmindlr`: the entries of the formers,
  constructors and recursors and the iota rules hold at an assignment that
  gives the block's names the values of `KMvi`, `KMvc`, `KMvrb`, under
  semantic hypotheses; `kmindx1r`, `kmindx2r`, `kmindmodr`: such an
  assignment that agrees with a model of `E` on its names is a model of
  the extended environment. `kmupdi`, `kmupdc`, `kmupdr`: changing an
  assignment at an injective family of fresh names; `kmspkm`: the shape
  condition of the recursive fields with a larger set of names;
  `kmindur`: the assignment exists, built in three stages (formers,
  constructors, recursors); `kmindexr`: the extended environment has a
  model; `kmindscpr`: it is scoped.
* k49 (`k49a.py`, `k49b.py`, `k49spec.py`): Step 4c, M5, the
  per-constructor semantic leaves of the step, first part (k34d, k34e for
  a mutual block): `kmsnr` (the non-recursive fields' domains), `kmrpss`
  (the recursive positions are fields), `kmrecz` (the recursive fields at
  a valuation and at its blanking), `kmsrx` (the result type's index
  arguments).
* k50 (`k50a.py`, `k50b.py`, `k50c.py`, `k50spec.py`): Step 4c, M5, the
  semantic leaves, second part (k35b, k35d, k35e for a mutual block):
  `kmutent`, `kmutmod`, `kmuent`, `kmumod` (`KMut` and every assignment
  that gives the formers values in their types are models of the
  environment with the formers added); `kmg4b` (the universe bound of the
  fields); `kmzrxk`, `kmsrcp`, `kmsrc`, `kmspone`, `kmhr0` (the recursive
  fields' domains at `KMut`).
* k51 (`k51a.py`, `k51b.py`, `k51c.py`, `k51spec.py`): Step 4c, M5, the
  environment step under the admissibility conditions (k36 for a mutual
  block): `kmls0s`, `kmls0`, `kmvty` (the level leaves: equal sorts,
  universe bounds, large elimination vacuous because a block of several
  formers eliminates into every universe only when its sort is never
  `Prop`); `kmlsja`-`kmlsjall` (the per-constructor leaves); `kmlsua`,
  `kmlsub`, `kmlsuz`, `kmlsus`, `kmlsx` (the per-former leaves and the
  semantic hypothesis); `kmindexar`: the environment extended by an
  admissible mutual block has a model.
* k52 (`k52a.py`, `k52b.py`, `k52c.py`, `k52spec.py`): Step 4c, the
  environments with mutual blocks (k35a, k37 for a mutual block).
  `kmextevr`, `kmextclr` (with `kclecbq`, a renaming of the bound
  variables): the extended environment is an environment with closed
  entries; `kmmkj`, `kmmkall`, `kmrtgx`, `kmperex`: the induction
  hypotheses, minor premises, motives and recursor types are expressions
  (with their binders), from the closedness lemmas `kmclmnr`, `kmclrtr` and
  the shape lemma `kmrtgsh`; `ADMM` (the leaves of `kmindexar` without the
  model, the scoping, the domain of the environment's names and these
  expression facts, with the block nonempty) and `kmenvestep`: a scoped
  environment with a model and closed entries, extended by an admissible
  mutual block, is again one; `df-kenve`: `KEnvE`, the environments
  reachable from a scoped sub-environment of the prelude by definitions and
  opaque declarations, inductive declarations with one former (with or
  without recursive fields) and admissible mutual blocks; `kenvess`,
  `kenveind`: every such environment is scoped and has a model;
  `kenvecons`: no term has type `forall p : Prop , p` in the empty context
  in such an environment; `kenvde`: `KEnvD C_ KEnvE`; `kenveadd`,
  `kenveaddr`, `kenveadda`: `KEnvE` is closed under the three kinds of
  inductive declarations.
* k53 (`k53.py`): admissibility of a mutual block on a real block.
  `kadmq` proves `ADMM` for Lean's mutual block `Q1 : Prop`, `Q2 : Prop`
  (`Q1.a : Q1`, `Q1.b : Q2 -> Q1`, `Q2.c : Q1 -> Q2`, read from
  `mut_small.ndjson`) at the prelude, with k38's evaluator extended by the
  recursive positions `KMrp`, the target former `KTg` (through its
  `seqom`), the number of applications along a spine, name sets built from
  unions, differences and ranges of maps on numerals, the disjointness of
  the prelude's names from the formers' names, and the formers' entries in
  the environment with the formers added (for the fields' universe bounds,
  by the constant rule `kdrconstdf`); `kenveq`: the prelude extended by
  the block is in `KEnvE`; `kconsq`: that environment is consistent.
* k38 (`k38.py`): admissibility of a declaration with recursive fields on
  a real declaration. `kadmnat` proves `ADMR` for Lean's `Nat` (read from
  `rec_small.ndjson`) at the prelude, with k29's evaluator extended by
  quantifiers over larger numerals, the recursive positions (`KRp`), the
  number of leading binders (`KNy`), closedness and names relative to the
  prelude's names, the level conditions at every level valuation, and one
  derivation (the field of `Nat.succ` has type `Sort 1` in the environment
  with Nat added, by the constant rule `kdrconstdf`); `kenvdnat`: the
  prelude extended by Nat is in `KEnvD`; `kconsnat`: that environment is
  consistent. As k29 does for True, this shows the clause, as printed, is
  satisfiable by a real recursive declaration.
* k54, k55 (`k54a.py`, `k54tpl.py`, `k55a.py`, `k55b.py`, `k55spec.py`):
  Step 4e, first design of the eta entry, through the recursor (`df-ket`,
  `ketval`; `ktyagree`: k14's `KTy` depends only on the instantiated
  arguments; `ketsq`). Replaced by projection constants (`DESIGN4e.md`).
* k56 (`k56tpl.py`, `k56a.py`): Step 4e, projection constants. `k56tpl.py`
  holds the templates of the projections' types, the reduction entries and
  the eta entry, and checks them in Python against Lean's projection types
  and both sides of every entry against the entry's type (Init: 346
  structures agree, the two that need Nat literal arithmetic are the known
  exceptions, 138 in `Prop` skipped; classical_em, mut_small). `k56a.py`
  prints them as `df-kpy`, `df-kpr`, `df-kee`, `df-kvp` (the value of a
  projection in the model) with their values.
* k57 (`k57a.py` - `k57v.py`, `k57spec.py`): Step 4e, the model. The
  elements of a structure's value are the constructor's values at
  valuations of its fields (`kstel`, `kstcv`), with the `Prop` case
  (`kstz`, `kubz`); the projections' types hold at the tail `R0`
  (`kpyty`); the eta entry (`keeta`) and the reduction entries (`kprred`)
  hold; closedness and constants of the new types and entries (k57p-k57r);
  `kmods`: an environment with a model, extended by an admissible
  structure with its projections and entries, has a model (4a's
  assignment updated at the projection names, `kupdpj`, by `kmodsu`);
  `kextevs`, `kextcls`, `kscps`: the extension is an environment with
  closed entries, in scope.
* k58 (`k58.py`): Step 4e, the environments with structures. `ADMS`,
  `kenvfstep` (a scoped environment with a model and closed entries,
  extended by an admissible structure, is again one), `df-kenvf`,
  `kenvfss`, `kenvfind`, `kenvfcons`, `kenvef`, `kenvfadd`, `kenvfadde`,
  `kenvfaddr`, `kenvfadda`.
* k59 (`k59.py`): admissibility of a structure on a real structure-like
  type. `kadmpunit` proves `ADMS` for Lean's `PUnit` (read from
  `classical_em.ndjson`) at the prelude with k38's evaluator, extended by
  the inequality of pairs (the sort is not `Prop`) and the singleton
  elimination criterion; `kenvfpunit`: the prelude extended by PUnit and its
  eta entry is in `KEnvF`; `kconspunit`: that environment is consistent.
* k60-k104 (`k60a.py` ... `k104b.py`, `kvar.py`, `k60spec.py`; k91d-k91f follow k101c and k102a in the build, since `KEnvH`'s nested clause for Step 4b containers uses k101c's `kyhnw` and its recording structure step k102a's `kyhsr`, and k101d-k104b follow k91f):
  Step 4d begun (`DESIGN4d.md`). `kfsel`, `kfsin`: the elements of a
  Step 4a former's value at its parameters are exactly its constructors'
  values at valuations reached through their fields. `kindexag`, `kmodsg`,
  `kindexarg`, `kmindexarg`: the steps' models agree with the given model
  on the environment's names and give the new constants their canonical
  values (for the record of blocks a nested step needs). `KRst`
  (`df-krst`, recursion equations `krstb` ... `krstfp`): Lean's
  restoration of nested occurrences (an application spine of an auxiliary
  name with the block's parameters becomes the occurrence's template
  instantiated at them); `kex2`, `krstid`: it leaves expressions without
  auxiliary names alone; `krstex`: it maps expressions to expressions.
  `kdefagr`: the definitions step with agreement. `KTo` (`df-kto`,
  `ktov`, `ktolw`, `ktoeq`): the conversion of an auxiliary former's trees
  into the recorded former's values, by recursion on the trees.
  `kxtcnv`, `kxtcnvi`: reached valuations transported along per-binder
  maps (the converted valuation `CV`), and `kxtcnvr` onto another base and
  level valuation; `kfldcv`, `kzlcv`: `KTo`'s fields' valuation at a tree
  is the conversion of Step 4c's; `kfldins`, `kliftsh`: values of a
  recorded constructor's field instantiated at an occurrence; `ktoin1`
  (with `ktoinfn`, `ktoinfa`): `KTo` of a tree of an auxiliary constructor
  whose auxiliary children convert into the recorded former's values
  converts into it and is the pair of the recorded constructor and the
  converted fields (v1). `ktoin`: every coherent tree of an auxiliary
  former converts into the recorded former's value (induction on the trees
  with `kmcoind`; v1). `ktoinj` (with `ktoinj1`, `kzlfv`, `kvqrec`,
  `kbr0all`, `kmlbop`): `KTo` is injective on the trees of each auxiliary
  former when the auxiliary constructors of a former copy distinct recorded
  constructors (v1). `kontree`: at a fields valuation of an auxiliary
  constructor, Step 4c's constructor tree is a coherent tree of its former
  converting to the recorded constructor paired with the converted fields.
  `konto` (with `konto2`, `konto1`, `kontoqa`, `kontofa`, `kontofn`,
  `kontog`, `konpre`, `konih`, `kmrx0`, `krbsh`, `krbrb`, `kpfsh`,
  `ktuelrk`, `krecdom`): `KTo` is onto the recorded former's values, by
  induction on their rank, when the auxiliary constructors of a former
  cover the recorded constructors (v1: no parameters, formers without
  indices). `kontyp` (with `kmvcbfc`, `kcodom`, `kontcfa`, `kontcfn`,
  `kfvlwd`): the value of an original constructor of a nested block, the
  auxiliary constructor's body at its fields converted by `KTo`'s inverse,
  lies in its declared type (v1). `kcuconv`: an element of one product,
  applied to the converted valuations of another telescope with the same
  codomain values, gives through `KCu` an element of that telescope's
  product (the transport the restored recursors use). `krstsem` (with
  `krstmd`): with no parameters, the value of a restored expression is the
  original expression's value at constant values updated at the auxiliary
  names by their templates' values, so the restored recursors' types and
  rules are Step 4c's terms evaluated at those values. `kmrtz`: with no
  parameters and indices, the binder types and body of a mutual block's
  recursor type. `kcvseq`: conversions that read the converted earlier
  values are a recursion consing each converted value. `kmotv`, `krcvm`,
  `krcvmb`: a motive converted by `KTo` lies in the motive type at the
  auxiliary model. `krcvnx`, `krcvn`, `krcvn2`: a minor premise converted
  over its own telescope (auxiliary fields by `KTo`, induction hypotheses
  unchanged) lies in the minor premise type at the auxiliary model.
  `krecty`, `krectyb`: the restored recursor's value, `KCu` of the
  auxiliary recursor's value at the converted valuations, lies in the
  restored recursor type (v1), from facts about each constructor's minor
  premise and the models. `kmch0`, `kmch1`, `kmnrz`: with the recursive
  fields last, the binder types and body of a constructor's minor premise.
  `kiliftag`, `kpcj`, `kpcf`: those per-constructor facts from the minor
  premise's description and the models' agreement off the auxiliary names.
  `krecap`: the restored recursor's value applied to a reached valuation
  is the auxiliary recursor's value at the converted valuation. `kappsp`,
  `kapptr`: a recursor constant applied as in a rule takes at the restored
  constant values the value it takes at the auxiliary model and a
  converted valuation (v1). `krcnv` (with `ksbgeg`): a valuation of a
  rule's binders converted binder by binder (motives by `KTo`, minor
  premises over the converted motives, auxiliary fields by the inverse of
  `KTo`) is one at the auxiliary model; `kctval`, `kcnvval`, `kcvsag`: the
  converted valuations' entries, and the agreement of the recursor's and
  the rule's converters on the motives and the minor premises. `kxtseq`: a
  valuation built by consing values that lie in their binders' domains is
  reached. `ktytr`: a rule's type takes the same value at both sides.
  `kxtrl`: a valuation of a constructor's lifted fields moved to another
  lift. `kxrv1`: in v1 the right side of a rule is the minor premise
  applied to the fields and the induction hypotheses' values, at any
  constant values. `kawty`: an element of a telescope's value applied to a
  reached valuation lies in the body's value. `kysrb`, `kyspos`: consing
  values onto a base, as a rebased valuation and by positions. `krhstr`:
  the right side of a rule takes the same value at the auxiliary model on
  a converted valuation as at the restored constant values. `kargag`: the
  restored recursor's converted valuation of the arguments read off a rule
  valuation agrees with the arguments read off the rule's converted
  valuation, with the converted major premise. `kiht0`, `kbdy0`: in v1 an
  induction hypothesis term is the recursor of the field's target applied
  to the motives, the minor premises and the field (k44e's `APPt`), whose
  parts are expressions. `kxtcons`, `kzvx`: one more reached binder; the
  arguments read off a rule valuation with a major premise are reached
  through a recursor type's binders. `kctd2`, `kcnvd2`: the converted
  valuations are valuations. `klhstr`: a recursor constant applied as in a
  rule takes the same value at the restored constant values on a rule
  valuation as at the auxiliary model on the converted valuation (with
  `krecap`, `kargag`). `kihtr`: the same for an induction hypothesis term
  (v1). `kfldtg`: a recursive field whose type is a former constant has no
  binders, and its target is that former (v1). `kfldv`: the value of such
  a field's variable at a reached rule valuation lies in that former's
  value. `kfldjq`: the converted rule valuation's entry at a recursive
  field's variable is the field's value converted by the inverse of `KTo`
  when its target is auxiliary and kept otherwise. `km0v`: the value of a
  field's variable at a valuation is the valuation's entry at its index.
  `krihall`: in v1 the induction hypotheses' values of a rule agree at the
  restored constant values on a rule valuation and at the auxiliary model
  on the converted valuation, from the family of the formers' facts
  (krecty's hypotheses, the restored recursors' values, no indices) and
  each recursive field's facts. `krlhs`: the left side of a rule takes
  the same value at the restored constant values on a rule valuation as at
  the auxiliary model on the converted valuation, given the major
  premise's typing and conversion. `kihty`, `kihtyall`: at the auxiliary
  model a recursor constant applied as in a rule (an induction hypothesis
  term in v1) takes a value in the target's motive applied to the major
  premise. `kcvsent`: the entries of a rule's converted prefix
  valuations. `kreach`: the valuation of a rule's right side at the
  auxiliary model (the induction hypotheses' values consed onto the
  fields, rebased onto the minor premise's base) is reached through the
  minor premise's telescope. `kmoteq`: the converted motive of a former
  before a minor premise is its converted motive in the rule's converted
  valuation. `kncv`: the entry of a rule's converted valuation at a minor
  premise is the converted minor premise (k73a's `NCV`) at the converted
  prefix. `kfldkt`: the fields of a rule's converted valuation convert
  back by `KTo` to the rule valuation's fields.
  `krrhs`: the right side of a rule has the same value at the constant
  values on a rule valuation as at the auxiliary model on its converted
  valuation (`krhstr` with `kncv`, `kfldkt`, `krihall`, `kreach`; the
  converted valuation and prefixes enter as set variables, eliminated by
  `vtocleg`).
  `kcnvmot`: the entry of a rule's converted valuation at the motive of
  a former is the motive's conversion of the rule valuation's entry.
  `krio`: the per-valuation step of a restored iota rule: at a rule
  valuation at the restored constant values both sides have the same
  value, which lies in the type's value, given the rule at the auxiliary
  model at every valuation (`krcnv`, `krlhs`, `krrhs`, `ktytr`).
  `kmiogen`: k44x's assembly of a rule at the tail `R0` in any model,
  with the per-valuation step as a hypothesis; `kmiouall`: Step 4c's
  per-valuation facts at every valuation. `krmiotr`, `krmiotrf`: the
  restored iota rule holds at the restored constant values at `R0` and at
  every tail.
  `krmiorst`: the restored rule's terms (`KRst` with the templates `M'`)
  hold at the new constant values `T'` at every tail, when the restored
  constant values are `T'` updated by the templates (`krstsem`).
  `kmajv`: a rule's major premise's value is the constructor's value
  applied to the fields' values.
  `kcjys`: the minor premise's field conversion sends the valuation
  reached at the auxiliary model to the one at the constant values.
  `khmq`: at a rule valuation the major premise's value at the restored
  constant values lies in the owner's value and converts to its value at
  the auxiliary model on the converted valuation (from the minor premise's
  `HC`).
  `khmqall`: those facts at every rule valuation; `krmiorsth`:
  `krmiorst` with them discharged. `kaxu` (v1): an auxiliary former's
  value at Step 4c's model is the set of coherent trees rooted at it.
  `kaxuall`, `khm1`, `khj`, `khji`: with `L'` the preimage map, `KTo`
  maps an auxiliary former's value into its template's value, every
  template value is `KTo` of its preimage, and the preimage of `KTo` of a
  tree is the tree (from `ktoin`, `konto`, `ktoinj`).
  `krtel` (k81): the rule telescope's binders (motive types, minor
  premises, lifted fields; its prefix is every recursor type's).
  `KMtl`, `KMmn` (abbreviations: the rule telescope, the minor
  premises), `krtelc`, `krmall0`: the restored iota rules of every
  constructor at a level valuation, `krmiorsth` instantiated for the
  nested step with its hypotheses grouped (`kalpha.py`: renaming bound
  variables of maps-to terms).
  `knupdc`, `knupdr` (k82): the nested step's model as two updates of
  Step 4c's model (the original constructors' curried values, then the
  restored recursors' values).
  `kgt`: both updates stay in the model class and take the stated
  values at the original constructors, the restored recursors, and
  unchanged elsewhere. `kynpw`, `kagyn`: the old names with the original
  formers' names are a set of natural numbers on which Step 4c's model `U`
  and `T'` agree. `kgv`: the model that adds the values of the
  restored declarations' templates, evaluated over the updated model,
  stays in the model class and agrees with the old model on all other
  names; a template may mention the old names and the original formers'
  names (where `T'` and `U` agree), so the argument of a nested occurrence
  can be a former of the block, as in `Option T`.
  `khmv` (k83): `khm1` and `khj` with the restored model's values at the
  auxiliary formers' names in place of the templates' values.
  `ksemsa`: four of the restored rules' per-level hypotheses (the
  auxiliary formers' conversion into the restored model, the preimages'
  typing at the auxiliary fields' targets, the inverse conversion at the
  owner, the auxiliary fields' facts) from `khmv` and `khji`.
  `kontrees`: `kontree` with the tree named (the body of Step 4c's
  constructor value at the fields' valuation). `ktoin` and the facts
  built on it now take k42n's per-constructor block hypotheses without
  the minor premises' typing (`PJL0`), which they do not use.
  `kliftz`: lifting by zero, above any cut, changes nothing.
  `khci`: at a valuation of a minor premise's binders at Step 4c's
  model, the fields' values rebased onto the empty valuation are a
  valuation of the constructor's fields, and the constructor's value
  applied to them is its body there, a value of its owner (the first
  part of the constructor fact `HC`).
  `ktoin1s`, `kontrees2` (k84): `ktoin1` and `kontrees` with the
  converted fields' valuation, rebased onto the argument's value, reached
  through the recorded constructor's fields.
  `kctv`: the restored value of an auxiliary constructor (its template's
  value, the recorded constructor at the occurrence's levels applied to
  its argument) at the converted fields is the recorded constructor's
  pair of its index and the converted fields.
  `kfvc`: the fields of a minor premise valuation converted by `KTo` at
  the auxiliary fields form a valuation that agrees below the field count
  with `KTo`'s conversion `CVG` of the fields' values.
`khcii`: HC's second part for a constructor of an auxiliary former: at a minor premise valuation `e` of `( W1 ` J )` at Step 4c's model, `KTo` of the constructor's value applied to the fields `FV ( e )` is the restored value at the constructor's name applied to the converted fields `FVC ( b , e )` (`khci`, `kontrees2`, `kctv`, `kfvc`, `kawext`).
`kontgfa`, `kontgfn`, `kontgx`: the reverse of `kontcfa`/`kontcfn`/`kontyp`'s conversion. At a valuation `Q` of the fields of an auxiliary constructor copying an original constructor of declared type `X`, `GG` (`KTo` at an auxiliary field, the identity elsewhere) sends each field's value into `X`'s field at the converted earlier values rebased onto `Z` (`krecdom`, `ktoin`, `kliftsh`; `kcvid`, `krbrb`), so the converted and rebased valuation is a valuation of `X`'s fields (`kxtcnvr`).
`kontgif`, `kontgi`: `GI` undoes `GG` at each field of such a valuation (at an auxiliary field the value is a coherent tree of the target former and `GI`'s preimage of its conversion is the tree, `ktoinj`, `riota2`), so `kontyp`'s body argument `WH` at the converted and rebased valuation (bound variables renamed) is the valuation (`ksbreg`, `krbrb`).
`kgvc`: the restored model `V = TT ( M' , T' )` gives an original constructor `T'`'s value `VCJ` (its name is no template name). `kfcnfd`: `kontyp`'s body is a function from valuations to `LW`. `khciii`: HC's third part for a constructor of an original former: at a minor premise valuation `e`, the constructor's value applied to the fields `FV ( e )` is the restored value `VCJ` applied to the converted fields `FVC ( b , e )` (`khci`, `kontgx`, `kcuapp`, `kontgi`, `kfvc`, `kawext`).
`khc`: krmall0's constructor fact `HC` for one constructor (v1): at a minor premise valuation, the constructor's value applied to the fields lies in its owner's value (`khci`), at an auxiliary owner its conversion is the restored value at the converted fields (`khcii`), at an original owner it is that value (`khciii`); the hypotheses particular to each kind of owner are assumed under the owner's kind.
`khnp`: krecty's hypothesis `HN` (the converted minor premises' typing for every constructor, krmall0's per-level leaf 16) from `PCF`, the part of `krectyb`'s proof before it applies `krecty`.
`kgt2`: the first stage `T1` of the nested step's assignment is an assignment and the second stage `T'` agrees with it off the recursors' names. `kttag`: two assignments agreeing on a set of names `Y`, updated at the names of templates mentioning only names in `Y`, agree on `Y` (`kinmo`).
`kmrtnm`: the recursor type `( D KMrt E )` of a mutual block's former is an expression whose binders are binder types mentioning only names in `Y` when the block's types and names do (the part of `kmvrbnm`'s proof before the recursor's values).
`kifbfd`: a function from valuations taking a class's value when it is in `LW` and the empty set otherwise is a function to `LW`. `krvr`: the restored model `V` at the recursor's name of a former is `kgt`'s restored value `KCUR` at `V` itself (the name is no template name; `KCUR` at the first stage's constant values `V1` equals it at `V` since the recursor type mentions no recursor names and `V1`, `V` agree off them, `kttag`, `kcunm`): the value part of krmall0's per-level leaf 36.
`kfam`: krmall0's per-level leaf 36 (`FAM`): for every former of the auxiliary block, krecty's hypotheses at the former (restored model `V`, the auxiliary recursor's value at `U`, the preimage map `( L' ` t1 )`) and the restored recursor's value, from `khmv` (`HMT`, `HJ`), `khnp` (`HN`, bound variables renamed to krmall0's) and `krvr`; the auxiliary recursor's typing and the recursor type's shape assumed for every former. Stated in krmall0's names (konto's recorded blocks, level lists, arguments and Step 4c's old names renamed `W"`, `V"`, `R"`, `Y"`).
`ksemj`: krmall0's per-level facts `SEMS` for one constructor at one level valuation: leaves 15, 30, 32, 38 (`ksemsa`), 16 (`khnp`), 29 (`kgv`), 31 (`khc`), 36 (`kfam`), 47 (`B1` of `PCF` at the constructor, with the binder counts named) and 74 (Step 4c's rule at every valuation, `kmiouall`, the rule telescope abbreviated), with the lemmas' hypotheses in krmall0's names (`knames.py`: konto's recorded blocks, level lists, arguments and Step 4c's old names become `W"`, `V"`, `R"`, `Y"`, the restored model `V0` becomes `V`, the minor premise map `W1` becomes `( KMmn ` D )`). `khci` and `khciii` now evaluate the constructor values with their bound level variable renamed (`s1`), so that the level valuation `S` may be a term in `s`.
`ksemall`: krmall0's hypothesis `SEMSALL` (the per-level facts for every level valuation and constructor) with the preimage map at the level valuation, `L' = ( L" ` s )` (krmall0 has no `$d` between `L'` and `s`, so it can be used with this substitution, which its quantifier over `s` captures as intended), from `ksemj`'s hypotheses quantified over the level valuations and constructors where they mention them, with the two facts whose values bind a level variable written with it renamed, so that the hypotheses mention no `s` (`kfree.py`: free occurrences of a set variable).
`kniota`: the restored iota rule of every constructor of the auxiliary block at every level valuation: krmall0 at each level valuation `s` with the preimage map `( L" ` s )` (its `SEMSALL` from `ksemall`), from hypotheses that mention no `s` (the restored model written with its bound variables renamed).
`knrty`: at a level valuation, the restored recursor of every former of the auxiliary block lies in its type at the restored constant values `V` (krecty at each former with `kfam`'s facts; krecty's conversion map is used with its own bound variables, `kalpha` relating it to krmall0's spelling). `kvrr`: `V` and the new model `T'` agree at a recursor's name. `krstss`: `krstsem` at the level valuation `s` itself (through a fresh variable). `knrent`: the entries of the restored recursors, `( ( T' ` ( R ` e ) ) ` s ) e. ( ( KI ` ( ( KRst ` ( D KMrt e ) ) ` <. (/) , M' >. ) ) ` <. s , <. f , T' >. >. )` for every former, level valuation and tail (closedness of the recursor type, `krstss`), from a context that mentions no level valuation (`kquant.py`: quantifying a lemma's context over the level valuations and a set of constructors, `k85g`'s loop made generic).
`kncty`, `kncent`: the entries of the original constructors with their declared types `( C" ` j )` at `T'` (`kontyp` at `U`, `kinmo` with the declared type's names, closedness for the tails). `knfent`: the entries of the original formers, from their entries at `U`.
`knx1`, `knx2`, `knmod`: the environment after a nested step, `EXTN`, is `E` with the original formers (level count `L`), the original constructors with their declared types, the restored recursor of every former and the restored iota rule of every constructor (level count `K"`, terms restored by `KRst` with the templates `M'`); `T'` is a model of it when the entries hold and `T'` agrees with the old model `T` on `dom ( 1st ` E )` through `U` (`kmodagr`, `kmodx1`, `kmodx2`).
`kmindexrh`: Step 4c's model with all its facts: the conclusion of `kmindexrg` together with the per-constructor, per-former and per-level facts of Step 4c's typing lemmas at the model (`PERJ`, `PERE`, `SEMSR`), which `kmindexr`'s proof establishes; the nested step takes its auxiliary model from here. (`kfam` no longer lists krecty's `HMT` and `HN` among its hypotheses; it derives them from `khmv` and `khnp`.)
`kn4gs`, `kn4gj`, `kn4ge`: Step 4c's per-constructor, per-former and per-level facts at the auxiliary model (`SEMSR`, `PERJ`, `PERE` of `kmindexrh`) as separate statements, one per fact. `kn4j`, `kn4e`, `kn4e13`, `kn4e14`, `kn4al`: the 82 members of the nested step's final context (the union of the hypotheses of `knmod`'s sources, with Step 4c's old names `dom ( 1st ` E )` and the base valuation `R0`) that are these facts at a constructor, a former or a constructor's owner and at a level valuation or the block's levels `SGN` of one, possibly under a guard on the owner, or a conjunct of such a fact at the parameters' valuation `R0` (no parameters), or a fact of Step 4c's admissibility with its bound variables renamed (`kn4c.py`: the final context, the recipes, `split_all`, `inst_prove`).
`knp32`, `knp111`, `knp122`, `knp124`, `knp149`, `knp150`, `knp157`, `knp195`, `knpren1`, `knpren2`: the members of the nested step's final context that are composite (the per-constructor syntactic facts, the minor premises' facts `PCF`, the facts particular to auxiliary and original owners, the rule's per-former facts, ...) or needed facts with other bound variables, from Step 4c's facts and the facts they are built of (`kplan.py`: a planner that introduces quantifiers over level valuations, constructors and formers, guards and conjunctions down to atoms, takes an atom from Step 4c's facts at the current constructor, former or owner and level valuation, or else from a needed fact, its closure over the variables and guards in scope, written with canonical bound variables).
`kn4u`: needed facts of the nested step that follow directly from Step 4c's model: the old model is an assignment, it agrees with the auxiliary model on the old names, the original formers' entries and the recursors' entries of the auxiliary block hold at it (`U KMod EXTM` at the entries of `EXTM`, written with its bound variable renamed for `kmodbr`'s `$d`), and `R0` is the parameters' valuation of every constructor at every level valuation and at the block's levels of one (no parameters, `kxt0r`).
`kvcj`, `kvrt`: the values the nested step's model gives the original constructors (`VCJ`, curried values of the declared types at the auxiliary constructors' bodies) and the restored recursors (`VRT`) are families in `LW` over the level valuations (`kculwc`: a curried value is in `LW` when its binder domains are).
`kgvk`, `kt1d`, `kndm`, `kndp`, `kndc`, `kndr`, `kndl`, `kndag`, `kndagy`, `kndef`: the model of the nested step from its definitions (`T1`, `T'` the two model updates, `V` the restored constant values, `L"` the preimage maps, all at the base valuation `R0`): the facts of the final context about them, from `kgt`, `kgt2`, `kgv`, `kgvc`, `kvcj`, `kvrt`, `kagyn`, written with the final context's bound variables; `kgvk`: an auxiliary constructor's name takes its template's value (the recorded constructor at the occurrence's levels applied to its argument) at the level valuations of the final context, since the template mentions only the old names and the original formers' names, where the two models agree (`kinmo`).
`knhmr`, `knhc`, `knpcf`: the minor premises' facts of the nested step's final context at every level valuation and constructor: `KTo` maps a recursive field's auxiliary target former's value at Step 4c's model into its value at the restored constant values (`khmv`), the constructor fact `HC` (`khc`) and the minor premises' binder facts (`kpcf`), written with the per-constructor maps `H'`, `F'`, `K'`, `O'` (`kpcjn`, `kpcfn`: `kpcj` and `kpcf` without the constructor fact, since `khc` needs one of their conclusions).
`kfsnm`, `kvinm`, `knrec`: the value of an inductive type former depends only on the values of the constants that the declaration's types mention (`kvinm`; `kfsnm` for the constructor fields with matching indices); hence Step 4c's model gives the recorded blocks' formers and constructors their canonical values (`KVi`, `KVc`) when the old model does, since the two agree on the old names (`knrec`).
`knarg`, `knhr0`: the argument of each nested occurrence, typed by a derivable judgment in Step 4c's extension of the environment by the auxiliary block (where the original formers are declared, so the argument may be one of them) against the recorded former's parameter domain at the occurrence's levels, extends `R0` to a valuation of that parameter at Step 4c's model (`kderxt`, `kiinsl`, `kxtsnoc`); and at `KMut` the domains of the auxiliary block's recursive fields are subsets of `1o` at every level valuation (`kmhr0`).
`knfin`: the nested step's model `T'` satisfies the extended environment, in deduction form: the nested declaration's conditions are hypotheses `( ph -> A )`, Step 4c's model with its facts `( ps -> B )` and the definitions of `T1`, `T'`, `V`, `L"` `( ch -> C )`, so every step carries the short antecedent `( ( ph /\ ps ) /\ ch )`; the lemmas of k86 and k87 are applied in an order where each one's hypotheses are conditions or earlier conclusions. Step 4c's level count of the auxiliary recursors is the class variable `M"` here, apart from the constructor map `M` (with one variable for both, `( M ` j )` would be `(/)` for every constructor, since a natural number contains no ordered pairs, and only containers with one constructor would pass).
`knkmx`, `knbody`, `knstep`: the nested step. `knkmx`: Step 4c's admissibility gives the hypotheses of `kmindexrh` and the facts of `KMut`'s model; `knbody`: the definitions of `T1`, `T'`, `V`, `L"` are sets, so `knfin` gives a model of the extended environment for every model of Step 4c's facts; `knstep`: an environment with a model, extended by a nested inductive declaration that meets its conditions (deduction form, about 230 hypotheses `( ph -> A )`), has a model.
`krstnm`: with no parameters, `KRst` replaces the constants of `dom M` by their templates at the constants' levels and keeps the rest, so a restored expression mentions names in `Z` when its expression mentions names in `Y`, the templates mention names in `Z` and every name of `Y` outside `dom M` is in `Z` (`knminsl`; for the scoping of the extended environment).
`kscpext`, `kmnmyr`, `kndscp`: the environment after a nested step is scoped. `kscpext`: a scoped environment extended by entries whose types, and rules whose sides and types, mention names in a set `W` of declared names of the extension is scoped; `kmnmyr`: the first part of `kmindscpr` (the old names with a mutual block's names are a set of naturals, and the recursors' types and the iota rules' sides and types mention only them); `kndscp`: `EXTN e. KScp` with `W` the old names, the original formers' and constructors' names and the recursors' names (the templates `M'` mention only old names, by the cases of `dom M'`; the restored recursor types and iota rules by `krstnm`, the auxiliary names outside `dom M'` being original names).
`krstcl`, `kclext`, `kndcl`, `kndev`: the environment after a nested step is an environment with closed entries. `krstcl`: with no parameters, `KRst` keeps an expression closed at every depth when the templates are closed (`kclinsl`, `kclmono`; binders raise the depth); `kclext`: an environment with closed entries, extended by entries with closed types and rules with closed sides and types, has closed entries (with `kmextclr`'s bound variables); `kndcl`: `EXTN` has closed entries when `E` has (closed types of the auxiliary block and of the original constructors, closed templates); `kndev`: `EXTN` is an environment (`krstex` for the restored terms, the recursors' level count `K"` a natural number).
`krecag`, `krecun`: the record of blocks for the environment invariant with nested declarations. `REC ( Y , B , T )`: every recorded block (an inductive declaration with one type former, in Step 4a's form) has a set of names among the declared names `Y` that its types mention, with the shape facts that `kvinm` and `kvcnm` need, its former's and constructors' names are declared, and `T` gives them their canonical values (`KVi`, `KVc`). `krecag`: a model that agrees with `T` on `Y` keeps the record, for any larger set of declared names; `krecun`: adding a block.
`krec4a`: Step 4a records its block: the model of an inductive declaration that passes Lean's checks (`kindexag`'s facts) gives the block its record in the extended environment, with the old declared names as the names its types mention (the shape facts from Lean's checks, with `kbdex` and `kspex` for the index arguments of the constructors' result types), its former and constructors declared by the new entries, and the canonical values at the new model (`kvinm`, the new model agreeing with the old one on the old names).
`krecw`, `knenvestep`: the invariant of the environments with nested declarations. An environment comes with a record of blocks (blocks of Step 4a's form in the set `KBLK`); the invariant `YG` holds of a pair `<. e , b >.` when `e` is scoped, has a model and closed entries, `b C_ KBLK`, and some model of `e` keeps the record (`REC`). `ADMNG`: the nested declaration's conditions as the environment relation states them (Step 4c's admissibility of the auxiliary block in the mutual block's form, the nested data's conditions, the recorded block of every auxiliary former in the record, the recursors' level count a natural number). `krecw`: the recorded blocks' formers and constructors have their canonical values at a model that keeps the record; `knenvestep`: an environment in the invariant with its record, extended by a nested declaration that meets `ADMNG`, is in the invariant with the same record (`kndev`, `kndscp`, `kndcl`, `knstep`, now with the new model's agreement with the old one on the old names, and `krecag`). Deduction form (hypotheses `( ph -> A )`), so the steps carry the short antecedent `ph`.
`kyg4a`, `kyg4ar`, `kyg4b`, `kygm`, `kygs`: the invariant `YG` is kept, with the record unchanged, by an inductive declaration with one type former, with recursive fields, a mutual block and a structure (the step's model agrees with the given one on the old names: k60b's `kindexag`, `kindexarg`, `kmindexarg`, `kmodsg`; `krecag`); `kyg4ar` also records the declaration's block when it lies in `KBLK` (`krec4a`, `krecun`). The extended environments are in the invariant of KEnvF by `kenvcstep`, `kenvdstep`, `kmenvestep`, `kenvfstep`.
`kygdef`, `kygbase`: the invariant `YG` for definitions and opaque declarations (the given model updated at the new name, `kdefmod`, `kopqmod`, agrees with the given one on the old names, `kdefagr`, and keeps the record; the extensions are in KEnvF's invariant as in `kenvcss`) and for the environments with structures with the empty record.
`df-kenvg`, `kygcl`, `kenvgss`, `kenvgind`, `kenvgcons`, `kenvfg`, `kenvgadddef`, `kenvgadd4a`, `kenvgadd4ar`, `kenvgadd4b`, `kenvgaddm`, `kenvgadds`, `kenvgaddn`: the environments with nested inductive declarations. KEnvG (`df-kenvg`) is the least set of pairs of an environment and a record of blocks that contains every environment with structures (KEnvF) with the empty record and is closed under definitions and opaque declarations, inductive declarations with one type former (with or without recording the block, which must then lie in `KBLK`), declarations with recursive fields, mutual blocks, structures, and nested inductive declarations that meet `ADMNG` (Lean's checks for the auxiliary block and the nested data, and the recorded block of every auxiliary former in the record). `kygcl`: the invariant `YG` meets the eight clauses (the step lemmas of k88c-k88e); `kenvgss`: KEnvG is in the invariant; `kenvgind`, `kenvgcons`: the environment of every pair in KEnvG is scoped and has a model, so no closed term has type `forall p : Prop , p` in it; `kenvfg`: KEnvF with the empty record is in KEnvG; `kenvgadd*`: KEnvG is closed under the eight kinds of declarations.
`kadmopt`, `kenvgopt`, `kconsopt` (k89a): Lean's `Option` (Lean 4.36.0's export, `INDS.ndjson.xz`, with the two changes of notation of the Nat smoke test) passes the admissibility clause of a declaration with one type former at the prelude, with names 16 (Option), 17 (none), 18 (some), 19 (recursor); the evaluator of k53 learned spines past the head and arguments (`KSp`, `KAg`), telescopes (`KTl`, `KTy`), instantiation (`KInst`, `KBa`, the identity level list at a level list) and the typing of bound variables in a context (`kdrlk0`, `kdrlks`, `kdrbvar`), which the universe bound of `some`'s field and the typing of the result's parameter argument need. `kenvgopt`: the prelude extended by Option, paired with the record holding Option's block, is in `KEnvG` (`kenvfg`, `kenvgadd4ar`, the block in `KBLK`); `kconsopt`: no closed term has type `forall p : Prop , p` there.
`kadmnestr`, `kadmnestv`, `kadmnesth`, `kenvgnesth`, `kenvgnest`, `kconsnest` (k89b): the nested declaration `inductive T | node : Option T -> T` at the environment of `kenvgopt`. Its data as Lean's kernel translates it (`gen4d.py`): the auxiliary block with formers T (20) and the copy of `Option T` (22), constructors T.node (21), the copies of none (23) and some (24), recursors 25 and 26; the occurrence `Option.{0} T` with Option's recorded block; the constructor map; the templates `Option.{0} T`, `@Option.none.{0} T`, `@Option.some.{0} T`; the declared type `Option T -> T` of T.node; the per-constructor maps of the restored recursors. `kadmnesth` (under the hypothesis `D = ...` naming the auxiliary block, which keeps the statements small): the data pass `ADMNG`, the checks of the nested clause of `df-kenvg`; the evaluator of k89a learned recursor types (`KMrt`), `seqom` iteration, `KMtl`, `KMmn`, quantifiers over finite sets, restricted classes and differences, constants in unions of ranges, and alpha-renamed maps. The leaves quantified over a lift amount `r e. _om` or a level valuation `s0 e. ( _om ^m _om )` come from `kadmnestr` and `kadmnestv`, which prove them at a class variable `Z` in that set (weak deduction theorem: `dedth`, `elimel`). `kenvgnest`: the environment of Option extended by T, paired with the record holding Option's block, is in `KEnvG` (`kenvgaddn`); `kconsnest`: no closed term has type `forall p : Prop , p` there.
`kadmsubt`, `kenvfsubt`, `kconssubt` (k90a): Lean's structure `Subtype` (Lean 4.36.0's export, `INDS.ndjson.xz`, with k38's two changes of notation) passes the admissibility clause `ADMS` of `df-kenvf` at the prelude, with names 16 (Subtype), 17 (Subtype.mk), 18 (Subtype.rec) and the projection names 19 (Subtype.val) and 20 (Subtype.property): the first structure of the smoke tests with fields (a dependent second field in `Prop`, two parameters, one of them a predicate, the sort `max 1 u`). The evaluator of k89a learned the typing of applications of bound variables (`kdrappdf`, for the field `p val`), levels at a valuation (`kevsv`, `kevmv`, `kev0v`: the universe bound of the fields and the elimination criterion) and the range of a map on `1o` (`fmptsng`, `rnsnop`: the names of the extension, for the projection names' freshness). `kenvfsubt`: the prelude extended by Subtype, its two projection constants and its eta and projection reduction entries is in `KEnvF` (`kenvfadd`); `kconssubt`: no closed term has type `forall p : Prop , p` there.
`kadmreq`, `krec4bag`, `krec4bun`, `krec4b` (k91a, k91b): the record of Step 4b blocks (v2 of the nested model, `DESIGN4d.md`). `REC4b ( Y , B , T )`: every recorded block (a declaration with recursive fields, in Step 4b's form) has a set of names among the declared names `Y` that its constructors' types mention, with the shape facts `kvcbnm` needs and the block's admissibility in a scoped environment whose declared names are those names outside the former's and of which the witness below is a model (`KAdmR`, `df-kadmr`: the pairs of an environment and a block that passes `ADMR` there at some level count and recursor name; `kadmreq`; `krec4b` gives it with the environment before the block), its former's and constructors' names are declared, and for some constant values `s0` that agree with `T` on those names outside the former's name, `T` gives the former `KVib` at `s0` and the constructors `KVcb` at `s0` and `T`. The witness `s0` (the model before the block was declared) keeps the record independent of how `KVib` depends on its constant values. `krec4bag`: a model that agrees with `T` on `Y` keeps the record, for any larger set of declared names (`kvcbnm`); `krec4bun`: adding a block; `krec4b`: the model of a declaration with recursive fields that passes Lean's checks (`kindexarg`'s facts) gives the block its record in the extended environment, with the old names and the former's name as the names its constructors' types mention (Lean's check on the binder domains) and the old model as the witness.
`kyh4a`, `kyh4ar`, `kyh4b`, `kyh4br`, `kyhm`, `kyhs`, `kyhn`, `kyhdef`, `kyhbase` (k91c): the invariant `YH` of triples `<. <. e , b >. , q >.` (an environment in KEnvF's invariant with closed entries, a record `b` of Step 4a blocks and a record `q` of Step 4b blocks, both in `KBLK`, and a model that keeps both records) is kept by every kind of declaration, as `YG` by k88c-k88e (`krecag` and `krec4bag` for the step's model); `kyh4ar` records an inductive declaration's block among the Step 4a blocks, `kyh4br` a declaration with recursive fields among the Step 4b blocks (`krec4b`, `krec4bun`); `kyhn` is the nested step with its auxiliary formers' blocks among the Step 4a blocks (v1).
`df-kenvh`, `koprabxp`, `kyhcl`, `kenvhss`, `kenvhind`, `kenvhcons`, `kenvfh`, `kenvhadddef`, `kenvhadd4a`, `kenvhadd4ar`, `kenvhadd4b`, `kenvhadd4br`, `kenvhaddm`, `kenvhadds`, `kenvhaddn`, `kenvhaddn2`, `kenvgh` (k91d, k91e): the environments with records of Step 4a and Step 4b blocks. KEnvH (`df-kenvh`) is the least set of triples that contains every environment with structures with empty records and is closed under the eleven steps (KEnvG's eight, the recording of a declaration with recursive fields, the recording of a structure (k102a), and nested declarations whose auxiliary formers in a set `K` have their blocks among the Step 4b blocks, k101c). `koprabxp`: an operation class abstraction of members of three classes lies in their product; `kyhcl`: `YH` meets the ten clauses; `kenvhss`: KEnvH is in `YH`; `kenvhind`, `kenvhcons`: the environment of every triple in KEnvH is scoped and has a model, so no closed term has type `forall p : Prop , p` in it; `kenvfh`: KEnvF with empty records is in KEnvH; `kenvhadd*`: closure under the eleven steps; `kenvgh`: every pair in KEnvG, with the empty record of Step 4b blocks, is in KEnvH (the class of pairs whose triple with the empty record lies in KEnvH meets KEnvG's clauses).
`kadmlist`, `kenvhlist`, `kconslist` (k91f): Lean's `List` (`rec_small.ndjson`, with k38's two changes of notation) passes the admissibility clause `ADMR` of a declaration with recursive fields at the prelude, with names 16 (List), 17 (nil), 18 (cons), 19 (recursor): the first recursive declaration of the smoke tests with a parameter, a universe parameter and a constructor with both a recursive and a non-recursive field. The evaluator of k90a learned the recursive positions of any constructor (`KRp` as a finite set of numerals: `rabun2`, `rabsnif`), quantifiers over such sets, the replacement of a telescope's body (`KRc`: `krc0`, `krcsuc`) and the typing of constants in a non-empty context (`kdrconstdf`, for the recursive field `List a` and its parameter argument). `kenvhlist`: the prelude extended by List, with the empty record of Step 4a blocks and List's block as the record of Step 4b blocks, is in `KEnvH` (`kenvfh`, `kenvhadd4br`, the block in `KBLK`); `kconslist`: no closed term has type `forall p : Prop , p` there.
`df-ktw`, `ktwv`, `ktwlw`, `ktweq`, `kfldcw`, `kzlcw`, `kbrz`, `kf42cw` (k92a-k92e): `KTw`, the conversion of an auxiliary former's trees into the recorded former's values when the recorded block of a former in `K` is a Step 4b block (v2 of the nested model, `DESIGN4d.md`): at a label of an auxiliary constructor `J` of such a former the step gives the W-tree whose label pairs the recorded constructor `M` gives `J` with the tuple of the fields' valuation `q` (`(/)` at the fields targeting `J`'s own former) and whose children are the images of the children at those fields; elsewhere `KTo`'s pair. `ktweq`: the W recursion's equation at a tree; `kfldcw`, `kzlcw`: the fields' valuation is k42d's converted by the family `GW` (an abstract conversion `Q` of the children); `kbrz`: a Step 4b label whose recursive fields have no binders branches exactly at `<. k , (/) >.`.
`kqinfn`, `kqinfa`, `kstspsb`, `kcyz`, `kstcob`, `kzrw`, `klbin`, `krx0`, `kcx0`, `ktwin1b`, `kcvwq`, `ktwin1a`, `ktwin` (k92f-k92l): `KTw`'s into direction. `kstcob`: a Step 4b former without indices whose sort is not zero, applied to its parameters at a valuation reached at the record's witness, is the coherent trees there; `kzrw`: blanking the container's recursive positions in the valuation converted with every auxiliary child converted gives the valuation converted by `GW`; `klbin`: a valuation reached through a constructor's fields at `KUt` gives a label; `ktwin1b`: at a tree of a former with a Step 4b container, `KTw` gives a coherent tree of the container (`kcocl`), under the hypotheses `SNR`, `SRC` of k24f at the parameter valuation; `ktwin1a`: v1's case; `ktwin`: every coherent tree of the auxiliary block whose former is auxiliary converts into its former's template value (`kmcoind`).
`ktwinj1`, `ktwinj` (k92m, k92n): `KTw`'s injectivity: two trees of one constructor with the same converted fields and children agreeing at the fields targeting the own former are equal; `ktwinj`: two coherent trees of one auxiliary former with the same image are equal (roots and children of the images by `lwmroot2`, `lwmfun`, `opth`).
`kontreeb`, `kxtcnvr2`, `konprew`, `kontoqaw`, `kontofaw`, `kontofnw`, `kontogw`, `kontow`, `kontreea`, `konto1a`, `kontob1` (k92o, k93a-k93f): `KTw`'s onto direction at one value, k68c-k69c's argument with `KTw`: at a fields valuation of an auxiliary constructor, Step 4c's constructor tree converts under `KTw` into the recorded constructor's value (`kontreea`) or, for a former with a Step 4b container, into the tree with the recorded label at the blanked valuation and the valuation's values at the own-former fields as children (`kontreeb`); `kontow`: a fields valuation of the recorded constructor whose recursive fields' values have preimages converts into a fields valuation of the auxiliary constructor that the conversion by `Q` takes back (`kxtcnvr2`: `kxtcnvr` with the converted earlier values reached; `konprew`: the preimage as a restricted description, by `ktwinj`); `konto1a`, `kontob1`: the two cases.
`kfilcons`, `kzrxtr`, `kfldkic`, `kontob2`, `krklab`, `krkch`, `konihw`, `konto2w`, `kontw` (k93g-k93l): `KTw` onto. `kzrxtr` (the reverse of `kzrxt`): a valuation reached through a constructor's fields at `KUt`, filled at the recursive positions with given values, is reached at `U` and blanks back to itself, under `SNR`, `SR1` (the recursive domains at `KUt` lie in `1o`) and the given values lying in the recursive domains at `U`; `kfldkic`: the domain of an auxiliary field of the recorded constructor at a valuation reached up to it is the target's template value; `kontob2`: a tree of a Step 4b container whose children and label values have preimages has one (`kvqxt`, `kzrxtr`, `kontob1`, `kbrz`); `krklab`, `krkch`: a W-tree's label has smaller rank and a child at most its rank, so a Step 4b tree's children need not be smaller; `konto2w`: the induction step, v1's for a former without a container and, with one, induction over the container's coherent trees of rank at most the value's (`kcoind`, `kstcob`); `kontw`: every value of an auxiliary former's template is `KTw` of a coherent tree of the former (`tfis2`).
`kontcfaw`, `kontcfnw`, `kontypw`, `krcvmw`, `krcvmbw`, `krcvnxw`, `krcvnw`, `krcvn2w`, `krectyw`, `krectybw` (k94a-k96b), and `kpcjw` ... `ksemsaw` (k96c-k97l, one v2 copy of each of k75c-k83b's theorems whose statements mention `KTo`): k70-k83 regenerated for `KTw`. The original constructors' values and typing, the conversion of motives and minor premises, the restored recursors' typing and the restored iota rules up to `krmall0w` and the model facts `khm1w`, `khjw`, `khjiw` (from `ktwin`, `ktwinj`, `kontw`) are v1's arguments with `KTw` in place of `KTo`; the copies are made by a converter from v1's generators (theorem names with `w` appended, the statement variable `K` renamed where `KTw`'s own `K` would clash) and checked to mention no `KTo`.
`ktwin1as`, `ktwin1bs`, `kontreesa`, `kontreesb`, `kctvw`, `kctvb`, `kchv0`, `kctvbt`, `kfvcw`, `khciia`, `khciib` (k98a-k98g): the constructor fact `HC` for a constructor of an auxiliary former. `ktwin1as`, `ktwin1bs`: into at one tree with the converted fields' reachability through the recorded constructor's fields exported (and, for a Step 4b container, the converted label's membership in the labels at the witness); `kontreesa`, `kontreesb`: the onto direction's constructor trees with the tree named as the body of Step 4c's constructor value; `kctvw`: v1's `kctv` with the family `GQ`; `kctvb`: with the record's `KVcb` at the witness, the restored value of an auxiliary constructor at the rebased converted fields is the body of the recorded constructor's value, a W-tree (`kvcbval`, `kfcbfd`, `kcuapp`); `kctvbt`: that tree is `KTw`'s value (label by `kzrw`, branches by `kbrz`, children by `kchv0`); `kfvcw`: `kfvc` with `Q` the map `KTw` (`QDEF`); `khciia`, `khciib`: `KTw` of an auxiliary constructor's value at a minor premise valuation's fields is the restored value at the converted fields, without and with a Step 4b container.
`kontgfaw`, `kontgfnw`, `kontgxw`, `kontgifw`, `kontgiw`, `kgvcw`, `kfcnfdw`, `khciiiw`, `khcw` (k98h-k98k): the constructor fact `HC` at an original owner (k84e-k84g with k93b's preimage family `GI`, k92f's `GQ` and `QTW`), and `khcw`, the whole fact `HC` with the owner's three cases (original; auxiliary without, with a Step 4b container).
`khnpw`, `kgt2w`, `krvrw`, `kfamw`, `ksemjw`, `ksemallw`, `kniotaw`, `knrtyw`, `knrentw`, `knctyw`, `kncentw` (k99a-k99i, v2 copies of k85-k86's theorems whose statements mention `KTo`): the nested step's per-level facts and the iota rules, the recursors' and the original constructors' entries for `KTw`. In the final names (`knamesw`), kontw's map `Q` is its value `QM`, the map `KTw` at the lemma's level list (the level valuation for an original constructor, its block's levels `SGN` for the auxiliary ones), and kontw's witness map `B` is `S"`, apart from krmall0's targets `B`; `khcw`'s hypothesis `QDEF` becomes an identity.
`knp128w`, `knp166w`, `knp167w`, `knp168w`, `knpren1w`, `knpren2w`, `kvcjw`, `kvrtw`, `kt1dw`, `kndcw`, `kndrw`, `kndlw`, `kndefw`, `knhmrw`, `knhcw`, `kpcjnw`, `kpcfnw`, `knpcfw`, `kqmapw` (k100a-k100e): k87c-k87g over v2's final context (`kn4cw`); a lemma whose statement is k87c's keeps k87c's name. `kndefw` gives kgvk's fact at an auxiliary constructor's name for the owners without and with a Step 4b container; `kqmapw`: at every level valuation, at the level list and at its block's levels, `QM` takes a tree to its conversion, which lies in `LW` (`ktwlw`).
`knrecw`, `knargw`, `ksrcw`, `knfinw`, `knbodyw`, `knstepw` (k100f-k100j): the nested step for `KTw`. `knrecw`: Step 4c's model gives the recorded blocks' formers and constructors their values, `KVi`, `KVc` for a former without a Step 4b container (as `knrec`), and for a former in `K` the record's values at the witness `S"`, `KVib` and `KVcb` (agreement on the old names, `kvcbnm`); `knargw`: the occurrence's argument at Step 4c's model in the parameter's domain at the witness (`knarg`, `kxtnm`); `ksrcw`: `SNR`, `SRC`, `SR1` at Step 4c's model and the argument as instances of their forms for every level valuation, recorded constructor, parameter valuation at the witness and model that agrees with the old model on the old names; `knfinw`, `knbodyw`, `knstepw`: k87j, k87k for `KTw`, so an environment with a model extended by a nested declaration whose auxiliary formers' recorded blocks are Step 4a or Step 4b blocks has a model, under the conditions of `knstepw`.

`kgenu`, `kgensw`, `krec4bk`, `krecwn`, `kchw`, `kyhnw` (k101a-k101c): the nested step in `KEnvH` with Step 4b containers. `kgenu`: at a declaration with recursive fields that passes `ADMR` in a scoped environment with a model `T`, at a level valuation and an assignment `U` that agrees with `T` on the environment's names and gives the former its value, at every constructor and every parameter valuation reached at `T`: `SNR`, and the recursive fields' domains at `KUt` contain `(/)` and lie in `1o` (`SRC`, `SR1`; k36b's `klsjall` and k35e's `khr0`, with the parameter valuation moved by `kxtnm` and `kxtdm`). `kgensw`: k100h's general forms of `SNR`, `SRC`, `SR1` from that admissibility, for a model that agrees with `T` on the environment's names and gives the former its value, and the parameter valuations at both models the same (k37b's derivation of the leaves `ADMR` leaves out). `krec4bk`: the same from the record of a Step 4b block (`REC4b`'s body; `kadmreq` gives the admissibility's level count and recursor name), with the former's and the constructors' values. `krecwn`: k88c's `krecw` for the auxiliary formers outside `K`. `kchw`: a model that keeps the record of Step 4b blocks has witnesses for the auxiliary formers in `K`, chosen as one function on the formers (the axiom of choice, `ac6sg`). `kyhnw`: an environment in the invariant `YH` with its records, extended by a nested declaration that meets `ADMNGW` (the syntactic conditions of `knstepw`, the blocks of the auxiliary formers in `K` among the Step 4b blocks and of the others among the Step 4a blocks), is in `YH` with the same records; `KEnvH`'s clause for it and `kenvhaddn2` are in k91d.

`kadmnlr`, `kadmnlv`, `kadmnlh`, `kenvhnlh`, `kenvhnl`, `kconsnl` (k101d): the nested declaration `inductive T | node : List T -> T` at the environment of `kenvhlist`, the smoke test of `KEnvH`'s nested clause with a Step 4b container. Its data as the kernel translates it (`gen4d.py`): the auxiliary block with formers T (20) and the copy of `List T` (22), constructors T.node (21), the copies of nil (23) and cons (24), recursors 25 and 26; the auxiliary former in `K = { 1o }`, its block List's recorded Step 4b block; the templates `List.{0} T`, `@List.nil.{0} T`, `@List.cons.{0} T`; the copy of cons with two recursive fields (the head targets T, the tail the copy of `List T`). `kadmnlh` (under the hypothesis naming the auxiliary block, as k89b's `kadmnesth`): the data pass `ADMNGW`; the evaluator is k89b's over k91f's, which knows the recursive positions of List's constructors; the leaves quantified over a lift amount or a level valuation come from `kadmnlr` and `kadmnlv`. `kenvhnlh`, `kenvhnl`: the environment of List extended by T, with List's block in the record of Step 4b blocks, is in `KEnvH` (`kenvhaddn2`); `kconsnl`: no closed term has type `forall p : Prop , p` there.

`krec4a0`, `krecdss`, `kyhsr` (k102a): a structure records its block among the Step 4a blocks, so that a structure (as Lean's `Array`, through which `Lean.Syntax` nests) can be a container. `krec4a0`: k88b's `krec4a` without the recursor's value (the model of a structure step, `kmodsg`, gives the former and the constructor their canonical values and agrees with the old model on the old names); `krecdss`: the record of a block holds for any larger set of declared names; `kyhsr`: an environment in the invariant `YH` with its records, extended by a structure declaration that passes `ADMS`, is in the invariant with the structure's block added to the record of Step 4a blocks. `KEnvH`'s clause for it and `kenvhaddsr` are in k91d.

`kadmarr`, `kenvharr`, `kconsarr` (k102b): Lean's structure `Array` (Lean 4.36.0's export, `INDS.ndjson.xz`, with k38's two changes of notation; names 20 (Array), 21 (Array.mk), 22 (Array.rec), projection name 23 (Array.toList)) passes `ADMS` at the environment of `kenvhlist`: the first structure of the smoke tests whose field applies a declared inductive type to a parameter (`List a`, typed by `kdrconstdf` in the context of the parameter). `kenvharr`: the extension, with Array's block as the record of Step 4a blocks and List's block as the record of Step 4b blocks, is in `KEnvH` (`kenvhaddsr`); `kconsarr`: no closed term has type `forall p : Prop , p` there.

`kadmnar`, `kadmnav`, `kadmnah`, `kenvhnah`, `kenvhna`, `kconsna` (k102c): the nested declaration `inductive T | node : Array T -> T` at the environment of `kenvharr`, nested as Init's `Lean.Syntax` is: the kernel's auxiliary block has the formers T (24), the copy of `Array T` (26) and the copy of `List T` (28), since Array.mk's field `List T` is nested in turn; constructors T.node (25), the copy of Array.mk (27), the copies of nil (29) and cons (30); recursors 31, 32, 33. The copy of `Array T` has its block among the Step 4a blocks (Array's, recorded by `kenvhaddsr`), the copy of `List T` among the Step 4b blocks (`K = { 2o }`); the copy of Array.mk has one field, targeting the copy of `List T`. `kadmnah` (under the hypothesis naming the auxiliary block): the data pass `ADMNGW`, all 268 conditions; the leaves quantified over a lift amount or a level valuation come from `kadmnar` and `kadmnav`. The environment of `kenvharr` is written out (its singleton ranges of entries, the names, and the first bound variable of its `seqom` maps renamed) since the nested clause keeps `E` apart from the bound variables `j`, `j'`, `k` of the structure step's extension. `kenvhnah`, `kenvhna`: the extension by T is in `KEnvH` (`kenvhaddn2`); `kconsna`: no closed term has type `forall p : Prop , p` there.

`kmspz`, `krecdomp`, `kontreep` (k103a), `kontoqap`, `kontofap`, `kontofnp`, `kontogp`, `konto1p`, `konto2p`, `kontop` (k103b), `kresx`, `kcodomp` (k103c), `kontcfap`, `kontcfnp`, `kontypp` (k103d): the first part of v3, nested declarations whose auxiliary block has parameters (`DESIGN4d.md`). `kmspz`: the value of a recursive field's codomain at earlier values reached from the parameters' valuation `Z` (k42c's `kmchild` without the label and the branch); `krecdomp`, `kontreep`: `krecdom` and `kontree` at a general `Z` (the fields valuation joined to the parameters' by `kxtjoin`). k103b and k103d load k69b-k69e and k70b-k70c as variants (`kvar.py`: a generator module's source with checked replacements) without the hypothesis `P = 0`: `KTo` onto at `Z` (`kontop`; `kxtcnvr2` gives each field's step the rebased earlier values as a fields valuation reached from `Z`), and the typing of an original constructor's value over its fields at `Z` (`kontypp`). `kresx`: with no indices, a constructor's result type has the same value at two valuations with the same shift by the fields (`kisp`, `kict`, `kawext`).

`KPo` (k104a, a new definition with its recursion equations), `krstmd1`, `kfcofd`, `kshfcons`, `krstsem1` (k104b): the restoration's semantics with one parameter. `( ( KPo ` A ) ` <. d , <. P , <. m , L >. >. >. )` is `1o` when every application spine of `A` headed by a constant named in `m` with exactly `P` arguments has the parameters' bound variables at depth `d` as its arguments and the levels `L`, and no such constant occurs otherwise. `krstsem1`: with `P = 1o`, under `KPo` and a valuation whose shift by `d` is reached through the parameter's binder, the restored expression's value at `T` is the expression's value at `T` updated at the template names by the templates curried over the parameter (`KCu`). With two or more parameters `df-krst` instantiates the template one argument at a time without lifting the arguments, which differs from Lean's simultaneous substitution (`DESIGN4d.md`); v1 (`P = 0`) and one parameter are not affected.

`kmrtzp` (k105a), `kmotvp`, `krcvmwp`, `krcvmbwp` (k105b), `krcvnxwp`, `krcvnwp` (k105c), `krcvn2wp` (k105d), `kfapz`, `krectywp` (k105e), `krectybwp` (k105f): v3's recursor typing, k92-k96b's chain at a parameters' valuation `Z`. The recursor type is used through its body after the parameters (`RT1`), the valuations below the motives are based on `Z` instead of `R0`, a former's value is its constant's value applied to `Z` (`AX`, `kfapz`), and the hypotheses quantified over arbitrary valuations are restricted to those that are `Z` past the binder.

`kbasp`, `kliftba` (k106a), `kmnrzp` (k106b), `kiliftagp`, `kfapzn` (k106c), `kpcjwp` (k106d), `kpcfwp` (k106e), `krecapwp` (k106f): the minor premises' facts with parameters: a recursive field's domain is its target's constant applied to the parameters' bound variables (`kbasp`: the spine's shape, `kliftba`: its lift), and a constructor's field domains are compared at valuations that agree on the parameters (`kiliftagp`).

`krcnvwp` (k106g), `kctvalwp`, `kcnvvalwp` (k106h), `kcvsagwp` (k106i), `ktytrwp` (k106j), `kargagwp` (k106k), `kctd2wp`, `kcnvd2wp`, `kcnvshwp` (k106l), `kapptrp` (k106m), `klhstrwp` (k106n), `kfldjqwp` (k106o), `kihtrwp` (k106p), `kfapb`, `kfldtgp`, `kfldvp` (k106q), `krihallwp` (k106r), `krlhswp` (k106s), `kcvsentwp` (k106t), `kihtyp` (k106u), `kihtyallwp` (k106v), `kmoteqwp` (k106w), `kncvwp` (k106x), `kfldktwp` (k106y), `kxtrlp` (k106z), `kreachp` (k107a), `kcvsshwp`, `krrhswp` (k107b), `kcnvmotwp` (k107c), `kriowp` (k107d): v3's rule chain (k96f-k96y) at a parameters' valuation `Z`. A recursor constant applied as in a rule is its value applied to `Z` and then to the motives, the minor premises and the major premise (`kapptrp`, by `kawcmp` and `kawext`); a recursive field's type is its target's constant applied to the parameters (`kfldtgp`, `kfldvp`); since the fields' domains refer to the parameters, a converted field is compared with the original through the equality of the unlifted prefixes, which agree below the field and are `Z` past it (`krcnvwp`, `kxtrlp`). `kriowp`: at a rule valuation reached from `Z` at the restored constant values, the two sides of rule `J` have the same value, which lies in the value of the rule's type.

`krmiotrwp` (k107e), `krmiotrfwp` (k107f), `krstcl1` (k107g), `kex4`, `krstbl1`, `krstbf1`, `krmiorstwp` (k107h), `kmajvp`, `khmqwp` (k107i), `khmqallwp`, `krmiorsthwp` (k107j): v3's restored rules (k96z-k97f). A valuation of a rule's binders reached at the restored constant values splits (`kxtsplit`) into the parameters' valuation and a valuation of the rest reached from it, where `kriowp` applies; its facts that mention the parameters' valuation become hypotheses for every parameters' valuation, and the major premise facts (`khmqwp`, with `kmajvp`: a rule's major premise is the constructor's value applied to the parameters' values and then to the fields) hold at every rule valuation (`khmqallwp`). The restoration with one parameter: `krstcl1` keeps expressions closed when the templates are closed below `1o`; `krstbl1`/`krstbf1` evaluate a restored lambda or product over the parameter at the tail `R0` by `krstsem1` (the binder type mentions no template name, `krstid`, `kinmo`; the body's valuations are reached through the parameter's binder, `kxtcons`); so `krmiorstwp`: the restored rule `J` holds at the new constant values at every tail when the restored constant values are the constant values updated by the curried templates, given the rule terms' shape (lambdas and a product over the parameter, `KPo` of their bodies) as hypotheses.

`kontoqawp`, `kontofawp`, `kontofnwp`, `kontogwp`, `kontowp` (k107k), `kontreeap`, `kontreebp`, `konto1ap`, `kontob1p` (k107l), `kfldkicp`, `kontob2p`, `konto2wp`, `kontwp` (k107m): `KTw` onto at a parameters' valuation (k93's lemmas without `VNP`, loaded as variants as k103b does for `KTo`: the auxiliary field's step uses `krecdomp` (k103a), and the constructor trees join the fields valuation to the parameters'). `kaxup` (k107n): an auxiliary former's value at Step 4c's model applied to a parameters' valuation is its set of coherent trees there. `kaxuallwp`, `khm1wp`, `khjwp`, `khjiwp` (k107o), `khmvwp` (k107p): the model facts of `KTw` at a parameters' valuation, at Step 4c's model and at the restored model. `krmall0wp` (k107q): the restored iota rules of every constructor at a level valuation, the hypotheses grouped for the nested step as in k97h. `ksemsawp` (k107r): four of its per-level hypotheses at every parameters' valuation. In the restored rules the minor premises' conversion `Y'` and the preimage map `L'` are families indexed by the parameters' valuation.

## Not covered

* Nested blocks through containers other than single inductive
  declarations (with or without recursive fields: k89b checks the nested
  clause of `KEnvG` on `inductive T | node : Option T -> T`, k101d the
  nested clause of `KEnvH` on `inductive T | node : List T -> T`). The
  blocks recorded by the steps of single inductive declarations and of
  structures (k102a, Lean's `Array` recorded in k102b) can be containers
  (k102c checks `inductive T | node : Array T -> T`, nested as Init's
  `Lean.Syntax`); a mutual block cannot yet. The nested declaration
  itself is restricted (v1): its auxiliary block has no parameters and
  its formers have no indices, in each constructor the fields that
  mention a former of the block come last, and each container has one
  parameter. `Lean.Syntax` meets these restrictions; a nested type with a
  parameter, such as `inductive Tree (a : Type) | node : a -> List
  (Tree a) -> Tree a`, does not (v3, in progress: k103 has `KTo` onto and
  the typing of the original constructors at a general parameters'
  valuation, k104 the restoration's semantics with one parameter, k105
  the recursors' typing and k106-k107 the rules at a parameters'
  valuation and the restored rules at every tail with the parameters'
  valuations quantified, and k107k-k107r `KTw` onto and its model facts
  at a parameters' valuation; the model of the nested step with
  parameters, the step and the smoke test remain, and two or more
  parameters need `df-krst`'s simultaneous substitution). The kernel turns a nested block into a mutual one with auxiliary
  formers and then restores the nested occurrences in the recursors;
  `gen4d.py` transcribes this and agrees with Lean's export on Init's
  nested block `Lean.Syntax` (`initcheck.sh`) and on the six blocks of
  `nest_small.lean` (`build.sh`; among them a block with a parameter, a
  container with two parameters and a nested field before another); k60-k88 build the model of
  the restored environment and the environments `KEnvG` (`DESIGN4d.md`). Structure eta (with the unit-like rule) and projections
  are covered by k54-k59 for structures whose sort is not syntactically
  `Prop`: a projection `Expr.proj S k e` is read as the projection constant
  applied to the parameters and `e`, and Lean's projection reduction and
  eta for structures are entries the declaration step adds (`DESIGN4e.md`).
  For a structure in `Prop`, eta follows from proof irrelevance and a
  projection is read as the recursor applied to the field selector. Mutual
  blocks are covered by k39-k53: the recursor construction is transcribed and checked
  in Python (`gen4c.py` agrees with Lean's export on the five mutual blocks
  of `mut_small.lean`, exported as `mut_small.ndjson`, and on Init); in
  Metamath the recursor definitions (k39), the model of the formers and
  constructors with the formers' typing (k40), the recursor's structure
  (k41), the recursion of the recursors' values at every tree (k42), the
  recursors' and constructors' typing (k43), the iota rules (k44-k46), the
  environment step (k47-k51), the environments `KEnvE` with their
  consistency (k52) and the check on the block `Q1`, `Q2` (k53)
  (`DESIGN4c.md`). Single
  inductive declarations with recursive fields are covered by k23-k37
  (k23-k24 the recursor's definitions and the values of the type former
  and constructors with their typing, k27-k28 the recursor's value with
  its typing, k30-k31 the iota rules at every tail and the names of the
  rule terms, k32-k33 the model and scoping of the extended environment
  under semantic hypotheses, k34-k36 those hypotheses from the
  admissibility conditions, k37 the environments `KEnvD` and their
  consistency, k38 the check on Nat). In layers 2-3, Eq, Nonempty, Quot, W,
  PSigma, PSum, ULift, False and Acc (Carneiro's eight fixed inductive
  types, with Quot) and Iff are built-in formers, with Lean's dependent
  eliminators. In the Lean4Lean layer, Eq, Iff, Nonempty and Quot are
  prelude declarations (k7-k9), and single inductive declarations without
  recursive fields are covered by k12-k22 (k12 the recursor, k13 and k14
  the semantics of telescopes, k15 the values of the type former and
  constructors with their typing, k16 the recursor's value with its typing,
  k17 the iota rules at the tail `R0`, k18 the closedness of the rule terms
  and the rules at every tail, k19 the names they mention, k20 the model
  and the scoping of the extended environment under semantic hypotheses,
  k21 those hypotheses from the admissibility checks, k22 the environments
  `KEnvC` and their consistency). The hand transcription of the prelude's
  recursors and computation rules (Lean4Lean leaves `addInduct` as
  `sorry`) agrees symbol for symbol with Lean 4.36.0's export
  (`lexp.py`); Lean's built-in quotient reduction is not exported, and the
  transcription follows Lean4Lean's `quotDefEq`.
* Admissibility in k21-k22 differs from the kernel's checks in three
  places: the parameter domains of the constructors must equal those of
  the type former syntactically (the kernel checks definitional equality);
  the typing of the result type's index arguments is a stated condition
  (the kernel gets it from the constructor type being well typed, by
  inversion of the application rule, which is not proved here); the shapes
  are read off the types as given, without unfolding definitions. The
  universe bound and the elimination criterion are stated over all level
  valuations, which the kernel's syntactic checks (`is_geq`,
  `is_not_zero`) imply. Binder annotations are absent and `let` is
  expanded, as in Lean4Lean's `VExpr`. On Lean 4.36.0's Init these
  syntactic conditions admit all 604 single non-nested inductive blocks
  (`initadm.py`, run with the other Init checks by `initcheck.sh`).
  For declarations with recursive fields (k37's `ADMR`) the same
  deviations apply, and one more condition has no counterpart in the
  kernel: no later field domain and no index argument of the result type
  depends on an earlier recursive field (R1, written as a lift over each
  earlier recursive position); `initadm.py` checks it too, and all 604
  blocks satisfy it. The typing of the recursive fields' codomain index
  arguments and the universe bounds of their binder domains are stated
  conditions, as the result type's index arguments are in 4a.
  Level lists are functions on `_om`; the clause asks for the result head
  of each constructor type to be the type former applied to the list
  `( i e. _om |-> <. 4o , i >. )` (its own level parameters, and parameters
  beyond them), so an encoding of an export writes that list there rather
  than a finite list padded with zeros; the constant rule ignores entries
  beyond a constant's arity, so both denote the same Lean term (k29 uses
  this encoding for True).
* Universe polymorphism in layers 2-3: levels are concrete natural numbers
  (the Lean4Lean layer has level variables). Each use of
  `Quot.sound.{k}` or `Classical.choice.{k}` at a level is a separate context
  entry; `LAx` allows any finite collection of them.
* `Quot.lift` keeps the respect proof as a premise and drops it from the
  term.
* let and literals in layers 2-3 (Lean4Lean expands both before
  typing); definitions and constant unfolding in layers 2-3 (the
  Lean4Lean layer has them).
* That this rule system matches the Lean 4 kernel is checked by reading,
  not by proof. Against real Lean output, the prelude's declarations are
  checked symbol for symbol, the recursor templates on Init's inductive
  blocks (in Python), and the printed recursor definitions on six
  declarations (k26, in Metamath); replay of exported proofs is not
  planned.
