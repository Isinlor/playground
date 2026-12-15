# TODO: consistency of Lean with its three axioms, proved outside Lean

Last updated 2026-12-01 (Step 4c: mutual blocks' recursor definitions, the model of their formers and constructors with the formers' typing, kmvibtyp; Step 4b complete: single inductive declarations with recursive fields, the environments KEnvD and their consistency kenvdcons, checked on Nat by kconsnat; earlier: Step 1 complete; Lean4Lean layer with definitions, the prelude, the three axioms and Lean4Lean's declaration rules; Step 4a: the recursor construction transcribed and checked against Init, semantics of telescopes, values of type formers, constructors and recursors typed, iota rules at every tail, the extended environment modelled and scoped, the semantic hypotheses discharged from the admissibility checks, and the environments KEnvC with non-recursive inductive declarations proved consistent: kenvccons).

## Goal

A machine-checked proof, in Metamath over set.mm (ZFC plus the
Tarski-Grothendieck axiom), that Lean 4's type theory together with its three
axioms `propext`, `Quot.sound` and `Classical.choice` is consistent: no closed
term has type `False` in any environment the rules admit. The proof should
reach the level of con-leche (a model for full Lean, including inductive
types), and its fidelity to Lean should be tested against real Lean exports.

Every link in the chain is checked outside Lean. Results proved in Lean
(con-leche, Lean4Lean's verified parts, an inclusion proof written in Lean) may
serve as cross-checks, never as steps of the argument: an inconsistent Lean
would prove any lemma we asked it for.

## Motivation

* Consistency of Lean relative to ZFC with inaccessibles is proved on paper
  (Carneiro 2019), and that proof does not cover Lean 4's nested inductive
  types and eta for structures.
* The mechanized proofs that exist live inside Lean: con-leche proves in Lean
  that every environment it accepts has a set-theoretic model; Bresolin and
  Mamino's comparison of Lean with ZFC plus inaccessibles is formalized in
  Lean; Lean4Lean's soundness proof is not formalized yet.
* A proof in set.mm is checked by small, independent verifiers
  (metamath-exe, metamath-knife) in a foundation that does not depend on Lean.
* The model here interprets raw terms, not typing derivations, so it has not
  needed the unique typing theorem that Carneiro's construction relies on and
  whose informal proof is the least certain part of the paper argument.

## Principles

* Fidelity by transcription: the formal rules follow a published formal
  statement of Lean's rules (Lean4Lean's typing judgment, Carneiro's thesis
  for inductive types) rule for rule, with a table mapping each rule to its
  source and a list of every deviation.
* Axioms enter as context assumptions. When real exports are replayed, the
  exported axiom types must match the formal ones symbol for symbol.
* Reproducible: `sh build.sh` rebuilds `lean.mm` byte for byte, and both
  checkers report no errors and no diagnostics.
* Size estimates below use the work done before Step 0 as the unit (about
  7,200 lines of proof source, 1,400 lines of generators, 800 lines of
  tooling, 418 theorems at the time).

## Done

- [x] Layer 1: set-theoretic model (Miquel-Werner trace encoding, Prop = 2o,
      Grothendieck universes): Pi, lambda, application, Prop, Eq, Nonempty,
      quotients; propext, Quot.sound, Classical.choice hold in the model.
- [x] Layer 2: deep embedding with explicit substitutions, 50 rules (32 core,
      12 for Eq/Nonempty/Quot, 6 substitution rules for those formers);
      `ldersound` (every derivable judgment is valid in the model).
- [x] `lconsistent`: no proof of `forall A : Prop, A` in the empty context.
- [x] Layer 3: axiom types as terms, the class `LAx` of axiom contexts (any
      finite list, any levels); `lconsax`, `lconsax3`.
- [x] Single-file distribution `lean-full.mm` with all sources embedded
      (delivered next to `lean-setmm.zip`, not inside it).
- [x] Step 0: lemma search in mmtool (`?` and `LABEL ?` step labels, side-goal
      search, fallback for wrong labels) and `applyfix.py` to write found
      steps back, so builds stay deterministic.
- [x] Universe chain moved above _om: Type 0 is an uncountable Grothendieck
      universe (`omlu0`), needed for W-types such as Nat.
- [x] W-types in the model (l4w, l4w2): entry-set coding, W in the universe of
      its arguments (`lwtu`), constructor, induction, inversion,
      well-founded subtree relation, recursor by `frecs`, its equation
      (`lwreq`) and typing for a dependent motive (`lwrcl`).
- [x] W-type rules: wform, wmk, wrec (dependent motive), wiota, and
      substitution into W, W.mk, W.rec; soundness cores in l7w; the
      consistency theorems now cover them (57 rules, 501 theorems).
- [x] PSigma, PSum, ULift and False: model (l6s), 16 rules with dependent
      recursors and computation rules, substitution into all ten new
      formers plus False and False.rec, soundness cores in l7s; the
      consistency theorems cover them (85 rules, 652 theorems).
- [x] Acc with large elimination: accessible part in the model (l4a) with
      closure, induction, inversion and well-foundedness, recursor by
      `frecs` with its equation and typing; 4 rules plus substitution into
      Acc and Acc.rec; cores in l7a (91 rules, 707 theorems). With this all
      eight of Carneiro's fixed inductive types are in.
- [x] Congruence rules for all non-proof formers of the extension (24,
      generated with their cores), dependent Eq.rec (with its computation
      rule) and Nonempty.rec, Iff with intro, recursor into any sort and
      computation rule, and propext in Lean's form `(a <-> b) -> a = b`
      (124 rules, 848 theorems).
- [x] Lean4Lean layer, stages A-D (k1-k5): levels, expressions, the
      interpretation and its substitution lemmas, the 13 rules of Lean4Lean's
      `IsDefEq` and the 2 of `Lookup`, soundness (`ksound`) and consistency of the
      empty environment (`kconsistent`); 1083 theorems in all.
- [x] Stage E, first part (k6): locality of the interpretation (`kiclo`,
      `kinmo`), scoped environments `KScp`, model extension along a
      definition (`kdefmod`) or an opaque declaration (`kopqmod`), the
      reachable environments `KEnv` and their consistency (`kenvcons`),
      general model surgery (`kmodupd`, `kmodadd1`, `kmodadd2`); 1142
      theorems.
- [x] Stage E, second part (k7-k9): the prelude (Eq, Iff, Nonempty with
      constructors, recursors and computation rules; Lean4Lean's quot
      declarations and quotDefEq; propext, Quot.sound, Classical.choice with
      their exact types), one model `( KPre `` g )` for every choice
      function g on `LW`, the environments `KEnvA` reachable from scoped
      sub-environments of the prelude by definitions and opaque
      declarations, and `kenvacons` (none of them proves
      `forall p : Prop , p`); 1338 theorems.
- [x] Stage E, third part (k10, k11): rule lemmas `kdr*`; closedness and
      scope derived from typing (`kderclo`); `KEnvB` with Lean4Lean's
      declaration conditions only, `kenvbcons`; prelude transcription
      checked against a Lean 4.36.0 export; 1420 theorems.

## Program

### Step 0: tooling (done)

- [x] Lemma search for `?` steps, with premises chosen among earlier steps
      and small side goals proved by bounded search.
- [x] Writeback of found steps (`applyfix.py`).
- [ ] Optional: forward chaining for equality and class rewriting beyond
      `!cong`.

### Step 1: W-types and Carneiro's fixed inductive types (done)

Carneiro reduces Lean's inductive types to a finitely axiomatized fragment
built from the W-type plus a few fixed inductive types. Consistency of core +
that fragment + the three axioms implies, through his paper reduction, the
consistency of Lean 3's full theory.

- [x] The list (Carneiro, Lean Zulip, pointing to chapter 5 of the thesis):
      false, psigma, psum, ulift, nonempty, W_type, eq, acc.
- [x] W-types: model and rules (done without cardinal arithmetic: codes are
      subsets of an entry set built by recursion over _om).
- [x] PSigma and PSum (non-recursive; recursor by case analysis).
- [x] ULift (identity on sets, by cumulativity of the model's universes).
- [x] False with elimination into any sort.
- [x] Acc with large elimination: recursor by well-founded recursion on the
      accessible part. The recursor term omits the major premise and its
      computation rule fires on any proof of the step hypothesis, a
      superset of the kernel's definitional equalities.
- [x] Congruence rules for the new formers.
- [x] Make the eliminators of Eq, Nonempty and Quot dependent where Lean's are
      (Quot.ind already was; Quot.lift is non-dependent in Lean too).
- [x] Restate `propext` with `Iff` as Lean does.
- [x] Consistency of core + fragment + three axioms: `lconsax` and
      `lconsax3` quantify over all 91 rules, since `LDer` is closed under
      every rule class.

### Steps 2 and 3, merged: Lean4Lean's judgment with universe levels

Universe polymorphism lives in the environment (constants with level
parameters, instantiated at each use), not in contexts, so Step 2 is done as
part of Step 3. The new development is a separate layer (files `k*.msrc`);
the explicit-substitution system stays as the version-1 result.

Source pinned: Lean4Lean commit 23fd0341e823a332ce5df21a1897c8afcbf34471
(2026-11-21), files `Lean4Lean/Theory/{VLevel,VExpr,VEnv,VDecl,Quot}.lean`,
`Typing/{Basic,Env}.lean`. Inductive declarations are `sorry` there
(`Theory/Inductive.lean`); they come from Carneiro's thesis and the fixed
fragment of Step 1.

Transcription decisions (each one makes the judgment here admit at least the
derivations Lean4Lean admits, so consistency here implies consistency there):
* Syntax tags are finite ordinals ( (/) , 1o , 2o , ... ), so the new layer
  does not use set.mm's complex-number axioms.
* Levels: `zero`, `succ`, `max`, `imax`, `param i`. Lean4Lean evaluates under a
  list of naturals with default 0; here under a function ` _om -> _om `.
  Level equivalence is equality of values under every assignment; a level
  mentions finitely many parameters, so Lean4Lean's equivalence (over lists)
  implies this one.
* Lists of levels are functions from ` _om ` to levels. Lean4Lean's list `ls`
  corresponds to `i |-> ls.getD i .zero`; `ls.map (inst us)` corresponds to the
  composite, since zero instantiates to zero. `List.Forall2 Equiv ls ls'`
  becomes pointwise equivalence, and the length conditions of `constDF` and
  `extra` are dropped.
* The conditions `l.WF uvars` become `l e. ( KLv `` _om )` (finitely
  generated levels with any parameters). The model interprets every level, so
  the number of universe parameters plays no role in soundness.
* Names are natural numbers. The constant table of an environment is a set of
  entries `<. c , <. uvars , type >. >.` and the definitional equalities a set
  of `<. uvars , <. lhs , <. rhs , type >. >. >.`; the table need not be
  functional (more entries only make more judgments derivable).
* `Lookup` is part of the same inductive definition as `IsDefEq` (tagged
  facts), and contexts are tagged lists.
* `VDecl.mutualDef` is left out: the Lean 4 kernel accepts mutual definitions
  only when unsafe, and with it `def f : False := f` would be admissible.
* Axioms: only the three (propext, Quot.sound, Classical.choice), with their
  exact types.

Stages:
- [x] A. Levels (k1): encoding, `KLv` (well-formed levels for a set of
      parameters, Lean4Lean's `VLevel.WF`), `KEv` (evaluation, `kevom`),
      `KInL` (instantiation), `kevinl` (evaluating an instantiated level is
      evaluating at the composed assignment, `eval_inst`), `kinlwf`
      (`WF.inst`).
- [x] B. Expressions (k2): `KEx` with the induction schema `kexi`; `KLift`
      (`liftN`), `KInst` (`inst`), `KInsL` (`instL`), `KCl` (`ClosedN`) by
      recursion on rank, with their equations; `kliftex`, `kinstex`,
      `kinslex` (closure of `KEx`).
- [x] C. Interpretation (k3): `KI` at valuations `<. s , <. rho , eta >. >.`;
      `kilift`, `kiinst`, `kiinsl` (the interpretation commutes with `liftN`,
      `inst`, `instL`), the special cases `kilift1`, `kiinst0`, and `kilw`
      (every value lies in `LW`).
- [x] D. Judgment and soundness (k4, k5): contexts `KCtx`, satisfaction
      `KSat`, models `KMod`, derivability `KDer` (the 13 rules of
      `VEnv.IsDefEq` and the 2 of `Lookup`, generated by `genkd.py`), one semantic
      core per rule (`ksem*`, `k5cores.py`), `ksound`, `kcons` (no closed
      proof of `forall p : Prop , p` in an environment with a model) and
      `kconsistent` (the empty environment).
- [ ] E. Environments and declarations; a model for every environment built
      from well-formed declarations; consistency with the three axioms.
  - [x] E1 (k6a): `kiclo` (Lean4Lean's `ClosedN.liftN_eq` in the model: a
        term closed below k ignores bound variables from k on), `KNm` and
        `kinmo` (the value depends only on the constants mentioned).
  - [x] E2 (k6b): `KScp` (every entry mentions only declared constants),
        `kdefmod`/`kopqmod`: if `T` models `E`, `c` is fresh, `b : a` is
        derivable in the empty context, and `a`, `b` are closed and scoped,
        then `T` updated at `c` by `s |-> [[b]](s)` models `E` plus the
        entry `c : a` (and, for a definition, `c.{params} = b : a` with the
        identity level list). `KEnv`: least set of environments closed under
        both steps; `kenv0`, `kenvdef`, `kenvind`, `kenvcons`.
        Decisions: Lean4Lean's `thm` is covered by `def` (or `opaque`, if
        its value is not unfolded); `example` changes nothing; the step
        does not require `a : Sort u` (the model never needs it, and
        dropping it only adds environments). The equation uses the level
        list `i |-> param i` on all of `_om` where Lean4Lean writes
        `VLevel.params uvars`; under the list-to-function convention every
        instance `instL ls` of Lean4Lean's equation is literally an instance
        of this one, since `param i` instantiates to `ls.getD i zero`.
  - [x] E2b (k6c): model surgery for assembling a prelude: `kmodupd`
        (update a model of a scoped environment at an undeclared name by any
        value in `( LW ^m ( _om ^m _om ) )`), `kmodadd1` (add a constant
        entry whose value lies in its type), `kmodadd2` (add a definitional
        equality that holds), `kscpadd1`, `kscpadd2`.
  - [x] Side conditions of the declaration step derived from typing (k11):
        `kderclo`: in an environment whose entries are closed and scoped,
        a judgment `b : a` derivable in the empty context has `a`, `b`
        closed and mentioning only declared constants. Transcribes
        Lean4Lean's `IsDefEq.closedN'` (`Typing/Lemmas.lean`): `KCg` is
        `CtxClosed` with a bound on constants, `kcllift`/`kclinst` are
        `ClosedN.liftN`/`ClosedN.instN`. `KEnvB` (same as `KEnvA` with only
        Lean4Lean's conditions, fresh name and `b : a`) satisfies
        `kenvbss: KEnvB C_ KEnvA`, so `kenvbcons`. The prelude's entries
        are closed (`kpcl1`, `kpcl2`), and definitions keep entries closed
        (`kcledef`).
  - [x] The `e. LW` guards in `df-kder` are vacuous: `kdr*` (k10) state each
        rule as a derivation lemma for arguments of the right sorts.
  - [x] E3-E5 (k7, k8, k9; `kpre.py` evaluates `KI` on concrete closed
        expressions with proofs):
        * Names are the numerals (/) to 15: Eq, Eq.refl, Eq.rec, Iff,
          Iff.intro, Iff.rec, Nonempty, Nonempty.intro, Nonempty.rec, Quot,
          Quot.mk, Quot.lift, Quot.ind, propext, Quot.sound,
          Classical.choice.
        * Types: Quot's four constants and quotDefEq as in Lean4Lean
          `Theory/Quot.lean` (`type_of%` of Lean's own constants); the
          axioms as in Lean 4 core (`propext` uses `Eq.{1}`). Lean4Lean's
          `addInduct` is `sorry`, so the inductive declarations are
          transcribed by hand from the kernel's construction: recursor
          universe first, motive, minor premises, indices, major premise;
          each computation rule is a closed lambda equation in the style
          of quotDefEq. Checked against Lean 4.36.0's export
          (`lexp.py`, `prelude.ndjson`, run by `build.sh`): the 16 types,
          their universe parameter counts, and for Eq.rec, Iff.rec and
          Nonempty.rec the closed equation built from the exported rule
          (binders, both sides, type) agree symbol for symbol. Eq.rec has
          `k := true` in the export; K-like reduction for Eq follows from
          the computation rule and proof irrelevance, so it adds no
          derivable judgment beyond those of the rule system here up to
          conversion (to be made precise when exports are replayed).
        * Model: `KPv0`-`KPv15` give each constant its value
          (Eq = equality in `2o`, Iff = both implications inhabited,
          Nonempty = nonemptiness, Quot/Quot.mk/Quot.lift from layer 1's
          `LQt`, `LQm`, Classical.choice = a choice function g on `LW`,
          proofs = (/)); `kpt*` (each value lies in its type), `kpd*` (each
          computation rule holds), `kpremod`, `kprlmod` (via `axac3`).
        * `KEnvA`: least set containing the scoped sub-environments of
          `KPrl` and closed under definitions and opaque declarations;
          `kenvapre` (`KPrl e. KEnvA`), `kenvaind`, `kenvacons`.
        * Reading: a Lean environment built from these declarations and
          definitions can be reordered with the prelude first, since no
          prelude entry mentions a definition; the reordered environment
          has the same entries.
  - [x] The prelude mentions only what the three axioms need. Other
        inductive types (Nat, List, structures, ...) are declarations of
        Step 4 (k22-k102).

### Step 4: general inductive types and Lean 4's extensions (size 3-6)

Sources: Lean4Lean's `Inductive/Add.lean` (a port of the C++ kernel's
`inductive.cpp`; Lean4Lean's theory has no inductive rules yet, `addInduct`
is `sorry`) for the declaration checks and the recursor construction;
con-leche (Lean FRO, `ConLeche/IsModel.lean`, `ConLeche/SetModel/*`) for the
shape of the model: a least fixed point of families indexed by the indices
for the type formers, recursors as the least relation closed under their
rules. Init (Lean 4.36.0) has 605 inductive blocks: 546 single,
non-recursive (all of `Classical.em`'s closure: Or, False, Eq, True, Exists,
Subtype, Nonempty, Iff, Bool, Decidable, BEq, PUnit), 58 recursive, 1
nested, none mutual.

- [x] Reference implementation of the recursor construction (`recgen.py`,
      Add.lean's checkInductiveTypes, checkConstructors, isLargeEliminator,
      getElimLevel, mkRecInfos, mkRecRules, with whnf, inference and the
      removal of binder annotations): on Init's export it reproduces the
      recursor type and rules of 604 of the 605 blocks symbol for symbol
      (the nested one is skipped: ElimNestedInductive not yet ported).
- [x] 4a. Single inductive types without recursive fields, any number of
      parameters and indices, any universe, both elimination regimes.
  - [x] Pure de Bruijn construction of the recursor (`gen4a.py`): agrees
        with Lean on all 546 such blocks of Init.
  - [x] Metamath definitions (k12): `KBd` (body after k binders), `KRc`
        (replace the body after n binders), `KRs` (replace the head of an
        application spine), `KPl` (binders to lambdas), `KBa` (application
        to a run of bound variables), `KSb` (natural subtraction), and
        `df-krt` (recursor type), `df-krh` (rule right-hand sides). Both
        definitions are printed from templates (`k12tpl.py`) whose Python
        interpretation agrees with Lean on all 546 blocks; `build.sh` runs
        the comparison on the export of `Classical.em`'s closure
        (`classical_em.ndjson`, 12 inductive types).
  - [x] Deviations recorded (README, Not covered): binder annotations (`outParam` and the like)
        are removed by the kernel and must be absent here (the two forms
        are definitionally equal); `let` is expanded (as Lean4Lean's
        translation to `VExpr` does); the declaration states its
        elimination regime and admissibility checks the kernel's criterion.
  - [x] Telescope semantics (k13): `KXt`, `KCu`, `KAw`, `KTu`, `KAt`;
        `kcutyp`, `kcuapp`, `krcapp`, `kxtsh`, `kxtcmp`, `kiba`, `kipl`,
        `kcutu`, `kattu`, `kculw`, `kbdex` (`DESIGN4a.md` has the plan of
        the model that uses them).
  - [x] Telescope facts for constructor typing (k14): binder contexts
        `KTl` and `kxtsat`, spines `KSp`/`KAg` and `kisp`, instantiated
        types `KTy` and `kity` (arguments typed as the kernel checks them
        give a reached valuation), closedness `kclbd`, `kbdinst`, `kiinsd`.
  - [x] Universe bounds of `KCu` (`kcugru`), `KAw` depends only on the
        first `n` values (`kawext`), reached valuations depend only on the
        constants of the binder domains (`kxtnm`).
  - [x] Values of the type former and constructors (k15): `KFs`, `KVi`,
        `KVc`; `kvityp` (former typed, given a universe bound on the field
        domains), `kvctyp` (constructor typed, given the shape of its result
        type and the values of its index arguments in the instantiated
        domains, at constant values extending the old ones by the former).
  - [x] Discharge the semantic hypotheses of `kvityp`/`kvctyp` from the
        admissibility judgments (k21a): the judgments live in `E` itself
        (fields and index arguments do not mention the former), so
        soundness in `E` at a valuation reached through the binders
        (`kderxt`) gives the index typing (`ktypx`) and the universe bounds
        (`kubs`) in the model of `E` that the values are built from.
  - [x] Parameter domains of constructors equal to those of the type
        (syntactic uniformity, a recorded deviation: the kernel checks
        definitional equality); an admissibility condition (`UNIF`).
  - [ ] Optional refinements: uniformity up to definitional equality;
        derive the index typing from the constructor type's typing by
        inversion of the application rule (needs an inversion lemma for
        `KDer`); unfold definitions when reading the shapes.
  - [x] Recursor value (k16): `KVr`, the minor premise of the major
        premise's constructor applied to its fields (`KAt`); for a Prop the
        union over the field tuples matching the indices. `kvrtyp`: typed,
        given uniform parameter domains, the names of the binder domains and
        index arguments, and (Prop with large elimination) at most one field
        tuple per index valuation; small elimination needs no hypothesis.
  - [x] Iota rules (k17): `KRl`, `KRy` (checked on Lean's declarations by
        `k17tpl.py`); `kiota`: both sides have equal values at the tail
        `R0`, in the value of the type, under the hypotheses of `kvrtyp`
        and the typing of the constructor's index arguments (`IXH`).
  - [x] Closedness of the rule terms (k18): generic lemmas `kcltel`,
        `kclrc`, `kclba`, `kclrs`, `kclpl`, `kplex`; the recursor type is
        closed (`kclmn`, `kclrt`); `KRl`, `KRh`, `KRy` are closed expressions
        (`kcltl`, `kclrl`, `kclrh`, `kclry`); `kiotaf`: rule `j` at every
        tail (with `kdefcl0`), as the model condition of `KMod` asks.
  - [x] Discharge `IXH` (k18d): `kixh` derives it with `kity` from the
        typing of the result type's arguments that `kvctyp` assumes (at the
        instantiated levels); `kiotat` is `kiotaf` without `IXH`. That typing
        is itself a semantic hypothesis, discharged with the others below.
  - [x] Large elimination of a Prop: the subsingleton hypothesis of
        `kvrtyp` from the kernel's criterion (at most one constructor, every
        field a Prop or recorded in the indices): `khle1`, `khle` (k21b).
  - [x] Admissibility (k21c, `ksems`, `kindexa`): shapes (telescopes, uniform parameters, codomain an
        application of the former), no occurrence of the former in fields,
        typing judgments derivable in the environment, universe bounds of
        the fields, the elimination criterion, fresh names.
  - [x] Names of the rule terms (k19): `knmtel`, `knmrc`, `knmba`,
        `knmrs`, `knmpl`; `knmrt`, `knmtl`, `knmrl`, `knmrh`, `knmry`.
  - [x] The model of the extended environment (k20): `kvcnm`, `kvrnm`,
        `kmodagr`, `kmodx1`, `kmodx2`; `kindi`, `kindc`, `kindr`, `kindl`,
        `kindmod` (an assignment with the declaration's values is a model
        of `E` with the declaration's constants and rules, under the
        semantic hypotheses); `kindu` (it exists, names fresh and
        distinct), `knmcs`; `kindex` (the extended environment has a
        model), `kindscp` (it is scoped).
  - [x] Environment step and `KEnvC` (k22: prelude, definitions, opaque
        declarations, 4a inductives): `kextev`, `kextcl`, `kenvcstep`,
        `kenvcss`, `kenvcind`, `kenvccons` (consistency), `kenvbc`
        (`KEnvB C_ KEnvC`), `kenvcadd` (closed under the inductive step).
- [x] 4b. Recursive fields (plan in `DESIGN4b.md`): the former's value
      from Step 1's W-types (labels: constructor values with the recursive
      positions at `(/)`; coherence of indices as a least subset), recursor
      by W recursion (Type), by well-founded recursion on the indices (Prop
      with large elimination, `Acc`), by induction (Prop, small).
  - [x] Survey of Init's 58 recursive blocks: no reduction needed to see
        the recursive fields (R0), no field or result index depends on an
        earlier recursive field (R1), Prop with large elimination only
        `Acc` and `Acc.below`.
  - [x] Recursor construction (`gen4b.py`): agrees with Lean on all 604
        single non-nested blocks of Init.
  - [x] Metamath definitions (k23a): `df-krtr`, `df-krhr`, `df-krlr`,
        `df-kryr`, from templates (`k23tpl.py`) checked on
        `rec_small.ndjson` (Nat, List, Nat.le, Acc, List.Mem, List.Perm,
        Relation.TransGen, Acc.below) and on all of Init.
  - [x] Independence of the value from an unmentioned variable (`kiind`).
  - [x] Definitions of the model (k24a) and the former's typing
        (`kvibtyp`, k24b-k24d).
  - [x] The constructors' typing (`kvcbtyp`, k24e-k24p): the label of
        the constructor's tree (`klabcb`), its children (`kchcb`, through
        `krcself`, `krcapp` and `kspfi`), closure of the coherent trees
        (`kcocl`, `kcymk`); the Prop case chooses coherent children
        (`ac6sg`). Semantic hypotheses (field domains blind to the recursive
        positions and to the former's name, typing of the codomain and result
        arguments) remain for the environment step.
  - [x] Recursor values in the three regimes, typing (k28: definition
        `df-kvrb`, `kcoinv`, `kawlw2`, `kwrcl`, `kchild`, `kzlxt`, `kfvs`,
        `kxtbk`, `kias` with `kihq`, `kihv`, `kihall` (the induction
        hypotheses' values and their typing), `kzltree`, `kvrbmin`,
        `kvrbcoh`, `kvrbstep`, `kvrbrec` (the recursion's typing at every
        tree), `kvrbctx`, `kvrbcy`, `kvrbpt`, `kvrbtyp` (the recursor's
        typing, through k27g's `kvgd1`-`kvgd4`)). `kvrbtyp` is stated at a
        set variable `s` for the level valuation; its semantic hypotheses
        (`DESIGN4b.md`, step 10) remain for the environment step.
        `kzltree` takes a new semantic hypothesis `HBR` (the branch tuple
        sets of a recursive field agree at the earlier fields' valuation at
        `U` and at its blanking at `KUt`), now also `kchcb`'s.
  - [x] Restate `kchcb`'s and `kvcbtyp`'s hypothesis `HBR` (k28p): it
        equated `KXt` sets over different bases, which cannot hold when a
        recursive field with a nonempty value precedes another (binary
        trees). Both are proved again from `kchild` with `HBR` (branch tuple
        sets), `HB1`, `HCOD`, `TYK` for every parameters' valuation, the
        hypotheses of `kvrbtyp`; k24's versions are removed.
  - [x] Iota rules with recursive calls (plan in `DESIGN4b.md`, k30):
    - [x] `kcutr` (k30a): iterated lambdas over two telescopes at two
          valuations are equal when the domains agree at valuations
          reached with equal tuples and the bodies agree at the end.
    - [x] `krlrval`, `krhrval`, `kryrval`, `kseqrg`, `ktelg` (k30b): the
          rule definitions at `D`, `J`, `R` with the chain of the minor
          premises as `SEQFG` at `MNRF`, and the rule telescope's shape.
    - [x] `kcbtree` (k30c): the coherent tree of a constructor at a
          valuation of its binders (the constructor's value in the Type
          case).
    - [x] `kvrbtr` (k30d): the recursor's body at a valuation whose major
          premise is (Type) or whose indices admit (Prop) a coherent tree
          is the W recursion at that tree, in the three regimes.
    - [x] `kvrbap` (k30e): the value of a recursor application is the
          recursor's body at the valuation of the arguments' values.
    - [x] `kiozc`, `kiozz` (k30f, k30g): a valuation of the rule's
          binders taken apart, and the recursor's valuation at the
          constructor's tree; `kvrbeq` (k30h): the W recursion at a tree.
    - [x] `kiorhs` (k30i): the right side by induction along the fields.
    - [x] `knmdl`, `kdmlk`, `kbkg`, `kdagl` (k30j): twice lifted field
          domains (the domain hypothesis of `kcutr` for the induction
          hypotheses); `kcbtree` keeps the children's facts per branch.
    - [x] `kiotst` (k30k): the right side tests the fields for an
          induction hypothesis as the minor premise does; `khhg` (k30l);
          `kiagll` (k30m): a spine through two lifts; `kihrb` (k30n): an
          induction hypothesis's binder valuation read back; `kihfag`
          (k30o): the induction hypothesis's body at a valuation of its
          binders is the W recursion at the constructor tree's child
          (`kvrbap`, `kvrbtr` at the child's valuation).
    - [x] The induction hypotheses' values (k30p, k30q): `kihbr` (the
          branch of a valuation of the minor premise's induction
          hypothesis's binders, k28k's `kihq` cut at the branch);
          `kdagrc`, `kiocod`, `kiodag`, `kiofag`, `kioih`: `kcutr` with
          `kdagl` for the binder types (read-back bases equal by
          `kihbase`) and `kihfag` for the bodies, under hypotheses on the
          fields' valuation `E` (agreeing with the rule's valuation on and
          below the fields), the children's values `G` (the W recursion at
          the children) and the constructor tree's children.
    - [x] Pieces for the per-valuation rule (k30r): `kihhi` (k28k's
          `kihall` keeping `HI`), `kiask` (the state after `K` fields,
          `kioih`'s `IASK` hypotheses), `kvrbfv` (k28n's `kvrbcoh` stopped
          before `kvrbmin`: the children in `LW` and coherent, `HG`,
          `G e. LW`, `FVS e. D2`, `W1`, `W2`, `FVS`'s shift, `FETA`).
    - [x] `kzlw` (k30s): `ZL` is the valuation the label and the
          children were read off (induction along the fields: label
          entries by `kvqxt`; recursive Type entries by `kcuext` and
          `kcueta`, the branch by `kcutu`, `HBR`, `opellaml`; recursive
          Prop entries are `(/)` on both sides, the field's type being a
          proposition by `kchild` and `kiprop`, a product of propositions
          is one). With `W1` this gives `kioih`'s `FVW` and, with `ZL`'s
          shift and `PRM`, `FVP`, without the iota's uniqueness.
    - [x] The per-valuation rule (k30t - k30w): `kiocb` (`kcbtree` and
          `klabcb` at the type's levels, their hypotheses moved from
          `SEM`'s parameter valuations to the constructor's by `kxdtm`
          with `UNIF`), `kiomv` (the major premise's value is the
          constructor's, in the former's body), `kiorc` (the k28 context
          at the constructor's tree: `kvrbfv`'s hypotheses by `lamlpi`,
          `kcoss`, the tree's coherence; `FVW`, `FVP` by `kzlw`),
          `kiovr` (right side: `kiotst`, `knrrp`, `kiask`, `kioih` per
          field, `kiorhs`), `kiozix` (the indices of `z'` are the
          codomain's index arguments at `W`: `kpvpos`, `kinmo`,
          `kilift`, `kiinsl`), `kiovl` (left side: `kvrbap`, `kvrbtr`,
          `kvrbeq` at `kvrbctx`'s context, `khhg`), `kiogp` (the
          children's values `G` in `PiL`, by `kvrbrec` and `pileta`),
          `kiovt` (typing: `kvrbpt`, `kvgd4`, `kirs`, `kiat`), `kiovz`
          (`G` by `isseti`/`exlimdv` over a set variable), `kiovg`
          (`kiozz`), `kiov` (at `r'`, from `kiozc`).
    - [x] The rule at `R0` (k30x): `kiotex` (the right side's induction
          hypothesis is an expression, `kiocod`'s construction and
          `kplex`), `kxrex` (the right side's body is an expression, by
          induction along the fields), `ktelg0`, `kiotr` (k17d's `kiota`
          with `kiov`). Semantic hypotheses added for the environment
          step: `TYJ` (typing of the result type's index arguments),
          `HSRC` (recursive field domains contain `(/)` at the blanked
          valuations, `pilprf`), `SPKp` (shape of the recursive fields'
          codomains, also inside `PJS`).
  - [x] Closedness of the rule terms and the rule at every tail (k30y,
        k30z, k31a): `kihs` (k28k's `kihk` from the declaration's shape),
        `kclih`, `kclseq`, `kclmnr` (minor premise `J` closed below
        `P + 1 + J`), `kclrtg` (k18b's `kclrt` for minor premises
        `( G ` k )`), `kclrtr` (at `MNRF`), `kcltlr`, `kclryr`, `kclrlr`,
        `kclihr` (`kiotex`'s construction from the declaration's shape),
        `kclxr`, `kclrhr`, `kiotrf` (rule `J` at every tail, `kdefcl0`).
        New structural hypothesis `SPKA`: `SPKp` for every constructor
        (the recursor type contains every constructor's minor premise).
  - [x] Names of the 4b rule terms (k31b, k31c): `knmmnr`, `knmrtr`,
        `knmtlr`, `knmryr`, `knmrlr`, `knmihr`, `knmxr`, `knmrhr`.
  - [x] Environment step, admissibility, `KEnvD`, consistency (plan in
        `DESIGN4b.md`, "Environment step", E1-E6).
    - [x] E1 names (k32), E2 model under semantic hypotheses (k33a), E3
          existence and scoping (k33b: `kindexr`, `kindscpr`).
    - [x] E4 `ADMR` (k37a), E5 discharge of the semantic hypotheses
          (k34-k36, `kindexar`), E6 `KEnvD` and consistency (k37b:
          `kenvdcons`, `kenvcd`, `kenvdadd`, `kenvdadda`).
    - [x] Smoke test (k38): Nat (from `rec_small.ndjson`) satisfies
          `ADMR` (`kadmnat`), so the prelude extended by Nat is in `KEnvD`
          (`kenvdnat`) and consistent (`kconsnat`).
- [x] 4c. Mutual blocks (plan in `DESIGN4c.md`).
  - [x] Recursor construction (`gen4c.py`): agrees with Lean on the 12
        blocks of `mut_small.ndjson` (five mutual blocks from
        `mut_small.lean`) and on Init's 604 single non-nested blocks.
  - [x] M1 encoding of a block, M2 Metamath definitions (k39: `df-kmrt`,
        `df-kmrh`, `df-kmrl`, `df-kmry` from `k39tpl.py`, checked in
        Python on `mut_small.ndjson`, rec_small, classical_em and Init).
  - [x] M2 Metamath smoke test of the definitions (k39b, as k26b): the
        recursor types and rule right sides of `Tree`/`Forest`, `A`/`B`,
        `Q1`/`Q2` evaluated in Metamath and read back against the export
        (`Even`/`Odd` and `P1`-`P3` use Nat literals, which the encoding
        does not cover yet, Step 4e).
  - [x] M3 model of the formers and constructors, the formers' typing
        (k40, ported from k24 by the method in `DESIGN4c.md`; `kmvibtyp`).
  - [x] M4 recursor values. Done: the minor premises' structure in
        `df-kmrt` (k41: `kmmn`, `kmseqf`, `kmihex`, `kmmnr`), the index
        telescope (`kmidx`), the shape of `KMrt` with the chain of motives
        (`kmrtgsh`, `kmrtrp`, `kmrtrg`); the recursors' values `KMvrb`
        and their recursion at every tree (k42, from k28a-k28n:
        `kmchild`, `kmzlxt`, `kmias`, `kmtgih`, `kmihq`, `kmihall`,
        `kmzltree`, `kmvrbmin`, `kmvrbrec`); the recursors' typing (k43:
        `kmvgd1`-`kmvgd4`, `kmvrbctx`, `kmvrbcy`, `kmvrbimx`, `kmvrbpt`,
        `kmvrbtyp`) and the constructors' typing (`kmchcb`, `kmvcbtyp`).
  - [x] M5 typing, iota rules, environment step, admissibility,
        consistency. Done: the typing of the formers, constructors and
        recursors (k40, k43); the rule terms' values and the rule
        telescope (k44: `kmryval`, `kmrlval`, `kmrhval`, `kmtel`), the
        constructor's tree and the recursor's value at a tree
        (`kmcbtree`, `kmvrbtr`, `kmvrbap`), the rule's valuation taken
        apart and the recursor's valuation built (`kmiozc`, `kmiozz`), the
        right side at a valuation (`kmiorhs`, `kmiotst`) and the value of
        its induction hypotheses' bodies (`kmihrb`, `kmihfag`, `kmihbr`),
        the induction hypotheses' values (`kmioih`, `kmiask`) and the
        fields' valuation (`kmzlw`); the rule at a valuation of its binders
        (`kmiov`, at the owner of `J`, the target formers' facts from
        `ALLE`, which `kmalle` derives from `ALLEp` through `kmrtgrc`) and
        at the tail `R0` (`kmiotr`, with `kmxrex`, `kmtelg0`); the
        closedness of the rule terms and the rules at every tail (k45:
        `kmclrtr`, `kmcltl`, `kmclry`, `kmclrl`, `kmclrh`, `kmiotrf`);
        their names (k46: `kmnmrtr`, `kmnmtl`, `kmnmry`, `kmnmrl`,
        `kmnmrh`); the values depend only on the names the types mention
        (k47: `kmvcbnm`, `kmiasnm`, `kmvrbnm`); the environment step under
        semantic hypotheses (k48: `kmindmodr`, the assignment `kmindur`
        in three stages with `kmupdi`, `kmupdc`, `kmupdr`, the model
        `kmindexr`, the scoping `kmindscpr`); the semantic hypotheses from
        the admissibility conditions (k49-k51: `kmsnr`, `kmrecz`, `kmsrx`,
        `kmumod`, `kmg4b`, `kmsrc`, `kmls0`, `kmlsjall`, `kmlsx`,
        `kmindexar`); the environments with mutual blocks (k52:
        `kmextevr`, `kmextclr`, `ADMM`, `kmenvestep`, `df-kenve`,
        `kenvecons`, `kenvde`, `kenveadd`, `kenveaddr`, `kenveadda`).
  - [x] M6 `ADMM` on a real block (k53: Lean's block `Q1`, `Q2` of
        `mut_small.ndjson` at the prelude is in `KEnvE`: `kadmq`,
        `kenveq`, `kconsq`), and the expression facts (the induction
        hypotheses, minor premises, motives and recursor types are
        expressions) derived from the other conditions and left out of
        `ADMM` (k52b: `kmmkall`, `kmrtgx`, `kmperex`).
- [ ] 4d. Nested blocks through the kernel's translation (plan in
      `DESIGN4d.md`).
  - [x] The kernel's elimination of nested occurrences, the auxiliary
        block's recursors and their restoration, transcribed (`gen4d.py`)
        and checked on Init's one nested block (`Lean.Syntax`, with
        `Array Syntax` and `List Syntax`: `rec`, `rec_1`, `rec_2` and all
        rules agree; `initcheck.sh`).
  - [x] The model (plan revised 2026-12-01 in `DESIGN4d.md`): the new
        formers keep the auxiliary block's trees, a bijection `to_old` from
        an auxiliary former's trees to the old former's values converts the
        fields and major premises; P2 and P3 (every old value is a
        constructor's value at typed fields; constructor values are
        injective with disjoint images) for recorded Step 4a/4b blocks,
        carried by `KEnvG`'s invariant (canonical values); the step.
    - [x] P2 for Step 4a and its converse (`kfsel`, `kfsin`, k60a); P3
          for Step 4a is the pair's injectivity.
    - [x] The steps' models with agreement and canonical values (k60b:
          `kindexag`, `kmodsg`, `kindexarg`, `kmindexarg`).
    - [x] The definitions step with agreement (`kdefagr`).
    - [x] `REC`, `KEnvG` and its closure (k88a-k88f: `kenvgcons`,
          `kenvfg`, `kenvgadd*`).
    - [x] Corrections from the smoke test's planning (2026-12-07): the
          templates and the occurrence's argument may mention the
          original formers (before, no real nested block could pass);
          Step 4c's recursor level count `M"` apart from the constructor
          map `M` (before, only one-constructor containers could pass).
    - [x] Smoke test, part 1: Lean's `Option` recorded at the prelude
          (k89a: `kadmopt`, `kenvgopt`, `kconsopt`).
    - [x] Smoke test, part 2: `inductive T | node : Option T -> T`
          at part 1's environment (k89b: `kadmnesth` with the lemmas
          `kadmnestr`, `kadmnestv`; `kenvgnest`, `kconsnest`).
    - [x] P2 and P3 for Step 4b, recording Step 4b blocks (for `List`):
          the v2 plan in `DESIGN4d.md` (2026-12-07).
      - [x] A. The record of Step 4b blocks (`REC4b`, `krec4bag`,
            `krec4bun`, `krec4b`: k91a, k91b), the invariant `YH` and its
            steps (k91c), `KEnvH` with its closure and consistency, and
            `KEnvG` mapped in (`kenvhcons`, `kenvgh`: k91d, k91e).
      - [x] A, smoke test: Lean's `List` recorded at the prelude in
            `KEnvH` (`kadmlist`, `kenvhlist`, `kconslist`: k91f).
      - [x] B. P2 and P3 for Step 4b (coherent trees are constructors'
            W-trees; `LWm` injective): not needed as separate lemmas; C's
            onto (`kontw`, induction over the container's coherent trees)
            and injectivity (`ktwinj`) prove what the step uses.
      - [x] C. `KTo` for a Step 4b container. `KTw` (k92a-b), the fields'
            valuation (k92c-e), into (k92f-k92l: `ktwin`), injectivity
            (k92m, k92n: `ktwinj`), onto (k92o, k93a-k93l: `kontw`, by
            induction over the container's coherent trees inside v1's rank
            induction), all under the semantic hypotheses `SNR`, `SRC`,
            `SR1` at each Step 4b container's parameter valuation; k70-k83
            regenerated for `KTw` (k94-k97: original constructors, motives,
            minor premises, restored recursors and iota rules, the model
            facts `khm1w`, `khjw`, `khjiw`); the constructor fact `HC` at an
            auxiliary owner with and without a Step 4b container (k98:
            `khciia`, `khciib`, through `kctvb`, `kctvbt`); `HC` at an
            original owner and `khcw` (k98h-k98k); k85-k86 for `KTw` with
            `Q` at its value `QM` (k99a-k99i, `knamesw`); k87c-k87g over
            v2's final context (k100a-k100d, `kn4cw`) and `kqmapw` (k100e).
            `knrecw`, `knargw`, `ksrcw` (Step 4c's model's values, the
            arguments' types and `SNR`, `SRC`, `SR1` for a former with a
            Step 4b container, from the record at the old model and the
            witness), `knfinw`, `knbodyw`, `knstepw` (k100f-k100j): the
            nested step for `KTw` under its conditions.
      - [x] D. The nested step in `KEnvH` with Step 4b containers. The
            record of Step 4b blocks keeps the block's admissibility in
            the environment before it, scoped, with the witness as a
            model (`KAdmR`, k91a, k91b); the conditions of `knstepw` that
            mention the witness (`KVib`, `KVcb`, the parameter domain,
            the general forms of `SNR`, `SRC`, `SR1`) come from the record
            (`kgenu`, `kgensw`, `krec4bk`: k101a, k101b), the witnesses by
            the axiom of choice (`kchw`), `kyhnw` (k101c), `KEnvH`'s clause
            and `kenvhaddn2` (k91d, now built after k101c).
      - [x] D, smoke test: `inductive T | node : List T -> T` at k91f's
            environment, in `KEnvH` by `kenvhaddn2` (k101d: `kadmnlh`
            with `kadmnlr`, `kadmnlv`; `kenvhnl`, `kconsnl`).
      - [x] E. Structures as containers (`Array`, through which
            `Lean.Syntax` nests as `Array Syntax`).
        - [x] The structure step records its block (`kyhsr`, k102a;
              `KEnvH`'s eleventh clause, `kenvhaddsr`, k91d).
        - [x] Smoke test: Lean's `Array` recorded at List's environment
              (k102b: `kadmarr`, `kenvharr`, `kconsarr`).
        - [x] Smoke test: `inductive T | node : Array T -> T` (auxiliary
              copies of `Array T` and `List T`, the first with its
              block among the Step 4a blocks, the second among the Step
              4b blocks), as `Lean.Syntax` nests (k102c: `kadmnah` with
              `kadmnar`, `kadmnav`; `kenvhnah`, `kenvhna`, `kconsna`).
    - [x] `KRst` (k61a, k61b: `krstid`; `gen4d.py` checks the printed
          definition against the kernel's restoration on `Lean.Syntax`).
    - [x] `KTo` defined (k62a); `ktov`, `ktolw`, `ktoeq` (k62b).
    - [x] `KRst` maps expressions to expressions when the templates are
          expressions (`krstex`, k61c, with `krstspn`: spines below the
          parameter count keep their shape, and `kseqomex`).
    - [x] `KRst` commutes with `KBd` along a Pi telescope (`krstbd`):
          not needed; the nested steps (`knstep`, `knstepw`) are proved
          with the per-field admissibility of the refined v1.
    - [x] Transport of reached valuations along per-binder maps
          (k63a: `kcvcons`, `krexiunsn`, `kxtcnv`; k63b: `kpfsuc`,
          `kxtcnvi`, the pointwise form the tree inductions use).
    - [x] `KTo`'s fields' valuation is the conversion of Step 4c's
          (k64a: `kfldcv`, `kzlcv`; v1: recursive fields without
          binders).
    - [x] Transport onto another base and levels (`kxtcnvr`, k64b); the
          semantics of the per-field facts (`kfldins`, `kliftsh`, k64c;
          v1: recorded blocks with one parameter).
    - [x] `KTo` into at one tree (k65: `ktoin1`, with `ktoinfn`,
          `ktoinfa`, `kseqpos`, `kcvid`, `kf42ch`).
    - [x] `KTo` into over all coherent trees (k66b: `ktoin`, `kmcoind`
          with k42n's per-constructor hypotheses and the nested data
          quantified over the auxiliary constructors; `tree_kto` builds
          `ktoin1`'s context at any label).
    - [x] `KTo` injective on each auxiliary former's trees (k67: `ktoinj`,
          `ktoinj1`, `kzlfv`, `kvqrec`, `kbr0all`, `kmlbop`; needs the
          auxiliary constructors of one former to copy distinct recorded
          constructors, `MINJ`).
    - [x] `KTo` onto (k68-k69: `konto` by induction on the rank of the
          value, `kfsel`, `MSURJ` (the auxiliary constructors of a former
          cover the recorded constructors), `konto1` (`kxtcnvr` reversed
          with the preimage map `GI`, `kontree`, `ktueq`); v1: no
          parameters, formers without indices).
    - [x] The original constructors' values and typing (k70: `kontyp`,
          with `kmvcbfc`, `kcodom`, `kontcfa`, `kontcfn`; v1).
    - [x] Transport and evaluation tools for the restored recursors (k71,
          k72: `kcuconv`, `krstsem` (restored terms are Step 4c's terms at
          updated constant values), `kmrtz` (the recursor type with no
          parameters and indices), `kcvseq` (conversions reading the
          converted earlier values)).
    - [x] Conversion of motives and minor premises (k72c, k73: `krcvm`,
          `krcvmb`, `krcvn`, `krcvn2`).
    - [x] The restored recursor's typing from per-constructor and model
          facts (k74: `krecty`, `krectyb`; k75: `kmnrz`, `kpcj`, `kpcf`;
          v1: recursive fields last, auxiliary fields after the original
          ones).
    - [x] The restored iota rules (F3, k76-k79): `krecap`, the left side's
          and the type's transfer (`kappsp`, `kapptr`, `ktytr`), the
          conversion of a rule valuation (`krcnv`, `kctval`, `kcnvval`,
          `kcvsag`, `kcnvmot`), reachedness (`kxtseq`, `kxtrl`, `kreach`),
          the right side (`kxrv1`, `krhstr`, `kncv`, `kfldkt`, `krrhs`), the
          induction hypotheses (`krihall`, `kihtyall`), the left side
          (`klhstr`, `krlhs`), the per-valuation step (`krio`), the rule at
          `R0` and every tail (`kmiogen`, `kmiouall`, `krmiotr`,
          `krmiotrf`) and in the nested environment (`krmiorst`). Their
          hypotheses are discharged by F1, F2 and G: `HMQ` (the major
          premise's typing and conversion at every rule valuation), the
          rule telescope's binder facts at `T0`, krcnv's model facts, the
          minor premise's description (`B1`, `WPQ`, `DME`).
    - [x] The model facts (`HMT`, `HJ`, the auxiliary recursor's typing,
          `HC`) and the per-constructor hypotheses from the auxiliary
          block's admissibility and the nested data; iota rules;
          admissibility of a nested declaration; the step, `KEnvG`,
          consistency (k80-k88).
  - [x] Python check of the nested construction beyond v1:
        `nest_small.lean` (six blocks: through `Option`, `List`, `Array`,
        with a parameter, through `Prod`, a nested field first);
        `gen4d.py` agrees with Lean on all of them (`build.sh`).
  - [ ] v3: lift the v1 restrictions on the nested declaration (an
        auxiliary block without parameters whose formers have no indices,
        the fields that mention the block last, containers with one
        parameter), so that e.g. `inductive Tree (a : Type) | node : a ->
        List (Tree a) -> Tree a` is admitted; mutual blocks as containers.
        Parameters first (plan in `DESIGN4d.md`):
    - [x] (1) the Python side (`nest_small`).
    - [x] (2) `KTo` onto at a general parameters' valuation (k103a-k103b).
    - [x] (3) the original constructors' typing over their fields at a
          general parameters' valuation (k103c-k103d).
    - [ ] `df-krst` instantiates the template one argument at a time
          without lifting, wrong for two or more parameters (Lean
          substitutes them at once; `DESIGN4d.md`): a simultaneous
          substitution and `df-krst` through it.
    - [x] `KPo` (k104a), the occurrences of the template names applied to
          the parameters.
    - [x] `krstsem1` (k104b): the restoration's semantics with one
          parameter.
    - [x] (4) the recursors' typing at a parameters' valuation `Z`
          (k105a-k105f: the recursor type's body after the parameters,
          valuations based on `Z`) and the minor premises' facts with
          parameters (k106a-k106f).
    - [x] (5) the rules at a parameters' valuation (k106g-k107d,
          `kriowp`; `kapptrp`, `kfldtgp`, `kfldvp`, `kxtrlp` replace v1's
          parameter-free lemmas).
    - [x] (5') the restored rules at every tail (k96z-k97f at P,
          k107e-k107j): a rule valuation splits into the parameters'
          valuation and the rest (`kxtsplit`), the facts of `kriowp`
          quantified over the parameters' valuations; the restoration's
          value with one parameter at the rule terms (`krstbl1`,
          `krstbf1`, `krstcl1`); the major premise facts at every rule
          valuation (`khmqwp`, `khmqallwp`).
    - [ ] (5'') the model facts of `KTw` with parameters (k97g-k97l at P):
          done: `kaxup` (k107n), `KTw` onto at `Z` (k107k-k107m: k93b-k93l
          without `VNP`), F1 at `Z` (k107o), `khmvwp` (k107p); remaining:
          the instantiation for the nested step (k97h) and the restored
          model (k97i, k97j, k97l); the restored
          recursor's value over the `P +o NS` binders applied to each
          parameters' valuation is the value over `RT1` (`kcuapp`,
          `kcuext`, `kawcmp`).
    - [ ] (6) the step with the parameters' valuations quantified;
          (7) the smoke test on `NTree`.
- [ ] 4e. Projections, eta for structures, the unit-like rule; let;
      Nat and String literals (plan in `DESIGN4e.md`: the eta equation as
      an entry added by a structure's declaration step, checked in the
      model; the unit-like rule is its case without fields).
  - [x] The entry as a template (`k54tpl.py`), checked in Python on Init's
        483 structures in Type (481 agree; the two that need Nat literal
        arithmetic are the known exceptions).
  - [x] Projection constants (redesign after k55, `DESIGN4e.md`): their
        types, values and entries (k56tpl, k56a), the typing of the
        constants and the eta and reduction entries at `R0` (k57a-k57o).
  - [x] Closedness and names, the model of the extension, the step and
        `KEnvF` (k57p-k57v, k58: `kmods`, `kenvfstep`, `df-kenvf`,
        `kenvfcons`, `kenvef`, closure under the four kinds of
        declarations).
  - [x] Smoke test on a real structure-like type (k59: Lean's `PUnit`,
        with its eta entry, the unit-like rule, is in `KEnvF` at the
        prelude: `kadmpunit`, `kenvfpunit`, `kconspunit`).
  - [x] Smoke test with fields (k90a: Lean's `Subtype` with its two
        projections, its eta and reduction entries is in `KEnvF` at the
        prelude: `kadmsubt`, `kenvfsubt`, `kconssubt`).
- [x] Final theorem: for every environment admitted by the transcribed rules
      whose axioms are among propext, Quot.sound and Classical.choice, no
      closed term has type False: `kenvhcons` (k91d), for the environments
      of `KEnvH` (the prelude with the three axioms, extended by
      definitions, opaque declarations, inductive declarations of every
      kind transcribed in Step 4, structures and nested declarations),
      with `forall p : Prop , p` for False. What Step 4 does not
      transcribe yet is listed in the README's "Not covered" (nested
      declarations with parameters, v3 above; Nat and String literals).

### Step 5: fidelity checks against real Lean exports

Revised 2026-11-29 after review. Certified replay of Init is dropped: it
would need a Python kernel fast enough for Init and proofs far larger than
the rest of the development, and it adds coverage evidence, not consistency
strength. What stays checks the places where a transcription error would
put real Lean outside the theorem.

- [x] Reader for the lean4export NDJSON format (version 3.1.0): `lexp.py`
      (names, levels, expressions, inductive/quot/axiom records).
- [x] Axioms: `lexp.py prelude.ndjson` compares the prelude's transcription
      (`k7spec.SPEC`: Eq, Iff, Nonempty, the Quot constants, propext,
      Quot.sound, Classical.choice) with Lean 4.36.0's export symbol for
      symbol, and `lexp.py prelude.ndjson --mm lean.mm` (run by `build.sh`
      after the build) reads the declared types back from `df-kprl` in
      `lean.mm`, the environment the consistency theorem `kenvacons` is
      about, and compares those: 16 types, 0 differences.
- [x] Full-Init recursor check (Python): `recgen.py`, `gen4a.py`,
      `gen4b.py` and the templates `k12tpl.py`, `k23tpl.py` agree with Lean
      on 604 of Init's 605 blocks (the nested one waits for 4d).
      `initcheck.sh INDS.ndjson` reruns all of them, with the typing of
      both sides of every rule (`k17tpl.py`, `k23tpl.py`): 602 of 604 typed
      after the checker's conversion learned delta/iota on weak head normal
      forms and level normalization (`lnorm`); the two left, Float.Model and
      Float32.Model, need Nat literal arithmetic in the Python checker.
      Rerun at each milestone; extend to 4c and 4d.
- [x] Init admissibility check (Python), `initadm.py`, for the conditions
      that need no derivability check: shapes read off the types as given,
      parameter domains equal to the former's symbol for symbol (the
      recorded deviation; the kernel uses definitional equality), R0 and
      R1 positivity, the independence of later fields and index arguments
      from earlier recursive fields (4b's R1 condition, added 2026-11-30),
      the universe bound of the fields (sorts from the Python checker) and
      the elimination criterion. On Lean 4.36.0's Init
      all 604 single non-nested blocks are admitted, so the syntactic
      deviations exclude none of them; the typing conditions (fields, `TJ`)
      are taken from Lean, not rechecked. `initcheck.sh` runs it.
- [x] Mandatory Metamath smoke tests for 4a and 4b (`ksmoke.py`,
      `k26a.py`, `k26b.py`; k26 in `lean.mm`). For True, Eq and Or (4a,
      `classical_em.ndjson`) and Nat, List and Acc (4b, `rec_small.ndjson`)
      `lean.mm` proves that `KRt` (`KRtr`) at the encoded declaration, and
      `KRh` (`KRhr`) at each constructor, equal closed normal forms; the
      evaluator that writes these proofs uses only the equation lemmas of
      the syntax functions and set.mm, so the printed `df-*` definitions
      are what is evaluated. After the build, `k26a.py --check lean.mm` and
      `k26b.py --check lean.mm` read the proved statements back from
      `lean.mm`, check their left sides against the encoding of the export's
      declaration, parse the right sides and compare them with the export's
      recursor type and rule right sides (level lists up to the constant's
      arity). Trusted in this check: the encoding of declarations
      (`enc_decl`) and the parser of normal forms (`read_expr`), both a few
      lines over a fixed grammar. Acc exercises a recursive field with
      binders (the least non-Pi index, `knpival`). To do: extend to 4c-4e
      as those stages land (one or two declarations each).
- [ ] Optional, after Step 4: an uncertified Python checker for the formal
      rules run over exports; certified replay of `Classical.em`'s closure.
### External review (2026-11-29)

- [x] F1 (critical): the rule-class definitions `df-lr*` and `df-lder`
      lacked `$d` conditions on their bound variables, so `lean.mm` proved
      `F.`. `gen7.py` emits them; `defcheck.py` (from the review) checks
      every definition in `build.sh`; the review's derivation of `F.` is
      rejected by both checkers.
- [x] F2: `kadmtrue` proves the admissibility clause for Lean's True at
      the prelude, by a proof-producing evaluator of the printed clause
      (`k29.py`); `kenvctrue`: the extension is in `KEnvC`; `kconstrue`:
      it is consistent. Finding on the way: the clause asks for the
      constructor's result head to carry the level list
      `( i e. _om |-> <. 4o , i >. )`, not the finite list an export
      encoder writes; recorded in the README's deviations.
  - [ ] Optional: the same for Or (parameters, two constructors with
        fields), which exercises the parameter-domain and name conditions.
- [x] F3: layer l derives that the encodings of propext, Quot.sound.{K}
      and Classical.choice.{K} have sorts in every derivable context
      (`lpety`, `lqsty`, `lchty`) and that the context of `lconsax3` is
      derivable (`lax3ctx`); `lconsax3w` states both parts together.
- [x] F4: generators emitted wrong step labels that the build repaired by
      search (30 `FIX` lines); fixed in `k20d.py`, `k20e.py`, `k21b.py`,
      `k21c.py`, `k24f.py`. Layer k no longer uses `ax-cnex` (`lwom`
      replaces `lwcc`). Init export shipped (`INDS.ndjson.xz`);
      `initcheck.sh` exits 0 when only the two known differences remain.
- [x] F5: `l4.src` is expanded from `l4.msrc` in `build.sh`.

### Cleanups

- [x] The generators again emit only steps the build accepts as written
      (2026-12-07): the build had come to repair 279 steps by search
      (`FIX` lines) and 2 unknown labels (`AUTO`), all from k28-k88. Now
      `kh.P` drops an `adantr` onto the same statement, `k13b.up` weakens
      by `ad2antrr` ... `ad10antr` along the left spine, `kh.mptex` and
      `kh.setex` supply the sethood hypotheses of `mptex`, and about 70
      steps name the right lemma (`sylc`, `sylibr`, `syl2anc`, `expr`,
      `rexlimdva2`, `fvmpt` with its map's equation, ...). `KHTRACE=path`
      makes `kh.P` record the generator lines behind every step, which is
      how the remaining ones were found.
- [ ] Remove the dependency on set.mm's complex-number axioms (layers 1-3
      only), which enter only through the decimal syntax tags (`; 1 0` up to
      `; 3 0`), by using finite ordinals as tags.
- [ ] Rebuild `lean-full.mm` after each milestone.
- [ ] Optional: split the directory into sources, generators, checks, data.

Total estimate for steps 0-5: roughly 7 to 12 times the work done before Step 0 (set
before Step 5 was cut down); Steps 0 and 1 are now done.
Step 4 is the largest and least predictable; its main risk is fidelity of the
inductive-type rules (Lean fixed a nested-inductive soundness bug in July
2026). Step 1 gives the most per unit of work.

## Trusted base at the end

Trusted: ZFC + Tarski-Grothendieck; metamath-exe and metamath-knife; the
transcription of the published rules (checked by reading, with the rule
table); for replayed developments, the exporter.

Not trusted: Lean's C++ kernel; proofs checked only by Lean; the generators,
tools and certifier in this repository (an error there yields a proof that
fails to verify, never a wrong theorem).

## Non-goals

* A proof that the C++ kernel implements any specification. Replay of exports
  makes trusting it unnecessary for the developments replayed.
* Any Lean-side proof as a step of the consistency argument.

## References

* M. Carneiro, The Type Theory of Lean, MS thesis, CMU, 2019.
* M. Carneiro, Lean4Lean: Verifying a Typechecker for Lean, in Lean,
  arXiv:2403.14064; TYPES 2025; https://github.com/digama0/lean4lean
* con-leche and con-ron (Lean FRO), bundled independent kernels; Lean
  reference, External Kernels and Lean Export Format:
  https://lean-lang.org/doc/reference/latest/External-Kernels/
* L. Bresolin, M. Mamino, Reflections on Trusting Lean, arXiv:2610.30433.
* B. Werner, Sets in Types, Types in Sets, TACS 1997.
* A. Miquel, B. Werner, The Not So Simple Proof-Irrelevant Model of CC,
  TYPES 2002.
* M. Carneiro, Metamath Zero, arXiv:1910.10703; https://github.com/digama0/mm0
* Lean Kernel Arena: https://arena.lean-lang.org/
* set.mm: https://github.com/metamath/set.mm
