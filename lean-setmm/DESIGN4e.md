# Step 4e: structure eta, unit-like types, projections, let, literals (plan)

## What the theory has to say

Lean4Lean's judgment (`VEnv.IsDefEq`, transcribed in the k layer) has 13
rules; none is about structures. Lean's kernel adds, on top of the
judgment:

* `Expr.proj S i e`: the `i`-th field of `e : S params`, where `S` is
  structure-like (one constructor, no indices, not recursive), with the
  reduction `proj S i (S.mk params fields) ~> field_i`;
* eta for structures: `e == S.mk params (proj S 0 e) ... (proj S (n-1) e)`
  for every `e : S params` (`try_eta_struct`);
* unit-like types: `e == e'` for `e e' : S params` when `S` has one
  constructor with no fields (`is_def_eq_unit_like`);
* `let x := v; b` (expanded to `b[v/x]`, as in Lean4Lean);
* Nat and String literals with built-in arithmetic on Nat literals.

Lean4Lean's paper treats `let`, projections and literals as abbreviations
(a projection is the recursor applied to the field selector; a Nat literal
is a `Nat.succ` chain; a String literal is `String.mk` of a `List Char`).
Eta for structures is the one item that changes the theory: it is not
derivable from the iota rules.

## The plan: eta as an entry added with the structure

Like the iota rules, the eta equation of a structure becomes a definitional
equation entry of the environment, added by the declaration step of a
structure and checked in the model the step builds. With `S` a single,
non-recursive former with one constructor `mk`, `P` parameters, no
indices, fields `F_1 ... F_n` (each `F_i` over the parameters and the
earlier fields) and sort never `Prop` (for a `Prop` structure eta already
follows from proof irrelevance):

* `proj_i ps s = S.rec.{w_i, us} ps (fun x : S ps => F_i[proj_k ps x / f_k, k < i])
  (fun f_1 ... f_n => f_i) s`, where `w_i` is the level of `F_i`'s sort
  (the universe bound that 4a's admissibility already asks for, made
  explicit as part of the declaration);
* `ETA = <. L , <. ( fun ps s => s ) , <. ( fun ps s => mk ps (proj_1 ps s) ... (proj_n ps s) ) ,
  ( forall ps , S ps -> S ps ) >. >. >.`.

From `ETA` the judgment derives `e == mk params (proj_1 e) ... (proj_n e)`
for every `e : S params` (`extra`, `appDF`, `beta`); unit-like types are
the case `n = 0`, where `e == mk params == e'`.

Model. 4a's model gives the former the value `KVi(d, T)`: at parameters
`q`, `Fset(q) = { <. 0 , KTu(r, n) >. | r reached through the fields }`
when the sort is not `Prop`. So every element `s` is `<. 0 , KTu(r, n) >.`,
the iota rule (an entry the model satisfies) gives `[[proj_i ps s]] = r ` (n-1-i)`
by induction on `i` (the motive of `proj_i` only matters for typing), and
`[[mk ps (proj s)]] = <. 0 , KTu(r, n) >. = s`.

Pieces, in the order of 4a's k17-k22:

1. `KEt(d, ws)`: the eta entry of declaration `d` with field levels `ws`
   (a Metamath definition, printed from a Python template as k12tpl and
   k17tpl do, and checked in Python against the kernel's behaviour on
   Init's structures: the equation's two sides agree after Lean's own
   eta-expansion).
2. Closedness and names of the entry (as k18, k19).
3. The entry holds in the model of the 4a step (the heart; as k17's
   rule at a valuation: case analysis on the major premise, the iota rule
   at the constructor value, `KTu`).
4. The step for a structure with its eta entry and the environments
   `KEnvF` closed under it and under the steps of `KEnvE`; consistency.
5. A real structure: `Prod` or `PProd` from the export, as k29/k38/k53.

Projections, `let` and literals stay translations at the reading level
(README "Not covered" says so), with `proj` read as `proj_i` above.

## Progress

`k54tpl.py` is the template of the entry (`TY`, `LHS`, `RHS`, with the
projections built by a `seqom` over the fields whose state is the pair
(remaining telescope, `mk params proj_0 ... proj_(k-1)`); `KInst`
instantiates the telescope's body with each projection, the motive of
`proj_k` is the domain of field `k` lifted over the motive's binder, the
recursor's level list is `( i e. _om |-> if ( i = (/) , ( w ` k ) , <. 4o , U. i >. ) )`).
Checked in Python with recgen's checker (k17tpl's, extended to compare
projections of stuck terms componentwise): both sides of the entry have
type `TY`, each projection has the type of Lean's own projection (with
Lean's projections of `s` read as these) and computes the field on a
constructor application. classical_em: 6 structures in Type agree;
mut_small: 5; Init (`INDS.ndjson`): 481 agree, 2 differ (`Float.Model`,
`Float32.Model`, whose typing needs Nat literal arithmetic, the same two
that k17tpl and k23tpl cannot type); 3 structures in Prop skipped.

Next: print the template as `df-ket` ( `( d KEt <. r , w >. )` ), evaluate
it in Metamath on a real structure (as k26b/k39b), then the closedness and
names of the entry, the entry in the 4a model, the step and `KEnvF`.

## The entry in the 4a model (plan)

At a level valuation where the structure's sort is not zero and a
valuation `r` reached through the parameters and `s` (with `s` in the
former's value at the parameters):

1. `s = <. (/) , KTu(phi, n) >.` with `phi` reached through the
   constructor's field telescope at the parameters (4a's `Fset` with one
   constructor and no indices).
2. Along the `seqom`: the value of the state's telescope `T_k` is the
   constructor's telescope from field `k` on, with the fields below `k`
   at `phi` (`kiinst`: the model commutes with `KInst`), and the value of
   `APP_k` is `mk` applied to the parameters and `phi_0 ... phi_(k-1)`.
3. `[[ proj_k s ]] = phi_k`: the arguments of the recursor are reached
   through its binders (the motive lies in `S params -> Sort w_k` because
   the field's domain has sort `w_k`, a derivable judgment that the
   step's admissibility asks for and `ksound` turns into membership in
   the universe; the minor premise because `[[ motive ( mk fields ) ]]` is
   the field's domain, by 3. below `k`; `s` by 1.), and 4a's recursor
   value for a sort that is not zero is `AppT(minor, n, KTu(phi, n))`,
   which is `phi_k`.
4. `[[ APP_n ]] = <. (/) , KTu(phi, n) >. = s` (4a's constructor value at
   arguments reached through its binders), so both sides' bodies agree
   and the two lambdas are equal ( `kcurc` ).

Admissibility for the step: 4a's conditions, one constructor, no
indices, the sort never zero at any level valuation (Lean's structures in
`Prop` get eta from proof irrelevance), and for each field `k` the
derivable judgment `Gamma_k |- F_k : Sort ( w ` k )` with `Gamma_k` the
parameters and the earlier fields (4a asks for some such level below the
structure's; here it is named).

4a lemmas the proof will use: `kcurc` (two iterated lambdas over the same
first binders are equal when their bodies agree on the reached
valuations), `kvapp` (a constant of the declaration applied to parameters
and arguments reached through its binders), `kvriof` (the recursor's body
at a constructor value is the minor premise applied to the fields),
`kiinst` (the model commutes with `KInst`), `kxtpt` (each value of a
reached valuation lies in its binder's domain), `kderxt` (a derivable
judgment in the context of the first binders holds at every reached
valuation: the field levels), `kdefcl0` (closed terms ignore the tail),
`kiota`/`kiotaf`/`kiotat` (the model of the iota rule at `R0`, then at
every tail; the pattern for the eta entry), `kcltel`, `kclrc`, `kclba`,
`kclpl` (closedness), `knmtel`, `knmrc`, `knmba`, `knmpl` (names), and
the step `kindex`/`kindexa` with `KEnvC`'s `kenvcadd`.

Status (k54a, dev-built): `df-ket` and `ketval` ( `( ( R KEt D ) ` W )`
at `W e. ( ( KLv ` _om ) ^m _om )` ). The Metamath smoke test of
`df-ket` (as k26b, which needs `KInst` in ksmoke's evaluator) is
postponed until the semantics is in place.

Revision (k54tpl): the fields' telescope over the parameters and `s` is
`T_0 = ( <. C , GP >. KTy P )` (the constructor's closed type with its
parameters instantiated by the bound variables `P ... 1`), so each state's
telescope is literally k14's `KTy` of `C` at `P + k` with the parameters
and the projections built so far as arguments ( `df-kty` is the same
`seqom` of `KInst` on the body). k14's `kity0` then gives the semantic
invariant directly: `( <. C , G >. KTy J )` is an expression whose
binder domains have, at any valuation, the values of `C`'s domains at the
arguments' values (`KPv`), and `kity` turns arguments typed by those
domains into a valuation reached through `C`'s binders. (A beta-redex
motive over all earlier projections would avoid `KInst` but grows
exponentially with the number of fields: it ran out of memory on Init.)

Further 4a lemmas for step 1 of the model proof: `kvival` (the former's
value: `KCu` over the former's binders of `KFs`, or of its nonemptiness for
a `Prop`), `kfsval` ( `KFs` is `LamL o e. M` of `KCu` over the
constructor's fields with body `1o` when the index arguments match),
`kcuinv` (an element of such a `KCu` is `( q KTu N )` for a valuation `q`
reached through the binders), `kvcval` (the constructor's value: `KCu` of
`<. J , ( z KTu f ) >.` ), `ktuval`.

Done so far (dev-built): k54a ( `df-ket` , `ketval` ), k55a ( `ktyagree` :
`( X KTy K )` depends only on the first `K` arguments), k55b ( `ketsq` : the
first component of the state after `M` steps is `( <. C , GQ >. KTy ( P +o M ) )` ,
`GQ` the parameters as bound variables below `P` and the projections
above). Next: the semantic core (steps 1-4 above) with `kity0` at
`A = C`, `G = GQ`, `N = P + n`, then closedness and names of the entry,
the step and `KEnvF`.

## Redesign (decided after k55): projection constants

Checking the recursor-based entry in the model needs, for every
projection, a valuation reached through the recursor's binders: the
motive in `S params -> Sort w_k` (a derivable universe judgment for every
field and `ksound`), the minor premise in its Pi type (through the
motive's value at constructor values, by an induction over all
valuations), then `kvriof`. Projection constants avoid all of it:

* the structure's step adds, besides 4a's former, constructor, recursor
  and iota rule, `n` fresh constants `p_k` (a family of names, as 4c's
  formers and recursors) with types
  `Y_k = forall params ( s : S params ) , F_k [ p_j params s / field_j ]`,
  written with k14's `KTy`: the domain of `( <. C , G >. KTy ( P + k ) )`
  where `G` gives the parameters (bound variables under `s` ) and then
  the constant spines `p_j params s` (no recursion, no `seqom` );
* the entries `p_k params ( mk params fields ) == field_k` (as Lean's
  projection reduction) and the eta entry
  `s == mk params ( p_0 params s ) ... ( p_(n-1) params s )` (a `seqom`
  only for the application spine);
* the model gives `p_k` the value "the `k`-th component of the field
  tuple of `s`": every element of a structure's value in `Type` is
  `<. (/) , KTu(phi, n) >.` ( `kfsval` , `kcuinv` ), so the eta entry is
  4a's constructor value at `phi` ( `kvapp` ), the reduction entries hold
  by the same, and `p_k`'s type holds by `kity0` (its domain's value is
  `F_k` at the parameters and `phi_0 ... phi_(k-1)`, which `phi_k` lies
  in, `phi` being reached through the constructor's binders).

Lean's `Expr.proj S k e` is read as `p_k params e` for structures in
`Type`; for structures in `Prop` (projections only of proof fields) as
the recursor with a motive in `Prop`, which needs no new step (eta there
is proof irrelevance). `df-ket` , `ktyagree` and `ketsq` (k54a, k55) were
written for the recursor-based entry; `ktyagree` stays useful, `df-ket`
and `ketsq` will be replaced.

Progress on the projection-constant design (dev-built):

* k56tpl: the templates; `python3 -I k56tpl.py` checks, on every structure
  whose sort is not syntactically zero, that the constants' types are
  Lean's projection types (with `p_k params e` read as `Expr.proj`), both
  sides of every entry have the entry's type, and the reduction entries'
  sides are convertible: Init 346 agree, 2 differ (`Float.Model`,
  `Float32.Model`, the known Nat-literal exceptions), 138 in Prop skipped;
  classical_em 4, mut_small 5.
* k56a: `df-kpy`, `df-kpr`, `df-kee`, `df-kvp` and their values.
* k57a: `kvapp1` (a constant with the identity level list applied to bound
  variables), `ksb0`, `ksbsucg`, `ktusq`, `ktucmp`, `ktucmp0`.
* k57b: `krcdm`, `kxtrcpi` (telescopes `forall (first P binders of E)
  (x : Y), X`).
* k57c: `kstsps`, `kstb0`, `kstel` (every element of `S params` is the
  constructor's value at a valuation of its fields), `kstcv` (and
  conversely).
* k57d: `knna3`, `kstz` (at a level valuation where the sort is zero the
  fields are `(/)`, under `UZ`), `kubz` (`UZ` from 4a's universe bounds).
* k57e: `kstfp` (the projections' bodies at `( Q KCons X )` are the field
  values).

* k57f: `kppsh` (the valuation `KPv` of k14's `kity0` at the projections'
  type is the shifted field valuation).
* k57g: `kgqex` (the arguments `GQ` of the projections' types are
  expressions), `kfpfd`, `kpjv` (the value of `p_j params s`).
* k57h: `kpyt1` (at `( Q KCons X )` the body of projection `K`'s value lies
  in the codomain of its type).
* k57i: `kpyty` (the projection constants' values lie in their types'
  values at `R0`; MK1 for the new constants).
* k57j: `kfpcv`, `ktlpi`, `kxtnmc` (lemmas for the entries).
* k57k: `kvapp2`, `kmkex`, `kmksp` (the spine `mk params (p_0 params x) ...`).
* k57l: `kpjq`, `kmkab` (the body of the eta entry is `x`).
* k57m: `keeta` (the eta entry holds at `R0`).
* k57n: `kpyz`, `kprb` (the body of the reduction entries).
* k57o: `kprred` (the reduction entries hold at `R0`).

Then (dev-built, in the build from milestone 63 on):

* k57p, k57q: closedness of the projections' types and of the entries'
  sides and types (`kclty`, `kclmk`, `kclgq`, `kclpy`, `kclee`, `kclpr`).
* k57r: their constants (`knmkt`, `knmgq`, `knmpy`, `knmmk`, `knmee`,
  `knmpr`).
* k57s: `kpyex`, `kvplw`, `kvpnm`, `kupdpj` (the assignment updated at the
  projection names).
* k57t: `kmpy`, `kmee`, `kmpr`, `kmodsu` (an assignment that models 4a's
  extension and gives the projection names `KVp` models the extension with
  the projections and the entries, by k20's `kmodx1` and `kmodx2`).
* k57u: `knmpyd`, `kmods` (the extension has a model: 4a's assignment from
  `kindu`, updated by `kupdpj`, still models 4a's extension by `kmodagr`).
* k57v: `kextevs`, `kextcls`, `kscps` (the extension is an environment with
  closed entries, in scope).
* k58: `ADMS` (4a's checks, one constructor, no indices, not in `Prop`,
  distinct projection names not declared after the inductive type),
  `kenvfstep`, `df-kenvf`, `kenvfss`, `kenvfind`, `kenvfcons`, `kenvef`,
  `kenvfadd`, `kenvfadde`, `kenvfaddr`, `kenvfadda`.

* k59: a smoke test on a real structure-like type, Lean's `PUnit` from
  `classical_em.ndjson` (one constructor, no fields, a level parameter,
  large elimination by the singleton criterion): `kadmpunit` proves `ADMS`
  at the prelude with no projection names, `kenvfpunit` puts the prelude
  with PUnit and its eta entry (Lean's unit-like rule) in `KEnvF`,
  `kconspunit` is its consistency.

* k90a: a smoke test with fields, Lean's `Subtype` from Init's export
  (two parameters, the second a predicate; fields `val : a` and
  `property : p val`, the second dependent and in `Prop`; sort
  `max 1 u`): `kadmsubt` proves `ADMS` at the prelude with the projection
  names 19 and 20, `kenvfsubt` puts the prelude with Subtype, its two
  projection constants, its eta entry and its two projection reduction
  entries in `KEnvF`, `kconssubt` is its consistency. The evaluator
  (k89a's) learned the typing of `p val` (`kdrappdf` with the types of the
  bound variables), the universe bound and the elimination criterion over
  all level valuations for a maximum of levels (`kevmv`, `kevsv`, `kev0v`,
  `ssun1`/`ssun2`, `ssn0`), and the names of the extension (the range of
  the constructor map on `1o` by `fmptsng`, `rnsnop`).
