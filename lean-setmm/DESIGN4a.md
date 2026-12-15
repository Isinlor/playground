# Step 4a: model of a non-recursive inductive block (working notes)

Declaration `d = <. <. I , A >. , <. <. P , Q >. , <. L , CS >. >. >.`,
`CS ` j = <. c_j , <. C_j , f_j >. >.`, `M = dom CS`, `B_j = KBd(C_j, P + f_j)`
(the constructor's result type, an application of `I` to `P` bound
variables and `Q` index expressions). Valuations `W(s, r, T)`.

Telescopes (k13): `KXt(e, n, R)` = valuations reached through the first `n`
binders, `KCu(e, n, F, R)` = iterated `LamL` with body `F ` r`.
`LamL x e. A B = U_ x e. A ( { x } X. B )`, application is `F " { a }`.
So `KCu(e, n, G, R)` is also the set of nested tuples
`<. y_0 , <. ... <. y_{n-1} , g >. >. >.` with `g e. G(r)`.

Model at level valuation `s` (`u` the former's level, Prop iff
`KEv(u)(s) = (/)`):

* `Fset(q) = LamL j e. M KCu(KBd(C_j, P), f_j, G_j(q), q KDp Q)` where
  `G_j(q)(r) = 1o` if every index matches
  (`KI(KAg(B_j, m))(W(s, r, T)) = q ` m` for `m e. Q`, `KAg` = argument `m`
  from the end), else `(/)`.
* `T`I(s) = KCu(A, P + Q, q |-> if Prop ( if Fset(q) = (/) , (/) , 1o ) , Fset(q) ), R0)`.
* `T`c_j(s) = KCu(C_j, P + f_j, r |-> if Prop (/) <. j , KTu(r, f_j) >., R0)`,
  `KTu(r, 0) = (/)`, `KTu(r, suc n) = <. r ` n , KTu(r, n) >.`.
  In Metamath `KVc(d, j, U)` takes the constant values `U` of the
  environment that already contains the former (`U ` I = KVi(d, T)`): the
  binder domains of `C_j` are evaluated there, so `kcutyp` applies at `U`
  directly; `KVi`'s fields are evaluated at `T`, and `kxtnm`/`kinmo` move
  reached valuations and argument values between `T` and `U` (the fields
  and index arguments do not mention `I`).
* `T`rec(s) = KCu(RT, P + 1 + M + Q + 1, F_rec, R0)`, major `x = r ` 0`,
  minor `j` at `r ` ( Q + 1 + ( M - 1 - j ) )`:
  Type: `AppT(minor_{1st x}, f, 2nd x)`; Prop with large elimination:
  `w = U. Fset(q)` (the unique witness) and `AppT(minor_{1st w}, f, 2nd w)`;
  Prop with small elimination: `(/)`.
  `AppT(v, 0, t) = v`, `AppT(v, suc n, t) = AppT(v " { 1st t }, n, 2nd t)`.

Admissibility needs, besides shapes, the elimination criterion and
constructor parameter domains equal to those of the type (needed for the
iota rule: the constructor is applied to the recursor's parameters),
derivable judgments for every field domain (`Gamma |- D_i : Sort v_i`,
`v_i <= u` or `u` Prop) and for every argument of `B_j` against the
instantiated type of `I` (iterated `KInst`, as the kernel's inference
does), in the context of `C_j`'s binders.

Telescope lemmas: `kcutyp` (KCu in the product), `kxtsh` (shift),
composition of `KXt`/`KCu` along `m + n` binders, `KAw` (iterated
application) and `kcuapp`, `krcapp` (application of an element of
`KI(KRc(e, n, x))`), `kiba` (value of `KBa` spines), `KTu` in `KCu`,
`AppT(v, n, KTu(r, n)) = AppW(v, n, r)`, satisfaction of the binder
context by reached valuations, universe bounds of `KCu`.

Iota rule entries: `<. nlev , <. L_j , <. R_j , Y_j >. >. >.` with
`R_j = KRh(d, j)`, `L_j` the same lambda telescope with body
`rec params motive minors idx_j (c_j params fields)`, `Y_j` its Pi form
(deviation from Lean's kernel: the constructor's parameters are the
recursor's, as in Carneiro's rule and Lean4Lean's `VDefEq`).

## Recursor typing (k16, working plan)

`KVr(D, U) = ( s |-> KCu(KRt D, NR, FR_s, W(s, R0, U)) )`, `NR = P + suc ( M + suc Q )`.
Reached valuation `x` of the recursor's telescope, positions from the
inside: `x ` 0` major, `x ` (1 .. Q)` indices (`x ` 1` the last), minor `j`
at `x ` ( suc Q + KSb(M, suc j) )`, motive `mo = x ` ( Q + M + 1 )`, params
from `x ` ( Q + M + 2 )` on. `s' = ( j' |-> KEv(USp ` j')(s) )`.
`z(x) = ( v |-> x ` ( 1o + if ( v e. Q , v , suc M + v ) ) )` (the type's
own valuation, params then indices). `Prop' = ( KEv(u)(s') = (/) )`.
`WIT(x) = if Prop' then KFs(D, s', T, z) else { x ` 0 }`,
`FR(x) = U_ w e. WIT(x) KAt(minor_{1st w}, f_{1st w}, 2nd w)`.

1. `x` by `kxtpt`: motive in `KI(MTp)(W(s, g, U))`, minor `j` in
   `KI(MN j)(W(s, Y_j, U))`, major in `KI(MAJs)(W(s, X_1, U))`, where
   `DM(RTp, k)` is read off `krtsh`/`kbdcmp`.
2. `z e. XT(A, P + Q, R0)` at `(s', T)`: `kparxt2` splits off the params `g`
   (`kxteqv` with `krtsh` moves them to `A1p`), `kxtliftf` turns the index
   part `X_1 e. XT(LA, Q, h)` into `z e. XT(KBA, Q, g)`, `kxtcmp` joins,
   `kxtinsl` (`kiinsl` per domain) passes to `s'`, `kxtnm` to `T`.
3. Major value (`kvrmaj`): `kiba` twice, `kict`, `kvis`, `kawext` +
   `kawcmp` + `kcuapp`: `KI(MAJs)(W(s, X_1, U)) = Fz(z)`
   `= if Prop' ( if ( FS = (/) , (/) , 1o ) , FS )`.
4. For `w e. FS`: `w = <. J , t >.`, `kcuinv` gives `t = KTu(q, f_J)` with
   `q e. XT(BD(C_J, P), f_J, PARt(z, Q))` at `(s', T)` and the index match.
5. Minor (`kvrmin`): `kxtliftb` gives `q'` in the minor's field telescope
   with `MAP(q', f_J) = q`, `krcapp` types `AW(minor, f_J, q')` in
   `KI(COD_J)(W(s, q', U))`; `kattu` + `kawext`: it is `KAt(minor, f_J, t)`.
6. `KI(COD_J)(W(s, q', U)) = AW(mo, Q, z) " { CV(w) }`: `kiat`, `kirs`
   (head = motive), index args by `kspls`/`kspis`/`kilift`/`kiinsl`/`kinmo`
   and the match; constructor by `kiba`, `kict`, `U ` c_J = KVc(D, J, U)`,
   `kawcmp`, `kcuapp`: `CV(w) = if Prop' ( (/) , w )`.
7. Body value: `KI(BODYs)(W(s, x, U)) = AW(mo, Q, z) " { x ` 0 }` and
   `x ` 0 = CV(w)` (Type: `WIT = { x ` 0 }`; Prop: `x ` 0 e. 1o`).
8. Union: singleton `WIT` (Type; Prop with large elimination, hypothesis:
   `KFs` is a subsingleton) or every value in `2o` (Prop with small
   elimination: the motive lands in `LSort (/) = 2o` by `krcapp` on `MTp`,
   `kift`, `pilapp`, `kis`).

## Iota rules (k17)

Templates (`k17tpl.py`): `TEL(X) = RC(A1, P, PIn(MT, CHAIN(RC(LF_j, f_j, X))))`
with `LF_j = KLift(BD(C_j, P), suc M, 0)` (the constructor's fields over the
motive and the minor premises); `KRl = KPl(TEL(LB_j), N_j)`,
`LB_j = APP(RS(BD(LF_j, f_j), Q, BA(r.{us}, f_j, 1+P+M)), c_j params fields)`,
`KRy = TEL(YB_j)` with the motive as head; `KRh = KPl(TEL(minor_j fields), N_j)`
(k12). `TEL(Y) = RC(TEL(<0,0>), N_j, Y)` ( `ktel0` ), so all three share
their first `N_j = 1+P+M+f_j` binder types and `kcurc` compares the lambdas
by their bodies on `XT(TEL(<0,0>), N_j, R0)`.

At a rule valuation `r'`: `G1 = r'` shifted by `f_j` (params, motive,
minors), `Zc = (c' |-> r' ` if(c' < f_j, c', suc M + c'))` (fields over the
params: `kxtliftf`, `kxtjoin`, `kxtinsl`), `ZI` its indices and params
(hypothesis `IXH`), `n'` with `MAP(n') = ZI` in the recursor's index
telescope over `G1` ( `kxtliftb` ), `z' = n' KCons m` with `m` the value of
`c_j params fields` ( `kvapp` ). Then `z'` is reached through the
recursor's binders (`kxtsnoc`, `kxtjoin`), the left side's body is
`KAw(KVr, NR, z') = FR(z')` ( `kirs`, `kiba`, `kict`, `kawsnoc`,
`kawcmp`, `kcuapp` ), and `kvriof` gives `FR(z') = KAt(minor_j, f_j,
KTu(Zc, f_j))` (Type: the witness set is `{ m }`; Prop with large
elimination: `KFs` a singleton; small elimination: both values in a
subset of `1o`), which is the right side's body ( `kattu`, `kawext` ), and
`FR(z')` lies in the type's body ( `kvrpt` ).

The model condition of `KMod` quantifies over all tails; `kiota` is at
`R0`. The transfer (k18, `kiotaf`) uses `KCl` of the three terms at 0
( `kdefcl0` ). Closedness goes through the telescope lemma `kcltel`
(closed below `I` iff each binder domain `o` is closed below `I + o` and
the body below `I + N`): the recursor type is closed when `A` and every
`C_j` are (`kclrt`: parameters through `KInsL`, the motive type and the
index telescope through `KLift` of `BD(A1, P)` at depth `1 + M`, each
minor premise `j` at depth `P + 1 + j` through `KLift` of `BD(C_j, P)`),
and `TEL(Y) = RC(RT, 1 + P + M, RC(LF_j, f_j, Y))` is closed when `Y` is
closed below `N_j` (`kcltl`); the three bodies are closed below `N_j`
(the head `r` is a constant, the motive `b(f_j + M)` and the minor
premise `b(f_j + (M - (j + 1)))` are below `N_j`, the runs of bound
variables `KBa` stay below `N_j`), and `KPl` keeps closedness (`kclpl`).

## The environment step (k20)

`E' = <. ( ( 1st ` E ) u. X1 ) , ( ( 2nd ` E ) u. X2 ) >.` with
`X1 = { <. I , <. L , A >. >. , <. R , <. M , KRt d >. >. } u. ran ( j e. M |-> <. c_j , <. L , C_j >. >. )`
and `X2 = ran ( j e. M |-> <. M , <. KRl_j , <. KRh_j , KRy_j >. >. >. )`
(`L`, `M` the level counts, which the model ignores).

Model: `U` agrees with `T` on `dom ( 1st ` E )`, `U ` I = KVi(d, T)`,
`U ` c_j = KVc(d, j, U)`, `U ` R = KVr(d, T, U)`. The three typing lemmas
give the entries at the tail `R0`; closedness (k18) moves them to every
tail. The rules use the instantiated valuation `SG(s)` of the type former
inside the recursor, so the semantic hypotheses are assumed for all level
valuations (`SEMS`), instantiated at `SG(s)` for `kiotat`.

Existence: the constructors' binder domains mention only old names, so
`KVc(d, j, U) = KVc(d, j, T)`; take `U1` = `T` changed at `I` and the `c_j`
(`riota` picks `j` from `c_j`, names injective), then `U` = `U1` changed
at `R` with `KVr(d, T, U1)`. The recursor type mentions only old names,
`I` and the `c_j` (`knmrt`, `knmcs`), none of them `R`, so
`KVr(d, T, U1) = KVr(d, T, U)` (`kvrnm`). The values are made total
(`if ( X e. ( LW ^m D1 ) , X , ( D1 X. { (/) } ) )`) so that `U1` and `U`
are assignments before their typing is known; the typing then shows the
`if` is the identity (values in `LW` by `kilw`).

## Admissibility (k21) and the environments KEnvC (k22)

`SEMS` has three parts per level valuation: universe bounds of the fields,
the typing of the result type's index arguments, and for a former that can
be a Prop with large elimination at most one field tuple per index
valuation. Fields and index arguments mention only old names, so the
judgments that justify them are derivable in `E` itself. `kderxt`: a
judgment derivable in `E`, in the context `C KTl N` of the first `N`
binder domains of `C`, holds at every valuation reached through those
binders (`ksound` with `kxtsat`). The admissibility conditions:

* `UBA`: `u` is syntactically zero, or for every constructor `o` and field
  `k` there is a level `v` with `field : Sort v` derivable and
  `KEv v <= KEv u` at every level valuation (`kubs`).
* `LEC`: if the declaration states large elimination, either `u` is
  nonzero at every level valuation, or there is at most one constructor and
  every field is a derivable Prop or is an index argument of the result
  type (`elimOnlyAtUniverseZero`). `khle1` builds, from the indices, the
  unique field tuple: Prop fields have the single value `(/)` (proof
  irrelevance in the model) and index fields are fixed by the index
  valuation; `khle` lifts this to the hypothesis of `kvrtyp`.
* `TJ`: the index arguments of each constructor's result type have the
  instantiated index domains as types, derivably (`ktypx`).

`ksems` derives `SEMS` from these; `kindexa` is `kindex` with `UBA`,
`LEC`, `TJ` in place of `SEMS`. The kernel's checks imply `UBA` and `LEC`
(`is_geq` and `is_not_zero` are sound for the evaluation of levels); `TJ`
follows from the constructor type's typing by inversion of the
application rule, which is stated here as a condition instead.

`KEnvC = |^| { x e. ~P EV | ( CLB(x) /\ IND(x) ) }`, where `CLB` is the
closure condition of `KEnvB` (scoped sub-environments of the prelude,
definitions and opaque declarations) and `IND(x)` says `x` contains the
extension of each member by each admissible declaration, at all level
counts. The invariant `YC` (in `EV`, scoped, with a model, closed entries)
is kept by definitions (as for `KEnvB`) and by the inductive step
(`kenvcstep`: `kindexa`, `kindscp`, `kextev`, `kextcl`), so `YC` is in the
family and `KEnvC C_ YC` (`kenvcss`); `kenvccons` follows with `kcons`.
