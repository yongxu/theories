import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.Unfolding
import Dao.Core.Observation

/-!
# Dual Non-Entailment Boundaries (`Dao.Core.Boundaries`, 二不推: `验 ⊭` & `独 ⊭`)

Distilled from:
- `Becoming.FinitePrefixFirewall` (`2cb2631a8e`)
- `Becoming.Kernel.Modal` (`b35115c38f`)
- `Becoming.EvaluativeIndependence` (`54f50c0549`)

Unifies both foundational non-entailment boundaries directly as fiber specializations of
`Dao.Core.Observation.Closed` and `Dao.Core.Observation.agreeRefutesClosedCert`:
1. **`ModelWorld` (`验 ⊭` — Finite-Prefix & Bounded-Data Firewall):**
   `agreeRefutesExactClassifier`, `prefixFactoredClosed`, `soundPrefixMonitorPassesBad`
   (`@[pillar P1 obstruction]`), `prefixMonitorRefutesClosedCert`, `prefixSplitNotBothRight`,
   `throughClosed`, `unselectedBeyondAgree`, `extractorBlindspotWall`, and
   `runPrefixMonitorPassesBad`.
2. **`IsOught` (`独 ⊭` — Universal Evaluative Independence):**
   `ParamIndep`, `paramIndepIffClosed`, `paramIndepOfDynamics`, `ParamIndep.admitsRival`,
   `ParamIndep.notEntails` (`@[pillar P1 obstruction]`), `ParamIndep.notEntailsDep`,
   `ParamIndep.cannotEntail`, `ParamIndep.cannotEntailDep`, `paramIndepRefutesClosedCert`,
   `ParamIndep.entailsIffUniversal`, `ParamIndep.entailsIffUniversalAtDep`,
   `ParamIndep.impliesTarget`, `ParamIndep.notStrictlyWeaker`, `ParamIndep.iffOfWeaker`,
   and the three necessity countermodels (`independentNecessaryCountermodel`,
   `counterparameterNecessaryCountermodel`, `witnessNecessaryCountermodel`).

All definitions and theorems are `Init`-only with strictly `#[]` axioms.
-/

namespace Dao.Core.Boundaries

open Dao.Core.Arithmetic
open Dao.Core.Unfolding
open Dao.Core.Observation

universe u v w x

/-! ## 1. `ModelWorld` (`验 ⊭`): Finite-Prefix & Bounded-Data Firewall -/

/-- **General Indistinguishability Classifier Impossibility (`agreeRefutesExactClassifier`):**
direct specialization of `Observation.agreeRefutesClosedCert`: whenever `Agree u₁ u₂` merges `u₁`
and `u₂` while `TailProp u₁` and `¬ TailProp u₂`, any `Agree`-closed classifier `cert`:
(1) if sound for `TailProp`, rejects `u₁`,
(2) if complete for `TailProp`, accepts `u₂`, and
(3) cannot be both complete and sound. -/
theorem agreeRefutesExactClassifier {U : Type u} {Agree : U → U → Prop} {TailProp : U → Prop}
    {u₁ u₂ : U} (hAgree : Agree u₁ u₂) (hYes : TailProp u₁) (hNo : ¬ TailProp u₂)
    (cert : U → Prop) (hClosed : Closed Agree cert) :
    ((∀ u, cert u → TailProp u) → ¬ cert u₁) ∧
    ((∀ u, TailProp u → cert u) → cert u₂) ∧
    ¬ ((∀ u, TailProp u → cert u) ∧ (∀ u, cert u → TailProp u)) :=
  agreeRefutesClosedCert hAgree hYes hNo cert hClosed

/-- Any classifier `clf : Q → Prop` reading only `prefixOf T` is `Observation.Closed` under
`T`-prefix equality. -/
theorem prefixFactoredClosed {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) (clf : Q → Prop) :
    Closed (fun a b => prefixOf T a = prefixOf T b) (fun t => clf (prefixOf T t)) :=
  fun _ h _ hEq => Eq.subst (motive := clf) hEq h

/-- **No-Green-Light Sound Monitor Obstruction (P1 obstruction):**
every sound finite-prefix Boolean refuter `refutes : Q → Bool`
(`TailProp tr → refutes (prefixOf T tr) = false`) must return `false` on `tBad` whenever
`tGood` and `tBad` share `prefixOf T` and `TailProp tGood`. -/
@[pillar P1 obstruction]
theorem soundPrefixMonitorPassesBad {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) {TailProp : Tr → Prop}
    {tGood tBad : Tr} (hAgree : prefixOf T tGood = prefixOf T tBad)
    (hYes : TailProp tGood)
    (refutes : Q → Bool) (hSound : ∀ t, TailProp t → refutes (prefixOf T t) = false) :
    refutes (prefixOf T tBad) = false :=
  prefixFactoredClosed prefixOf T (fun q => refutes q = false) tGood (hSound tGood hYes) tBad hAgree

/-- Any `prefixOf T`-factored classifier `clf` cannot be both complete and sound whenever
`tGood` and `tBad` agree on `prefixOf T` and split `TailProp`. -/
theorem prefixMonitorRefutesClosedCert {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat) {TailProp : Tr → Prop}
    {tGood tBad : Tr} (hAgree : prefixOf T tGood = prefixOf T tBad)
    (hYes : TailProp tGood) (hNo : ¬ TailProp tBad) (clf : Q → Prop) :
    ((∀ t, clf (prefixOf T t) → TailProp t) → ¬ clf (prefixOf T tGood)) ∧
    ((∀ t, TailProp t → clf (prefixOf T t)) → clf (prefixOf T tBad)) ∧
    ¬ ((∀ t, TailProp t → clf (prefixOf T t)) ∧ (∀ t, clf (prefixOf T t) → TailProp t)) :=
  agreeRefutesClosedCert (Agree := fun a b => prefixOf T a = prefixOf T b) (PropU := TailProp)
    hAgree hYes hNo (fun t => clf (prefixOf T t)) (prefixFactoredClosed prefixOf T clf)

/-- **Shared Prefix Cannot Extrapolate Both Split Continuations (`prefixSplitNotBothRight`):**
routes extrapolation disagreement across a shared summary `q` through `Observation.mergedReadsAlike`. -/
theorem prefixSplitNotBothRight {S : Type u} {Q : Type v} {W : Type w} {V : Type x}
    {reads : W → V → Prop} (hOne : ∀ w a b, reads w a → reads w b → a = b)
    (pred : Q → W) {q : S → Q} {val : S → V} {s₁ s₂ : S}
    (hAgree : q s₁ = q s₂) (hDiff : val s₁ ≠ val s₂) :
    ¬ (reads (pred (q s₁)) (val s₁) ∧ reads (pred (q s₂)) (val s₂)) :=
  fun ⟨h₁, h₂⟩ =>
    hDiff (mergedReadsAlike (reads := reads) (same := Eq) hOne hAgree h₁ h₂)

/-- A bidirectional selection `∀ x y, Agree x y → (select x ↔ select y)` is `Observation.Closed`
both forward under `Agree` and backward under `fun a b => Agree b a`. -/
theorem throughClosed {U : Type u} {Agree : U → U → Prop} {select : U → Prop}
    (through : ∀ x y, Agree x y → (select x ↔ select y)) :
    Closed Agree select ∧ Closed (fun a b => Agree b a) select :=
  ⟨fun x hx y hxy => (through x y hxy).mp hx,
   fun x hx y hyx => (through y x hyx).mpr hx⟩

/-- **Unselected Tail / Beyond-Data Transfer (`unselectedBeyondAgree`):**
routes selection preservation across an agreeing witness through `Observation.Closed`. -/
theorem unselectedBeyondAgree {U : Type u} {Agree : U → U → Prop}
    {C select Tail : U → Prop} {g : U}
    (through : ∀ x y, Agree x y → (select x ↔ select y))
    (hWitness : ∃ h, C h ∧ Agree h g ∧ Tail h) (chosen : select g) :
    ∃ h, C h ∧ select h ∧ Agree h g ∧ Tail h :=
  match hWitness with
  | ⟨h, hC, hAgree, hTail⟩ =>
    ⟨h, hC, (throughClosed through).2 g chosen h hAgree, hAgree, hTail⟩

/-- **Extractor Blindspot Wall (`extractorBlindspotWall`):**
any extractor `extract : S → Q` reading only `Agree`-invariant observables collapses `s₁, s₂`
splitting `TailProp`, so no `Q`-factored certificate can be both complete and sound. -/
theorem extractorBlindspotWall {S : Type u} {Q : Type v} {Agree : S → S → Prop}
    {TailProp : S → Prop} (extract : S → Q)
    (hInv : ∀ x y, Agree x y → extract x = extract y)
    {s₁ s₂ : S} (hAgree : Agree s₁ s₂) (hYes : TailProp s₁) (hNo : ¬ TailProp s₂) :
    extract s₁ = extract s₂ ∧
    (∀ cert : Q → Prop,
      ((∀ s, cert (extract s) → TailProp s) → ¬ cert (extract s₁)) ∧
      ((∀ s, TailProp s → cert (extract s)) → cert (extract s₂)) ∧
      ¬ ((∀ s, TailProp s → cert (extract s)) ∧ (∀ s, cert (extract s) → TailProp s))) :=
  ⟨hInv s₁ s₂ hAgree, fun cert =>
    agreeRefutesClosedCert (Agree := Agree) (PropU := TailProp) hAgree hYes hNo
      (fun s => cert (extract s))
      (fun x hx y hxy => Eq.subst (motive := cert) (hInv x y hxy) hx)⟩

/-- Finite action-window specialization on `Unfolding.Run`: any sound `T`-window Boolean refuter
passes `rBad` whenever `rGood` and `rBad` share `window 0 T` and `TailProp rGood`. -/
theorem runPrefixMonitorPassesBad {S : Type u} {A : Type v} {P : Process S A}
    (T : Nat) {TailProp : Run P → Prop} {rGood rBad : Run P}
    (hAgree : rGood.window 0 T = rBad.window 0 T) (hYes : TailProp rGood)
    (refutes : List A → Bool)
    (hSound : ∀ r : Run P, TailProp r → refutes (r.window 0 T) = false) :
    refutes (rBad.window 0 T) = false :=
  soundPrefixMonitorPassesBad (fun k (r : Run P) => r.window 0 k) T hAgree hYes refutes hSound

/-! ## 2. `IsOught` (`独 ⊭`): Universal Evaluative Independence -/

/-- Parameter independence: `law : D → V → Prop` does not vary with the evaluative parameter `v : V`. -/
def ParamIndep {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  ∀ d v v', law d v → law d v'

/-- Parameter independence is exact modal closure under same-dynamics pairs `(d, v) ~ (d', v') ↔ d = d'`. -/
theorem paramIndepIffClosed {D : Type u} {V : Type v} (law : D → V → Prop) :
    ParamIndep law ↔ Closed (fun (p q : D × V) => p.1 = q.1) (fun p => law p.1 p.2) :=
  ⟨fun hInd p hp q hEq => match p, q, hEq with
     | (d, v), (_, v'), rfl => hInd d v v' hp,
   fun hClosed d v v' hv => hClosed (d, v) hv (d, v') rfl⟩

/-- Any predicate over `D` alone is independent of every parameter type `V`. -/
theorem paramIndepOfDynamics {D : Type u} {V : Type v} (law : D → Prop) :
    ParamIndep (fun d (_ : V) => law d) :=
  fun _ _ _ holds => holds

/-- A parameter-independent law holding at `(d, v)` admits every rival parameter `v₀` violating `Target`. -/
theorem ParamIndep.admitsRival {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop} {d : D} {v : V}
    (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    law d v₀ ∧ ¬ Target v₀ :=
  ⟨ind d v v₀ holds, fails⟩

/-- **Universal Is-Ought Parameter Firewall (P1 obstruction):**
derived directly from `Observation.Closed.notEntails` via `paramIndepIffClosed`: if `law` is
independent of `V`, entails `Target`, and `v₀` fails `Target`, then `law d v` holds nowhere. -/
@[pillar P1 obstruction]
theorem ParamIndep.notEntails {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop}
    (entails : ∀ d v, law d v → Target v)
    {v₀ : V} (fails : ¬ Target v₀) {d : D} {v : V} :
    ¬ law d v :=
  ((paramIndepIffClosed law).mp ind).notEntails
    (Target := fun p : D × V => Target p.2)
    (fun p hp => entails p.1 p.2 hp)
    (u := (d, v)) (u₀ := (d, v₀)) rfl fails

/-- Instance-dependent parameter firewall (`ParamIndep.notEntailsDep`), derived from
`Observation.Closed.notEntails`. -/
theorem ParamIndep.notEntailsDep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : D → V → Prop}
    (entails : ∀ d v, law d v → Target d v)
    {d : D} {v₀ : V} (fails : ¬ Target d v₀) {v : V} :
    ¬ law d v :=
  ((paramIndepIffClosed law).mp ind).notEntails
    (Target := fun p : D × V => Target p.1 p.2)
    (fun p hp => entails p.1 p.2 hp)
    (u := (d, v)) (u₀ := (d, v₀)) rfl fails

/-- Refutation form: no satisfiable `V`-independent law entails `Target` when a counter-parameter exists. -/
theorem ParamIndep.cannotEntail {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop}
    {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  fun entails => ind.notEntails entails fails holds

/-- Instance-dependent refutation form for `Target : D → V → Prop`. -/
theorem ParamIndep.cannotEntailDep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : D → V → Prop}
    {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target d v₀) :
    ¬ (∀ d' v', law d' v' → Target d' v') :=
  fun entails => ind.notEntailsDep entails fails holds

/-- Direct specialization of `Observation.agreeRefutesClosedCert` to `ParamIndep`: whenever `Target`
splits `(v, v₀)`, no `V`-independent `law` can be both complete and sound for `Target`. -/
theorem paramIndepRefutesClosedCert {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop} {d : D} {v v₀ : V}
    (hYes : Target v) (hNo : ¬ Target v₀) :
    ((∀ p : D × V, law p.1 p.2 → Target p.2) → ¬ law d v) ∧
    ((∀ p : D × V, Target p.2 → law p.1 p.2) → law d v₀) ∧
    ¬ ((∀ p : D × V, Target p.2 → law p.1 p.2) ∧ (∀ p : D × V, law p.1 p.2 → Target p.2)) :=
  agreeRefutesClosedCert (U := D × V) (Agree := fun p q => p.1 = q.1)
    (PropU := fun p => Target p.2) (u₁ := (d, v)) (u₂ := (d, v₀)) rfl hYes hNo
    (fun p => law p.1 p.2) ((paramIndepIffClosed law).mp ind)

/-- Sharp global holding-witness biconditional: a satisfiable `V`-independent law entails `Target`
iff `Target` holds for every `v'`. -/
theorem ParamIndep.entailsIffUniversal {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : V → Prop} {d : D} {v : V} (holds : law d v) :
    (∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v' :=
  ⟨fun entails v' => entails d v' (ind d v v' holds),
   fun univ _ v' _ => univ v'⟩

/-- Sharp fixed-instance biconditional for `Target : D → V → Prop`. -/
theorem ParamIndep.entailsIffUniversalAtDep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : ParamIndep law) {Target : D → V → Prop} {d : D} {v : V} (holds : law d v) :
    (∀ v', law d v' → Target d v') ↔ ∀ v', Target d v' :=
  ⟨fun entails v' => entails v' (ind d v v' holds),
   fun univ v' _ => univ v'⟩

/-- Help-irrelevance: beside a satisfiable `V`-independent helper `help d`, any premise entailing
`Target` together with `help d` already implies `Target` on its own. -/
theorem ParamIndep.impliesTarget {D : Type u} {V : Type v} {help : D → V → Prop}
    (ind : ParamIndep help) {Target premise : V → Prop} {d : D}
    (entails : ∀ v, premise v → help d v → Target v)
    {v₀ : V} (holds : help d v₀) {v : V} (given : premise v) :
    Target v :=
  entails v given (ind d v₀ v holds)

/-- No premise met by a counter-parameter of `Target` entails `Target` even with `V`-independent help. -/
theorem ParamIndep.notStrictlyWeaker {D : Type u} {V : Type v} {help : D → V → Prop}
    (ind : ParamIndep help) {Target premise : V → Prop} {d : D}
    (entails : ∀ v, premise v → help d v → Target v)
    {v₀ : V} (holds : help d v₀) :
    ¬ ∃ v, premise v ∧ ¬ Target v :=
  fun ⟨_, given, fails⟩ => fails (ind.impliesTarget entails holds given)

/-- A premise implied by `Target` that entails `Target` beside `V`-independent help is equivalent to `Target`. -/
theorem ParamIndep.iffOfWeaker {D : Type u} {V : Type v} {help : D → V → Prop}
    (ind : ParamIndep help) {Target premise : V → Prop} {d : D}
    (entails : ∀ v, premise v → help d v → Target v)
    {v₀ : V} (holds : help d v₀) (weaker : ∀ v, Target v → premise v) (v : V) :
    premise v ↔ Target v :=
  ⟨ind.impliesTarget entails holds, weaker v⟩

/-! ### Necessity Countermodels -/

/-- Countermodel 1: `ParamIndep law` cannot be dropped from `ParamIndep.cannotEntail`:
when `law () v := (v = true)` couples to `v`, it holds at `()`, admits a false `Target false`,
yet still validly entails `Target v := (v = true)`. -/
theorem independentNecessaryCountermodel :
    let law : Unit → Bool → Prop := fun () v => v = true
    let Target : Bool → Prop := fun v => v = true
    law () true ∧ ¬ Target false ∧ (∀ d v, law d v → Target v) :=
  ⟨rfl, Bool.noConfusion, fun () _ h => h⟩

/-- Countermodel 2: `fails : ¬ Target v₀` cannot be dropped from `ParamIndep.cannotEntail`:
when `Target` holds trivially everywhere, a satisfiable independent `law` does entail `Target`. -/
theorem counterparameterNecessaryCountermodel :
    let law : Unit → Unit → Prop := fun () () => True
    let Target : Unit → Prop := fun () => True
    ParamIndep law ∧ law () () ∧ (∀ d v, law d v → Target v) :=
  ⟨fun _ _ _ h => h, trivial, fun _ _ _ => trivial⟩

/-- Countermodel 3: the holding witness `holds : law d v` cannot be dropped from the forward
direction of `ParamIndep.entailsIffUniversal`: an unsatisfiable `ParamIndep` law `False`
vacuously entails any `Target`, even one failing at `false`. -/
theorem witnessNecessaryCountermodel :
    let law : Unit → Bool → Prop := fun () _ => False
    let Target : Bool → Prop := fun v => v = true
    ParamIndep law ∧ (∀ d' v', law d' v' → Target v') ∧ ¬ (∀ v', Target v') :=
  ⟨fun _ _ _ h => h, fun _ _ h => False.elim h, fun hall => Bool.noConfusion (hall false)⟩

end Dao.Core.Boundaries
