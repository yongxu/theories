import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Becoming.Frame
import Becoming.Viability
import OperationalSpace.RealScale

/-!
# Willems Dissipative Open-Systems Engine (`OperationalSpace.Willems`)

Core Kernel II, 28 November 2026. Formalizes discrete-time relational and
deterministic Willems dissipativity, arbitrary finite cyclic feedback network interconnections,
the 2-component quadratic small-gain theorem with sharp instability counterexample, and a direct
bridge from discrete `Nat` reserve-headroom dynamics, joining onto `0`-axiom `Becoming.Frame` and
`Becoming.Viability`.

* **Relational & Deterministic Willems Components (`RelDissipative`, `RelDissipative.ofDet`):**
  A component carries a relational transition `step : X → U → X → Prop` (admitting non-deterministic
  disturbances / relational unfolding), an output map `out : X → U → Y`, a real storage function
  `storage : X → ℝ`, and a supply rate `supplyRate : U → Y → ℝ` satisfying
  `storage x' - storage x ≤ supplyRate u (out x u)`. Whenever every allowed step has non-positive
  supply rate, every sublevel `{x | storage x ≤ R}` is a `Becoming.Invariant`, constructively forms
  a `Becoming.Viability.Certificate`, and certifies eternal `Becoming.Viability.Kernel`.
  A component is a kernel component over the reals (`realScale`, `RelDissipative.toKernel`, with
  the supply rate as the kernel's draw and zero as its supply), and the single-step, sublevel and
  trace laws are the kernel's `DiscreteDissipative.storage_step_le`, `neutral_pair_invariant` and
  `DiscreteDissipative.storage_trace_le` at it.
* **Arbitrary Finite Cyclic Network Interconnection (`CyclicNetwork`):**
  A finite family of dissipative components coupled by an arbitrary cyclic wiring predicate
  `Allowed : (∀ i, X i) → (∀ i, U i) → Prop` with non-negative weights `weight i ≥ 0` whose
  weighted supply rate is neutral (`∑ i, weight i * w_i ≤ 0`). The weighted total storage
  `totalStorage` is non-increasing along single steps (`totalStorage_step_le`), finite traces
  (`totalStorage_trace_le`), and runs (`run_stays_viable`), yields a `Becoming.Viability.Certificate`
  and eternal `Becoming.Viability.Kernel` (`sublevel_certifies_kernel`), and closes compositionally
  as a `RelDissipative` component (`toRelDissipative`) preserving `N.Allowed` in its step relation.
  The network is a kernel network (`CyclicNetwork.toKernel`, nodes rescaled by `realWeight`); its
  weighted step inequality is `Network.pooled_le` with a translation of list sums to `Finset`
  sums (`realScale_sum_univ`), and the step law is the single-component law at
  `toRelDissipative`. Well-posedness / trajectory existence is kept cleanly separate from invariance (explicit
  `Becoming.Run` in `run_stays_viable`).
* **2-Component Quadratic Small-Gain & Parametric Sharp Threshold (`smallGainWeight₂`,
  `quadratic_small_gain_certifies_kernel`, `small_gain_gt_one_escapes_parametric`,
  `small_gain_gt_one_escapes`):**
  Uses the strictly positive, division-free weight `(1 + γ₁ ^ 2) / (1 + γ₂ ^ 2)` (well-defined even
  at `γ₂ = 0`) to prove exact cancellation for `γ₁ * γ₂ ≤ 1` (and strict dissipation for
  `γ₁ * γ₂ < 1` off the origin), certifying eternal `Becoming.Viability.Kernel` via `CyclicNetwork Bool`
  (`smallGainNetwork_certifies_kernel`, projecting cleanly to `quadratic_small_gain_certifies_kernel`).
  Paired with a non-vacuous stable witness (`γ₁ = 1/2, γ₂ = 1`), a parametric sharp escape theorem
  for all `γ₁ > 0, γ₂ > 0` with `1 < γ₁ * γ₂`, and its concrete `(2, 1)` specialization showing
  every nonzero initial state escapes every finite positive-weighted sublevel in finitely many steps.
* **Discrete `Nat` Reserve-Headroom Bridge (`reserveComponent`, `reserve_headroom_is_willems`):**
  Shows that a `Nat`-valued reserve update `res' = res + renewal - draw` (`draw ≤ res + renewal`)
  with storage `V(res) := -(res : ℝ)` and supply rate `w(draw, renewal) := (draw : ℝ) - (renewal : ℝ)`
  satisfies exact Willems dissipativity, identifying `V(res) ≤ -(floor : ℝ)` with `floor ≤ res`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or disallowed market words, and depend only on Lean's three
standard axioms via Mathlib.
-/

namespace OperationalSpace.Willems

universe q u v w

/-! ## 0. The reals as a kernel scale -/

/-- The reals as a kernel ordered scale: `OperationalSpace.realOrderedScale` under its Willems name. -/
abbrev realScale : Becoming.Kernel.DissipativeOpen.OrderedScale ℝ :=
  _root_.OperationalSpace.realOrderedScale

/-- `realScale` is right-cancellative. -/
theorem realScale_rightCancellative :
    Becoming.Kernel.DissipativeOpen.RightCancellative realScale :=
  _root_.OperationalSpace.realOrderedScale_rightCancellative

theorem realScale_interchange : Becoming.Kernel.DissipativeOpen.Interchange realScale :=
  fun a b c d => add_add_add_comm a b c d

/-- Multiplication by a non-negative real as a kernel weight. -/
noncomputable def realWeight (w : ℝ) (hw : 0 ≤ w) :
    Becoming.Kernel.DissipativeOpen.Weight realScale where
  map := fun a => w * a
  mono := fun h => mul_le_mul_of_nonneg_left h hw
  map_add := fun a b => mul_add w a b

/-- The kernel pool over a list is the list sum of the mapped list. -/
theorem realScale_sum_list {ι : Type q} (f : ι → ℝ) :
    ∀ l : List ι, realScale.sum l f = (l.map f).sum
  | [] => rfl
  | j :: l => congrArg (f j + ·) (realScale_sum_list f l)

/-- The kernel pool over an enumeration of a finite type is the `Finset` sum. -/
theorem realScale_sum_univ {ι : Type q} [Fintype ι] (f : ι → ℝ) :
    realScale.sum Finset.univ.toList f = ∑ i : ι, f i :=
  (realScale_sum_list f _).trans (Finset.sum_map_toList Finset.univ f)

/-! ## 1. Discrete-Time Relational & Deterministic Willems Dissipative Components -/

/-- Discrete-time relational Willems dissipative open system with state `X`, input `U`, output `Y`,
real storage `storage`, and supply rate `supplyRate`. -/
structure RelDissipative (X : Type u) (U : Type v) (Y : Type w) where
  step : X → U → X → Prop
  out : X → U → Y
  storage : X → ℝ
  supplyRate : U → Y → ℝ
  dissipative : ∀ x u x', step x u x' → storage x' - storage x ≤ supplyRate u (out x u)

/-- Construct a `RelDissipative` component from a deterministic state transition `next : X → U → X`. -/
def RelDissipative.ofDet {X : Type u} {U : Type v} {Y : Type w}
    (next : X → U → X) (out : X → U → Y)
    (storage : X → ℝ) (supplyRate : U → Y → ℝ)
    (hDiss : ∀ x u, storage (next x u) - storage x ≤ supplyRate u (out x u)) :
    RelDissipative X U Y where
  step := fun x u x' => x' = next x u
  out := out
  storage := storage
  supplyRate := supplyRate
  dissipative := fun x u x' hstep => by
    subst hstep
    exact hDiss x u

/-- Process induced by restricting a `RelDissipative` component to allowed state-input pairs. -/
def RelDissipative.toProcess {X : Type u} {U : Type v} {Y : Type w}
    (C : RelDissipative X U Y) (Allowed : X → U → Prop) : Generative.Process X U :=
  ⟨fun x u x' => Allowed x u ∧ C.step x u x'⟩

/-- A Willems component as a kernel component: the signed supply rate is the kernel's `inRate`, and
the kernel's `outRate` is zero. Kernel neutrality `inRate ≤ outRate` is then `supplyRate ≤ 0`. -/
noncomputable def RelDissipative.toKernel {X : Type u} {U : Type v} {Y : Type w}
    (C : RelDissipative X U Y) :
    Becoming.Kernel.DissipativeOpen.DiscreteDissipative ℝ realScale X U Y where
  step := C.step
  out := C.out
  storage := C.storage
  inRate := C.supplyRate
  outRate := fun _ _ => 0
  dissipative := fun x u x' h => by
    have hd := C.dissipative x u x' h
    show C.storage x' + 0 ≤ C.storage x + C.supplyRate u (C.out x u)
    linarith

/-- Single-step storage monotonicity whenever allowed inputs have non-positive supply rate: the
kernel's `DiscreteDissipative.storage_step_le` at `C.toKernel`. -/
theorem RelDissipative.storage_step_le_of_nonpos_supply {X : Type u} {U : Type v} {Y : Type w}
    (C : RelDissipative X U Y) {Allowed : X → U → Prop}
    (hSupply : ∀ x u, Allowed x u → C.supplyRate u (C.out x u) ≤ 0)
    {x x' : X} {u : U} (hstep : (C.toProcess Allowed).step x u x') :
    C.storage x' ≤ C.storage x :=
  C.toKernel.storage_step_le (Allowed := Allowed) realScale_rightCancellative hSupply hstep

/-- Every sublevel `{x | C.storage x ≤ R}` is a `Becoming.Invariant` under non-positive supply. -/
theorem RelDissipative.storage_nonincreasing_of_nonpos_supply {X : Type u} {U : Type v} {Y : Type w}
    (C : RelDissipative X U Y) {Allowed : X → U → Prop} (R : ℝ)
    (hSupply : ∀ x u, Allowed x u → C.supplyRate u (C.out x u) ≤ 0) :
    Becoming.Invariant (C.toProcess Allowed) (fun x => C.storage x ≤ R) :=
  fun s a t hstep hs =>
    Becoming.Kernel.DissipativeOpen.neutral_pair_invariant C.toKernel (Allowed := Allowed) R
      realScale_rightCancellative hSupply s hs t ⟨a, hstep⟩

/-- Multi-step storage monotonicity along any finite `Generative.Trace` under non-positive supply. -/
theorem RelDissipative.storage_trace_le_of_nonpos_supply {X : Type u} {U : Type v} {Y : Type w}
    (C : RelDissipative X U Y) {Allowed : X → U → Prop}
    (hSupply : ∀ x u, Allowed x u → C.supplyRate u (C.out x u) ≤ 0) :
    ∀ {x x' : X} {us : List U},
      Generative.Trace (C.toProcess Allowed) x us x' → C.storage x' ≤ C.storage x :=
  fun h => C.toKernel.storage_trace_le (Allowed := Allowed) realScale_rightCancellative hSupply h

/-- A storage sublevel contained in `guard` yields a `Becoming.Viability.Certificate`. -/
theorem RelDissipative.sublevel_to_viability_certificate {X : Type u} {U : Type v} {Y : Type w}
    (C : RelDissipative X U Y) {Allowed : X → U → Prop} (R : ℝ) {guard : X → Prop}
    (hSupply : ∀ x u, Allowed x u → C.supplyRate u (C.out x u) ≤ 0)
    (hGuard : ∀ x, C.storage x ≤ R → guard x) :
    Becoming.Viability.Certificate (C.toProcess Allowed) guard (fun x => C.storage x ≤ R) :=
  ⟨hGuard, C.storage_nonincreasing_of_nonpos_supply R hSupply⟩

/-- Every state in a sound non-positive-supply sublevel lies in eternal `Becoming.Viability.Kernel`. -/
theorem RelDissipative.sublevel_certifies_kernel {X : Type u} {U : Type v} {Y : Type w}
    (C : RelDissipative X U Y) {Allowed : X → U → Prop} (R : ℝ) {guard : X → Prop}
    (hSupply : ∀ x u, Allowed x u → C.supplyRate u (C.out x u) ≤ 0)
    (hGuard : ∀ x, C.storage x ≤ R → guard x)
    {x : X} (hx : C.storage x ≤ R) :
    Becoming.Viability.Kernel (C.toProcess Allowed) guard x :=
  (C.sublevel_to_viability_certificate R hSupply hGuard).kernel hx

/-- Finite-horizon telescoping Willems dissipation inequality along any `Becoming.Run`. -/
theorem RelDissipative.run_dissipation_telescope {X : Type u} {U : Type v} {Y : Type w}
    (C : RelDissipative X U Y) {Allowed : X → U → Prop}
    (r : Becoming.Run (C.toProcess Allowed)) :
    ∀ n : Nat,
      C.storage (r.state n) - C.storage (r.state 0) ≤
        ∑ k ∈ Finset.range n, C.supplyRate (r.act k) (C.out (r.state k) (r.act k))
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have ih := C.run_dissipation_telescope r n
    have hstep := C.dissipative (r.state n) (r.act n) (r.state (n + 1)) (r.step n).2
    linarith

/-! ## 2. Arbitrary Finite Cyclic Network Interconnection -/

/-- A finite cyclic interconnection of `RelDissipative` components with arbitrary wiring constraint
`Allowed`, non-negative weights, and neutral weighted supply rate. -/
structure CyclicNetwork (ι : Type q) [Fintype ι] where
  X : ι → Type u
  U : ι → Type v
  Y : ι → Type w
  comp : ∀ i, RelDissipative (X i) (U i) (Y i)
  Allowed : (∀ i, X i) → (∀ i, U i) → Prop
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  neutral_supply : ∀ x u, Allowed x u →
    ∑ i : ι, weight i * (comp i).supplyRate (u i) ((comp i).out (x i) (u i)) ≤ 0

/-- Weighted aggregate storage function of a `CyclicNetwork`. -/
noncomputable def CyclicNetwork.totalStorage {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (x : ∀ i, N.X i) : ℝ :=
  ∑ i : ι, N.weight i * (N.comp i).storage (x i)

/-- A Willems network as a kernel network over an enumeration of the index type. -/
noncomputable def CyclicNetwork.toKernel {ι : Type q} [Fintype ι] (N : CyclicNetwork ι) :
    Becoming.Kernel.DissipativeOpen.Network ℝ realScale ι (∀ i, N.X i) (∀ i, N.U i) :=
  Becoming.Kernel.DissipativeOpen.Network.ofFamily Finset.univ.toList
    (fun i => (N.comp i).toKernel) (fun i => realWeight (N.weight i) (N.weight_nonneg i))

/-- Coupled transition process of a `CyclicNetwork` (arbitrary cyclic feedback wiring). -/
def CyclicNetwork.networkProcess {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) : Generative.Process (∀ i, N.X i) (∀ i, N.U i) :=
  ⟨fun x u x' => N.Allowed x u ∧ ∀ i, (N.comp i).step (x i) (u i) (x' i)⟩

/-- Componentwise dissipation sums to weighted aggregate dissipation before applying neutrality. -/
theorem CyclicNetwork.totalStorage_step_dissipative {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) {x x' : ∀ i, N.X i} {u : ∀ i, N.U i}
    (hComp : ∀ i, (N.comp i).step (x i) (u i) (x' i)) :
    N.totalStorage x' - N.totalStorage x ≤
      ∑ i : ι, N.weight i * (N.comp i).supplyRate (u i) ((N.comp i).out (x i) (u i)) := by
  have h := N.toKernel.pooled_le realScale_interchange (x := x) (x' := x') (u := u) hComp
  have h' : (∑ i : ι, N.weight i * (N.comp i).storage (x' i)) + (∑ i : ι, N.weight i * (0 : ℝ)) ≤
      (∑ i : ι, N.weight i * (N.comp i).storage (x i)) +
        ∑ i : ι, N.weight i * (N.comp i).supplyRate (u i) ((N.comp i).out (x i) (u i)) := by
    rw [← realScale_sum_univ, ← realScale_sum_univ, ← realScale_sum_univ, ← realScale_sum_univ]
    exact h
  have hz : (∑ i : ι, N.weight i * (0 : ℝ)) = 0 := by simp
  unfold CyclicNetwork.totalStorage
  linarith

/-- Compositional closure: a `CyclicNetwork` is itself a `RelDissipative` open system whose step
relation preserves `N.Allowed` (`N.Allowed x u ∧ ∀ i, (N.comp i).step (x i) (u i) (x' i)`), with
aggregate storage `totalStorage` and weighted aggregate supply rate, enabling sound hierarchical
multi-scale nesting. -/
noncomputable def CyclicNetwork.toRelDissipative {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) :
    RelDissipative (∀ i, N.X i) (∀ i, N.U i) (∀ i, N.Y i) where
  step := fun x u x' => N.Allowed x u ∧ ∀ i, (N.comp i).step (x i) (u i) (x' i)
  out := fun x u i => (N.comp i).out (x i) (u i)
  storage := N.totalStorage
  supplyRate := fun u y => ∑ i : ι, N.weight i * (N.comp i).supplyRate (u i) (y i)
  dissipative := fun _ _ _ hstep => N.totalStorage_step_dissipative hstep.2

/-- Every step of `N.toRelDissipative` enforces the network wiring predicate `N.Allowed`. -/
theorem CyclicNetwork.toRelDissipative_step_allowed {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) {x x' : ∀ i, N.X i} {u : ∀ i, N.U i}
    (hstep : N.toRelDissipative.step x u x') :
    N.Allowed x u :=
  hstep.1

/-- **Core Cyclic Network Dissipation Law:** along any allowed step of `N.networkProcess`,
`N.totalStorage` is non-increasing. -/
theorem CyclicNetwork.totalStorage_step_le {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) {x x' : ∀ i, N.X i} {u : ∀ i, N.U i}
    (hstep : N.networkProcess.step x u x') :
    N.totalStorage x' ≤ N.totalStorage x :=
  N.toRelDissipative.storage_step_le_of_nonpos_supply (Allowed := N.Allowed) N.neutral_supply
    ⟨hstep.1, hstep⟩

/-- Every `totalStorage` sublevel is a `Becoming.Invariant` of `N.networkProcess`. -/
theorem CyclicNetwork.sublevel_invariant {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) :
    Becoming.Invariant N.networkProcess (fun x => N.totalStorage x ≤ R) :=
  fun _ _ _ hstep hx => le_trans (N.totalStorage_step_le hstep) hx

/-- **Cyclic Network Viability Certificate:** any `totalStorage` sublevel inside `guard` is a
constructive `Becoming.Viability.Certificate` for `N.networkProcess`. -/
theorem CyclicNetwork.sublevel_to_viability_certificate {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) {guard : (∀ i, N.X i) → Prop}
    (hGuard : ∀ x, N.totalStorage x ≤ R → guard x) :
    Becoming.Viability.Certificate N.networkProcess guard (fun x => N.totalStorage x ≤ R) :=
  ⟨hGuard, N.sublevel_invariant R⟩

/-- **Cyclic Network Eternal Viability Kernel:** every joint configuration in a sound
`totalStorage` sublevel lies in eternal `Becoming.Viability.Kernel N.networkProcess guard`. -/
theorem CyclicNetwork.sublevel_certifies_kernel {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) {guard : (∀ i, N.X i) → Prop}
    (hGuard : ∀ x, N.totalStorage x ≤ R → guard x)
    {x : ∀ i, N.X i} (hx : N.totalStorage x ≤ R) :
    Becoming.Viability.Kernel N.networkProcess guard x :=
  (N.sublevel_to_viability_certificate R hGuard).kernel hx

/-- **Multi-Step Telescoping Storage Inequality:** along any finite `Generative.Trace` of
`N.networkProcess`, `N.totalStorage x' ≤ N.totalStorage x`. -/
theorem CyclicNetwork.totalStorage_trace_le {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) :
    ∀ {x x' : ∀ i, N.X i} {us : List (∀ i, N.U i)},
      Generative.Trace N.networkProcess x us x' → N.totalStorage x' ≤ N.totalStorage x
  | _, _, [], .nil _ => le_rfl
  | _, _, _ :: _, .cons hstep rest =>
    le_trans (N.totalStorage_trace_le rest) (N.totalStorage_step_le hstep)

/-- Finite-horizon telescoping dissipation bound along any explicit run of `N.networkProcess`. -/
theorem CyclicNetwork.run_dissipation_telescope {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (r : Becoming.Run N.networkProcess) :
    ∀ n : Nat,
      N.totalStorage (r.state n) - N.totalStorage (r.state 0) ≤
        ∑ k ∈ Finset.range n,
          ∑ i : ι, N.weight i * (N.comp i).supplyRate (r.act k i) ((N.comp i).out (r.state k i) (r.act k i)) :=
  N.toRelDissipative.run_dissipation_telescope
    (Allowed := fun _ _ => True) ⟨r.state, r.act, fun n => ⟨trivial, r.step n⟩⟩

/-- Along any explicit `Becoming.Run` of `N.networkProcess`, `totalStorage` never exceeds its
initial value. -/
theorem CyclicNetwork.run_totalStorage_le {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (r : Becoming.Run N.networkProcess) :
    ∀ n : Nat, N.totalStorage (r.state n) ≤ N.totalStorage (r.state 0)
  | 0 => le_rfl
  | n + 1 => le_trans (N.totalStorage_step_le (r.step n)) (N.run_totalStorage_le r n)

/-- Given an explicit `Becoming.Run N.networkProcess` starting in a sound `totalStorage` sublevel,
every state along the run remains within `guard` (keeping trajectory existence cleanly separated
from invariance). -/
theorem CyclicNetwork.run_stays_viable {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) (R : ℝ) {guard : (∀ i, N.X i) → Prop}
    (hGuard : ∀ x, N.totalStorage x ≤ R → guard x)
    (r : Becoming.Run N.networkProcess) (hStart : N.totalStorage (r.state 0) ≤ R) :
    ∀ n : Nat, guard (r.state n) :=
  (N.sublevel_certifies_kernel R hGuard hStart).run r

/-! ## 3. 2-Component Quadratic Small-Gain Theorem & Sharp Escape Counterexample -/

/-- Division-free, strictly positive small-gain Lyapunov weight `(1 + γ₁ ^ 2) / (1 + γ₂ ^ 2)`,
well-defined for all real gains including `γ₂ = 0`. -/
noncomputable def smallGainWeight₂ (γ₁ γ₂ : ℝ) : ℝ :=
  (1 + γ₁ ^ 2) / (1 + γ₂ ^ 2)

/-- `smallGainWeight₂ γ₁ γ₂` is strictly positive for all `γ₁, γ₂ : ℝ`. -/
theorem smallGainWeight₂_pos (γ₁ γ₂ : ℝ) : 0 < smallGainWeight₂ γ₁ γ₂ := by
  unfold smallGainWeight₂
  positivity

/-- `smallGainWeight₂ γ₁ γ₂` is non-negative for all `γ₁, γ₂ : ℝ`. -/
theorem smallGainWeight₂_nonneg (γ₁ γ₂ : ℝ) : 0 ≤ smallGainWeight₂ γ₁ γ₂ :=
  le_of_lt (smallGainWeight₂_pos γ₁ γ₂)

/-- Exact algebraic factorization of the weighted 2-component quadratic cross-feedback supply sum. -/
theorem quadratic_small_gain_supply_eq (γ₁ γ₂ y₁ y₂ : ℝ) :
    1 * (γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2) +
      smallGainWeight₂ γ₁ γ₂ * (γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2) =
    -((1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2)) * (y₁ ^ 2 + y₂ ^ 2) := by
  unfold smallGainWeight₂
  have hden : (1 + γ₂ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- **Algebraic Small-Gain Cancellation (`γ₁ * γ₂ ≤ 1`):** the weighted quadratic cross-feedback
supply sum is non-positive for all outputs `(y₁, y₂)`. -/
theorem quadratic_small_gain_supply_le_zero {γ₁ γ₂ y₁ y₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1) :
    1 * (γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2) +
      smallGainWeight₂ γ₁ γ₂ * (γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2) ≤ 0 := by
  rw [quadratic_small_gain_supply_eq]
  have hProdNonneg : 0 ≤ γ₁ * γ₂ := mul_nonneg hγ₁ hγ₂
  have hSq : (γ₁ * γ₂) ^ 2 ≤ 1 := by nlinarith
  have hMargin : 0 ≤ 1 - (γ₁ * γ₂) ^ 2 := sub_nonneg.mpr hSq
  have hDen : 0 < 1 + γ₂ ^ 2 := by positivity
  have hNorm : 0 ≤ y₁ ^ 2 + y₂ ^ 2 := by positivity
  have hCoeff : 0 ≤ (1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2) := div_nonneg hMargin (le_of_lt hDen)
  nlinarith

/-- **Strict Small-Gain Dissipation (`γ₁ * γ₂ < 1`):** away from `(0, 0)`, the weighted quadratic
cross-feedback supply sum is strictly negative. -/
theorem quadratic_small_gain_supply_lt_zero {γ₁ γ₂ y₁ y₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ < 1)
    (hNe : (y₁, y₂) ≠ (0, 0)) :
    1 * (γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2) +
      smallGainWeight₂ γ₁ γ₂ * (γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2) < 0 := by
  rw [quadratic_small_gain_supply_eq]
  have hProdNonneg : 0 ≤ γ₁ * γ₂ := mul_nonneg hγ₁ hγ₂
  have hSq : (γ₁ * γ₂) ^ 2 < 1 := by nlinarith
  have hMargin : 0 < 1 - (γ₁ * γ₂) ^ 2 := sub_pos.mpr hSq
  have hDen : 0 < 1 + γ₂ ^ 2 := by positivity
  have hNorm : 0 < y₁ ^ 2 + y₂ ^ 2 := by
    by_cases h1 : y₁ = 0
    · have h2 : y₂ ≠ 0 := by
        intro h2
        exact hNe (Prod.ext h1 h2)
      have h2pos : 0 < y₂ ^ 2 := sq_pos_of_ne_zero h2
      nlinarith
    · have h1pos : 0 < y₁ ^ 2 := sq_pos_of_ne_zero h1
      have h2nonneg : 0 ≤ y₂ ^ 2 := sq_nonneg y₂
      linarith
  have hCoeff : 0 < (1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2) := div_pos hMargin hDen
  nlinarith

/-- Cross-feedback wiring constraint `u₁ = C₂.out x₂ u₂ ∧ u₂ = C₁.out x₁ u₁`. -/
def crossFeedbackAllowed {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (x : X₁ × X₂) (u : ℝ × ℝ) : Prop :=
  u.1 = C₂.out x.2 u.2 ∧ u.2 = C₁.out x.1 u.1

/-- Closed-loop transition process for two components in cyclic cross-feedback. -/
def crossFeedbackProcess {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ) :
    Generative.Process (X₁ × X₂) (ℝ × ℝ) :=
  ⟨fun x u x' =>
    crossFeedbackAllowed C₁ C₂ x u ∧
    C₁.step x.1 u.1 x'.1 ∧ C₂.step x.2 u.2 x'.2⟩

/-- Weighted small-gain storage `V₁(x₁) + smallGainWeight₂ γ₁ γ₂ * V₂(x₂)` for a 2-component loop. -/
noncomputable abbrev smallGainStorage {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ) (x : X₁ × X₂) : ℝ :=
  C₁.storage x.1 + smallGainWeight₂ γ₁ γ₂ * C₂.storage x.2

/-- Dependent `Bool`-indexed encoding of a state pair `(x₁, x₂)` (`false ↦ x₁`, `true ↦ x₂`). -/
def pairToBool {X₁ X₂ : Type u} (x : X₁ × X₂) (b : Bool) : Bool.casesOn b X₁ X₂ :=
  Bool.casesOn b x.1 x.2

/-- `Bool`-indexed encoding of a homogeneous input pair `(u₁, u₂)`. -/
def pairToBoolFun {A : Type v} (u : A × A) (b : Bool) : A :=
  Bool.casesOn b u.1 u.2

/-- Instantiation of the 2-component quadratic small-gain feedback loop directly as a
`CyclicNetwork Bool`. -/
noncomputable def smallGainNetwork {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2) :
    CyclicNetwork Bool where
  X := fun b => Bool.casesOn b X₁ X₂
  U := fun _ => ℝ
  Y := fun _ => ℝ
  comp := fun b => Bool.casesOn b C₁ C₂
  Allowed := fun x u =>
    u false = C₂.out (x true) (u true) ∧ u true = C₁.out (x false) (u false)
  weight := fun b => if b then smallGainWeight₂ γ₁ γ₂ else 1
  weight_nonneg := fun b => by
    cases b
    · exact zero_le_one
    · exact smallGainWeight₂_nonneg γ₁ γ₂
  neutral_supply := fun x u hAllow => by
    rw [Fintype.sum_bool, add_comm]
    change 1 * C₁.supplyRate (u false) (C₁.out (x false) (u false)) +
        smallGainWeight₂ γ₁ γ₂ * C₂.supplyRate (u true) (C₂.out (x true) (u true)) ≤ 0
    set y₁ := C₁.out (x false) (u false)
    set y₂ := C₂.out (x true) (u true)
    have h1 : C₁.supplyRate (u false) y₁ ≤ γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2 := by
      calc C₁.supplyRate (u false) y₁
          ≤ γ₁ ^ 2 * (u false) ^ 2 - y₁ ^ 2 := hSup₁ (u false) y₁
        _ = γ₁ ^ 2 * y₂ ^ 2 - y₁ ^ 2 := by rw [hAllow.1]
    have h2 : C₂.supplyRate (u true) y₂ ≤ γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2 := by
      calc C₂.supplyRate (u true) y₂
          ≤ γ₂ ^ 2 * (u true) ^ 2 - y₂ ^ 2 := hSup₂ (u true) y₂
        _ = γ₂ ^ 2 * y₁ ^ 2 - y₂ ^ 2 := by rw [hAllow.2]
    have hw := smallGainWeight₂_nonneg γ₁ γ₂
    have hmul2 := mul_le_mul_of_nonneg_left h2 hw
    have hcancel := quadratic_small_gain_supply_le_zero (y₁ := y₁) (y₂ := y₂) hγ₁ hγ₂ hProd
    linarith

/-- Aggregate storage of `smallGainNetwork` equals `smallGainStorage` on the projected pair. -/
theorem smallGainNetwork_totalStorage_eq {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    (z : ∀ b : Bool, (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).X b) :
    (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).totalStorage z =
      smallGainStorage C₁ C₂ γ₁ γ₂ (z false, z true) := by
  unfold CyclicNetwork.totalStorage
  rw [Fintype.sum_bool, add_comm]
  change 1 * C₁.storage (z false) + smallGainWeight₂ γ₁ γ₂ * C₂.storage (z true) =
    C₁.storage (z false) + smallGainWeight₂ γ₁ γ₂ * C₂.storage (z true)
  ring

/-- Reachability along `crossFeedbackProcess` lifts directly to `smallGainNetwork.networkProcess`. -/
theorem crossFeedback_reach_to_smallGainNetwork {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {x x' : X₁ × X₂} (hReach : Becoming.Reach (crossFeedbackProcess C₁ C₂) x x') :
    Becoming.Reach (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).networkProcess
      (pairToBool x) (pairToBool x') := by
  rcases hReach with ⟨us, htr⟩
  induction htr with
  | nil s => exact Becoming.Reach.refl _ (pairToBool s)
  | @cons _ _ _ u _ hstep _ ih =>
    refine Becoming.Reach.trans (Becoming.Reach.of_step (a := pairToBoolFun u) ?_) ih
    exact ⟨hstep.1, fun b => by cases b; exact hstep.2.1; exact hstep.2.2⟩

/-- Direct specialization of `CyclicNetwork.sublevel_certifies_kernel` to `smallGainNetwork`. -/
theorem smallGainNetwork_certifies_kernel {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ R : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {guard : (∀ b : Bool, (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).X b) → Prop}
    (hGuard : ∀ x, (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).totalStorage x ≤ R → guard x)
    {x : ∀ b : Bool, (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).X b}
    (hx : (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).totalStorage x ≤ R) :
    Becoming.Viability.Kernel
      (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).networkProcess guard x :=
  (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).sublevel_certifies_kernel R hGuard hx

/-- Single-step monotonicity of `smallGainStorage` projected directly from
`CyclicNetwork.totalStorage_step_le` on `smallGainNetwork`. -/
theorem quadratic_small_gain_step_le {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {x x' : X₁ × X₂} {u : ℝ × ℝ}
    (hstep : (crossFeedbackProcess C₁ C₂).step x u x') :
    smallGainStorage C₁ C₂ γ₁ γ₂ x' ≤ smallGainStorage C₁ C₂ γ₁ γ₂ x := by
  have h1 := smallGainNetwork_totalStorage_eq C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ (pairToBool x')
  have h2 := smallGainNetwork_totalStorage_eq C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ (pairToBool x)
  have hle := (smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂).totalStorage_step_le
    (x := pairToBool x) (x' := pairToBool x') (u := pairToBoolFun u)
    ⟨hstep.1, fun b => by cases b; exact hstep.2.1; exact hstep.2.2⟩
  exact h1 ▸ h2 ▸ hle

/-- **2-Component Quadratic Small-Gain Viability Certificate:**
under `0 ≤ γ₁`, `0 ≤ γ₂`, `γ₁ * γ₂ ≤ 1`, `{x | V₁(x₁) + smallGainWeight₂ γ₁ γ₂ * V₂(x₂) ≤ R}`
constructively forms a `Becoming.Viability.Certificate` for `crossFeedbackProcess C₁ C₂`. -/
theorem quadratic_small_gain_certificate {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ R : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {guard : X₁ × X₂ → Prop}
    (hGuard : ∀ x, smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R → guard x) :
    Becoming.Viability.Certificate (crossFeedbackProcess C₁ C₂) guard
      (fun x => smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R) :=
  ⟨hGuard, fun _ _ _ hstep hx =>
    le_trans (quadratic_small_gain_step_le C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ hstep) hx⟩

/-- **2-Component Quadratic Small-Gain Eternal Viability Kernel:**
derived directly as a projection of `smallGainNetwork_certifies_kernel` (`CyclicNetwork Bool`). -/
theorem quadratic_small_gain_certifies_kernel {X₁ X₂ : Type u}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ)
    (γ₁ γ₂ R : ℝ)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    (hSup₁ : ∀ u y, C₁.supplyRate u y ≤ γ₁ ^ 2 * u ^ 2 - y ^ 2)
    (hSup₂ : ∀ u y, C₂.supplyRate u y ≤ γ₂ ^ 2 * u ^ 2 - y ^ 2)
    {guard : X₁ × X₂ → Prop}
    (hGuard : ∀ x, smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R → guard x)
    {x : X₁ × X₂} (hx : smallGainStorage C₁ C₂ γ₁ γ₂ x ≤ R) :
    Becoming.Viability.Kernel (crossFeedbackProcess C₁ C₂) guard x := fun x' hReach =>
  smallGainNetwork_certifies_kernel C₁ C₂ γ₁ γ₂ R hγ₁ hγ₂ hProd hSup₁ hSup₂
    (guard := fun z => guard (z false, z true))
    (fun z hz => hGuard (z false, z true)
      (smallGainNetwork_totalStorage_eq C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ z ▸ hz))
    ((smallGainNetwork_totalStorage_eq C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ (pairToBool x)).symm ▸ hx)
    (pairToBool x')
    (crossFeedback_reach_to_smallGainNetwork C₁ C₂ γ₁ γ₂ hγ₁ hγ₂ hProd hSup₁ hSup₂ hReach)

/-! ### Parametric Linear Gain Loop Family (`gainComp`, `gainLoopRun`) -/

/-- Parametric dissipative linear component with exact `L₂`-gain `γ`, storage `x ^ 2`, and
supply rate `γ ^ 2 * u ^ 2 - y ^ 2`. -/
noncomputable def gainComp (γ : ℝ) : RelDissipative ℝ ℝ ℝ :=
  RelDissipative.ofDet
    (fun _ u => γ * u)
    (fun x _ => x)
    (fun x => x ^ 2)
    (fun u y => γ ^ 2 * u ^ 2 - y ^ 2)
    (fun x u => by ring_nf; exact le_rfl)

/-- One closed-loop step `(x₁, x₂) ↦ (γ₁ * x₂, γ₂ * x₁)` of the parametric linear gain loop. -/
noncomputable def gainLoopStep (γ₁ γ₂ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (γ₁ * x.2, γ₂ * x.1)

/-- Closed-loop state sequence of the parametric linear gain loop via `Becoming.Viability.iterMap`. -/
noncomputable def gainLoopState (γ₁ γ₂ : ℝ) (x₀ : ℝ × ℝ) (n : Nat) : ℝ × ℝ :=
  Becoming.Viability.iterMap (gainLoopStep γ₁ γ₂) n x₀

/-- Explicit infinite `Becoming.Run` of `crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)`
from any initial state `x₀`. -/
noncomputable def gainLoopRun (γ₁ γ₂ : ℝ) (x₀ : ℝ × ℝ) :
    Becoming.Run (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)) where
  state := gainLoopState γ₁ γ₂ x₀
  act := fun n => ((gainLoopState γ₁ γ₂ x₀ n).2, (gainLoopState γ₁ γ₂ x₀ n).1)
  step := fun n =>
    ⟨⟨rfl, rfl⟩,
     by
       change (Becoming.Viability.iterMap (gainLoopStep γ₁ γ₂) (n + 1) x₀).1 =
         γ₁ * (Becoming.Viability.iterMap (gainLoopStep γ₁ γ₂) n x₀).2
       rw [Becoming.Viability.iterMap_succ_apply]
       rfl,
     by
       change (Becoming.Viability.iterMap (gainLoopStep γ₁ γ₂) (n + 1) x₀).2 =
         γ₂ * (Becoming.Viability.iterMap (gainLoopStep γ₁ γ₂) n x₀).1
       rw [Becoming.Viability.iterMap_succ_apply]
       rfl⟩

/-- Exact even-step closed form: every 2 steps, `(x₁, x₂)` scales by `γ₁ * γ₂`. -/
theorem gainLoopState_two_mul (γ₁ γ₂ : ℝ) (x₀ : ℝ × ℝ) :
    ∀ k : Nat, gainLoopState γ₁ γ₂ x₀ (2 * k) = ((γ₁ * γ₂) ^ k * x₀.1, (γ₁ * γ₂) ^ k * x₀.2)
  | 0 => by simp [gainLoopState, Becoming.Viability.iterMap, Becoming.Kernel.Enriched.iterMap]
  | k + 1 => by
    have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hidx, gainLoopState, Becoming.Viability.iterMap_succ_apply,
      Becoming.Viability.iterMap_succ_apply]
    change gainLoopStep γ₁ γ₂ (gainLoopStep γ₁ γ₂ (gainLoopState γ₁ γ₂ x₀ (2 * k))) = _
    rw [gainLoopState_two_mul γ₁ γ₂ x₀ k]
    simp only [gainLoopStep, pow_succ]
    ext <;> ring

/-- Elementary Bernoulli lower bound `1 + k * δ ≤ (1 + δ) ^ k` for `0 ≤ δ`. -/
theorem one_add_mul_le_pow_real {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ k : Nat, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := one_add_mul_le_pow_real hδ k
    have hmul : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (k : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ)
    push_cast
    rw [pow_succ]
    linarith

/-- **Parametric Sharp Threshold (`small_gain_gt_one_escapes_parametric`):**
for ANY `γ₁ > 0, γ₂ > 0` with `1 < γ₁ * γ₂`, ANY nonzero initial state `x₀ ≠ (0, 0)`,
ANY positive weights `w₁ > 0, w₂ > 0`, and ANY finite sublevel `R : ℝ`, there exists `k : Nat`
such that the `2 * k`-th state along `gainLoopRun γ₁ γ₂ x₀` is reachable and strictly exceeds `R`,
refuting `Becoming.Viability.Kernel` for every finite positive-weighted sublevel. -/
theorem small_gain_gt_one_escapes_parametric
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hProd : 1 < γ₁ * γ₂)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0))
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (R : ℝ) :
    (∃ k : Nat,
      Becoming.Reach (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)) x₀
        ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)) ∧
      R < w₁ * (gainComp γ₁).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).1 +
          w₂ * (gainComp γ₂).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).2) ∧
    ¬ Becoming.Viability.Kernel (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂))
        (fun x => w₁ * (gainComp γ₁).storage x.1 + w₂ * (gainComp γ₂).storage x.2 ≤ R) x₀ := by
  have hE₀ : 0 < w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2 := by
    by_cases h1 : x₀.1 = 0
    · have h2 : x₀.2 ≠ 0 := fun h2 => hx₀ (Prod.ext h1 h2)
      have h2pos : 0 < x₀.2 ^ 2 := sq_pos_of_ne_zero h2
      have h1nonneg : 0 ≤ w₁ * x₀.1 ^ 2 := mul_nonneg (le_of_lt hw₁) (sq_nonneg x₀.1)
      nlinarith
    · have h1pos : 0 < x₀.1 ^ 2 := sq_pos_of_ne_zero h1
      have h2nonneg : 0 ≤ w₂ * x₀.2 ^ 2 := mul_nonneg (le_of_lt hw₂) (sq_nonneg x₀.2)
      nlinarith
  have hSq : 1 < (γ₁ * γ₂) ^ 2 := calc
    (1 : ℝ) < γ₁ * γ₂ := hProd
    _ = 1 * (γ₁ * γ₂) := (one_mul _).symm
    _ < (γ₁ * γ₂) * (γ₁ * γ₂) := mul_lt_mul_of_pos_right hProd (mul_pos hγ₁ hγ₂)
    _ = (γ₁ * γ₂) ^ 2 := (sq _).symm
  set δ : ℝ := (γ₁ * γ₂) ^ 2 - 1
  have hδ : 0 < δ := sub_pos.mpr hSq
  obtain ⟨k, hk⟩ := exists_nat_gt ((R / (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2)) / δ)
  have hBern : 1 + (k : ℝ) * δ ≤ ((γ₁ * γ₂) ^ 2) ^ k := by
    have h := one_add_mul_le_pow_real (le_of_lt hδ) k
    have h1 : 1 + δ = (γ₁ * γ₂) ^ 2 := by ring
    rwa [h1] at h
  have hLtPow : R / (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2) < ((γ₁ * γ₂) ^ 2) ^ k := by
    have hk' := (div_lt_iff₀ hδ).mp hk
    linarith
  have hRlt : R < ((γ₁ * γ₂) ^ 2) ^ k * (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2) :=
    (div_lt_iff₀ hE₀).mp hLtPow
  have hVal : w₁ * (gainComp γ₁).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).1 +
      w₂ * (gainComp γ₂).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).2 =
      ((γ₁ * γ₂) ^ 2) ^ k * (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2) := by
    change w₁ * ((gainLoopState γ₁ γ₂ x₀ (2 * k)).1) ^ 2 +
        w₂ * ((gainLoopState γ₁ γ₂ x₀ (2 * k)).2) ^ 2 = _
    rw [gainLoopState_two_mul γ₁ γ₂ x₀ k]
    have hpow : ((γ₁ * γ₂) ^ k) ^ 2 = ((γ₁ * γ₂) ^ 2) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
    calc w₁ * ((γ₁ * γ₂) ^ k * x₀.1) ^ 2 + w₂ * ((γ₁ * γ₂) ^ k * x₀.2) ^ 2
        = ((γ₁ * γ₂) ^ k) ^ 2 * (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2) := by ring
      _ = ((γ₁ * γ₂) ^ 2) ^ k * (w₁ * x₀.1 ^ 2 + w₂ * x₀.2 ^ 2) := by rw [hpow]
  have hReach : Becoming.Reach (crossFeedbackProcess (gainComp γ₁) (gainComp γ₂)) x₀
      ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)) :=
    Nat.zero_add (2 * k) ▸ (gainLoopRun γ₁ γ₂ x₀).reach 0 (2 * k)
  have hGt : R < w₁ * (gainComp γ₁).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).1 +
      w₂ * (gainComp γ₂).storage ((gainLoopRun γ₁ γ₂ x₀).state (2 * k)).2 := by
    linarith
  exact ⟨⟨k, hReach, hGt⟩, fun hKern => by linarith [hKern _ hReach]⟩

/-! ### Non-Vacuous Stable Witness (`γ₁ = 1/2, γ₂ = 1`) & Concrete `(2, 1)` Collapse Witness -/

/-- Concrete dissipative linear component with exact `L₂`-gain `γ₁ = 1/2`. -/
noncomputable abbrev stableComp₁ : RelDissipative ℝ ℝ ℝ :=
  gainComp (1 / 2)

/-- Concrete dissipative unit-delay component with exact `L₂`-gain `γ₂ = 1`. -/
noncomputable abbrev stableComp₂ : RelDissipative ℝ ℝ ℝ :=
  gainComp 1

/-- Explicit infinite `Becoming.Run` witnessing well-posedness of the `γ₁ = 1/2, γ₂ = 1` loop. -/
noncomputable abbrev stableFeedbackRun (x₀ : ℝ × ℝ) :
    Becoming.Run (crossFeedbackProcess stableComp₁ stableComp₂) :=
  gainLoopRun (1 / 2) 1 x₀

/-- Non-vacuous witness: the `γ₁ = 1/2, γ₂ = 1` cross-feedback loop admits an explicit infinite
run from every initial state `x₀`, stays inside its initial `smallGainStorage` sublevel eternally,
and lies in `Becoming.Viability.Kernel`. -/
theorem quadratic_small_gain_nonvacuous_witness (x₀ : ℝ × ℝ) (R : ℝ)
    (hx₀ : smallGainStorage stableComp₁ stableComp₂ (1 / 2) 1 x₀ ≤ R) :
    Becoming.Viability.Kernel (crossFeedbackProcess stableComp₁ stableComp₂)
      (fun x => smallGainStorage stableComp₁ stableComp₂ (1 / 2) 1 x ≤ R) x₀ ∧
    ∀ n : Nat,
      smallGainStorage stableComp₁ stableComp₂ (1 / 2) 1 ((stableFeedbackRun x₀).state n) ≤ R := by
  have hk : Becoming.Viability.Kernel (crossFeedbackProcess stableComp₁ stableComp₂)
      (fun x => smallGainStorage stableComp₁ stableComp₂ (1 / 2) 1 x ≤ R) x₀ :=
    quadratic_small_gain_certifies_kernel stableComp₁ stableComp₂ (1 / 2) 1 R
      (by norm_num) (by norm_num) (by norm_num)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ h => h) hx₀
  exact ⟨hk, fun n => hk.run (stableFeedbackRun x₀) n⟩

/-- Concrete dissipative linear component with exact `L₂`-gain `γ₁ = 2`. -/
noncomputable abbrev escapeComp₁ : RelDissipative ℝ ℝ ℝ :=
  gainComp 2

/-- Concrete dissipative unit-delay component with exact `L₂`-gain `γ₂ = 1`. -/
noncomputable abbrev escapeComp₂ : RelDissipative ℝ ℝ ℝ :=
  gainComp 1

/-- Explicit infinite `Becoming.Run` of the `γ₁ = 2, γ₂ = 1` cross-feedback loop from any `x₀`. -/
noncomputable abbrev escapeRun (x₀ : ℝ × ℝ) :
    Becoming.Run (crossFeedbackProcess escapeComp₁ escapeComp₂) :=
  gainLoopRun 2 1 x₀

/-- Concrete `(2, 1)` specialization of `small_gain_gt_one_escapes_parametric` for arbitrary
positive weights `w₁ > 0, w₂ > 0`. -/
theorem small_gain_gt_one_escapes_any_positive_weights
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0))
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (R : ℝ) :
    (∃ (n : Nat) (x' : ℝ × ℝ),
      Becoming.Reach (crossFeedbackProcess escapeComp₁ escapeComp₂) x₀ x' ∧
      x' = (escapeRun x₀).state n ∧
      R < w₁ * escapeComp₁.storage x'.1 + w₂ * escapeComp₂.storage x'.2) ∧
    ¬ Becoming.Viability.Kernel (crossFeedbackProcess escapeComp₁ escapeComp₂)
        (fun x => w₁ * escapeComp₁.storage x.1 + w₂ * escapeComp₂.storage x.2 ≤ R) x₀ := by
  obtain ⟨⟨k, hReach, hGt⟩, hNotKern⟩ :=
    small_gain_gt_one_escapes_parametric (γ₁ := 2) (γ₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) hx₀ hw₁ hw₂ R
  exact ⟨⟨2 * k, (escapeRun x₀).state (2 * k), hReach, rfl, hGt⟩, hNotKern⟩

/-- **Sharp Collapse Counterexample (`small_gain_gt_one_escapes`):**
in the `γ₁ = 2, γ₂ = 1` (`γ₁ * γ₂ = 2 > 1`) linear cross-feedback loop, every nonzero initial state
escapes every finite `smallGainStorage` sublevel `R` in finitely many steps and does not lie in
`Becoming.Viability.Kernel`. -/
theorem small_gain_gt_one_escapes {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) (R : ℝ) :
    (∃ (n : Nat) (x' : ℝ × ℝ),
      Becoming.Reach (crossFeedbackProcess escapeComp₁ escapeComp₂) x₀ x' ∧
      x' = (escapeRun x₀).state n ∧
      R < smallGainStorage escapeComp₁ escapeComp₂ 2 1 x') ∧
    ¬ Becoming.Viability.Kernel (crossFeedbackProcess escapeComp₁ escapeComp₂)
        (fun x => smallGainStorage escapeComp₁ escapeComp₂ 2 1 x ≤ R) x₀ := by
  have h := small_gain_gt_one_escapes_any_positive_weights hx₀
    zero_lt_one (smallGainWeight₂_pos 2 1) R
  simpa [smallGainStorage] using h

/-! ## 4. Discrete `Nat` Reserve-Headroom Bridge -/

/-- Discrete `Nat`-valued reserve component with step `res' = res + renewal - draw` (requiring
`draw ≤ res + renewal`), storage `V(res) := -(res : ℝ)`, and supply rate
`w(draw, renewal) := (draw : ℝ) - (renewal : ℝ)`. -/
noncomputable def reserveComponent : RelDissipative Nat (Nat × Nat) Nat where
  step := fun res u res' => u.1 ≤ res + u.2 ∧ res' = res + u.2 - u.1
  out := fun res _ => res
  storage := fun res => -(res : ℝ)
  supplyRate := fun u _ => (u.1 : ℝ) - (u.2 : ℝ)
  dissipative := fun res u res' ⟨hLe, hEq⟩ => by
    have hNat : res' + u.1 = res + u.2 := by
      rw [hEq]
      exact Nat.sub_add_cancel hLe
    have hReal : (res' : ℝ) + (u.1 : ℝ) = (res : ℝ) + (u.2 : ℝ) := by
      exact_mod_cast hNat
    linarith

/-- Sublevel equivalence: `reserveComponent.storage res ≤ -(floor : ℝ)` is literally
`floor ≤ res`. -/
theorem reserve_sublevel_iff_floor (res floor : Nat) :
    reserveComponent.storage res ≤ -(floor : ℝ) ↔ floor ≤ res := by
  change -(res : ℝ) ≤ -(floor : ℝ) ↔ floor ≤ res
  rw [neg_le_neg_iff]
  exact Nat.cast_le

/-- **Discrete `Nat` Reserve-Headroom Bridge (`reserve_headroom_is_willems`):**
every non-underflowing reserve transition `res' = res + renewal - draw` (`draw ≤ res + renewal`)
obeys the exact Willems dissipation inequality with `V(res) = -(res : ℝ)` and
`w(draw, renewal) = (draw : ℝ) - (renewal : ℝ)`, and its sublevel `V(res) ≤ -(floor : ℝ)` is
equivalent to the discrete headroom guard `floor ≤ res`. -/
theorem reserve_headroom_is_willems (res res' draw renewal floor : Nat)
    (hLe : draw ≤ res + renewal) (hStep : res' = res + renewal - draw) :
    reserveComponent.step res (draw, renewal) res' ∧
    reserveComponent.storage res' - reserveComponent.storage res ≤
      reserveComponent.supplyRate (draw, renewal) (reserveComponent.out res (draw, renewal)) ∧
    (reserveComponent.storage res ≤ -(floor : ℝ) ↔ floor ≤ res) :=
  ⟨⟨hLe, hStep⟩,
   reserveComponent.dissipative res (draw, renewal) res' ⟨hLe, hStep⟩,
   reserve_sublevel_iff_floor res floor⟩

/-- Whenever allowed reserve transitions keep `draw ≤ renewal`, `{res | floor ≤ res}` is a
`Becoming.Viability.Certificate` and certifies eternal `Becoming.Viability.Kernel` via
`reserveComponent`. -/
theorem reserve_headroom_certifies_kernel {Allowed : Nat → Nat × Nat → Prop}
    (hNonOverdraw : ∀ res u, Allowed res u → u.1 ≤ u.2)
    (floor : Nat) {res : Nat} (hFloor : floor ≤ res) :
    Becoming.Viability.Certificate (reserveComponent.toProcess Allowed)
      (fun r => floor ≤ r) (fun r => reserveComponent.storage r ≤ -(floor : ℝ)) ∧
    Becoming.Viability.Kernel (reserveComponent.toProcess Allowed)
      (fun r => floor ≤ r) res := by
  have hSupply : ∀ r u, Allowed r u →
      reserveComponent.supplyRate u (reserveComponent.out r u) ≤ 0 := fun r u hA => by
    change (u.1 : ℝ) - (u.2 : ℝ) ≤ 0
    have hCast : (u.1 : ℝ) ≤ (u.2 : ℝ) := Nat.cast_le.mpr (hNonOverdraw r u hA)
    linarith
  have hGuard : ∀ r, reserveComponent.storage r ≤ -(floor : ℝ) → floor ≤ r := fun r h =>
    (reserve_sublevel_iff_floor r floor).mp h
  exact ⟨reserveComponent.sublevel_to_viability_certificate (-(floor : ℝ)) hSupply hGuard,
    reserveComponent.sublevel_certifies_kernel (-(floor : ℝ)) hSupply hGuard
      ((reserve_sublevel_iff_floor res floor).mpr hFloor)⟩

/-! ## 5. General `n`-Node M-Matrix Small-Gain Theorem & Linear Exponential Convergence -/

/-- **General `n`-Node M-Matrix Small-Gain Supply Bound (`nNode_mMatrix_supply_le`):**
Given any finite index set `[Fintype ι]`, nonnegative energy readouts `φ i ≥ 0`, nonnegative
weights `v i ≥ 0`, and a nonnegative coupling gain matrix `G : ι → ι → ℝ` obeying the column-wise
M-matrix / Perron–Frobenius contraction margin `∀ j, ∑ i, v i * G i j ≤ (1 - δ) * v j`, the
weighted aggregate dissipation supply satisfies
`∑ i, v i * ((∑ j, G i j * φ j) - φ i) ≤ -δ * ∑ j, v j * φ j`. -/
theorem nNode_mMatrix_supply_le {ι : Type q} [Fintype ι]
    (G : ι → ι → ℝ) (v φ : ι → ℝ) (δ : ℝ)
    (hφ : ∀ j, 0 ≤ φ j)
    (hCol : ∀ j, ∑ i : ι, v i * G i j ≤ (1 - δ) * v j) :
    ∑ i : ι, v i * ((∑ j : ι, G i j * φ j) - φ i) ≤ -δ * ∑ j : ι, v j * φ j := by
  have hReorg :
      ∑ i : ι, v i * ((∑ j : ι, G i j * φ j) - φ i) =
        ∑ j : ι, ((∑ i : ι, v i * G i j) - v j) * φ j := by
    calc ∑ i : ι, v i * ((∑ j : ι, G i j * φ j) - φ i)
        = (∑ i : ι, v i * ∑ j : ι, G i j * φ j) - ∑ i : ι, v i * φ i := by
          simp only [mul_sub, Finset.sum_sub_distrib]
      _ = (∑ i : ι, ∑ j : ι, (v i * G i j) * φ j) - ∑ j : ι, v j * φ j := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : ι, ∑ i : ι, (v i * G i j) * φ j) - ∑ j : ι, v j * φ j := by
          rw [Finset.sum_comm]
      _ = (∑ j : ι, (∑ i : ι, v i * G i j) * φ j) - ∑ j : ι, v j * φ j := by
          congr 1
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j : ι, ((∑ i : ι, v i * G i j) - v j) * φ j := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
  rw [hReorg, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hDiff : (∑ i : ι, v i * G i j) - v j ≤ -δ * v j := by
    have hc := hCol j
    linarith
  have hMul := mul_le_mul_of_nonneg_right hDiff (hφ j)
  linarith

/-- **General `n`-Node M-Matrix Small-Gain Cyclic Network (`nNodeSmallGainNetwork`):**
Constructs a `CyclicNetwork ι` directly from any finite family of `RelDissipative` components
coupled through a gain matrix `G : ι → ι → ℝ` and Lyapunov weight vector `v : ι → ℝ` satisfying
`vᵀ (I - G) ≥ 0` (`∀ j, ∑ i, v i * G i j ≤ v j`), generalizing the 2-node `Bool` small-gain
theorem to arbitrary finite cyclic networks without upward imports. -/
noncomputable def nNodeSmallGainNetwork {ι : Type q} [Fintype ι]
    {X : ι → Type u} {U : ι → Type v} {Y : ι → Type w}
    (comp : ∀ i, RelDissipative (X i) (U i) (Y i))
    (Allowed : (∀ i, X i) → (∀ i, U i) → Prop)
    (φ : ∀ i, Y i → ℝ) (hφ : ∀ i y, 0 ≤ φ i y)
    (G : ι → ι → ℝ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hCol : ∀ j, ∑ i : ι, v i * G i j ≤ v j)
    (hSup : ∀ x u, Allowed x u → ∀ i,
      (comp i).supplyRate (u i) ((comp i).out (x i) (u i)) ≤
        (∑ j : ι, G i j * φ j ((comp j).out (x j) (u j))) -
          φ i ((comp i).out (x i) (u i))) :
    CyclicNetwork ι where
  X := X
  U := U
  Y := Y
  comp := comp
  Allowed := Allowed
  weight := v
  weight_nonneg := hv
  neutral_supply := fun x u hAllow => by
    have hBound :
        ∑ i : ι, v i * (comp i).supplyRate (u i) ((comp i).out (x i) (u i)) ≤
          ∑ i : ι, v i * ((∑ j : ι, G i j * φ j ((comp j).out (x j) (u j))) -
            φ i ((comp i).out (x i) (u i))) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hSup x u hAllow i) (hv i)
    have hZero := nNode_mMatrix_supply_le G v (fun j => φ j ((comp j).out (x j) (u j))) 0
      (fun j => hφ j _)
      (fun j => by simpa using hCol j)
    simpa using le_trans hBound hZero

/-- **General `n`-Node M-Matrix Small-Gain Eternal Viability Kernel
(`nNode_small_gain_certifies_kernel`):**
Under the M-matrix small-gain condition `∀ j, ∑ i, v i * G i j ≤ v j` (`v ≥ 0`), any sound
weighted storage sublevel `∑ i, v i * Vᵢ(xᵢ) ≤ R` certifies eternal `Becoming.Viability.Kernel`
for the coupled `n`-node cyclic network. -/
theorem nNode_small_gain_certifies_kernel {ι : Type q} [Fintype ι]
    {X : ι → Type u} {U : ι → Type v} {Y : ι → Type w}
    (comp : ∀ i, RelDissipative (X i) (U i) (Y i))
    (Allowed : (∀ i, X i) → (∀ i, U i) → Prop)
    (φ : ∀ i, Y i → ℝ) (hφ : ∀ i y, 0 ≤ φ i y)
    (G : ι → ι → ℝ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hCol : ∀ j, ∑ i : ι, v i * G i j ≤ v j)
    (hSup : ∀ x u, Allowed x u → ∀ i,
      (comp i).supplyRate (u i) ((comp i).out (x i) (u i)) ≤
        (∑ j : ι, G i j * φ j ((comp j).out (x j) (u j))) -
          φ i ((comp i).out (x i) (u i)))
    (R : ℝ) {guard : (∀ i, X i) → Prop}
    (hGuard : ∀ x, (∑ i : ι, v i * (comp i).storage (x i)) ≤ R → guard x)
    {x : ∀ i, X i} (hx : (∑ i : ι, v i * (comp i).storage (x i)) ≤ R) :
    Becoming.Viability.Kernel
      (nNodeSmallGainNetwork comp Allowed φ hφ G v hv hCol hSup).networkProcess guard x :=
  (nNodeSmallGainNetwork comp Allowed φ hφ G v hv hCol hSup).sublevel_certifies_kernel R hGuard hx

/-- **Linear Dissipative Exponential Convergence (`RelDissipative.storage_exp_decay_run`):**
Whenever every allowed step of a `RelDissipative` component has linear dissipation
`supplyRate u (out x u) ≤ -γ * storage x` with `0 ≤ γ ≤ 1`, storage decays exponentially along
every `Becoming.Run`: `storage (r.state n) ≤ (1 - γ) ^ n * storage (r.state 0)`. -/
theorem RelDissipative.storage_exp_decay_run {X : Type u} {U : Type v} {Y : Type w}
    (C : RelDissipative X U Y) {Allowed : X → U → Prop} {γ : ℝ}
    (hγ1 : γ ≤ 1)
    (hDecay : ∀ x u, Allowed x u → C.supplyRate u (C.out x u) ≤ -γ * C.storage x)
    (r : Becoming.Run (C.toProcess Allowed)) :
    ∀ n : Nat, C.storage (r.state n) ≤ (1 - γ) ^ n * C.storage (r.state 0)
  | 0 => by simp
  | n + 1 => by
    have ih := C.storage_exp_decay_run hγ1 hDecay r n
    have hstep := C.dissipative (r.state n) (r.act n) (r.state (n + 1)) (r.step n).2
    have hdec := hDecay (r.state n) (r.act n) (r.step n).1
    have h1 : C.storage (r.state (n + 1)) ≤ (1 - γ) * C.storage (r.state n) := by linarith
    have hnn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
    calc C.storage (r.state (n + 1))
        ≤ (1 - γ) * C.storage (r.state n) := h1
      _ ≤ (1 - γ) * ((1 - γ) ^ n * C.storage (r.state 0)) :=
          mul_le_mul_of_nonneg_left ih hnn
      _ = (1 - γ) ^ (n + 1) * C.storage (r.state 0) := by
          rw [pow_succ']
          ring

/-- **Exponential Convergence for `n`-Node Cyclic Networks (`CyclicNetwork.totalStorage_exp_decay_run`):**
When an `n`-node `CyclicNetwork` has strict linear dissipation margin
`∑ i, weight i * supplyRateᵢ ≤ -γ * totalStorage` (`γ ≤ 1`), aggregate storage decays at rate
`(1 - γ) ^ n` along every network run. -/
theorem CyclicNetwork.totalStorage_exp_decay_run {ι : Type q} [Fintype ι]
    (N : CyclicNetwork ι) {γ : ℝ} (hγ1 : γ ≤ 1)
    (hDecay : ∀ x u, N.Allowed x u →
      ∑ i : ι, N.weight i * (N.comp i).supplyRate (u i) ((N.comp i).out (x i) (u i)) ≤
        -γ * N.totalStorage x)
    (r : Becoming.Run N.networkProcess) (n : Nat) :
    N.totalStorage (r.state n) ≤ (1 - γ) ^ n * N.totalStorage (r.state 0) :=
  N.toRelDissipative.storage_exp_decay_run (Allowed := N.Allowed) hγ1 hDecay
    ⟨r.state, r.act, fun k => ⟨(r.step k).1, r.step k⟩⟩ n

end OperationalSpace.Willems
