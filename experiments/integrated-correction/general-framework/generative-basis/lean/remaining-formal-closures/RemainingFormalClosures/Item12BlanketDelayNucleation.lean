import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# RemainingFormalClosures.Item12BlanketDelayNucleation (`Row RFC2`)

Strictly `0`-axiom (`[]`), `Init`-only (`mathlib: false`) `L1` closure addressing the three genuine
non-normative dynamical open fronts of `08-METHOD.md` Item 12 (`07-SIGNIFICANCE.md §4.7` Crux):

1. **Part 1 — Coordinate-Free Endogenous Operational Blanket Emergence:**
   - Over an unlabeled directed `RawCouplingGraph V` (zero pre-assigned internal, blanket, or
     external labels), any persisting viable core `core : V → Prop` induces an endogenous
     `OperationalBlanket G core` (1-hop coupling frontier) and `ExternalRegion G core`.
   - Proves **sufficiency** (`endogenous_blanket_screens_off_external` and
     `endogenous_blanket_multistep_screening`: local dynamics on `core` are completely invariant
     to arbitrary external state changes given agreement on `BoundaryClosure G core`),
     **minimality** (`minimal_screening_blanket_characterization`: any screening separator must
     include every incoming neighbor of `core`), and a sharp **direct-leak `FiberSplit` wall**
     (`direct_leak_breaks_blanket_fiberSplit_wall`, refuting `Closed` candidate certificates).
2. **Part 2 — Open-Carrier Non-Markovian Distributed-Delay Dynamics:**
   - Formulates `OpenDelayCarrier` as an arbitrary time-indexed type family `Carrier : Nat → Type`
     with heterogeneous split/merge links `link : (t : Nat) → Carrier t → Carrier (t + 1) → Prop`
     (not confined to fixed finite lists), coupled to a delayed corrective ledger with lag `τ`.
   - Proves **sub-ceiling delay scope preservation**
     (`open_carrier_delay_within_ceiling_preserves_scope`: `τ * drain + floor ≤ s₀` and
     `drain ≤ engageGain` keep viability `floor ≤ level t` for all `t`), **split/merge lineage
     viability transfer** (`open_carrier_split_merge_preserves_delayed_viability` on an explicit
     heterogeneous `Unit → Bool → Option Bool` lineage), and the **excess-delay overshoot collapse
     wall** (`open_carrier_excess_delay_overshoot_collapse_wall`: when `s₀ < floor + τ * drain`,
     reserve drops below `floor` before feedback engages even when `τ = 0` survives forever).
3. **Part 3 — General Parametric Clustered-Graph Bistable `(0,0)/(1,1)` Nucleation & Delay Hysteresis:**
   - Over arbitrary symmetric loopless `ParamGraph n`:
     * `both_equilibria_fixed_param_graph`: `allZero` `(0,0)` and `allOne` `(1,1)` are fixed points.
     * `universal_nucleation_barrier_lower_bound` & `uniform_min_degree_barrier_lower_bound`:
       ANY perturbation leaving `2 * vigCount < deg` at every node (e.g., any Hamming-weight `s`
       burst with `2 * s < minDeg`) collapses to `allZero` in 1 step and locks there forever.
     * `parametric_clustered_minority_nucleation_escape`: for ALL `(k, m : Nat)`, in the infinite
       clustered community `paramClusteredGraph k m` of `N = (k + m + 4) * (k + 3)` nodes, seeding
       only the strict minority clique of size `k + m + 4` (`≤ N / 3`) cascades to `allOne` in
       1 step and locks there forever.
     * `delay_induced_nucleation_hysteresis_wall`: under `τ`-delayed neighbor coupling, a transient
       seed lasting `< τ + 1` steps collapses back to `(0,0)` even on `paramClusteredGraph`, while
       a sustained cluster of `τ + 1` steps locks into `(1,1)`.
4. **Part 4 — Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`):**
   - `item12_blanket_delay_prefix_noncertification` (`Becoming.FinitePrefixFirewall`).
   - `item12_blanket_delay_cannot_entail_normative` (`Becoming.EvaluativeIndependence`).

## Limitations & Failure Walls (Rule 2)
These constructive `Init`-only theorems verify mathematical properties inside explicit graph,
open-carrier delay, and majority-update models; they never prove that physical, biological, or
deep-learning systems satisfy separable local updates, exact linear delay buffers, or finite-graph
majority dynamics (Rule 2), never certify eternal basin persistence from finite prefixes (`验 ⊭`),
and never derive normative values from nucleation or blanket geometry (`独 ⊭`).
-/

namespace RemainingFormalClosures

namespace Item12BlanketDelayNucleation

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

theorem rfc_bdn_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem rfc_bdn_succ_sub_succ (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change ((a + 1) - (k + 1)).pred = (a - k).pred
    rw [ih]

theorem rfc_bdn_add_sub_cancel_left (a b : Nat) : (a + b) - a = b := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ k ih =>
    rw [Nat.succ_add, rfc_bdn_succ_sub_succ, ih]

theorem rfc_bdn_add_sub_cancel_right (a b : Nat) : (a + b) - b = a := by
  rw [Nat.add_comm a b]
  exact rfc_bdn_add_sub_cancel_left b a

theorem rfc_bdn_sub_sub (a b c : Nat) : (a - b) - c = a - (b + c) := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.sub_zero]
  | succ k ih =>
    change ((a - b) - k).pred = (a - (b + k)).pred
    rw [ih]

theorem rfc_bdn_le_dest {a b : Nat} (h : a ≤ b) : ∃ d, a + d = b := by
  induction h with
  | refl => exact ⟨0, Nat.add_zero a⟩
  | @step m _ ih =>
    cases ih with
    | intro d hd => exact ⟨d + 1, by rw [← Nat.add_assoc, hd]⟩

theorem rfc_bdn_add_sub_cancel_le {a b : Nat} (h : b ≤ a) : b + (a - b) = a := by
  cases rfc_bdn_le_dest h with
  | intro d hd =>
    rw [← hd, rfc_bdn_add_sub_cancel_left]

theorem rfc_bdn_sub_add_cancel_le {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  rw [Nat.add_comm, rfc_bdn_add_sub_cancel_le h]

theorem rfc_bdn_sub_pos_of_lt {a b : Nat} (h : a < b) : 1 ≤ b - a := by
  cases rfc_bdn_le_dest h with
  | intro d hd =>
    have hEq : a + (d + 1) = b := by rw [← Nat.add_assoc, Nat.add_right_comm, hd]
    rw [← hEq, rfc_bdn_add_sub_cancel_left]
    exact Nat.succ_le_succ (Nat.zero_le d)

theorem rfc_bdn_add_sub_assoc {a b : Nat} (h : b ≤ a) (c : Nat) : c + a - b = c + (a - b) := by
  cases rfc_bdn_le_dest h with
  | intro d hd =>
    rw [← hd, ← Nat.add_assoc, rfc_bdn_add_sub_cancel_left, Nat.add_comm c b,
      Nat.add_assoc, rfc_bdn_add_sub_cancel_left, Nat.add_comm]

theorem rfc_bdn_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  cases rfc_bdn_le_dest h with
  | intro d hd =>
    have hEq : c = (a + d) + b := by rw [← hd, Nat.add_right_comm]
    rw [hEq, rfc_bdn_add_sub_cancel_right]
    exact Nat.le_add_right a d

theorem rfc_bdn_sub_lt_left_of_lt_add {a b c : Nat} (hba : b ≤ a) (h : a < b + c) : a - b < c := by
  cases rfc_bdn_le_dest hba with
  | intro d hd =>
    rw [← hd, rfc_bdn_add_sub_cancel_left]
    rw [← hd] at h
    exact Nat.lt_of_add_lt_add_left h

theorem rfc_bdn_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  have hZeroSub : ∀ n, 0 - n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => change (0 - k).pred = 0; rw [ih]; rfl
  cases rfc_bdn_le_dest h with
  | intro d hd =>
    have h0 : a - a = 0 := by
      have h1 := rfc_bdn_add_sub_cancel_left a 0
      rw [Nat.add_zero] at h1
      exact h1
    rw [← hd, ← rfc_bdn_sub_sub, h0, hZeroSub d]

/-! ## Part 1: Coordinate-Free Endogenous Operational Blanket Emergence -/

/-- Unlabeled directed coupling graph without any pre-assigned internal, blanket, or external tags. -/
structure RawCouplingGraph (V : Type) where
  edge : V → V → Prop

/-- Endogenous operational blanket of a core predicate `core`: nodes outside `core` coupled
directly (incoming or outgoing) to `core`. -/
def OperationalBlanket {V : Type} (G : RawCouplingGraph V) (core : V → Prop) (b : V) : Prop :=
  ¬ core b ∧ ∃ x, core x ∧ (G.edge b x ∨ G.edge x b)

/-- Directed incoming blanket nodes feeding at least one node in `core`. -/
def IncomingBlanket {V : Type} (G : RawCouplingGraph V) (core : V → Prop) (b : V) : Prop :=
  ¬ core b ∧ ∃ x, core x ∧ G.edge b x

/-- Positive 1-hop boundary closure (`core ∪ OperationalBlanket G core` when `core` is decidable). -/
def BoundaryClosure {V : Type} (G : RawCouplingGraph V) (core : V → Prop) (v : V) : Prop :=
  core v ∨ ∃ x, core x ∧ (G.edge v x ∨ G.edge x v)

/-- Region strictly outside `core` and its operational blanket. -/
def ExternalRegion {V : Type} (G : RawCouplingGraph V) (core : V → Prop) (v : V) : Prop :=
  ¬ core v ∧ ¬ OperationalBlanket G core v

theorem rfc_bdn_boundaryClosure_iff_split {V : Type} (G : RawCouplingGraph V) (core : V → Prop)
    (hDec : ∀ v, core v ∨ ¬ core v) {v : V} :
    BoundaryClosure G core v ↔ (core v ∨ OperationalBlanket G core v) := by
  constructor
  · intro h
    cases h with
    | inl hc => exact .inl hc
    | inr hEx =>
      cases hDec v with
      | inl hc => exact .inl hc
      | inr hnc => exact .inr ⟨hnc, hEx⟩
  · intro h
    cases h with
    | inl hc => exact .inl hc
    | inr hb => exact .inr hb.2

/-- One-step local neighborhood agreement at `u` along incoming edges of `G`. -/
def LocallyMatched {V St : Type} (G : RawCouplingGraph V) (u : V) (s₁ s₂ : V → St) : Prop :=
  s₁ u = s₂ u ∧ ∀ v, G.edge v u → s₁ v = s₂ v

/-- Any state transition whose next value at `u` reads only `u` and its incoming `G.edge` neighbors. -/
structure LocalCoupledDynamics {V St : Type} (G : RawCouplingGraph V) where
  step : (V → St) → V → St
  localDet : ∀ u s₁ s₂, LocallyMatched G u s₁ s₂ → step s₁ u = step s₂ u

def localOrbit {V St : Type} {G : RawCouplingGraph V} (dyn : LocalCoupledDynamics (St := St) G)
    (s : V → St) : Nat → (V → St)
  | 0 => s
  | t + 1 => dyn.step (localOrbit dyn s t)

/-- **Coordinate-Free Blanket Sufficiency (`endogenous_blanket_screens_off_external`):**
On ANY unlabeled `RawCouplingGraph G` and ANY core subset `core`, agreement across
`BoundaryClosure G core` guarantees identical one-step local evolution on `core`, invariant to
arbitrary perturbations on `ExternalRegion G core`. -/
theorem endogenous_blanket_screens_off_external {V St : Type}
    (G : RawCouplingGraph V) (core : V → Prop) (dyn : LocalCoupledDynamics G)
    {s₁ s₂ : V → St} (hAgree : ∀ v, BoundaryClosure G core v → s₁ v = s₂ v)
    {u : V} (huCore : core u) :
    dyn.step s₁ u = dyn.step s₂ u := by
  refine dyn.localDet u s₁ s₂ ⟨hAgree u (.inl huCore), fun v hvEdge => ?_⟩
  exact hAgree v (.inr ⟨u, huCore, .inl hvEdge⟩)

/-- **Multi-Step Blanket Trajectory Screening (`endogenous_blanket_multistep_screening`):**
If two trajectories start equal on `core` and maintain agreement on incoming boundary nodes across
steps, their `core` states agree identically at every step `t` regardless of arbitrary external
variations. -/
theorem endogenous_blanket_multistep_screening {V St : Type}
    (G : RawCouplingGraph V) (core : V → Prop) (dyn : LocalCoupledDynamics G)
    (s₁ s₂ : V → St)
    (hInit : ∀ u, core u → s₁ u = s₂ u)
    (hBnd : ∀ t u v, core u → G.edge v u → ¬ core v →
      localOrbit dyn s₁ t v = localOrbit dyn s₂ t v)
    (hCoreDec : ∀ v, core v ∨ ¬ core v) :
    ∀ t u, core u → localOrbit dyn s₁ t u = localOrbit dyn s₂ t u := by
  intro t
  induction t with
  | zero => exact hInit
  | succ k ih =>
    intro u huCore
    refine dyn.localDet u (localOrbit dyn s₁ k) (localOrbit dyn s₂ k)
      ⟨ih u huCore, fun v hvEdge => ?_⟩
    cases hCoreDec v with
    | inl hvCore => exact ih v hvCore
    | inr hvNot => exact hBnd k u v huCore hvEdge hvNot

/-- **Incoming-Blanket Minimality (`minimal_screening_blanket_characterization`):**
For any boolean-decidable graph and decidable separator `sep : V → Prop`, ANY separator that
screens `core` against arbitrary `LocalCoupledDynamics G` must contain every incoming blanket node
(`IncomingBlanket G core b → sep b`). -/
theorem minimal_screening_blanket_characterization {V : Type}
    (G : RawCouplingGraph V) (core sep : V → Prop)
    (eqBool edgeBool : V → V → Bool)
    (hEq : ∀ x y, eqBool x y = true ↔ x = y)
    (hEdge : ∀ x y, G.edge x y ↔ edgeBool x y = true)
    (hSepDec : ∀ v, sep v ∨ ¬ sep v)
    (hSepScreens : ∀ (dyn : LocalCoupledDynamics G) (s₁ s₂ : V → Bool),
      (∀ v, (core v ∨ sep v) → s₁ v = s₂ v) → ∀ u, core u → dyn.step s₁ u = dyn.step s₂ u)
    {b : V} (hbIn : IncomingBlanket G core b) :
    sep b := by
  cases hSepDec b with
  | inl hYes => exact hYes
  | inr hNo =>
    let dyn : LocalCoupledDynamics G :=
      { step := fun s u => if edgeBool b u then s b else false
        localDet := fun u s₁ s₂ hm => by
          cases hB : edgeBool b u
          · change (if false then s₁ b else false) = (if false then s₂ b else false)
            rfl
          · change (if true then s₁ b else false) = (if true then s₂ b else false)
            exact hm.2 b ((hEdge b u).mpr hB) }
    let s₁ : V → Bool := fun _ => false
    let s₂ : V → Bool := fun v => eqBool v b
    have hAgree : ∀ v, (core v ∨ sep v) → s₁ v = s₂ v := by
      intro v hv
      change false = eqBool v b
      cases hEqV : eqBool v b with
      | false => rfl
      | true =>
        have hvEq : v = b := (hEq v b).mp hEqV
        subst hvEq
        cases hv with
        | inl hc => exact False.elim (hbIn.1 hc)
        | inr hs => exact False.elim (hNo hs)
    match hbIn.2 with
    | ⟨x, hxCore, hxEdge⟩ =>
      have hStepEq := hSepScreens dyn s₁ s₂ hAgree x hxCore
      have hEdgeTrue : edgeBool b x = true := (hEdge b x).mp hxEdge
      have hEqRefl : eqBool b b = true := (hEq b b).mpr rfl
      have hL : dyn.step s₁ x = false := by
        change (if edgeBool b x then false else false) = false
        rw [hEdgeTrue]; rfl
      have hR : dyn.step s₂ x = true := by
        change (if edgeBool b x then eqBool b b else false) = true
        rw [hEdgeTrue, hEqRefl]; rfl
      exact False.elim (Bool.noConfusion (hL.symm.trans (hStepEq.trans hR)))

/-- Three-node witness graph with a direct leak edge `2 → 0` bypassing candidate boundary node `1`. -/
def leakGraph : RawCouplingGraph (Fin 3) where
  edge u v := (u.val = 1 ∧ v.val = 0) ∨ (u.val = 2 ∧ v.val = 0)

def leakDyn : LocalCoupledDynamics (St := Bool) leakGraph where
  step s u := if Nat.beq u.val 0 then s ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ else s u
  localDet u s₁ s₂ hm := by
    cases h0 : Nat.beq u.val 0 with
    | false =>
      change (if false then _ else s₁ u) = (if false then _ else s₂ u)
      exact hm.1
    | true =>
      have hu0 : u.val = 0 := Nat.eq_of_beq_eq_true h0
      change (if true then s₁ ⟨2, _⟩ else _) = (if true then s₂ ⟨2, _⟩ else _)
      exact hm.2 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ (.inr ⟨rfl, hu0⟩)

def leakStateFalse : Fin 3 → Bool := fun _ => false
def leakStateTrue : Fin 3 → Bool := fun v => Nat.beq v.val 2

def leakMaskProj (s : Fin 3 → Bool) : Bool × Bool :=
  (s ⟨0, Nat.zero_lt_succ 2⟩, s ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)

def leakMaskedAgree (s₁ s₂ : Fin 3 → Bool) : Prop :=
  leakMaskProj s₁ = leakMaskProj s₂

/-- **Direct-Leak `FiberSplit` Wall (`direct_leak_breaks_blanket_fiberSplit_wall`):**
When an unobserved external node `2` links directly into core node `0`, two states agreeing on
candidate boundary `{0, 1}` split core viability after 1 step (`leakDyn`), refuting every
`Modal.Closed` boundary certificate (`agree_refutes_closed_cert`). -/
theorem direct_leak_breaks_blanket_fiberSplit_wall
    (cert : (Fin 3 → Bool) → Prop) (hClosed : Closed leakMaskedAgree cert) :
    FiberSplit leakMaskProj (fun s => leakDyn.step s ⟨0, Nat.zero_lt_succ 2⟩ = false) ∧
    ¬ ((∀ s, leakDyn.step s ⟨0, Nat.zero_lt_succ 2⟩ = false → cert s) ∧
       (∀ s, cert s → leakDyn.step s ⟨0, Nat.zero_lt_succ 2⟩ = false)) := by
  have hAgree : leakMaskProj leakStateFalse = leakMaskProj leakStateTrue := rfl
  have hGood : leakDyn.step leakStateFalse ⟨0, Nat.zero_lt_succ 2⟩ = false := rfl
  have hBad : ¬ (leakDyn.step leakStateTrue ⟨0, Nat.zero_lt_succ 2⟩ = false) := by
    change ¬ (true = false)
    exact fun h => Bool.noConfusion h
  refine ⟨⟨leakStateFalse, leakStateTrue, hAgree, hGood, hBad⟩, ?_⟩
  exact (agree_refutes_closed_cert (Agree := leakMaskedAgree)
    (hAgree : leakMaskedAgree leakStateFalse leakStateTrue) hGood hBad cert hClosed).2.2

/-! ## Part 2: Open-Carrier Non-Markovian Distributed-Delay Dynamics -/

/-- Type-changing open-carrier history family indexed by time `t : Nat` (no fixed finite carrier
list, allowing continuous birth, split, and merge transitions). -/
structure OpenDelayCarrier where
  Carrier : Nat → Type
  link : (t : Nat) → Carrier t → Carrier (t + 1) → Prop
  inhabited : ∀ t, Nonempty (Carrier t)

/-- Non-Markovian delayed corrective dynamics parameterized by initial reserve `s₀`, viability
floor `floor`, per-step drain `drain`, corrective gain `engageGain`, and feedback lag `delay`. -/
structure OpenDelayParams where
  s₀ : Nat
  floor : Nat
  drain : Nat
  engageGain : Nat
  delay : Nat

def delayedReserveLevel (p : OpenDelayParams) : Nat → Nat
  | 0 => p.s₀
  | t + 1 => (delayedReserveLevel p t + (if p.delay ≤ t then p.engageGain else 0)) - p.drain

theorem rfc_bdn_pre_delay_level (p : OpenDelayParams) :
    ∀ t, t ≤ p.delay → delayedReserveLevel p t = p.s₀ - t * p.drain := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [Nat.zero_mul, Nat.sub_zero]
    rfl
  | succ k ih =>
    intro hk
    have hkLe : k ≤ p.delay := Nat.le_trans (Nat.le_succ k) hk
    have ihk := ih hkLe
    have hNotDelay : ¬ (p.delay ≤ k) := Nat.not_le_of_gt hk
    change (delayedReserveLevel p k + (if p.delay ≤ k then p.engageGain else 0)) - p.drain =
      p.s₀ - (k + 1) * p.drain
    rw [if_neg hNotDelay, Nat.add_zero, ihk, rfc_bdn_sub_sub, Nat.succ_mul]

/-- **Sub-Ceiling Delay Viability Preservation (`open_carrier_delay_within_ceiling_preserves_scope`):**
Across an unbounded open-carrier lineage (`OpenDelayCarrier`), whenever feedback lag `delay` lies
within headroom (`p.delay * p.drain + p.floor ≤ p.s₀`) and corrective gain offsets drain
(`p.drain ≤ p.engageGain`), viability (`p.floor ≤ delayedReserveLevel p t`) holds for ALL `t : Nat`. -/
theorem open_carrier_delay_within_ceiling_preserves_scope
    (oc : OpenDelayCarrier) (p : OpenDelayParams)
    (hHeadroom : p.delay * p.drain + p.floor ≤ p.s₀)
    (hGain : p.drain ≤ p.engageGain) :
    (∀ t, Nonempty (oc.Carrier t)) ∧ (∀ t, p.floor ≤ delayedReserveLevel p t) := by
  refine ⟨oc.inhabited, fun t => ?_⟩
  cases Nat.lt_or_ge t p.delay with
  | inl htLt =>
    have htLe : t ≤ p.delay := Nat.le_of_lt htLt
    rw [rfc_bdn_pre_delay_level p t htLe]
    have hMulLe : t * p.drain + p.floor ≤ p.delay * p.drain + p.floor :=
      Nat.add_le_add_right (Nat.mul_le_mul_right p.drain htLe) p.floor
    have hSumLe : p.floor + t * p.drain ≤ p.s₀ := by
      rw [Nat.add_comm p.floor (t * p.drain)]
      exact Nat.le_trans hMulLe hHeadroom
    exact rfc_bdn_le_sub_of_add_le hSumLe
  | inr htGe =>
    have hAtTau : p.floor ≤ delayedReserveLevel p p.delay := by
      rw [rfc_bdn_pre_delay_level p p.delay (Nat.le_refl p.delay)]
      have hSumLe : p.floor + p.delay * p.drain ≤ p.s₀ := by
        rw [Nat.add_comm p.floor (p.delay * p.drain)]
        exact hHeadroom
      exact rfc_bdn_le_sub_of_add_le hSumLe
    have hMonoAfter : ∀ m, delayedReserveLevel p p.delay ≤ delayedReserveLevel p (p.delay + m) := by
      intro m
      induction m with
      | zero => rw [Nat.add_zero]; exact Nat.le_refl _
      | succ j ihj =>
        have hEngage : p.delay ≤ p.delay + j := Nat.le_add_right p.delay j
        have hStep : delayedReserveLevel p (p.delay + j) ≤
            delayedReserveLevel p (p.delay + j + 1) := by
          change delayedReserveLevel p (p.delay + j) ≤
            (delayedReserveLevel p (p.delay + j) + (if p.delay ≤ p.delay + j then p.engageGain else 0)) - p.drain
          rw [if_pos hEngage]
          exact rfc_bdn_le_sub_of_add_le (Nat.add_le_add_left hGain _)
        exact Nat.le_trans ihj hStep
    cases Becoming.le_dest htGe with
    | intro diff hEq =>
      have hRes := Nat.le_trans hAtTau (hMonoAfter diff)
      rw [← hEq] at hRes
      exact hRes

/-- Heterogeneous type-changing open-carrier family (`Unit → Bool → Option Bool`): step `0 → 1`
splits into two lineages, and step `1 → 2` merges and births an auxiliary carrier. -/
def splitMergeCarrier (t : Nat) : Type :=
  Nat.casesOn t Unit (fun k => Nat.casesOn k Bool (fun _ => Option Bool))

def splitMergeLink (t : Nat) : splitMergeCarrier t → splitMergeCarrier (t + 1) → Prop :=
  Nat.casesOn (motive := fun t => splitMergeCarrier t → splitMergeCarrier (t + 1) → Prop) t
    (fun _ _ => True)
    (fun k => Nat.casesOn (motive := fun k =>
        splitMergeCarrier (k + 1) → splitMergeCarrier (k + 2) → Prop) k
      (fun b ob => ob = none ∨ ob = some b)
      (fun _ x y => x = y))

def splitMergeOpenDelayCarrier : OpenDelayCarrier where
  Carrier := splitMergeCarrier
  link := splitMergeLink
  inhabited t := by
    cases t with
    | zero => exact ⟨()⟩
    | succ t1 =>
      cases t1 with
      | zero => exact ⟨true⟩
      | succ _ => exact ⟨none⟩

def splitMergeShare1 (b : Bool) (total : Nat) : Nat :=
  if b then total else 0

def splitMergeShare2 (ob : Option Bool) (total : Nat) : Nat :=
  match ob with
  | none => 0
  | some b => if b then total else 0

def splitMergeShare (t : Nat) : splitMergeCarrier t → Nat → Nat :=
  Nat.casesOn (motive := fun t => splitMergeCarrier t → Nat → Nat) t
    (fun _ total => total)
    (fun k => Nat.casesOn (motive := fun k => splitMergeCarrier (Nat.succ k) → Nat → Nat) k
      splitMergeShare1 (fun _ => splitMergeShare2))

/-- **Split-Merge Open-Carrier Delayed Viability (`open_carrier_split_merge_preserves_delayed_viability`):**
Across explicit type-changing split (`Unit → Bool`) and merge/birth (`Bool → Option Bool`) open
carrier steps coupled to delayed reserve dynamics (`p.delay * p.drain + p.floor ≤ p.s₀`), every
generation preserves an active lineage trace carrying reserve at or above `p.floor`. -/
theorem open_carrier_split_merge_preserves_delayed_viability
    (p : OpenDelayParams) (hHeadroom : p.delay * p.drain + p.floor ≤ p.s₀)
    (hGain : p.drain ≤ p.engageGain) :
    (∀ t, ∃ c : splitMergeOpenDelayCarrier.Carrier t,
      ∃ cNext : splitMergeOpenDelayCarrier.Carrier (t + 1),
        splitMergeOpenDelayCarrier.link t c cNext) ∧
    (∀ t, p.floor ≤ Nat.casesOn t
      (splitMergeShare 0 () (delayedReserveLevel p 0))
      (fun k => Nat.casesOn k
        (splitMergeShare 1 true (delayedReserveLevel p 1))
        (fun j => splitMergeShare (j + 2) (some true) (delayedReserveLevel p (j + 2))))) := by
  have hScope := open_carrier_delay_within_ceiling_preserves_scope splitMergeOpenDelayCarrier p hHeadroom hGain
  refine ⟨fun t => ?_, fun t => ?_⟩
  · cases t with
    | zero => exact ⟨(), true, trivial⟩
    | succ t1 =>
      cases t1 with
      | zero => exact ⟨true, some true, .inr rfl⟩
      | succ _ => exact ⟨some true, some true, rfl⟩
  · cases t with
    | zero => exact hScope.2 0
    | succ t1 =>
      cases t1 with
      | zero => exact hScope.2 1
      | succ k => exact hScope.2 (k + 2)

/-- **Excess-Delay Overshoot Collapse Wall (`open_carrier_excess_delay_overshoot_collapse_wall`):**
When corrective delay exceeds reserve headroom (`p.s₀ < p.delay * p.drain + p.floor`, with
`0 < p.floor` and `p.drain ≤ p.engageGain`), reserve collapses strictly below `p.floor` by step
`p.delay` BEFORE delayed feedback can engage — even though the exact same parameters with zero
delay (`delay = 0`, provided `p.floor ≤ p.s₀`) stay viable for ALL time. -/
theorem open_carrier_excess_delay_overshoot_collapse_wall
    (s₀ floor drain engageGain delay : Nat)
    (hFloorPos : 0 < floor) (hStartViable : floor ≤ s₀) (hGain : drain ≤ engageGain)
    (hExcess : s₀ < delay * drain + floor) :
    let pZero : OpenDelayParams := ⟨s₀, floor, drain, engageGain, 0⟩
    let pDelayed : OpenDelayParams := ⟨s₀, floor, drain, engageGain, delay⟩
    (∀ t, floor ≤ delayedReserveLevel pZero t) ∧
    (delayedReserveLevel pDelayed delay < floor) := by
  refine ⟨(open_carrier_delay_within_ceiling_preserves_scope splitMergeOpenDelayCarrier
      ⟨s₀, floor, drain, engageGain, 0⟩
      (by rw [Nat.zero_mul, Nat.zero_add]; exact hStartViable) hGain).2, ?_⟩
  change delayedReserveLevel ⟨s₀, floor, drain, engageGain, delay⟩ delay < floor
  rw [rfc_bdn_pre_delay_level ⟨s₀, floor, drain, engageGain, delay⟩ delay (Nat.le_refl delay)]
  cases Nat.lt_or_ge s₀ (delay * drain) with
  | inl hSubZero =>
    have hZ : s₀ - delay * drain = 0 := rfc_bdn_sub_eq_zero_of_le (Nat.le_of_lt hSubZero)
    rw [hZ]
    exact hFloorPos
  | inr hGe =>
    have hAdd : (s₀ - delay * drain) + delay * drain < floor + delay * drain := by
      rw [rfc_bdn_sub_add_cancel_le hGe, Nat.add_comm floor (delay * drain)]
      exact hExcess
    exact Nat.lt_of_add_lt_add_right hAdd

/-! ## Part 3: General Parametric Clustered-Graph Bistable Nucleation & Delay Hysteresis -/

/-- Interval sum of booleans over `[lo, lo + len)`. -/
def rfcBdnCountBool (f : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if f (lo + n) then 1 else 0) + rfcBdnCountBool f lo n

/-- Structural `Fin n` boolean counter (`0` axioms). -/
def rfcBdnCountFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => (if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) +
      rfcBdnCountFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem rfc_bdn_countFin_zero {n : Nat} {f : Fin n → Bool} (h : ∀ v, f v = false) :
    rfcBdnCountFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) +
      rfcBdnCountFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0
    rw [h ⟨k, Nat.lt_succ_self k⟩, ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rfl

theorem rfc_bdn_countFin_eq {n : Nat} {f g : Fin n → Bool} (h : ∀ v, f v = g v) :
    rfcBdnCountFin n f = rfcBdnCountFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) +
        rfcBdnCountFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      (if g ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) +
        rfcBdnCountFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [h ⟨k, Nat.lt_succ_self k⟩, ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

theorem rfc_bdn_countFin_mono {n : Nat} {f g : Fin n → Bool}
    (h : ∀ v, f v = true → g v = true) :
    rfcBdnCountFin n f ≤ rfcBdnCountFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    change (if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) +
        rfcBdnCountFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
      (if g ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) +
        rfcBdnCountFin k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hHead : (if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) ≤
        (if g ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) := by
      cases hf : f ⟨k, Nat.lt_succ_self k⟩ with
      | false => exact Nat.zero_le _
      | true => rw [h ⟨k, Nat.lt_succ_self k⟩ hf]; exact Nat.le_refl 1
    exact Nat.add_le_add hHead (ih (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi))

theorem rfc_bdn_countFin_eq_countBool :
    ∀ (n : Nat) (f : Fin n → Bool) (g : Nat → Bool),
      (∀ i : Fin n, f i = g i.val) →
      rfcBdnCountFin n f = rfcBdnCountBool g 0 n
  | 0, _, _, _ => rfl
  | k + 1, f, g, hfg => by
    have ih := rfc_bdn_countFin_eq_countBool k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) g
      (fun i => hfg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    change (if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) +
        rfcBdnCountFin k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      (if g (0 + k) then 1 else 0) + rfcBdnCountBool g 0 k
    rw [hfg ⟨k, Nat.lt_succ_self k⟩, Nat.zero_add, ih]

theorem rfc_bdn_countBool_split (f : Nat → Bool) (lo a b : Nat) :
    rfcBdnCountBool f lo (a + b) = rfcBdnCountBool f lo a + rfcBdnCountBool f (lo + a) b := by
  induction b with
  | zero => rw [Nat.add_zero]; rfl
  | succ k ih =>
    change (if f (lo + (a + k)) then 1 else 0) + rfcBdnCountBool f lo (a + k) =
      rfcBdnCountBool f lo a + ((if f (lo + a + k) then 1 else 0) + rfcBdnCountBool f (lo + a) k)
    rw [ih, ← Nat.add_assoc lo a k]
    exact Nat.add_left_comm (if f (lo + a + k) then 1 else 0) (rfcBdnCountBool f lo a) (rfcBdnCountBool f (lo + a) k)

theorem rfc_bdn_countBool_all_true (f : Nat → Bool) (lo n : Nat)
    (h : ∀ j, j < n → f (lo + j) = true) :
    rfcBdnCountBool f lo n = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (if f (lo + k) then 1 else 0) + rfcBdnCountBool f lo k = k + 1
    rw [h k (Nat.lt_succ_self k), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    show 1 + k = k + 1
    exact Nat.add_comm 1 k

theorem rfc_bdn_countBool_all_false (f : Nat → Bool) (lo n : Nat)
    (h : ∀ j, j < n → f (lo + j) = false) :
    rfcBdnCountBool f lo n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (if f (lo + k) then 1 else 0) + rfcBdnCountBool f lo k = 0
    rw [h k (Nat.lt_succ_self k), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    rfl

theorem rfc_bdn_countBool_congr (f g : Nat → Bool) (lo n : Nat)
    (h : ∀ j, j < n → f (lo + j) = g (lo + j)) :
    rfcBdnCountBool f lo n = rfcBdnCountBool g lo n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (if f (lo + k) then 1 else 0) + rfcBdnCountBool f lo k =
      (if g (lo + k) then 1 else 0) + rfcBdnCountBool g lo k
    rw [h k (Nat.lt_succ_self k), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

/-- Symmetric loopless finite graph on `Fin n`. -/
structure ParamGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def paramDeg {n : Nat} (G : ParamGraph n) (u : Fin n) : Nat :=
  rfcBdnCountFin n (fun v => G.adj u v)

def paramVigCount {n : Nat} (G : ParamGraph n) (st : Fin n → Bool) (u : Fin n) : Nat :=
  rfcBdnCountFin n (fun v => G.adj u v && st v)

def paramMajNextBool (cur : Bool) (vig deg : Nat) : Bool :=
  if deg < 2 * vig then true
  else if 2 * vig < deg then false
  else cur

def paramMajStep {n : Nat} (G : ParamGraph n) (st : Fin n → Bool) (u : Fin n) : Bool :=
  paramMajNextBool (st u) (paramVigCount G st u) (paramDeg G u)

def paramMajOrbit {n : Nat} (G : ParamGraph n) (st : Fin n → Bool) : Nat → (Fin n → Bool)
  | 0 => st
  | t + 1 => paramMajStep G (paramMajOrbit G st t)

def paramAllZero {n : Nat} : Fin n → Bool := fun _ => false
def paramAllOne {n : Nat} : Fin n → Bool := fun _ => true

/-- **Equilibria Fixed Point (`both_equilibria_fixed_param_graph`):**
On EVERY symmetric loopless graph `G : ParamGraph n`, both `(0,0)` (`paramAllZero`) and `(1,1)`
(`paramAllOne`) are exact fixed points of local majority dynamics. -/
theorem both_equilibria_fixed_param_graph {n : Nat} (G : ParamGraph n) :
    (∀ u, paramMajStep G paramAllZero u = false) ∧
    (∀ u, paramMajStep G paramAllOne u = true) := by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have hVig0 : paramVigCount G paramAllZero u = 0 :=
      rfc_bdn_countFin_zero fun v => Bool.and_false (G.adj u v)
    change paramMajNextBool false (paramVigCount G paramAllZero u) (paramDeg G u) = false
    unfold paramMajNextBool
    rw [hVig0, Nat.mul_zero]
    rw [if_neg (Nat.not_lt_zero (paramDeg G u))]
    cases Nat.eq_zero_or_pos (paramDeg G u) with
    | inl hZero => rw [hZero, if_neg (Nat.lt_irrefl 0)]
    | inr hPos => rw [if_pos hPos]
  · have hVigDeg : paramVigCount G paramAllOne u = paramDeg G u :=
      rfc_bdn_countFin_eq fun v => Bool.and_true (G.adj u v)
    change paramMajNextBool true (paramVigCount G paramAllOne u) (paramDeg G u) = true
    rw [hVigDeg]
    unfold paramMajNextBool
    cases Nat.eq_zero_or_pos (paramDeg G u) with
    | inl hZero =>
      rw [hZero, Nat.mul_zero, if_neg (Nat.lt_irrefl 0), if_neg (Nat.lt_irrefl 0)]
    | inr hPos =>
      have hGt : paramDeg G u < 2 * paramDeg G u := by
        rw [Nat.two_mul]; exact Nat.lt_add_of_pos_left hPos
      rw [if_pos hGt]

/-- **Universal Nucleation Barrier Lower Bound (`universal_nucleation_barrier_lower_bound`):**
On EVERY symmetric loopless graph `G : ParamGraph n`, any initial seed whose vigilant neighbor
count at every vertex lies strictly below `deg / 2` (`∀ u, 2 * paramVigCount G seed u < paramDeg G u`)
is erased to `paramAllZero` in 1 step and stays locked at `paramAllZero` forever. -/
theorem universal_nucleation_barrier_lower_bound {n : Nat} (G : ParamGraph n)
    (seed : Fin n → Bool)
    (hSub : ∀ u, 2 * paramVigCount G seed u < paramDeg G u) :
    (∀ u, paramMajStep G seed u = false) ∧
    (∀ t u, 1 ≤ t → paramMajOrbit G seed t u = false) := by
  have hStep1 : ∀ u, paramMajStep G seed u = false := by
    intro u
    unfold paramMajStep paramMajNextBool
    have hLt := hSub u
    rw [if_neg (Nat.not_lt_of_gt hLt), if_pos hLt]
  refine ⟨hStep1, fun t => ?_⟩
  induction t with
  | zero => intro _ h1; exact False.elim (Nat.not_succ_le_zero 0 h1)
  | succ k ih =>
    intro u _
    cases k with
    | zero => exact hStep1 u
    | succ k1 =>
      have hPrev : ∀ v, paramMajOrbit G seed (k1 + 1) v = false :=
        fun v => ih v (Nat.succ_le_succ (Nat.zero_le k1))
      have hVig0 : paramVigCount G (paramMajOrbit G seed (k1 + 1)) u = 0 :=
        rfc_bdn_countFin_zero fun v => by rw [hPrev v, Bool.and_false]
      change paramMajNextBool (paramMajOrbit G seed (k1 + 1) u)
        (paramVigCount G (paramMajOrbit G seed (k1 + 1)) u) (paramDeg G u) = false
      unfold paramMajNextBool
      rw [hPrev u, hVig0, Nat.mul_zero]
      rw [if_neg (Nat.not_lt_zero (paramDeg G u))]
      cases Nat.eq_zero_or_pos (paramDeg G u) with
      | inl hZero => rw [hZero, if_neg (Nat.lt_irrefl 0)]
      | inr hPos => rw [if_pos hPos]

/-- **Minimum-Degree Burst Barrier Corollary (`uniform_min_degree_barrier_lower_bound`):**
On ANY graph where every vertex has degree at least `minDeg`, ANY exploratory burst of total
Hamming weight `rfcBdnCountFin n seed` satisfying `2 * rfcBdnCountFin n seed < minDeg` collapses
to `paramAllZero` in 1 step and stays there forever. -/
theorem uniform_min_degree_barrier_lower_bound {n : Nat} (G : ParamGraph n) (minDeg : Nat)
    (hMinDeg : ∀ u, minDeg ≤ paramDeg G u)
    (seed : Fin n → Bool) (hBurst : 2 * rfcBdnCountFin n seed < minDeg) :
    (∀ u, paramMajStep G seed u = false) ∧
    (∀ t u, 1 ≤ t → paramMajOrbit G seed t u = false) := by
  refine universal_nucleation_barrier_lower_bound G seed fun u => ?_
  have hLeSeed : paramVigCount G seed u ≤ rfcBdnCountFin n seed :=
    rfc_bdn_countFin_mono fun v hAnd => by
      cases hs : seed v with
      | true => rfl
      | false =>
        rw [hs, Bool.and_false] at hAnd
        exact False.elim (Bool.noConfusion hAnd)
  have h2Le : 2 * paramVigCount G seed u ≤ 2 * rfcBdnCountFin n seed :=
    Nat.mul_le_mul_left 2 hLeSeed
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h2Le hBurst) (hMinDeg u)

/-- Infinite 2-parameter family of clustered community graphs:
- Core clique of size `c = k + m + 4` (`0 .. c - 1`)
- Outer spokes `s = k + 2` attached per core vertex (`c * s` shell vertices)
- Total vertices `N = c + c * s = c * (k + 3)`, so core is ALWAYS a strict minority (`3 * c ≤ N`). -/
def paramClusterCore (k m : Nat) : Nat := k + m + 4
def paramClusterSpokes (k : Nat) : Nat := k + 2
def paramClusterTotal (k m : Nat) : Nat :=
  paramClusterCore k m + paramClusterCore k m * paramClusterSpokes k

def paramClusterAdjNat (k m u v : Nat) : Bool :=
  let c := paramClusterCore k m
  let s := paramClusterSpokes k
  if u < c then
    if v < c then if u = v then false else true
    else if u * s ≤ v - c then if v - c < (u + 1) * s then true else false else false
  else
    if v < c then
      if v * s ≤ u - c then if u - c < (v + 1) * s then true else false else false
    else false

theorem rfc_bdn_clusterAdj_core_core (k m u j : Nat)
    (hu : u < paramClusterCore k m) (hj : j < paramClusterCore k m) :
    paramClusterAdjNat k m u j = (if u = j then false else true) := by
  unfold paramClusterAdjNat
  dsimp only
  rw [if_pos hu, if_pos hj]

theorem rfc_bdn_clusterAdj_core_shell (k m u r : Nat)
    (hu : u < paramClusterCore k m) :
    paramClusterAdjNat k m u (paramClusterCore k m + r) =
      (if u * paramClusterSpokes k ≤ r then
        if r < (u + 1) * paramClusterSpokes k then true else false else false) := by
  unfold paramClusterAdjNat
  dsimp only
  rw [if_pos hu, if_neg (Nat.not_lt_of_ge (Nat.le_add_right (paramClusterCore k m) r)),
    rfc_bdn_add_sub_cancel_left]

theorem rfc_bdn_clusterAdj_shell_core (k m u j : Nat)
    (hu : paramClusterCore k m ≤ u) (hj : j < paramClusterCore k m) :
    paramClusterAdjNat k m u j =
      (if j * paramClusterSpokes k ≤ u - paramClusterCore k m then
        if u - paramClusterCore k m < (j + 1) * paramClusterSpokes k then true else false else false) := by
  unfold paramClusterAdjNat
  dsimp only
  rw [if_neg (Nat.not_lt_of_ge hu), if_pos hj]

theorem rfc_bdn_clusterAdj_shell_shell (k m u j : Nat)
    (hu : paramClusterCore k m ≤ u) (hj : paramClusterCore k m ≤ j) :
    paramClusterAdjNat k m u j = false := by
  unfold paramClusterAdjNat
  dsimp only
  rw [if_neg (Nat.not_lt_of_ge hu), if_neg (Nat.not_lt_of_ge hj)]

theorem rfc_bdn_clusterAdj_symm (k m u v : Nat) :
    paramClusterAdjNat k m u v = paramClusterAdjNat k m v u := by
  let c := paramClusterCore k m
  cases Nat.lt_or_ge u c with
  | inl huLt =>
    cases Nat.lt_or_ge v c with
    | inl hvLt =>
      unfold paramClusterAdjNat
      rw [if_pos huLt, if_pos hvLt, if_pos hvLt, if_pos huLt]
      cases Nat.decEq u v with
      | isTrue hEq => rw [if_pos hEq, if_pos hEq.symm]
      | isFalse hNe => rw [if_neg hNe, if_neg (fun h => hNe h.symm)]
    | inr hvGe =>
      unfold paramClusterAdjNat
      rw [if_pos huLt, if_neg (Nat.not_lt_of_ge hvGe), if_neg (Nat.not_lt_of_ge hvGe), if_pos huLt]
  | inr huGe =>
    cases Nat.lt_or_ge v c with
    | inl hvLt =>
      unfold paramClusterAdjNat
      rw [if_neg (Nat.not_lt_of_ge huGe), if_pos hvLt, if_pos hvLt, if_neg (Nat.not_lt_of_ge huGe)]
    | inr hvGe =>
      unfold paramClusterAdjNat
      rw [if_neg (Nat.not_lt_of_ge huGe), if_neg (Nat.not_lt_of_ge hvGe),
        if_neg (Nat.not_lt_of_ge hvGe), if_neg (Nat.not_lt_of_ge huGe)]

theorem rfc_bdn_clusterAdj_loopless (k m u : Nat) :
    paramClusterAdjNat k m u u = false := by
  let c := paramClusterCore k m
  cases Nat.lt_or_ge u c with
  | inl huLt =>
    unfold paramClusterAdjNat
    rw [if_pos huLt, if_pos huLt, if_pos rfl]
  | inr huGe =>
    unfold paramClusterAdjNat
    rw [if_neg (Nat.not_lt_of_ge huGe), if_neg (Nat.not_lt_of_ge huGe)]

def paramClusteredGraph (k m : Nat) : ParamGraph (paramClusterTotal k m) where
  adj u v := paramClusterAdjNat k m u.val v.val
  symm u v := rfc_bdn_clusterAdj_symm k m u.val v.val
  loopless u := rfc_bdn_clusterAdj_loopless k m u.val

def paramClusterCoreSeed (k m : Nat) : Fin (paramClusterTotal k m) → Bool :=
  fun u => if u.val < paramClusterCore k m then true else false

theorem rfc_bdn_countBool_core_neq (u c : Nat) (hu : u < c) :
    rfcBdnCountBool (fun j => if u = j then false else true) 0 c = c - 1 := by
  have hSubPos : 1 ≤ c - u := rfc_bdn_sub_pos_of_lt hu
  have hSplit1 : c = u + (c - u) := (rfc_bdn_add_sub_cancel_le (Nat.le_of_lt hu)).symm
  have hSplit2 : c - u = 1 + (c - u - 1) := (rfc_bdn_add_sub_cancel_le hSubPos).symm
  have hLeft : rfcBdnCountBool (fun j => if u = j then false else true) 0 u = u := by
    refine rfc_bdn_countBool_all_true _ 0 u fun j hj => ?_
    rw [Nat.zero_add, if_neg (Nat.ne_of_gt hj)]
  have hMid : rfcBdnCountBool (fun j => if u = j then false else true) u 1 = 0 := by
    refine rfc_bdn_countBool_all_false _ u 1 fun j hj => ?_
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst hj0
    rw [Nat.add_zero, if_pos rfl]
  have hRight : rfcBdnCountBool (fun j => if u = j then false else true) (u + 1) (c - u - 1) = c - u - 1 := by
    refine rfc_bdn_countBool_all_true _ (u + 1) (c - u - 1) fun j _ => ?_
    rw [if_neg (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_add_right (u + 1) j)))]
  have hTail : rfcBdnCountBool (fun j => if u = j then false else true) u (c - u) = c - u - 1 := by
    calc rfcBdnCountBool (fun j => if u = j then false else true) u (c - u)
        = rfcBdnCountBool (fun j => if u = j then false else true) u (1 + (c - u - 1)) := by
          rw [← hSplit2]
      _ = rfcBdnCountBool (fun j => if u = j then false else true) u 1 +
          rfcBdnCountBool (fun j => if u = j then false else true) (u + 1) (c - u - 1) :=
          rfc_bdn_countBool_split _ u 1 (c - u - 1)
      _ = c - u - 1 := by rw [hMid, hRight, Nat.zero_add]
  have hFull : rfcBdnCountBool (fun j => if u = j then false else true) 0 c = u + (c - u - 1) := by
    calc rfcBdnCountBool (fun j => if u = j then false else true) 0 c
        = rfcBdnCountBool (fun j => if u = j then false else true) 0 (u + (c - u)) := by
          rw [← hSplit1]
      _ = rfcBdnCountBool (fun j => if u = j then false else true) 0 u +
          rfcBdnCountBool (fun j => if u = j then false else true) (0 + u) (c - u) :=
          rfc_bdn_countBool_split _ 0 u (c - u)
      _ = u + rfcBdnCountBool (fun j => if u = j then false else true) u (c - u) := by
          rw [hLeft, Nat.zero_add]
      _ = u + (c - u - 1) := by rw [hTail]
  have hSum : u + (c - u) = c := rfc_bdn_add_sub_cancel_le (Nat.le_of_lt hu)
  calc rfcBdnCountBool (fun j => if u = j then false else true) 0 c
      = u + (c - u - 1) := hFull
    _ = (u + (c - u)) - 1 := (rfc_bdn_add_sub_assoc hSubPos u).symm
    _ = c - 1 := by rw [hSum]

theorem rfc_bdn_countBool_shell_block (u c s : Nat) (hu : u < c) :
    rfcBdnCountBool (fun j => if u * s ≤ j then if j < (u + 1) * s then true else false else false) 0 (c * s) = s := by
  have hSplitC : c * s = u * s + (c - u) * s := by
    rw [← rfc_bdn_add_mul, rfc_bdn_add_sub_cancel_le (Nat.le_of_lt hu)]
  have hSubPos : 1 ≤ c - u := rfc_bdn_sub_pos_of_lt hu
  have hSplitTail : (c - u) * s = s + (c - u - 1) * s := by
    calc (c - u) * s = (1 + (c - u - 1)) * s := by rw [rfc_bdn_add_sub_cancel_le hSubPos]
      _ = 1 * s + (c - u - 1) * s := rfc_bdn_add_mul 1 (c - u - 1) s
      _ = s + (c - u - 1) * s := by rw [Nat.one_mul]
  rw [hSplitC, rfc_bdn_countBool_split]
  have hPre : rfcBdnCountBool (fun j => if u * s ≤ j then if j < (u + 1) * s then true else false else false) 0 (u * s) = 0 := by
    refine rfc_bdn_countBool_all_false _ 0 (u * s) fun j hj => ?_
    rw [Nat.zero_add, if_neg (Nat.not_le_of_gt hj)]
  rw [hPre, Nat.zero_add, Nat.zero_add, hSplitTail, rfc_bdn_countBool_split]
  have hMid : rfcBdnCountBool (fun j => if u * s ≤ j then if j < (u + 1) * s then true else false else false) (u * s) s = s := by
    refine rfc_bdn_countBool_all_true _ (u * s) s fun r hr => ?_
    have hGe : u * s ≤ u * s + r := Nat.le_add_right (u * s) r
    have hLt : u * s + r < (u + 1) * s := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr (u * s)
    rw [if_pos hGe, if_pos hLt]
  have hPost : rfcBdnCountBool (fun j => if u * s ≤ j then if j < (u + 1) * s then true else false else false) (u * s + s) ((c - u - 1) * s) = 0 := by
    refine rfc_bdn_countBool_all_false _ (u * s + s) ((c - u - 1) * s) fun r _ => ?_
    have hGe : (u + 1) * s ≤ u * s + s + r := by
      rw [Nat.succ_mul]; exact Nat.le_add_right (u * s + s) r
    cases Nat.decLe (u * s) (u * s + s + r) with
    | isTrue hL => rw [if_pos hL, if_neg (Nat.not_lt_of_ge hGe)]
    | isFalse hL => rw [if_neg hL]
  rw [hMid, hPost, Nat.add_zero]

theorem rfc_bdn_countBool_interval_unique (s : Nat) :
    ∀ c x, x < c * s →
      rfcBdnCountBool (fun j => if j * s ≤ x then if x < (j + 1) * s then true else false else false) 0 c = 1
  | 0, x, hx => False.elim (Nat.not_lt_zero x (by rw [Nat.zero_mul] at hx; exact hx))
  | k + 1, x, hx => by
    unfold rfcBdnCountBool
    cases Nat.lt_or_ge x (k * s) with
    | inl hxLt =>
      have hNeg : (if k * s ≤ x then if x < (k + 1) * s then true else false else false) = false :=
        if_neg (Nat.not_le_of_gt hxLt)
      rw [Nat.zero_add, hNeg, rfc_bdn_countBool_interval_unique s k x hxLt]
      rfl
    | inr hxGe =>
      have hLast : (if k * s ≤ x then if x < (k + 1) * s then true else false else false) = true := by
        rw [if_pos hxGe, if_pos hx]
      have hPref : rfcBdnCountBool (fun j => if j * s ≤ x then if x < (j + 1) * s then true else false else false) 0 k = 0 := by
        refine rfc_bdn_countBool_all_false _ 0 k fun j hj => ?_
        rw [Nat.zero_add]
        have hNotLt : ¬ (x < (j + 1) * s) :=
          Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right s hj) hxGe)
        cases Nat.decLe (j * s) x with
        | isTrue hL => rw [if_pos hL, if_neg hNotLt]
        | isFalse hL => rw [if_neg hL]
      rw [Nat.zero_add, hLast, hPref]
      rfl

theorem rfc_bdn_cluster_seed_strict_maj (k m : Nat) (u : Fin (paramClusterTotal k m)) :
    0 < paramDeg (paramClusteredGraph k m) u ∧
    paramDeg (paramClusteredGraph k m) u <
      2 * paramVigCount (paramClusteredGraph k m) (paramClusterCoreSeed k m) u := by
  let c := paramClusterCore k m
  let s := paramClusterSpokes k
  let N := paramClusterTotal k m
  let G := paramClusteredGraph k m
  let seed := paramClusterCoreSeed k m
  cases Nat.lt_or_ge u.val c with
  | inl huCore =>
    have hDeg : paramDeg G u = (c - 1) + s := by
      have hCnt := rfc_bdn_countFin_eq_countBool N (fun v => G.adj u v)
        (fun j => paramClusterAdjNat k m u.val j) (fun _ => rfl)
      rw [paramDeg, hCnt]
      change rfcBdnCountBool (fun j => paramClusterAdjNat k m u.val j) 0 (c + c * s) = (c - 1) + s
      rw [rfc_bdn_countBool_split]
      have hCorePart : rfcBdnCountBool (fun j => paramClusterAdjNat k m u.val j) 0 c = c - 1 := by
        rw [rfc_bdn_countBool_congr (fun j => paramClusterAdjNat k m u.val j)
          (fun j => if u.val = j then false else true) 0 c fun j hj => by
            dsimp only
            rw [Nat.zero_add]
            exact rfc_bdn_clusterAdj_core_core k m u.val j huCore hj]
        exact rfc_bdn_countBool_core_neq u.val c huCore
      have hShellPart : rfcBdnCountBool (fun j => paramClusterAdjNat k m u.val j) c (c * s) = s := by
        have hShift : ∀ f : Nat → Bool, rfcBdnCountBool f c (c * s) =
            rfcBdnCountBool (fun r => f (c + r)) 0 (c * s) := by
          intro f
          have hInd : ∀ n, rfcBdnCountBool f c n = rfcBdnCountBool (fun r => f (c + r)) 0 n := by
            intro n
            induction n with
            | zero => rfl
            | succ t ih =>
              change (if f (c + t) then 1 else 0) + rfcBdnCountBool f c t =
                (if f (c + (0 + t)) then 1 else 0) + rfcBdnCountBool (fun r => f (c + r)) 0 t
              rw [Nat.zero_add, ih]
          exact hInd (c * s)
        rw [hShift]
        rw [rfc_bdn_countBool_congr
          (fun r => paramClusterAdjNat k m u.val (c + r))
          (fun r => if u.val * s ≤ r then if r < (u.val + 1) * s then true else false else false) 0 (c * s)
          fun r _ => by
            dsimp only
            rw [Nat.zero_add]
            exact rfc_bdn_clusterAdj_core_shell k m u.val r huCore]
        exact rfc_bdn_countBool_shell_block u.val c s huCore
      rw [Nat.zero_add, hCorePart, hShellPart]
    have hVig : paramVigCount G seed u = c - 1 := by
      have hCnt := rfc_bdn_countFin_eq_countBool N (fun v => G.adj u v && seed v)
        (fun j => paramClusterAdjNat k m u.val j && (if j < c then true else false)) (fun _ => rfl)
      rw [paramVigCount, hCnt]
      change rfcBdnCountBool (fun j => paramClusterAdjNat k m u.val j && (if j < c then true else false)) 0 (c + c * s) = c - 1
      rw [rfc_bdn_countBool_split]
      have hCorePart : rfcBdnCountBool
          (fun j => paramClusterAdjNat k m u.val j && (if j < c then true else false)) 0 c = c - 1 := by
        rw [rfc_bdn_countBool_congr
          (fun j => paramClusterAdjNat k m u.val j && (if j < c then true else false))
          (fun j => if u.val = j then false else true) 0 c fun j hj => by
            dsimp only
            rw [Nat.zero_add, if_pos hj, Bool.and_true]
            exact rfc_bdn_clusterAdj_core_core k m u.val j huCore hj]
        exact rfc_bdn_countBool_core_neq u.val c huCore
      have hShellPart : rfcBdnCountBool
          (fun j => paramClusterAdjNat k m u.val j && (if j < c then true else false)) c (c * s) = 0 :=
        rfc_bdn_countBool_all_false _ c (c * s) fun j _ => by
          rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right c j)), Bool.and_false]
      rw [Nat.zero_add, hCorePart, hShellPart, Nat.add_zero]
    have hDegPos : 0 < (c - 1) + s := Nat.add_pos_right (c - 1) (Nat.zero_lt_succ _)
    have hGt : (c - 1) + s < 2 * (c - 1) := by
      have hSC : s < c - 1 := by
        change k + 2 < (k + m + 4) - 1
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (k + 2))
          (by change k + 3 ≤ k + m + 3; exact Nat.add_le_add_right (Nat.le_add_right k m) 3)
      rw [Nat.two_mul]
      exact Nat.add_lt_add_left hSC (c - 1)
    rw [hDeg, hVig]
    exact ⟨hDegPos, hGt⟩
  | inr huShell =>
    have huLtTot : u.val < c + c * s := u.isLt
    have hxLt : u.val - c < c * s :=
      rfc_bdn_sub_lt_left_of_lt_add huShell huLtTot
    have hDeg : paramDeg G u = 1 := by
      have hCnt := rfc_bdn_countFin_eq_countBool N (fun v => G.adj u v)
        (fun j => paramClusterAdjNat k m u.val j) (fun _ => rfl)
      rw [paramDeg, hCnt]
      change rfcBdnCountBool (fun j => paramClusterAdjNat k m u.val j) 0 (c + c * s) = 1
      rw [rfc_bdn_countBool_split]
      have hCorePart : rfcBdnCountBool (fun j => paramClusterAdjNat k m u.val j) 0 c = 1 := by
        rw [rfc_bdn_countBool_congr (fun j => paramClusterAdjNat k m u.val j)
          (fun j => if j * s ≤ u.val - c then if u.val - c < (j + 1) * s then true else false else false) 0 c
          fun j hj => by
            dsimp only
            rw [Nat.zero_add]
            exact rfc_bdn_clusterAdj_shell_core k m u.val j huShell hj]
        exact rfc_bdn_countBool_interval_unique s c (u.val - c) hxLt
      have hShellPart : rfcBdnCountBool (fun j => paramClusterAdjNat k m u.val j) c (c * s) = 0 :=
        rfc_bdn_countBool_all_false _ c (c * s) fun j _ =>
          rfc_bdn_clusterAdj_shell_shell k m u.val (c + j) huShell (Nat.le_add_right c j)
      rw [Nat.zero_add, hCorePart, hShellPart, Nat.add_zero]
    have hVig : paramVigCount G seed u = 1 := by
      have hCnt := rfc_bdn_countFin_eq_countBool N (fun v => G.adj u v && seed v)
        (fun j => paramClusterAdjNat k m u.val j && (if j < c then true else false)) (fun _ => rfl)
      rw [paramVigCount, hCnt]
      change rfcBdnCountBool (fun j => paramClusterAdjNat k m u.val j && (if j < c then true else false)) 0 (c + c * s) = 1
      rw [rfc_bdn_countBool_split]
      have hCorePart : rfcBdnCountBool
          (fun j => paramClusterAdjNat k m u.val j && (if j < c then true else false)) 0 c = 1 := by
        rw [rfc_bdn_countBool_congr
          (fun j => paramClusterAdjNat k m u.val j && (if j < c then true else false))
          (fun j => if j * s ≤ u.val - c then if u.val - c < (j + 1) * s then true else false else false) 0 c
          fun j hj => by
            dsimp only
            rw [Nat.zero_add, if_pos hj, Bool.and_true]
            exact rfc_bdn_clusterAdj_shell_core k m u.val j huShell hj]
        exact rfc_bdn_countBool_interval_unique s c (u.val - c) hxLt
      have hShellPart : rfcBdnCountBool
          (fun j => paramClusterAdjNat k m u.val j && (if j < c then true else false)) c (c * s) = 0 :=
        rfc_bdn_countBool_all_false _ c (c * s) fun j _ => by
          rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right c j)), Bool.and_false]
      rw [Nat.zero_add, hCorePart, hShellPart, Nat.add_zero]
    rw [hDeg, hVig]
    exact ⟨Nat.zero_lt_one, Nat.lt_succ_self 1⟩

/-- **Parametric Clustered-Graph Minority Nucleation Escape (`parametric_clustered_minority_nucleation_escape`):**
For ALL unbounded `(k, m : Nat)`, in the clustered community graph `paramClusteredGraph k m` of
`N = (k + m + 4) * (k + 3)` vertices:
1. The seeded core `paramClusterCore k m` (`= k + m + 4`) is ALWAYS a strict minority (`≤ N / 3`,
   so fraction `1 / (k + 3) → 0`).
2. Seeding ONLY that strict minority core cascades to `paramAllOne` (`(1, 1)`) in step `1` and stays
   locked at `paramAllOne` forever for ALL `t ≥ 1`. -/
theorem parametric_clustered_minority_nucleation_escape (k m : Nat) :
    let G := paramClusteredGraph k m
    let seed := paramClusterCoreSeed k m
    (3 * paramClusterCore k m ≤ paramClusterTotal k m) ∧
    (rfcBdnCountFin (paramClusterTotal k m) seed = paramClusterCore k m) ∧
    (∀ u, paramMajStep G seed u = true) ∧
    (∀ t u, 1 ≤ t → paramMajOrbit G seed t u = true) := by
  let c := paramClusterCore k m
  let s := paramClusterSpokes k
  let N := paramClusterTotal k m
  let G := paramClusteredGraph k m
  let seed := paramClusterCoreSeed k m
  have hMinority : 3 * c ≤ N := by
    show 3 * c ≤ c + c * (k + 2)
    have h3 : 3 * c = c + c * 2 := by
      calc 3 * c = 2 * c + 1 * c := rfc_bdn_add_mul 2 1 c
        _ = 1 * c + 2 * c := Nat.add_comm (2 * c) (1 * c)
        _ = c + c * 2 := by rw [Nat.one_mul, Nat.mul_comm 2 c]
    rw [h3]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.le_add_left 2 k)) c
  have hSeedCount : rfcBdnCountFin N seed = c := by
    have hCnt := rfc_bdn_countFin_eq_countBool N seed (fun j => if j < c then true else false) (fun _ => rfl)
    rw [hCnt]
    change rfcBdnCountBool (fun j => if j < c then true else false) 0 (c + c * s) = c
    rw [rfc_bdn_countBool_split]
    have hL : rfcBdnCountBool (fun j => if j < c then true else false) 0 c = c :=
      rfc_bdn_countBool_all_true _ 0 c fun j hj => by rw [Nat.zero_add, if_pos hj]
    have hR : rfcBdnCountBool (fun j => if j < c then true else false) c (c * s) = 0 :=
      rfc_bdn_countBool_all_false _ c (c * s) fun j _ =>
        if_neg (Nat.not_lt_of_ge (Nat.le_add_right c j))
    rw [Nat.zero_add, hL, hR, Nat.add_zero]
  have hStep1 : ∀ u, paramMajStep G seed u = true := by
    intro u
    unfold paramMajStep paramMajNextBool
    rw [if_pos (rfc_bdn_cluster_seed_strict_maj k m u).2]
  refine ⟨hMinority, hSeedCount, hStep1, fun t => ?_⟩
  induction t with
  | zero => intro _ h1; exact False.elim (Nat.not_succ_le_zero 0 h1)
  | succ j ih =>
    intro u _
    cases j with
    | zero => exact hStep1 u
    | succ j1 =>
      have hPrev : ∀ v, paramMajOrbit G seed (j1 + 1) v = true :=
        fun v => ih v (Nat.succ_le_succ (Nat.zero_le j1))
      have hVigDeg : paramVigCount G (paramMajOrbit G seed (j1 + 1)) u = paramDeg G u :=
        rfc_bdn_countFin_eq fun v => by rw [hPrev v, Bool.and_true]
      change paramMajNextBool (paramMajOrbit G seed (j1 + 1) u)
        (paramVigCount G (paramMajOrbit G seed (j1 + 1)) u) (paramDeg G u) = true
      rw [hPrev u, hVigDeg]
      unfold paramMajNextBool
      have hPos := (rfc_bdn_cluster_seed_strict_maj k m u).1
      have hGt : paramDeg G u < 2 * paramDeg G u := by
        rw [Nat.two_mul]; exact Nat.lt_add_of_pos_left hPos
      rw [if_pos hGt]

/-- Delayed majority observation trajectory: during holding burst `t < dur`, nodes are seeded with
`seed`; afterward, nodes update via majority of effective neighbor reinforcement `cur v && delayed v`,
combining current state with lag-`delay` neighbor memory (reading `false` prior to `delay`). -/
def delayedEffState {n : Nat} (hist : Nat → (Fin n → Bool)) (delay t : Nat) (v : Fin n) : Bool :=
  hist t v && (if delay ≤ t then hist (t - delay) v else false)

def delayedMajStep {n : Nat} (G : ParamGraph n) (hist : Nat → (Fin n → Bool)) (delay t : Nat)
    (u : Fin n) : Bool :=
  paramMajNextBool (hist t u) (paramVigCount G (delayedEffState hist delay t) u) (paramDeg G u)

def delayedMajHist {n : Nat} (G : ParamGraph n) (seed : Fin n → Bool) (dur delay : Nat) :
    Nat → (Nat → (Fin n → Bool))
  | 0 => fun _ => if 0 < dur then seed else paramAllZero
  | k + 1 =>
    let prev := delayedMajHist G seed dur delay k
    fun t =>
      if t ≤ k then prev t
      else if t < dur then seed
      else delayedMajStep G prev delay k

def delayedMajBurstOrbit {n : Nat} (G : ParamGraph n) (seed : Fin n → Bool) (dur delay : Nat)
    (t : Nat) : Fin n → Bool :=
  delayedMajHist G seed dur delay t t

theorem rfc_bdn_delayedMajHist_step_eq {n : Nat} (G : ParamGraph n) (seed : Fin n → Bool)
    (dur delay k s : Nat) (h : s ≤ k) :
    delayedMajHist G seed dur delay (k + 1) s = delayedMajHist G seed dur delay k s := by
  change (if s ≤ k then delayedMajHist G seed dur delay k s
    else if s < dur then seed else delayedMajStep G (delayedMajHist G seed dur delay k) delay k) =
    delayedMajHist G seed dur delay k s
  rw [if_pos h]

theorem rfc_bdn_delayedMajHist_add_eq {n : Nat} (G : ParamGraph n) (seed : Fin n → Bool)
    (dur delay k s d : Nat) (h : s ≤ k) :
    delayedMajHist G seed dur delay (k + d) s = delayedMajHist G seed dur delay k s := by
  induction d with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc k m 1, rfc_bdn_delayedMajHist_step_eq G seed dur delay (k + m) s
      (Nat.le_trans h (Nat.le_add_right k m)), ih]

theorem rfc_bdn_delayedMajHist_eq {n : Nat} (G : ParamGraph n) (seed : Fin n → Bool)
    (dur delay k s : Nat) (h : s ≤ k) :
    delayedMajHist G seed dur delay k s = delayedMajBurstOrbit G seed dur delay s := by
  have hSplit : k = s + (k - s) := (rfc_bdn_add_sub_cancel_le h).symm
  rw [hSplit, rfc_bdn_delayedMajHist_add_eq G seed dur delay s s (k - s) (Nat.le_refl s)]
  rfl

theorem rfc_bdn_delayedMajBurstOrbit_zero {n : Nat} (G : ParamGraph n) (seed : Fin n → Bool)
    (dur delay : Nat) :
    delayedMajBurstOrbit G seed dur delay 0 = if 0 < dur then seed else paramAllZero := rfl

theorem rfc_bdn_delayedMajBurstOrbit_succ {n : Nat} (G : ParamGraph n) (seed : Fin n → Bool)
    (dur delay j : Nat) :
    delayedMajBurstOrbit G seed dur delay (j + 1) =
      if j + 1 < dur then seed
      else delayedMajStep G (delayedMajHist G seed dur delay j) delay j := by
  change (if j + 1 ≤ j then delayedMajHist G seed dur delay j (j + 1)
    else if j + 1 < dur then seed
    else delayedMajStep G (delayedMajHist G seed dur delay j) delay j) =
    (if j + 1 < dur then seed else delayedMajStep G (delayedMajHist G seed dur delay j) delay j)
  rw [if_neg (Nat.not_le_of_gt (Nat.lt_succ_self j))]

/-- **Delay-Induced Nucleation Hysteresis Wall (`delay_induced_nucleation_hysteresis_wall`):**
On `paramClusteredGraph k m` under non-Markovian delay `delay ≥ 1`:
1. A 1-step transient burst (`dur = 1 < delay + 1`) collapses to `paramAllZero` `(0,0)` for ALL
   `t ≥ 1` (since delayed reinforcement has not yet arrived at step `0`).
2. Sustaining the SAME strict-minority seed for `dur = delay + 1` steps locks into `paramAllOne`
   `(1,1)` at step `delay + 1` and for ALL `t ≥ delay + 1`, demonstrating temporal barrier
   inflation and hysteresis induced by feedback delay. -/
theorem delay_induced_nucleation_hysteresis_wall (k m delay : Nat) (hDelay : 1 ≤ delay) :
    let G := paramClusteredGraph k m
    let seed := paramClusterCoreSeed k m
    (∀ t u, 1 ≤ t → delayedMajBurstOrbit G seed 1 delay t u = false) ∧
    (∀ u, delayedMajBurstOrbit G seed (delay + 1) delay delay u = seed u) ∧
    (∀ t u, delay + 1 ≤ t → delayedMajBurstOrbit G seed (delay + 1) delay t u = true) := by
  let G := paramClusteredGraph k m
  let seed := paramClusterCoreSeed k m
  have hFade : ∀ t u, 1 ≤ t → delayedMajBurstOrbit G seed 1 delay t u = false := by
    intro t
    induction t with
    | zero => intro _ h1; exact False.elim (Nat.not_succ_le_zero 0 h1)
    | succ j ih =>
      intro u _
      rw [rfc_bdn_delayedMajBurstOrbit_succ,
        if_neg (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le j)))]
      cases j with
      | zero =>
        unfold delayedMajStep delayedEffState
        have hVig0 : paramVigCount G
            (fun v => delayedMajHist G seed 1 delay 0 0 v &&
              (if delay ≤ 0 then delayedMajHist G seed 1 delay 0 (0 - delay) v else false)) u = 0 :=
          rfc_bdn_countFin_zero fun v => by
            dsimp only
            rw [if_neg (Nat.not_le_of_gt hDelay), Bool.and_false, Bool.and_false]
        change paramMajNextBool (delayedMajHist G seed 1 delay 0 0 u)
          (paramVigCount G (fun v => delayedMajHist G seed 1 delay 0 0 v &&
            (if delay ≤ 0 then delayedMajHist G seed 1 delay 0 (0 - delay) v else false)) u)
          (paramDeg G u) = false
        unfold paramMajNextBool
        rw [hVig0, Nat.mul_zero, if_neg (Nat.not_lt_zero (paramDeg G u)),
          if_pos (rfc_bdn_cluster_seed_strict_maj k m u).1]
      | succ j1 =>
        have hPrevFalse : ∀ v, delayedMajHist G seed 1 delay (j1 + 1) (j1 + 1) v = false := by
          intro v
          exact ih v (Nat.succ_le_succ (Nat.zero_le j1))
        unfold delayedMajStep delayedEffState
        have hVig0 : paramVigCount G
            (fun v => delayedMajHist G seed 1 delay (j1 + 1) (j1 + 1) v &&
              (if delay ≤ j1 + 1 then delayedMajHist G seed 1 delay (j1 + 1) (j1 + 1 - delay) v else false)) u = 0 :=
          rfc_bdn_countFin_zero fun v => by
            dsimp only
            rw [hPrevFalse v, Bool.false_and, Bool.and_false]
        change paramMajNextBool (delayedMajHist G seed 1 delay (j1 + 1) (j1 + 1) u)
          (paramVigCount G (fun v => delayedMajHist G seed 1 delay (j1 + 1) (j1 + 1) v &&
            (if delay ≤ j1 + 1 then delayedMajHist G seed 1 delay (j1 + 1) (j1 + 1 - delay) v else false)) u)
          (paramDeg G u) = false
        unfold paramMajNextBool
        rw [hPrevFalse u, hVig0, Nat.mul_zero, if_neg (Nat.not_lt_zero (paramDeg G u)),
          if_pos (rfc_bdn_cluster_seed_strict_maj k m u).1]
  have hHold : ∀ t, t ≤ delay → ∀ u, delayedMajBurstOrbit G seed (delay + 1) delay t u = seed u := by
    intro t ht u
    cases t with
    | zero =>
      rw [rfc_bdn_delayedMajBurstOrbit_zero, if_pos (Nat.zero_lt_succ delay)]
    | succ t1 =>
      rw [rfc_bdn_delayedMajBurstOrbit_succ, if_pos (Nat.lt_succ_of_le ht)]
  have hLockStrong : ∀ n t u, t ≤ n → delay + 1 ≤ t →
      delayedMajBurstOrbit G seed (delay + 1) delay t u = true := by
    intro n
    induction n with
    | zero =>
      intro t u ht0 hGe
      have h0 : t = 0 := Nat.eq_zero_of_le_zero ht0
      rw [h0] at hGe
      exact False.elim (Nat.not_succ_le_zero delay hGe)
    | succ bound ih =>
      intro t u htm hGe
      cases t with
      | zero => exact False.elim (Nat.not_succ_le_zero delay hGe)
      | succ j =>
        have hPrevGe : delay ≤ j := Nat.le_of_succ_le_succ hGe
        have hjLe : j ≤ bound := Nat.le_of_succ_le_succ htm
        rw [rfc_bdn_delayedMajBurstOrbit_succ, if_neg (Nat.not_lt_of_ge hGe)]
        have hEff : ∀ v, seed v = true →
            delayedEffState (delayedMajHist G seed (delay + 1) delay j) delay j v = true := by
          intro v hvSeed
          unfold delayedEffState
          have hCur : delayedMajHist G seed (delay + 1) delay j j v = true := by
            cases Nat.lt_or_eq_of_le hPrevGe with
            | inl hjGt => exact ih j v hjLe hjGt
            | inr hjEq =>
              change delayedMajBurstOrbit G seed (delay + 1) delay j v = true
              rw [← hjEq, hHold delay (Nat.le_refl delay) v, hvSeed]
          have hLag : (if delay ≤ j then delayedMajHist G seed (delay + 1) delay j (j - delay) v else false) = true := by
            rw [if_pos hPrevGe, rfc_bdn_delayedMajHist_eq G seed (delay + 1) delay j (j - delay) (Nat.sub_le j delay)]
            cases Nat.lt_or_ge (j - delay) (delay + 1) with
            | inl hLagLt => rw [hHold (j - delay) (Nat.le_of_lt_succ hLagLt) v, hvSeed]
            | inr hLagGe => exact ih (j - delay) v (Nat.le_trans (Nat.sub_le j delay) hjLe) hLagGe
          rw [hCur, hLag]; rfl
        have hVigGe : paramVigCount G seed u ≤
            paramVigCount G (delayedEffState (delayedMajHist G seed (delay + 1) delay j) delay j) u :=
          rfc_bdn_countFin_mono fun v hAnd => by
            cases hAdj : G.adj u v with
            | false => rw [hAdj, Bool.false_and] at hAnd; exact False.elim (Bool.noConfusion hAnd)
            | true =>
              cases hs : seed v with
              | false => rw [hs, Bool.and_false] at hAnd; exact False.elim (Bool.noConfusion hAnd)
              | true => rw [hEff v hs]; rfl
        have hDegLt : paramDeg G u <
            2 * paramVigCount G (delayedEffState (delayedMajHist G seed (delay + 1) delay j) delay j) u :=
          Nat.lt_of_lt_of_le (rfc_bdn_cluster_seed_strict_maj k m u).2 (Nat.mul_le_mul_left 2 hVigGe)
        unfold delayedMajStep paramMajNextBool
        rw [if_pos hDegLt]
  have hLock : ∀ t u, delay + 1 ≤ t → delayedMajBurstOrbit G seed (delay + 1) delay t u = true :=
    fun t u hGe => hLockStrong t t u (Nat.le_refl t) hGe
  exact ⟨hFade, hHold delay (Nat.le_refl delay), hLock⟩

/-! ## Part 4: Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Prefix extractor for blanket/delay/nucleation persistence traces. -/
def rfcBdnPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: rfcBdnPrefix n (fun k => tr (k + 1))

def rfcBdnDelayedCollapse (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem rfc_bdn_prefix_delayed_eq (T : Nat) :
    rfcBdnPrefix T (fun _ => true) = rfcBdnPrefix T (rfcBdnDelayedCollapse T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : rfcBdnDelayedCollapse (k + 1) 0 = true := rfl
    have hTail : (fun m => rfcBdnDelayedCollapse (k + 1) (m + 1)) = rfcBdnDelayedCollapse k := rfl
    show true :: rfcBdnPrefix k (fun _ => true) =
      rfcBdnDelayedCollapse (k + 1) 0 :: rfcBdnPrefix k (fun m => rfcBdnDelayedCollapse (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem rfc_bdn_delayed_at_self (T : Nat) : rfcBdnDelayedCollapse T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

/-- **Model–World Boundary (`验 ⊭`) for Item 12:**
Finite passing prefixes of length `T` never certify eternal blanket integrity, delay headroom, or
nucleated basin permanence against post-prefix collapse (`agree_refutes_exact_classifier`). -/
theorem item12_blanket_delay_prefix_noncertification (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => rfcBdnPrefix T a = rfcBdnPrefix T b) cert) :
    ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true))) :=
  (agree_refutes_exact_classifier (Agree := fun a b => rfcBdnPrefix T a = rfcBdnPrefix T b)
    (TailProp := fun tr => ∀ n, tr n = true)
    (rfc_bdn_prefix_delayed_eq T)
    (fun _ => rfl)
    (fun hAll => Bool.noConfusion ((rfc_bdn_delayed_at_self T).symm.trans (hAll T)))
    cert hClosed).2.2

/-- **Evaluative Boundary (`独 ⊭`) for Item 12:**
Blanket geometry, delay stability, and nucleation dynamics never entail a normative choice
(`Independent.cannot_entail`). -/
theorem item12_blanket_delay_cannot_entail_normative {D V : Type}
    (dynLaw : D → V → Prop) (ind : Independent dynLaw)
    {Target : V → Prop} {d : D} {v : V} (holds : dynLaw d v)
    {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', dynLaw d' v' → Target v') :=
  ind.cannot_entail holds fails

end Item12BlanketDelayNucleation

end RemainingFormalClosures
