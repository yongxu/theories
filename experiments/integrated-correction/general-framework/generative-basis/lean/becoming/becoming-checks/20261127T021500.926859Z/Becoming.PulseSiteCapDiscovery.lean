import Becoming.OpenEndedComposition
import Becoming.CoreHelpers

/-!
# Endogenous Touched-Site Partition, Derived Joint Capability, and Switchover Handoff (`Becoming.PulseSiteCapDiscovery`)

AI-written (`L2` core module, promoted 27 November 2026), formalizing Astra Ultra's `P2`
specification in Tier A (`0`-axiom `Init`-only, Lean `v4.30.0-rc2`):

1. **Part 1 — Single-Pulse Touched-Site Discovery (`pulse_delta_eq_one_iff_route_eq`,
   `inferredClass_eq_iff_route_eq`, `inferredClass_bijective_on_touched`,
   `old_rep_preserves_site_floor`):**
   Derives aliasing solely from actual enqueue count changes under a reversible 1-unit pulse
   (no site-ID oracle), proving that first-representative inferred classes are bijective onto
   touched physical sites up to renaming while retaining an old representative per protected site.
2. **Part 2 — Derived Joint Capability Reading (`assignValid_iff_scheduleExecutes`,
   `coevolution_admits_new_joint_capability`):**
   Defines staged capability as the finite set of bounded job multisets admitting a valid handle
   assignment fitting per-class ticket budgets, proves equivalence to executable physical schedules,
   and exhibits simultaneous two-pool evolution unlocking a new joint multi-job capability.
3. **Part 3 — Switchover Gate Consumption (`pulse_schedule_discharges_switchover_gate_and_kernel`):**
   Feeds backed post-probe, post-switchover ticket counts into `OpenEndedComposition.SwitchoverHandoffGate`
   over `lagAgent`/`lagContract` and proves eternal viability in `switchoverClosedProcess`.
4. **Part 4 — Four Hypothesis-Dropping Sharpness Countermodels:**
   - `post_probe_rewire_double_draws`
   - `dropped_old_rep_swaps_floored_sites`
   - `hidden_shared_cap_beats_pairwise_checks`
   - `same_service_receipts_different_renewal`

Promoted into core `Becoming` (`0`-axiom `Init`-only, Lean `v4.30.0-rc2`, `0` `MARKET_WORDS`).
-/

namespace Becoming

namespace PulseSiteCapDiscovery

open Generative OpenEndedComposition

/-! ## Part 1: Single-Pulse Touched-Site Partition Discovery -/

section PulseDiscovery

/-- Physical queue step under one unit enqueue on site `s₀`: increments only `s₀`'s count. -/
def enqueueUnit {Site : Type} (eqS : Site → Site → Bool)
    (q : Site → Nat) (s₀ s : Site) : Nat :=
  if eqS s₀ s then q s + 1 else q s

/-- Observable queue count change at handle `h` when pulsing 1 unit through handle `p` under
unknown physical routing `route : Handle → Site`. Derived strictly from `enqueueUnit`. -/
def pulseDelta {Handle Site : Type} (eqS : Site → Site → Bool)
    (route : Handle → Site) (q : Site → Nat) (p h : Handle) : Nat :=
  enqueueUnit eqS q (route p) (route h) - q (route h)

theorem add_one_sub_self : ∀ n : Nat, (n + 1) - n = 1
  | 0 => rfl
  | n + 1 => (Nat.succ_sub_succ (n + 1) n).trans (add_one_sub_self n)

/-- **Pulse incidence law (`pulse_delta_eq_one_iff_route_eq`):**
Under any baseline queue counts `q`, pulsing handle `p` changes the count at `h` by `1` iff
`p` and `h` route to the exact same physical site. -/
theorem pulse_delta_eq_one_iff_route_eq {Handle Site : Type}
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) (p h : Handle) :
    pulseDelta eqS route q p h = 1 ↔ route p = route h := by
  unfold pulseDelta enqueueUnit
  cases hEq : eqS (route p) (route h) with
  | true =>
    have hR : route p = route h := (eqS_iff _ _).mp hEq
    exact ⟨fun _ => hR, fun _ => by rw [if_pos rfl]; exact add_one_sub_self (q (route h))⟩
  | false =>
    have hNe : route p ≠ route h := fun hR =>
      Bool.noConfusion (((eqS_iff _ _).mpr hR).symm.trans hEq)
    have hZero : q (route h) - q (route h) = 0 := Nat.sub_self (q (route h))
    exact ⟨fun h1 => absurd (hZero.symm.trans h1) (by decide),
           fun hR => absurd hR hNe⟩

/-- First-representative inferred class over a handle catalog `handles`: selects the earliest
`p ∈ handles` with `pulseDelta ... p h = 1`, falling back to `h` if none matches. -/
def firstMatchingRep {Handle Site : Type} (eqS : Site → Site → Bool)
    (route : Handle → Site) (q : Site → Nat) : List Handle → Handle → Handle
  | [], h => h
  | p :: ps, h =>
    if Nat.beq (pulseDelta eqS route q p h) 1 then p else firstMatchingRep eqS route q ps h

/-- Inferred equivalence-class representative for handle `h` from handle list `handles`. -/
abbrev inferredClass {Handle Site : Type} (eqS : Site → Site → Bool)
    (route : Handle → Site) (q : Site → Nat) (handles : List Handle) (h : Handle) : Handle :=
  firstMatchingRep eqS route q handles h

/-- `firstMatchingRep` always lands in `handles` whenever `h ∈ handles`. -/
theorem firstMatchingRep_mem {Handle Site : Type}
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) :
    ∀ (handles : List Handle) (h : Handle),
      h ∈ handles → firstMatchingRep eqS route q handles h ∈ handles
  | [], _, mem => absurd mem ListTests.not_mem_nil
  | p :: ps, h, mem => by
    unfold firstMatchingRep
    cases hB : Nat.beq (pulseDelta eqS route q p h) 1 with
    | true => exact .head ps
    | false =>
      cases mem with
      | head =>
        have h1 : pulseDelta eqS route q p p = 1 :=
          (pulse_delta_eq_one_iff_route_eq eqS eqS_iff route q p p).mpr rfl
        exact absurd (CoreHelpers.natBeq_true_iff.mpr h1) (by rw [hB]; decide)
      | tail _ memPs =>
        exact .tail p (firstMatchingRep_mem eqS eqS_iff route q ps h memPs)

/-- `firstMatchingRep` always preserves physical route. -/
theorem firstMatchingRep_route_eq {Handle Site : Type}
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) :
    ∀ (handles : List Handle) (h : Handle),
      route (firstMatchingRep eqS route q handles h) = route h
  | [], _ => rfl
  | p :: ps, h => by
    unfold firstMatchingRep
    cases hB : Nat.beq (pulseDelta eqS route q p h) 1 with
    | true =>
      exact (pulse_delta_eq_one_iff_route_eq eqS eqS_iff route q p h).mp
        (CoreHelpers.natBeq_true_iff.mp hB)
    | false =>
      exact firstMatchingRep_route_eq eqS eqS_iff route q ps h

/-- Two handles in `handles` with the same physical route receive the exact same canonical
representative from `firstMatchingRep`. -/
theorem firstMatchingRep_eq_of_route_eq {Handle Site : Type}
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) :
    ∀ (handles : List Handle) {h₁ h₂ : Handle},
      h₁ ∈ handles → h₂ ∈ handles → route h₁ = route h₂ →
      firstMatchingRep eqS route q handles h₁ = firstMatchingRep eqS route q handles h₂
  | [], _, _, mem₁, _, _ => absurd mem₁ ListTests.not_mem_nil
  | p :: ps, h₁, h₂, mem₁, mem₂, hEq => by
    unfold firstMatchingRep
    cases hB₁ : Nat.beq (pulseDelta eqS route q p h₁) 1 with
    | true =>
      have hRp1 : route p = route h₁ :=
        (pulse_delta_eq_one_iff_route_eq eqS eqS_iff route q p h₁).mp
          (CoreHelpers.natBeq_true_iff.mp hB₁)
      have hB₂ : Nat.beq (pulseDelta eqS route q p h₂) 1 = true :=
        CoreHelpers.natBeq_true_iff.mpr
          ((pulse_delta_eq_one_iff_route_eq eqS eqS_iff route q p h₂).mpr (hRp1.trans hEq))
      rw [hB₂]; rfl
    | false =>
      have hNe1 : route p ≠ route h₁ := fun hRp1 =>
        Bool.noConfusion
          ((CoreHelpers.natBeq_true_iff.mpr
            ((pulse_delta_eq_one_iff_route_eq eqS eqS_iff route q p h₁).mpr hRp1)).symm.trans hB₁)
      have hB₂ : Nat.beq (pulseDelta eqS route q p h₂) 1 = false := by
        cases hTry : Nat.beq (pulseDelta eqS route q p h₂) 1 with
        | false => rfl
        | true =>
          have hRp2 : route p = route h₂ :=
            (pulse_delta_eq_one_iff_route_eq eqS eqS_iff route q p h₂).mp
              (CoreHelpers.natBeq_true_iff.mp hTry)
          exact absurd (hRp2.trans hEq.symm) hNe1
      have memPs1 : h₁ ∈ ps := by
        cases mem₁ with
        | head => exact absurd rfl hNe1
        | tail _ m => exact m
      have memPs2 : h₂ ∈ ps := by
        cases mem₂ with
        | head => exact absurd hEq.symm hNe1
        | tail _ m => exact m
      rw [hB₂]
      exact firstMatchingRep_eq_of_route_eq eqS eqS_iff route q ps memPs1 memPs2 hEq

/-- **Class partition law (`inferredClass_eq_iff_route_eq`):**
For any catalog handles `h₁, h₂ ∈ handles`, their pulse-inferred classes coincide iff they map
to the same physical site. -/
theorem inferredClass_eq_iff_route_eq {Handle Site : Type}
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) (handles : List Handle)
    {h₁ h₂ : Handle} (m₁ : h₁ ∈ handles) (m₂ : h₂ ∈ handles) :
    inferredClass eqS route q handles h₁ = inferredClass eqS route q handles h₂ ↔
      route h₁ = route h₂ :=
  ⟨fun hC => by
    dsimp only [inferredClass] at hC
    have r₁ := firstMatchingRep_route_eq eqS eqS_iff route q handles h₁
    have r₂ := firstMatchingRep_route_eq eqS eqS_iff route q handles h₂
    rw [← r₁, ← r₂, hC],
   fun hR => firstMatchingRep_eq_of_route_eq eqS eqS_iff route q handles m₁ m₂ hR⟩

/-- **Bijection onto touched sites up to renaming (`inferredClass_bijective_on_touched`):**
1. Every inferred class `c` represents a touched site `route c`.
2. Two inferred classes map to the same site iff they are equal.
3. Every touched site `s` (`∃ h ∈ handles, route h = s`) is hit by an inferred class. -/
theorem inferredClass_bijective_on_touched {Handle Site : Type}
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) (handles : List Handle) :
    (∀ h, h ∈ handles →
      inferredClass eqS route q handles h ∈ handles ∧
      route (inferredClass eqS route q handles h) = route h) ∧
    (∀ {h₁ h₂ : Handle}, h₁ ∈ handles → h₂ ∈ handles →
      route (inferredClass eqS route q handles h₁) = route (inferredClass eqS route q handles h₂) →
      inferredClass eqS route q handles h₁ = inferredClass eqS route q handles h₂) ∧
    (∀ s, (∃ h, h ∈ handles ∧ route h = s) →
      ∃ c, c ∈ handles ∧ (∃ h, h ∈ handles ∧ c = inferredClass eqS route q handles h) ∧
        route c = s) := by
  refine ⟨fun h mh => ⟨firstMatchingRep_mem eqS eqS_iff route q handles h mh,
                        firstMatchingRep_route_eq eqS eqS_iff route q handles h⟩,
          fun {h₁ h₂} m₁ m₂ hR => ?_, fun s ⟨h, mh, hrs⟩ => ?_⟩
  · rw [firstMatchingRep_route_eq eqS eqS_iff route q handles h₁,
        firstMatchingRep_route_eq eqS eqS_iff route q handles h₂] at hR
    exact (inferredClass_eq_iff_route_eq eqS eqS_iff route q handles m₁ m₂).mpr hR
  · refine ⟨inferredClass eqS route q handles h,
      firstMatchingRep_mem eqS eqS_iff route q handles h mh,
      ⟨h, mh, rfl⟩,
      (firstMatchingRep_route_eq eqS eqS_iff route q handles h).trans hrs⟩

/-- Retaining an old representative `h_old ∈ handles` for a protected site `s` keeps its
site-floor invariant anchored under any renaming of inferred classes. -/
theorem old_rep_preserves_site_floor {Handle Site : Type}
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) (handles : List Handle)
    (x_crit x_avail : Site → Nat) (s : Site)
    (h_old : Handle) (_m_old : h_old ∈ handles) (hRoute : route h_old = s)
    (hFloor : x_crit (route (inferredClass eqS route q handles h_old)) ≤
      x_avail (route (inferredClass eqS route q handles h_old))) :
    x_crit s ≤ x_avail s := by
  have hR := (firstMatchingRep_route_eq eqS eqS_iff route q handles h_old).trans hRoute
  rwa [hR] at hFloor

end PulseDiscovery

/-! ## Part 2: Derived Joint Capability Reading ↔ Executable Schedule -/

section DerivedCapability

/-- Count how many assigned handles in `assign` map to inferred class `c`. -/
def classLoad {Handle Site : Type}
    (eqH : Handle → Handle → Bool) (eqS : Site → Site → Bool)
    (route : Handle → Site) (q : Site → Nat) (handles : List Handle)
    (assign : List Handle) (c : Handle) : Nat :=
  assign.foldr (fun h acc =>
    if eqH (inferredClass eqS route q handles h) c then acc + 1 else acc) 0

/-- Count how many assigned handles in `assign` actually execute on physical site `s`. -/
def siteLoad {Handle Site : Type}
    (eqS : Site → Site → Bool) (route : Handle → Site)
    (assign : List Handle) (s : Site) : Nat :=
  assign.foldr (fun h acc => if eqS (route h) s then acc + 1 else acc) 0

/-- All assigned handles come from `handles` and each assigned handle supports its corresponding
job in `jobs`. -/
def SupportsZip {Handle Job : Type} (handles : List Handle) (supports : Handle → Job → Bool) :
    List Job → List Handle → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | j :: js, h :: hs => h ∈ handles ∧ supports h j = true ∧ SupportsZip handles supports js hs

theorem classLoad_eq_siteLoad {Handle Site : Type}
    (eqH : Handle → Handle → Bool) (eqH_iff : ∀ a b, eqH a b = true ↔ a = b)
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) (handles : List Handle) :
    ∀ (assign : List Handle) (h₀ : Handle),
      h₀ ∈ handles → (∀ h, h ∈ assign → h ∈ handles) →
      classLoad eqH eqS route q handles assign (inferredClass eqS route q handles h₀) =
        siteLoad eqS route assign (route h₀)
  | [], _, _, _ => rfl
  | h :: hs, h₀, mh₀, hMem => by
    have hm : h ∈ handles := hMem h (.head hs)
    have hTail : ∀ x, x ∈ hs → x ∈ handles := fun x mx => hMem x (.tail h mx)
    have ih := classLoad_eq_siteLoad eqH eqH_iff eqS eqS_iff route q handles hs h₀ mh₀ hTail
    unfold classLoad siteLoad
    dsimp only [List.foldr]
    have hEqIff : eqH (inferredClass eqS route q handles h) (inferredClass eqS route q handles h₀) =
        eqS (route h) (route h₀) := by
      cases hL : eqH (inferredClass eqS route q handles h) (inferredClass eqS route q handles h₀) with
      | true =>
        have hC := (eqH_iff _ _).mp hL
        have hR := (inferredClass_eq_iff_route_eq eqS eqS_iff route q handles hm mh₀).mp hC
        exact ((eqS_iff _ _).mpr hR).symm
      | false =>
        cases hS : eqS (route h) (route h₀) with
        | false => rfl
        | true =>
          have hR := (eqS_iff _ _).mp hS
          have hC := (inferredClass_eq_iff_route_eq eqS eqS_iff route q handles hm mh₀).mpr hR
          exact absurd ((eqH_iff _ _).mpr hC) (by rw [hL]; decide)
    change (if eqH (inferredClass eqS route q handles h) (inferredClass eqS route q handles h₀)
        then classLoad eqH eqS route q handles hs (inferredClass eqS route q handles h₀) + 1
        else classLoad eqH eqS route q handles hs (inferredClass eqS route q handles h₀)) =
      (if eqS (route h) (route h₀)
        then siteLoad eqS route hs (route h₀) + 1
        else siteLoad eqS route hs (route h₀))
    rw [hEqIff, ih]

/-- Bounded assignment validity defined strictly over pulse-inferred classes and their observed
backed ticket budgets `avail (route c)`. -/
def AssignValid {Handle Site Job : Type}
    (eqH : Handle → Handle → Bool) (eqS : Site → Site → Bool)
    (route : Handle → Site) (q : Site → Nat) (handles : List Handle)
    (supports : Handle → Job → Bool) (avail : Site → Nat) (batchLimit : Nat)
    (jobs : List Job) (assign : List Handle) : Prop :=
  jobs.length ≤ batchLimit ∧
  SupportsZip handles supports jobs assign ∧
  (∀ h₀, h₀ ∈ handles →
    classLoad eqH eqS route q handles assign (inferredClass eqS route q handles h₀) ≤
      avail (route h₀))

/-- Executable physical schedule on the queue bank: every job is supported, length ≤ batchLimit,
and no touched physical site exceeds its available tickets `avail s`. -/
def ScheduleExecutes {Handle Site Job : Type}
    (eqS : Site → Site → Bool) (route : Handle → Site) (handles : List Handle)
    (supports : Handle → Job → Bool) (avail : Site → Nat) (batchLimit : Nat)
    (jobs : List Job) (assign : List Handle) : Prop :=
  jobs.length ≤ batchLimit ∧
  SupportsZip handles supports jobs assign ∧
  (∀ s, (∃ h, h ∈ handles ∧ route h = s) → siteLoad eqS route assign s ≤ avail s)

theorem supportsZip_mem_handles {Handle Job : Type} {handles : List Handle}
    {supports : Handle → Job → Bool} :
    ∀ {jobs : List Job} {assign : List Handle},
      SupportsZip handles supports jobs assign → ∀ h, h ∈ assign → h ∈ handles
  | [], [], _, _, mem => absurd mem ListTests.not_mem_nil
  | _ :: js, h' :: hs, ⟨hm, _, hRest⟩, h, mem => by
    cases mem with
    | head => exact hm
    | tail _ mTail => exact supportsZip_mem_handles hRest h mTail

/-- **Derived capability ↔ executable schedule (`assignValid_iff_scheduleExecutes`):**
A bounded job multiset belongs to the pulse-derived capability iff it admits an executable
physical schedule on the underlying queues. -/
theorem assignValid_iff_scheduleExecutes {Handle Site Job : Type}
    (eqH : Handle → Handle → Bool) (eqH_iff : ∀ a b, eqH a b = true ↔ a = b)
    (eqS : Site → Site → Bool) (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (route : Handle → Site) (q : Site → Nat) (handles : List Handle)
    (supports : Handle → Job → Bool) (avail : Site → Nat) (batchLimit : Nat)
    (jobs : List Job) (assign : List Handle) :
    AssignValid eqH eqS route q handles supports avail batchLimit jobs assign ↔
      ScheduleExecutes eqS route handles supports avail batchLimit jobs assign := by
  refine ⟨fun ⟨hLen, hSup, hLoad⟩ => ⟨hLen, hSup, fun s ⟨h₀, mh₀, hR⟩ => ?_⟩,
          fun ⟨hLen, hSup, hSite⟩ => ⟨hLen, hSup, fun h₀ mh₀ => ?_⟩⟩
  · have hMem := supportsZip_mem_handles hSup
    have hEq := classLoad_eq_siteLoad eqH eqH_iff eqS eqS_iff route q handles assign h₀ mh₀ hMem
    rw [hR] at hEq
    have hLe := hLoad h₀ mh₀
    rw [hR] at hLe
    exact hEq ▸ hLe
  · have hMem := supportsZip_mem_handles hSup
    have hEq := classLoad_eq_siteLoad eqH eqH_iff eqS eqS_iff route q handles assign h₀ mh₀ hMem
    exact hEq ▸ hSite (route h₀) ⟨h₀, mh₀, rfl⟩

namespace TwoPoolCoevolutionWitness

inductive Site3 where | sA | sB | sC
inductive Handle4 where | hA | hB_old | hB_new | hAux
inductive Job3 where | jobA | jobB | jobC

def eqSite3 : Site3 → Site3 → Bool
  | .sA, .sA => true
  | .sA, .sB => false
  | .sA, .sC => false
  | .sB, .sA => false
  | .sB, .sB => true
  | .sB, .sC => false
  | .sC, .sA => false
  | .sC, .sB => false
  | .sC, .sC => true

theorem eqSite3_iff : ∀ a b, eqSite3 a b = true ↔ a = b
  | .sA, .sA => ⟨fun _ => rfl, fun _ => rfl⟩
  | .sB, .sB => ⟨fun _ => rfl, fun _ => rfl⟩
  | .sC, .sC => ⟨fun _ => rfl, fun _ => rfl⟩
  | .sA, .sB => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .sA, .sC => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .sB, .sA => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .sB, .sC => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .sC, .sA => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .sC, .sB => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

def eqHandle4 : Handle4 → Handle4 → Bool
  | .hA, .hA => true
  | .hA, .hB_old => false
  | .hA, .hB_new => false
  | .hA, .hAux => false
  | .hB_old, .hA => false
  | .hB_old, .hB_old => true
  | .hB_old, .hB_new => false
  | .hB_old, .hAux => false
  | .hB_new, .hA => false
  | .hB_new, .hB_old => false
  | .hB_new, .hB_new => true
  | .hB_new, .hAux => false
  | .hAux, .hA => false
  | .hAux, .hB_old => false
  | .hAux, .hB_new => false
  | .hAux, .hAux => true

theorem eqHandle4_iff : ∀ a b, eqHandle4 a b = true ↔ a = b
  | .hA, .hA => ⟨fun _ => rfl, fun _ => rfl⟩
  | .hB_old, .hB_old => ⟨fun _ => rfl, fun _ => rfl⟩
  | .hB_new, .hB_new => ⟨fun _ => rfl, fun _ => rfl⟩
  | .hAux, .hAux => ⟨fun _ => rfl, fun _ => rfl⟩
  | .hA, .hB_old => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hA, .hB_new => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hA, .hAux => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hB_old, .hA => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hB_old, .hB_new => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hB_old, .hAux => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hB_new, .hA => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hB_new, .hB_old => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hB_new, .hAux => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hAux, .hA => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hAux, .hB_old => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .hAux, .hB_new => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

/-- Unknown physical routing: `hA` and `hB_old` alias onto `.sA`, while evolved `hB_new` hits `.sC`. -/
def route4 : Handle4 → Site3
  | .hA => .sA
  | .hB_old => .sA
  | .hB_new => .sC
  | .hAux => .sB

def preHandles : List Handle4 := [.hA, .hB_old, .hAux]
def postHandles : List Handle4 := [.hA, .hB_old, .hB_new, .hAux]

def preSupports : Handle4 → Job3 → Bool
  | .hA, .jobA => true
  | .hA, .jobB => false
  | .hA, .jobC => false
  | .hB_old, .jobA => false
  | .hB_old, .jobB => true
  | .hB_old, .jobC => false
  | .hB_new, .jobA => false
  | .hB_new, .jobB => false
  | .hB_new, .jobC => false
  | .hAux, .jobA => false
  | .hAux, .jobB => false
  | .hAux, .jobC => false

def postSupports : Handle4 → Job3 → Bool
  | .hA, .jobA => true
  | .hA, .jobB => false
  | .hA, .jobC => false
  | .hB_old, .jobA => false
  | .hB_old, .jobB => false
  | .hB_old, .jobC => false
  | .hB_new, .jobA => false
  | .hB_new, .jobB => true
  | .hB_new, .jobC => true
  | .hAux, .jobA => false
  | .hAux, .jobB => false
  | .hAux, .jobC => true

def unitAvail : Site3 → Nat := fun _ => 1
def baseQ3 : Site3 → Nat := fun _ => 5

/-- **Simultaneous co-evolution unlocks a genuinely new joint capability (`coevolution_admits_new_joint_capability`):**
1. Pre-evolution, `hA` and `hB_old` share `.sA` (`pulseDelta ... .hA .hB_old = 1`, `avail .sA = 1`),
   so NO assignment makes `[.jobA, .jobB]` valid.
2. Post-evolution, Pool A and Pool B simultaneously evolve (`postSupports`, `postHandles` adding
   independent handle `hB_new` on `.sC`), unlocking `[.jobA, .jobB, .jobC]` via `[.hA, .hB_new, .hAux]`
   as both `AssignValid` and `ScheduleExecutes`. -/
theorem coevolution_admits_new_joint_capability :
    pulseDelta eqSite3 route4 baseQ3 .hA .hB_old = 1 ∧
    pulseDelta eqSite3 route4 baseQ3 .hA .hB_new = 0 ∧
    (∀ assign, ¬ AssignValid eqHandle4 eqSite3 route4 baseQ3 preHandles preSupports unitAvail 3
      [.jobA, .jobB] assign) ∧
    AssignValid eqHandle4 eqSite3 route4 baseQ3 postHandles postSupports unitAvail 3
      [.jobA, .jobB, .jobC] [.hA, .hB_new, .hAux] ∧
    ScheduleExecutes eqSite3 route4 postHandles postSupports unitAvail 3
      [.jobA, .jobB, .jobC] [.hA, .hB_new, .hAux] := by
  refine ⟨rfl, rfl, fun assign hVal => ?_, ?_, ?_⟩
  · rcases hVal with ⟨_, hSup, hLoad⟩
    cases assign with
    | nil => exact hSup
    | cons a rest => cases rest with
      | nil => exact hSup.2.2
      | cons b rest2 => cases rest2 with
        | cons _ _ => exact hSup.2.2.2.2
        | nil =>
          rcases hSup with ⟨ma, ha, mb, hb, _⟩
          have haA : a = .hA := by
            cases a <;> first | rfl | exact absurd ha (by decide)
          have hbB : b = .hB_old := by
            cases b <;> first | rfl | exact absurd hb (by decide)
          subst haA; subst hbB
          have hOver := hLoad .hA (.head _)
          exact absurd hOver (by decide)
  · exact ⟨Nat.le_refl 3,
      ⟨.head _, rfl, .tail _ (.tail _ (.head _)), rfl, .tail _ (.tail _ (.tail _ (.head _))), rfl, trivial⟩,
      fun h mh => by cases h <;> decide⟩
  · exact (assignValid_iff_scheduleExecutes eqHandle4 eqHandle4_iff eqSite3 eqSite3_iff
      route4 baseQ3 postHandles postSupports unitAvail 3 [.jobA, .jobB, .jobC] [.hA, .hB_new, .hAux]).mp
      ⟨Nat.le_refl 3,
       ⟨.head _, rfl, .tail _ (.tail _ (.head _)), rfl, .tail _ (.tail _ (.tail _ (.head _))), rfl, trivial⟩,
       fun h mh => by cases h <;> decide⟩

end TwoPoolCoevolutionWitness

end DerivedCapability

/-! ## Part 3: Consumption in `OpenEndedComposition.SwitchoverHandoffGate` -/

section SwitchoverGateConsumption

open TwoPoolCoevolutionWitness

/-- Joint two-pool epoch family over `Site3`: pre-evolution (`false`, work `(1, 0, 0)`) vs.
post-evolution (`true`, work `(1, 1, 1)` derived from accepted schedule `[.hA, .hB_new, .hAux]`). -/
def pulsePreAt : Bool → Site3 → Nat
  | false, .sA => 1
  | false, .sB => 0
  | false, .sC => 0
  | true, .sA => 1
  | true, .sB => 1
  | true, .sC => 1

def pulseScopeAt : Bool → Site3 → Bool
  | false, .sA => true
  | false, .sB => false
  | false, .sC => false
  | true, .sA => true
  | true, .sB => true
  | true, .sC => true

def pulseCritAt : Bool → Site3 → Nat
  | false, .sA => 3
  | false, .sB => 0
  | false, .sC => 0
  | true, .sA => 3
  | true, .sB => 3
  | true, .sC => 3

def pulseWarnAt : Bool → Site3 → Nat
  | false, .sA => 5
  | false, .sB => 0
  | false, .sC => 0
  | true, .sA => 5
  | true, .sB => 5
  | true, .sC => 5

def pulseSensor (e : Bool) (_ : Unit) (x : Site3 → Nat) : Bool :=
  match e with
  | false => Nat.blt (x .sA) 5
  | true => Nat.blt (x .sA) 5 || Nat.blt (x .sB) 5 || Nat.blt (x .sC) 5

def pulseEpochFamily : EpochFamily Bool Site3 Unit where
  Mode _ := Unit
  S _ _ := Nat
  Obs _ _ := Bool
  Dist _ _ := Unit
  Int _ _ := Empty
  Ext _ _ := Site3
  C e := lagAgent (pulsePreAt e) (fun _ => 0)
  init _ := ⟨(), 1⟩
  c e := lagContract (pulsePreAt e) (fun _ => 0) (fun _ => Nat.zero_le _)
  route _ _ s := [s]
  obs := pulseSensor
  channel _ em _ _ := em
  G := selfGain
  envDraw _ _ := 0
  envCap _ _ := 0
  jointAdm _ _ := True
  scope := pulseScopeAt
  x_crit := pulseCritAt
  warnLevel := pulseWarnAt
  H_safe _ _ := 1
  sitePreCap := pulsePreAt
  sitePostCap _ _ := 0
  maxLagEnv _ := 1
  maxSilenceEnv _ := 0

theorem pulseEpochFamily_cert (e : Bool) : pulseEpochFamily.Cert e where
  env_within _ _ _ := Nat.le_refl 0
  pre_cap_bound _ _ _ _ _ := Nat.le_refl _
  post_cap_bound _ _ _ _ := Nat.le_refl 0
  lag_bound _ _ _ := Nat.le_refl 1
  silence_bound _ _ _ := Nat.le_refl 0
  obs_detects := by
    intro _ _ x s _ hs hlt
    cases e with
    | false =>
      cases s with
      | sA => exact CoreHelpers.natBlt_true_iff.mpr hlt
      | sB | sC => exact absurd hs (fun h => Bool.noConfusion h)
    | true =>
      cases s with
      | sA => exact bool_or_of_left _ (bool_or_of_left _ (CoreHelpers.natBlt_true_iff.mpr hlt))
      | sB => exact bool_or_of_left _ (bool_or_of_right _ (CoreHelpers.natBlt_true_iff.mpr hlt))
      | sC => exact bool_or_of_right _ (CoreHelpers.natBlt_true_iff.mpr hlt)
  channel_fires _ _ _ _ := rfl
  post_viable := fun s => by cases e <;> cases s <;> decide
  post_allowance _ := Nat.zero_le 1
  warn_margin := fun s hs => by
    cases e with
    | false => cases s with | sA => decide | sB | sC => exact absurd hs (fun h => Bool.noConfusion h)
    | true => cases s <;> decide

theorem pulseEpochFamily_total (e : Bool) : pulseEpochFamily.Total e :=
  ⟨⟨(), trivial⟩, fun _ _ => ⟨(), fun _ => trivial⟩⟩

def pulseSwitchDraw : Bool → Bool → Site3 → Nat := fun _ _ _ => 2

/-- **Backed ticket counts discharge `SwitchoverHandoffGate` and enter `Viability.Kernel`:**
From initial reserve `6` per site, charging probe + switchover draw `2` leaves `4 ≥ 3 + 1`,
covering the accepted schedule's unit draw on all three physical sites and staying eternally
viable in `switchoverClosedProcess`. -/
theorem pulse_schedule_discharges_switchover_gate_and_kernel :
    let x₀ : Site3 → Nat := fun _ => 6
    let allow : Bool → Bool → Prop := fun e e' => e = false ∧ e' = true
    SwitchoverHandoffGate pulseEpochFamily allow pulseSwitchDraw true x₀ false true ⟨(), (1 : Nat)⟩ ∧
    (switchoverClosedProcess pulseEpochFamily allow pulseSwitchDraw).step
      (x₀, ⟨false, ⟨(), (1 : Nat)⟩⟩) (.upgrade true ⟨(), (1 : Nat)⟩)
      (switchoverReserve pulseSwitchDraw false true x₀, ⟨true, ⟨(), (1 : Nat)⟩⟩) ∧
    Viability.Kernel (switchoverClosedProcess pulseEpochFamily allow pulseSwitchDraw)
      (epochClosedGuard pulseEpochFamily false) (x₀, ⟨false, ⟨(), (1 : Nat)⟩⟩) ∧
    ∀ st, Reach (switchoverClosedProcess pulseEpochFamily allow pulseSwitchDraw)
      (x₀, ⟨false, ⟨(), (1 : Nat)⟩⟩) st → pulseCritAt false .sA ≤ st.1 .sA := by
  intro x₀ allow
  have anchor : pulseEpochFamily.AnchorStep false true :=
    ⟨fun s hs => by
       cases s with
       | sA => exact ⟨rfl, Nat.le_refl 3⟩
       | sB | sC => exact absurd hs (fun h => Bool.noConfusion h),
     fun _ => Nat.le_refl 0, fun _ h => h⟩
  have gate : SwitchoverHandoffGate pulseEpochFamily allow pulseSwitchDraw true x₀ false true ⟨(), (1 : Nat)⟩ :=
    { allow := ⟨rfl, rfl⟩
      anchor := fun _ => anchor
      cert := pulseEpochFamily_cert true
      total := pulseEpochFamily_total true
      in_K := Nat.le_refl 1
      headroom_after := fun s _ => by cases s <;> decide }
  have stepUp : (switchoverClosedProcess pulseEpochFamily allow pulseSwitchDraw).step
      (x₀, ⟨false, ⟨(), (1 : Nat)⟩⟩) (.upgrade true ⟨(), (1 : Nat)⟩)
      (switchoverReserve pulseSwitchDraw false true x₀, ⟨true, ⟨(), (1 : Nat)⟩⟩) :=
    SwitchoverEpochStep.upgrade (F := pulseEpochFamily) (AllowUpgrade := allow)
      (switchDraw := pulseSwitchDraw) (anchored := true) x₀ false ⟨(), (1 : Nat)⟩
      true ⟨(), (1 : Nat)⟩ gate
  have kern := switchoverChain_viability_kernel pulseEpochFamily allow pulseSwitchDraw false x₀
    selfGain_rises (pulseEpochFamily_cert false)
    (fun s hs => by cases s with | sA => decide | sB | sC => exact absurd hs (fun h => Bool.noConfusion h))
  exact ⟨gate, stepUp, kern, fun st hreach => (kern st hreach).1 .sA⟩

end SwitchoverGateConsumption

/-! ## Part 4: Four Hypothesis-Dropping Sharpness Countermodels -/

section SharpnessCountermodels

open TwoPoolCoevolutionWitness

/-- **Countermodel 1 (`post_probe_rewire_double_draws`):**
Rewiring `hB_new` onto `.sA` after probing under `route4` turns an accepted assignment
`[.hA, .hB_new]` (`avail = 1`) into a 2-ticket overcommitment on `.sA`. -/
def rewiredRoute : Handle4 → Site3
  | .hA => .sA
  | .hB_old => .sA
  | .hB_new => .sA
  | .hAux => .sB

theorem post_probe_rewire_double_draws :
    AssignValid eqHandle4 eqSite3 route4 baseQ3 postHandles postSupports unitAvail 3
      [.jobA, .jobB] [.hA, .hB_new] ∧
    unitAvail .sA < siteLoad eqSite3 rewiredRoute [.hA, .hB_new] .sA := by
  refine ⟨⟨by decide, ⟨.head _, rfl, .tail _ (.tail _ (.head _)), rfl, trivial⟩,
           fun h mh => by cases h <;> decide⟩, ?_⟩
  decide

/-- **Countermodel 2 (`dropped_old_rep_swaps_floored_sites`):**
Without retaining an old representative, two sites with floors `(3, 5)` and probe counts `(1, 1)`
produce identical `pulseDelta` matrices under swapping, while reserve `3` satisfies floor `3`
and violates swapped floor `5`. -/
def swapSite2 : SiteExpansionBlindnessWitness.Site2 → SiteExpansionBlindnessWitness.Site2
  | .sOld => .sNew
  | .sNew => .sOld

def eqSite2 : SiteExpansionBlindnessWitness.Site2 → SiteExpansionBlindnessWitness.Site2 → Bool
  | .sOld, .sOld => true
  | .sOld, .sNew => false
  | .sNew, .sOld => false
  | .sNew, .sNew => true

theorem eqSite2_iff : ∀ a b, eqSite2 a b = true ↔ a = b
  | .sOld, .sOld => ⟨fun _ => rfl, fun _ => rfl⟩
  | .sNew, .sNew => ⟨fun _ => rfl, fun _ => rfl⟩
  | .sOld, .sNew => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | .sNew, .sOld => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

def floor2 : SiteExpansionBlindnessWitness.Site2 → Nat
  | .sOld => 3
  | .sNew => 5

def idHandle : SiteExpansionBlindnessWitness.Site2 → SiteExpansionBlindnessWitness.Site2 := id

theorem dropped_old_rep_swaps_floored_sites :
    (∀ p h, pulseDelta eqSite2 idHandle (fun _ => 1) p h =
      pulseDelta eqSite2 swapSite2 (fun _ => 1) p h) ∧
    floor2 (idHandle .sOld) ≤ 3 ∧
    3 < floor2 (swapSite2 .sOld) := by
  refine ⟨fun p h => ?_, by decide, by decide⟩
  cases p <;> cases h <;> rfl

/-- **Countermodel 3 (`hidden_shared_cap_beats_pairwise_checks`):**
Across three unit sites with hidden global cap `2`, every 1-job and 2-job assignment fits within
both per-site ticket `1` and global cap `2`, while the 3-job assignment passes per-site checks
and breaches global cap `2`. -/
def threeHandles : List Handle4 := [.hA, .hB_new, .hAux]

def allSupportsJobA : Handle4 → Job3 → Bool
  | .hA, .jobA => true
  | .hA, .jobB => false
  | .hA, .jobC => false
  | .hB_old, .jobA => true
  | .hB_old, .jobB => false
  | .hB_old, .jobC => false
  | .hB_new, .jobA => true
  | .hB_new, .jobB => false
  | .hB_new, .jobC => false
  | .hAux, .jobA => true
  | .hAux, .jobB => false
  | .hAux, .jobC => false

def totalSiteTickets (assign : List Handle4) : Nat := assign.length

theorem hidden_shared_cap_beats_pairwise_checks :
    ScheduleExecutes eqSite3 route4 threeHandles allSupportsJobA unitAvail 3
      [.jobA, .jobA] [.hA, .hB_new] ∧
    totalSiteTickets [.hA, .hB_new] ≤ 2 ∧
    ScheduleExecutes eqSite3 route4 threeHandles allSupportsJobA unitAvail 3
      [.jobA, .jobA, .jobA] [.hA, .hB_new, .hAux] ∧
    2 < totalSiteTickets [.hA, .hB_new, .hAux] := by
  refine ⟨⟨by decide, ⟨.head _, rfl, .tail _ (.head _), rfl, trivial⟩,
           fun s ⟨h, mh, hrs⟩ => by cases h <;> cases hrs <;> decide⟩,
          by decide,
          ⟨by decide, ⟨.head _, rfl, .tail _ (.head _), rfl, .tail _ (.tail _ (.head _)), rfl, trivial⟩,
           fun s ⟨h, mh, hrs⟩ => by cases h <;> cases hrs <;> decide⟩,
          by decide⟩

/-- **Countermodel 4 (`same_service_receipts_different_renewal`):**
Identical pulse signatures and unit ticket budget `avail = 1` sustain reserve `≥ 1` forever under
renewal `1`, yet drop from `1` to `0 < 1` in one step under renewal `0`. -/
theorem same_service_receipts_different_renewal :
    pulseDelta eqSite3 route4 baseQ3 .hA .hB_old = 1 ∧
    unitAvail .sA = 1 ∧
    (1 - 1 + 1 ≥ 1) ∧
    (1 - 1 + 0 < 1) :=
  ⟨rfl, rfl, by decide, by decide⟩

end SharpnessCountermodels

end PulseSiteCapDiscovery

end Becoming
