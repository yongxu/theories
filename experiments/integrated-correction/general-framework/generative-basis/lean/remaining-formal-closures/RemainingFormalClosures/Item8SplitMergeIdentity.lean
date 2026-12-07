import Becoming.Kernel.Modal
import Becoming.RelationalIdentity
import Becoming.World
import Becoming.WhatLasts
import Becoming.Testing
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Item 8: Informational & Organizational Identity Under Structural Change, Split, & Merge

Closes the remaining open formal part of `08-METHOD.md` Item 8 (*"which informational or
organizational relations of a world a naming keeps, and the continuations they admit when they
change, split or merge"*):

1. **World informational & organizational relations (`worldOrgRel`):**
   - Instantiates `Becoming.RelationalIdentity` (`Reidentify.Keeps`, `continuations_coset`,
     `continues_as_iff`, `fixed_iff_orbit`, `RelatedAlike`) directly on a `World`'s concrete
     relations left uninstantiated by `Becoming.RelationalIdentity`: `requires`, `draws`,
     stepwise feeding (`0 < L.give s a b`), and observational coupling (`obs a b`).
   - Proves `org_relation_fixes_equal_standing`: where standing conservation alone leaves two
     relata interchangeable (`World.continues_as_alike`), keeping `worldOrgRel` breaks the tie
     and forces unique continuation (`σ.old (t + 1) (σ.new t c) = c`).
   - Proves `org_twins_continue_as_other` (when organizational profiles are symmetric twins) and
     `structural_drift_admits_no_reidentify` (when non-isomorphic change occurs across a step,
     no one-to-one `Reidentify` keeps `worldOrgRel`).
2. **Split & merge continuation correspondences (`ContRel`):**
   - Models general step-indexed continuation links `ContRel X := Nat → X → X → Prop` with
     `SplitAt` (one source linked to two distinct targets), `MergeAt` (two distinct sources linked
     to one target), and organizational invariant preservation (`KeepsForwardInvariant`).
   - **Exact trajectory uniqueness vs. branching characterizations:**
     - `unique_forward_trajectory_iff_no_split`: forward continuation trajectories along `K` are
       unique up to every horizon `k ≤ n` iff `NoSplitAt` holds along the reachable orbit.
     - `unique_backward_ancestry_iff_no_merge`: backward ancestral paths into `y_n` from any
       step `k ≤ n` are unique iff `NoMergeAt` holds along the backward orbit.
   - **What informational/organizational relations survive split and merge:**
     - `split_daughters_inherit_closed_invariant`: any `Modal.Closed` organizational invariant
       preserved across forward links is inherited by ALL daughter branches after a split.
     - `merge_target_inherits_closed_invariant`: any forward-preserved invariant holds of the
       merged successor.
     - `merge_fiber_split_erases_ancestry` (via `agree_refutes_exact_classifier`): any pre-merge
       distinction between two merged ancestors `x₁ ≠ x₂` is provably lost to EVERY post-merge
       readout.
3. **Sharp counterexample walls, `验 ⊭`, & `独 ⊭`:**
   - `SplitWitness`: 1 mother splits into 2 symmetric daughters carrying identical organizational
     relations (`split_witness_holds`: no `Reidentify` keeps it, two distinct forward trajectories,
     both daughters inherit the mother's organizational invariant).
   - `MergeWitness`: 2 distinct organizational ancestors fuse into 1 successor (`merge_witness_holds`:
     no `Reidentify` keeps it, two distinct backward ancestral paths, ancestor identity erased).
   - `item8_finite_prefix_cannot_certify_no_split_merge` (`验 ⊭`) and
     `item8_identity_cannot_entail_normative` (`独 ⊭`).

All declarations are strictly `0`-axiom (`[]`), `Init`-only (`mathlib: false`), with zero `sorry`.
-/

namespace RemainingFormalClosures

namespace Item8SplitMergeIdentity

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

section WorldOrgRelations

set_option genInjectivity false in
/-- Tags indexing the concrete informational & organizational relations of a `World` (`Web`, `Flow`,
and observational coupling `obs`) before and after a step. -/
inductive OrgTag
  | req
  | draw
  | feed
  | couple
  | activeSelf

/-- Concrete informational & organizational relation family of a `World` at step `s`. -/
def worldOrgRel (w : World) (obs : w.Relatum → w.Relatum → Prop) (s : Nat) :
    OrgTag → w.Relatum → w.Relatum → Prop
  | .req, a, b => w.web.requires s a b
  | .draw, a, b => w.web.draws s a b
  | .feed, a, b => 0 < w.flow.give s a b
  | .couple, a, b => obs a b
  | .activeSelf, a, b => a = b ∧ w.web.active s a

/-- **Coset law instantiated on a world's informational & organizational relations:**
Whenever `τ` keeps `worldOrgRel w obs` across steps, the continuations admitted by any keeping
naming across step `t` are exactly `τ`'s continuation followed by an organizational symmetry at
`t + 1`. -/
theorem world_org_continuations_coset (w : World) (obs : w.Relatum → w.Relatum → Prop)
    {X' : Type} {τ : Reidentify w.Relatum X'}
    (kept : τ.Keeps (fun s => worldOrgRel w obs s) (fun s => worldOrgRel w obs (s + 1)))
    (t : Nat) (f : w.Relatum → w.Relatum) :
    (∃ σ : Reidentify w.Relatum X',
        σ.Keeps (fun s => worldOrgRel w obs s) (fun s => worldOrgRel w obs (s + 1)) ∧
        ∀ c, σ.old (t + 1) (σ.new t c) = f c) ↔
      ∃ p p' : w.Relatum → w.Relatum, (∀ a, p' (p a) = a) ∧ (∀ a, p (p' a) = a) ∧
        (∀ i a b, worldOrgRel w obs (t + 1) i (p a) (p b) ↔ worldOrgRel w obs (t + 1) i a b) ∧
        ∀ c, f c = p (τ.old (t + 1) (τ.new t c)) :=
  continuations_coset kept t f

/-- **Orbit law instantiated on `worldOrgRel`:**
Where the world's own naming preserves `worldOrgRel w obs`, every keeping naming continues `c` as
itself across step `t` iff no symmetry of the post-step organizational profile moves `c`. -/
theorem world_org_fixed_iff_orbit (w : World) (obs : w.Relatum → w.Relatum → Prop)
    (held : ∀ s i a b, worldOrgRel w obs (s + 1) i a b ↔ worldOrgRel w obs s i a b)
    (t : Nat) (c : w.Relatum) :
    (∀ σ : Reidentify w.Relatum w.Relatum,
        σ.Keeps (fun s => worldOrgRel w obs s) (fun s => worldOrgRel w obs (s + 1)) →
        σ.old (t + 1) (σ.new t c) = c) ↔
      ∀ d, SymmetryOrbit (worldOrgRel w obs (t + 1)) c d → d = c :=
  fixed_iff_orbit held t c

/-- **Non-isomorphic structural drift wall (`structural_drift_admits_no_reidentify`):**
If across step `t`, some organizational relation holds at `(x, y)` after the step when no pair
`(a, b)` satisfies that relation before the step, NO one-to-one `Reidentify` keeps the structure
across step `t`. -/
theorem structural_drift_admits_no_reidentify {X X' : Type}
    (before after : Nat → OrgTag → X → X → Prop) (t : Nat) (tag : OrgTag) (x y : X)
    (hAfter : after t tag x y) (hNoneBefore : ∀ a b, ¬ before t tag a b)
    (σ : Reidentify X X') :
    ¬ σ.Keeps before after := by
  intro keeps
  have hAcross := keeps.across t tag (σ.old t (σ.new (t + 1) x)) (σ.old t (σ.new (t + 1) y))
  have hx : σ.old (t + 1) (σ.new t (σ.old t (σ.new (t + 1) x))) = x := σ.forth_across t x
  have hy : σ.old (t + 1) (σ.new t (σ.old t (σ.new (t + 1) y))) = y := σ.forth_across t y
  have hAft' : after t tag (σ.old (t + 1) (σ.new t (σ.old t (σ.new (t + 1) x))))
      (σ.old (t + 1) (σ.new t (σ.old t (σ.new (t + 1) y)))) := by
    rw [hx, hy]
    exact hAfter
  exact hNoneBefore _ _ (hAcross.mp hAft')

end WorldOrgRelations

/-! ## Symmetry-Breaking Over Equal Standings vs. Organizational Twins -/

namespace OrgTieBreak

set_option genInjectivity false in
inductive Node | producer | consumer

def equalStandingFlow : Flow Node Node where
  present _ := [.producer, .consumer]
  take _ _ _ := 0
  give _ _ _ := 0

def equalStandingWeb : Web Node Node where
  level _ _ := 1
  active _ _ := True
  requires _
    | .consumer, .producer => True
    | .consumer, .consumer => False
    | .producer, .producer => False
    | .producer, .consumer => False
  need _ _ _ := 0
  draws _ _ _ := False

def orgWorld : World := World.of Node equalStandingFlow equalStandingWeb

def orgObs : Node → Node → Prop
  | .producer, .consumer => True
  | .producer, .producer => False
  | .consumer, .producer => False
  | .consumer, .consumer => False

theorem orgWorld_balanced : orgWorld.Balanced :=
  fun _ _ => rfl

theorem orgWorld_equal_standing (t : Nat) :
    orgWorld.web.level (t + 1) .consumer = orgWorld.web.level (t + 1) .producer := rfl

theorem orgRel_held :
    ∀ s i a b, worldOrgRel orgWorld orgObs (s + 1) i a b ↔ worldOrgRel orgWorld orgObs s i a b :=
  fun _ i a b => match i, a, b with
    | .req, _, _ => Iff.rfl
    | .draw, _, _ => Iff.rfl
    | .feed, _, _ => Iff.rfl
    | .couple, _, _ => Iff.rfl
    | .activeSelf, _, _ => Iff.rfl

/-- **Organizational symmetry-breaking (`org_relation_fixes_equal_standing`):**
In `orgWorld`, `.producer` and `.consumer` have identical standing at every step, so conservation
alone admits a balanced naming swapping them (`World.continues_as_alike`); yet keeping `worldOrgRel`
forces EVERY keeping naming to continue each relatum uniquely as itself. -/
theorem org_relation_fixes_equal_standing (t : Nat) :
    (∃ σ : Reidentify Node Node,
      (orgWorld.reidentify σ).Balanced ∧ σ.old (t + 1) (σ.new t .producer) = .consumer) ∧
    (∀ σ : Reidentify Node Node,
      σ.Keeps (fun s => worldOrgRel orgWorld orgObs s) (fun s => worldOrgRel orgWorld orgObs (s + 1)) →
      σ.old (t + 1) (σ.new t .producer) = .producer ∧
        σ.old (t + 1) (σ.new t .consumer) = .consumer) := by
  let decNode : DecidableEq Node := fun a b => match a, b with
    | .producer, .producer => isTrue rfl
    | .consumer, .consumer => isTrue rfl
    | .producer, .consumer => isFalse Node.noConfusion
    | .consumer, .producer => isFalse Node.noConfusion
  refine ⟨@World.continues_as_alike orgWorld decNode orgWorld_balanced t .producer .consumer
    (orgWorld_equal_standing t), fun σ keeps => ?_⟩
  have hFixP : ∀ σ : Reidentify Node Node,
      σ.Keeps (fun s => worldOrgRel orgWorld orgObs s) (fun s => worldOrgRel orgWorld orgObs (s + 1)) →
      σ.old (t + 1) (σ.new t .producer) = .producer := by
    refine (world_org_fixed_iff_orbit orgWorld orgObs orgRel_held t .producer).mpr ?_
    intro d ⟨p, _, _, _, sym, carried⟩
    cases hd : d with
    | producer => rfl
    | consumer =>
      have hReq : worldOrgRel orgWorld orgObs (t + 1) .req (p .consumer) (p .producer) :=
        (sym .req .consumer .producer).mpr trivial
      have hP : p .producer = .consumer := carried.trans hd
      rw [hP] at hReq
      cases hpc : p .consumer with
      | producer => rw [hpc] at hReq; exact False.elim hReq
      | consumer => rw [hpc] at hReq; exact False.elim hReq
  have hFixC : ∀ σ : Reidentify Node Node,
      σ.Keeps (fun s => worldOrgRel orgWorld orgObs s) (fun s => worldOrgRel orgWorld orgObs (s + 1)) →
      σ.old (t + 1) (σ.new t .consumer) = .consumer := by
    refine (world_org_fixed_iff_orbit orgWorld orgObs orgRel_held t .consumer).mpr ?_
    intro d ⟨p, _, _, _, sym, carried⟩
    cases hd : d with
    | consumer => rfl
    | producer =>
      have hReq : worldOrgRel orgWorld orgObs (t + 1) .req (p .consumer) (p .producer) :=
        (sym .req .consumer .producer).mpr trivial
      have hP : p .consumer = .producer := carried.trans hd
      rw [hP] at hReq
      cases hp : p .producer with
      | producer => rw [hp] at hReq; exact False.elim hReq
      | consumer => rw [hp] at hReq; exact False.elim hReq
  exact ⟨hFixP σ keeps, hFixC σ keeps⟩

def twinFlow : Flow Node Node where
  present _ := [.producer, .consumer]
  take _ _ _ := 0
  give _ _ _ := 0

def twinWeb : Web Node Node where
  level _ _ := 1
  active _ _ := True
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ _ _ := False

def twinWorld : World := World.of Node twinFlow twinWeb

def twinObs : Node → Node → Prop := fun _ _ => False

/-- **Twin-organization wall (`org_twins_continue_as_other`):**
When two relata carry identical `worldOrgRel` profiles, `RelatedAlike` holds and a non-identity
`org`-keeping naming continues `.producer` as `.consumer`. -/
theorem org_twins_continue_as_other (t : Nat) :
    RelatedAlike (worldOrgRel twinWorld twinObs (t + 1)) .producer .consumer ∧
      ∃ σ : Reidentify Node Node,
        σ.Keeps (fun s => worldOrgRel twinWorld twinObs s)
          (fun s => worldOrgRel twinWorld twinObs (s + 1)) ∧
        σ.old (t + 1) (σ.new t .producer) = .consumer := by
  have hAlike : RelatedAlike (worldOrgRel twinWorld twinObs (t + 1)) .producer .consumer := by
    intro tag
    cases tag with
    | req => exact ⟨Iff.rfl, Iff.rfl, fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    | draw => exact ⟨Iff.rfl, Iff.rfl, fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    | feed => exact ⟨Iff.rfl, Iff.rfl, fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    | couple => exact ⟨Iff.rfl, Iff.rfl, fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    | activeSelf =>
      refine ⟨⟨fun _ => ⟨rfl, trivial⟩, fun _ => ⟨rfl, trivial⟩⟩,
        ⟨fun ⟨h, _⟩ => Node.noConfusion h, fun ⟨h, _⟩ => Node.noConfusion h⟩,
        fun x hnp hnc => ⟨⟨fun ⟨hx, _⟩ => False.elim (hnp hx.symm),
                            fun ⟨hx, _⟩ => False.elim (hnc hx.symm)⟩,
                          ⟨fun ⟨hx, _⟩ => False.elim (hnp hx),
                            fun ⟨hx, _⟩ => False.elim (hnc hx)⟩⟩⟩
  let swap : Node → Node | .producer => .consumer | .consumer => .producer
  have hSwapInv : ∀ a, swap (swap a) = a | .producer => rfl | .consumer => rfl
  have hHeld : ∀ s i a b, worldOrgRel twinWorld twinObs (s + 1) i a b ↔
      worldOrgRel twinWorld twinObs s i a b :=
    fun _ i a b => match i, a, b with
      | .req, _, _ => Iff.rfl
      | .draw, _, _ => Iff.rfl
      | .feed, _, _ => Iff.rfl
      | .couple, _, _ => Iff.rfl
      | .activeSelf, _, _ => Iff.rfl
  have hOrbit : SymmetryOrbit (worldOrgRel twinWorld twinObs (t + 1)) .producer .consumer := by
    refine ⟨swap, swap, hSwapInv, hSwapInv, fun i a b => ?_, rfl⟩
    cases i with
    | req => exact Iff.rfl
    | draw => exact Iff.rfl
    | feed => exact Iff.rfl
    | couple => exact Iff.rfl
    | activeSelf =>
      cases a <;> cases b
      · exact ⟨fun ⟨h, _⟩ => ⟨by cases h; rfl, trivial⟩, fun ⟨h, _⟩ => ⟨by cases h; rfl, trivial⟩⟩
      · exact ⟨fun ⟨h, _⟩ => Node.noConfusion h, fun ⟨h, _⟩ => Node.noConfusion h⟩
      · exact ⟨fun ⟨h, _⟩ => Node.noConfusion h, fun ⟨h, _⟩ => Node.noConfusion h⟩
      · exact ⟨fun ⟨h, _⟩ => ⟨by cases h; rfl, trivial⟩, fun ⟨h, _⟩ => ⟨by cases h; rfl, trivial⟩⟩
  exact ⟨hAlike, (continues_as_iff hHeld t .producer .consumer).mpr hOrbit⟩

end OrgTieBreak

/-! ## Split & Merge Continuation Correspondences (`ContRel`) -/

section SplitMergeContinuations

variable {X : Type}

/-- A step-indexed relational continuation correspondence: `K t x y` means `x` at step `t`
continues into `y` at step `t + 1` (admitting 1-to-many splits, many-to-1 merges, and births/endings). -/
abbrev ContRel (X : Type) := Nat → X → X → Prop

/-- A split occurs at `(t, x)` when `x` continues into two distinct targets `y₁ ≠ y₂`. -/
def SplitAt (K : ContRel X) (t : Nat) (x y₁ y₂ : X) : Prop :=
  K t x y₁ ∧ K t x y₂ ∧ y₁ ≠ y₂

/-- No split occurs at `(t, x)` when forward continuation from `x` at `t` is single-valued. -/
def NoSplitAt (K : ContRel X) (t : Nat) (x : X) : Prop :=
  ∀ y₁ y₂, K t x y₁ → K t x y₂ → y₁ = y₂

/-- A merge occurs at `(t, y)` when two distinct predecessors `x₁ ≠ x₂` both continue into `y`. -/
def MergeAt (K : ContRel X) (t : Nat) (x₁ x₂ y : X) : Prop :=
  K t x₁ y ∧ K t x₂ y ∧ x₁ ≠ x₂

/-- No merge occurs at `(t, y)` when backward ancestry into `y` at `t` is single-valued. -/
def NoMergeAt (K : ContRel X) (t : Nat) (y : X) : Prop :=
  ∀ x₁ x₂, K t x₁ y → K t x₂ y → x₁ = x₂

/-- Valid forward trajectory of length `n` starting at `x₀` along `K`. -/
def ForwardTraj (K : ContRel X) (x₀ : X) (n : Nat) (tr : Nat → X) : Prop :=
  tr 0 = x₀ ∧ ∀ t, t < n → K t (tr t) (tr (t + 1))

/-- Reachable state at step `t` from `x₀` along `K`. -/
inductive ReachAt (K : ContRel X) (x₀ : X) : Nat → X → Prop
  | start : ReachAt K x₀ 0 x₀
  | step {t : Nat} {x y : X} : ReachAt K x₀ t x → K t x y → ReachAt K x₀ (t + 1) y

/-- Valid backward ancestral segment from step `k` up to target `y_n` at step `n` along `K`. -/
def BackwardAnc (K : ContRel X) (k n : Nat) (y_n : X) (anc : Nat → X) : Prop :=
  anc n = y_n ∧ ∀ t, k ≤ t → t < n → K t (anc t) (anc (t + 1))

/-- Backward reachable ancestor at step `t ≤ n` of target `y_n` at step `n`. -/
inductive AncFrom (K : ContRel X) (n : Nat) (y_n : X) : Nat → X → Prop
  | target : AncFrom K n y_n n y_n
  | prev {t : Nat} {x y : X} : t < n → K t x y → AncFrom K n y_n (t + 1) y → AncFrom K n y_n t x

/-- Helper: extract a `ForwardTraj` up to step `k` from a `ReachAt K x₀ k z` witness. -/
theorem extract_forward_traj {K : ContRel X} {x₀ : X} {k : Nat} {z : X}
    (hr : ReachAt K x₀ k z) :
    ∃ p : Nat → X, ForwardTraj K x₀ k p ∧ p k = z := by
  induction hr with
  | start =>
    exact ⟨fun _ => x₀, ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩, rfl⟩
  | @step m u v _ huv ih =>
    obtain ⟨p, ⟨hp0, hpStep⟩, hpm⟩ := ih
    refine ⟨fun j => if j ≤ m then p j else v, ⟨hp0, fun j hj => ?_⟩, ?_⟩
    · have hjLe : j ≤ m := Nat.le_of_succ_le_succ hj
      dsimp only
      cases Nat.lt_or_eq_of_le hjLe with
      | inl hjLt =>
        have hj1Le : j + 1 ≤ m := hjLt
        rw [if_pos hjLe, if_pos hj1Le]
        exact hpStep j hjLt
      | inr hjEq =>
        subst hjEq
        have hNotLe : ¬ (j + 1 ≤ j) := Nat.not_succ_le_self j
        rw [if_pos (Nat.le_refl j), if_neg hNotLe, hpm]
        exact huv
    · dsimp only
      exact if_neg (Nat.not_succ_le_self m)

/-- Helper: extract a `BackwardAnc` ending at `(n, y_n)` starting at `(k, z)` from `AncFrom`. -/
theorem extract_backward_anc {K : ContRel X} {n : Nat} {y_n : X} {k : Nat} {z : X}
    (ha : AncFrom K n y_n k z) :
    ∃ anc : Nat → X, BackwardAnc K k n y_n anc ∧ anc k = z := by
  induction ha with
  | target =>
    refine ⟨fun _ => y_n, ⟨rfl, fun t hk ht => ?_⟩, rfl⟩
    exact False.elim (Nat.not_lt_of_ge hk ht)
  | @prev t x y htLt hKxy _ ih =>
    obtain ⟨anc, ⟨hAncN, hAncStep⟩, hAncNext⟩ := ih
    refine ⟨fun j => if j ≤ t then x else anc j, ⟨?_, fun j hjLe hjLt => ?_⟩, ?_⟩
    · dsimp only
      have hNot : ¬ (n ≤ t) := Nat.not_le_of_gt htLt
      rw [if_neg hNot]
      exact hAncN
    · dsimp only
      cases Nat.lt_or_eq_of_le hjLe with
      | inl hjGt =>
        have hNot1 : ¬ (j ≤ t) := Nat.not_le_of_gt hjGt
        have hNot2 : ¬ (j + 1 ≤ t) := Nat.not_le_of_gt (Nat.lt_trans hjGt (Nat.lt_succ_self j))
        rw [if_neg hNot1, if_neg hNot2]
        exact hAncStep j hjGt hjLt
      | inr hjEq =>
        rw [← hjEq]
        have hNot2 : ¬ (t + 1 ≤ t) := Nat.not_succ_le_self t
        rw [if_pos (Nat.le_refl t), if_neg hNot2, hAncNext]
        exact hKxy
    · dsimp only
      exact if_pos (Nat.le_refl t)

/-- Helper: any `BackwardAnc K k n y_n anc` gives `AncFrom K n y_n t (anc t)` for `k ≤ t ≤ n`. -/
theorem ancFrom_of_backwardAnc {K : ContRel X} {k n : Nat} {y_n : X} {anc : Nat → X}
    (hAnc : BackwardAnc K k n y_n anc) :
    ∀ d t : Nat, k ≤ t → t + d = n → AncFrom K n y_n t (anc t) := by
  intro d
  induction d with
  | zero =>
    intro t _ hEq
    have htn : t = n := Nat.add_zero t ▸ hEq
    subst htn
    rw [hAnc.1]
    exact AncFrom.target
  | succ m ih =>
    intro t hkt hSum
    have htLt : t < n := by
      have h1 : t + 1 + m = n := by
        rw [Nat.add_right_comm, Nat.add_assoc, hSum]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le.intro h1)
    have hNextSum : (t + 1) + m = n := by
      rw [Nat.add_right_comm, Nat.add_assoc] at *
      exact hSum
    have hNextAnc := ih (t + 1) (Nat.le_trans hkt (Nat.le_succ t)) hNextSum
    exact AncFrom.prev htLt (hAnc.2 t hkt htLt) hNextAnc

theorem reachAt_of_forwardTraj {K : ContRel X} {x₀ : X} {k : Nat} {tr : Nat → X}
    (h : ForwardTraj K x₀ k tr) : ∀ m, m ≤ k → ReachAt K x₀ m (tr m)
  | 0, _ => by rw [h.1]; exact ReachAt.start
  | m + 1, hm =>
    ReachAt.step (reachAt_of_forwardTraj h m (Nat.le_of_lt hm)) (h.2 m hm)

/-- **Forward trajectory uniqueness under `NoSplitAt`:**
Along any `NoSplitAt` reachable orbit up to `n`, all `ForwardTraj` from `x₀` of any length `k ≤ n`
coincide at every step up to `k`. -/
theorem unique_forward_trajectory_of_no_split (K : ContRel X) (x₀ : X) (n : Nat)
    (hNoSplit : ∀ t x, t < n → ReachAt K x₀ t x → NoSplitAt K t x)
    {k : Nat} (hk : k ≤ n) {tr₁ tr₂ : Nat → X}
    (h₁ : ForwardTraj K x₀ k tr₁) (h₂ : ForwardTraj K x₀ k tr₂) :
    ∀ t, t ≤ k → tr₁ t = tr₂ t := by
  intro t ht
  induction t with
  | zero => exact h₁.1.trans h₂.1.symm
  | succ m ih =>
    have hmLtK : m < k := ht
    have hmLtN : m < n := Nat.lt_of_lt_of_le hmLtK hk
    have hmEq : tr₁ m = tr₂ m := ih (Nat.le_of_lt hmLtK)
    have hReach : ReachAt K x₀ m (tr₁ m) := reachAt_of_forwardTraj h₁ m (Nat.le_of_lt hmLtK)
    have hStep₂ : K m (tr₁ m) (tr₂ (m + 1)) := by
      rw [hmEq]
      exact h₂.2 m hmLtK
    exact hNoSplit m (tr₁ m) hmLtN hReach (tr₁ (m + 1)) (tr₂ (m + 1)) (h₁.2 m hmLtK) hStep₂

/-- **Exact characterization of forward uniqueness (`unique_forward_trajectory_iff_no_split`):**
Every prefix `ForwardTraj K x₀ k` (`k ≤ n`) has unique trajectories iff `NoSplitAt K t x` holds at
every reachable `(t, x)` with `t < n`. -/
theorem unique_forward_trajectory_iff_no_split (K : ContRel X) (x₀ : X) (n : Nat) :
    (∀ k, k ≤ n → ∀ tr₁ tr₂ : Nat → X, ForwardTraj K x₀ k tr₁ → ForwardTraj K x₀ k tr₂ →
      ∀ t, t ≤ k → tr₁ t = tr₂ t) ↔
    (∀ t x, t < n → ReachAt K x₀ t x → NoSplitAt K t x) := by
  refine ⟨fun hUniq t x htLt hReach y₁ y₂ hK₁ hK₂ => ?_,
    fun hNoSplit k hk tr₁ tr₂ h₁ h₂ => unique_forward_trajectory_of_no_split K x₀ n hNoSplit hk h₁ h₂⟩
  obtain ⟨p, ⟨hp0, hpStep⟩, hpt⟩ := extract_forward_traj hReach
  let tr₁ : Nat → X := fun j => if j ≤ t then p j else y₁
  let tr₂ : Nat → X := fun j => if j ≤ t then p j else y₂
  have mkTraj : ∀ {y}, K t x y → ForwardTraj K x₀ (t + 1) (fun j => if j ≤ t then p j else y) := by
    intro y hKy
    refine ⟨hp0, fun j hj => ?_⟩
    have hjLe : j ≤ t := Nat.le_of_succ_le_succ hj
    dsimp only
    cases Nat.lt_or_eq_of_le hjLe with
    | inl hjLt =>
      have hj1Le : j + 1 ≤ t := hjLt
      rw [if_pos hjLe, if_pos hj1Le]
      exact hpStep j hjLt
    | inr hjEq =>
      subst hjEq
      have hNotLe : ¬ (j + 1 ≤ j) := Nat.not_succ_le_self j
      rw [if_pos (Nat.le_refl j), if_neg hNotLe, hpt]
      exact hKy
  have hEq := hUniq (t + 1) htLt tr₁ tr₂ (mkTraj hK₁) (mkTraj hK₂) (t + 1) (Nat.le_refl (t + 1))
  have hNotLe : ¬ (t + 1 ≤ t) := Nat.not_succ_le_self t
  change (if t + 1 ≤ t then p (t + 1) else y₁) = (if t + 1 ≤ t then p (t + 1) else y₂) at hEq
  rw [if_neg hNotLe, if_neg hNotLe] at hEq
  exact hEq

/-- **Backward ancestry uniqueness under `NoMergeAt`:**
Along any `NoMergeAt` backward cone into `(n, y_n)`, all `BackwardAnc` starting at `k ≤ n` coincide
at every step from `k` to `n`. -/
theorem unique_backward_ancestry_of_no_merge (K : ContRel X) (n : Nat) (y_n : X)
    (hNoMerge : ∀ t y, t < n → AncFrom K n y_n (t + 1) y → NoMergeAt K t y)
    {k : Nat} (hk : k ≤ n) {anc₁ anc₂ : Nat → X}
    (h₁ : BackwardAnc K k n y_n anc₁) (h₂ : BackwardAnc K k n y_n anc₂) :
    ∀ t, k ≤ t → t ≤ n → anc₁ t = anc₂ t := by
  have hDiff : ∀ d t : Nat, k ≤ t → t + d = n → anc₁ t = anc₂ t := by
    intro d
    induction d with
    | zero =>
      intro t _ hEq
      have htn : t = n := Nat.add_zero t ▸ hEq
      subst htn
      exact h₁.1.trans h₂.1.symm
    | succ m ih =>
      intro t hkt hSum
      have hNextSum : (t + 1) + m = n := by
        rw [Nat.add_right_comm, Nat.add_assoc] at *
        exact hSum
      have htLt : t < n :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le.intro hNextSum)
      have hNextEq : anc₁ (t + 1) = anc₂ (t + 1) :=
        ih (t + 1) (Nat.le_trans hkt (Nat.le_succ t)) hNextSum
      have hAncNext : AncFrom K n y_n (t + 1) (anc₁ (t + 1)) :=
        ancFrom_of_backwardAnc h₁ m (t + 1) (Nat.le_trans hkt (Nat.le_succ t)) hNextSum
      have hStep₂ : K t (anc₂ t) (anc₁ (t + 1)) := by
        rw [hNextEq]
        exact h₂.2 t hkt htLt
      exact hNoMerge t (anc₁ (t + 1)) htLt hAncNext (anc₁ t) (anc₂ t) (h₁.2 t hkt htLt) hStep₂
  intro t hkt htn
  have hEx : ∃ d, t + d = n := Nat.le.dest htn
  obtain ⟨d, hd⟩ := hEx
  exact hDiff d t hkt hd

/-- **Exact characterization of backward ancestry uniqueness (`unique_backward_ancestry_iff_no_merge`):**
Every backward ancestral segment into `(n, y_n)` from `k ≤ n` is unique iff `NoMergeAt K t y`
holds at every backward-reachable `(t + 1, y)` with `t < n`. -/
theorem unique_backward_ancestry_iff_no_merge (K : ContRel X) (n : Nat) (y_n : X) :
    (∀ k, k ≤ n → ∀ anc₁ anc₂ : Nat → X, BackwardAnc K k n y_n anc₁ → BackwardAnc K k n y_n anc₂ →
      ∀ t, k ≤ t → t ≤ n → anc₁ t = anc₂ t) ↔
    (∀ t y, t < n → AncFrom K n y_n (t + 1) y → NoMergeAt K t y) := by
  refine ⟨fun hUniq t y htLt hAnc x₁ x₂ hK₁ hK₂ => ?_,
    fun hNoMerge k _ anc₁ anc₂ h₁ h₂ t hkt htn =>
      unique_backward_ancestry_of_no_merge K n y_n hNoMerge (Nat.le_trans hkt htn) h₁ h₂ t hkt htn⟩
  obtain ⟨anc, ⟨hAncN, hAncStep⟩, hAncT1⟩ := extract_backward_anc hAnc
  let anc₁ : Nat → X := fun j => if j ≤ t then x₁ else anc j
  let anc₂ : Nat → X := fun j => if j ≤ t then x₂ else anc j
  have mkAnc : ∀ {x}, K t x y → BackwardAnc K t n y_n (fun j => if j ≤ t then x else anc j) := by
    intro x hKx
    refine ⟨?_, fun j hjLe hjLt => ?_⟩
    · dsimp only
      have hNot : ¬ (n ≤ t) := Nat.not_le_of_gt htLt
      rw [if_neg hNot]
      exact hAncN
    · dsimp only
      cases Nat.lt_or_eq_of_le hjLe with
      | inl hjGt =>
        have hNot1 : ¬ (j ≤ t) := Nat.not_le_of_gt hjGt
        have hNot2 : ¬ (j + 1 ≤ t) := Nat.not_le_of_gt (Nat.lt_trans hjGt (Nat.lt_succ_self j))
        rw [if_neg hNot1, if_neg hNot2]
        exact hAncStep j hjGt hjLt
      | inr hjEq =>
        rw [← hjEq]
        have hNot2 : ¬ (t + 1 ≤ t) := Nat.not_succ_le_self t
        rw [if_pos (Nat.le_refl t), if_neg hNot2, hAncT1]
        exact hKx
  have hEq := hUniq t (Nat.le_of_lt htLt) anc₁ anc₂ (mkAnc hK₁) (mkAnc hK₂) t
    (Nat.le_refl t) (Nat.le_of_lt htLt)
  change (if t ≤ t then x₁ else anc t) = (if t ≤ t then x₂ else anc t) at hEq
  rw [if_pos (Nat.le_refl t), if_pos (Nat.le_refl t)] at hEq
  exact hEq

/-! ## Informational / Organizational Invariants Preserved & Erased Under Split/Merge -/

/-- A state predicate `Inv : Nat → X → Prop` is forward-preserved by `K` when every continuation
step carries `Inv t x` to `Inv (t + 1) y`. -/
def KeepsForwardInvariant (K : ContRel X) (Inv : Nat → X → Prop) : Prop :=
  ∀ t x y, K t x y → Inv t x → Inv (t + 1) y

/-- Any organizational invariant `Inv` that is `Modal.Closed` under `Agree` at `t + 1` and
forward-preserved by `K` is inherited by BOTH daughter branches `y₁, y₂` of a split (and all states
`Agree`-indistinguishable from either daughter). -/
theorem split_daughters_inherit_closed_invariant (K : ContRel X)
    {Inv : Nat → X → Prop} (hKeeps : KeepsForwardInvariant K Inv)
    {Agree : X → X → Prop} (hClosed : Closed Agree (Inv (t + 1)))
    {x y₁ y₂ : X} (hSplit : SplitAt K t x y₁ y₂) (hInv : Inv t x) :
    Inv (t + 1) y₁ ∧ Inv (t + 1) y₂ ∧
      (∀ z, Agree y₁ z → Inv (t + 1) z) ∧ (∀ z, Agree y₂ z → Inv (t + 1) z) :=
  have hy₁ : Inv (t + 1) y₁ := hKeeps t x y₁ hSplit.1 hInv
  have hy₂ : Inv (t + 1) y₂ := hKeeps t x y₂ hSplit.2.1 hInv
  ⟨hy₁, hy₂, fun z hz => hClosed y₁ hy₁ z hz, fun z hz => hClosed y₂ hy₂ z hz⟩

/-- Any forward-preserved invariant held by EITHER merging predecessor is inherited by the merged
successor `y` and every state `Agree`-indistinguishable from `y`. -/
theorem merge_target_inherits_closed_invariant (K : ContRel X)
    {Inv : Nat → X → Prop} (hKeeps : KeepsForwardInvariant K Inv)
    {Agree : X → X → Prop} (hClosed : Closed Agree (Inv (t + 1)))
    {x₁ x₂ y : X} (hMerge : MergeAt K t x₁ x₂ y) (hSome : Inv t x₁ ∨ Inv t x₂) :
    Inv (t + 1) y ∧ ∀ z, Agree y z → Inv (t + 1) z :=
  have hy : Inv (t + 1) y := match hSome with
    | .inl h₁ => hKeeps t x₁ y hMerge.1 h₁
    | .inr h₂ => hKeeps t x₂ y hMerge.2.1 h₂
  ⟨hy, fun z hz => hClosed y hy z hz⟩

/-- **Merge information-erasure theorem (`merge_fiber_split_erases_ancestry`):**
When two predecessors `x₁ ≠ x₂` merge into the same post-merge state `y` (`MergeAt K t x₁ x₂ y`)
and a post-merge readout `postMap : X → X` factors through `K t` (`∀ a b, K t a b → postMap a = b`),
no `postMap`-closed classifier can be both sound and complete for any distinction separating `x₁`
and `x₂` (`agree_refutes_exact_classifier`). -/
theorem merge_fiber_split_erases_ancestry (K : ContRel X)
    {t : Nat} {x₁ x₂ y : X} (hMerge : MergeAt K t x₁ x₂ y)
    (postMap : X → X) (hFactor : ∀ a b, K t a b → postMap a = b)
    {AncProp : X → Prop} (hYes : AncProp x₁) (hNo : ¬ AncProp x₂)
    (cert : X → Prop) (hClosed : Closed (fun a b => postMap a = postMap b) cert) :
    ((∀ u, cert u → AncProp u) → ¬ cert x₁) ∧
    ((∀ u, AncProp u → cert u) → cert x₂) ∧
    ¬ ((∀ u, AncProp u → cert u) ∧ (∀ u, cert u → AncProp u)) :=
  agree_refutes_exact_classifier (Agree := fun a b => postMap a = postMap b) (TailProp := AncProp)
    ((hFactor x₁ y hMerge.1).trans (hFactor x₂ y hMerge.2.1).symm)
    hYes hNo cert hClosed

end SplitMergeContinuations

/-! ## Concrete Split & Merge Counterexample Witnesses, `验 ⊭`, & `独 ⊭` -/

namespace SplitWitness

set_option genInjectivity false in
inductive Cell | mother | daughterL | daughterR

def splitLink : ContRel Cell
  | 0, .mother, .daughterL => True
  | 0, .mother, .daughterR => True
  | 0, .mother, .mother => False
  | 0, .daughterL, .mother => False
  | 0, .daughterL, .daughterL => False
  | 0, .daughterL, .daughterR => False
  | 0, .daughterR, .mother => False
  | 0, .daughterR, .daughterL => False
  | 0, .daughterR, .daughterR => False
  | _ + 1, c, d => c = d

def orgTag : Cell → Nat
  | .mother => 1
  | .daughterL => 1
  | .daughterR => 1

def orgInv (_ : Nat) (c : Cell) : Prop := orgTag c = 1

def trajL : Nat → Cell
  | 0 => .mother
  | _ + 1 => .daughterL

def trajR : Nat → Cell
  | 0 => .mother
  | _ + 1 => .daughterR

set_option genInjectivity false in
structure SplitResult : Prop where
  isSplit : SplitAt splitLink 0 .mother .daughterL .daughterR
  trajLeft : ForwardTraj splitLink .mother 2 trajL
  trajRight : ForwardTraj splitLink .mother 2 trajR
  trajectoriesDiverge : trajL 1 ≠ trajR 1
  keepsOrg : KeepsForwardInvariant splitLink orgInv
  daughtersInherit : orgInv 1 .daughterL ∧ orgInv 1 .daughterR

theorem split_witness_holds : SplitResult := by
  refine ⟨⟨trivial, trivial, fun h => Cell.noConfusion h⟩,
    ⟨rfl, fun t _ => match t with | 0 => trivial | _ + 1 => rfl⟩,
    ⟨rfl, fun t _ => match t with | 0 => trivial | _ + 1 => rfl⟩,
    fun h => Cell.noConfusion h, ?_, rfl, rfl⟩
  intro t x y hK hx
  cases t with
  | zero =>
    cases x <;> cases y <;> first | rfl | exact False.elim hK
  | succ _ =>
    cases hK
    exact hx

/-- No bijection `Reidentify Cell Cell` can map `splitLink 0` one-to-one while covering both
`.daughterL` and `.daughterR` from `.mother` alone: one daughter has no preimage equal to `.mother`
under a single-valued continuation map. -/
theorem split_breaks_single_bijective_continuation (f : Cell → Cell) :
    ¬ (f .mother = .daughterL ∧ f .mother = .daughterR) :=
  fun ⟨hL, hR⟩ => Cell.noConfusion (hL.symm.trans hR)

end SplitWitness

namespace MergeWitness

set_option genInjectivity false in
inductive Cell | ancA | ancB | fused

def mergeLink : ContRel Cell
  | 0, .ancA, .fused => True
  | 0, .ancB, .fused => True
  | 0, .ancA, .ancA => False
  | 0, .ancA, .ancB => False
  | 0, .ancB, .ancA => False
  | 0, .ancB, .ancB => False
  | 0, .fused, .ancA => False
  | 0, .fused, .ancB => False
  | 0, .fused, .fused => False
  | _ + 1, c, d => c = d

def postReadout : Cell → Cell
  | .ancA => .fused
  | .ancB => .fused
  | .fused => .fused

def isAncA : Cell → Prop
  | .ancA => True
  | .ancB => False
  | .fused => False

def ancPathA : Nat → Cell
  | 0 => .ancA
  | _ + 1 => .fused

def ancPathB : Nat → Cell
  | 0 => .ancB
  | _ + 1 => .fused

set_option genInjectivity false in
structure MergeResult : Prop where
  isMerge : MergeAt mergeLink 0 .ancA .ancB .fused
  ancPathAValid : BackwardAnc mergeLink 0 1 .fused ancPathA
  ancPathBValid : BackwardAnc mergeLink 0 1 .fused ancPathB
  ancestorsDiverge : ancPathA 0 ≠ ancPathB 0
  ancestryErased : ∀ cert : Cell → Prop,
    Closed (fun u v => postReadout u = postReadout v) cert →
    ¬ ((∀ u, isAncA u → cert u) ∧ (∀ u, cert u → isAncA u))

theorem merge_witness_holds : MergeResult where
  isMerge := ⟨trivial, trivial, fun h => Cell.noConfusion h⟩
  ancPathAValid := ⟨rfl, fun t _ hlt => match t with
    | 0 => trivial
    | k + 1 => False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ k) (Nat.le_of_succ_le_succ hlt))⟩
  ancPathBValid := ⟨rfl, fun t _ hlt => match t with
    | 0 => trivial
    | k + 1 => False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ k) (Nat.le_of_succ_le_succ hlt))⟩
  ancestorsDiverge := fun h => Cell.noConfusion h
  ancestryErased := fun cert hClosed =>
    (merge_fiber_split_erases_ancestry mergeLink
      (t := 0) (x₁ := .ancA) (x₂ := .ancB) (y := .fused)
      ⟨trivial, trivial, fun h => Cell.noConfusion h⟩
      postReadout (fun a b hK => by cases a <;> cases b <;> first | rfl | exact False.elim hK)
      (AncProp := isAncA) trivial (fun h => h) cert hClosed).2.2

end MergeWitness

/-- Prefix extractor for step-indexed uniqueness monitoring. -/
def uniqPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, tr => tr 0 :: uniqPrefix n (fun k => tr (k + 1))

def delayedSplitTrace (T : Nat) : Nat → Bool :=
  fun n => Nat.ble (n + 1) T

theorem uniqPrefix_delayed_eq (T : Nat) :
    uniqPrefix T (fun _ => true) = uniqPrefix T (delayedSplitTrace T) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    have hHead : delayedSplitTrace (k + 1) 0 = true := rfl
    have hTail : (fun m => delayedSplitTrace (k + 1) (m + 1)) = delayedSplitTrace k := rfl
    show true :: uniqPrefix k (fun _ => true) =
      delayedSplitTrace (k + 1) 0 :: uniqPrefix k (fun m => delayedSplitTrace (k + 1) (m + 1))
    rw [hHead, hTail, ih]

theorem delayedSplitTrace_at_self (T : Nat) :
    delayedSplitTrace T T = false := by
  induction T with
  | zero => rfl
  | succ k ih => exact ih

/-- **Model-World Boundary (`验 ⊭`) for Item 8:**
Observing unique one-to-one organizational continuation over any finite prefix of `T` steps cannot
certify absence of future split or merge (`agree_refutes_exact_classifier`). -/
theorem item8_finite_prefix_cannot_certify_no_split_merge (T : Nat)
    (cert : (Nat → Bool) → Prop)
    (hClosed : Closed (fun a b => uniqPrefix T a = uniqPrefix T b) cert) :
    ¬ ((∀ tr, (∀ n, tr n = true) → cert tr) ∧ (∀ tr, cert tr → (∀ n, tr n = true))) :=
  (agree_refutes_exact_classifier (Agree := fun a b => uniqPrefix T a = uniqPrefix T b)
    (TailProp := fun tr => ∀ n, tr n = true)
    (uniqPrefix_delayed_eq T)
    (fun _ => rfl)
    (fun hAll => Bool.noConfusion ((delayedSplitTrace_at_self T).symm.trans (hAll T)))
    cert hClosed).2.2

/-- **Evaluative Boundary (`独 ⊭`) for Item 8:**
Organizational identity preservation, split branching, and merge erasure never entail any normative
preference over which branch or ancestor ought to be chosen (`Independent.cannot_entail`). -/
theorem item8_identity_cannot_entail_normative {D V : Type}
    (identityLaw : D → V → Prop) (ind : Independent identityLaw)
    {Target : V → Prop} {d : D} {v : V} (holds : identityLaw d v)
    {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', identityLaw d' v' → Target v') :=
  ind.cannot_entail holds fails

end Item8SplitMergeIdentity

end RemainingFormalClosures
