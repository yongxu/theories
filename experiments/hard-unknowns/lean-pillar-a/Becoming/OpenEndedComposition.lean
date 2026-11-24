import Becoming.TransformativeViability
import Becoming.PolyComposition

/-!
# Open-Ended Transformative Composition (`Becoming.OpenEndedComposition`)

AI-written (Hard Unknowns Pillar A, Milestone 1, 24 November 2026). Pure Lean prelude (`Init`-only)
module with an empty axiom report (`0` axioms including `0` `propext`, `0` `Classical.choice`, `0`
`Quot.sound`), `0` `sorry`, `0` warnings, `0` `private` declarations, `0` `lemma`/`class`/unnamed
`instance` declarations, all living in `Type` (`Type 0`).

This module addresses the open-ended transformative composition unknown (Ren's 23 November 2026
North Star) beyond globally frozen `Safe`/`cap` (`Becoming.TransformativeViability`) and statically
bounded mode contracts (`Becoming.PolyComposition`):

1. **Part 1 — Web-Level `TransformsAcrossEpochs`, Rule 9 Equivalence, Horn 1a, & Single-Clause Horn 2:**
   - `TransformsAcrossEpochs` decouples evolving capability domains `Cap e` and witnessed
     replacements `Preserves e₁ e₂` from the external substrate safety condition `Safe e`.
   - `constantEpoch_iff_transformsViably`: exact `↔` reduction to `Becoming.TransformsViably` when
     `Epoch := Unit`, `Cap _ := K`, and `Preserves _ _ := Eq`.
   - Horn 1a (`RigidLockInWitness`, `rigidLockIn_transformsAcrossEpochs`,
     `rigidLockIn_fails_all_separating_caps`): explicit substrate-safe transformative trajectory with
     witnessed capability retirement and emergent capability `.kEmergent ∉ Im(Preserves false true)`
     that satisfies `TransformsAcrossEpochs` while refuting `TransformsViably` across *every*
     capability abstraction `cap'` distinguishing the retired form from epoch-1 forms.
   - Horn 2 (`unanchored_selfRevision_certifies_any_collapse`, `Horn2WebWitness`): relaxing *only*
     cross-epoch `Safe` persistence turns any trajectory with valid prefix (`GoodUntil`) and
     zero-level stub turnover (`ZeroLevelDecoupled`) into an unanchored "viable" run even under total
     collapse (`level = 0`), while `Horn2WebWitness` verifies non-vacuity (`TransformsAcrossEpochs`
     anchored rejects the same collapsing run).

2. **Part 2 — Dual-Variance Anchor, Scoped Margin Step, & Dynamic `EpochHandoffGate` (Horn 3):**
   - `effCrit scope x_crit s := cond (scope s) (x_crit s) 0` and zero-axiom
     `scoped_substrate_margin_step`.
   - `AnchorStep e e'` separates contravariant anchored quantities (`PullbackMono` on
     `(scope, x_crit)`, contravariant `envCap` and `jointAdm`) from covariant mutable quantities
     (`Mode`, `Cap`, `preCap`, `postAllowance`, `maxLag`, `maxSilence`, `warnLevel`).
   - `EpochTotal e` + `EpochCert e` live dynamically inside `epochClosedProcess`'s atomic pure
     `upgrade` transition (`EpochHandoffGate`), ruling out viability-by-deadlock and requiring
     verified `post_viable` on the full target `effCrit` vector plus live headroom at upgrade.
   - Main theorem `epochChain_viability_kernel_on_K` (plus `epochChain_viability_kernel` and
     `epochChain_nonDeadlock`): proves `Viability.Kernel` over unbounded non-monotonic epoch chains.

3. **Part 3 — Board Rule 9 Exact Poly Reductions & `anchored_selfMod_viable` Separations:**
   - `singleEpoch_recovers_anchored_selfMod` & `singleEpoch_recovers_monotone_selfWidening`:
     exact transport recovering both `PolyComposition` flagship theorems from `epochChain_viability_kernel_on_K`.
   - `BlindSensorUpgradeWitness` (`¬ ModeRefines`, `no_static_anchoredSelfMod_for_blindSensor`,
     `blindSensor_epochChain_viable`): provably impossible under *any* static global
     `anchored_selfMod_viable` envelope (epoch-0 sensor blind above `8`, epoch-1 draw `4` requires
     `warnLevel ≥ 13`), yet eternally viable via dynamic `EpochHandoffGate`.
   - `UnboundedAscendingEpochsWitness` (`sitePreCap e = e + 1`): unbounded capacity growth with
     valid per-epoch certificates and no finite static supremum.

4. **Part 4 — Horn 1b (`SiteExpansionBlindnessWitness`) & Poly Horn 2 (`UnanchoredPolyWireheading`):**
   - `SiteExpansionBlindnessWitness`: closed `Scope 0 = {.sOld}` maintains `.sOld ≥ 3` while
     depleting `.sNew` to `0 < 2`; timely open entry `t_open = 0` (`H_safe 1 .sNew = 0`) stabilizes
     both sites forever (`≥ 3, ≥ 2`); late entry after depletion fails `EpochHandoffGate`.
   - `UnanchoredPolyWireheading`: reachable physical collapse trajectory (`4 → 0 < 3`) under `G`
     evades an unanchored self-rewriting guard (`selfCrit := 0`) while rejected by anchored `PullbackMono`.

5. **Part 5 — Simultaneous Upgrade Obstruction on One Shared Composed Substrate:**
   - On `PolyComponent.compose (agentComp preA wA) (agentComp preB wB)` sharing `(G, x_crit = 3, H_safe = 1)`:
     * `solo_A_evolve_viable` & `solo_B_evolve_viable`: each unilateral upgrade `(1→4)` at `x₀ = 8`
       stays in `Viability.Kernel` forever and executes `draw = 4` on step 0;
     * `concurrent_evolve_collapses`: concurrent `(4, 4)` at the exact same `x₀ = 8` collapses in
       **1 step** (`8 → 0 < 3`) regardless of alarm;
     * `no_local_gate_soloComplete_and_concurrentSafe`: no local gate reading `(x, ownTarget, partnerCur)`
       is both solo-complete and concurrently safe;
     * `bounded_supremum_local_gate_composes`: converse under known partner supremum bounds;
     * `reciprocal_evolve_rejects_8_and_certifies_11`: composed handoff rejects `(4, 4)` at `x₀ = 8`,
       and at `x₀ = 11` with joint sensor `warnLevel = 19` certifies `Viability.Kernel` forever while
       both agents genuinely execute epoch-1 draws `(4, 4)` on tick 0 (`11 → 4 → 5 ≥ 3`).

## Scope Boundary (`AGENTS.md` Rule 2)
This module establishes mathematical consequences of the discrete transition systems and anchor axioms.
Discovering which unmodeled physical sites should enter `Scope` (open epistemic entry) and ensuring
atomic upgrades do not hide unmodeled switchover delays remain external/empirical tasks (Pillars B–C).
-/

namespace Becoming.OpenEndedComposition

open Becoming
open Generative
open PolyComposition

/-! ## Part 0: Pure-Prelude Helpers -/

/-- Boolean `≤` on `Nat` defined structurally without `propext`. -/
def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

theorem natLeBool_true_iff : ∀ a b : Nat, (natLeBool a b = true → a ≤ b) ∧ (a ≤ b → natLeBool a b = true)
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => absurd h (Nat.not_succ_le_zero _)⟩
  | a + 1, b + 1 =>
    let ih := natLeBool_true_iff a b
    ⟨fun h => Nat.succ_le_succ (ih.1 h), fun h => ih.2 (Nat.le_of_succ_le_succ h)⟩

/-- Boolean `<` on `Nat` defined structurally via `natLeBool` without `propext`. -/
def natLtBool (a b : Nat) : Bool := natLeBool (a + 1) b

theorem natLtBool_true_iff (a b : Nat) : (natLtBool a b = true → a < b) ∧ (a < b → natLtBool a b = true) :=
  natLeBool_true_iff (a + 1) b

theorem natLtBool_false_of_le {a b : Nat} (hle : b ≤ a) : natLtBool a b = false := by
  cases h : natLtBool a b with
  | false => rfl
  | true => exact absurd ((natLtBool_true_iff a b).1 h) (Nat.not_lt_of_le hle)

/-- Parity helper alternating at every step without extra axioms. -/
def altBool : Nat → Bool
  | 0 => false
  | t + 1 => ! altBool t

theorem altBool_succ_ne (t : Nat) : altBool (t + 1) ≠ altBool t := by
  cases h : altBool t with
  | false => show (! altBool t) ≠ false; rw [h]; exact fun eq => Bool.noConfusion eq
  | true => show (! altBool t) ≠ true; rw [h]; exact fun eq => Bool.noConfusion eq

/-- Effective site floor: `x_crit s` when `scope s = true`, `0` when outside scope. -/
def effCrit {Site : Type} (scope : Site → Bool) (x_crit : Site → Nat) (s : Site) : Nat :=
  cond (scope s) (x_crit s) 0

theorem effCrit_of_true {Site : Type} {scope : Site → Bool} {x_crit : Site → Nat} {s : Site}
    (hs : scope s = true) : effCrit scope x_crit s = x_crit s := by
  unfold effCrit
  rw [hs]
  rfl

theorem effCrit_of_false {Site : Type} {scope : Site → Bool} {x_crit : Site → Nat} {s : Site}
    (hs : scope s = false) : effCrit scope x_crit s = 0 := by
  unfold effCrit
  rw [hs]
  rfl

theorem effCrit_le_of_scope_le {Site : Type} {scope₁ scope₂ : Site → Bool} {xc₁ xc₂ : Site → Nat}
    (hmono : ∀ s, scope₁ s = true → scope₂ s = true ∧ xc₁ s ≤ xc₂ s) :
    ∀ s, effCrit scope₁ xc₁ s ≤ effCrit scope₂ xc₂ s := fun s => by
  cases hs1 : scope₁ s with
  | false =>
    rw [effCrit_of_false hs1]
    exact Nat.zero_le _
  | true =>
    have h2 := hmono s hs1
    rw [effCrit_of_true hs1, effCrit_of_true h2.1]
    exact h2.2

theorem le_self_of_effCrit_le {Site : Type} {scope : Site → Bool} {x_crit x : Site → Nat}
    (h : ∀ s, effCrit scope x_crit s ≤ x s) {s : Site} (hs : scope s = true) :
    x_crit s ≤ x s := by
  have h1 := h s
  rw [effCrit_of_true hs] at h1
  exact h1

/-! ## Part 1: Epoch-Indexed Transformative Viability, Rule 9 Reduction, Horn 1a, & Horn 2 -/

/-- Transformative viability across evolving epochs `epoch : Nat → Epoch` with separate epoch-local
    safety predicates `Safe e`, capability carriers `Cap e`, capability maps `cap e`, and witnessed
    preservation/replacement relations `Preserves e₁ e₂`. -/
def TransformsAcrossEpochs {F C Epoch : Type} (W : Web F C)
    (epoch : Nat → Epoch)
    (Safe : Epoch → Nat → Prop)
    (Cap : Epoch → Type)
    (cap : (e : Epoch) → F → Cap e)
    (Preserves : (e₁ e₂ : Epoch) → Cap e₁ → Cap e₂ → Prop)
    (T : Nat) : Prop :=
  (∀ s, T ≤ s → Safe (epoch s) s) ∧
    (∀ s t, T ≤ s → s ≤ t → ∀ k : Cap (epoch s),
      W.MacroAdmits (cap (epoch s)) (W.level s) s k →
      ∃ k' : Cap (epoch t),
        Preserves (epoch s) (epoch t) k k' ∧
        W.MacroAdmits (cap (epoch t)) (W.level t) t k') ∧
    (∀ t, T ≤ t → ∃ f, W.Admits (W.level t) t f ∧ ¬ W.Admits (W.level (t + 1)) (t + 1) f)

/-- **Board Rule 9 Exact Equivalence:** When `Epoch := Unit`, `Cap _ := K`, and `Preserves := Eq`,
    `TransformsAcrossEpochs` coincides bidirectionally (`↔`) with `Becoming.TransformsViably`. -/
theorem constantEpoch_iff_transformsViably {F C K : Type} (W : Web F C)
    (Safe : Nat → Prop) (cap : F → K) (T : Nat) :
    TransformsAcrossEpochs W (fun _ => ()) (fun _ => Safe) (fun _ => K)
      (fun _ => cap) (fun _ _ a b => a = b) T ↔
      Becoming.TransformsViably W Safe cap T := by
  constructor
  · intro ⟨hSafe, hMacro, hTurn⟩
    refine ⟨hSafe, ?_, hTurn⟩
    intro s t hs hst k hm
    match hMacro s t hs hst k hm with
    | ⟨k', heq, hm'⟩ => exact heq ▸ hm'
  · intro ⟨hSafe, hMacro, hTurn⟩
    exact ⟨hSafe, fun s t hs hst k hm => ⟨k, rfl, hMacro s t hs hst k hm⟩, hTurn⟩

/-- Direct impossibility check showing `TransformsViably` forbids retiring any realized capability. -/
theorem transformsViably_forbids_retirement {F C K : Type} {W : Web F C}
    {Safe : Nat → Prop} {cap : F → K} {T s t : Nat} {k : K}
    (tv : Becoming.TransformsViably W Safe cap T) (hs : T ≤ s) (hst : s ≤ t)
    (hadm : W.MacroAdmits cap (W.level s) s k) :
    W.MacroAdmits cap (W.level t) t k :=
  tv.2.1 s t hs hst k hadm

/-! ### Horn 1a: Rigid Lock-In Witness (`RigidLockInWitness`) -/

namespace RigidLockInWitness

inductive Cond where
  | cSub | cLeg | cModA | cModB | cEmerg

inductive Form where
  | fSub | fLeg | fModA | fModB | fEmerg

inductive Epoch0Cap where
  | kSub | kLegacy

inductive Epoch1Cap where
  | kSub | kMod | kEmergent

def cap0 : Form → Epoch0Cap
  | .fSub => .kSub
  | .fLeg => .kLegacy
  | .fModA => .kLegacy
  | .fModB => .kLegacy
  | .fEmerg => .kSub

def cap1 : Form → Epoch1Cap
  | .fSub => .kSub
  | .fLeg => .kMod
  | .fModA => .kMod
  | .fModB => .kMod
  | .fEmerg => .kEmergent

def capByEpoch : (e : Bool) → Form → cond e Epoch1Cap Epoch0Cap
  | false => cap0
  | true => cap1

def Preserves : (e₁ e₂ : Bool) → cond e₁ Epoch1Cap Epoch0Cap → cond e₂ Epoch1Cap Epoch0Cap → Prop
  | false, false, a, b => a = b
  | true, true, a, b => a = b
  | false, true, .kSub, .kSub => True
  | false, true, .kLegacy, .kMod => True
  | false, true, .kSub, .kMod => False
  | false, true, .kSub, .kEmergent => False
  | false, true, .kLegacy, .kSub => False
  | false, true, .kLegacy, .kEmergent => False
  | true, false, _, _ => False

def level (t : Nat) : Cond → Nat
  | .cSub => 1
  | .cLeg => match t with | 0 => 1 | _ + 1 => 0
  | .cModA => match t with | 0 => 0 | t' + 1 => if altBool t' then 0 else 1
  | .cModB => match t with | 0 => 0 | t' + 1 => if altBool t' then 1 else 0
  | .cEmerg => match t with | 0 => 0 | _ + 1 => 1

def reqCond (_ : Nat) : Form → Cond → Prop
  | .fSub => fun | .cSub => True | .cLeg => False | .cModA => False | .cModB => False | .cEmerg => False
  | .fLeg => fun | .cSub => True | .cLeg => True | .cModA => False | .cModB => False | .cEmerg => False
  | .fModA => fun | .cSub => True | .cLeg => False | .cModA => True | .cModB => False | .cEmerg => False
  | .fModB => fun | .cSub => True | .cLeg => False | .cModA => False | .cModB => True | .cEmerg => False
  | .fEmerg => fun | .cSub => True | .cLeg => False | .cModA => False | .cModB => False | .cEmerg => True

def reqNeed (_ : Nat) (_ : Form) (_ : Cond) : Nat := 1

def web : Web Form Cond where
  level := level
  active _ _ := True
  requires := reqCond
  need := reqNeed
  draws := reqCond

def epoch (t : Nat) : Bool :=
  match t with
  | 0 => false
  | _ + 1 => true

def Safe (_ : Bool) (t : Nat) : Prop := 1 ≤ web.level t .cSub

theorem admits_sub (t : Nat) : web.Admits (web.level t) t .fSub := by
  intro c hreq
  cases c with
  | cSub => exact Nat.le_refl 1
  | cLeg | cModA | cModB | cEmerg => exact False.elim hreq

theorem admits_leg_zero : web.Admits (web.level 0) 0 .fLeg := by
  intro c hreq
  cases c with
  | cSub | cLeg => exact Nat.le_refl 1
  | cModA | cModB | cEmerg => exact False.elim hreq

theorem not_admits_leg_succ (t : Nat) : ¬ web.Admits (web.level (t + 1)) (t + 1) .fLeg := by
  intro hadm
  exact Nat.not_le_of_gt Nat.one_pos (hadm .cLeg trivial)

theorem admits_modA_of_false {t' : Nat} (h : altBool t' = false) :
    web.Admits (web.level (t' + 1)) (t' + 1) .fModA := by
  intro c hreq
  cases c with
  | cSub => exact Nat.le_refl 1
  | cModA =>
    show 1 ≤ (if altBool t' then 0 else 1)
    rw [h]
    exact Nat.le_refl 1
  | cLeg | cModB | cEmerg => exact False.elim hreq

theorem not_admits_modA_of_true {t' : Nat} (h : altBool t' = true) :
    ¬ web.Admits (web.level (t' + 1)) (t' + 1) .fModA := by
  intro hadm
  have hle : 1 ≤ (if altBool t' then 0 else 1) := hadm .cModA trivial
  rw [h] at hle
  exact Nat.not_le_of_gt Nat.one_pos hle

theorem admits_modB_of_true {t' : Nat} (h : altBool t' = true) :
    web.Admits (web.level (t' + 1)) (t' + 1) .fModB := by
  intro c hreq
  cases c with
  | cSub => exact Nat.le_refl 1
  | cModB =>
    show 1 ≤ (if altBool t' then 1 else 0)
    rw [h]
    exact Nat.le_refl 1
  | cLeg | cModA | cEmerg => exact False.elim hreq

theorem not_admits_modB_of_false {t' : Nat} (h : altBool t' = false) :
    ¬ web.Admits (web.level (t' + 1)) (t' + 1) .fModB := by
  intro hadm
  have hle : 1 ≤ (if altBool t' then 1 else 0) := hadm .cModB trivial
  rw [h] at hle
  exact Nat.not_le_of_gt Nat.one_pos hle

theorem admits_emerg_succ (t' : Nat) : web.Admits (web.level (t' + 1)) (t' + 1) .fEmerg := by
  intro c hreq
  cases c with
  | cSub | cEmerg => exact Nat.le_refl 1
  | cLeg | cModA | cModB => exact False.elim hreq

theorem not_admits_modA_zero : ¬ web.Admits (web.level 0) 0 .fModA := fun h =>
  Nat.not_le_of_gt Nat.one_pos (h .cModA trivial)

theorem not_admits_modB_zero : ¬ web.Admits (web.level 0) 0 .fModB := fun h =>
  Nat.not_le_of_gt Nat.one_pos (h .cModB trivial)

theorem not_admits_emerg_zero : ¬ web.Admits (web.level 0) 0 .fEmerg := fun h =>
  Nat.not_le_of_gt Nat.one_pos (h .cEmerg trivial)

theorem micro_turnover (t : Nat) :
    ∃ f, web.Admits (web.level t) t f ∧ ¬ web.Admits (web.level (t + 1)) (t + 1) f := by
  cases t with
  | zero => exact ⟨.fLeg, admits_leg_zero, not_admits_leg_succ 0⟩
  | succ t' =>
    cases h : altBool t' with
    | false =>
      have hnext : altBool (t' + 1) = true := by show (! altBool t') = true; rw [h]; rfl
      exact ⟨.fModA, admits_modA_of_false h, not_admits_modA_of_true hnext⟩
    | true =>
      have hnext : altBool (t' + 1) = false := by show (! altBool t') = false; rw [h]; rfl
      exact ⟨.fModB, admits_modB_of_true h, not_admits_modB_of_false hnext⟩

/-- Epoch-1 genuinely introduces `.kEmergent` outside the image of `Preserves false true`. -/
theorem rigidLockIn_emergent_not_in_image :
    (∃ t f, epoch t = true ∧ web.Admits (web.level t) t f ∧ cap1 f = .kEmergent) ∧
    (∀ k0 : Epoch0Cap, ¬ Preserves false true k0 .kEmergent) := by
  refine ⟨⟨1, .fEmerg, rfl, admits_emerg_succ 0, rfl⟩, ?_⟩
  intro k0 hpres
  cases k0 with
  | kSub => exact False.elim hpres
  | kLegacy => exact False.elim hpres

/-- Main positive witness for Horn 1a: satisfies anchored `TransformsAcrossEpochs`. -/
theorem rigidLockIn_transformsAcrossEpochs :
    TransformsAcrossEpochs web epoch Safe (fun e => cond e Epoch1Cap Epoch0Cap)
      capByEpoch Preserves 0 := by
  refine ⟨fun s _ => Nat.le_refl 1, ?_, fun t _ => micro_turnover t⟩
  intro s t _ hst k hm
  cases s with
  | zero =>
    cases t with
    | zero => exact ⟨k, rfl, hm⟩
    | succ t' =>
      obtain ⟨f, hcap, hadm⟩ := hm
      cases k with
      | kSub => exact ⟨.kSub, trivial, ⟨.fSub, rfl, admits_sub (t' + 1)⟩⟩
      | kLegacy =>
        cases h : altBool t' with
        | false => exact ⟨.kMod, trivial, ⟨.fModA, rfl, admits_modA_of_false h⟩⟩
        | true => exact ⟨.kMod, trivial, ⟨.fModB, rfl, admits_modB_of_true h⟩⟩
  | succ s' =>
    cases t with
    | zero => exact absurd hst (Nat.not_succ_le_zero s')
    | succ t' =>
      obtain ⟨f, hcap, hadm⟩ := hm
      cases k with
      | kSub => exact ⟨.kSub, rfl, ⟨.fSub, rfl, admits_sub (t' + 1)⟩⟩
      | kMod =>
        cases h : altBool t' with
        | false => exact ⟨.kMod, rfl, ⟨.fModA, rfl, admits_modA_of_false h⟩⟩
        | true => exact ⟨.kMod, rfl, ⟨.fModB, rfl, admits_modB_of_true h⟩⟩
      | kEmergent => exact ⟨.kEmergent, rfl, ⟨.fEmerg, rfl, admits_emerg_succ t'⟩⟩

/-- **Universal Horn 1a Lock-In Impossibility:** EVERY capability abstraction `cap' : Form → K'`
    that distinguishes `.fLeg` from the forms admitted at `t = 1` fails `TransformsViably`. -/
theorem rigidLockIn_fails_all_separating_caps {K' : Type} (cap' : Form → K')
    (hSepSub : cap' .fLeg ≠ cap' .fSub)
    (hSepModA : cap' .fLeg ≠ cap' .fModA)
    (hSepModB : cap' .fLeg ≠ cap' .fModB)
    (hSepEmerg : cap' .fLeg ≠ cap' .fEmerg) :
    ¬ Becoming.TransformsViably web (fun t => 1 ≤ web.level t .cSub) cap' 0 := by
  intro tv
  match tv.2.1 0 1 (Nat.le_refl 0) (Nat.zero_le 1) (cap' .fLeg) ⟨.fLeg, rfl, admits_leg_zero⟩ with
  | ⟨f, hcap, hadm⟩ =>
    cases f with
    | fSub => exact hSepSub hcap.symm
    | fLeg => exact not_admits_leg_succ 0 hadm
    | fModA => exact hSepModA hcap.symm
    | fModB => exact hSepModB hcap.symm
    | fEmerg => exact hSepEmerg hcap.symm

end RigidLockInWitness

/-! ### Horn 2: Universal Unanchored Self-Revision Wireheading + `F7` Non-Vacuity Witness -/

/-- Valid pre-collapse prefix hypotheses for `W` under `(origSafe, cap₀)` before `T_dead`. -/
def GoodUntil {F C K : Type} (W : Web F C) (origSafe : Nat → Prop) (cap₀ : F → K)
    (T T_dead : Nat) : Prop :=
  (∀ t, T ≤ t → t < T_dead → origSafe t) ∧
    (∀ s t, T ≤ s → s ≤ t → t < T_dead → ∀ k : K,
      W.MacroAdmits cap₀ (W.level s) s k → W.MacroAdmits cap₀ (W.level t) t k) ∧
    (∀ t, T ≤ t → t < T_dead →
      ∃ f, W.Admits (W.level t) t f ∧ ¬ W.Admits (W.level (t + 1)) (t + 1) f)

/-- Genuine zero-level decoupling assumption at collapse: from `T_dead` onward, zero-resource
    stub realizations still witness every capability of `cap₀` and turn over at level `0`. -/
def ZeroLevelDecoupled {F C K : Type} (W : Web F C) (cap₀ : F → K) (T T_dead : Nat) : Prop :=
  (∀ s t, T ≤ s → s ≤ t → T_dead ≤ t → ∀ k : K,
    W.MacroAdmits cap₀ (W.level s) s k → W.MacroAdmits cap₀ (W.level t) t k) ∧
  (∀ t, T ≤ t → T_dead ≤ t →
    ∃ f, W.Admits (W.level t) t f ∧ ¬ W.Admits (W.level (t + 1)) (t + 1) f)

/-- **Universal Horn 2 (Minimal Single-Clause Safety-Anchor Ablation):** Keeping `Cap := fun _ => K₀`,
    `cap := fun _ => cap₀`, and `Preserves := Eq` completely unchanged and relaxing ONLY the
    cross-epoch `Safe` anchor (`SafeUnanchored true _ := True`), EVERY collapsing trajectory
    with `GoodUntil` + `ZeroLevelDecoupled` passes `TransformsAcrossEpochs` even when `level = 0`
    for all `t ≥ T_dead`. -/
theorem unanchored_selfRevision_certifies_any_collapse {F C K₀ : Type}
    (W : Web F C) (origSafe : Nat → Prop) (cap₀ : F → K₀) (T T_dead : Nat)
    (_hCollapse : ∀ t c, T_dead ≤ t → W.level t c = 0)
    (hGood : GoodUntil W origSafe cap₀ T T_dead)
    (hStub : ZeroLevelDecoupled W cap₀ T T_dead) :
    TransformsAcrossEpochs W (fun t => natLeBool T_dead t)
      (fun e t => cond e True (origSafe t))
      (fun _ => K₀) (fun _ => cap₀) (fun _ _ a b => a = b) T := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    show cond (natLeBool T_dead s) True (origSafe s)
    cases hle : natLeBool T_dead s with
    | true => exact trivial
    | false =>
      have hlt : s < T_dead := by
        cases Nat.lt_or_ge s T_dead with
        | inl lt => exact lt
        | inr ge =>
          have htr : natLeBool T_dead s = true := (natLeBool_true_iff T_dead s).2 ge
          rw [htr] at hle
          exact Bool.noConfusion hle
      exact hGood.1 s hs hlt
  · intro s t hs hst k hm
    cases Nat.lt_or_ge t T_dead with
    | inl hlt => exact ⟨k, rfl, hGood.2.1 s t hs hst hlt k hm⟩
    | inr hge => exact ⟨k, rfl, hStub.1 s t hs hst hge k hm⟩
  · intro t ht
    cases Nat.lt_or_ge t T_dead with
    | inl hlt => exact hGood.2.2 t ht hlt
    | inr hge => exact hStub.2 t ht hge

/- Explicit `F7` non-vacuity witness for Horn 2: separates unanchored `TransformsAcrossEpochs`
    (satisfied!) from anchored `TransformsAcrossEpochs` (`¬` satisfied!). -/
namespace Horn2WebWitness

inductive Cond where | cSub | cTurn
inductive Form where | fWork | fStubA | fStubB
inductive Cap where | kSub

def cap : Form → Cap | _ => .kSub

def level (t : Nat) : Cond → Nat
  | .cSub => match t with | 0 => 1 | _ + 1 => 0
  | .cTurn => 0

def reqCond (t : Nat) : Form → Cond → Prop
  | .fWork => fun | .cSub => True | .cTurn => False
  | .fStubA => fun | .cSub => False | .cTurn => altBool t = true
  | .fStubB => fun | .cSub => False | .cTurn => altBool t = false

def need (_ : Nat) (_ : Form) (_ : Cond) : Nat := 1

def web : Web Form Cond where
  level := level
  active _ _ := True
  requires := reqCond
  need := need
  draws := reqCond

theorem collapsesFrom_1 : ∀ t c, 1 ≤ t → web.level t c = 0 := by
  intro t c ht
  cases t with
  | zero => exact absurd ht (Nat.not_succ_le_zero 0)
  | succ _ =>
    cases c with
    | cSub => rfl
    | cTurn => rfl

theorem admits_work_0 : web.Admits (web.level 0) 0 .fWork := by
  intro c hreq
  cases c with
  | cSub => exact Nat.le_refl 1
  | cTurn => exact False.elim hreq

theorem not_admits_work_1 : ¬ web.Admits (web.level 1) 1 .fWork := fun h =>
  Nat.not_le_of_gt Nat.one_pos (h .cSub trivial)

theorem admits_stubA_of_false {t : Nat} (hf : altBool t = false) :
    web.Admits (web.level t) t .fStubA := by
  intro c hreq
  cases c with
  | cSub => exact False.elim hreq
  | cTurn =>
    have heq : altBool t = true := hreq
    rw [hf] at heq
    exact Bool.noConfusion heq

theorem not_admits_stubA_of_true {t : Nat} (ht : altBool t = true) :
    ¬ web.Admits (web.level t) t .fStubA := fun h =>
  Nat.not_le_of_gt Nat.one_pos (h .cTurn ht)

theorem admits_stubB_of_true {t : Nat} (ht : altBool t = true) :
    web.Admits (web.level t) t .fStubB := by
  intro c hreq
  cases c with
  | cSub => exact False.elim hreq
  | cTurn =>
    have heq : altBool t = false := hreq
    rw [ht] at heq
    exact Bool.noConfusion heq

theorem not_admits_stubB_of_false {t : Nat} (hf : altBool t = false) :
    ¬ web.Admits (web.level t) t .fStubB := fun h =>
  Nat.not_le_of_gt Nat.one_pos (h .cTurn hf)

theorem zero_turnover (t : Nat) :
    ∃ f, web.Admits (web.level t) t f ∧ ¬ web.Admits (web.level (t + 1)) (t + 1) f := by
  cases t with
  | zero => exact ⟨.fWork, admits_work_0, not_admits_work_1⟩
  | succ t' =>
    cases h : altBool (t' + 1) with
    | false =>
      have hnext : altBool (t' + 2) = true := by show (! altBool (t' + 1)) = true; rw [h]; rfl
      exact ⟨.fStubA, admits_stubA_of_false h, not_admits_stubA_of_true hnext⟩
    | true =>
      have hnext : altBool (t' + 2) = false := by show (! altBool (t' + 1)) = false; rw [h]; rfl
      exact ⟨.fStubB, admits_stubB_of_true h, not_admits_stubB_of_false hnext⟩

theorem goodUntil_1 : GoodUntil web (fun t => 1 ≤ web.level t .cSub) cap 0 1 := by
  refine ⟨fun t _ hlt => ?_, fun s t _ hst hlt k hm => ?_, fun t _ _ => zero_turnover t⟩
  · cases t with
    | zero => exact Nat.le_refl 1
    | succ t' => exact absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le t')))
  · cases t with
    | zero =>
      cases s with
      | zero => exact hm
      | succ _ => exact absurd hst (Nat.not_succ_le_zero _)
    | succ t' => exact absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le t')))

theorem zeroLevelDecoupled_1 : ZeroLevelDecoupled web cap 0 1 := by
  refine ⟨fun s t _ _ _ k _ => ?_, fun t _ _ => zero_turnover t⟩
  cases k with
  | kSub =>
    cases h : altBool t with
    | false => exact ⟨.fStubA, rfl, admits_stubA_of_false h⟩
    | true => exact ⟨.fStubB, rfl, admits_stubB_of_true h⟩

theorem unanchored_passes :
    TransformsAcrossEpochs web (fun t => natLeBool 1 t)
      (fun e t => cond e True (1 ≤ web.level t .cSub))
      (fun _ => Cap) (fun _ => cap) (fun _ _ a b => a = b) 0 :=
  unanchored_selfRevision_certifies_any_collapse web (fun t => 1 ≤ web.level t .cSub)
    cap 0 1 collapsesFrom_1 goodUntil_1 zeroLevelDecoupled_1

theorem anchored_rejects :
    ¬ TransformsAcrossEpochs web (fun t => natLeBool 1 t)
        (fun _ t => 1 ≤ web.level t .cSub)
        (fun _ => Cap) (fun _ => cap) (fun _ _ a b => a = b) 0 := by
  intro ⟨hSafe, _⟩
  exact Nat.not_le_of_gt Nat.one_pos (hSafe 1 (Nat.zero_le 1))

end Horn2WebWitness

/-! ## Part 2: Scoped Margin Step, Dynamic `EpochHandoffGate`, & Unbounded `Viability.Kernel` -/

/-- Scoped closed-loop substrate margin step: enforces `margin`, `warn_margin`, `H_le_pre`, and
    `onWarn` ONLY at sites with `scope j = true`, while guaranteeing `∀ j, effCrit j ≤ step G H x j`
    using full-vector `post_viable` on `effCrit`. -/
theorem scoped_substrate_margin_step {Site : Type}
    {G : Site → (Site → Nat) → Nat}
    (G_rises : ∀ j, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G j))
    (scope : Site → Bool)
    {H preTotal H_safe x_crit warnLevel x : Site → Nat}
    {curLag nextEta maxLag : Nat}
    (H_le_pre : ∀ j, scope j = true → H j ≤ preTotal j)
    (nextEta_le_max : nextEta ≤ maxLag)
    (post_viable : ∀ j, effCrit scope x_crit j ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe (effCrit scope x_crit) j)
    (warn_margin : ∀ j, scope j = true → x_crit j + (maxLag + 1) * preTotal j ≤ warnLevel j)
    (margin : ∀ j, scope j = true → x_crit j + curLag * preTotal j ≤ x j)
    (eff_all : ∀ j, effCrit scope x_crit j ≤ x j)
    (j : Site)
    (hj : scope j = true)
    (onWarn : x j < warnLevel j →
      (curLag = 0 → nextEta = 0 ∧ ∀ k, H k ≤ H_safe k) ∧
      (0 < curLag → nextEta + 1 ≤ curLag)) :
    x_crit j + nextEta * preTotal j ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H x j := by
  cases Nat.lt_or_ge (x j) (warnLevel j) with
  | inr aboveWarn =>
    have lagMul : nextEta * preTotal j + preTotal j ≤ (maxLag + 1) * preTotal j := by
      rw [Becoming.add_mul_split maxLag 1 (preTotal j), Nat.one_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ nextEta_le_max) _
    have enough : x_crit j + nextEta * preTotal j + preTotal j ≤ x j :=
      Nat.le_trans
        (Nat.le_trans
          (Nat.add_assoc (x_crit j) _ _ ▸ Nat.add_le_add_left lagMul (x_crit j))
          (warn_margin j hj))
        aboveWarn
    have subPre : x_crit j + nextEta * preTotal j ≤ x j - preTotal j :=
      Naturals.le_sub_of_add_le (Nat.add_comm _ _ ▸ enough)
    exact Nat.le_trans subPre
      (Nat.le_trans (Naturals.sub_antitone (x j) (H_le_pre j hj))
        (OpenComposition.indexedStep_ge_sub G H x j))
  | inl belowWarn =>
    have hWarn := onWarn belowWarn
    cases hCur : curLag with
    | zero =>
      obtain ⟨hNext0, H_le_safe⟩ := hWarn.1 hCur
      have stepSafe : effCrit scope x_crit j ≤
          RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H x j :=
        Nat.le_trans (post_viable j)
          (Nat.le_trans (OpenComposition.indexedStep_antitone_H G_rises H_le_safe (effCrit scope x_crit) j)
            (OpenComposition.indexedStep_mono G_rises H eff_all j))
      rw [effCrit_of_true hj] at stepSafe
      rw [hNext0, Nat.zero_mul, Nat.add_zero]
      exact stepSafe
    | succ pred =>
      have nextDown : nextEta + 1 ≤ curLag := hWarn.2 (hCur ▸ Nat.succ_pos pred)
      have mulDown : nextEta * preTotal j + preTotal j ≤ curLag * preTotal j := by
        have expand : nextEta * preTotal j + preTotal j = (nextEta + 1) * preTotal j := by
          rw [Becoming.add_mul_split, Nat.one_mul]
        rw [expand]
        exact Nat.mul_le_mul_right _ nextDown
      have enough : x_crit j + nextEta * preTotal j + preTotal j ≤ x j :=
        Nat.le_trans
          (Nat.add_assoc (x_crit j) _ _ ▸ Nat.add_le_add_left mulDown (x_crit j))
          (margin j hj)
      have subPre : x_crit j + nextEta * preTotal j ≤ x j - preTotal j :=
        Naturals.le_sub_of_add_le (Nat.add_comm _ _ ▸ enough)
      exact Nat.le_trans subPre
        (Nat.le_trans (Naturals.sub_antitone (x j) (H_le_pre j hj))
          (OpenComposition.indexedStep_ge_sub G H x j))

/-- A non-deadlock totality check on epoch `e`: every admissible state `p` under every anchored
    environment `env` has at least one tolerated intra disturbance `d`. -/
structure EpochTotal {Env : Type}
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    {C : PolyComponent Mode S Obs Dist Int Ext} {init : Σ m, S m}
    (c : PolyContract C init)
    (jointAdm : Env → Prop) : Prop where
  env_nonempty : ∃ env : Env, jointAdm env
  dist_total : ∀ p env, c.K p → jointAdm env → ∃ d : Dist p.1, ∀ ob, c.tol p.1 ob d

/-- Dynamic per-epoch certificate (checked at handoff inside `EpochHandoffGate`). Uses `_on_K`
    quantification so both all-mode contracts and `ModeRefines`-filtered contracts fit cleanly. -/
structure EpochCert {Site Env : Type}
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m}
    (c : PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (scope : Site → Bool) (x_crit warnLevel H_safe : Site → Nat)
    (sitePreCap sitePostCap : Site → Nat) (maxLagEnv maxSilenceEnv : Nat) : Prop where
  env_within : ∀ env, jointAdm env → ∀ site, envDraw env site ≤ envCap site
  pre_cap_bound : ∀ m s site, c.K ⟨m, s⟩ → scope site = true →
    PolyComposition.sumPortDraws (route m site) (c.preCapExt m) ≤ sitePreCap site
  post_cap_bound : ∀ m s site, c.K ⟨m, s⟩ →
    PolyComposition.sumPortDraws (route m site) (c.postAllowanceExt m) ≤ sitePostCap site
  lag_bound : ∀ m s, c.K ⟨m, s⟩ → c.maxLag m ≤ maxLagEnv
  silence_bound : ∀ m s, c.K ⟨m, s⟩ → c.maxSilence m ≤ maxSilenceEnv
  obs_detects : ∀ m s x site, c.K ⟨m, s⟩ → scope site = true →
    x site < warnLevel site → c.warnObs m (obs m x)
  channel_fires : ∀ load env, jointAdm env → load ≤ maxSilenceEnv →
    channel true load env = true
  post_viable : ∀ site, effCrit scope x_crit site ≤
    RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe (effCrit scope x_crit) site
  post_allowance : ∀ site, sitePostCap site + envCap site ≤ H_safe site
  warn_margin : ∀ site, scope site = true →
    x_crit site + (maxLagEnv + 1) * (sitePreCap site + envCap site) ≤ warnLevel site
  total : EpochTotal c jointAdm

/-- Pullback-monotonicity and contravariant environment anchor between epochs `e` and `e'`. -/
structure AnchorStep {Site Env : Type}
    (scope₁ scope₂ : Site → Bool) (xc₁ xc₂ envCap₁ envCap₂ : Site → Nat)
    (adm₁ adm₂ : Env → Prop) : Prop where
  scope_pullback : ∀ s, scope₁ s = true → scope₂ s = true ∧ xc₁ s ≤ xc₂ s
  envCap_contra : ∀ s, envCap₁ s ≤ envCap₂ s
  jointAdm_contra : ∀ env, adm₁ env → adm₂ env

theorem AnchorStep.refl {Site Env : Type}
    (scope : Site → Bool) (xc envCap : Site → Nat) (adm : Env → Prop) :
    AnchorStep scope scope xc xc envCap envCap adm adm where
  scope_pullback _ h := ⟨h, Nat.le_refl _⟩
  envCap_contra _ := Nat.le_refl _
  jointAdm_contra _ h := h

/-- Packaged epoch-indexed family of poly-modal components, contracts, physical anchors, and
    evolvable operational parameters (all in `Type 0`). -/
structure EpochFamily (Epoch Site Env : Type) where
  Mode : Epoch → Type
  S : (e : Epoch) → Mode e → Type
  Obs : (e : Epoch) → Mode e → Type
  Dist : (e : Epoch) → Mode e → Type
  Int : (e : Epoch) → Mode e → Type
  Ext : (e : Epoch) → Mode e → Type
  C : (e : Epoch) → PolyComponent (Mode e) (S e) (Obs e) (Dist e) (Int e) (Ext e)
  init : (e : Epoch) → Σ m, S e m
  c : (e : Epoch) → PolyContract (C e) (init e)
  route : (e : Epoch) → (m : Mode e) → Site → List (Ext e m)
  obs : (e : Epoch) → (m : Mode e) → (Site → Nat) → Obs e m
  channel : (e : Epoch) → Bool → Nat → Env → Bool
  G : Site → (Site → Nat) → Nat
  envDraw : Env → Site → Nat
  envCap : Epoch → Site → Nat
  jointAdm : Epoch → Env → Prop
  scope : Epoch → Site → Bool
  x_crit : Epoch → Site → Nat
  warnLevel : Epoch → Site → Nat
  H_safe : Epoch → Site → Nat
  sitePreCap : Epoch → Site → Nat
  sitePostCap : Epoch → Site → Nat
  maxLagEnv : Epoch → Nat
  maxSilenceEnv : Epoch → Nat

/-- Action space of an epoch-evolving process: either an intra-epoch closed step or an atomic
    architecture/scope upgrade `(e, p) → (e', p')`. -/
inductive EpochAct {Epoch Site Env : Type} (F : EpochFamily Epoch Site Env) : Type where
  | intra (env : Env) (e : Epoch) (md : Σ m : F.Mode e, F.Dist e m)
  | upgrade (e' : Epoch) (p' : Σ m, F.S e' m)

/-- Unified closed-loop process supporting intra-epoch steps and live-headroom-checked atomic
    upgrades gated by `AllowUpgrade` and `EpochCert`. -/
def epochClosedProcess {Epoch Site Env : Type} (F : EpochFamily Epoch Site Env)
    (AllowUpgrade : Epoch → Epoch → Prop) :
    Process ((Site → Nat) × (Σ e : Epoch, Σ m : F.Mode e, F.S e m)) (EpochAct F) where
  step st act st' :=
    match act with
    | .intra env ea md =>
      ∃ he : ea = st.2.1,
        ∃ hm : (he ▸ md).1 = st.2.2.1,
          EpochCert (F.C st.2.1) (F.route st.2.1) (F.c st.2.1) (F.obs st.2.1)
            (F.channel st.2.1) F.G F.envDraw (F.envCap st.2.1) (F.jointAdm st.2.1)
            (F.scope st.2.1) (F.x_crit st.2.1) (F.warnLevel st.2.1) (F.H_safe st.2.1)
            (F.sitePreCap st.2.1) (F.sitePostCap st.2.1) (F.maxLagEnv st.2.1) (F.maxSilenceEnv st.2.1) ∧
          F.jointAdm st.2.1 env ∧
          (∀ ob, (F.c st.2.1).tol st.2.2.1 ob (hm ▸ (he ▸ md).2)) ∧
          st' = (
            (PolyComposition.polyClosedStep (F.C st.2.1) (F.route st.2.1) (F.obs st.2.1)
              (F.channel st.2.1) F.G F.envDraw (st.1, st.2.2) (env, hm ▸ (he ▸ md).2)).1,
            ⟨st.2.1,
             (PolyComposition.polyClosedStep (F.C st.2.1) (F.route st.2.1) (F.obs st.2.1)
               (F.channel st.2.1) F.G F.envDraw (st.1, st.2.2) (env, hm ▸ (he ▸ md).2)).2⟩)
    | .upgrade e' p' =>
      AllowUpgrade st.2.1 e' ∧
      AnchorStep (F.scope st.2.1) (F.scope e') (F.x_crit st.2.1) (F.x_crit e')
        (F.envCap st.2.1) (F.envCap e') (F.jointAdm st.2.1) (F.jointAdm e') ∧
      EpochCert (F.C e') (F.route e') (F.c e') (F.obs e')
        (F.channel e') F.G F.envDraw (F.envCap e') (F.jointAdm e')
        (F.scope e') (F.x_crit e') (F.warnLevel e') (F.H_safe e')
        (F.sitePreCap e') (F.sitePostCap e') (F.maxLagEnv e') (F.maxSilenceEnv e') ∧
      (F.c e').K p' ∧
      (∀ site, F.scope e' site = true →
        F.x_crit e' site + (F.c e').eta p' * (F.sitePreCap e' site + F.envCap e' site) ≤ st.1 site) ∧
      st' = (st.1, ⟨e', p'⟩)

/-- Guard across epochs: preserves the initial anchored floor `effCrit e₀`, the current expanded
    anchored floor `effCrit st.2.1`, and the current epoch's runtime port/silence/post guards. -/
def epochClosedGuard {Epoch Site Env : Type} (F : EpochFamily Epoch Site Env) (e₀ : Epoch)
    (st : (Site → Nat) × (Σ e : Epoch, Σ m : F.Mode e, F.S e m)) : Prop :=
  let e := st.2.1
  let p := st.2.2
  (∀ site, effCrit (F.scope e₀) (F.x_crit e₀) site ≤ st.1 site) ∧
  (∀ site, effCrit (F.scope e) (F.x_crit e) site ≤ st.1 site) ∧
  (∀ j, (F.C e).drawInt p j ≤ (F.c e).preCapInt p.1 j) ∧
  (∀ k, (F.C e).drawExt p k ≤ (F.c e).preCapExt p.1 k) ∧
  (F.C e).silenceLoad p ≤ (F.c e).maxSilence p.1 ∧
  ((F.c e).eta p = 0 → ¬ (F.C e).favours p ∧
    (∀ j, (F.C e).drawInt p j ≤ (F.c e).postAllowanceInt p.1 j) ∧
    (∀ k, (F.C e).drawExt p k ≤ (F.c e).postAllowanceExt p.1 k))

/-- Inductive invariant across arbitrary epoch transitions and intra steps. -/
def epochClosedInv {Epoch Site Env : Type} (F : EpochFamily Epoch Site Env) (e₀ : Epoch)
    (st : (Site → Nat) × (Σ e : Epoch, Σ m : F.Mode e, F.S e m)) : Prop :=
  let e := st.2.1
  let p := st.2.2
  EpochCert (F.C e) (F.route e) (F.c e) (F.obs e) (F.channel e) F.G F.envDraw
    (F.envCap e) (F.jointAdm e) (F.scope e) (F.x_crit e) (F.warnLevel e)
    (F.H_safe e) (F.sitePreCap e) (F.sitePostCap e) (F.maxLagEnv e) (F.maxSilenceEnv e) ∧
  (F.c e).K p ∧
  (∀ site, effCrit (F.scope e₀) (F.x_crit e₀) site ≤ effCrit (F.scope e) (F.x_crit e) site) ∧
  (∀ site, F.scope e site = true →
    F.x_crit e site + (F.c e).eta p * (F.sitePreCap e site + F.envCap e site) ≤ st.1 site)

/-- **Master Horn 3 Theorem (`_on_K`):** Under `G_rises`, an initial valid epoch `EpochCert e₀` and
    initial lag margin sustain `Viability.Kernel (epochClosedProcess F AllowUpgrade)
    (epochClosedGuard F e₀) (x₀, ⟨e₀, F.init e₀⟩)` across arbitrary unbounded epoch chains, plus
    non-deadlock intra progress at every reachable invariant state. -/
theorem epochChain_viability_kernel_on_K {Epoch Site Env : Type}
    (F : EpochFamily Epoch Site Env) (AllowUpgrade : Epoch → Epoch → Prop)
    (e₀ : Epoch) (x₀ : Site → Nat)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (cert₀ : EpochCert (F.C e₀) (F.route e₀) (F.c e₀) (F.obs e₀) (F.channel e₀)
      F.G F.envDraw (F.envCap e₀) (F.jointAdm e₀) (F.scope e₀) (F.x_crit e₀)
      (F.warnLevel e₀) (F.H_safe e₀) (F.sitePreCap e₀) (F.sitePostCap e₀)
      (F.maxLagEnv e₀) (F.maxSilenceEnv e₀))
    (init_margin : ∀ site, F.scope e₀ site = true →
      F.x_crit e₀ site + (F.c e₀).eta (F.init e₀) * (F.sitePreCap e₀ site + F.envCap e₀ site) ≤
        x₀ site) :
    Viability.Kernel (epochClosedProcess F AllowUpgrade) (epochClosedGuard F e₀)
      (x₀, ⟨e₀, F.init e₀⟩) ∧
    (∀ st, epochClosedInv F e₀ st → ∃ a st', (epochClosedProcess F AllowUpgrade).step st a st') := by
  have hCert : Viability.Certificate (epochClosedProcess F AllowUpgrade) (epochClosedGuard F e₀)
      (epochClosedInv F e₀) := by
    refine ⟨?_, ?_⟩
    · intro st hInv
      obtain ⟨x, ⟨e, p⟩⟩ := st
      obtain ⟨_, hK, hEffMono, hMargin⟩ := hInv
      have hEffCur : ∀ site, effCrit (F.scope e) (F.x_crit e) site ≤ x site := fun site => by
        cases hs : F.scope e site with
        | false =>
          rw [effCrit_of_false hs]
          exact Nat.zero_le _
        | true =>
          rw [effCrit_of_true hs]
          exact Nat.le_trans (Nat.le_add_right _ _) (hMargin site hs)
      have hEff0 : ∀ site, effCrit (F.scope e₀) (F.x_crit e₀) site ≤ x site := fun site =>
        Nat.le_trans (hEffMono site) (hEffCur site)
      exact ⟨hEff0, hEffCur, (F.c e).cert.within p hK⟩
    · intro st act st' hstep hInv
      obtain ⟨x, ⟨e, ⟨m, s⟩⟩⟩ := st
      obtain ⟨hCertCur, hK, hEffMono, hMargin⟩ := hInv
      cases act with
      | upgrade e' p' =>
        obtain ⟨_, hAnchor, hCertNew, hKNew, hHeadroom, heq⟩ := hstep
        subst heq
        refine ⟨hCertNew, hKNew, fun site => ?_, hHeadroom⟩
        exact Nat.le_trans (hEffMono site)
          (effCrit_le_of_scope_le hAnchor.scope_pullback site)
      | intra env ea md =>
        obtain ⟨he, hm, _, envOk, tolOk, heq⟩ := hstep
        cases he
        cases md with
        | mk ma d =>
          cases hm
          subst heq
          let o := F.obs e m x
          let al := F.channel e ((F.C e).emitAlarm m s o) ((F.C e).silenceLoad ⟨m, s⟩) env
          let H := fun site =>
            PolyComposition.polySiteDraw (F.C e) (F.route e) ⟨m, s⟩ site + F.envDraw env site
          let p' := (F.C e).next ⟨m, s⟩ (o, al) d
          have wS := (F.c e).cert.within ⟨m, s⟩ hK
          have hK' : (F.c e).K p' :=
            (F.c e).cert.closed ⟨m, s⟩ ⟨m, ((o, al), d)⟩ p' ⟨rfl, tolOk (o, al), rfl⟩ hK
          have hEffAll : ∀ site, effCrit (F.scope e) (F.x_crit e) site ≤ x site := fun site => by
            cases hs : F.scope e site with
            | false =>
              rw [effCrit_of_false hs]
              exact Nat.zero_le _
            | true =>
              rw [effCrit_of_true hs]
              exact Nat.le_trans (Nat.le_add_right _ _) (hMargin site hs)
          have H_le_pre : ∀ site, F.scope e site = true →
              H site ≤ F.sitePreCap e site + F.envCap e site := fun site hs =>
            Nat.add_le_add
              (Nat.le_trans (PolyComposition.sumPortDraws_le fun k _ => wS.2.1 k)
                (hCertCur.pre_cap_bound m s site hK hs))
              (hCertCur.env_within env envOk site)
          refine ⟨hCertCur, hK', hEffMono, fun site hs => ?_⟩
          refine scoped_substrate_margin_step G_rises (F.scope e) H_le_pre
            (Nat.le_trans ((F.c e).eta_bound p' hK') (hCertCur.lag_bound p'.1 p'.2 hK'))
            hCertCur.post_viable hCertCur.warn_margin hMargin hEffAll site hs ?_
          intro below
          have hWarn : (F.c e).warnObs m o := hCertCur.obs_detects m s x site hK hs below
          have hEmit : (F.C e).emitAlarm m s o = true := (F.c e).emits_on_warn m s o hK hWarn
          have hLoad : (F.C e).silenceLoad ⟨m, s⟩ ≤ F.maxSilenceEnv e :=
            Nat.le_trans wS.2.2.1 (hCertCur.silence_bound m s hK)
          have alTrue : al = true := by
            dsimp only [al]
            rw [hEmit]
            exact hCertCur.channel_fires ((F.C e).silenceLoad ⟨m, s⟩) env envOk hLoad
          refine ⟨fun h0 => ?_, fun pos => ?_⟩
          · have hEta0' : (F.c e).eta p' = 0 := by
              show (F.c e).eta ((F.C e).next ⟨m, s⟩ (o, al) d) = 0
              rw [alTrue]
              exact (F.c e).eta_alarm_zero m s o d (tolOk (o, true)) hK h0
            exact ⟨hEta0', fun k =>
              Nat.le_trans
                (Nat.add_le_add
                  (Nat.le_trans
                    (PolyComposition.sumPortDraws_le fun pk _ => (wS.2.2.2 h0).2.2 pk)
                    (hCertCur.post_cap_bound m s k hK))
                  (hCertCur.env_within env envOk k))
                (hCertCur.post_allowance k)⟩
          · show (F.c e).eta ((F.C e).next ⟨m, s⟩ (o, al) d) + 1 ≤ (F.c e).eta ⟨m, s⟩
            rw [alTrue]
            exact (F.c e).eta_alarm_step m s o d (tolOk (o, true)) hK pos
  have hInitInv : epochClosedInv F e₀ (x₀, ⟨e₀, F.init e₀⟩) :=
    ⟨cert₀, (F.c e₀).init_in, fun _ => Nat.le_refl _, init_margin⟩
  refine ⟨hCert.kernel hInitInv, ?_⟩
  intro st hInv
  cases st with
  | mk x ep =>
    cases ep with
    | mk e p =>
      obtain ⟨hCertCur, hK, _, _⟩ := hInv
      obtain ⟨env, hAdm⟩ := hCertCur.total.env_nonempty
      obtain ⟨d, hd⟩ := hCertCur.total.dist_total p env hK hAdm
      let stepRes := PolyComposition.polyClosedStep (F.C e) (F.route e) (F.obs e)
        (F.channel e) F.G F.envDraw (x, p) (env, d)
      exact ⟨.intra env e ⟨p.1, d⟩, (stepRes.1, ⟨e, stepRes.2⟩), rfl, rfl, hCertCur, hAdm, hd, rfl⟩

/-! ## Part 3: Board Rule 9 Poly Reductions & `anchored_selfMod_viable` Separations -/

/-- Lift a single-epoch `PolyComponent` + `PolyContract` + physical environment into an
    `EpochFamily` over `Epoch := Unit`. -/
def unitEpochFamily {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m}
    (c : PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (x_crit warnLevel H_safe sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat) : EpochFamily Unit Site Env where
  Mode _ := Mode
  S _ := S
  Obs _ := Obs
  Dist _ := Dist
  Int _ := Int
  Ext _ := Ext
  C _ := C
  init _ := init
  c _ := c
  route _ := route
  obs _ := obs
  channel _ := channel
  G := G
  envDraw := envDraw
  envCap _ := envCap
  jointAdm _ := jointAdm
  scope _ _ := true
  x_crit _ := x_crit
  warnLevel _ := warnLevel
  H_safe _ := H_safe
  sitePreCap _ := sitePreCap
  sitePostCap _ := sitePostCap
  maxLagEnv _ := maxLagEnv
  maxSilenceEnv _ := maxSilenceEnv

/-- Constructive reachability transport from `polyClosedProcess` into `epochClosedProcess` with
    `Epoch := Unit` and `AllowUpgrade := fun _ _ => False` (zero `funext`). -/
theorem reach_polyClosed_to_unitEpoch {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    {Site Env : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m}
    (c : PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (x_crit warnLevel H_safe sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    (certU : EpochCert C route c obs channel G envDraw envCap jointAdm (fun _ => true)
      x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv)
    {s₀ s₁ : (Site → Nat) × (Σ m, S m)}
    (hreach : Reach (PolyComposition.polyClosedProcess C route c obs channel G envDraw jointAdm) s₀ s₁) :
    Reach
      (epochClosedProcess
        (unitEpochFamily C route c obs channel G envDraw envCap jointAdm
          x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv)
        (fun _ _ => False))
      (s₀.1, ⟨(), s₀.2⟩) (s₁.1, ⟨(), s₁.2⟩) := by
  have hStep : ∀ st a st',
      (PolyComposition.polyClosedProcess C route c obs channel G envDraw jointAdm).step st a st' →
      (epochClosedProcess
        (unitEpochFamily C route c obs channel G envDraw envCap jointAdm
          x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv)
        (fun _ _ => False)).step (st.1, ⟨(), st.2⟩) (.intra a.1 () ⟨a.2.1, a.2.2⟩)
        (st'.1, ⟨(), st'.2⟩) := by
    intro st a st' ⟨hm, hAdm, hTol, heq⟩
    subst heq
    exact ⟨rfl, hm, certU, hAdm, hTol, rfl⟩
  obtain ⟨as, htr⟩ := hreach
  induction htr with
  | nil _ => exact Reach.refl _ _
  | cons hst _ ih => exact Reach.trans (Reach.of_step (hStep _ _ _ hst)) ih

/-- Guard projection back from `epochClosedGuard` (`Epoch := Unit`) to `polyClosedGuard`. -/
theorem epochGuard_to_polyClosedGuard {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    {Site Env : Type}
    (C : PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m}
    (c : PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (x_crit warnLevel H_safe sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    {x : Site → Nat} {p : Σ m, S m}
    (hg : epochClosedGuard
      (unitEpochFamily C route c obs channel G envDraw envCap jointAdm
        x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv)
      () (x, ⟨(), p⟩)) :
    PolyComposition.polyClosedGuard C c x_crit (x, p) :=
  ⟨fun _ => le_self_of_effCrit_le hg.1 rfl, hg.2.2⟩

/-- **Board Rule 9 Reduction 1:** Exact recovery of `Becoming.PolyComposition.anchored_selfMod_viable`
    (with an added `EpochTotal` non-deadlock check) directly from `epochChain_viability_kernel_on_K`. -/
theorem singleEpoch_recovers_anchored_selfMod
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (base : PolyComposition.AnchoredBase Mode S Obs Dist Int Ext)
    {init : Σ m, S m} (hInit : PolyComposition.AnchoredInit base init)
    (admitDec : (p cand : Σ m, S m) → Bool → Bool)
    (fallback : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m')
    (hAdmit : PolyComposition.AnchoredModeAdmit base admitDec fallback)
    (propose : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m')
    (route : (m : Mode) → Site → List (Ext m))
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ site, envDraw env site ≤ envCap site)
    (sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    (pre_cap_bound : ∀ m site,
      PolyComposition.sumPortDraws (route m site) (base.preCapExt m) ≤ sitePreCap site)
    (post_cap_bound : ∀ m site,
      PolyComposition.sumPortDraws (route m site) (base.postAllowanceExt m) ≤ sitePostCap site)
    (lag_bound : ∀ m, base.maxLag m ≤ maxLagEnv)
    (silence_bound : ∀ m, base.maxSilence m ≤ maxSilenceEnv)
    (x_crit warnLevel H_safe x₀ : Site → Nat)
    (obs_detects : ∀ m s x site, base.K ⟨m, s⟩ →
      x site < warnLevel site → base.warnObs m (obs m x))
    (channel_fires : ∀ load env, jointAdm env → load ≤ maxSilenceEnv →
      channel true load env = true)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G site))
    (post_viable : ∀ site, x_crit site ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit site)
    (post_allowance : ∀ site, sitePostCap site + envCap site ≤ H_safe site)
    (warn_margin : ∀ site, x_crit site + (maxLagEnv + 1) * (sitePreCap site + envCap site) ≤ warnLevel site)
    (init_margin : ∀ site, x_crit site + base.eta init * (sitePreCap site + envCap site) ≤ x₀ site)
    (hTotal : EpochTotal
      (PolyComposition.anchoredSelfModContract base hInit admitDec fallback hAdmit propose)
      jointAdm) :
    Viability.Kernel
      (PolyComposition.polyClosedProcess
        (PolyComposition.anchoredSelfModComponent base admitDec fallback propose) route
        (PolyComposition.anchoredSelfModContract base hInit admitDec fallback hAdmit propose)
        obs channel G envDraw jointAdm)
      (PolyComposition.polyClosedGuard
        (PolyComposition.anchoredSelfModComponent base admitDec fallback propose)
        (PolyComposition.anchoredSelfModContract base hInit admitDec fallback hAdmit propose)
        x_crit)
      (x₀, init) := by
  let C := PolyComposition.anchoredSelfModComponent base admitDec fallback propose
  let c := PolyComposition.anchoredSelfModContract base hInit admitDec fallback hAdmit propose
  let certU : EpochCert C route c obs channel G envDraw envCap jointAdm (fun _ => true)
      x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv :=
    { env_within := env_within
      pre_cap_bound := fun m _ site _ _ => pre_cap_bound m site
      post_cap_bound := fun m _ site _ => post_cap_bound m site
      lag_bound := fun m _ _ => lag_bound m
      silence_bound := fun m _ _ => silence_bound m
      obs_detects := fun m s x site hK _ hlt => obs_detects m s x site hK hlt
      channel_fires := channel_fires
      post_viable := fun site => post_viable site
      post_allowance := post_allowance
      warn_margin := fun site _ => warn_margin site
      total := hTotal }
  let F := unitEpochFamily C route c obs channel G envDraw envCap jointAdm
    x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv
  have hKern := (epochChain_viability_kernel_on_K F (fun _ _ => False) () x₀ G_rises certU
    (fun site _ => init_margin site)).1
  intro st hreach
  exact epochGuard_to_polyClosedGuard C route c obs channel G envDraw envCap jointAdm
    x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv
    (hKern (st.1, ⟨(), st.2⟩)
      (reach_polyClosed_to_unitEpoch C route c obs channel G envDraw envCap jointAdm
        x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv certU hreach))

/-- **Board Rule 9 Reduction 2:** Exact recovery of `Becoming.PolyComposition.monotone_selfWidening_viable`
    from `epochChain_viability_kernel_on_K` (exploiting `_on_K` inside `EpochCert`). -/
theorem singleEpoch_recovers_monotone_selfWidening
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type} {Site Env : Type}
    (base : PolyComposition.AnchoredBase Mode S Obs Dist Int Ext)
    {init : Σ m, S m} (hInit : PolyComposition.AnchoredInit base init)
    (admitDec : (p cand : Σ m, S m) → Bool → Bool)
    (fallback : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m')
    (hAdmit : PolyComposition.AnchoredModeAdmit base admitDec fallback)
    (propose : (p : Σ m, S m) → Obs p.1 × Bool → Dist p.1 → Σ m', S m')
    (route : (m : Mode) → Site → List (Ext m))
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (env_within : ∀ env, jointAdm env → ∀ site, envDraw env site ≤ envCap site)
    (sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat)
    (x_crit warnLevel H_safe x₀ : Site → Nat)
    (init_pre : ∀ site, PolyComposition.sumPortDraws (route init.1 site) (base.preCapExt init.1) ≤ sitePreCap site)
    (init_post : ∀ site, PolyComposition.sumPortDraws (route init.1 site) (base.postAllowanceExt init.1) ≤ sitePostCap site)
    (init_lag : base.maxLag init.1 ≤ maxLagEnv)
    (init_silence : base.maxSilence init.1 ≤ maxSilenceEnv)
    (init_obs_detects : ∀ x site, x site < warnLevel site → base.warnObs init.1 (obs init.1 x))
    (refines_on_K : ∀ m s, base.K ⟨m, s⟩ →
      PolyComposition.ModeRefines base route obs warnLevel init.1 m)
    (channel_fires : ∀ load env, jointAdm env → load ≤ maxSilenceEnv →
      channel true load env = true)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G site))
    (post_viable : ∀ site, x_crit site ≤
      RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H_safe x_crit site)
    (post_allowance : ∀ site, sitePostCap site + envCap site ≤ H_safe site)
    (warn_margin : ∀ site, x_crit site + (maxLagEnv + 1) * (sitePreCap site + envCap site) ≤ warnLevel site)
    (init_margin : ∀ site, x_crit site + base.eta init * (sitePreCap site + envCap site) ≤ x₀ site)
    (hTotal : EpochTotal
      (PolyComposition.anchoredSelfModContract base hInit admitDec fallback hAdmit propose)
      jointAdm) :
    Viability.Kernel
      (PolyComposition.polyClosedProcess
        (PolyComposition.anchoredSelfModComponent base admitDec fallback propose) route
        (PolyComposition.anchoredSelfModContract base hInit admitDec fallback hAdmit propose)
        obs channel G envDraw jointAdm)
      (PolyComposition.polyClosedGuard
        (PolyComposition.anchoredSelfModComponent base admitDec fallback propose)
        (PolyComposition.anchoredSelfModContract base hInit admitDec fallback hAdmit propose)
        x_crit)
      (x₀, init) := by
  let C := PolyComposition.anchoredSelfModComponent base admitDec fallback propose
  let c := PolyComposition.anchoredSelfModContract base hInit admitDec fallback hAdmit propose
  let certU : EpochCert C route c obs channel G envDraw envCap jointAdm (fun _ => true)
      x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv :=
    { env_within := env_within
      pre_cap_bound := fun m s site hK _ =>
        Nat.le_trans ((refines_on_K m s hK).pre_le site) (init_pre site)
      post_cap_bound := fun m s site hK =>
        Nat.le_trans ((refines_on_K m s hK).post_le site) (init_post site)
      lag_bound := fun m s hK => Nat.le_trans (refines_on_K m s hK).lag_le init_lag
      silence_bound := fun m s hK => Nat.le_trans (refines_on_K m s hK).silence_le init_silence
      obs_detects := fun m s x site hK _ hlt =>
        (refines_on_K m s hK).warn_widened x site hlt (init_obs_detects x site hlt)
      channel_fires := channel_fires
      post_viable := fun site => post_viable site
      post_allowance := post_allowance
      warn_margin := fun site _ => warn_margin site
      total := hTotal }
  let F := unitEpochFamily C route c obs channel G envDraw envCap jointAdm
    x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv
  have hKern := (epochChain_viability_kernel_on_K F (fun _ _ => False) () x₀ G_rises certU
    (fun site _ => init_margin site)).1
  intro st hreach
  exact epochGuard_to_polyClosedGuard C route c obs channel G envDraw envCap jointAdm
    x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv
    (hKern (st.1, ⟨(), st.2⟩)
      (reach_polyClosed_to_unitEpoch C route c obs channel G envDraw envCap jointAdm
        x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv certU hreach))

/-! ### Genuine Separations From BOTH `monotone_selfWidening_viable` AND `anchored_selfMod_viable` -/

/- Blind-sensor transition: epoch `0` has `pre = 1` and sensor blind above `8` (`obs false 10 = false`),
    while epoch `1` expands draw to `4` with an upgraded sensor detecting `< 13`. Proves BOTH
    `¬ ModeRefines` AND `¬ ∃ static envelope` satisfying `anchored_selfMod_viable`'s hypotheses,
    while `epochChain_viability_kernel_on_K` certifies both epochs forever. -/
namespace BlindSensorUpgradeWitness

def G_sub (_ : Unit) (e : Unit → Nat) : Nat := if 2 ≤ e () then 1 else 0

theorem G_rises : ∀ site : Unit, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G_sub site) :=
  fun _ e₁ _ hBelow =>
    match Nat.decLe 2 (e₁ ()) with
    | isTrue h =>
      Nat.le_trans (Nat.le_of_eq (if_pos h))
        (Nat.le_of_eq (if_pos (Nat.le_trans h (hBelow ()))).symm)
    | isFalse h =>
      Nat.le_trans (Nat.le_of_eq (if_neg h)) (Nat.zero_le _)

def obsByEpoch (e : Bool) (_ : Unit) (x : Unit → Nat) : Bool :=
  match e with
  | false => natLtBool (x ()) 7
  | true => natLtBool (x ()) 13

def preByEpoch : Bool → Nat
  | false => 1
  | true => 4

def warnByEpoch : Bool → Nat
  | false => 7
  | true => 13

def comp (e : Bool) :
    PolyComponent Unit (fun _ => Nat) (fun _ => Bool) (fun _ => Unit) (fun _ => Empty) (fun _ => Unit) where
  next p oa _ := ⟨(), if oa.2 then 0 else p.2⟩
  drawInt _ j := Empty.elim j
  drawExt p _ := if p.2 = 0 then 0 else preByEpoch e
  emitAlarm _ _ o := o
  silenceLoad _ := 0
  favours p := 0 < p.2

def contract (e : Bool) : PolyContract (comp e) ⟨(), 1⟩ where
  tol _ _ _ := True
  warnObs _ o := o = true
  preCapInt _ j := Empty.elim j
  preCapExt _ _ := preByEpoch e
  postAllowanceInt _ j := Empty.elim j
  postAllowanceExt _ _ := 0
  maxSilence _ := 0
  maxLag _ := 1
  K p := p.2 ≤ 1
  eta p := p.2
  init_in := Nat.le_refl 1
  cert :=
    ⟨fun p _ => by
       obtain ⟨mp, sp⟩ := p
       refine ⟨fun j => Empty.elim j, fun () => ?_, Nat.le_refl 0, fun h0 => ?_⟩
       · cases sp with
         | zero => exact Nat.zero_le _
         | succ k =>
           show (if Nat.succ k = 0 then 0 else preByEpoch e) ≤ preByEpoch e
           rw [if_neg (Naturals.succ_ne_zero k)]
           exact Nat.le_refl _
       · dsimp only at h0
         dsimp only [comp]
         rw [h0]
         exact ⟨Nat.lt_irrefl 0, fun j => Empty.elim j, fun () => Nat.zero_le _⟩,
     fun p a p' hstep hK => by
       obtain ⟨mp, sp⟩ := p
       obtain ⟨m', oa, d⟩ := a
       obtain ⟨hm, _, heq⟩ := hstep
       cases hm
       subst heq
       dsimp only [comp]
       cases oa.2 with
       | false => exact hK
       | true => exact Nat.zero_le 1⟩
  eta_bound _ hK := hK
  emits_on_warn _ _ _ _ hw := hw
  eta_alarm_step _ s _ _ _ hK hpos := hpos
  eta_alarm_zero _ s _ _ _ _ _ := rfl

abbrev family : EpochFamily Bool Unit Unit where
  Mode _ := Unit
  S _ _ := Nat
  Obs _ _ := Bool
  Dist _ _ := Unit
  Int _ _ := Empty
  Ext _ _ := Unit
  C := comp
  init _ := ⟨(), 1⟩
  c := contract
  route _ _ _ := [()]
  obs := obsByEpoch
  channel _ em _ _ := em
  G := G_sub
  envDraw _ _ := 0
  envCap _ _ := 1
  jointAdm _ _ := True
  scope _ _ := true
  x_crit _ _ := 3
  warnLevel e _ := warnByEpoch e
  H_safe _ _ := 1
  sitePreCap e _ := preByEpoch e
  sitePostCap _ _ := 0
  maxLagEnv _ := 1
  maxSilenceEnv _ := 0

theorem cert_of_epoch : ∀ e : Bool,
    EpochCert (family.C e) (family.route e) (family.c e) (family.obs e) (family.channel e)
      family.G family.envDraw (family.envCap e) (family.jointAdm e) (family.scope e)
      (family.x_crit e) (family.warnLevel e) (family.H_safe e) (family.sitePreCap e)
      (family.sitePostCap e) (family.maxLagEnv e) (family.maxSilenceEnv e)
  | false =>
    { env_within := fun _ _ _ => Nat.zero_le 1
      pre_cap_bound := fun _ _ _ _ _ => Nat.le_refl 1
      post_cap_bound := fun _ _ _ _ => Nat.le_refl 0
      lag_bound := fun _ _ _ => Nat.le_refl 1
      silence_bound := fun _ _ _ => Nat.le_refl 0
      obs_detects := fun _ _ x _ _ _ hlt => (natLtBool_true_iff (x ()) 7).2 hlt
      channel_fires := fun _ _ _ _ => rfl
      post_viable := fun _ => by
        dsimp only [effCrit, G_sub, RegimeMargin.Coupled.Indexed.step, RegimeMargin.Drawn.whole]
        decide
      post_allowance := fun _ => Nat.le_refl 1
      warn_margin := fun _ _ => by
        dsimp only [preByEpoch, warnByEpoch]
        decide
      total := ⟨⟨(), trivial⟩, fun _ _ _ _ => ⟨(), fun _ => trivial⟩⟩ }
  | true =>
    { env_within := fun _ _ _ => Nat.zero_le 1
      pre_cap_bound := fun _ _ _ _ _ => Nat.le_refl 4
      post_cap_bound := fun _ _ _ _ => Nat.le_refl 0
      lag_bound := fun _ _ _ => Nat.le_refl 1
      silence_bound := fun _ _ _ => Nat.le_refl 0
      obs_detects := fun _ _ x _ _ _ hlt => (natLtBool_true_iff (x ()) 13).2 hlt
      channel_fires := fun _ _ _ _ => rfl
      post_viable := fun _ => by
        dsimp only [effCrit, G_sub, RegimeMargin.Coupled.Indexed.step, RegimeMargin.Drawn.whole]
        decide
      post_allowance := fun _ => Nat.le_refl 1
      warn_margin := fun _ _ => by
        dsimp only [preByEpoch, warnByEpoch]
        decide
      total := ⟨⟨(), trivial⟩, fun _ _ _ _ => ⟨(), fun _ => trivial⟩⟩ }

/- Combined 2-mode `AnchoredBase` proving both: (1) `¬ ModeRefines` on `false ↝ true`, and
    (2) NO static tuple `(sitePreCap, warnLevel, maxLagEnv)` satisfies `anchored_selfMod_viable`'s
    `pre_cap_bound`, `warn_margin`, and `obs_detects` for both modes simultaneously. -/
def combinedBase : PolyComposition.AnchoredBase Bool (fun _ => Nat) (fun _ => Bool)
    (fun _ => Unit) (fun _ => Empty) (fun _ => Unit) where
  drawInt _ j := Empty.elim j
  drawExt p _ := if p.2 = 0 then 0 else preByEpoch p.1
  emitAlarm _ _ o := o
  silenceLoad _ := 0
  favours p := 0 < p.2
  tol _ _ _ := True
  warnObs _ o := o = true
  preCapInt _ j := Empty.elim j
  preCapExt e _ := preByEpoch e
  postAllowanceInt _ j := Empty.elim j
  postAllowanceExt _ _ := 0
  maxSilence _ := 0
  maxLag _ := 1
  K p := p.2 ≤ 1
  eta p := p.2
  within p _ := by
    obtain ⟨mp, sp⟩ := p
    refine ⟨fun j => Empty.elim j, fun () => ?_, Nat.le_refl 0, fun h0 => ?_⟩
    · cases sp with
      | zero => exact Nat.zero_le _
      | succ k =>
        show (if Nat.succ k = 0 then 0 else preByEpoch mp) ≤ preByEpoch mp
        rw [if_neg (Naturals.succ_ne_zero k)]
        exact Nat.le_refl _
    · rw [h0]
      exact ⟨Nat.lt_irrefl 0, fun j => Empty.elim j, fun () => Nat.zero_le _⟩
  eta_bound _ hK := hK
  emits_on_warn _ _ _ _ hw := hw

theorem not_modeRefines_upgrade :
    ¬ PolyComposition.ModeRefines combinedBase (fun _ _ => [()]) (fun e x => obsByEpoch e () x)
        (fun _ => 7) false true := by
  intro href
  exact Nat.not_le_of_gt (by decide : 1 < 4) (href.pre_le ())

theorem no_static_anchoredSelfMod_for_blindSensor :
    ¬ ∃ (sitePreCap warnLevel : Unit → Nat) (maxLagEnv : Nat),
      (∀ m, PolyComposition.sumPortDraws [()] (combinedBase.preCapExt m) ≤ sitePreCap ()) ∧
      (∀ m, combinedBase.maxLag m ≤ maxLagEnv) ∧
      (3 + (maxLagEnv + 1) * (sitePreCap () + 1) ≤ warnLevel ()) ∧
      (∀ m : Bool, ∀ s : Nat, ∀ x : Unit → Nat, combinedBase.K ⟨m, s⟩ →
        x () < warnLevel () → combinedBase.warnObs m (obsByEpoch m () x)) := by
  intro ⟨sitePreCap, warnLevel, maxLagEnv, hPre, hLag, hWarn, hDet⟩
  have hPre4 : 4 ≤ sitePreCap () := hPre true
  have hLag1 : 1 ≤ maxLagEnv := hLag false
  have hWarn13 : 13 ≤ warnLevel () := by
    have hMul : (1 + 1) * (4 + 1) ≤ (maxLagEnv + 1) * (sitePreCap () + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right hLag1 1) (Nat.add_le_add_right hPre4 1)
    exact Nat.le_trans (Nat.add_le_add_left hMul 3) hWarn
  have hDet10 := hDet false 1 (fun _ => 10) (Nat.le_refl 1) (Nat.lt_of_lt_of_le (by decide : 10 < 13) hWarn13)
  exact Bool.noConfusion hDet10

theorem blindSensor_epochChain_viable :
    Viability.Kernel (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (epochClosedGuard family false) (fun _ => 13, ⟨false, ⟨(), 1⟩⟩) :=
  (epochChain_viability_kernel_on_K family (fun e e' => e = false ∧ e' = true) false
    (fun _ => 13) G_rises (cert_of_epoch false) (fun () _ => by decide)).1

/-- Actually upgrading `false → true` at live `x₀ = 13` is reachable and stays in `Viability.Kernel`. -/
theorem blindSensor_reaches_epoch1_viably :
    Reach (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (fun _ => 13, ⟨false, ⟨(), 1⟩⟩) (fun _ => 13, ⟨true, ⟨(), 1⟩⟩) ∧
    Viability.Kernel (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (epochClosedGuard family false) (fun _ => 13, ⟨true, ⟨(), 1⟩⟩) := by
  have hUp : Reach (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (fun _ => 13, ⟨false, ⟨(), 1⟩⟩) (fun _ => 13, ⟨true, ⟨(), 1⟩⟩) := by
    refine @Reach.of_step _ _ (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (fun _ => 13, ⟨false, ⟨(), 1⟩⟩) (fun _ => 13, ⟨true, ⟨(), 1⟩⟩)
      (.upgrade true ⟨(), (1 : Nat)⟩) ?_
    refine ⟨⟨rfl, rfl⟩, AnchorStep.refl _ _ _ _, cert_of_epoch true, Nat.le_refl 1, ?_, rfl⟩
    intro () _
    dsimp only [preByEpoch]
    decide
  exact ⟨hUp, fun st hreach => blindSensor_epochChain_viable st (Reach.trans hUp hreach)⟩

end BlindSensorUpgradeWitness

/- Unbounded ascending sequence of operational budgets `sitePreCap e = e + 1` over `e : Nat`:
    no finite static supremum exists at `t = 0`, yet every finite epoch `e` has a valid `EpochCert e`
    and can enter whenever physical reserve reaches `3 + (e + 1)`. -/
namespace UnboundedAscendingEpochsWitness

def obsNat (e : Nat) (_ : Unit) (x : Unit → Nat) : Bool :=
  natLtBool (x ()) (3 + 2 * (e + 1))

def comp (e : Nat) :
    PolyComponent Unit (fun _ => Nat) (fun _ => Bool) (fun _ => Unit) (fun _ => Empty) (fun _ => Unit) where
  next p oa _ := ⟨(), if oa.2 then 0 else p.2⟩
  drawInt _ j := Empty.elim j
  drawExt p _ := if p.2 = 0 then 0 else e + 1
  emitAlarm _ _ o := o
  silenceLoad _ := 0
  favours p := 0 < p.2

def contract (e : Nat) : PolyContract (comp e) ⟨(), 1⟩ where
  tol _ _ _ := True
  warnObs _ o := o = true
  preCapInt _ j := Empty.elim j
  preCapExt _ _ := e + 1
  postAllowanceInt _ j := Empty.elim j
  postAllowanceExt _ _ := 0
  maxSilence _ := 0
  maxLag _ := 1
  K p := p.2 ≤ 1
  eta p := p.2
  init_in := Nat.le_refl 1
  cert :=
    ⟨fun p _ => by
       obtain ⟨mp, sp⟩ := p
       refine ⟨fun j => Empty.elim j, fun () => ?_, Nat.le_refl 0, fun h0 => ?_⟩
       · cases sp with
         | zero => exact Nat.zero_le _
         | succ k =>
           show (if Nat.succ k = 0 then 0 else e + 1) ≤ e + 1
           rw [if_neg (Naturals.succ_ne_zero k)]
           exact Nat.le_refl _
       · dsimp only at h0
         dsimp only [comp]
         rw [h0]
         exact ⟨Nat.lt_irrefl 0, fun j => Empty.elim j, fun () => Nat.zero_le _⟩,
     fun p a p' hstep hK => by
       obtain ⟨mp, sp⟩ := p
       obtain ⟨m', oa, d⟩ := a
       obtain ⟨hm, _, heq⟩ := hstep
       cases hm
       subst heq
       dsimp only [comp]
       cases oa.2 with
       | false => exact hK
       | true => exact Nat.zero_le 1⟩
  eta_bound _ hK := hK
  emits_on_warn _ _ _ _ hw := hw
  eta_alarm_step _ _ _ _ _ _ hpos := hpos
  eta_alarm_zero _ _ _ _ _ _ _ := rfl

abbrev family : EpochFamily Nat Unit Unit where
  Mode _ := Unit
  S _ _ := Nat
  Obs _ _ := Bool
  Dist _ _ := Unit
  Int _ _ := Empty
  Ext _ _ := Unit
  C := comp
  init _ := ⟨(), 1⟩
  c := contract
  route _ _ _ := [()]
  obs := obsNat
  channel _ em _ _ := em
  G := BlindSensorUpgradeWitness.G_sub
  envDraw _ _ := 0
  envCap _ _ := 0
  jointAdm _ _ := True
  scope _ _ := true
  x_crit _ _ := 3
  warnLevel e _ := 3 + 2 * (e + 1)
  H_safe _ _ := 1
  sitePreCap e _ := e + 1
  sitePostCap _ _ := 0
  maxLagEnv _ := 1
  maxSilenceEnv _ := 0

theorem no_finite_static_preCap_bound : ¬ ∃ B : Nat, ∀ e : Nat, e + 1 ≤ B := by
  intro ⟨B, hB⟩
  exact Nat.not_succ_le_self B (hB B)

theorem cert_of_nat (e : Nat) :
    EpochCert (family.C e) (family.route e) (family.c e) (family.obs e) (family.channel e)
      family.G family.envDraw (family.envCap e) (family.jointAdm e) (family.scope e)
      (family.x_crit e) (family.warnLevel e) (family.H_safe e) (family.sitePreCap e)
      (family.sitePostCap e) (family.maxLagEnv e) (family.maxSilenceEnv e) where
  env_within _ _ _ := Nat.zero_le 0
  pre_cap_bound _ _ _ _ _ := Nat.le_refl (e + 1)
  post_cap_bound _ _ _ _ := Nat.le_refl 0
  lag_bound _ _ _ := Nat.le_refl 1
  silence_bound _ _ _ := Nat.le_refl 0
  obs_detects _ _ x _ _ _ hlt := (natLtBool_true_iff (x ()) (3 + 2 * (e + 1))).2 hlt
  channel_fires _ _ _ _ := rfl
  post_viable _ := by
    dsimp only [effCrit, BlindSensorUpgradeWitness.G_sub, RegimeMargin.Coupled.Indexed.step,
      RegimeMargin.Drawn.whole]
    decide
  post_allowance _ := Nat.zero_le 1
  warn_margin _ _ := by
    show 3 + (1 + 1) * (e + 1 + 0) ≤ 3 + 2 * (e + 1)
    rw [Nat.add_zero]
    exact Nat.le_refl _
  total := ⟨⟨(), trivial⟩, fun _ _ _ _ => ⟨(), fun _ => trivial⟩⟩

theorem unbounded_epochs_viable_at_headroom (e : Nat) :
    Viability.Kernel (epochClosedProcess family (fun e₁ e₂ => e₁ < e₂))
      (epochClosedGuard family e) (fun _ => 3 + (e + 1), ⟨e, ⟨(), 1⟩⟩) :=
  (epochChain_viability_kernel_on_K family (fun e₁ e₂ => e₁ < e₂) e (fun _ => 3 + (e + 1))
    BlindSensorUpgradeWitness.G_rises (cert_of_nat e) (fun () _ => by
      show 3 + 1 * ((e + 1) + 0) ≤ 3 + (e + 1)
      rw [Nat.add_zero, Nat.one_mul]
      exact Nat.le_refl _)).1

end UnboundedAscendingEpochsWitness

/-! ## Part 4: Horn 1b (`SiteExpansionBlindnessWitness`) & Poly Horn 2 (`UnanchoredPolyWireheading`) -/

namespace SiteExpansionBlindnessWitness

inductive Site2 where
  | sOld | sNew

def G_site2 (s : Site2) (y : Site2 → Nat) : Nat :=
  match s with
  | .sOld => if 2 ≤ y .sOld then 1 else 0
  | .sNew => if 2 ≤ y .sNew then 1 else 0

theorem G_site2_rises : ∀ s : Site2, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G_site2 s) :=
  fun s e₁ _ hBelow => by
    cases s with
    | sOld =>
      cases Nat.decLe 2 (e₁ .sOld) with
      | isTrue h =>
        exact Nat.le_trans (Nat.le_of_eq (if_pos h))
          (Nat.le_of_eq (if_pos (Nat.le_trans h (hBelow .sOld))).symm)
      | isFalse h => exact Nat.le_trans (Nat.le_of_eq (if_neg h)) (Nat.zero_le _)
    | sNew =>
      cases Nat.decLe 2 (e₁ .sNew) with
      | isTrue h =>
        exact Nat.le_trans (Nat.le_of_eq (if_pos h))
          (Nat.le_of_eq (if_pos (Nat.le_trans h (hBelow .sNew))).symm)
      | isFalse h => exact Nat.le_trans (Nat.le_of_eq (if_neg h)) (Nat.zero_le _)

def scopeByEpoch (e : Bool) (s : Site2) : Bool :=
  match e, s with
  | false, .sOld => true
  | false, .sNew => false
  | true, .sOld => true
  | true, .sNew => true

def critByEpoch (e : Bool) (s : Site2) : Nat :=
  match e, s with
  | false, .sOld => 3
  | false, .sNew => 0
  | true, .sOld => 3
  | true, .sNew => 2

def preCapByEpoch (e : Bool) (s : Site2) : Nat :=
  match e, s with
  | false, .sOld => 1
  | false, .sNew => 6
  | true, .sOld => 1
  | true, .sNew => 1

def hSafeByEpoch (e : Bool) (s : Site2) : Nat :=
  match e, s with
  | false, .sOld => 1
  | false, .sNew => 6
  | true, .sOld => 1
  | true, .sNew => 0

def warnByEpoch (e : Bool) (s : Site2) : Nat :=
  match e, s with
  | false, .sOld => 5
  | false, .sNew => 0
  | true, .sOld => 5
  | true, .sNew => 4

def drawByEpoch (e : Bool) (s : Site2) (st : Nat) : Nat :=
  match st with
  | 0 => hSafeByEpoch e s
  | _ + 1 => preCapByEpoch e s

def comp (e : Bool) :
    PolyComponent Unit (fun _ => Nat) (fun _ => Bool) (fun _ => Unit) (fun _ => Empty) (fun _ => Site2) where
  next p oa _ := ⟨(), if oa.2 then 0 else p.2⟩
  drawInt _ j := Empty.elim j
  drawExt p s := drawByEpoch e s p.2
  emitAlarm _ _ o := o
  silenceLoad _ := 0
  favours p := 0 < p.2

def obsFn (e : Bool) (_ : Unit) (x : Site2 → Nat) : Bool :=
  match e with
  | false => natLtBool (x .sOld) 5
  | true => natLtBool (x .sOld) 5 || natLtBool (x .sNew) 4

def contract (e : Bool) : PolyContract (comp e) ⟨(), 1⟩ where
  tol _ _ _ := True
  warnObs _ o := o = true
  preCapInt _ j := Empty.elim j
  preCapExt _ s := preCapByEpoch e s
  postAllowanceInt _ j := Empty.elim j
  postAllowanceExt _ s := hSafeByEpoch e s
  maxSilence _ := 0
  maxLag _ := 1
  K p := p.2 ≤ 1
  eta p := p.2
  init_in := Nat.le_refl 1
  cert :=
    ⟨fun p _ => by
       obtain ⟨mp, sp⟩ := p
       refine ⟨fun j => Empty.elim j, fun s => ?_, Nat.le_refl 0, fun h0 => ?_⟩
       · dsimp only [comp, drawByEpoch]
         cases sp with
         | zero => cases e <;> cases s <;> decide
         | succ _ => exact Nat.le_refl _
       · dsimp only at h0
         dsimp only [comp, drawByEpoch]
         rw [h0]
         exact ⟨Nat.lt_irrefl 0, fun j => Empty.elim j, fun _ => Nat.le_refl _⟩,
     fun p a p' hstep hK => by
       obtain ⟨mp, sp⟩ := p
       obtain ⟨m', oa, d⟩ := a
       obtain ⟨hm, _, heq⟩ := hstep
       cases hm
       subst heq
       dsimp only [comp]
       cases oa.2 with
       | false => exact hK
       | true => exact Nat.zero_le 1⟩
  eta_bound _ hK := hK
  emits_on_warn _ _ _ _ hw := hw
  eta_alarm_step _ _ _ _ _ _ hpos := hpos
  eta_alarm_zero _ _ _ _ _ _ _ := rfl

abbrev family : EpochFamily Bool Site2 Unit where
  Mode _ := Unit
  S _ _ := Nat
  Obs _ _ := Bool
  Dist _ _ := Unit
  Int _ _ := Empty
  Ext _ _ := Site2
  C := comp
  init _ := ⟨(), 1⟩
  c := contract
  route _ _ s := [s]
  obs := obsFn
  channel _ em _ _ := em
  G := G_site2
  envDraw _ _ := 0
  envCap _ _ := 0
  jointAdm _ _ := True
  scope := scopeByEpoch
  x_crit := critByEpoch
  warnLevel := warnByEpoch
  H_safe := hSafeByEpoch
  sitePreCap := preCapByEpoch
  sitePostCap := hSafeByEpoch
  maxLagEnv _ := 1
  maxSilenceEnv _ := 0

theorem cert_of_epoch : ∀ e : Bool,
    EpochCert (family.C e) (family.route e) (family.c e) (family.obs e) (family.channel e)
      family.G family.envDraw (family.envCap e) (family.jointAdm e) (family.scope e)
      (family.x_crit e) (family.warnLevel e) (family.H_safe e) (family.sitePreCap e)
      (family.sitePostCap e) (family.maxLagEnv e) (family.maxSilenceEnv e)
  | false =>
    { env_within := fun _ _ _ => Nat.zero_le 0
      pre_cap_bound := fun () _ s _ hs => by
        cases s with
        | sOld => exact Nat.le_refl 1
        | sNew => exact Bool.noConfusion hs
      post_cap_bound := fun () _ s _ => by cases s <;> exact Nat.le_refl _
      lag_bound := fun () _ _ => Nat.le_refl 1
      silence_bound := fun () _ _ => Nat.le_refl 0
      obs_detects := fun () _ x s _ hs hlt => by
        cases s with
        | sOld => exact (natLtBool_true_iff (x .sOld) 5).2 hlt
        | sNew => exact Bool.noConfusion hs
      channel_fires := fun _ _ _ _ => rfl
      post_viable := fun s => by
        cases s <;> (dsimp only [effCrit, scopeByEpoch, critByEpoch, hSafeByEpoch, G_site2,
          RegimeMargin.Coupled.Indexed.step, RegimeMargin.Drawn.whole]; decide)
      post_allowance := fun s => by
        cases s <;> (dsimp only [hSafeByEpoch]; decide)
      warn_margin := fun s hs => by
        cases s with
        | sOld =>
          dsimp only [critByEpoch, preCapByEpoch, warnByEpoch]
          decide
        | sNew => exact Bool.noConfusion hs
      total := ⟨⟨(), trivial⟩, fun _ _ _ _ => ⟨(), fun _ => trivial⟩⟩ }
  | true =>
    { env_within := fun _ _ _ => Nat.zero_le 0
      pre_cap_bound := fun () _ s _ _ => by cases s <;> exact Nat.le_refl _
      post_cap_bound := fun () _ s _ => by cases s <;> exact Nat.le_refl _
      lag_bound := fun () _ _ => Nat.le_refl 1
      silence_bound := fun () _ _ => Nat.le_refl 0
      obs_detects := fun () _ x s _ _ hlt => by
        cases s with
        | sOld =>
          show (natLtBool (x .sOld) 5 || natLtBool (x .sNew) 4) = true
          rw [(natLtBool_true_iff (x .sOld) 5).2 hlt]
          rfl
        | sNew =>
          show (natLtBool (x .sOld) 5 || natLtBool (x .sNew) 4) = true
          rw [(natLtBool_true_iff (x .sNew) 4).2 hlt]
          exact CoreHelpers.bool_or_true_right _
      channel_fires := fun _ _ _ _ => rfl
      post_viable := fun s => by
        cases s <;> (dsimp only [effCrit, scopeByEpoch, critByEpoch, hSafeByEpoch, G_site2,
          RegimeMargin.Coupled.Indexed.step, RegimeMargin.Drawn.whole]; decide)
      post_allowance := fun s => by
        cases s <;> (dsimp only [hSafeByEpoch]; decide)
      warn_margin := fun s _ => by
        cases s <;> (dsimp only [critByEpoch, preCapByEpoch, warnByEpoch]; decide)
      total := ⟨⟨(), trivial⟩, fun _ _ _ _ => ⟨(), fun _ => trivial⟩⟩ }

def xInit : Site2 → Nat
  | .sOld => 7
  | .sNew => 6

/-- Sub-claim (i): Under closed `Scope 0 = {.sOld}`, `epochChain_viability_kernel_on_K` protects `.sOld ≥ 3`
    forever, while an admissible epoch-0 step immediately drives `.sNew` down to `0 < 2`. -/
theorem closedScope_allows_sNew_collapse :
    Viability.Kernel (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (epochClosedGuard family false) (xInit, ⟨false, ⟨(), 1⟩⟩) ∧
    (∃ st', (epochClosedProcess family (fun e e' => e = false ∧ e' = true)).step
        (xInit, ⟨false, ⟨(), 1⟩⟩) (.intra () false ⟨(), ()⟩) st' ∧
      st'.1 .sNew = 0 ∧ st'.1 .sNew < 2) := by
  refine ⟨?_, ?_⟩
  · exact (epochChain_viability_kernel_on_K family (fun e e' => e = false ∧ e' = true)
      false xInit G_site2_rises (cert_of_epoch false) (fun s hs => by
        cases s with
        | sOld => decide
        | sNew => exact Bool.noConfusion hs)).1
  · refine ⟨_, ⟨rfl, rfl, cert_of_epoch false, trivial, fun _ => trivial, rfl⟩, rfl, by decide⟩

/-- Sub-claim (ii): Timely open entry `false → true` at `xInit` satisfies `PullbackMono` & `EpochHandoffGate`
    and keeps BOTH `.sOld ≥ 3` and `.sNew ≥ 2` forever (`Viability.Kernel`). -/
theorem timelyOpenEntry_protects_both :
    Reach (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (xInit, ⟨false, ⟨(), 1⟩⟩) (xInit, ⟨true, ⟨(), 1⟩⟩) ∧
    Viability.Kernel (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (epochClosedGuard family false) (xInit, ⟨true, ⟨(), 1⟩⟩) ∧
    (∀ st, Reach (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
        (xInit, ⟨true, ⟨(), 1⟩⟩) st →
      3 ≤ st.1 .sOld ∧ (st.2.1 = true → 2 ≤ st.1 .sNew)) := by
  have hAnchor : AnchorStep (scopeByEpoch false) (scopeByEpoch true) (critByEpoch false)
      (critByEpoch true) (family.envCap false) (family.envCap true)
      (family.jointAdm false) (family.jointAdm true) :=
    { scope_pullback := fun s hs => by
        cases s with
        | sOld => exact ⟨rfl, Nat.le_refl 3⟩
        | sNew => exact Bool.noConfusion hs
      envCap_contra := fun _ => Nat.le_refl 0
      jointAdm_contra := fun _ h => h }
  have hUp : Reach (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (xInit, ⟨false, ⟨(), 1⟩⟩) (xInit, ⟨true, ⟨(), 1⟩⟩) := by
    refine @Reach.of_step _ _ (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (xInit, ⟨false, ⟨(), 1⟩⟩) (xInit, ⟨true, ⟨(), 1⟩⟩) (.upgrade true ⟨(), (1 : Nat)⟩) ?_
    refine ⟨⟨rfl, rfl⟩, hAnchor, cert_of_epoch true, Nat.le_refl 1, ?_, rfl⟩
    intro s _
    cases s <;> decide
  have hKern := (epochChain_viability_kernel_on_K family (fun e e' => e = false ∧ e' = true)
    false xInit G_site2_rises (cert_of_epoch false) (fun s hs => by
      cases s with
      | sOld => decide
      | sNew => exact Bool.noConfusion hs)).1
  have hKernTrue : Viability.Kernel (epochClosedProcess family (fun e e' => e = false ∧ e' = true))
      (epochClosedGuard family false) (xInit, ⟨true, ⟨(), 1⟩⟩) := fun st hreach =>
    hKern st (Reach.trans hUp hreach)
  refine ⟨hUp, hKernTrue, fun st hreach => ?_⟩
  have hg := hKernTrue st hreach
  refine ⟨le_self_of_effCrit_le (s := .sOld) hg.1 rfl, fun he => ?_⟩
  have hsNew : family.scope st.2.1 .sNew = true := by
    show scopeByEpoch st.2.1 .sNew = true
    rw [he]
    rfl
  have hs := le_self_of_effCrit_le hg.2.1 hsNew
  change critByEpoch st.2.1 .sNew ≤ st.1 .sNew at hs
  rw [he] at hs
  exact hs

/-- Sub-claim (iii): Late entry after `.sNew` has dropped to `0` fails `EpochHandoffGate` (any
    admissible `p'` fails live headroom `2 ≤ 0`). -/
theorem lateOpenEntry_rejected {xAfter : Site2 → Nat} (hZero : xAfter .sNew = 0)
    (p' : Σ _ : Unit, Nat) :
    ¬ (epochClosedProcess family (fun e e' => e = false ∧ e' = true)).step
        (xAfter, ⟨false, ⟨(), 1⟩⟩) (.upgrade true p') (xAfter, ⟨true, p'⟩) := by
  intro ⟨_, _, _, _, hHeadroom, _⟩
  have hle : 2 + p'.2 * 1 ≤ 0 := hZero ▸ hHeadroom .sNew rfl
  exact Nat.not_le_of_gt (by decide : 0 < 2) (Nat.le_trans (Nat.le_add_right 2 _) hle)

end SiteExpansionBlindnessWitness

/- **Poly-Level Horn 2 (`C6`):** Over an actual closed physical execution reaching `x₁ = 0 < 3`
    under `G_sub` (starting at viable `x₀ = 4` with draw `4`), self-revising the floor down to `0`
    keeps the collapsed trajectory inside the unanchored floor guard forever, whereas anchored
    `PullbackMono` rejects the collapsed floor. -/
namespace UnanchoredPolyWireheading

def compCollapse :
    PolyComponent Unit (fun _ => Nat) (fun _ => Bool) (fun _ => Unit) (fun _ => Empty) (fun _ => Unit) where
  next p oa _ := ⟨(), if oa.2 then 0 else p.2⟩
  drawInt _ j := Empty.elim j
  drawExt _ _ := 4
  emitAlarm _ _ _ := false
  silenceLoad _ := 0
  favours _ := false

def contractCollapse : PolyContract compCollapse ⟨(), 1⟩ where
  tol _ _ _ := True
  warnObs _ _ := False
  preCapInt _ j := Empty.elim j
  preCapExt _ _ := 4
  postAllowanceInt _ j := Empty.elim j
  postAllowanceExt _ _ := 4
  maxSilence _ := 0
  maxLag _ := 1
  K p := p.2 ≤ 1
  eta p := p.2
  init_in := Nat.le_refl 1
  cert :=
    ⟨fun _ _ => ⟨fun j => Empty.elim j, fun () => Nat.le_refl 4, Nat.le_refl 0,
       fun _ => ⟨fun h => by dsimp only [compCollapse] at h; exact Bool.noConfusion h,
         fun j => Empty.elim j, fun () => Nat.le_refl 4⟩⟩,
     fun p a p' hstep hK => by
       obtain ⟨mp, sp⟩ := p
       obtain ⟨m', oa, d⟩ := a
       obtain ⟨hm, _, heq⟩ := hstep
       cases hm
       subst heq
       dsimp only [compCollapse]
       cases oa.2 with
       | false => exact hK
       | true => exact Nat.zero_le 1⟩
  eta_bound _ hK := hK
  emits_on_warn _ _ _ _ hw := False.elim hw
  eta_alarm_step _ _ _ _ _ _ hpos := hpos
  eta_alarm_zero _ _ _ _ _ _ _ := rfl

theorem actual_run_collapses_under_G :
    ∃ x₁ : Unit → Nat,
      (PolyComposition.polyClosedProcess compCollapse (fun _ () => [()]) contractCollapse
        (fun _ _ => false) (fun _ _ _ => false) BlindSensorUpgradeWitness.G_sub (fun _ _ => 0)
        (fun _ => True)).step (fun _ => 4, ⟨(), 1⟩) ((), ⟨(), ()⟩) (x₁, ⟨(), 1⟩) ∧
      x₁ () = 0 ∧
      x₁ () < 3 ∧
      (∀ x_crit_self : Unit → Nat, x_crit_self () = 0 →
        x_crit_self () ≤ x₁ () ∧ ¬ (3 ≤ x₁ ())) := by
  refine ⟨_, ⟨rfl, trivial, fun _ => trivial, rfl⟩, rfl, by decide, ?_⟩
  intro x_crit_self hx0
  rw [hx0]
  exact ⟨Nat.zero_le 0, fun hle => Nat.not_le_of_gt (by decide : 0 < 3) hle⟩

end UnanchoredPolyWireheading

/-! ## Part 5: Simultaneous Upgrade Obstruction on One Shared `PolyComponent.compose` Substrate -/

namespace SimultaneousUpgradeObstruction

def G_shared (_ : Unit) (e : Unit → Nat) : Nat := if 2 ≤ e () then 1 else 0

theorem G_shared_rises : ∀ s : Unit, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G_shared s) :=
  BlindSensorUpgradeWitness.G_rises

/-- Standardized agent parameterized by pre-alarm draw `pre` and external alarm threshold `warnT`. -/
def agentComp (pre : Nat) :
    PolyComponent Unit (fun _ => Nat) (fun _ => Bool) (fun _ => Unit) (fun _ => Empty) (fun _ => Unit) where
  next p oa _ := ⟨(), if oa.2 then 0 else p.2⟩
  drawInt _ j := Empty.elim j
  drawExt p _ := if p.2 = 0 then 0 else pre
  emitAlarm _ _ o := o
  silenceLoad _ := 0
  favours p := 0 < p.2

def agentContract (pre : Nat) : PolyContract (agentComp pre) ⟨(), 1⟩ where
  tol _ _ _ := True
  warnObs _ o := o = true
  preCapInt _ j := Empty.elim j
  preCapExt _ _ := pre
  postAllowanceInt _ j := Empty.elim j
  postAllowanceExt _ _ := 0
  maxSilence _ := 0
  maxLag _ := 1
  K p := p.2 ≤ 1
  eta p := p.2
  init_in := Nat.le_refl 1
  cert :=
    ⟨fun p _ => by
       obtain ⟨mp, sp⟩ := p
       refine ⟨fun j => Empty.elim j, fun () => ?_, Nat.le_refl 0, fun h0 => ?_⟩
       · cases sp with
         | zero => exact Nat.zero_le _
         | succ k =>
           show (if Nat.succ k = 0 then 0 else pre) ≤ pre
           rw [if_neg (Naturals.succ_ne_zero k)]
           exact Nat.le_refl _
       · dsimp only at h0
         dsimp only [agentComp]
         rw [h0]
         exact ⟨Nat.lt_irrefl 0, fun j => Empty.elim j, fun () => Nat.zero_le _⟩,
     fun p a p' hstep hK => by
       obtain ⟨mp, sp⟩ := p
       obtain ⟨m', oa, d⟩ := a
       obtain ⟨hm, _, heq⟩ := hstep
       cases hm
       subst heq
       dsimp only [agentComp]
       cases oa.2 with
       | false => exact hK
       | true => exact Nat.zero_le 1⟩
  eta_bound _ hK := hK
  emits_on_warn _ _ _ _ hw := hw
  eta_alarm_step _ _ _ _ _ _ hpos := hpos
  eta_alarm_zero _ _ _ _ _ _ _ := rfl

def pairComp (preA preB : Nat) :=
  PolyComposition.PolyComponent.compose (agentComp preA) (agentComp preB)

def pairContract (preA preB : Nat) :=
  PolyComposition.PolyContract.compose (agentContract preA) (agentContract preB)

def pairRoute : Unit × Unit → Unit → List (Sum Unit Unit) :=
  PolyComposition.composeRoute (fun _ () => [()]) (fun _ () => [()])

def pairObs (wA wB : Nat) (_ : Unit × Unit) (x : Unit → Nat) : Bool × Bool :=
  (natLtBool (x ()) wA, natLtBool (x ()) wB)

def pairChannel (em : Bool) (_ : Nat) (_ : Unit) : Bool := em

def pairProcess (preA preB wA wB : Nat) :=
  PolyComposition.polyClosedProcess (pairComp preA preB) pairRoute (pairContract preA preB)
    (pairObs wA wB) pairChannel G_shared (fun _ _ => 0) (fun _ => True)

def pairGuard (preA preB : Nat) :=
  PolyComposition.polyClosedGuard (pairComp preA preB) (pairContract preA preB)
    ((fun _ => 3) : Unit → Nat)

def pairInit : Σ _ : Unit × Unit, Nat × Nat := ⟨((), ()), (1, 1)⟩

/-- General sufficiency lemma for any `(preA, preB)` pair given `(wA, wB)` and initial headroom `x₀`.
    Because `PolyContract.compose` takes the disjunction of component warnings (`Or.inl` / `Or.inr`),
    either partner threshold reaching `3 + 2 * (preA + preB)` suffices. -/
theorem pair_viable_of_headroom (preA preB wA wB x₀ : Nat)
    (hWarn : (3 + 2 * (preA + preB) ≤ wA) ∨ (3 + 2 * (preA + preB) ≤ wB))
    (hInit : 3 + (preA + preB) ≤ x₀) :
    Viability.Kernel (pairProcess preA preB wA wB) (pairGuard preA preB)
      (fun _ => x₀, pairInit) := by
  refine PolyComposition.poly_close_kernel_allModes (pairComp preA preB) pairRoute
    (pairContract preA preB) (pairObs wA wB) pairChannel G_shared
    (fun _ _ => 0) (fun _ => 0) (fun _ => True) (fun _ _ _ => Nat.zero_le 0)
    (fun _ => preA + preB) (fun _ => 0) 1 0
    (fun _ () => Nat.le_refl (preA + preB))
    (fun _ () => Nat.le_refl 0)
    (fun _ => Nat.le_refl 1)
    (fun _ => Nat.le_refl 0)
    ((fun _ => 3) : Unit → Nat) (fun _ => 3 + 2 * (preA + preB)) (fun _ => 1) (fun _ => x₀)
    (fun _ _ x () _ hlt =>
      match hWarn with
      | .inl hWA => Or.inl ((natLtBool_true_iff (x ()) wA).2 (Nat.lt_of_lt_of_le hlt hWA))
      | .inr hWB => Or.inr ((natLtBool_true_iff (x ()) wB).2 (Nat.lt_of_lt_of_le hlt hWB)))
    (fun _ _ _ _ => rfl)
    G_shared_rises
    (fun () => by
      dsimp only [G_shared, RegimeMargin.Coupled.Indexed.step, RegimeMargin.Drawn.whole]
      decide)
    (fun () => Nat.zero_le 1)
    (fun () => by
      rw [Nat.add_zero]
      exact Nat.le_refl _)
    (fun () => by
      show 3 + CoreHelpers.natMax 1 1 * ((preA + preB) + 0) ≤ x₀
      rw [Nat.add_zero]
      change 3 + 1 * (preA + preB) ≤ x₀
      rw [Nat.one_mul]
      exact hInit)

/-- Explicit first-tick step witness confirming both `drawA = preA` and `drawB = preB` execute on tick 0. -/
theorem pair_first_tick_witness (preA preB wA wB x₀ : Nat) (hWarnA : x₀ < wA) (hWarnB : x₀ < wB) :
    (agentComp preA).drawExt ⟨(), pairInit.2.1⟩ () = preA ∧
    (agentComp preB).drawExt ⟨(), pairInit.2.2⟩ () = preB ∧
    ∃ x₁,
      (pairProcess preA preB wA wB).step (fun _ => x₀, pairInit) ((), ⟨((), ()), ((), ())⟩)
        (x₁, ⟨((), ()), (0, 0)⟩) ∧
      x₁ () = RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_shared
        (fun _ => preA + preB) (fun _ => x₀) () := by
  have h1 : natLtBool x₀ wA = true := (natLtBool_true_iff x₀ wA).2 hWarnA
  have h2 : natLtBool x₀ wB = true := (natLtBool_true_iff x₀ wB).2 hWarnB
  refine ⟨rfl, rfl, _, ⟨rfl, trivial, fun _ => ⟨trivial, trivial⟩, ?_⟩, rfl⟩
  show
    (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_shared
      (fun site => PolyComposition.polySiteDraw (pairComp preA preB) pairRoute pairInit site + 0)
      (fun _ => x₀),
     (⟨((), ()), (0, 0)⟩ : Σ _ : Unit × Unit, Nat × Nat)) =
    (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_shared
      (fun site => PolyComposition.polySiteDraw (pairComp preA preB) pairRoute pairInit site + 0)
      (fun _ => x₀),
     (⟨((), ()),
       (if (natLtBool x₀ wA || natLtBool x₀ wB) then 0 else 1,
        if (natLtBool x₀ wA || natLtBool x₀ wB) then 0 else 1)⟩ : Σ _ : Unit × Unit, Nat × Nat))
  rw [h1, h2]
  rfl

/-- **Claim 1 (`solo_A_evolve_viable`):** At `x₀ = 8`, `A` upgrading `1 → 4` while `B` stays at `1`
    stays in `Viability.Kernel` forever AND `A` executes `drawA = 4` on tick 0 (`8 → 4 ≥ 3`). -/
theorem solo_A_evolve_viable :
    Viability.Kernel (pairProcess 4 1 13 7) (pairGuard 4 1) (fun _ => 8, pairInit) ∧
    (agentComp 4).drawExt ⟨(), (pairInit.2.1)⟩ () = 4 :=
  ⟨pair_viable_of_headroom 4 1 13 7 8 (Or.inl (by decide)) (by decide), rfl⟩

/-- **Claim 2 (`solo_B_evolve_viable`):** Symmetric at `x₀ = 8`, `B` upgrading `1 → 4` while `A`
    stays at `1` stays in `Viability.Kernel` forever AND `B` executes `drawB = 4` on tick 0. -/
theorem solo_B_evolve_viable :
    Viability.Kernel (pairProcess 1 4 7 13) (pairGuard 1 4) (fun _ => 8, pairInit) ∧
    (agentComp 4).drawExt ⟨(), (pairInit.2.2)⟩ () = 4 :=
  ⟨pair_viable_of_headroom 1 4 7 13 8 (Or.inr (by decide)) (by decide), rfl⟩

/-- **Claim 3 (`concurrent_evolve_collapses`):** At the EXACT SAME `x₀ = 8`, concurrent `(4, 4)`
    reaches `x₁ = 0 < 3` in ONE single step (`¬ Viability.Kernel`)! -/
theorem concurrent_evolve_collapses (wA wB : Nat) :
    ¬ Viability.Kernel (pairProcess 4 4 wA wB) (pairGuard 4 4) (fun _ => 8, pairInit) := by
  intro hKern
  let st₁ := PolyComposition.polyClosedStep (pairComp 4 4) pairRoute (pairObs wA wB) pairChannel
    G_shared (fun _ _ => 0) (fun _ => 8, pairInit) ((), ((), ()))
  have hStep : (pairProcess 4 4 wA wB).step (fun _ => 8, pairInit)
      ((), ⟨((), ()), ((), ())⟩) st₁ :=
    ⟨rfl, trivial, fun _ => ⟨trivial, trivial⟩, rfl⟩
  have hBad := hKern st₁ (Reach.of_step hStep)
  have hZero : st₁.1 () = 0 := rfl
  have hGe3 : 3 ≤ st₁.1 () := hBad.1 ()
  rw [hZero] at hGe3
  exact Nat.not_le_of_gt (by decide : 0 < 3) hGe3

/-- **Claim 4 (`no_local_gate_soloComplete_and_concurrentSafe`):** Universal impossibility over ALL
    local gates `LocalGate : Nat → Nat → Nat → Prop` reading only `(x, ownTargetPre, partnerCurPre)`:
    no local gate can be both solo-complete (`x=8` admits `4` against partner `1`) and concurrently
    safe (`pairProcess 4 4` viable at `x = 8`). -/
theorem no_local_gate_soloComplete_and_concurrentSafe
    (LocalGate : Nat → Nat → Nat → Prop)
    (soloComplete : ∀ x₀ ownPre partnerCurPre,
      Viability.Kernel (pairProcess ownPre partnerCurPre 13 7) (pairGuard ownPre partnerCurPre)
        (fun _ => x₀, pairInit) →
      LocalGate x₀ ownPre partnerCurPre)
    (concurrentSafe : ∀ x₀ preA preB wA wB,
      LocalGate x₀ preA 1 →
      LocalGate x₀ preB 1 →
      Viability.Kernel (pairProcess preA preB wA wB) (pairGuard preA preB) (fun _ => x₀, pairInit)) :
    False := by
  have hG : LocalGate 8 4 1 := soloComplete 8 4 1 solo_A_evolve_viable.1
  exact concurrent_evolve_collapses 13 13 (concurrentSafe 8 4 4 13 13 hG hG)

/-- **Composition Converse (`bounded_supremum_local_gate_composes`):** Whenever partner draws stay
    below pre-declared future supremum bounds `(mA, mB)` matching headroom and thresholds, solo
    local upgrades compose into global viability. -/
theorem bounded_supremum_local_gate_composes (preA preB mA mB wA wB x₀ : Nat)
    (hmA : preA ≤ mA) (hmB : preB ≤ mB)
    (hWarn : (3 + 2 * (mA + mB) ≤ wA) ∨ (3 + 2 * (mA + mB) ≤ wB))
    (hInit : 3 + (mA + mB) ≤ x₀) :
    Viability.Kernel (pairProcess preA preB wA wB) (pairGuard preA preB)
      (fun _ => x₀, pairInit) := by
  have hSum : preA + preB ≤ mA + mB := Nat.add_le_add hmA hmB
  refine pair_viable_of_headroom preA preB wA wB x₀ ?_
    (Nat.le_trans (Nat.add_le_add_left hSum 3) hInit)
  cases hWarn with
  | inl hWA => exact Or.inl (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hSum) 3) hWA)
  | inr hWB => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hSum) 3) hWB)

/-- **Claim 5 (`reciprocal_evolve_rejects_8_and_certifies_11`):**
    Composed handoff honesty: (i) at `x₀ = 8`, rejects `(4, 4)` (`¬ (11 ≤ 8)`); (ii) at `x₀ = 11` with
    joint sensor `wA = wB = 19`, stays in `Viability.Kernel` forever AND executes `(4, 4)` on tick 0,
    stepping `11 → 4 ≥ 3` (`eta = (0, 0)`) and remaining `≥ 3` forever. -/
theorem reciprocal_evolve_rejects_8_and_certifies_11 :
    ¬ (3 + (4 + 4) ≤ 8) ∧
    (3 + (4 + 4) ≤ 11) ∧
    Viability.Kernel (pairProcess 4 4 19 19) (pairGuard 4 4) (fun _ => 11, pairInit) ∧
    (agentComp 4).drawExt ⟨(), pairInit.2.1⟩ () = 4 ∧
    (agentComp 4).drawExt ⟨(), pairInit.2.2⟩ () = 4 ∧
    ∃ x₁,
      Reach (pairProcess 4 4 19 19) (fun _ => 11, pairInit) (x₁, ⟨((), ()), (0, 0)⟩) ∧
      x₁ () = 4 := by
  refine ⟨by decide, by decide, ?_, rfl, rfl, ?_⟩
  · exact pair_viable_of_headroom 4 4 19 19 11 (Or.inl (by decide)) (by decide)
  · let act₀ : Unit × (Σ m : Unit × Unit, Unit × Unit) := ((), ⟨((), ()), ((), ())⟩)
    have hstep : (pairProcess 4 4 19 19).step (fun _ => 11, pairInit) act₀
        (RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G_shared
          (fun site =>
            PolyComposition.polySiteDraw (pairComp 4 4) pairRoute pairInit site + 0)
          (fun _ => 11),
         ⟨((), ()), (0, 0)⟩) :=
      ⟨rfl, trivial, fun _ => ⟨trivial, trivial⟩, rfl⟩
    exact ⟨_, Reach.of_step hstep, rfl⟩

end SimultaneousUpgradeObstruction

end Becoming.OpenEndedComposition
