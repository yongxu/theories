import Becoming.TransformativeViability

/-!
# Open-Ended Composition — `TransformativeViability` Bridge (`Becoming.OpenEndedTransformBridge`)

Upward bridge joining `Becoming.OpenEndedComposition`'s epoch-indexed capability transformation
(`TransformsAcrossEpochs`, `SafeAnchored`, `RigidLockInWitness`, `Horn2WebWitness`) onto
`Becoming.TransformativeViability` (`TransformsViably`, `ReserveSafe`). Separated from
`Becoming.OpenEndedComposition` so the core epoch-handoff and switchover theory compiles directly
above `Becoming.PolyCompositionCore` without pulling in `TransformativeViability`.

Opens `namespace Becoming.OpenEndedComposition` so every fully qualified declaration name is preserved.
All declarations compile with `0` axioms.
AI-written (Explanatory Compression Wave 3, 27 November 2026).
-/

namespace Becoming.OpenEndedComposition

open Generative

/-- Alternating bit. -/
def altBool : Nat → Bool
  | 0 => false
  | t + 1 => !altBool t

theorem altBool_succ_of_false {t : Nat} (h : altBool t = false) : altBool (t + 1) = true :=
  congrArg (fun b => !b) h

theorem altBool_succ_of_true {t : Nat} (h : altBool t = true) : altBool (t + 1) = false :=
  congrArg (fun b => !b) h


/-! ## Part 1: Capabilities across epochs, the exact reduction, Horn 1a and Horn 2 -/

section Epochs

variable {F C Epoch : Type}

/-- Transformation across epochs `epoch : Nat → Epoch`: the substrate condition of the current
epoch holds from `T`; every capability realized at `s` has a witnessed successor (`Preserves`)
realized at every later `t`, read in that epoch's own carrier; and every step turns over some
admitted formation. -/
def TransformsAcrossEpochs (W : Web F C) (epoch : Nat → Epoch) (Safe : Epoch → Nat → Prop)
    (Cap : Epoch → Type) (cap : (e : Epoch) → F → Cap e)
    (Preserves : (e₁ e₂ : Epoch) → Cap e₁ → Cap e₂ → Prop) (T : Nat) : Prop :=
  (∀ s, T ≤ s → Safe (epoch s) s) ∧
    (∀ s t, T ≤ s → s ≤ t → ∀ k : Cap (epoch s),
      W.MacroAdmits (cap (epoch s)) (W.level s) s k →
      ∃ k' : Cap (epoch t), Preserves (epoch s) (epoch t) k k' ∧
        W.MacroAdmits (cap (epoch t)) (W.level t) t k') ∧
    (∀ t, T ≤ t → ∃ f, W.Admits (W.level t) t f ∧ ¬ W.Admits (W.level (t + 1)) (t + 1) f)

/-- **Exact reduction.** With one epoch, one carrier and `Preserves := Eq`,
`TransformsAcrossEpochs` is `Becoming.TransformsViably`. -/
theorem constantEpoch_iff_transformsViably {K : Type} (W : Web F C) (Safe : Nat → Prop)
    (cap : F → K) (T : Nat) :
    TransformsAcrossEpochs W (fun _ => ()) (fun _ => Safe) (fun _ => K) (fun _ => cap)
      (fun _ _ a b => a = b) T ↔ TransformsViably W Safe cap T :=
  ⟨fun ⟨hSafe, hMacro, hTurn⟩ =>
    ⟨hSafe,
     fun s t hs hst k hm =>
       match hMacro s t hs hst k hm with
       | ⟨_, rfl, hm'⟩ => hm',
     hTurn⟩,
   fun ⟨hSafe, hMacro, hTurn⟩ =>
    ⟨hSafe, fun s t hs hst k hm => ⟨k, rfl, hMacro s t hs hst k hm⟩, hTurn⟩⟩

/-- `TransformsViably` keeps every realized capability under its one reading. -/
theorem transformsViably_forbids_retirement {K : Type} {W : Web F C} {Safe : Nat → Prop}
    {cap : F → K} {T s t : Nat} {k : K} (tv : TransformsViably W Safe cap T) (hs : T ≤ s)
    (hst : s ≤ t) (hadm : W.MacroAdmits cap (W.level s) s k) :
    W.MacroAdmits cap (W.level t) t k :=
  tv.2.1 s t hs hst k hadm

/-- Epoch-wise substrate conditions are anchored to `origSafe` when each implies it. -/
def SafeAnchored (Safe : Epoch → Nat → Prop) (origSafe : Nat → Prop) : Prop :=
  ∀ e t, Safe e t → origSafe t

/-- Under an anchored substrate condition, `TransformsAcrossEpochs` keeps the original one. -/
theorem anchored_reserveSafe {W : Web F C} {epoch : Nat → Epoch} {Safe : Epoch → Nat → Prop}
    {Cap : Epoch → Type} {cap : (e : Epoch) → F → Cap e}
    {Preserves : (e₁ e₂ : Epoch) → Cap e₁ → Cap e₂ → Prop} {T : Nat} {origSafe : Nat → Prop}
    (anchor : SafeAnchored Safe origSafe)
    (tv : TransformsAcrossEpochs W epoch Safe Cap cap Preserves T) : ReserveSafe origSafe T :=
  fun t ht => anchor (epoch t) t (tv.1 t ht)

/-- **Anchored rejection.** A run breaking the original condition at some `t ≥ T` fails every
anchored `TransformsAcrossEpochs`, whatever carriers and replacements it is read with. -/
theorem anchored_rejects_unsafe {W : Web F C} {epoch : Nat → Epoch} {Safe : Epoch → Nat → Prop}
    {Cap : Epoch → Type} {cap : (e : Epoch) → F → Cap e}
    {Preserves : (e₁ e₂ : Epoch) → Cap e₁ → Cap e₂ → Prop} {T t : Nat} {origSafe : Nat → Prop}
    (anchor : SafeAnchored Safe origSafe) (ht : T ≤ t) (broken : ¬ origSafe t) :
    ¬ TransformsAcrossEpochs W epoch Safe Cap cap Preserves T :=
  fun tv => broken (anchored_reserveSafe anchor tv t ht)

end Epochs

/-! ### Horn 1a: rigid lock-in (`RigidLockInWitness`) -/

namespace RigidLockInWitness

inductive Cond where
  | cSub | cLeg | cModA | cModB | cEmerg

inductive Form where
  | fSub | fLeg | fModA | fModB | fEmerg

/-- Epoch-0 carrier: it has no name for the later forms. -/
inductive Cap0 where
  | kSub | kLegacy

/-- Epoch-1 carrier: the replacement and an emergent capability. -/
inductive Cap1 where
  | kSub | kMod | kEmergent

def CapAt : Bool → Type
  | false => Cap0
  | true => Cap1

/-- The epoch-0 reading; its values on forms not yet present are never read at epoch 0. -/
def cap0 : Form → Cap0
  | .fSub => .kSub
  | .fLeg => .kLegacy
  | .fModA => .kSub
  | .fModB => .kSub
  | .fEmerg => .kSub

def cap1 : Form → Cap1
  | .fSub => .kSub
  | .fLeg => .kMod
  | .fModA => .kMod
  | .fModB => .kMod
  | .fEmerg => .kEmergent

def capAt : (e : Bool) → Form → CapAt e
  | false => cap0
  | true => cap1

/-- Witnessed replacement: `kLegacy` is replaced by `kMod`, `kSub` continues, nothing goes back. -/
def Preserves : (e₁ e₂ : Bool) → CapAt e₁ → CapAt e₂ → Prop
  | false, false, a, b => @Eq Cap0 a b
  | true, true, a, b => @Eq Cap1 a b
  | false, true, a, b => replaces a b
  | true, false, _, _ => False
where
  replaces : Cap0 → Cap1 → Prop
    | .kSub, .kSub => True
    | .kLegacy, .kMod => True
    | .kSub, .kMod => False
    | .kSub, .kEmergent => False
    | .kLegacy, .kSub => False
    | .kLegacy, .kEmergent => False

def level (t : Nat) : Cond → Nat
  | .cSub => 1
  | .cLeg => match t with | 0 => 1 | _ + 1 => 0
  | .cModA => match t with | 0 => 0 | t' + 1 => cond (altBool t') 0 1
  | .cModB => match t with | 0 => 0 | t' + 1 => cond (altBool t') 1 0
  | .cEmerg => match t with | 0 => 0 | _ + 1 => 1

/-- Every form needs the substrate; each other form also needs its own condition. -/
def ownCond : Form → Cond → Prop
  | .fSub, .cSub => True
  | .fSub, .cLeg => False
  | .fSub, .cModA => False
  | .fSub, .cModB => False
  | .fSub, .cEmerg => False
  | .fLeg, .cSub => True
  | .fLeg, .cLeg => True
  | .fLeg, .cModA => False
  | .fLeg, .cModB => False
  | .fLeg, .cEmerg => False
  | .fModA, .cSub => True
  | .fModA, .cLeg => False
  | .fModA, .cModA => True
  | .fModA, .cModB => False
  | .fModA, .cEmerg => False
  | .fModB, .cSub => True
  | .fModB, .cLeg => False
  | .fModB, .cModA => False
  | .fModB, .cModB => True
  | .fModB, .cEmerg => False
  | .fEmerg, .cSub => True
  | .fEmerg, .cLeg => False
  | .fEmerg, .cModA => False
  | .fEmerg, .cModB => False
  | .fEmerg, .cEmerg => True

def reqCond (_ : Nat) : Form → Cond → Prop := ownCond

def web : Web Form Cond where
  level := level
  active _ _ := True
  requires := reqCond
  need _ _ _ := 1
  draws := reqCond

def epoch : Nat → Bool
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

theorem not_admits_leg_succ (t : Nat) : ¬ web.Admits (web.level (t + 1)) (t + 1) .fLeg :=
  fun hadm => Nat.not_succ_le_zero 0 (hadm .cLeg trivial)

theorem admits_modA {t : Nat} (h : altBool t = false) :
    web.Admits (web.level (t + 1)) (t + 1) .fModA := by
  intro c hreq
  cases c with
  | cSub => exact Nat.le_refl 1
  | cModA =>
    show 1 ≤ cond (altBool t) 0 1
    rw [h]
    exact Nat.le_refl 1
  | cLeg | cModB | cEmerg => exact False.elim hreq

theorem not_admits_modA {t : Nat} (h : altBool t = true) :
    ¬ web.Admits (web.level (t + 1)) (t + 1) .fModA := by
  intro hadm
  have hle : 1 ≤ cond (altBool t) 0 1 := hadm .cModA trivial
  rw [h] at hle
  exact Nat.not_succ_le_zero 0 hle

theorem admits_modB {t : Nat} (h : altBool t = true) :
    web.Admits (web.level (t + 1)) (t + 1) .fModB := by
  intro c hreq
  cases c with
  | cSub => exact Nat.le_refl 1
  | cModB =>
    show 1 ≤ cond (altBool t) 1 0
    rw [h]
    exact Nat.le_refl 1
  | cLeg | cModA | cEmerg => exact False.elim hreq

theorem not_admits_modB {t : Nat} (h : altBool t = false) :
    ¬ web.Admits (web.level (t + 1)) (t + 1) .fModB := by
  intro hadm
  have hle : 1 ≤ cond (altBool t) 1 0 := hadm .cModB trivial
  rw [h] at hle
  exact Nat.not_succ_le_zero 0 hle

theorem admits_emerg (t : Nat) : web.Admits (web.level (t + 1)) (t + 1) .fEmerg := by
  intro c hreq
  cases c with
  | cSub | cEmerg => exact Nat.le_refl 1
  | cLeg | cModA | cModB => exact False.elim hreq

theorem micro_turnover (t : Nat) :
    ∃ f, web.Admits (web.level t) t f ∧ ¬ web.Admits (web.level (t + 1)) (t + 1) f := by
  cases t with
  | zero => exact ⟨.fLeg, admits_leg_zero, not_admits_leg_succ 0⟩
  | succ t' =>
    cases h : altBool t' with
    | false => exact ⟨.fModA, admits_modA h, not_admits_modA (altBool_succ_of_false h)⟩
    | true => exact ⟨.fModB, admits_modB h, not_admits_modB (altBool_succ_of_true h)⟩

/-- A replacement form is present at every step after the retirement. -/
theorem admits_mod_some (t : Nat) :
    ∃ f, cap1 f = .kMod ∧ web.Admits (web.level (t + 1)) (t + 1) f := by
  cases h : altBool t with
  | false => exact ⟨.fModA, rfl, admits_modA h⟩
  | true => exact ⟨.fModB, rfl, admits_modB h⟩

/-- The emergent capability is realized at epoch 1 and is the replacement of nothing. -/
theorem emergent_not_replacement :
    (∃ t f, epoch t = true ∧ web.Admits (web.level t) t f ∧ cap1 f = .kEmergent) ∧
    (∀ k0 : Cap0, ¬ Preserves.replaces k0 .kEmergent) :=
  ⟨⟨1, .fEmerg, rfl, admits_emerg 0, rfl⟩, fun k0 => by cases k0 <;> exact id⟩

/-- **Horn 1a, positive side.** The retiring run satisfies `TransformsAcrossEpochs`. -/
theorem rigidLockIn_transformsAcrossEpochs :
    TransformsAcrossEpochs web epoch Safe CapAt capAt Preserves 0 := by
  refine ⟨fun _ _ => Nat.le_refl 1, ?_, fun t _ => micro_turnover t⟩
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
        obtain ⟨g, hg, hadm'⟩ := admits_mod_some t'
        exact ⟨.kMod, trivial, ⟨g, hg, hadm'⟩⟩
  | succ s' =>
    cases t with
    | zero => exact absurd hst (Nat.not_succ_le_zero s')
    | succ t' =>
      cases k with
      | kSub => exact ⟨.kSub, rfl, ⟨.fSub, rfl, admits_sub (t' + 1)⟩⟩
      | kMod =>
        obtain ⟨g, hg, hadm'⟩ := admits_mod_some t'
        exact ⟨.kMod, rfl, ⟨g, hg, hadm'⟩⟩
      | kEmergent => exact ⟨.kEmergent, rfl, ⟨.fEmerg, rfl, admits_emerg t'⟩⟩

/-- **Horn 1a, lock-in.** Every fixed reading `cap'` keeping the retired form apart from the forms
present at `t = 1` fails `TransformsViably`, though the substrate stays safe throughout. -/
theorem rigidLockIn_fails_all_separating_caps {K' : Type} (cap' : Form → K')
    (sepSub : cap' .fLeg ≠ cap' .fSub) (sepModA : cap' .fLeg ≠ cap' .fModA)
    (sepEmerg : cap' .fLeg ≠ cap' .fEmerg) :
    ¬ TransformsViably web (fun t => 1 ≤ web.level t .cSub) cap' 0 := fun tv =>
  match tv.2.1 0 1 (Nat.le_refl 0) (Nat.zero_le 1) (cap' .fLeg) ⟨.fLeg, rfl, admits_leg_zero⟩ with
  | ⟨f, hcap, hadm⟩ => by
    cases f with
    | fSub => exact sepSub hcap.symm
    | fLeg => exact not_admits_leg_succ 0 hadm
    | fModA => exact sepModA hcap.symm
    | fModB => exact not_admits_modB rfl hadm
    | fEmerg => exact sepEmerg hcap.symm

/-- The epoch-0 reading, kept for all time, is such a separating reading. -/
theorem epoch0_reading_frozen_fails :
    ¬ TransformsViably web (fun t => 1 ≤ web.level t .cSub) cap0 0 :=
  rigidLockIn_fails_all_separating_caps cap0 (fun h => Cap0.noConfusion h)
    (fun h => Cap0.noConfusion h) (fun h => Cap0.noConfusion h)

/-- The frozen notion passes only with a reading fixed in advance that already identifies the
legacy form with its later replacement (`cap1`). -/
theorem coarsened_reading_passes :
    TransformsViably web (fun t => 1 ≤ web.level t .cSub) cap1 0 := by
  refine ⟨fun _ _ => Nat.le_refl 1, ?_, fun t _ => micro_turnover t⟩
  intro s t _ hst k hm
  obtain ⟨f, hcap, hadm⟩ := hm
  cases t with
  | zero =>
    cases s with
    | zero => exact ⟨f, hcap, hadm⟩
    | succ s' => exact absurd hst (Nat.not_succ_le_zero s')
  | succ t' =>
    cases k with
    | kSub => exact ⟨.fSub, rfl, admits_sub (t' + 1)⟩
    | kMod => exact admits_mod_some t'
    | kEmergent => exact ⟨.fEmerg, rfl, admits_emerg t'⟩

end RigidLockInWitness

/-! ### Horn 2: unanchored revision of the substrate condition -/

section HornTwo

variable {F C K₀ : Type}

/-- The run is in order before `T_dead`: original condition, kept capabilities, turnover. -/
def GoodUntil (W : Web F C) (origSafe : Nat → Prop) (cap₀ : F → K₀) (T T_dead : Nat) : Prop :=
  (∀ t, T ≤ t → t < T_dead → origSafe t) ∧
    (∀ s t, T ≤ s → s ≤ t → t < T_dead → ∀ k : K₀,
      W.MacroAdmits cap₀ (W.level s) s k → W.MacroAdmits cap₀ (W.level t) t k) ∧
    (∀ t, T ≤ t → t < T_dead →
      ∃ f, W.Admits (W.level t) t f ∧ ¬ W.Admits (W.level (t + 1)) (t + 1) f)

/-- From `T_dead` on, zero-need formations still realize every capability and still turn over. -/
def ZeroLevelTurnover (W : Web F C) (cap₀ : F → K₀) (T T_dead : Nat) : Prop :=
  (∀ s t, T ≤ s → s ≤ t → T_dead ≤ t → ∀ k : K₀,
    W.MacroAdmits cap₀ (W.level s) s k → W.MacroAdmits cap₀ (W.level t) t k) ∧
  (∀ t, T ≤ t → T_dead ≤ t →
    ∃ f, W.Admits (W.level t) t f ∧ ¬ W.Admits (W.level (t + 1)) (t + 1) f)

/-- The epoch switches once, at `T_dead`. -/
def collapseEpoch (T_dead t : Nat) : Bool := Nat.ble T_dead t

/-- The revised condition: original before the switch, nothing after it. -/
def revisedSafe (origSafe : Nat → Prop) : Bool → Nat → Prop
  | false, t => origSafe t
  | true, _ => True

/-- **Horn 2.** Keeping carriers, readings and replacements fixed and revising only the substrate
condition at `T_dead`, every run with `GoodUntil` and `ZeroLevelTurnover` passes
`TransformsAcrossEpochs`, whatever happens to its levels from `T_dead` on. -/
theorem unanchored_selfRevision_certifies_any_collapse (W : Web F C) (origSafe : Nat → Prop)
    (cap₀ : F → K₀) (T T_dead : Nat)
    (hGood : GoodUntil W origSafe cap₀ T T_dead) (hZero : ZeroLevelTurnover W cap₀ T T_dead) :
    TransformsAcrossEpochs W (collapseEpoch T_dead) (revisedSafe origSafe) (fun _ => K₀)
      (fun _ => cap₀) (fun _ _ a b => a = b) T := by
  refine ⟨fun s hs => ?_, fun s t hs hst k hm => ?_, fun t ht => ?_⟩
  · cases hle : collapseEpoch T_dead s with
    | true => exact trivial
    | false =>
      cases Nat.lt_or_ge s T_dead with
      | inl hlt => exact hGood.1 s hs hlt
      | inr hge =>
        have htrue : collapseEpoch T_dead s = true := Nat.ble_eq_true_of_le hge
        exact absurd (hle.symm.trans htrue) (fun h => Bool.noConfusion h)
  · cases Nat.lt_or_ge t T_dead with
    | inl hlt => exact ⟨k, rfl, hGood.2.1 s t hs hst hlt k hm⟩
    | inr hge => exact ⟨k, rfl, hZero.1 s t hs hst hge k hm⟩
  · cases Nat.lt_or_ge t T_dead with
    | inl hlt => exact hGood.2.2 t ht hlt
    | inr hge => exact hZero.2 t ht hge

/-- The revised condition is not anchored to the original one wherever the original fails. -/
theorem revisedSafe_not_anchored {origSafe : Nat → Prop} {t : Nat} (broken : ¬ origSafe t) :
    ¬ SafeAnchored (revisedSafe origSafe) origSafe :=
  fun anchor => broken (anchor true t trivial)

end HornTwo

/-! One collapsing run, accepted by the revised condition and rejected by every anchored one. -/

namespace Horn2WebWitness

inductive Cond where | cSub | cTurn
inductive Form where | fWork | fStubA | fStubB
inductive Cap where | kSub

def cap : Form → Cap := fun _ => .kSub

def level (t : Nat) : Cond → Nat
  | .cSub => match t with | 0 => 1 | _ + 1 => 0
  | .cTurn => 0

def reqCond (t : Nat) : Form → Cond → Prop
  | .fWork, c => match c with | .cSub => True | .cTurn => False
  | .fStubA, c => match c with | .cSub => False | .cTurn => altBool t = true
  | .fStubB, c => match c with | .cSub => False | .cTurn => altBool t = false

def web : Web Form Cond where
  level := level
  active _ _ := True
  requires := reqCond
  need _ _ _ := 1
  draws := reqCond

def origSafe (t : Nat) : Prop := 1 ≤ web.level t .cSub

theorem collapses (t : Nat) (c : Cond) (ht : 1 ≤ t) : web.level t c = 0 := by
  cases t with
  | zero => exact absurd ht (Nat.not_succ_le_zero 0)
  | succ _ => cases c <;> rfl

theorem admits_work : web.Admits (web.level 0) 0 .fWork := by
  intro c hreq
  cases c with
  | cSub => exact Nat.le_refl 1
  | cTurn => exact False.elim hreq

theorem not_admits_work : ¬ web.Admits (web.level 1) 1 .fWork :=
  fun h => Nat.not_succ_le_zero 0 (h .cSub trivial)

theorem admits_stubA {t : Nat} (hf : altBool t = false) : web.Admits (web.level t) t .fStubA := by
  intro c hreq
  cases c with
  | cSub => exact False.elim hreq
  | cTurn => exact absurd (hf.symm.trans hreq) (fun h => Bool.noConfusion h)

theorem not_admits_stubA {t : Nat} (ht : altBool t = true) :
    ¬ web.Admits (web.level t) t .fStubA :=
  fun h => Nat.not_succ_le_zero 0 (h .cTurn ht)

theorem admits_stubB {t : Nat} (ht : altBool t = true) : web.Admits (web.level t) t .fStubB := by
  intro c hreq
  cases c with
  | cSub => exact False.elim hreq
  | cTurn => exact absurd (ht.symm.trans hreq) (fun h => Bool.noConfusion h)

theorem not_admits_stubB {t : Nat} (hf : altBool t = false) :
    ¬ web.Admits (web.level t) t .fStubB :=
  fun h => Nat.not_succ_le_zero 0 (h .cTurn hf)

theorem turnover (t : Nat) :
    ∃ f, web.Admits (web.level t) t f ∧ ¬ web.Admits (web.level (t + 1)) (t + 1) f := by
  cases t with
  | zero => exact ⟨.fWork, admits_work, not_admits_work⟩
  | succ t' =>
    cases h : altBool (t' + 1) with
    | false => exact ⟨.fStubA, admits_stubA h, not_admits_stubA (altBool_succ_of_false h)⟩
    | true => exact ⟨.fStubB, admits_stubB h, not_admits_stubB (altBool_succ_of_true h)⟩

theorem stub_realizes (t : Nat) : web.MacroAdmits cap (web.level t) t .kSub := by
  cases h : altBool t with
  | false => exact ⟨.fStubA, rfl, admits_stubA h⟩
  | true => exact ⟨.fStubB, rfl, admits_stubB h⟩

theorem goodUntil : GoodUntil web origSafe cap 0 1 :=
  ⟨fun t _ hlt => by
     cases t with
     | zero => exact Nat.le_refl 1
     | succ t' => exact absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le t'))),
   fun _ t _ _ _ k _ => by cases k; exact stub_realizes t,
   fun t _ _ => turnover t⟩

theorem zeroLevelTurnover : ZeroLevelTurnover web cap 0 1 :=
  ⟨fun _ t _ _ _ k _ => by cases k; exact stub_realizes t, fun t _ _ => turnover t⟩

/-- The revised reading accepts the collapsing run. -/
theorem unanchored_passes :
    TransformsAcrossEpochs web (collapseEpoch 1) (revisedSafe origSafe) (fun _ => Cap)
      (fun _ => cap) (fun _ _ a b => a = b) 0 :=
  unanchored_selfRevision_certifies_any_collapse web origSafe cap 0 1 goodUntil zeroLevelTurnover

/-- Every anchored reading rejects it, with any epochs, carriers and replacements. -/
theorem anchored_rejects {Epoch : Type} {epoch : Nat → Epoch} {Safe : Epoch → Nat → Prop}
    {CapE : Epoch → Type} {capE : (e : Epoch) → Form → CapE e}
    {Preserves : (e₁ e₂ : Epoch) → CapE e₁ → CapE e₂ → Prop}
    (anchor : SafeAnchored Safe origSafe) :
    ¬ TransformsAcrossEpochs web epoch Safe CapE capE Preserves 0 :=
  anchored_rejects_unsafe anchor (Nat.zero_le 1)
    (fun h => Nat.not_succ_le_zero 0 (Nat.le_trans h (Nat.le_of_eq (collapses 1 .cSub (Nat.le_refl 1)))))

end Horn2WebWitness

end Becoming.OpenEndedComposition
