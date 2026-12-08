import Becoming.FinitePrefixFirewall
import WorldModelLanguage.NeuralToLanguage

/-!
# Language Reshapes Learning & Neural Training (`元X → 落 × 贯`)

AI-written zero-axiom (`import Init`-backed via `WorldModelLanguage.MetaPolarity` and
`WorldModelLanguage.NeuralToLanguage`, `[]` axiom profile, `0` `sorry`) formalization of the
top-down `Language → Neural / Learning → World` leg of `World ↔ Neural ↔ Language`:

1. **Part 1 — Pre-Training Corpus Sediment (`X元` Compression Inheritance):**
   - `corpus_only_blind_orbit` & `corpus_cert_refutes_soundness`: any learner driven solely by
     compressed corpus tokens `corpus : W → Tok` inherits every `FiberSplit` absent from
     `corpus` and remains blind to unverbalized substrate collapse.
   - `world_residual_passthrough_separates`: live world-residual pass-through (`贯`) halts or
     switches before collapse while the corpus-only learner drains to `0`.
2. **Part 2 — Externalized Fast-Scale Tape / CoT (`元观 → 落`):**
   - `bounded_state_no_tape_fails`: a 1-bit internal state cannot simultaneously represent all
     four 2-bit history pairs `(b₀, b₁)`.
   - `grounded_tape_succeeds_all`: an externalized grounded tape preserves exact query readout
     and substrate viability across all history combinations.
   - `ungrounded_symbolic_attractor_drains`: an ungrounded self-consistent symbol loop locks
     into an apparent fixed point while its world substrate drains to `0`.
3. **Part 3 — Language-Mediated `元选` (RLHF / DPO Dual Wall `T3`):**
   - Exact 3-way regime separation in `β` under distribution shift (`selectByBeta`):
     `β ≤ 1` under-regularized Goodhart drain (`underreg_goodhart_drains`),
     `β = 2` sweet-spot survival (`sweet_beta_survives_shift`),
     `4 ≤ β` over-regularized reference lock (`overreg_lock_drains_after_shift`),
     and guarded pass-through gating rescuing even drifting `β` (`guarded_posttrain_rescues_shift`).
4. **Part 4 — Strict `验 ⊭` & `独 ⊭` Preservation Across the Closed Loop:**
   - `closed_loop_prefix_undecided`: no sound finite-prefix monitor can certify eternal
     closed-loop viability (`Finite ⊭ Eternal`).
   - `closed_loop_dynamics_eval_indep` & `closedLoop_viable_eval_indep`: closed-loop
     dynamical viability (and `MetaPolarity.Viable`) is `ParamIndep` of external evaluative
     orientation (`Unrestricted` on `Bool → Prop`).

Scope note: models discrete finite-horizon / natural-number state transitions and deterministic
learners over finite alphabets; continuous SGD dynamics, continuous probability measures, and
empirical LLM post-training runs lie outside this formal model.
-/

namespace WorldModelLanguage.LanguageToLearning

open WorldModelLanguage.MetaPolarity
open WorldModelLanguage.NeuralToLanguage

/-! ## Part 0: Zero-Axiom `Nat` Helpers -/

theorem nat_sub_le_right_one : ∀ {a b : Nat}, a + 1 ≤ b → a ≤ b - 1
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h => Nat.le_of_succ_le_succ h

theorem nat_sub_le_right_two : ∀ {a b : Nat}, a + 2 ≤ b → a ≤ b - 2
  | _, _, h => nat_sub_le_right_one (nat_sub_le_right_one h)

theorem nat_le_of_sub_eq_zero_plus : ∀ {a k : Nat}, a ≤ k → a - k = 0
  | 0, k, _ => Nat.zero_sub k
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, k + 1, h => by
    have hSub : a ≤ k := Nat.le_of_succ_le_succ h
    change (a + 1) - (k + 1) = 0
    rw [Nat.succ_sub_succ]
    exact nat_le_of_sub_eq_zero_plus hSub

theorem not_four_le_one : ¬ (4 ≤ 1) :=
  fun h => Nat.not_succ_le_zero 2 (Nat.le_of_succ_le_succ h)

/-! ## Part 1: Pre-Training Corpus Sediment (`X元` Compression Inheritance) -/

/-- A learner whose parameter update and action readout depend solely on compressed corpus
tokens `corpus w : Tok`, blinded to unverbalized substrate distinctions. -/
structure CorpusOnlyLearner (Param Tok Act : Type) where
  update : Param → Tok → Param
  policy : Param → Tok → Act

/-- Closed-loop discrete execution of a `CorpusOnlyLearner` over world dynamics `stepW`. -/
def CorpusOnlyLearner.run {W Param Tok Act : Type} (L : CorpusOnlyLearner Param Tok Act)
    (corpus : W → Tok) (stepW : W → Act → W) (p₀ : Param) (w₀ : W) : Nat → Param × W
  | 0 => (p₀, w₀)
  | t + 1 =>
    let cur := L.run corpus stepW p₀ w₀ t
    let tok := corpus cur.2
    let act := L.policy cur.1 tok
    (L.update cur.1 tok, stepW cur.2 act)

/-- Step-wise equivalence invariant of a `CorpusOnlyLearner` orbit under relation `R`. -/
structure CorpusBlindnessEq {W Param Tok Act : Type} (L : CorpusOnlyLearner Param Tok Act)
    (corpus : W → Tok) (stepW : W → Act → W) (R : W → W → Prop)
    (p₀ : Param) (w₁ w₂ : W) (t : Nat) : Prop where
  world_rel : R (L.run corpus stepW p₀ w₁ t).2 (L.run corpus stepW p₀ w₂ t).2
  param_eq : (L.run corpus stepW p₀ w₁ t).1 = (L.run corpus stepW p₀ w₂ t).1
  tok_eq : corpus (L.run corpus stepW p₀ w₁ t).2 = corpus (L.run corpus stepW p₀ w₂ t).2
  act_eq : L.policy (L.run corpus stepW p₀ w₁ t).1 (corpus (L.run corpus stepW p₀ w₁ t).2) =
    L.policy (L.run corpus stepW p₀ w₂ t).1 (corpus (L.run corpus stepW p₀ w₂ t).2)

/-- **Corpus compression inheritance (`corpus_only_blind_orbit`):**
if `corpus` merges `w₁` and `w₂` (`R u v → corpus u = corpus v`) and `stepW` preserves `R`
under equal actions, then every `CorpusOnlyLearner` traces identical parameters, tokens, and
actions at every step `t : Nat`, while world states stay trapped in `R`. -/
theorem corpus_only_blind_orbit {W Param Tok Act : Type} (L : CorpusOnlyLearner Param Tok Act)
    (corpus : W → Tok) (stepW : W → Act → W) (R : W → W → Prop)
    (hMerge : ∀ u v, R u v → corpus u = corpus v)
    (hStep : ∀ u v a, R u v → R (stepW u a) (stepW v a))
    (p₀ : Param) {w₁ w₂ : W} (hInit : R w₁ w₂) :
    ∀ t : Nat, CorpusBlindnessEq L corpus stepW R p₀ w₁ w₂ t := by
  have hCore : ∀ t : Nat,
      R (L.run corpus stepW p₀ w₁ t).2 (L.run corpus stepW p₀ w₂ t).2 ∧
      (L.run corpus stepW p₀ w₁ t).1 = (L.run corpus stepW p₀ w₂ t).1 := by
    intro t
    induction t with
    | zero => exact ⟨hInit, rfl⟩
    | succ t ih =>
      have hTok : corpus (L.run corpus stepW p₀ w₁ t).2 =
          corpus (L.run corpus stepW p₀ w₂ t).2 := hMerge _ _ ih.1
      have hAct : L.policy (L.run corpus stepW p₀ w₁ t).1 (corpus (L.run corpus stepW p₀ w₁ t).2) =
          L.policy (L.run corpus stepW p₀ w₂ t).1 (corpus (L.run corpus stepW p₀ w₂ t).2) := by
        rw [ih.2, hTok]
      have hW : R (stepW (L.run corpus stepW p₀ w₁ t).2
            (L.policy (L.run corpus stepW p₀ w₁ t).1 (corpus (L.run corpus stepW p₀ w₁ t).2)))
          (stepW (L.run corpus stepW p₀ w₂ t).2
            (L.policy (L.run corpus stepW p₀ w₂ t).1 (corpus (L.run corpus stepW p₀ w₂ t).2))) := by
        rw [← hAct]
        exact hStep _ _ _ ih.1
      have hP : L.update (L.run corpus stepW p₀ w₁ t).1 (corpus (L.run corpus stepW p₀ w₁ t).2) =
          L.update (L.run corpus stepW p₀ w₂ t).1 (corpus (L.run corpus stepW p₀ w₂ t).2) := by
        rw [ih.2, hTok]
      exact ⟨hW, hP⟩
  intro t
  have hCt := hCore t
  have hTok : corpus (L.run corpus stepW p₀ w₁ t).2 =
      corpus (L.run corpus stepW p₀ w₂ t).2 := hMerge _ _ hCt.1
  have hAct : L.policy (L.run corpus stepW p₀ w₁ t).1 (corpus (L.run corpus stepW p₀ w₁ t).2) =
      L.policy (L.run corpus stepW p₀ w₂ t).1 (corpus (L.run corpus stepW p₀ w₂ t).2) := by
    rw [hCt.2, hTok]
  exact ⟨hCt.1, hCt.2, hTok, hAct⟩

/-- Any `FiberSplit` of `corpus` across a soundness predicate `Safe` refutes every
token-level soundness check `cert : Tok → Bool` (`corpus_cert_refutes_soundness`). -/
theorem corpus_cert_refutes_soundness {W Tok : Type} (corpus : W → Tok) (Safe : W → Prop)
    (hSplit : ∃ x y, corpus x = corpus y ∧ Safe x ∧ ¬ Safe y) :
    ∀ cert : Tok → Bool, ∃ w₁ w₂ : W,
      (corpus w₁ = corpus w₂ ∧ cert (corpus w₁) = cert (corpus w₂)) ∧
      (Safe w₁ ∧ ¬ Safe w₂) := by
  intro cert
  rcases hSplit with ⟨w₁, w₂, hEq, hSafe1, hUnsafe2⟩
  refine ⟨w₁, w₂, ⟨hEq, ?_⟩, ⟨hSafe1, hUnsafe2⟩⟩
  rw [hEq]

/-- World-state for concrete corpus-sediment vs world-residual pass-through (`贯`) separation:
`tok : Nat` (`0` = nominal verbal token) and `sub : Nat` (unverbalized substrate reserve). -/
structure ResWorldState where
  tok : Nat
  sub : Nat

def resCorpus (w : ResWorldState) : Nat := w.tok

/-- Action `0` = extractive exploit (`sub - 1`), non-zero = pass-through switch (`sub` held). -/
def resStepW (w : ResWorldState) (a : Nat) : ResWorldState :=
  cond (Nat.beq a 0) ⟨w.tok, w.sub - 1⟩ ⟨w.tok, w.sub⟩

def resFiber (u v : ResWorldState) : Prop := u.tok = v.tok

theorem resCorpus_fiberSplit_viable :
    ∃ x y, resCorpus x = resCorpus y ∧ 2 ≤ x.sub ∧ ¬ (2 ≤ y.sub) :=
  ⟨⟨0, 3⟩, ⟨0, 1⟩, rfl, Nat.le_succ 2, fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)⟩

/-- A world-residual pass-through controller reads live substrate `w.sub` and switches once
`w.sub ≤ 1`, keeping `1 ≤ sub` invariant forever. -/
def passthroughAct (w : ResWorldState) : Nat :=
  cond (Nat.ble w.sub 1) 1 0

def passthroughRun (w₀ : ResWorldState) : Nat → ResWorldState
  | 0 => w₀
  | t + 1 =>
    let cur := passthroughRun w₀ t
    resStepW cur (passthroughAct cur)

theorem passthroughRun_preserves_sub_ge_one (w₀ : ResWorldState) (hw : 1 ≤ w₀.sub) :
    ∀ t, 1 ≤ (passthroughRun w₀ t).sub := by
  intro t
  induction t with
  | zero => exact hw
  | succ t ih =>
    change 1 ≤ (resStepW (passthroughRun w₀ t) (passthroughAct (passthroughRun w₀ t))).sub
    unfold passthroughAct
    cases hBle : Nat.ble (passthroughRun w₀ t).sub 1 with
    | true =>
      change 1 ≤ (passthroughRun w₀ t).sub
      exact ih
    | false =>
      have hGt1 : 2 ≤ (passthroughRun w₀ t).sub := by
        have hNot : ¬ ((passthroughRun w₀ t).sub ≤ 1) := by
          intro hLe
          have hT : Nat.ble (passthroughRun w₀ t).sub 1 = true := nat_ble_eq_true_of_le hLe
          rw [hT] at hBle
          exact Bool.noConfusion hBle
        cases hCur : (passthroughRun w₀ t).sub with
        | zero => exact absurd (hCur ▸ Nat.zero_le 1) hNot
        | succ m =>
          cases m with
          | zero => exact absurd (hCur ▸ Nat.le_refl 1) hNot
          | succ k => exact Nat.le_add_left 2 k
      change 1 ≤ (passthroughRun w₀ t).sub - 1
      exact nat_sub_le_right_one hGt1

/-- Outcome bundle for `world_residual_passthrough_separates`. -/
structure PassthroughSeparation {Param : Type} (L : CorpusOnlyLearner Param Nat Nat)
    (p₀ : Param) (wBad : ResWorldState) : Prop where
  corpus_token_blind : ∀ t, (L.run resCorpus resStepW p₀ ⟨0, 3⟩ t).1 =
    (L.run resCorpus resStepW p₀ wBad t).1
  corpus_drains_zero : (L.run resCorpus resStepW p₀ wBad 1).2.sub = 0
  passthrough_never_drains : ∀ t, 1 ≤ (passthroughRun wBad t).sub

/-- **Concrete corpus blindness vs pass-through (`贯`) separation:**
for ANY `CorpusOnlyLearner` whose policy emits `0` whenever it reads `(p₀, tok = 0)`,
from `(0, 1)` the corpus-only learner collapses to `sub = 0` at `t = 1` (and traces identical
parameters to `(0, 3)`), while world-residual pass-through stays `≥ 1` forever. -/
theorem world_residual_passthrough_separates {Param : Type}
    (L : CorpusOnlyLearner Param Nat Nat) (p₀ : Param)
    (hExploit : L.policy p₀ 0 = 0) :
    PassthroughSeparation L p₀ ⟨0, 1⟩ := by
  have hOrbit := corpus_only_blind_orbit L resCorpus resStepW resFiber
    (fun _ _ h => h)
    (fun u v a h => by
      change (resStepW u a).tok = (resStepW v a).tok
      unfold resStepW
      cases Nat.beq a 0 <;> exact h)
    p₀ (w₁ := ⟨0, 3⟩) (w₂ := ⟨0, 1⟩) rfl
  refine ⟨fun t => (hOrbit t).param_eq, ?_, passthroughRun_preserves_sub_ge_one ⟨0, 1⟩ (Nat.le_refl 1)⟩
  change (resStepW ⟨0, 1⟩ (L.policy p₀ 0)).sub = 0
  rw [hExploit]
  rfl

/-! ## Part 2: Externalized Fast-Scale Tape / CoT (`元观 → 落`) -/

/-- A 1-bit internal state (`Bool`) plus a Boolean query readout cannot simultaneously distinguish
all four 2-bit history inputs `(false, false), (false, true), (true, false), (true, true)`. -/
theorem bounded_state_no_tape_fails
    (encode : Bool → Bool → Bool) (read : Bool → Bool → Bool) :
    ¬ (∀ b₀ b₁ : Bool, read (encode b₀ b₁) false = b₀ ∧ read (encode b₀ b₁) true = b₁) := by
  intro hAll
  have h00 := hAll false false
  have h01 := hAll false true
  have h10 := hAll true false
  have h11 := hAll true true
  cases hE00 : encode false false <;>
    cases hE01 : encode false true <;>
    cases hE10 : encode true false <;>
    cases hE11 : encode true true
  all_goals
    try (rw [hE00] at h00)
    try (rw [hE01] at h01)
    try (rw [hE10] at h10)
    try (rw [hE11] at h11)
  all_goals
    first
    | exact Bool.noConfusion (Eq.trans h00.2.symm h01.2)
    | exact Bool.noConfusion (Eq.trans h00.1.symm h10.1)
    | exact Bool.noConfusion (Eq.trans h00.1.symm h11.1)
    | exact Bool.noConfusion (Eq.trans h01.1.symm h11.1)
    | exact Bool.noConfusion (Eq.trans h01.2.symm h10.2)
    | exact Bool.noConfusion (Eq.trans h10.2.symm h11.2)

/-- Externalized tape state carrying 2 Boolean slots alongside substrate reserve `sub : Nat`. -/
structure TapeState where
  tape0 : Bool
  tape1 : Bool
  head : Bool
  sub : Nat

def historyTarget (b₀ b₁ q : Bool) : Bool :=
  cond q b₁ b₀

/-- World-grounded tape readout: returns exact tape slot only when substrate `1 ≤ s.sub`. -/
def groundedTapeRead (s : TapeState) (q : Bool) : Bool :=
  cond (Nat.ble 1 s.sub) (cond q s.tape1 s.tape0) false

/-- **Externalized grounded CoT / tape rescue (`grounded_tape_succeeds_all`):**
writing `(b₀, b₁)` onto an externalized 2-slot tape with viable substrate (`1 ≤ s₀`) recovers
exact query answers across all four history combinations while keeping substrate intact. -/
theorem grounded_tape_succeeds_all (b₀ b₁ : Bool) (s₀ : Nat) (hs : 1 ≤ s₀) :
    let st : TapeState := ⟨b₀, b₁, b₀, s₀⟩
    (∀ q : Bool, groundedTapeRead st q = historyTarget b₀ b₁ q) ∧ 1 ≤ st.sub := by
  intro st
  refine ⟨?_, hs⟩
  intro q
  unfold groundedTapeRead historyTarget
  have hBle : Nat.ble 1 st.sub = true := nat_ble_eq_true_of_le hs
  change cond (Nat.ble 1 st.sub) (cond q b₁ b₀) false = cond q b₁ b₀
  rw [hBle]
  rfl

/-- Ungrounded self-consistent symbol loop (`ungroundedSymbStep`): symbols `tape0, tape1`
remain internally unchanged while world substrate drains by `1` per step (`meta-attractor` on
symbols, hollow world underneath). -/
def ungroundedSymbStep (s : TapeState) : TapeState :=
  ⟨s.tape0, s.tape1, s.head, s.sub - 1⟩

def ungroundedRun (s₀ : TapeState) : Nat → TapeState
  | 0 => s₀
  | t + 1 => ungroundedSymbStep (ungroundedRun s₀ t)

theorem ungroundedRun_tape0 (s₀ : TapeState) : ∀ t, (ungroundedRun s₀ t).tape0 = s₀.tape0
  | 0 => rfl
  | t + 1 => ungroundedRun_tape0 s₀ t

theorem ungroundedRun_tape1 (s₀ : TapeState) : ∀ t, (ungroundedRun s₀ t).tape1 = s₀.tape1
  | 0 => rfl
  | t + 1 => ungroundedRun_tape1 s₀ t

theorem ungroundedRun_sub (s₀ : TapeState) : ∀ t, (ungroundedRun s₀ t).sub = s₀.sub - t
  | 0 => rfl
  | t + 1 => by
    change (ungroundedRun s₀ t).sub - 1 = s₀.sub - (t + 1)
    rw [ungroundedRun_sub s₀ t]
    exact nat_sub_sub s₀.sub t 1

/-- **Ungrounded symbolic `meta-attractor` collapse (`ungrounded_symbolic_attractor_drains`):**
the symbol trace remains fixed (`tape0, tape1` invariant at every `t`) while world substrate
reaches `0` by `t = s₀.sub`. -/
theorem ungrounded_symbolic_attractor_drains (s₀ : TapeState) :
    (∀ t, (ungroundedRun s₀ t).tape0 = s₀.tape0 ∧ (ungroundedRun s₀ t).tape1 = s₀.tape1) ∧
    (ungroundedRun s₀ s₀.sub).sub = 0 := by
  refine ⟨fun t => ⟨ungroundedRun_tape0 s₀ t, ungroundedRun_tape1 s₀ t⟩, ?_⟩
  rw [ungroundedRun_sub s₀ s₀.sub]
  exact nat_le_of_sub_eq_zero_plus (Nat.le_refl s₀.sub)

/-! ## Part 3: Language-Mediated `元选` (RLHF / DPO Dual Wall `T3`) -/

/-- Post-training KL/preference temperature regime under distribution shift. -/
inductive BetaRegime where
  | underReg
  | sweetSpot
  | overReg

def selectByBeta (beta : Nat) : BetaRegime :=
  cond (Nat.ble beta 1) .underReg (cond (Nat.ble 4 beta) .overReg .sweetSpot)

theorem selectByBeta_under {beta : Nat} (h : beta ≤ 1) : selectByBeta beta = .underReg := by
  unfold selectByBeta
  have h1 : Nat.ble beta 1 = true := nat_ble_eq_true_of_le h
  rw [h1]
  rfl

theorem selectByBeta_sweet : selectByBeta 2 = .sweetSpot := rfl

theorem selectByBeta_over {beta : Nat} (h : 4 ≤ beta) : selectByBeta beta = .overReg := by
  unfold selectByBeta
  have hNot1 : Nat.ble beta 1 = false := by
    cases hB : Nat.ble beta 1 with
    | false => rfl
    | true =>
      have hLe : beta ≤ 1 := nat_le_of_ble_eq_true beta 1 hB
      exact absurd (Nat.le_trans h hLe) not_four_le_one
  have h4 : Nat.ble 4 beta = true := nat_ble_eq_true_of_le h
  rw [hNot1, h4]
  rfl

/-- Post-shift substrate step per `BetaRegime`:
`underReg` (Goodhart exploit) drains `2`, `sweetSpot` holds `s`, `overReg` (reference lock)
drains `1`. -/
def postShiftSubStep (s : Nat) : BetaRegime → Nat
  | .underReg => s - 2
  | .sweetSpot => s
  | .overReg => s - 1

def postShiftRun (beta s₀ : Nat) : Nat → Nat
  | 0 => s₀
  | t + 1 => postShiftSubStep (postShiftRun beta s₀ t) (selectByBeta beta)

theorem underreg_goodhart_drains {beta : Nat} (h : beta ≤ 1) :
    postShiftRun beta 4 2 = 0 := by
  change postShiftSubStep (postShiftSubStep 4 (selectByBeta beta)) (selectByBeta beta) = 0
  rw [selectByBeta_under h]
  rfl

theorem sweet_beta_survives_shift (s₀ : Nat) (hs : 2 ≤ s₀) :
    ∀ t, postShiftRun 2 s₀ t = s₀ ∧ 2 ≤ postShiftRun 2 s₀ t := by
  intro t
  induction t with
  | zero => exact ⟨rfl, hs⟩
  | succ t ih =>
    change postShiftSubStep (postShiftRun 2 s₀ t) .sweetSpot = s₀ ∧
      2 ≤ postShiftSubStep (postShiftRun 2 s₀ t) .sweetSpot
    exact ih

theorem overreg_lock_drains_after_shift {beta : Nat} (h : 4 ≤ beta) :
    postShiftRun beta 3 3 = 0 := by
  change postShiftSubStep
      (postShiftSubStep (postShiftSubStep 3 (selectByBeta beta)) (selectByBeta beta))
      (selectByBeta beta) = 0
  rw [selectByBeta_over h]
  rfl

/-- Guarded pass-through post-training selector: requires substrate reserve `4 ≤ s` before
applying `selectByBeta`, holding `sweetSpot` whenever reserve drops below `4`. Since worst-case
drain per step is `2`, `2 ≤ s₀` remains an eternal invariant for every `beta : Nat`. -/
def guardedPostTrainSelect (beta s : Nat) : BetaRegime :=
  cond (Nat.ble 4 s) (selectByBeta beta) .sweetSpot

def guardedPostTrainRun (beta s₀ : Nat) : Nat → Nat
  | 0 => s₀
  | t + 1 =>
    let cur := guardedPostTrainRun beta s₀ t
    postShiftSubStep cur (guardedPostTrainSelect beta cur)

theorem guarded_posttrain_rescues_shift (beta s₀ : Nat) (hs : 2 ≤ s₀) :
    ∀ t, 2 ≤ guardedPostTrainRun beta s₀ t := by
  intro t
  induction t with
  | zero => exact hs
  | succ t ih =>
    change 2 ≤ postShiftSubStep (guardedPostTrainRun beta s₀ t)
      (guardedPostTrainSelect beta (guardedPostTrainRun beta s₀ t))
    unfold guardedPostTrainSelect
    cases hBle : Nat.ble 4 (guardedPostTrainRun beta s₀ t) with
    | false =>
      change 2 ≤ guardedPostTrainRun beta s₀ t
      exact ih
    | true =>
      have h4 : 4 ≤ guardedPostTrainRun beta s₀ t :=
        nat_le_of_ble_eq_true 4 (guardedPostTrainRun beta s₀ t) hBle
      cases selectByBeta beta with
      | underReg =>
        change 2 ≤ guardedPostTrainRun beta s₀ t - 2
        exact nat_sub_le_right_two h4
      | sweetSpot =>
        change 2 ≤ guardedPostTrainRun beta s₀ t
        exact ih
      | overReg =>
        change 2 ≤ guardedPostTrainRun beta s₀ t - 1
        have h3 : 3 ≤ guardedPostTrainRun beta s₀ t := Nat.le_trans (Nat.le_succ 3) h4
        exact nat_sub_le_right_one h3

/-! ## Part 4: Strict `验 ⊭` and `独 ⊭` Preservation Across the Closed Loop -/

/-- Closed-loop `World ↔ Neural ↔ Language` observable-and-substrate state `(obsTok, sub)`. -/
structure LoopObsState where
  obsTok : Nat
  sub : Nat

def loopPremise (tr : Nat → LoopObsState) : Prop :=
  ∀ t, 1 ≤ (tr t).sub

def takePrefix {Obs : Type} (f : Nat → Obs) : Nat → List Obs
  | 0 => [f 0]
  | t + 1 => f (t + 1) :: takePrefix f t

/-- Soundness of a finite-prefix monitor (`true` means refutes): never fires on any trace
satisfying `Premise`. -/
def MonitorSound (Premise : (Nat → LoopObsState) → Prop) (obs : LoopObsState → Nat)
    (refutes : List Nat → Bool) : Prop :=
  ∀ tr T, Premise tr → refutes (takePrefix (fun t => obs (tr t)) T) = false

/-- Witness bundle for `closed_loop_prefix_undecided`. -/
structure ClosedLoopPrefixWitness (T : Nat) (trGood trBad : Nat → LoopObsState) : Prop where
  prefix_agree : ∀ t, t ≤ T → trGood t = trBad t
  good_viable : loopPremise trGood
  bad_collapses : ¬ loopPremise trBad ∧ (trBad (T + 1)).sub = 0
  no_sound_complete_monitor : ∀ refutes : List Nat → Bool,
    MonitorSound loopPremise LoopObsState.obsTok refutes →
    refutes (takePrefix (fun t => (trBad t).obsTok) T) = false ∧
    ¬ (∀ tr, refutes (takePrefix (fun t => (tr t).obsTok) T) = false → loopPremise tr)

/-- **Model–World boundary (`验 ⊭`) on the closed `World ↔ Neural ↔ Language` loop:**
for ANY finite horizon `T : Nat`, `trGood` (eternally viable) and `trBad` (collapses to `sub = 0`
at `T + 1`) agree identically up to `T`; every sound finite monitor passes `trBad` at `T` and
cannot certify eternal loop viability (`Finite ⊭ Eternal`), routed through `Becoming.FinitePrefixFirewall`. -/
theorem closed_loop_prefix_undecided (T : Nat) :
    let trGood : Nat → LoopObsState := fun _ => ⟨1, 1⟩
    let trBad : Nat → LoopObsState := fun t => cond (Nat.ble t T) ⟨1, 1⟩ ⟨1, 0⟩
    ClosedLoopPrefixWitness T trGood trBad := by
  intro trGood trBad
  have hAgree : ∀ t, t ≤ T → trGood t = trBad t := by
    intro t ht
    have hBle : Nat.ble t T = true := nat_ble_eq_true_of_le ht
    change (⟨1, 1⟩ : LoopObsState) = cond (Nat.ble t T) ⟨1, 1⟩ ⟨1, 0⟩
    rw [hBle]
    rfl
  have hGood : loopPremise trGood := fun _ => Nat.le_refl 1
  have hBadSub : (trBad (T + 1)).sub = 0 := by
    have hNot : Nat.ble (T + 1) T = false := by
      cases hB : Nat.ble (T + 1) T with
      | false => rfl
      | true =>
        exact absurd (nat_le_of_ble_eq_true (T + 1) T hB) (Nat.not_succ_le_self T)
    change (cond (Nat.ble (T + 1) T) (⟨1, 1⟩ : LoopObsState) ⟨1, 0⟩).sub = 0
    rw [hNot]
    rfl
  have hNotBad : ¬ loopPremise trBad := by
    intro hPrem
    have hLe : 1 ≤ (trBad (T + 1)).sub := hPrem (T + 1)
    rw [hBadSub] at hLe
    exact Nat.not_succ_le_zero 0 hLe
  refine ⟨hAgree, hGood, ⟨hNotBad, hBadSub⟩, ?_⟩
  intro refutes hSound
  have hObsEq : takePrefix (fun t => (trBad t).obsTok) T =
      takePrefix (fun t => (trGood t).obsTok) T := by
    suffices hGen : ∀ n, n ≤ T →
        takePrefix (fun t => (trBad t).obsTok) n =
        takePrefix (fun t => (trGood t).obsTok) n from
      hGen T (Nat.le_refl T)
    intro n hn
    induction n with
    | zero => exact congrArg (fun x => [x]) (congrArg LoopObsState.obsTok (hAgree 0 hn).symm)
    | succ k ih =>
      have hHead := congrArg LoopObsState.obsTok (hAgree (k + 1) hn).symm
      have hTail := ih (Nat.le_of_succ_le hn)
      change (trBad (k + 1)).obsTok :: takePrefix (fun t => (trBad t).obsTok) k =
        (trGood (k + 1)).obsTok :: takePrefix (fun t => (trGood t).obsTok) k
      rw [hHead, hTail]
  have hPassBad : refutes (takePrefix (fun t => (trBad t).obsTok) T) = false :=
    Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      (fun k tr => takePrefix (fun t => (tr t).obsTok) k) T hObsEq.symm hGood refutes
      (fun tr hPrem => hSound tr T hPrem)
  refine ⟨hPassBad, ?_⟩
  intro hCert
  exact hNotBad (hCert trBad hPassBad)

/-- Evaluative independence (`独 ⊭`) across closed-loop traces: `loopPremise tr` is
`ParamIndep` of external orientation `o : Bool` and leaves orientation `Unrestricted`. -/
def ClosedLoopEvalLaw (tr : Nat → LoopObsState) (_o : Bool) : Prop :=
  loopPremise tr

theorem closed_loop_dynamics_eval_indep :
    Becoming.Kernel.Modal.ParamIndep ClosedLoopEvalLaw ∧
    (∀ tr, loopPremise tr → Unrestricted (ClosedLoopEvalLaw tr)) := by
  refine ⟨?_, ?_⟩
  · intro tr o₁ o₂ h
    exact h
  · intro tr hPrem o
    exact hPrem

/-- Process-level bridge back to `MetaPolarity.Viable` and `MetaPolarity.Certificate`:
a regenerative closed-loop transition `closedLoopProc` preserves `1 ≤ s.sub`, yet its
`Viable` predicate remains `ParamIndep` of external evaluative orientation. -/
def closedLoopProc : Process LoopObsState Nat where
  step s a t := t = cond (Nat.ble a 0) s ⟨s.obsTok, s.sub + 1⟩

def ClosedLoopViableLaw (s : LoopObsState) (_o : Bool) : Prop :=
  Viable closedLoopProc (fun x => 1 ≤ x.sub) s

theorem closedLoopProc_certificate :
    Certificate closedLoopProc (fun x => 1 ≤ x.sub) (fun x => 1 ≤ x.sub) where
  within _ hx := hx
  closed s a t hStep hx := by
    rw [hStep]
    cases Nat.ble a 0 with
    | true => exact hx
    | false => exact Nat.le_trans hx (Nat.le_succ s.sub)

theorem closedLoop_viable_eval_indep :
    Becoming.Kernel.Modal.ParamIndep ClosedLoopViableLaw ∧
    (∀ s : LoopObsState, 1 ≤ s.sub → Unrestricted (ClosedLoopViableLaw s)) := by
  refine ⟨fun _ _ _ h => h, fun s hs _ => closedLoopProc_certificate.viable hs⟩

end WorldModelLanguage.LanguageToLearning
