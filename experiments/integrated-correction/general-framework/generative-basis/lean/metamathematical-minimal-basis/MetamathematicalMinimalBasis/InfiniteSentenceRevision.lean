import Init
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import MetamathematicalMinimalBasis.ConstructiveOracleCalibration

/-!
# Infinite-Sentence Revision with an Undecided Value (`MetamathematicalMinimalBasis.InfiniteSentenceRevision`)

AI-written (Row `MMB3`, 7 December 2026). Pure `0`-axiom (`[]`, including zero `propext`,
zero `Classical.choice`, zero `Quot.sound`), `Init`-only extension closing `08-METHOD.md` `## Open`
(`revision-with-an-undecided-value` over infinitely many sentences).

## Main Results

1. **Three-Valued Kleene Revision over Countable Sentence Systems (`SentenceSys := Nat → Term3`):**
   - `stage3_mono_step`, `stage3_mono_le`, `stage3_below_fixed`, `stage3_decided_persists`:
     revision from `blank3` rises monotonically in information (`Le3`) at every sentence and stays
     below every fixed point without ever flipping `.t` to `.f` or back.
2. **$\omega$-Stage Limit Fixed Point & Scott Continuity (`eval3_omega_continuous`,
   `omega_limit_is_fixed`, `omega_limit_is_least_fixed`):**
   - Any $\omega$-stage limit valuation `LimitFixed sys v` is constructively Scott-continuous on
     arbitrary `Term3` expressions and is therefore a fixed point—and indeed the least fixed point—
     of `revise3 sys`.
3. **Sharp Infinite Non-Finite Settling Witness (`infChain_never_settles_finitely`,
   `infChain_omega_limit_least_fixed`):**
   - Unlike any closed `N`-sentence system (`Becoming.Undecided.settles_within`), the infinite
     one-way dependency chain `infChain` never stabilizes at any finite stage `N`, yet reaches its
     exact least fixed point `parityVal3` at stage $\omega$.
4. **Non-Least Fixed Points & Undecided-Set Separation (`exact_k_undecided_fixed_point`,
   `infLiarChain_every_fixed_leaves_infinitely_many_undecided`):**
   - `infTruthTellers` admits non-least fixed points `exactKUndecided K` leaving strictly `K`
     sentences undecided (for every `K : Nat`), while `infLiarChain` decides infinitely many odd
     sentences `.t` while forcing every fixed point to leave infinitely many even sentences `.u`
     and admitting no total Boolean fixed point.
5. **Exact Reverse-Math Calibration (`LPO`/`WLPO`) & `验 ⊭` Prefix Wall:**
   - `infinite_revision_decided_dichotomy_iff_lpo` and `every_system_has_omega_limit_valuation_implies_lpo`:
     deciding eventual decidedness—or computing a global `LimitFixed` valuation—for arbitrary
     `SentenceSys` requires Bishop's `LPO`.
   - `infinite_revision_undecided_dichotomy_iff_wlpo`: deciding permanent undecidedness vs.
     non-permanent undecidedness is constructively equivalent to `WLPO`.
   - `infinite_revision_finite_prefix_wall`: for every finite observation window `H`, two infinite
     sentence systems can match identically across every stage `n ≤ H` and sentence `s ≤ H` while splitting
     eventual decidedness, refuting every prefix-closed monitor (`Becoming.FinitePrefixFirewall`).

## Scope & Limitations (Rule 2)

Not proved inside pure `Init`: global existence of `LimitFixed sys v` for arbitrary computable
`sys` without `LPO` (proved equivalent to needing non-constructive omniscience in
`every_system_has_omega_limit_valuation_implies_lpo`), transfinite ordinals beyond $\omega$, or
empirical correspondence between formal three-valued revision and actual human/AI belief systems.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace MetamathematicalMinimalBasis
namespace InfiniteSentenceRevision

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open ConstructiveOracleCalibration

/-! ## 1. Three-Valued Logic, Terms, and Countable Sentence Revision (`0` Axioms) -/

/-- Kleene three-valued truth values: undecided (`u`), false (`f`), true (`t`). -/
inductive Val3 : Type where
  | u : Val3
  | f : Val3
  | t : Val3

/-- Information order `Le3 a b` (`u ≤ u, f, t`; `f ≤ f`; `t ≤ t`), defined via exhaustive
1D matches (`0` `_sparseCasesOn`, `0` axioms). -/
def le3Bool : Val3 → Val3 → Bool
  | .u => fun _ => true
  | .f => fun b => match b with | .u => false | .f => true | .t => false
  | .t => fun b => match b with | .u => false | .f => false | .t => true

/-- Information ordering proposition `a ≤ b` on `Val3`. -/
def Le3 (a b : Val3) : Prop :=
  le3Bool a b = true

theorem Le3.refl : ∀ x : Val3, Le3 x x
  | .u => rfl
  | .f => rfl
  | .t => rfl

theorem Le3.u_le : ∀ x : Val3, Le3 .u x
  | .u => rfl
  | .f => rfl
  | .t => rfl

theorem Le3.trans : ∀ {a b c : Val3}, Le3 a b → Le3 b c → Le3 a c
  | .u, _, _, _, _ => rfl
  | .f, .f, .f, _, _ => rfl
  | .f, .f, .u, _, h => Bool.noConfusion h
  | .f, .f, .t, _, h => Bool.noConfusion h
  | .f, .u, _, h, _ => Bool.noConfusion h
  | .f, .t, _, h, _ => Bool.noConfusion h
  | .t, .t, .t, _, _ => rfl
  | .t, .t, .u, _, h => Bool.noConfusion h
  | .t, .t, .f, _, h => Bool.noConfusion h
  | .t, .u, _, h, _ => Bool.noConfusion h
  | .t, .f, _, h, _ => Bool.noConfusion h

theorem Le3.antisymm : ∀ {a b : Val3}, Le3 a b → Le3 b a → a = b
  | .u, .u, _, _ => rfl
  | .u, .f, _, h => Bool.noConfusion h
  | .u, .t, _, h => Bool.noConfusion h
  | .f, .u, h, _ => Bool.noConfusion h
  | .f, .f, _, _ => rfl
  | .f, .t, h, _ => Bool.noConfusion h
  | .t, .u, h, _ => Bool.noConfusion h
  | .t, .f, h, _ => Bool.noConfusion h
  | .t, .t, _, _ => rfl

theorem le3_t_eq : ∀ {x : Val3}, Le3 .t x → x = .t
  | .t, _ => rfl
  | .u, h => Bool.noConfusion h
  | .f, h => Bool.noConfusion h

theorem le3_f_eq : ∀ {x : Val3}, Le3 .f x → x = .f
  | .f, _ => rfl
  | .u, h => Bool.noConfusion h
  | .t, h => Bool.noConfusion h

theorem le3_decided_eq : ∀ {a b : Val3}, Le3 a b → a ≠ .u → b = a
  | .u, _, _, hne => False.elim (hne rfl)
  | .f, _, hle, _ => le3_f_eq hle
  | .t, _, hle, _ => le3_t_eq hle

/-- Kleene strong negation. -/
def neg3 : Val3 → Val3
  | .u => .u
  | .f => .t
  | .t => .f

/-- Kleene strong conjunction (`0` `_sparseCasesOn`, `0` axioms). -/
def conj3 : Val3 → Val3 → Val3
  | .f => fun _ => .f
  | .u => fun b => match b with | .u => .u | .f => .f | .t => .u
  | .t => fun b => b

/-- Kleene strong disjunction (`0` `_sparseCasesOn`, `0` axioms). -/
def disj3 : Val3 → Val3 → Val3
  | .t => fun _ => .t
  | .u => fun b => match b with | .u => .u | .f => .u | .t => .t
  | .f => fun b => b

theorem neg3_mono : ∀ {a b : Val3}, Le3 a b → Le3 (neg3 a) (neg3 b)
  | .u, .u, _ => rfl
  | .u, .f, _ => rfl
  | .u, .t, _ => rfl
  | .f, .f, _ => rfl
  | .f, .u, h => Bool.noConfusion h
  | .f, .t, h => Bool.noConfusion h
  | .t, .t, _ => rfl
  | .t, .u, h => Bool.noConfusion h
  | .t, .f, h => Bool.noConfusion h

theorem conj3_mono_left : ∀ {a₁ a₂ b : Val3}, Le3 a₁ a₂ → Le3 (conj3 a₁ b) (conj3 a₂ b)
  | .u, .u, _, _ => Le3.refl _
  | .u, .f, .u, _ => rfl
  | .u, .f, .f, _ => rfl
  | .u, .f, .t, _ => rfl
  | .u, .t, .u, _ => rfl
  | .u, .t, .f, _ => rfl
  | .u, .t, .t, _ => rfl
  | .f, .f, _, _ => Le3.refl _
  | .f, .u, _, h => Bool.noConfusion h
  | .f, .t, _, h => Bool.noConfusion h
  | .t, .t, _, _ => Le3.refl _
  | .t, .u, _, h => Bool.noConfusion h
  | .t, .f, _, h => Bool.noConfusion h

theorem conj3_mono_right : ∀ {a b₁ b₂ : Val3}, Le3 b₁ b₂ → Le3 (conj3 a b₁) (conj3 a b₂)
  | _, .u, .u, _ => Le3.refl _
  | .u, .u, .f, _ => rfl
  | .f, .u, .f, _ => rfl
  | .t, .u, .f, _ => rfl
  | .u, .u, .t, _ => rfl
  | .f, .u, .t, _ => rfl
  | .t, .u, .t, _ => rfl
  | _, .f, .f, _ => Le3.refl _
  | _, .f, .u, h => Bool.noConfusion h
  | _, .f, .t, h => Bool.noConfusion h
  | _, .t, .t, _ => Le3.refl _
  | _, .t, .u, h => Bool.noConfusion h
  | _, .t, .f, h => Bool.noConfusion h

theorem conj3_mono {a₁ a₂ b₁ b₂ : Val3} (ha : Le3 a₁ a₂) (hb : Le3 b₁ b₂) :
    Le3 (conj3 a₁ b₁) (conj3 a₂ b₂) :=
  Le3.trans (conj3_mono_left ha) (conj3_mono_right hb)

theorem disj3_mono_left : ∀ {a₁ a₂ b : Val3}, Le3 a₁ a₂ → Le3 (disj3 a₁ b) (disj3 a₂ b)
  | .u, .u, _, _ => Le3.refl _
  | .u, .f, .u, _ => rfl
  | .u, .f, .f, _ => rfl
  | .u, .f, .t, _ => rfl
  | .u, .t, .u, _ => rfl
  | .u, .t, .f, _ => rfl
  | .u, .t, .t, _ => rfl
  | .f, .f, _, _ => Le3.refl _
  | .f, .u, _, h => Bool.noConfusion h
  | .f, .t, _, h => Bool.noConfusion h
  | .t, .t, _, _ => Le3.refl _
  | .t, .u, _, h => Bool.noConfusion h
  | .t, .f, _, h => Bool.noConfusion h

theorem disj3_mono_right : ∀ {a b₁ b₂ : Val3}, Le3 b₁ b₂ → Le3 (disj3 a b₁) (disj3 a b₂)
  | _, .u, .u, _ => Le3.refl _
  | .u, .u, .f, _ => rfl
  | .f, .u, .f, _ => rfl
  | .t, .u, .f, _ => rfl
  | .u, .u, .t, _ => rfl
  | .f, .u, .t, _ => rfl
  | .t, .u, .t, _ => rfl
  | _, .f, .f, _ => Le3.refl _
  | _, .f, .u, h => Bool.noConfusion h
  | _, .f, .t, h => Bool.noConfusion h
  | _, .t, .t, _ => Le3.refl _
  | _, .t, .u, h => Bool.noConfusion h
  | _, .t, .f, h => Bool.noConfusion h

theorem disj3_mono {a₁ a₂ b₁ b₂ : Val3} (ha : Le3 a₁ a₂) (hb : Le3 b₁ b₂) :
    Le3 (disj3 a₁ b₁) (disj3 a₂ b₂) :=
  Le3.trans (disj3_mono_left ha) (disj3_mono_right hb)

theorem neg3_t_iff : ∀ x : Val3, neg3 x = .t ↔ x = .f
  | .u => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h⟩
  | .f => ⟨fun _ => rfl, fun _ => rfl⟩
  | .t => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h⟩

theorem neg3_f_iff : ∀ x : Val3, neg3 x = .f ↔ x = .t
  | .u => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h⟩
  | .f => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h⟩
  | .t => ⟨fun _ => rfl, fun _ => rfl⟩

theorem conj3_t_iff : ∀ x y : Val3, conj3 x y = .t ↔ x = .t ∧ y = .t
  | .u, .u => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .u, .f => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .u, .t => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .f, .u => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .f, .f => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .f, .t => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .t, .u => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.2⟩
  | .t, .f => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.2⟩
  | .t, .t => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem conj3_f_iff : ∀ x y : Val3, conj3 x y = .f ↔ x = .f ∨ y = .f
  | .u, .u => ⟨fun h => Val3.noConfusion h, fun h => match h with | .inl e => Val3.noConfusion e | .inr e => Val3.noConfusion e⟩
  | .u, .f => ⟨fun _ => .inr rfl, fun _ => rfl⟩
  | .u, .t => ⟨fun h => Val3.noConfusion h, fun h => match h with | .inl e => Val3.noConfusion e | .inr e => Val3.noConfusion e⟩
  | .f, .u => ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | .f, .f => ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | .f, .t => ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | .t, .u => ⟨fun h => Val3.noConfusion h, fun h => match h with | .inl e => Val3.noConfusion e | .inr e => Val3.noConfusion e⟩
  | .t, .f => ⟨fun _ => .inr rfl, fun _ => rfl⟩
  | .t, .t => ⟨fun h => Val3.noConfusion h, fun h => match h with | .inl e => Val3.noConfusion e | .inr e => Val3.noConfusion e⟩

theorem disj3_t_iff : ∀ x y : Val3, disj3 x y = .t ↔ x = .t ∨ y = .t
  | .u, .u => ⟨fun h => Val3.noConfusion h, fun h => match h with | .inl e => Val3.noConfusion e | .inr e => Val3.noConfusion e⟩
  | .u, .f => ⟨fun h => Val3.noConfusion h, fun h => match h with | .inl e => Val3.noConfusion e | .inr e => Val3.noConfusion e⟩
  | .u, .t => ⟨fun _ => .inr rfl, fun _ => rfl⟩
  | .f, .u => ⟨fun h => Val3.noConfusion h, fun h => match h with | .inl e => Val3.noConfusion e | .inr e => Val3.noConfusion e⟩
  | .f, .f => ⟨fun h => Val3.noConfusion h, fun h => match h with | .inl e => Val3.noConfusion e | .inr e => Val3.noConfusion e⟩
  | .f, .t => ⟨fun _ => .inr rfl, fun _ => rfl⟩
  | .t, .u => ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | .t, .f => ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | .t, .t => ⟨fun _ => .inl rfl, fun _ => rfl⟩

theorem disj3_f_iff : ∀ x y : Val3, disj3 x y = .f ↔ x = .f ∧ y = .f
  | .u, .u => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .u, .f => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .u, .t => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .f, .u => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.2⟩
  | .f, .f => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | .f, .t => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.2⟩
  | .t, .u => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .t, .f => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩
  | .t, .t => ⟨fun h => Val3.noConfusion h, fun h => Val3.noConfusion h.1⟩

/-- Sentence expression syntax over infinitely many sentence names `Nat`. -/
inductive Term3 : Type where
  | const : Val3 → Term3
  | ref : Nat → Term3
  | neg : Term3 → Term3
  | conj : Term3 → Term3 → Term3
  | disj : Term3 → Term3 → Term3

/-- Kleene evaluation of a sentence term under valuation `v : Nat → Val3`. -/
def eval3 (v : Nat → Val3) : Term3 → Val3
  | .const c => c
  | .ref s => v s
  | .neg a => neg3 (eval3 v a)
  | .conj a b => conj3 (eval3 v a) (eval3 v b)
  | .disj a b => disj3 (eval3 v a) (eval3 v b)

theorem eval3_mono {v w : Nat → Val3} (hLe : ∀ s, Le3 (v s) (w s)) :
    ∀ t : Term3, Le3 (eval3 v t) (eval3 w t)
  | .const c => Le3.refl c
  | .ref s => hLe s
  | .neg a => neg3_mono (eval3_mono hLe a)
  | .conj a b => conj3_mono (eval3_mono hLe a) (eval3_mono hLe b)
  | .disj a b => disj3_mono (eval3_mono hLe a) (eval3_mono hLe b)

/-- Countable system assigning a term to every sentence index `s : Nat`. -/
abbrev SentenceSys : Type := Nat → Term3

/-- One Kleene revision step for a countable sentence system `sys`. -/
def revise3 (sys : SentenceSys) (v : Nat → Val3) (s : Nat) : Val3 :=
  eval3 v (sys s)

/-- All-undecided starting valuation. -/
def blank3 : Nat → Val3 := fun _ => .u

/-- Finite-stage iterate `stage3 sys n` starting from `blank3`. -/
def stage3 (sys : SentenceSys) : Nat → Nat → Val3
  | 0 => blank3
  | n + 1 => revise3 sys (stage3 sys n)

/-- Fixed-point predicate on an infinite sentence system `sys`. -/
def IsFixed3 (sys : SentenceSys) (v : Nat → Val3) : Prop :=
  ∀ s : Nat, revise3 sys v s = v s

theorem stage3_mono_step (sys : SentenceSys) :
    ∀ n s : Nat, Le3 (stage3 sys n s) (stage3 sys (n + 1) s)
  | 0, s => Le3.u_le (stage3 sys 1 s)
  | n + 1, s => eval3_mono (stage3_mono_step sys n) (sys s)

theorem stage3_mono_le (sys : SentenceSys) :
    ∀ {m n : Nat} (s : Nat), m ≤ n → Le3 (stage3 sys m s) (stage3 sys n s)
  | _, 0, s, hle =>
    have hm : _ = 0 := Nat.eq_zero_of_le_zero hle
    hm ▸ Le3.refl (stage3 sys 0 s)
  | _, n + 1, s, hle =>
    match Nat.lt_or_eq_of_le hle with
    | .inl hlt =>
      Le3.trans (stage3_mono_le sys s (Nat.le_of_lt_succ hlt)) (stage3_mono_step sys n s)
    | .inr heq => heq ▸ Le3.refl _

theorem stage3_below_fixed (sys : SentenceSys) {v : Nat → Val3} (hFix : IsFixed3 sys v) :
    ∀ n s : Nat, Le3 (stage3 sys n s) (v s)
  | 0, s => Le3.u_le (v s)
  | n + 1, s =>
    have hEval := eval3_mono (stage3_below_fixed sys hFix n) (sys s)
    (hFix s) ▸ hEval

theorem stage3_decided_persists (sys : SentenceSys) {m n s : Nat} (hle : m ≤ n)
    (hDec : stage3 sys m s ≠ .u) : stage3 sys n s = stage3 sys m s :=
  le3_decided_eq (stage3_mono_le sys s hle) hDec

theorem stage3_consistent (sys : SentenceSys) {m n s : Nat}
    (ht : stage3 sys m s = .t) (hf : stage3 sys n s = .f) : False :=
  match nat_le_or_gt m n with
  | .inl hmn =>
    have hEq := stage3_decided_persists sys hmn (fun h => Val3.noConfusion (ht.symm.trans h))
    Val3.noConfusion ((ht.symm.trans hEq.symm).trans hf)
  | .inr hnm =>
    have hEq := stage3_decided_persists sys (Nat.le_of_lt hnm)
      (fun h => Val3.noConfusion (hf.symm.trans h))
    Val3.noConfusion ((hf.symm.trans hEq.symm).trans ht)

/-! ## 2. $\omega$-Stage Limit Fixed Point & Scott Continuity (`0` Axioms) -/

/-- Structural `Nat` maximum helper (`0` axioms). -/
def natMax2 (a b : Nat) : Nat :=
  if leBool a b then b else a

theorem le_natMax2_left (a b : Nat) : a ≤ natMax2 a b := by
  unfold natMax2
  cases h : leBool a b with
  | true => exact (leBool_true_iff a b).mp h
  | false => exact Nat.le_refl a

theorem le_natMax2_right (a b : Nat) : b ≤ natMax2 a b := by
  unfold natMax2
  cases h : leBool a b with
  | true => exact Nat.le_refl b
  | false => exact Nat.le_of_lt ((leBool_false_iff a b).mp h)

/-- An $\omega$-limit valuation `v` of `sys` decides each sentence `.t` or `.f` iff some finite
stage `stage3 sys n` does, and leaves it `.u` iff every finite stage leaves it `.u`. -/
structure LimitFixed (sys : SentenceSys) (v : Nat → Val3) : Prop where
  t_iff : ∀ s, v s = .t ↔ ∃ n, stage3 sys n s = .t
  f_iff : ∀ s, v s = .f ↔ ∃ n, stage3 sys n s = .f
  u_iff : ∀ s, v s = .u ↔ ∀ n, stage3 sys n s = .u

theorem limitFixed_stage_le {sys : SentenceSys} {v : Nat → Val3} (hLim : LimitFixed sys v)
    (n s : Nat) : Le3 (stage3 sys n s) (v s) :=
  match h : stage3 sys n s with
  | .u => Le3.u_le (v s)
  | .f =>
    have hv : v s = .f := (hLim.f_iff s).mpr ⟨n, h⟩
    hv ▸ Le3.refl .f
  | .t =>
    have hv : v s = .t := (hLim.t_iff s).mpr ⟨n, h⟩
    hv ▸ Le3.refl .t

/-- **Constructive Scott Continuity (`eval3_omega_continuous`):**
Under any `LimitFixed sys v`, finite-stage evaluation of every `Term3` mirrors `eval3 v t` on `.t`
and `.f`. -/
theorem eval3_omega_continuous (sys : SentenceSys) {v : Nat → Val3} (hLim : LimitFixed sys v) :
    ∀ t : Term3,
      (eval3 v t = .t ↔ ∃ n, eval3 (stage3 sys n) t = .t) ∧
      (eval3 v t = .f ↔ ∃ n, eval3 (stage3 sys n) t = .f)
  | .const _ =>
    ⟨⟨fun hc => ⟨0, hc⟩, fun ⟨_, hn⟩ => hn⟩, ⟨fun hc => ⟨0, hc⟩, fun ⟨_, hn⟩ => hn⟩⟩
  | .ref s => ⟨hLim.t_iff s, hLim.f_iff s⟩
  | .neg a =>
    let ih := eval3_omega_continuous sys hLim a
    ⟨⟨fun h =>
        match (ih.2).mp ((neg3_t_iff _).mp h) with
        | ⟨n, hn⟩ => ⟨n, (neg3_t_iff _).mpr hn⟩,
      fun ⟨n, hn⟩ => (neg3_t_iff _).mpr ((ih.2).mpr ⟨n, (neg3_t_iff _).mp hn⟩)⟩,
     ⟨fun h =>
        match (ih.1).mp ((neg3_f_iff _).mp h) with
        | ⟨n, hn⟩ => ⟨n, (neg3_f_iff _).mpr hn⟩,
      fun ⟨n, hn⟩ => (neg3_f_iff _).mpr ((ih.1).mpr ⟨n, (neg3_f_iff _).mp hn⟩)⟩⟩
  | .conj a b =>
    let iha := eval3_omega_continuous sys hLim a
    let ihb := eval3_omega_continuous sys hLim b
    ⟨⟨fun h =>
        let hAnd := (conj3_t_iff _ _).mp h
        match (iha.1).mp hAnd.1, (ihb.1).mp hAnd.2 with
        | ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ =>
          let N := natMax2 n₁ n₂
          have haN : eval3 (stage3 sys N) a = .t :=
            le3_t_eq (hn₁ ▸ eval3_mono (fun s => stage3_mono_le sys s (le_natMax2_left n₁ n₂)) a)
          have hbN : eval3 (stage3 sys N) b = .t :=
            le3_t_eq (hn₂ ▸ eval3_mono (fun s => stage3_mono_le sys s (le_natMax2_right n₁ n₂)) b)
          ⟨N, (conj3_t_iff _ _).mpr ⟨haN, hbN⟩⟩,
      fun ⟨n, hn⟩ =>
        let hAnd := (conj3_t_iff _ _).mp hn
        (conj3_t_iff _ _).mpr ⟨(iha.1).mpr ⟨n, hAnd.1⟩, (ihb.1).mpr ⟨n, hAnd.2⟩⟩⟩,
     ⟨fun h =>
        match (conj3_f_iff _ _).mp h with
        | .inl ha => match (iha.2).mp ha with | ⟨n, hn⟩ => ⟨n, (conj3_f_iff _ _).mpr (.inl hn)⟩
        | .inr hb => match (ihb.2).mp hb with | ⟨n, hn⟩ => ⟨n, (conj3_f_iff _ _).mpr (.inr hn)⟩,
      fun ⟨n, hn⟩ =>
        match (conj3_f_iff _ _).mp hn with
        | .inl ha => (conj3_f_iff _ _).mpr (.inl ((iha.2).mpr ⟨n, ha⟩))
        | .inr hb => (conj3_f_iff _ _).mpr (.inr ((ihb.2).mpr ⟨n, hb⟩))⟩⟩
  | .disj a b =>
    let iha := eval3_omega_continuous sys hLim a
    let ihb := eval3_omega_continuous sys hLim b
    ⟨⟨fun h =>
        match (disj3_t_iff _ _).mp h with
        | .inl ha => match (iha.1).mp ha with | ⟨n, hn⟩ => ⟨n, (disj3_t_iff _ _).mpr (.inl hn)⟩
        | .inr hb => match (ihb.1).mp hb with | ⟨n, hn⟩ => ⟨n, (disj3_t_iff _ _).mpr (.inr hn)⟩,
      fun ⟨n, hn⟩ =>
        match (disj3_t_iff _ _).mp hn with
        | .inl ha => (disj3_t_iff _ _).mpr (.inl ((iha.1).mpr ⟨n, ha⟩))
        | .inr hb => (disj3_t_iff _ _).mpr (.inr ((ihb.1).mpr ⟨n, hb⟩))⟩,
     ⟨fun h =>
        let hAnd := (disj3_f_iff _ _).mp h
        match (iha.2).mp hAnd.1, (ihb.2).mp hAnd.2 with
        | ⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩ =>
          let N := natMax2 n₁ n₂
          have haN : eval3 (stage3 sys N) a = .f :=
            le3_f_eq (hn₁ ▸ eval3_mono (fun s => stage3_mono_le sys s (le_natMax2_left n₁ n₂)) a)
          have hbN : eval3 (stage3 sys N) b = .f :=
            le3_f_eq (hn₂ ▸ eval3_mono (fun s => stage3_mono_le sys s (le_natMax2_right n₁ n₂)) b)
          ⟨N, (disj3_f_iff _ _).mpr ⟨haN, hbN⟩⟩,
      fun ⟨n, hn⟩ =>
        let hAnd := (disj3_f_iff _ _).mp hn
        (disj3_f_iff _ _).mpr ⟨(iha.2).mpr ⟨n, hAnd.1⟩, (ihb.2).mpr ⟨n, hAnd.2⟩⟩⟩⟩

/-- Every `LimitFixed sys v` is a fixed point of `revise3 sys`. -/
theorem omega_limit_is_fixed (sys : SentenceSys) {v : Nat → Val3} (hLim : LimitFixed sys v) :
    IsFixed3 sys v :=
  fun s =>
    have hCont := eval3_omega_continuous sys hLim (sys s)
    match hRev : revise3 sys v s with
    | .t =>
      match (hCont.1).mp hRev with
      | ⟨n, hn⟩ => ((hLim.t_iff s).mpr ⟨n + 1, hn⟩).symm
    | .f =>
      match (hCont.2).mp hRev with
      | ⟨n, hn⟩ => ((hLim.f_iff s).mpr ⟨n + 1, hn⟩).symm
    | .u =>
      match hv : v s with
      | .u => rfl
      | .t =>
        match (hLim.t_iff s).mp hv with
        | ⟨n, hn⟩ =>
          have hNext : stage3 sys (n + 1) s = .t :=
            le3_t_eq (hn ▸ stage3_mono_step sys n s)
          have hVt : revise3 sys v s = .t := (hCont.1).mpr ⟨n, hNext⟩
          False.elim (Val3.noConfusion (hRev.symm.trans hVt))
      | .f =>
        match (hLim.f_iff s).mp hv with
        | ⟨n, hn⟩ =>
          have hNext : stage3 sys (n + 1) s = .f :=
            le3_f_eq (hn ▸ stage3_mono_step sys n s)
          have hVf : revise3 sys v s = .f := (hCont.2).mpr ⟨n, hNext⟩
          False.elim (Val3.noConfusion (hRev.symm.trans hVf))

/-- **`omega_limit_is_least_fixed`:**
Every $\omega$-stage limit `LimitFixed sys v` is a fixed point of `sys` AND lies informationally
below every fixed point `w` of `sys`. -/
theorem omega_limit_is_least_fixed (sys : SentenceSys) {v : Nat → Val3} (hLim : LimitFixed sys v) :
    IsFixed3 sys v ∧ (∀ w : Nat → Val3, IsFixed3 sys w → ∀ s : Nat, Le3 (v s) (w s)) :=
  ⟨omega_limit_is_fixed sys hLim, fun w hFix s =>
    match hv : v s with
    | .u => Le3.u_le (w s)
    | .f =>
      match (hLim.f_iff s).mp hv with
      | ⟨n, hn⟩ => hn ▸ stage3_below_fixed sys hFix n s
    | .t =>
      match (hLim.t_iff s).mp hv with
      | ⟨n, hn⟩ => hn ▸ stage3_below_fixed sys hFix n s⟩

/-! ## 3. Infinite One-Way Chain Witness (`infChain_never_settles_finitely`) -/

/-- Infinite one-way chain: sentence `0` is `.t`, sentence `k + 1` denies sentence `k`. -/
def infChain : SentenceSys
  | 0 => .const .t
  | k + 1 => .neg (.ref k)

/-- Exact alternating $\omega$-limit valuation for `infChain` (`t, f, t, f, ...`). -/
def parityVal3 : Nat → Val3
  | 0 => .t
  | k + 1 => neg3 (parityVal3 k)

theorem parityVal3_ne_u : ∀ k : Nat, parityVal3 k ≠ .u
  | 0 => fun h => Val3.noConfusion h
  | k + 1 =>
    match hp : parityVal3 k, parityVal3_ne_u k with
    | .u, hne => False.elim (hne rfl)
    | .f, _ => fun h => Val3.noConfusion (Eq.trans (congrArg neg3 hp).symm h)
    | .t, _ => fun h => Val3.noConfusion (Eq.trans (congrArg neg3 hp).symm h)

theorem infChain_stage_undecided : ∀ n k : Nat, n ≤ k → stage3 infChain n k = .u
  | 0, _, _ => rfl
  | n + 1, 0, hle => False.elim (Nat.not_succ_le_zero n hle)
  | n + 1, k + 1, hle =>
    have ih := infChain_stage_undecided n k (Nat.le_of_succ_le_succ hle)
    congrArg neg3 ih

theorem infChain_stage_decided : ∀ n k : Nat, k < n → stage3 infChain n k = parityVal3 k
  | 0, k, hlt => False.elim (Nat.not_lt_zero k hlt)
  | _ + 1, 0, _ => rfl
  | n + 1, k + 1, hlt =>
    have ih := infChain_stage_decided n k (Nat.lt_of_succ_lt_succ hlt)
    congrArg neg3 ih

/-- Unlike every finite closed system, `infChain` settles at NO finite stage `N`. -/
theorem infChain_never_settles_finitely (N : Nat) :
    ¬ IsFixed3 infChain (stage3 infChain N) :=
  fun hFix =>
    have hNow : stage3 infChain N N = .u := infChain_stage_undecided N N (Nat.le_refl N)
    have hNext : stage3 infChain (N + 1) N = parityVal3 N :=
      infChain_stage_decided (N + 1) N (Nat.lt_succ_self N)
    parityVal3_ne_u N (hNext.symm.trans ((hFix N).trans hNow))

theorem infChain_limitFixed : LimitFixed infChain parityVal3 where
  t_iff s :=
    ⟨fun hp => ⟨s + 1, (infChain_stage_decided (s + 1) s (Nat.lt_succ_self s)).trans hp⟩,
     fun ⟨n, hn⟩ =>
       match nat_le_or_gt n s with
       | .inl hle =>
         False.elim (Val3.noConfusion ((infChain_stage_undecided n s hle).symm.trans hn))
       | .inr hlt => (infChain_stage_decided n s hlt).symm.trans hn⟩
  f_iff s :=
    ⟨fun hp => ⟨s + 1, (infChain_stage_decided (s + 1) s (Nat.lt_succ_self s)).trans hp⟩,
     fun ⟨n, hn⟩ =>
       match nat_le_or_gt n s with
       | .inl hle =>
         False.elim (Val3.noConfusion ((infChain_stage_undecided n s hle).symm.trans hn))
       | .inr hlt => (infChain_stage_decided n s hlt).symm.trans hn⟩
  u_iff s :=
    ⟨fun hu => False.elim (parityVal3_ne_u s hu),
     fun hAll =>
       have hDec := infChain_stage_decided (s + 1) s (Nat.lt_succ_self s)
       False.elim (parityVal3_ne_u s (hDec.symm.trans (hAll (s + 1))))⟩

/-- `infChain` still attains its unique $\omega$-stage least fixed point `parityVal3`. -/
theorem infChain_omega_limit_least_fixed :
    LimitFixed infChain parityVal3 ∧ IsFixed3 infChain parityVal3 ∧
      (∀ w : Nat → Val3, IsFixed3 infChain w → ∀ s : Nat, Le3 (parityVal3 s) (w s)) :=
  ⟨infChain_limitFixed, omega_limit_is_least_fixed infChain infChain_limitFixed⟩

/-! ## 4. Non-Least Fixed Points & Undecided-Set Separation (`0` Axioms) -/

/-- Infinite system of self-referential truth-tellers: every valuation is a fixed point. -/
def infTruthTellers : SentenceSys := fun s => .ref s

theorem infTruthTellers_every_fixed (v : Nat → Val3) : IsFixed3 infTruthTellers v :=
  fun _ => rfl

theorem infTruthTellers_least_limit : LimitFixed infTruthTellers blank3 :=
  have hAllU : ∀ n s : Nat, stage3 infTruthTellers n s = .u := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro s; exact ih s
  { t_iff := fun s => ⟨fun h => Val3.noConfusion h, fun ⟨n, hn⟩ =>
      False.elim (Val3.noConfusion ((hAllU n s).symm.trans hn))⟩
    f_iff := fun s => ⟨fun h => Val3.noConfusion h, fun ⟨n, hn⟩ =>
      False.elim (Val3.noConfusion ((hAllU n s).symm.trans hn))⟩
    u_iff := fun s => ⟨fun _ n => hAllU n s, fun _ => rfl⟩ }

/-- Valuation leaving exactly the first `K` sentences (`k < K`) undecided and deciding `K ≤ k` as `.t`. -/
def exactKUndecided (K : Nat) : Nat → Val3 :=
  fun k => if leBool (k + 1) K then .u else .t

theorem exactKUndecided_u_iff (K k : Nat) :
    exactKUndecided K k = .u ↔ k < K := by
  unfold exactKUndecided
  cases h : leBool (k + 1) K with
  | true =>
    exact ⟨fun _ => (leBool_true_iff (k + 1) K).mp h, fun _ => rfl⟩
  | false =>
    exact ⟨fun eq => False.elim (Val3.noConfusion eq),
           fun hlt => False.elim (Nat.not_lt_of_le (Nat.le_of_lt_succ ((leBool_false_iff (k + 1) K).mp h)) hlt)⟩

/-- Constructive named witness for non-least fixed points parameterized by undecided count `K`. -/
structure ExactKUndecidedFixedWitness (K : Nat) : Prop where
  is_fixed : IsFixed3 infTruthTellers (exactKUndecided K)
  strictly_above_least : exactKUndecided K K = .t ∧ exactKUndecided K K ≠ blank3 K
  exact_undecided_region : ∀ k : Nat, exactKUndecided K k = .u ↔ k < K

/-- For every `K : Nat`, `exactKUndecided K` is a non-least fixed point of `infTruthTellers` leaving
precisely `{0, ..., K - 1}` undecided. -/
theorem exact_k_undecided_fixed_point (K : Nat) : ExactKUndecidedFixedWitness K where
  is_fixed := infTruthTellers_every_fixed (exactKUndecided K)
  strictly_above_least := by
    have hFalse : leBool (K + 1) K = false :=
      (leBool_false_iff (K + 1) K).mpr (Nat.lt_succ_self K)
    have hVal : exactKUndecided K K = .t := by
      unfold exactKUndecided
      rw [hFalse]
      rfl
    exact ⟨hVal, fun hEq => Val3.noConfusion (hVal.symm.trans hEq)⟩
  exact_undecided_region := exactKUndecided_u_iff K

/-- Structural parity test modulo 2 (`true` iff odd). -/
def isOdd3 : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isOdd3 n

theorem isOdd3_two_mul : ∀ m : Nat, isOdd3 (2 * m) = false
  | 0 => rfl
  | m + 1 =>
    have h2 : 2 * (m + 1) = 2 * m + 2 :=
      (Nat.mul_add 2 m 1).symm ▸ rfl
    h2 ▸ isOdd3_two_mul m

theorem isOdd3_one_add_two_mul : ∀ m : Nat, isOdd3 (1 + 2 * m) = true
  | 0 => rfl
  | m + 1 =>
    have h1 : 1 + 2 * (m + 1) = (1 + 2 * m) + 2 :=
      Eq.trans (congrArg (fun z => 1 + z) (Nat.mul_add 2 m 1)) (Nat.add_assoc 1 (2 * m) 2).symm
    h1 ▸ isOdd3_one_add_two_mul m

/-- Infinite system placing truth `.const .t` on odd positions and self-liars `.neg (.ref k)` on
even positions. -/
def infLiarChain : SentenceSys :=
  fun k => if isOdd3 k then .const .t else .neg (.ref k)

theorem neg3_fixed_eq_u : ∀ x : Val3, neg3 x = x → x = .u
  | .u, _ => rfl
  | .f, h => Val3.noConfusion h
  | .t, h => Val3.noConfusion h

/-- Witness certifying that `infLiarChain` admits no total two-valued fixed point and forces
infinitely many undecided and infinitely many `.t` sentences in every fixed point. -/
structure InfLiarChainFixedWitness : Prop where
  even_forced_undecided : ∀ (v : Nat → Val3), IsFixed3 infLiarChain v → ∀ m : Nat, v (2 * m) = .u
  odd_forced_true : ∀ (v : Nat → Val3), IsFixed3 infLiarChain v → ∀ m : Nat, v (1 + 2 * m) = .t
  infinitely_many_undecided :
    ∀ (v : Nat → Val3), IsFixed3 infLiarChain v → ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ v k = .u
  no_two_valued_fixed :
    ∀ (v : Nat → Val3), IsFixed3 infLiarChain v → ¬ (∀ k : Nat, v k = .t ∨ v k = .f)

/-- Every fixed point of `infLiarChain` decides every odd sentence as `.t` yet leaves infinitely
many even sentences `.u` (and no total Boolean fixed point exists). -/
theorem infLiarChain_every_fixed_leaves_infinitely_many_undecided :
    InfLiarChainFixedWitness where
  even_forced_undecided v hFix m :=
    have hStep : revise3 infLiarChain v (2 * m) = v (2 * m) := hFix (2 * m)
    have hNeg : neg3 (v (2 * m)) = v (2 * m) := by
      unfold revise3 infLiarChain at hStep
      rw [isOdd3_two_mul m] at hStep
      exact hStep
    neg3_fixed_eq_u (v (2 * m)) hNeg
  odd_forced_true v hFix m :=
    have hStep : revise3 infLiarChain v (1 + 2 * m) = v (1 + 2 * m) := hFix (1 + 2 * m)
    by
      unfold revise3 infLiarChain at hStep
      rw [isOdd3_one_add_two_mul m] at hStep
      exact hStep.symm
  infinitely_many_undecided v hFix N :=
    have hU : v (2 * N) = .u := by
      have hStep := hFix (2 * N)
      unfold revise3 infLiarChain at hStep
      rw [isOdd3_two_mul N] at hStep
      exact neg3_fixed_eq_u (v (2 * N)) hStep
    have hLe : N ≤ 2 * N := by
      have h1 : N ≤ N + N := Nat.le_add_right N N
      exact (Nat.two_mul N).symm ▸ h1
    ⟨2 * N, hLe, hU⟩
  no_two_valued_fixed v hFix hTot :=
    have hU : v 0 = .u := by
      have hStep := hFix 0
      unfold revise3 infLiarChain at hStep
      exact neg3_fixed_eq_u (v 0) hStep
    match hTot 0 with
    | .inl ht => Val3.noConfusion (hU.symm.trans ht)
    | .inr hf => Val3.noConfusion (hU.symm.trans hf)

/-! ## 5. Constructive `LPO`/`WLPO` Calibration & `验 ⊭` Prefix Wall (`0` Axioms) -/

/-- Embedding an arbitrary Boolean oracle stream `f : Nat → Bool` into a countable sentence
system whose sentence `k` evaluates immediately to `.t` when `f k = true` and delegates to
`k + 1` otherwise. -/
def oracleSys (f : Nat → Bool) : SentenceSys :=
  fun k => match f k with
    | true => .const .t
    | false => .ref (k + 1)

theorem oracleSys_never_false (f : Nat → Bool) :
    ∀ n k : Nat, stage3 (oracleSys f) n k ≠ .f
  | 0, _, h => Val3.noConfusion h
  | n + 1, k, h => by
    unfold stage3 revise3 oracleSys at h
    cases hf : f k with
    | true =>
      rw [hf] at h
      exact Val3.noConfusion h
    | false =>
      rw [hf] at h
      exact oracleSys_never_false f n (k + 1) h

theorem oracleSys_stage_t_iff (f : Nat → Bool) :
    ∀ n k : Nat, stage3 (oracleSys f) n k = .t ↔ ∃ j : Nat, j < n ∧ f (k + j) = true
  | 0, _ => ⟨fun h => False.elim (Val3.noConfusion h), fun ⟨_, hlt, _⟩ => False.elim (Nat.not_lt_zero _ hlt)⟩
  | n + 1, k =>
    ⟨fun h => by
       unfold stage3 revise3 oracleSys at h
       cases hf : f k with
       | true => exact ⟨0, Nat.zero_lt_succ n, (Nat.add_zero k).symm ▸ hf⟩
       | false =>
         rw [hf] at h
         match (oracleSys_stage_t_iff f n (k + 1)).mp h with
         | ⟨j, hj, hfj⟩ =>
           have hk : (k + 1) + j = k + (j + 1) :=
             Eq.trans (Nat.add_assoc k 1 j) (congrArg (fun z => k + z) (Nat.add_comm 1 j))
           exact ⟨j + 1, Nat.succ_lt_succ hj, hk ▸ hfj⟩,
     fun ⟨j, hj, hfj⟩ => by
       unfold stage3 revise3 oracleSys
       cases hf : f k with
       | true => rfl
       | false =>
         cases j with
         | zero =>
           exact False.elim (Bool.noConfusion (hf.symm.trans ((Nat.add_zero k) ▸ hfj)))
         | succ j' =>
           have hk : (k + 1) + j' = k + (j' + 1) :=
             Eq.trans (Nat.add_assoc k 1 j') (congrArg (fun z => k + z) (Nat.add_comm 1 j'))
           exact (oracleSys_stage_t_iff f n (k + 1)).mpr ⟨j', Nat.lt_of_succ_lt_succ hj, hk.symm ▸ hfj⟩⟩

/-- Global decidedness dichotomy across all countable sentence systems and sentences. -/
def InfRevDecidedDichotomy : Prop :=
  ∀ (sys : SentenceSys) (s : Nat), (∃ n, stage3 sys n s ≠ .u) ∨ (∀ n, stage3 sys n s = .u)

/-- Global weak non-undecidedness dichotomy across all countable sentence systems and sentences. -/
def InfRevUndecidedDichotomy : Prop :=
  ∀ (sys : SentenceSys) (s : Nat), (∀ n, stage3 sys n s = .u) ∨ ¬ (∀ n, stage3 sys n s = .u)

/-- Boolean decidedness indicator (`true` iff `.f` or `.t`, `0` `_sparseCasesOn`). -/
def val3DecidedBool : Val3 → Bool
  | .u => false
  | .f => true
  | .t => true

/-- Deciding whether sentence `s` in arbitrary `sys : SentenceSys` is eventually decided (`≠ .u`)
or permanently `.u` is constructively equivalent to Bishop's `LPO`. -/
theorem infinite_revision_decided_dichotomy_iff_lpo : InfRevDecidedDichotomy ↔ LPO :=
  ⟨fun hDic f =>
     match hDic (oracleSys f) 0 with
     | .inl ⟨n, hn⟩ =>
       match hSt : stage3 (oracleSys f) n 0 with
       | .u => False.elim (hn hSt)
       | .f => False.elim (oracleSys_never_false f n 0 hSt)
       | .t =>
         match (oracleSys_stage_t_iff f n 0).mp hSt with
         | ⟨j, _, hfj⟩ => .inl ⟨j, (Nat.zero_add j) ▸ hfj⟩
     | .inr hAllU => .inr (fun j =>
       match hfj : f j with
       | false => rfl
       | true =>
         have hT : stage3 (oracleSys f) (j + 1) 0 = .t :=
           (oracleSys_stage_t_iff f (j + 1) 0).mpr ⟨j, Nat.lt_succ_self j, (Nat.zero_add j).symm ▸ hfj⟩
         False.elim (Val3.noConfusion ((hAllU (j + 1)).symm.trans hT))),
   fun hLpo sys s =>
     let stepBool : Nat → Bool := fun n => val3DecidedBool (stage3 sys n s)
     match hLpo stepBool with
     | .inl ⟨n, hn⟩ =>
       .inl ⟨n, fun hu =>
         have hF : stepBool n = false := by
           unfold stepBool
           rw [hu]
           rfl
         Bool.noConfusion (hF.symm.trans hn)⟩
     | .inr hAllF =>
       .inr (fun n =>
         match hSt : stage3 sys n s with
         | .u => rfl
         | .f =>
           have hT : stepBool n = true := by
             unfold stepBool
             rw [hSt]
             rfl
           False.elim (Bool.noConfusion ((hAllF n).symm.trans hT))
         | .t =>
           have hT : stepBool n = true := by
             unfold stepBool
             rw [hSt]
             rfl
           False.elim (Bool.noConfusion ((hAllF n).symm.trans hT)))⟩

/-- Weakly deciding permanent undecidedness vs. non-permanent undecidedness across all
`SentenceSys` is constructively equivalent to `WLPO`. -/
theorem infinite_revision_undecided_dichotomy_iff_wlpo : InfRevUndecidedDichotomy ↔ WLPO :=
  ⟨fun hDic f =>
     match hDic (oracleSys f) 0 with
     | .inl hAllU => .inl (fun j =>
       match hfj : f j with
       | false => rfl
       | true =>
         have hT : stage3 (oracleSys f) (j + 1) 0 = .t :=
           (oracleSys_stage_t_iff f (j + 1) 0).mpr ⟨j, Nat.lt_succ_self j, (Nat.zero_add j).symm ▸ hfj⟩
         False.elim (Val3.noConfusion ((hAllU (j + 1)).symm.trans hT)))
     | .inr hNotU => .inr (fun hAllF => hNotU (fun n =>
       match hSt : stage3 (oracleSys f) n 0 with
       | .u => rfl
       | .f => False.elim (oracleSys_never_false f n 0 hSt)
       | .t =>
         match (oracleSys_stage_t_iff f n 0).mp hSt with
         | ⟨j, _, hfj⟩ => False.elim (Bool.noConfusion ((hAllF j).symm.trans ((Nat.zero_add j) ▸ hfj))))),
   fun hWlpo sys s =>
     let stepBool : Nat → Bool := fun n => val3DecidedBool (stage3 sys n s)
     match hWlpo stepBool with
     | .inl hAllF =>
       .inl (fun n =>
         match hSt : stage3 sys n s with
         | .u => rfl
         | .f =>
           have hT : stepBool n = true := by
             unfold stepBool
             rw [hSt]
             rfl
           False.elim (Bool.noConfusion ((hAllF n).symm.trans hT))
         | .t =>
           have hT : stepBool n = true := by
             unfold stepBool
             rw [hSt]
             rfl
           False.elim (Bool.noConfusion ((hAllF n).symm.trans hT)))
     | .inr hNotF =>
       .inr (fun hAllU => hNotF (fun n => by
         unfold stepBool
         rw [hAllU n]
         rfl))⟩

/-- Even merely asserting that EVERY countable system admits an $\omega$-limit valuation `LimitFixed`
implies `LPO` constructively (since comparing `v 0` with `.u` decides `∃ n, f n = true`). -/
theorem every_system_has_omega_limit_valuation_implies_lpo :
    (∀ sys : SentenceSys, ∃ v : Nat → Val3, LimitFixed sys v) → LPO :=
  fun hEx f =>
    match hEx (oracleSys f) with
    | ⟨v, hLim⟩ =>
      match hv : v 0 with
      | .t =>
        match (hLim.t_iff 0).mp hv with
        | ⟨n, hn⟩ =>
          match (oracleSys_stage_t_iff f n 0).mp hn with
          | ⟨j, _, hfj⟩ => .inl ⟨j, (Nat.zero_add j) ▸ hfj⟩
      | .f =>
        match (hLim.f_iff 0).mp hv with
        | ⟨n, hn⟩ => False.elim (oracleSys_never_false f n 0 hn)
      | .u =>
        have hAllU := (hLim.u_iff 0).mp hv
        .inr (fun j =>
          match hfj : f j with
          | false => rfl
          | true =>
            have hT : stage3 (oracleSys f) (j + 1) 0 = .t :=
              (oracleSys_stage_t_iff f (j + 1) 0).mpr ⟨j, Nat.lt_succ_self j, (Nat.zero_add j).symm ▸ hfj⟩
            False.elim (Val3.noConfusion ((hAllU (j + 1)).symm.trans hT)))

/-- Structural `Nat` boolean equality (`0` axioms). -/
def natEq3 : Nat → Nat → Bool
  | 0, 0 => true
  | _ + 1, 0 => false
  | 0, _ + 1 => false
  | a + 1, b + 1 => natEq3 a b

theorem natEq3_refl : ∀ x : Nat, natEq3 x x = true
  | 0 => rfl
  | x + 1 => natEq3_refl x

theorem natEq3_eq : ∀ {x y : Nat}, natEq3 x y = true → x = y
  | 0, 0, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEq3_eq h)

/-- Finite-window prefix equivalence across all stages `n ≤ H` and sentences `s ≤ H`. -/
def sysPrefixAgree (H : Nat) (sys₁ sys₂ : SentenceSys) : Prop :=
  ∀ n s : Nat, n ≤ H → s ≤ H → stage3 sys₁ n s = stage3 sys₂ n s

/-- Eventual decision at sentence `0`. -/
def EventuallyTrueAtZero (sys : SentenceSys) : Prop :=
  ∃ n : Nat, stage3 sys n 0 = .t

/-- Named `验 ⊭` boundary witness for infinite-sentence revision. -/
structure InfRevPrefixWallWitness (H : Nat) : Prop where
  split_systems :
    ∃ sysGood sysBad : SentenceSys,
      sysPrefixAgree H sysGood sysBad ∧
      EventuallyTrueAtZero sysGood ∧
      ¬ EventuallyTrueAtZero sysBad
  prefix_closed_classifier_refuted :
    ∀ cert : SentenceSys → Prop,
      Closed (sysPrefixAgree H) cert →
      ¬ ((∀ sys, EventuallyTrueAtZero sys → cert sys) ∧ (∀ sys, cert sys → EventuallyTrueAtZero sys))

/-- **`验 ⊭` Prefix Wall for Infinite-Sentence Revision (`infinite_revision_finite_prefix_wall`):**
For every finite observation window `H`, two countable sentence systems match identically through
stage `H` across all observed sentences `s ≤ H` yet split eventual decidedness at sentence `0`,
refuting every `sysPrefixAgree H`-closed exact classifier via
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem infinite_revision_finite_prefix_wall (H : Nat) : InfRevPrefixWallWitness H :=
  let sysGood := oracleSys (fun k => natEq3 k (2 * H + 1))
  let sysBad := oracleSys (fun _ => false)
  have hAgree : sysPrefixAgree H sysGood sysBad := by
    intro n s hleN hleS
    have hNotTGood : stage3 sysGood n s ≠ .t := by
      intro hT
      match (oracleSys_stage_t_iff _ n s).mp hT with
      | ⟨j, hj, hEq⟩ =>
        have hEqNat : s + j = 2 * H + 1 := natEq3_eq hEq
        have hLt : j < H := Nat.lt_of_lt_of_le hj hleN
        have hTwo : H + H = 2 * H := (Nat.two_mul H).symm
        have hSum : s + j ≤ 2 * H := hTwo ▸ Nat.add_le_add hleS (Nat.le_of_lt hLt)
        exact Nat.not_lt_of_le (Eq.subst (motive := fun z => z ≤ 2 * H) hEqNat hSum)
          (Nat.lt_succ_self (2 * H))
    have hNotTBad : stage3 sysBad n s ≠ .t := by
      intro hT
      match (oracleSys_stage_t_iff _ n s).mp hT with
      | ⟨_, _, hEq⟩ => exact Bool.noConfusion hEq
    cases h1 : stage3 sysGood n s with
    | u =>
      cases h2 : stage3 sysBad n s with
      | u => rfl
      | t => exact False.elim (hNotTBad h2)
      | f => exact False.elim (oracleSys_never_false _ n s h2)
    | t => exact False.elim (hNotTGood h1)
    | f => exact False.elim (oracleSys_never_false _ n s h1)
  have hYes : EventuallyTrueAtZero sysGood :=
    ⟨2 * H + 2, (oracleSys_stage_t_iff _ (2 * H + 2) 0).mpr
      ⟨2 * H + 1, Nat.lt_succ_self (2 * H + 1), (Nat.zero_add (2 * H + 1)).symm ▸ natEq3_refl (2 * H + 1)⟩⟩
  have hNo : ¬ EventuallyTrueAtZero sysBad :=
    fun ⟨n, hn⟩ =>
      match (oracleSys_stage_t_iff _ n 0).mp hn with
      | ⟨_, _, hf⟩ => Bool.noConfusion hf
  ⟨⟨sysGood, sysBad, hAgree, hYes, hNo⟩,
   fun cert hClosed =>
     (agree_refutes_exact_classifier hAgree hYes hNo cert hClosed).2.2⟩

/-! ## 6. Package Master Synthesis (`0` Axioms) -/

/-- Named synthesis witness closing `08-METHOD.md` `## Open` Item: revision with an undecided value
over infinitely many sentences (`[]` axioms). -/
structure InfiniteSentenceRevisionWitness : Prop where
  omega_least_fixed :
    ∀ (sys : SentenceSys) (v : Nat → Val3), LimitFixed sys v →
      IsFixed3 sys v ∧ (∀ w : Nat → Val3, IsFixed3 sys w → ∀ s : Nat, Le3 (v s) (w s))
  infinite_chain_never_settles_finitely : ∀ N : Nat, ¬ IsFixed3 infChain (stage3 infChain N)
  infinite_chain_reaches_omega :
    LimitFixed infChain parityVal3 ∧ IsFixed3 infChain parityVal3 ∧
      (∀ w : Nat → Val3, IsFixed3 infChain w → ∀ s : Nat, Le3 (parityVal3 s) (w s))
  exact_k_undecided_realized : ∀ K : Nat, ExactKUndecidedFixedWitness K
  inf_liar_chain_undecided : InfLiarChainFixedWitness
  decided_dichotomy_iff_lpo : InfRevDecidedDichotomy ↔ LPO
  undecided_dichotomy_iff_wlpo : InfRevUndecidedDichotomy ↔ WLPO
  global_limit_implies_lpo : (∀ sys : SentenceSys, ∃ v : Nat → Val3, LimitFixed sys v) → LPO
  prefix_wall : ∀ H : Nat, InfRevPrefixWallWitness H

/-- **Master Infinite-Sentence Revision Theorem (`infinite_sentence_revision_synthesis`, `0` axioms):**
Collects all infinite-sentence revision, $\omega$-stage limit fixed-point, non-least separation,
`LPO`/`WLPO` calibration, and `验 ⊭` boundary theorems into a single `0`-axiom witness. -/
theorem infinite_sentence_revision_synthesis : InfiniteSentenceRevisionWitness where
  omega_least_fixed _ _ hLim := omega_limit_is_least_fixed _ hLim
  infinite_chain_never_settles_finitely := infChain_never_settles_finitely
  infinite_chain_reaches_omega := infChain_omega_limit_least_fixed
  exact_k_undecided_realized := exact_k_undecided_fixed_point
  inf_liar_chain_undecided := infLiarChain_every_fixed_leaves_infinitely_many_undecided
  decided_dichotomy_iff_lpo := infinite_revision_decided_dichotomy_iff_lpo
  undecided_dichotomy_iff_wlpo := infinite_revision_undecided_dichotomy_iff_wlpo
  global_limit_implies_lpo := every_system_has_omega_limit_valuation_implies_lpo
  prefix_wall := infinite_revision_finite_prefix_wall

end InfiniteSentenceRevision
end MetamathematicalMinimalBasis
