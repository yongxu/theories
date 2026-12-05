import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import ProjectionAudit.Core

/-!
Module 1, Row CB4. A formula gives a split-witness protocol of the same
binary depth and leaf count. Conversely, on two nonempty finite lists a
protocol gives a separating formula by pruning empty branches. Negation swaps
player roles. The empty-rectangle counterexample explains the nonemptiness
premises for the constant-free grammar.

One-coordinate edges bound arbitrary De Morgan formulas. The parity witnesses
have quadratic leaf cost. Under block substitution, balanced fibers multiply
the edge bound, while the full sets for XOR₂ composed with AND₂ give a strict
gap. The universal relation has a separate diagonal-count lower bound.
Throughout, words are compared coordinatewise.
-/

namespace CompositionalDepth

abbrev Word (n : Nat) := Fin n → Bool

def WordEq {n : Nat} (x y : Word n) : Prop := ∀ i, x i = y i

theorem congrBinary {α β γ : Sort _} (f : α → β → γ)
    {a a' : α} {b b' : β} (ha : a = a') (hb : b = b') : f a b = f a' b' :=
  ha ▸ hb ▸ rfl

inductive DeMorganFormula (n : Nat) where
  | var (i : Fin n)
  | negVar (i : Fin n)
  | andF (l r : DeMorganFormula n)
  | orF (l r : DeMorganFormula n)

def DeMorganFormula.eval {n : Nat} : DeMorganFormula n → Word n → Bool
  | .var i, x => x i
  | .negVar i, x => !(x i)
  | .andF l r, x => l.eval x && r.eval x
  | .orF l r, x => l.eval x || r.eval x

def DeMorganFormula.depth {n : Nat} : DeMorganFormula n → Nat
  | .var _ | .negVar _ => 0
  | .andF l r | .orF l r => max l.depth r.depth + 1

def DeMorganFormula.leaves {n : Nat} : DeMorganFormula n → Nat
  | .var _ | .negVar _ => 1
  | .andF l r | .orF l r => l.leaves + r.leaves

def DeMorganFormula.negate {n : Nat} : DeMorganFormula n → DeMorganFormula n
  | .var i => .negVar i
  | .negVar i => .var i
  | .andF l r => .orF l.negate r.negate
  | .orF l r => .andF l.negate r.negate

theorem DeMorganFormula.eval_negate {n : Nat} (φ : DeMorganFormula n) (x : Word n) :
    φ.negate.eval x = !(φ.eval x) := by
  induction φ with
  | var i => rfl
  | negVar i => exact (Bool.not_not (x i)).symm
  | andF l r hl hr =>
    change (l.negate.eval x || r.negate.eval x) = !(l.eval x && r.eval x)
    rw [hl, hr]
    cases l.eval x <;> cases r.eval x <;> rfl
  | orF l r hl hr =>
    change (l.negate.eval x && r.negate.eval x) = !(l.eval x || r.eval x)
    rw [hl, hr]
    cases l.eval x <;> cases r.eval x <;> rfl

theorem DeMorganFormula.depth_negate {n : Nat} (φ : DeMorganFormula n) :
    φ.negate.depth = φ.depth := by
  induction φ with
  | var i => rfl
  | negVar i => rfl
  | andF l r hl hr | orF l r hl hr =>
    exact congrArg (· + 1) (congrBinary max hl hr)

theorem DeMorganFormula.leaves_negate {n : Nat} (φ : DeMorganFormula n) :
    φ.negate.leaves = φ.leaves := by
  induction φ with
  | var i => rfl
  | negVar i => rfl
  | andF l r hl hr | orF l r hl hr => exact congrBinary Nat.add hl hr

inductive GenFormula (n : Nat) where
  | var (i : Fin n)
  | notF (f : GenFormula n)
  | andF (l r : GenFormula n)
  | orF (l r : GenFormula n)

def GenFormula.eval {n : Nat} : GenFormula n → Word n → Bool
  | .var i, x => x i
  | .notF f, x => !(f.eval x)
  | .andF l r, x => l.eval x && r.eval x
  | .orF l r, x => l.eval x || r.eval x

def GenFormula.depth {n : Nat} : GenFormula n → Nat
  | .var _ => 0
  | .notF f => f.depth
  | .andF l r | .orF l r => max l.depth r.depth + 1

def GenFormula.leaves {n : Nat} : GenFormula n → Nat
  | .var _ => 1
  | .notF f => f.leaves
  | .andF l r | .orF l r => l.leaves + r.leaves

def GenFormula.toDeMorgan {n : Nat} : GenFormula n → DeMorganFormula n
  | .var i => .var i
  | .notF f => f.toDeMorgan.negate
  | .andF l r => .andF l.toDeMorgan r.toDeMorgan
  | .orF l r => .orF l.toDeMorgan r.toDeMorgan

theorem GenFormula.eval_toDeMorgan {n : Nat} (φ : GenFormula n) (x : Word n) :
    φ.toDeMorgan.eval x = φ.eval x := by
  induction φ with
  | var i => rfl
  | notF f hf => exact (f.toDeMorgan.eval_negate x).trans (congrArg Bool.not hf)
  | andF l r hl hr => exact congrBinary Bool.and hl hr
  | orF l r hl hr => exact congrBinary Bool.or hl hr

theorem GenFormula.depth_toDeMorgan {n : Nat} (φ : GenFormula n) :
    φ.toDeMorgan.depth = φ.depth := by
  induction φ with
  | var i => rfl
  | notF f hf => exact f.toDeMorgan.depth_negate.trans hf
  | andF l r hl hr | orF l r hl hr =>
    exact congrArg (· + 1) (congrBinary max hl hr)

theorem GenFormula.leaves_toDeMorgan {n : Nat} (φ : GenFormula n) :
    φ.toDeMorgan.leaves = φ.leaves := by
  induction φ with
  | var i => rfl
  | notF f hf => exact f.toDeMorgan.leaves_negate.trans hf
  | andF l r hl hr | orF l r hl hr => exact congrBinary Nat.add hl hr

theorem macro_split_witnesses_micro_coord {n : Nat} (f : Word n → Bool)
    (hExt : ∀ x y, WordEq x y → f x = f y) {x y : Word n}
    (hYes : f x = true) (hNo : f y = false) : ∃ i : Fin n, x i ≠ y i := by
  apply ProjectionAudit.exists_diff_fin_coord (fun a b => inferInstance) x y
  intro hEq
  have hClosed : Becoming.Kernel.Modal.Closed WordEq (fun z => f z = true) :=
    fun u hu v huv => (hExt u v huv).symm.trans hu
  exact (Becoming.Kernel.Modal.agree_refutes_closed_cert
    (Agree := WordEq) (PropU := fun z => f z = true) hEq hYes
    (fun hy => Bool.noConfusion (hy.symm.trans hNo)) _ hClosed).2.2
      ⟨fun _ h => h, fun _ h => h⟩

inductive KWProtocol (n : Nat) where
  | leaf (i : Fin n)
  | alice (ask : Word n → Bool) (p0 p1 : KWProtocol n)
  | bob (ask : Word n → Bool) (p0 p1 : KWProtocol n)

def KWProtocol.depth {n : Nat} : KWProtocol n → Nat
  | .leaf _ => 0
  | .alice _ p0 p1 | .bob _ p0 p1 => max p0.depth p1.depth + 1

def KWProtocol.leaves {n : Nat} : KWProtocol n → Nat
  | .leaf _ => 1
  | .alice _ p0 p1 | .bob _ p0 p1 => p0.leaves + p1.leaves

def KWProtocol.run {n : Nat} : KWProtocol n → Word n → Word n → Fin n
  | .leaf i, _, _ => i
  | .alice ask p0 p1, x, y => if ask x then p1.run x y else p0.run x y
  | .bob ask p0 p1, x, y => if ask y then p1.run x y else p0.run x y

def KWProtocol.swap {n : Nat} : KWProtocol n → KWProtocol n
  | .leaf i => .leaf i
  | .alice ask p0 p1 => .bob ask p0.swap p1.swap
  | .bob ask p0 p1 => .alice ask p0.swap p1.swap

def SolvesKWOn {n : Nat} (A B : Word n → Prop) (p : KWProtocol n) : Prop :=
  ∀ x y, A x → B y → x (p.run x y) ≠ y (p.run x y)

def SolvesKW {n : Nat} (f : Word n → Bool) (p : KWProtocol n) : Prop :=
  SolvesKWOn (fun x => f x = true) (fun y => f y = false) p

theorem KWProtocol.run_swap {n : Nat} (p : KWProtocol n) (x y : Word n) :
    p.swap.run x y = p.run y x := by
  induction p with
  | leaf i => rfl
  | alice ask p0 p1 h0 h1 | bob ask p0 p1 h0 h1 =>
    change (if _ then _ else _) = (if _ then _ else _)
    split <;> assumption

theorem KWProtocol.depth_swap {n : Nat} (p : KWProtocol n) :
    p.swap.depth = p.depth := by
  induction p with
  | leaf i => rfl
  | alice ask p0 p1 h0 h1 | bob ask p0 p1 h0 h1 =>
    exact congrArg (· + 1) (congrBinary max h0 h1)

theorem KWProtocol.leaves_swap {n : Nat} (p : KWProtocol n) :
    p.swap.leaves = p.leaves := by
  induction p with
  | leaf i => rfl
  | alice ask p0 p1 h0 h1 | bob ask p0 p1 h0 h1 => exact congrBinary Nat.add h0 h1

theorem kw_swap_dissolves_not {n : Nat} {f : Word n → Bool} {p : KWProtocol n}
    (h : SolvesKW f p) :
    SolvesKW (fun x => !(f x)) p.swap ∧
      p.swap.depth = p.depth ∧ p.swap.leaves = p.leaves := by
  refine ⟨?_, p.depth_swap, p.leaves_swap⟩
  intro x y hx hy
  change (!(f x)) = true at hx
  change (!(f y)) = false at hy
  have hx' : f x = false := (Bool.not_not (f x)).symm.trans (congrArg Bool.not hx)
  have hy' : f y = true := (Bool.not_not (f y)).symm.trans (congrArg Bool.not hy)
  rw [p.run_swap]
  exact fun heq => h y x hy' hx' heq.symm

theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl, rfl⟩

theorem bool_or_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl, rfl⟩

def DeMorganFormula.toProtocol {n : Nat} : DeMorganFormula n → KWProtocol n
  | .var i | .negVar i => .leaf i
  | .andF l r => .bob l.eval l.toProtocol r.toProtocol
  | .orF l r => .alice (fun x => !(l.eval x)) l.toProtocol r.toProtocol

theorem DeMorganFormula.toProtocol_depth {n : Nat} (φ : DeMorganFormula n) :
    φ.toProtocol.depth = φ.depth := by
  induction φ with
  | var i => rfl
  | negVar i => rfl
  | andF l r hl hr | orF l r hl hr =>
    exact congrArg (· + 1) (congrBinary max hl hr)

theorem DeMorganFormula.toProtocol_leaves {n : Nat} (φ : DeMorganFormula n) :
    φ.toProtocol.leaves = φ.leaves := by
  induction φ with
  | var i => rfl
  | negVar i => rfl
  | andF l r hl hr | orF l r hl hr => exact congrBinary Nat.add hl hr

theorem DeMorganFormula.toProtocol_solves {n : Nat} (φ : DeMorganFormula n) :
    SolvesKW φ.eval φ.toProtocol := by
  induction φ with
  | var i =>
    intro x y hx hy heq
    exact Bool.noConfusion (hx.symm.trans (heq.trans hy))
  | negVar i =>
    intro x y hx hy heq
    exact Bool.noConfusion (hx.symm.trans ((congrArg Bool.not heq).trans hy))
  | andF l r hl hr =>
    intro x y hx hy
    obtain ⟨hxl, hxr⟩ := bool_and_true hx
    change x (if l.eval y then r.toProtocol.run x y else l.toProtocol.run x y) ≠
      y (if l.eval y then r.toProtocol.run x y else l.toProtocol.run x y)
    cases hyl : l.eval y with
    | false => exact hl x y hxl hyl
    | true =>
      have hyr : r.eval y = false := by
        change (l.eval y && r.eval y) = false at hy
        rw [hyl] at hy
        exact hy
      exact hr x y hxr hyr
  | orF l r hl hr =>
    intro x y hx hy
    obtain ⟨hyl, hyr⟩ := bool_or_false hy
    change x (if !(l.eval x) then r.toProtocol.run x y else l.toProtocol.run x y) ≠
      y (if !(l.eval x) then r.toProtocol.run x y else l.toProtocol.run x y)
    cases hxl : l.eval x with
    | false =>
      have hxr : r.eval x = true := by
        change (l.eval x || r.eval x) = true at hx
        rw [hxl] at hx
        exact hx
      exact hr x y hxr hyr
    | true => exact hl x y hxl hyl

theorem kw_of_formula {n : Nat} (φ : DeMorganFormula n) (f : Word n → Bool)
    (hCompute : ∀ x, φ.eval x = f x) :
    ∃ p : KWProtocol n, SolvesKW f p ∧ p.depth = φ.depth ∧ p.leaves = φ.leaves :=
  ⟨φ.toProtocol,
    fun x y hx hy => φ.toProtocol_solves x y ((hCompute x).trans hx) ((hCompute y).trans hy),
    φ.toProtocol_depth, φ.toProtocol_leaves⟩

theorem leaves_le_pow_depth {n : Nat} (p : KWProtocol n) : p.leaves ≤ 2 ^ p.depth := by
  induction p with
  | leaf i => exact Nat.le_refl 1
  | alice ask p0 p1 h0 h1 | bob ask p0 p1 h0 h1 =>
    have hl := Nat.le_trans h0 (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Becoming.CoreHelpers.le_natMax_left p0.depth p1.depth))
    have hr := Nat.le_trans h1 (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Becoming.CoreHelpers.le_natMax_right p0.depth p1.depth))
    change p0.leaves + p1.leaves ≤ 2 ^ (max p0.depth p1.depth + 1)
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add hl hr

theorem DeMorganFormula.leaves_le_pow_depth {n : Nat} (φ : DeMorganFormula n) :
    φ.leaves ≤ 2 ^ φ.depth := by
  have h := CompositionalDepth.leaves_le_pow_depth φ.toProtocol
  rw [φ.toProtocol_leaves, φ.toProtocol_depth] at h
  exact h

/-- Every literal fails to accept some word on the full positive side. -/
theorem formula_of_kw_empty_rectangle_obstruction :
    SolvesKWOn (fun _ : Word 1 => True) (fun _ => False) (.leaf ⟨0, by decide⟩) ∧
    ¬ ∃ φ : DeMorganFormula 1,
      (∀ x : Word 1, φ.eval x = true) ∧ φ.depth = 0 := by
  refine ⟨fun _ _ _ h => h.elim, ?_⟩
  intro ⟨φ, hall, hdepth⟩
  cases φ with
  | var i => exact Bool.noConfusion (hall (fun _ => false))
  | negVar i => exact Bool.noConfusion (hall (fun _ => true))
  | andF l r => exact Nat.noConfusion hdepth
  | orF l r => exact Nat.noConfusion hdepth

open Becoming
open Becoming.CoreHelpers (le_natMax_left le_natMax_right natMax_le)

def SolvesKWList {n} (A B : List (Word n)) (p : KWProtocol n) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x (p.run x y) ≠ y (p.run x y)

def Separates {n} (φ : DeMorganFormula n) (A B : List (Word n)) : Prop :=
  (∀ x ∈ A, φ.eval x = true) ∧ (∀ y ∈ B, φ.eval y = false)

def off {α} (ask : α → Bool) (S : List α) := S.filter (fun x => !(ask x))

theorem mem_off {α} {ask : α → Bool} {S : List α} {x : α} :
    x ∈ off ask S ↔ x ∈ S ∧ ask x = false :=
  ⟨fun h => ⟨(ListTests.mem_filter_iff.mp h).1,
      ListTests.not_true_iff.mp (ListTests.mem_filter_iff.mp h).2⟩,
   fun h => ListTests.mem_filter_iff.mpr ⟨h.1, ListTests.not_true_iff.mpr h.2⟩⟩

theorem split_cover {α} (ask : α → Bool) {S : List α} {x : α} (hx : x ∈ S) :
    x ∈ off ask S ∨ x ∈ S.filter ask := by
  cases h : ask x with
  | false => exact .inl (mem_off.mpr ⟨hx,h⟩)
  | true => exact .inr (ListTests.mem_filter_iff.mpr ⟨hx,h⟩)

theorem mem_nonempty {α} {x : α} {S : List α} (h : x ∈ S) : S ≠ [] :=
  fun e => ListTests.not_mem_nil (e ▸ h)

/-- The first list has target bit t, the second its complement. -/
structure Separator {n} (t : Bool) (S T : List (Word n)) (d l : Nat) (H : Prop) where
  formula : DeMorganFormula n
  depth : formula.depth ≤ d
  leaves : formula.leaves ≤ l
  first : H → ∀ x ∈ S, formula.eval x = t
  second : H → ∀ y ∈ T, formula.eval y = !t

def sideGate {n} (t : Bool) (a b : DeMorganFormula n) : DeMorganFormula n :=
  if t then .orF a b else .andF a b

theorem sideGate_left {n} {a b : DeMorganFormula n} {x : Word n} {t}
    (h : a.eval x = t) : (sideGate t a b).eval x = t := by
  cases t <;> unfold sideGate <;> dsimp [DeMorganFormula.eval] <;> rw [h] <;> rfl

theorem sideGate_right {n} {a b : DeMorganFormula n} {x : Word n} {t}
    (h : b.eval x = t) : (sideGate t a b).eval x = t := by
  cases t <;> unfold sideGate <;> dsimp [DeMorganFormula.eval] <;> rw [h] <;> cases a.eval x <;> rfl

theorem sideGate_both {n} {a b : DeMorganFormula n} {x : Word n} {t}
    (ha : a.eval x = !t) (hb : b.eval x = !t) : (sideGate t a b).eval x = !t := by
  cases t <;> unfold sideGate <;> dsimp [DeMorganFormula.eval] <;> rw [ha,hb] <;> rfl

def splitSeparator {n d₀ d₁ l₀ l₁ H} {t : Bool} {S T : List (Word n)}
    (ask : Word n → Bool) (hs : S ≠ [])
    (left : off ask S ≠ [] → Separator t (off ask S) T d₀ l₀ H)
    (right : S.filter ask ≠ [] → Separator t (S.filter ask) T d₁ l₁ H) :
    Separator t S T (max d₀ d₁ + 1) (l₀ + l₁) H := by
  have cover := fun (x : Word n) (hx : x ∈ S) => split_cover ask hx
  have present : ∃ x, x ∈ S := ⟨S.head hs, List.head_mem hs⟩
  if hl : (off ask S).isEmpty = false then
    let a := left (ListTests.isEmpty_false_iff.mp hl)
    if hr : (S.filter ask).isEmpty = false then
      let b := right (ListTests.isEmpty_false_iff.mp hr)
      exact ⟨sideGate t a.formula b.formula,
        by cases t <;> exact Nat.succ_le_succ (natMax_le
          (Nat.le_trans a.depth (le_natMax_left ..)) (Nat.le_trans b.depth (le_natMax_right ..))),
        by cases t <;> exact Nat.add_le_add a.leaves b.leaves,
        fun h x hx => (cover x hx).elim (fun ha => sideGate_left (a.first h x ha))
          (fun hb => sideGate_right (b.first h x hb)),
        fun h y hy => sideGate_both (a.second h y hy) (b.second h y hy)⟩
    else
      exact ⟨a.formula, Nat.le_succ_of_le (Nat.le_trans a.depth (le_natMax_left ..)),
        Nat.le_trans a.leaves (Nat.le_add_right ..),
        fun h x hx => (cover x hx).elim (a.first h x)
          (fun m => (hr (ListTests.isEmpty_false_iff.mpr (mem_nonempty m))).elim), a.second⟩
  else
    have keep : ∀ x ∈ S, x ∈ S.filter ask := fun x hx => (cover x hx).elim
      (fun m => (hl (ListTests.isEmpty_false_iff.mpr (mem_nonempty m))).elim) id
    let b := right (present.elim fun x hx => mem_nonempty (keep x hx))
    exact ⟨b.formula, Nat.le_succ_of_le (Nat.le_trans b.depth (le_natMax_right ..)),
      Nat.le_trans b.leaves (Nat.le_add_left ..), fun h x hx => b.first h x (keep x hx), b.second⟩

theorem same_of_both_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim

def literal {n} (i : Fin n) (b : Bool) : DeMorganFormula n := if b then .var i else .negVar i

theorem literal_yes {n} {i : Fin n} {b} {x : Word n} (h : x i = b) :
    (literal i b).eval x = true := by
  cases b <;> unfold literal <;> dsimp [DeMorganFormula.eval] <;> rw [h] <;> rfl

theorem literal_no {n} {i : Fin n} {b} {x : Word n} (h : b ≠ x i) :
    (literal i b).eval x = false := by
  cases b <;> unfold literal <;> dsimp [DeMorganFormula.eval] <;> cases e : x i <;>
    first | rfl | exact (h e.symm).elim

def synthesize {n} (p : KWProtocol n) (A B : List (Word n)) (hA : A ≠ []) (hB : B ≠ []) :
    Separator true A B p.depth p.leaves (SolvesKWList A B p) := by
  match p with
  | .leaf i =>
    let bit := A.head hA i
    exact ⟨literal i bit, by cases bit <;> exact Nat.le_refl 0,
      by cases bit <;> exact Nat.le_refl 1,
      fun h x hx => literal_yes (same_of_both_ne
        (h x hx (B.head hB) (List.head_mem hB))
        (h (A.head hA) (List.head_mem hA) (B.head hB) (List.head_mem hB))),
      fun h y hy => literal_no (h (A.head hA) (List.head_mem hA) y hy)⟩
  | .alice ask p₀ p₁ =>
    let parts := splitSeparator (t := true) (T := B) (H := SolvesKWList A B (.alice ask p₀ p₁))
      ask hA
      (fun hs => by
        let a := synthesize p₀ (off ask A) B hs hB
        have restrict : SolvesKWList A B (.alice ask p₀ p₁) → SolvesKWList (off ask A) B p₀ := by
          intro h x hx y hy
          obtain ⟨hm, hb⟩ := mem_off.mp hx
          have d := h x hm y hy
          unfold KWProtocol.run at d
          rw [hb] at d
          exact d
        exact ⟨a.formula, a.depth, a.leaves, fun h => a.first (restrict h),
          fun h => a.second (restrict h)⟩)
      (fun hs => by
        let a := synthesize p₁ (A.filter ask) B hs hB
        have restrict : SolvesKWList A B (.alice ask p₀ p₁) → SolvesKWList (A.filter ask) B p₁ := by
          intro h x hx y hy
          obtain ⟨hm, hb⟩ := ListTests.mem_filter_iff.mp hx
          have d := h x hm y hy
          unfold KWProtocol.run at d
          rw [hb] at d
          exact d
        exact ⟨a.formula, a.depth, a.leaves, fun h => a.first (restrict h),
          fun h => a.second (restrict h)⟩)
    exact ⟨parts.formula, parts.depth, parts.leaves, parts.first, parts.second⟩
  | .bob ask p₀ p₁ =>
    let parts := splitSeparator (t := false) (T := A) (H := SolvesKWList A B (.bob ask p₀ p₁))
      ask hB
      (fun hs => by
        let a := synthesize p₀ A (off ask B) hA hs
        have restrict : SolvesKWList A B (.bob ask p₀ p₁) → SolvesKWList A (off ask B) p₀ := by
          intro h x hx y hy
          obtain ⟨hm, hb⟩ := mem_off.mp hy
          have d := h x hx y hm
          unfold KWProtocol.run at d
          rw [hb] at d
          exact d
        exact ⟨a.formula, a.depth, a.leaves, fun h => a.second (restrict h),
          fun h => a.first (restrict h)⟩)
      (fun hs => by
        let a := synthesize p₁ A (B.filter ask) hA hs
        have restrict : SolvesKWList A B (.bob ask p₀ p₁) → SolvesKWList A (B.filter ask) p₁ := by
          intro h x hx y hy
          obtain ⟨hm, hb⟩ := ListTests.mem_filter_iff.mp hy
          have d := h x hx y hm
          unfold KWProtocol.run at d
          rw [hb] at d
          exact d
        exact ⟨a.formula, a.depth, a.leaves, fun h => a.second (restrict h),
          fun h => a.first (restrict h)⟩)
    exact ⟨parts.formula, parts.depth, parts.leaves, parts.second, parts.first⟩

def formulaOfKW {n} (A B : List (Word n)) (p : KWProtocol n) (hA : A ≠ []) (hB : B ≠ []) :=
  (synthesize p A B hA hB).formula

theorem formula_of_kw {n} (A B : List (Word n)) (p : KWProtocol n) (hA : A ≠ []) (hB : B ≠ [])
    (solves : SolvesKWList A B p) :
    let φ := formulaOfKW A B p hA hB
    Separates φ A B ∧ φ.depth ≤ p.depth ∧ φ.leaves ≤ p.leaves :=
  let s := synthesize p A B hA hB
  ⟨⟨s.first solves, s.second solves⟩, s.depth, s.leaves⟩

def consBit {n} (b : Bool) (x : Word n) : Word (n+1)
  | ⟨0,_⟩ => b
  | ⟨j+1,h⟩ => x ⟨j,Nat.lt_of_succ_lt_succ h⟩

def allWords : (n : Nat) → List (Word n)
  | 0 => [fun i => i.elim0]
  | n+1 => (allWords n).map (consBit false) ++ (allWords n).map (consBit true)

theorem allWords_length (n : Nat) : (allWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold allWords
    rw [ListTests.length_append, Becoming.length_map, Becoming.length_map, ih, Nat.pow_succ, Nat.mul_two]

theorem allWords_cover {n} (x : Word n) : ∃ y ∈ allWords n, WordEq y x := by
  induction n with
  | zero => exact ⟨_, .head _, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih (fun j => x j.succ)
    refine ⟨consBit (x ⟨0,Nat.zero_lt_succ n⟩) t, ?_, ?_⟩
    · cases x ⟨0,Nat.zero_lt_succ n⟩ with
      | false => exact ListTests.mem_append_iff.mpr (.inl (ListTests.mem_map_of ht))
      | true => exact ListTests.mem_append_iff.mpr (.inr (ListTests.mem_map_of ht))
    · intro ⟨v,h⟩
      cases v with
      | zero => rfl
      | succ j => exact he ⟨j,Nat.lt_of_succ_lt_succ h⟩

theorem DeMorganFormula.eval_ext {n} (φ : DeMorganFormula n) {x y : Word n} (h : WordEq x y) :
    φ.eval x = φ.eval y := by
  induction φ with
  | var i => exact h i
  | negVar i => exact congrArg Bool.not (h i)
  | andF l r hl hr => exact congrBinary Bool.and hl hr
  | orF l r hl hr => exact congrBinary Bool.or hl hr

/-- Even the complete finite positive list admits a vacuous one-leaf protocol
when the negative list is empty. No depth-zero literal separates these lists. -/
theorem empty_B_counterexample :
    SolvesKWList (allWords 1) [] (.leaf ⟨0, by decide⟩) ∧
    ¬ ∃ φ : DeMorganFormula 1, Separates φ (allWords 1) [] ∧ φ.depth = 0 := by
  refine ⟨(fun _ _ _ h => nomatch h), ?_⟩
  intro ⟨φ,sep,hd⟩
  apply formula_of_kw_empty_rectangle_obstruction.2
  refine ⟨φ,?_,hd⟩
  intro x
  obtain ⟨y,hy,eq⟩ := allWords_cover x
  exact (φ.eval_ext eq).symm.trans (sep.1 y hy)

def onesList {n} (f : Word n → Bool) := (allWords n).filter f
def zerosList {n} (f : Word n → Bool) := off f (allWords n)

theorem formula_of_kw_total {n} (f : Word n → Bool) (p : KWProtocol n) (hp : SolvesKW f p)
    (ext : ∀ x y, WordEq x y → f x = f y) {x₁ x₀} (h₁ : f x₁ = true) (h₀ : f x₀ = false) :
    ∃ φ : DeMorganFormula n, (∀ x, φ.eval x = f x) ∧ φ.depth ≤ p.depth ∧ φ.leaves ≤ p.leaves := by
  obtain ⟨a,ha,ea⟩ := allWords_cover x₁
  obtain ⟨b,hb,eb⟩ := allWords_cover x₀
  have hA : onesList f ≠ [] := mem_nonempty (ListTests.mem_filter_iff.mpr ⟨ha,(ext _ _ ea).trans h₁⟩)
  have hB : zerosList f ≠ [] := mem_nonempty (mem_off.mpr ⟨hb,(ext _ _ eb).trans h₀⟩)
  let φ := formulaOfKW (onesList f) (zerosList f) p hA hB
  obtain ⟨sep,hd,hl⟩ := formula_of_kw _ _ p hA hB
    (fun x hx y hy => hp x y (ListTests.mem_filter_iff.mp hx).2 (mem_off.mp hy).2)
  refine ⟨φ, ?_, hd, hl⟩
  intro x
  obtain ⟨y,hy,he⟩ := allWords_cover x
  apply (φ.eval_ext he).symm.trans
  cases h : f x with
  | true => exact sep.1 y (ListTests.mem_filter_iff.mpr ⟨hy,(ext _ _ he).trans h⟩)
  | false => exact sep.2 y (mem_off.mpr ⟨hy,(ext _ _ he).trans h⟩)

/-! ## Finite rectangles and their edges -/

def ApartList {α} (R : α → α → Prop) : List α → Prop
  | [] => True
  | a :: s => (∀ b ∈ s, R a b) ∧ ApartList R s

def WordNodup {n} := ApartList (fun (x y : Word n) => ¬ WordEq x y)

theorem apart_filter {α} {R : α → α → Prop} (f : α → Bool) {s : List α}
    (hs : ApartList R s) : ApartList R (s.filter f) := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    change ApartList R (match f a with | true => a :: s.filter f | false => s.filter f)
    cases f a with
    | false => exact ih hs.2
    | true => exact ⟨fun b h => hs.1 b (ListTests.mem_filter_iff.mp h).1, ih hs.2⟩

theorem apart_map {α β} {R : α → α → Prop} {Q : β → β → Prop} (f : α → β)
    (hf : ∀ a b, R a b → Q (f a) (f b)) {s} (hs : ApartList R s) : ApartList Q (s.map f) := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    refine ⟨?_, ih hs.2⟩
    intro b hb
    obtain ⟨c,hc,rfl⟩ := ListTests.mem_map_iff.mp hb
    exact hf _ _ (hs.1 c hc)

theorem apart_append {α} {R : α → α → Prop} {s t} (hs : ApartList R s) (ht : ApartList R t)
    (hc : ∀ a ∈ s, ∀ b ∈ t, R a b) : ApartList R (s ++ t) := by
  induction s with
  | nil => exact ht
  | cons a s ih =>
    exact ⟨fun b h => (ListTests.mem_append_iff.mp h).elim (hs.1 b) (hc a (.head _) b),
      ih hs.2 (fun x hx => hc x (.tail _ hx))⟩

theorem allWords_nodup (n : Nat) : WordNodup (allWords n) := by
  induction n with
  | zero => exact ⟨(fun _ h => nomatch h), trivial⟩
  | succ n ih =>
    have side (b : Bool) : WordNodup ((allWords n).map (consBit b)) :=
      apart_map _ (fun _ _ hn he => hn (fun j => he j.succ)) ih
    apply apart_append (side false) (side true)
    intro a ha b hb he
    obtain ⟨x,_,rfl⟩ := ListTests.mem_map_iff.mp ha
    obtain ⟨y,_,rfl⟩ := ListTests.mem_map_iff.mp hb
    exact Bool.noConfusion (he ⟨0,Nat.zero_lt_succ n⟩)

theorem split_length {α} (f : α → Bool) (s : List α) :
    (off f s).length + (s.filter f).length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (match !(f a) with | true => a :: off f s | false => off f s).length +
      (match f a with | true => a :: s.filter f | false => s.filter f).length = s.length + 1
    cases f a with
    | false => exact (Nat.succ_add ..).trans (congrArg Nat.succ ih)
    | true => exact congrArg Nat.succ ih

theorem concentrated_length {n} {s : List (Word n)} (hs : WordNodup s)
    (h : ∀ x ∈ s, ∀ y ∈ s, WordEq x y) : s.length ≤ 1 := by
  cases s with
  | nil => exact Nat.zero_le _
  | cons a s =>
    cases s with
    | nil => exact Nat.le_refl _
    | cons b s => exact (hs.1 b (.head _) (h a (.head _) b (.tail _ (.head _)))).elim

def SolvesUniv (n : Nat) (p : KWProtocol n) : Prop :=
  ∀ (x y : Word n), (∃ i, x i ≠ y i) → x (p.run x y) ≠ y (p.run x y)

/-- Follow both copies of each diagonal input together. A leaf retains at most
one word of each bit value, since their cross pair also reaches that leaf. -/
theorem univ_diagonal_count {n} (p : KWProtocol n) (s : List (Word n)) (hs : WordNodup s)
    (h : ∀ x ∈ s, ∀ y ∈ s, (∃ i, x i ≠ y i) → x (p.run x y) ≠ y (p.run x y)) :
    s.length ≤ 2 * p.leaves := by
  induction p generalizing s with
  | leaf i =>
    have agree {x y} (hx : x ∈ s) (hy : y ∈ s) (he : x i = y i) : WordEq x y := by
      intro j
      cases decEq (x j) (y j) with
      | isTrue e => exact e
      | isFalse ne => exact (h x hx y hy ⟨j,ne⟩ he).elim
    let f := fun x : Word n => x i
    have one₀ := concentrated_length (apart_filter (fun x => !(f x)) hs)
      (fun _ hx _ hy => agree (mem_off.mp hx).1 (mem_off.mp hy).1
        ((mem_off.mp hx).2.trans (mem_off.mp hy).2.symm))
    have one₁ := concentrated_length (apart_filter f hs)
      (fun _ hx _ hy => agree (ListTests.mem_filter_iff.mp hx).1 (ListTests.mem_filter_iff.mp hy).1
        ((ListTests.mem_filter_iff.mp hx).2.trans (ListTests.mem_filter_iff.mp hy).2.symm))
    exact (split_length f s) ▸ (Nat.add_le_add one₀ one₁ : (off f s).length + (s.filter f).length ≤ 1+1)
  | alice ask p q ih iq | bob ask p q ih iq =>
    have left := ih (off ask s) (apart_filter _ hs) (by
      intro x hx y hy hd
      have e := h x (mem_off.mp hx).1 y (mem_off.mp hy).1 hd
      unfold KWProtocol.run at e
      first | rw [(mem_off.mp hx).2] at e | rw [(mem_off.mp hy).2] at e
      exact e)
    have right := iq (s.filter ask) (apart_filter _ hs) (by
      intro x hx y hy hd
      have e := h x (ListTests.mem_filter_iff.mp hx).1 y (ListTests.mem_filter_iff.mp hy).1 hd
      unfold KWProtocol.run at e
      first | rw [(ListTests.mem_filter_iff.mp hx).2] at e | rw [(ListTests.mem_filter_iff.mp hy).2] at e
      exact e)
    change s.length ≤ 2 * (p.leaves + q.leaves)
    rw [Nat.mul_add, ← split_length ask s]
    exact Nat.add_le_add left right

theorem univ_leaves_lower_bound {n} {p : KWProtocol n} (h : SolvesUniv n p) : 2^n ≤ 2*p.leaves :=
  allWords_length n ▸ univ_diagonal_count p _ (allWords_nodup n) (fun x _ y _ => h x y)

theorem two_pow_reflects_le {a b : Nat} (h : 2^a ≤ 2^b) : a ≤ b := by
  cases Nat.decLe a b with
  | isTrue e => exact e
  | isFalse e =>
    have twice : 2^b < 2^b + 2^b := Nat.lt_add_of_pos_right (Naturals.two_pow_pos b)
    have step : 2^b < 2^(b+1) := by rw [Nat.pow_succ, Nat.mul_two]; exact twice
    exact (Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le step
      (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge e)))).elim

theorem univ_depth_lower_bound {n} {p : KWProtocol n} (h : SolvesUniv n p) : n ≤ p.depth+1 := by
  apply two_pow_reflects_le
  rw [Nat.pow_succ, Nat.mul_comm (2^p.depth)]
  exact Nat.le_trans (univ_leaves_lower_bound h) (Nat.mul_le_mul_left 2 (leaves_le_pow_depth p))

theorem univ_compose_additive_depth {m k} {p : KWProtocol (m*k)} (h : SolvesUniv (m*k) p) :
    2^(m*k) ≤ 2*p.leaves ∧ m*k ≤ p.depth+1 :=
  ⟨univ_leaves_lower_bound h, univ_depth_lower_bound h⟩

def headBit {n} (x : Word (n+1)) := x ⟨0,Nat.zero_lt_succ n⟩
def tailWord {n} (x : Word (n+1)) : Word n := fun i => x i.succ

def wordDist : {n : Nat} → Word n → Word n → Nat
  | 0, _, _ => 0
  | _+1, x, y => (if headBit x = headBit y then 0 else 1) + wordDist (tailWord x) (tailWord y)

def HammingOne {n} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def isHammingOne {n} (x y : Word n) (i : Fin n) : Bool :=
  decide (x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)

theorem isHammingOne_spec {n} (x y : Word n) (i : Fin n) :
    isHammingOne x y i = true ↔ HammingOne x y i := ListTests.decide_true_iff

theorem wordDist_zero {n} (x y : Word n) : wordDist x y = 0 ↔ WordEq x y := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ n ih =>
    unfold wordDist
    split
    next e =>
      rw [Nat.zero_add]
      exact ⟨fun h j => match j with
        | ⟨0,_⟩ => e
        | ⟨k+1,hk⟩ => (ih _ _).mp h ⟨k,Nat.lt_of_succ_lt_succ hk⟩,
        fun h => (ih _ _).mpr (fun i => h i.succ)⟩
    next ne =>
      rw [Nat.add_comm 1]
      exact ⟨fun h => (Nat.noConfusion h), fun h => (ne (h ⟨0,Nat.zero_lt_succ n⟩)).elim⟩

theorem wordDist_symm {n} (x y : Word n) : wordDist x y = wordDist y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold wordDist
    apply congrBinary Nat.add _ (ih _ _)
    cases decEq (headBit x) (headBit y) with
    | isTrue h => rw [if_pos h, if_pos h.symm]
    | isFalse h => rw [if_neg h, if_neg (fun e => h e.symm)]

theorem wordDist_one {n} (x y : Word n) (h : wordDist x y = 1) : ∃ i, HammingOne x y i := by
  induction n with
  | zero => exact Nat.noConfusion h
  | succ n ih =>
    unfold wordDist at h
    split at h
    next e =>
      rw [Nat.zero_add] at h
      obtain ⟨i,hi,rest⟩ := ih _ _ h
      refine ⟨i.succ, hi, ?_⟩
      intro ⟨j,hj⟩ ne
      cases j with
      | zero => exact e
      | succ k => exact rest ⟨k,Nat.lt_of_succ_lt_succ hj⟩ (fun eq => ne (congrArg Fin.succ eq))
    next ne =>
      rw [Nat.add_comm 1] at h
      have ht := (wordDist_zero _ _).mp (Nat.succ.inj h)
      refine ⟨⟨0,Nat.zero_lt_succ n⟩, ne, ?_⟩
      intro ⟨j,hj⟩ hd
      cases j with
      | zero => exact (hd rfl).elim
      | succ k => exact ht ⟨k,Nat.lt_of_succ_lt_succ hj⟩

theorem wordDist_one_iff {n} (x y : Word n) : wordDist x y = 1 ↔ ∃ i, HammingOne x y i := by
  refine ⟨wordDist_one x y, ?_⟩
  intro ⟨i,hi⟩
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨v,hv⟩ := i
    cases v with
    | zero =>
      have ht : WordEq (tailWord x) (tailWord y) :=
        fun j => hi.2 j.succ (fun h => Nat.noConfusion (congrArg Fin.val h))
      have ne : headBit x ≠ headBit y := hi.1
      rw [wordDist,if_neg ne,(wordDist_zero _ _).mpr ht]
    | succ v =>
      let j : Fin n := ⟨v,Nat.lt_of_succ_lt_succ hv⟩
      have eq : headBit x = headBit y :=
        hi.2 ⟨0,Nat.zero_lt_succ n⟩ (fun h => Nat.noConfusion (congrArg Fin.val h))
      rw [wordDist,if_pos eq,Nat.zero_add]
      exact ih (tailWord x) (tailWord y) j ⟨hi.1,fun t ne => hi.2 t.succ (fun e =>
        ne (Fin.eq_of_val_eq (Nat.succ.inj (congrArg Fin.val e))))⟩

def unitEdge {n} (x y : Word n) : Nat := if wordDist x y = 1 then 1 else 0

def rectangleSum {α β : Type} (A : List α) (B : List β) (w : α → β → Nat) :=
  total A (fun a => total B (w a))

def crossEdges {n} (A B : List (Word n)) := rectangleSum A B unitEdge

theorem total_on {α : Type} {s : List α} {f g : α → Nat}
    (h : ∀ x ∈ s, f x = g x) : total s f = total s g := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrBinary Nat.add (h a (.head _)) (ih (fun x hx => h x (.tail _ hx)))

theorem total_add {α : Type} (s : List α) (f g : α → Nat) :
    total s (fun x => f x + g x) = total s f + total s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (f a + g a) + total s _ = (f a + total s f) + (g a + total s g)
    rw [ih, Nat.add_assoc, ← Nat.add_assoc (g a), Nat.add_comm (g a) (total s f)]
    conv => congr <;> simp only [Nat.add_comm, Nat.add_left_comm]

theorem total_const {α : Type} (s : List α) (k : Nat) : total s (fun _ => k) = s.length * k := by
  induction s with
  | nil => exact (Nat.zero_mul k).symm
  | cons a s ih => exact (congrArg (k + ·) ih).trans ((Nat.add_comm ..).trans (Nat.succ_mul ..).symm)

theorem total_exchange {α β : Type} (A : List α) (B : List β) (w : α → β → Nat) :
    rectangleSum A B w = rectangleSum B A (fun y x => w x y) := by
  induction A with
  | nil => exact (total_const B 0).symm
  | cons a A ih =>
    change total B (w a) + rectangleSum A B w = total B (fun y => w a y + total A (fun x => w x y))
    rw [total_add, ih]
    rfl

theorem crossEdges_symm {n} (A B : List (Word n)) : crossEdges A B = crossEdges B A :=
  (total_exchange A B unitEdge).trans (total_on (fun y _ => total_on (fun x _ =>
    congrArg (fun d => if d = 1 then 1 else 0) (wordDist_symm x y))))

theorem total_split {α : Type} (ask : α → Bool) (s : List α) (w : α → Nat) :
    total (off ask s) w + total (s.filter ask) w = total s w := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change total (match !(ask a) with | true => a :: off ask s | false => off ask s) w +
      total (match ask a with | true => a :: s.filter ask | false => s.filter ask) w = w a + total s w
    cases ask a with
    | false => exact (Nat.add_assoc ..).trans (congrArg (w a + ·) ih)
    | true =>
      change total (off ask s) w + (w a + total (s.filter ask) w) = _
      rw [Nat.add_left_comm, ih]

theorem row_at_most_one {n} (x : Word n) (i : Fin n) (s : List (Word n))
    (hs : WordNodup s) (diff : ∀ y ∈ s, x i ≠ y i) : total s (unitEdge x) ≤ 1 := by
  have unique {y z} (hy : y ∈ s) (hz : z ∈ s) (ey : wordDist x y = 1) (ez : wordDist x z = 1) :
      WordEq y z := by
    obtain ⟨j,_,oy⟩ := wordDist_one _ _ ey
    obtain ⟨k,_,oz⟩ := wordDist_one _ _ ez
    have same {v : Fin n} (e : ¬ i ≠ v) : i = v := by
      cases decEq i v with
      | isTrue h => exact h
      | isFalse h => exact (e h).elim
    have ej := same (fun ne => diff y hy (oy i ne))
    have ek := same (fun ne => diff z hz (oz i ne))
    intro u
    cases decEq u i with
    | isTrue h => exact h ▸ same_of_both_ne (Ne.symm (diff y hy)) (Ne.symm (diff z hz))
    | isFalse h => exact (oy u (fun e => h (e.trans ej.symm))).symm.trans (oz u (fun e => h (e.trans ek.symm)))
  clear diff
  induction s with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    change unitEdge x a + total s (unitEdge x) ≤ 1
    unfold unitEdge
    split
    next ea =>
      have zero := Becoming.total_eq_zero (q := unitEdge x) (as := s) (by
        intro b hb
        exact if_neg (fun eb => hs.1 b hb (unique (.head _) (.tail _ hb) ea eb)))
      change 1 + total s (unitEdge x) ≤ 1
      rw [zero]
      exact Nat.le_refl 1
    next _ =>
      rw [Nat.zero_add]
      exact ih hs.2 (fun hx hz => unique (.tail _ hx) (.tail _ hz))

theorem leaf_edge_count {n} (A B : List (Word n)) (i : Fin n) (hB : WordNodup B)
    (diff : ∀ x ∈ A, ∀ y ∈ B, x i ≠ y i) : crossEdges A B ≤ A.length := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons a A ih =>
    have step := Nat.add_le_add (row_at_most_one a i B hB (diff a (.head _)))
      (ih (fun x hx => diff x (.tail _ hx)))
    rw [Nat.one_add] at step
    exact step

theorem square_reflects_le {a b : Nat} (h : a*a ≤ b*b) : a ≤ b := by
  cases Nat.decLe a b with
  | isTrue e => exact e
  | isFalse e =>
    have lt := Nat.lt_of_not_ge e
    exact (Nat.not_lt_of_ge h (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_of_lt lt))
      (Nat.mul_lt_mul_of_pos_right lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)))).elim

theorem twice_product_le_squares (a b : Nat) : a*b + a*b ≤ a*a + b*b := by
  have ordered (x y : Nat) (h : x ≤ y) : x*y+x*y ≤ x*x+y*y := by
    obtain ⟨d,rfl⟩ := Becoming.le_dest h
    have e : x*x+(x+d)*(x+d) = (x*(x+d)+x*(x+d))+d*d := by
      simp only [Nat.mul_add,Becoming.add_mul_split]
      rw [Nat.mul_comm d x]
      conv => congr <;> simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [e]
    exact Nat.le_add_right ..
  cases Nat.le_total a b with
  | inl h => exact ordered _ _ h
  | inr h => rw [Nat.mul_comm a b,Nat.add_comm (a*a)]; exact ordered _ _ h

/-- Integer Cauchy–Schwarz for two child rectangles, without division. -/
theorem merge_squares {u v l r s t : Nat} (hu : u*u ≤ l*s) (hv : v*v ≤ r*t) :
    (u+v)*(u+v) ≤ (l+r)*(s+t) := by
  let a := l*t
  let b := r*s
  have base : (u*v)*(u*v) ≤ a*b := by
    calc
      _ = (u*u)*(v*v) := by conv => congr <;> simp only [Nat.mul_comm, Becoming.mul_turn]
      _ ≤ (l*s)*(r*t) := Nat.mul_le_mul hu hv
      _ = a*b := by dsimp [a,b]; conv => congr <;> simp only [Nat.mul_comm, Becoming.mul_turn]
  have mixed : u*v+u*v ≤ a+b := by
    apply square_reflects_le
    calc
      _ = ((u*v)*(u*v)+(u*v)*(u*v))+((u*v)*(u*v)+(u*v)*(u*v)) := by
        conv => lhs; simp only [Nat.mul_add,Becoming.add_mul_split]
      _ ≤ (a*b+a*b)+(a*b+a*b) := Nat.add_le_add (Nat.add_le_add base base) (Nat.add_le_add base base)
      _ ≤ (a*a+b*b)+(a*b+a*b) := Nat.add_le_add_right (twice_product_le_squares a b) _
      _ = (a+b)*(a+b) := by
        simp only [Nat.mul_add,Becoming.add_mul_split]
        rw [Nat.mul_comm b a]
        conv => congr <;> simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  calc
    _ = (u*u+v*v)+(u*v+u*v) := by
      simp only [Nat.mul_add,Becoming.add_mul_split]
      rw [Nat.mul_comm v u]
      conv => congr <;> simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ ≤ (l*s+r*t)+(a+b) := Nat.add_le_add (Nat.add_le_add hu hv) mixed
    _ = _ := by
      dsimp [a,b]
      simp only [Nat.mul_add,Becoming.add_mul_split]
      conv => congr <;> simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem khrapchenko_leaves_bound {n} (A B : List (Word n)) (p : KWProtocol n)
    (hA : WordNodup A) (hB : WordNodup B) (hp : SolvesKWList A B p) :
    crossEdges A B * crossEdges A B ≤ p.leaves * (A.length * B.length) := by
  induction p generalizing A B with
  | leaf i =>
    have a := leaf_edge_count A B i hB hp
    have b := leaf_edge_count B A i hA (fun y hy x hx => Ne.symm (hp x hx y hy))
    rw [crossEdges_symm B A] at b
    change _ ≤ 1 * _
    rw [Nat.one_mul]
    exact Nat.mul_le_mul a b
  | alice ask p q ih iq =>
    have l := ih (off ask A) B (apart_filter _ hA) hB (by
      intro x hx y hy
      have e := hp x (mem_off.mp hx).1 y hy
      unfold KWProtocol.run at e
      rw [(mem_off.mp hx).2] at e
      exact e)
    have r := iq (A.filter ask) B (apart_filter _ hA) hB (by
      intro x hx y hy
      have e := hp x (ListTests.mem_filter_iff.mp hx).1 y hy
      unfold KWProtocol.run at e
      rw [(ListTests.mem_filter_iff.mp hx).2] at e
      exact e)
    have e : crossEdges (off ask A) B + crossEdges (A.filter ask) B = crossEdges A B :=
      total_split ask A _
    have bound := merge_squares l r
    rw [e, ← Becoming.add_mul_split, split_length] at bound
    exact bound
  | bob ask p q ih iq =>
    have l := ih A (off ask B) hA (apart_filter _ hB) (by
      intro x hx y hy
      have e := hp x hx y (mem_off.mp hy).1
      unfold KWProtocol.run at e
      rw [(mem_off.mp hy).2] at e
      exact e)
    have r := iq A (B.filter ask) hA (apart_filter _ hB) (by
      intro x hx y hy
      have e := hp x hx y (ListTests.mem_filter_iff.mp hy).1
      unfold KWProtocol.run at e
      rw [(ListTests.mem_filter_iff.mp hy).2] at e
      exact e)
    have e : crossEdges A (off ask B) + crossEdges A (B.filter ask) = crossEdges A B := by
      rw [crossEdges_symm A _,crossEdges_symm A _,crossEdges_symm A B]
      exact total_split ask B _
    have bound := merge_squares l r
    rw [e, ← Nat.mul_add, split_length] at bound
    exact bound

theorem khrapchenko_formula_leaves_bound {n} {A B : List (Word n)} (φ : DeMorganFormula n)
    (hA : WordNodup A) (hB : WordNodup B) (h : Separates φ A B) :
    crossEdges A B * crossEdges A B ≤ φ.leaves * (A.length * B.length) := by
  have bound := khrapchenko_leaves_bound A B φ.toProtocol hA hB
    (fun x hx y hy => φ.toProtocol_solves x y (h.1 x hx) (h.2 y hy))
  rw [φ.toProtocol_leaves] at bound
  exact bound

theorem khrapchenko_depth_bound {n} {A B : List (Word n)} (φ : DeMorganFormula n)
    (hA : WordNodup A) (hB : WordNodup B) (h : Separates φ A B) :
    crossEdges A B * crossEdges A B ≤ 2^φ.depth * (A.length * B.length) :=
  Nat.le_trans (khrapchenko_formula_leaves_bound φ hA hB h) (Nat.mul_le_mul_right _ φ.leaves_le_pow_depth)

theorem khrapchenko_protocol_depth_bound {n} {A B : List (Word n)} (p : KWProtocol n)
    (hA : WordNodup A) (hB : WordNodup B) (h : SolvesKWList A B p) :
    crossEdges A B * crossEdges A B ≤ 2^p.depth * (A.length * B.length) :=
  Nat.le_trans (khrapchenko_leaves_bound A B p hA hB h) (Nat.mul_le_mul_right _ (leaves_le_pow_depth p))

theorem total_append {α : Type} (s t : List α) (f : α → Nat) :
    total (s++t) f = total s f + total t f := by
  induction s with
  | nil => exact (Nat.zero_add _).symm
  | cons a s ih => exact (congrArg (f a + ·) ih).trans (Nat.add_assoc ..).symm

theorem total_map {α β : Type} (g : α → β) (s : List α) (f : β → Nat) :
    total (s.map g) f = total s (fun x => f (g x)) := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg (f (g a) + ·) ih

def parity : (n : Nat) → Word n → Bool
  | 0, _ => false
  | n+1, x => if headBit x then !(parity n (tailWord x)) else parity n (tailWord x)

def paritySide : (n : Nat) → Bool → List (Word n)
  | 0, b => if b then [] else [fun i => i.elim0]
  | n+1, b => (paritySide n b).map (consBit false) ++ (paritySide n (!b)).map (consBit true)

def parityOnes (n : Nat) := paritySide n true
def parityZeros (n : Nat) := paritySide n false

theorem paritySide_label {n b} {x : Word n} (hx : x ∈ paritySide n b) : parity n x = b := by
  induction n generalizing b with
  | zero => cases b with
    | false => rfl
    | true => exact absurd hx ListTests.not_mem_nil
  | succ n ih =>
    cases ListTests.mem_append_iff.mp hx with
    | inl h =>
      obtain ⟨y,hy,rfl⟩ := ListTests.mem_map_iff.mp h
      exact ih hy
    | inr h =>
      obtain ⟨y,hy,rfl⟩ := ListTests.mem_map_iff.mp h
      exact (congrArg Bool.not (ih hy)).trans (Bool.not_not b)

theorem paritySide_nodup (n : Nat) (b : Bool) : WordNodup (paritySide n b) := by
  induction n generalizing b with
  | zero =>
    cases b with
    | false => exact ⟨(fun _ h => nomatch h), trivial⟩
    | true => trivial
  | succ n ih =>
    apply apart_append (apart_map _ (fun _ _ hn he => hn (fun j => he j.succ)) (ih b))
      (apart_map _ (fun _ _ hn he => hn (fun j => he j.succ)) (ih (!b)))
    intro x hx y hy same
    obtain ⟨_,_,rfl⟩ := ListTests.mem_map_iff.mp hx
    obtain ⟨_,_,rfl⟩ := ListTests.mem_map_iff.mp hy
    exact Bool.noConfusion (same ⟨0,Nat.zero_lt_succ n⟩)

theorem paritySide_length (n : Nat) (b : Bool) : (paritySide (n+1) b).length = 2^n := by
  induction n generalizing b with
  | zero => cases b <;> rfl
  | succ n ih =>
    unfold paritySide
    rw [ListTests.length_append,Becoming.length_map,Becoming.length_map,ih,ih,Nat.pow_succ,Nat.mul_two]

def hit (d k : Nat) : Nat := if d = k then 1 else 0

def shell {n} (x : Word n) (s : List (Word n)) (k : Nat) := total s (fun y => hit (wordDist x y) k)

theorem shell_consBit {n} (x : Word (n+1)) (b : Bool) (s : List (Word n)) (k : Nat) :
    shell x (s.map (consBit b)) k =
      if headBit x = b then shell (tailWord x) s k else
        match k with | 0 => 0 | j+1 => shell (tailWord x) s j := by
  unfold shell
  rw [total_map]
  split
  next eq =>
    apply total_on
    intro y _
    change hit ((if headBit x = b then 0 else 1) + _) k = _
    rw [if_pos eq,Nat.zero_add]
    rfl
  next ne =>
    cases k with
    | zero =>
      apply Becoming.total_eq_zero
      intro y _
      change hit ((if headBit x = b then 0 else 1) + _) 0 = 0
      rw [if_neg ne,Nat.one_add]
      rfl
    | succ j =>
      apply total_on
      intro y _
      change hit ((if headBit x = b then 0 else 1) + _) (j+1) = _
      rw [if_neg ne,Nat.one_add]
      change hit (wordDist (tailWord x) y).succ j.succ = hit (wordDist (tailWord x) y) j
      unfold hit
      cases decEq (wordDist (tailWord x) y) j with
      | isTrue e => rw [if_pos e,if_pos (congrArg Nat.succ e)]
      | isFalse e => rw [if_neg e,if_neg (fun h => e (Nat.succ.inj h))]

theorem parity_shells {n} (x : Word n) (b : Bool) :
    shell x (paritySide n b) 0 = (if parity n x = b then 1 else 0) ∧
    shell x (paritySide n b) 1 = (if parity n x = b then 0 else n) := by
  induction n generalizing b with
  | zero => cases b <;> exact ⟨rfl,rfl⟩
  | succ n ih =>
    have step (k : Nat) : shell x (paritySide (n+1) b) k =
        shell x ((paritySide n b).map (consBit false)) k +
        shell x ((paritySide n (!b)).map (consBit true)) k := total_append ..
    rw [step,step,shell_consBit,shell_consBit,shell_consBit,shell_consBit]
    unfold parity
    cases headBit x <;> cases b <;> dsimp (config := { decide := true }) only [Bool.not] <;>
      repeat first | rw [(ih _ _).1] | rw [(ih _ _).2]
    all_goals cases parity n (tailWord x) <;>
      first | exact ⟨rfl,rfl⟩ | exact ⟨rfl,Nat.one_add _⟩ | exact ⟨Nat.zero_add _,rfl⟩ |
        exact ⟨rfl,Nat.zero_add _⟩

theorem parity_crossEdges (n : Nat) :
    crossEdges (parityOnes (n+1)) (parityZeros (n+1)) = (n+1) * 2^n := by
  calc
    _ = total (parityOnes (n+1)) (fun _ => n+1) := by
      apply total_on
      intro x hx
      have e := (parity_shells x false).2
      rw [paritySide_label hx] at e
      exact e
    _ = _ := (total_const _ _).trans ((congrArg (· * (n+1)) (paritySide_length n true)).trans (Nat.mul_comm ..))

theorem parity_formula_leaves_quadratic {n} (hn : 1 ≤ n) (φ : DeMorganFormula n)
    (compute : ∀ x, φ.eval x = parity n x) : n*n ≤ φ.leaves ∧ n*n ≤ 2^φ.depth := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero _ hn).elim
  | succ n =>
    have bound := khrapchenko_formula_leaves_bound φ (paritySide_nodup (n+1) true)
      (paritySide_nodup (n+1) false) ⟨fun x hx => (compute x).trans (paritySide_label hx),
        fun y hy => (compute y).trans (paritySide_label hy)⟩
    change crossEdges (parityOnes _) (parityZeros _) * crossEdges (parityOnes _) (parityZeros _) ≤ _ at bound
    rw [parity_crossEdges,paritySide_length,paritySide_length,Naturals.mul_mul_mul_comm] at bound
    have h := Nat.le_of_mul_le_mul_right bound (Nat.mul_pos (Naturals.two_pow_pos n) (Naturals.two_pow_pos n))
    exact ⟨h,Nat.le_trans h φ.leaves_le_pow_depth⟩

theorem gen_parity_formula_leaves_quadratic {n} (hn : 1 ≤ n) (φ : GenFormula n)
    (compute : ∀ x, φ.eval x = parity n x) : n*n ≤ φ.leaves ∧ n*n ≤ 2^φ.depth := by
  have bound := parity_formula_leaves_quadratic hn φ.toDeMorgan (fun x => (φ.eval_toDeMorgan x).trans (compute x))
  rw [φ.leaves_toDeMorgan,φ.depth_toDeMorgan] at bound
  exact bound

/-! ## Block substitution -/

def prefixIndex (r : Nat) : {k : Nat} → Fin k → Fin (r+k)
  | _+1, ⟨0,_⟩ => ⟨0,Nat.zero_lt_succ _⟩
  | _+1, ⟨j+1,h⟩ => (prefixIndex r ⟨j,Nat.lt_of_succ_lt_succ h⟩).succ

def suffixIndex {r : Nat} : (k : Nat) → Fin r → Fin (r+k)
  | 0, i => i
  | k+1, i => (suffixIndex k i).succ

def joinWord {r} : {k : Nat} → Word k → Word r → Word (r+k)
  | 0, _, y => y
  | k+1, x, y => consBit (headBit x) (joinWord (k := k) (tailWord x) y)

def blockIndex {k} : {m : Nat} → Fin m → Fin k → Fin (k*m)
  | m+1, ⟨0,_⟩, i => prefixIndex (k*m) i
  | m+1, ⟨j+1,h⟩, i => suffixIndex k (blockIndex (m := m) ⟨j,Nat.lt_of_succ_lt_succ h⟩ i)

def blockWord {m k} (x : Word (k*m)) (j : Fin m) : Word k := fun i => x (blockIndex j i)

def composeWord {k} : {m : Nat} → (Fin m → Word k) → Word (k*m)
  | 0, _ => fun i => i.elim0
  | m+1, x => joinWord (x ⟨0,Nat.zero_lt_succ m⟩) (composeWord (fun j => x j.succ))

def macroWord {k m} (g : Word k → Bool) (x : Word (k*m)) : Word m := fun j => g (blockWord x j)

def composeFn {k m} (f : Word m → Bool) (g : Word k → Bool) (x : Word (k*m)) := f (macroWord g x)

theorem solves_ext {n} {f : Word n → Bool} {p : KWProtocol n} (hp : SolvesKW f p) :
    ∀ x y, WordEq x y → f x = f y := by
  intro x y h
  cases ex : f x <;> cases ey : f y
  · rfl
  · exact (hp y x ey ex (h _).symm).elim
  · exact (hp x y ex ey (h _)).elim
  · rfl

def inhabitedList {n} : List (Word n) → List (Word n)
  | [] => [fun _ => false]
  | x :: s => x :: s

theorem inhabitedList_ne_nil {n} (s : List (Word n)) : inhabitedList s ≠ [] := by
  cases s <;> intro h <;> cases h

theorem inhabitedList_of_mem {n} {s : List (Word n)} {x} (hx : x ∈ s) : inhabitedList s = s := by
  cases s with
  | nil => cases hx
  | cons => rfl

def protocolFormula {n} (f : Word n → Bool) (p : KWProtocol n) :=
  synthesize p (inhabitedList (onesList f)) (inhabitedList (zerosList f))
    (inhabitedList_ne_nil _) (inhabitedList_ne_nil _)

theorem protocolFormula_eval {n} {f : Word n → Bool} {p : KWProtocol n} (hp : SolvesKW f p)
    {u v} (hu : f u = true) (hv : f v = false) (x : Word n) :
    (protocolFormula f p).formula.eval x = f x := by
  obtain ⟨a,ha,ea⟩ := allWords_cover u
  obtain ⟨b,hb,eb⟩ := allWords_cover v
  have ma : a ∈ onesList f := ListTests.mem_filter_iff.mpr ⟨ha,(solves_ext hp _ _ ea).trans hu⟩
  have mb : b ∈ zerosList f := mem_off.mpr ⟨hb,(solves_ext hp _ _ eb).trans hv⟩
  have A := inhabitedList_of_mem ma
  have B := inhabitedList_of_mem mb
  have sol : SolvesKWList (inhabitedList (onesList f)) (inhabitedList (zerosList f)) p := by
    rw [A,B]
    exact fun x hx y hy => hp x y (ListTests.mem_filter_iff.mp hx).2 (mem_off.mp hy).2
  obtain ⟨y,hy,he⟩ := allWords_cover x
  apply ((protocolFormula f p).formula.eval_ext he).symm.trans
  cases e : f x with
  | true => apply (protocolFormula f p).first sol; rw [A]; exact ListTests.mem_filter_iff.mpr ⟨hy,(solves_ext hp _ _ he).trans e⟩
  | false => apply (protocolFormula f p).second sol; rw [B]; exact mem_off.mpr ⟨hy,(solves_ext hp _ _ he).trans e⟩

def DeMorganFormula.subst {m r} (σ : Fin m → DeMorganFormula r) : DeMorganFormula m → DeMorganFormula r
  | .var i => σ i
  | .negVar i => (σ i).negate
  | .andF a b => .andF (a.subst σ) (b.subst σ)
  | .orF a b => .orF (a.subst σ) (b.subst σ)

theorem DeMorganFormula.subst_eval {m r} (φ : DeMorganFormula m) (σ : Fin m → DeMorganFormula r) (x : Word r) :
    (φ.subst σ).eval x = φ.eval (fun j => (σ j).eval x) := by
  induction φ with
  | var i => rfl
  | negVar i => exact (σ i).eval_negate x
  | andF a b ha hb => exact congrBinary Bool.and ha hb
  | orF a b ha hb => exact congrBinary Bool.or ha hb

theorem DeMorganFormula.subst_cost {m r d l} (φ : DeMorganFormula m) (σ : Fin m → DeMorganFormula r)
    (hs : ∀ i, (σ i).depth ≤ d ∧ (σ i).leaves ≤ l) :
    (φ.subst σ).depth ≤ φ.depth+d ∧ (φ.subst σ).leaves ≤ φ.leaves*l := by
  induction φ with
  | var i => exact ⟨(Nat.zero_add d).symm ▸ (hs i).1,(Nat.one_mul l).symm ▸ (hs i).2⟩
  | negVar i =>
    change (σ i).negate.depth ≤ 0+d ∧ (σ i).negate.leaves ≤ 1*l
    rw [(σ i).depth_negate,(σ i).leaves_negate,Nat.zero_add,Nat.one_mul]
    exact hs i
  | andF a b ha hb | orF a b ha hb =>
    constructor
    · change max _ _ + 1 ≤ (max a.depth b.depth + 1) + d
      rw [Nat.succ_add]
      exact Nat.succ_le_succ (natMax_le
        (Nat.le_trans ha.1 (Nat.add_le_add_right (le_natMax_left ..) d))
        (Nat.le_trans hb.1 (Nat.add_le_add_right (le_natMax_right ..) d)))
    · change _ ≤ (a.leaves + b.leaves)*l
      rw [Becoming.add_mul_split]
      exact Nat.add_le_add ha.2 hb.2

def blockFormula {m k} (j : Fin m) (φ : DeMorganFormula k) : DeMorganFormula (k*m) :=
  φ.subst (fun i => .var (blockIndex j i))

theorem blockFormula_cost {m k} (j : Fin m) (φ : DeMorganFormula k) :
    (blockFormula j φ).depth ≤ φ.depth ∧ (blockFormula j φ).leaves ≤ φ.leaves := by
  have h := φ.subst_cost (d := 0) (l := 1) (fun i => .var (blockIndex j i))
    (fun _ => ⟨Nat.le_refl 0,Nat.le_refl 1⟩)
  rw [Nat.mul_one] at h
  exact h

def kwCompose {m k} (f : Word m → Bool) (g : Word k → Bool) (pf : KWProtocol m) (pg : KWProtocol k) :=
  ((protocolFormula f pf).formula.subst (fun j => blockFormula j (protocolFormula g pg).formula)).toProtocol

theorem kw_compose_upper {m k} {f : Word m → Bool} {g : Word k → Bool} {pf : KWProtocol m} {pg : KWProtocol k}
    (hf : SolvesKW f pf) (hg : SolvesKW g pg) :
    let p := kwCompose f g pf pg
    SolvesKW (composeFn f g) p ∧ p.depth ≤ pf.depth + pg.depth ∧ p.leaves ≤ pf.leaves * pg.leaves := by
  let outer := protocolFormula f pf
  let inner := protocolFormula g pg
  let σ := fun j : Fin m => blockFormula j inner.formula
  let φ := outer.formula.subst σ
  have cost := outer.formula.subst_cost σ (fun i => blockFormula_cost i inner.formula)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    let i := pf.run (macroWord g x) (macroWord g y)
    have diff := hf (macroWord g x) (macroWord g y) hx hy
    have both : ∃ a b, g a = true ∧ g b = false := by
      change g (blockWord x i) ≠ g (blockWord y i) at diff
      cases e : g (blockWord x i) with
      | true =>
        refine ⟨blockWord x i,blockWord y i,e,?_⟩
        cases h : g (blockWord y i) with
        | false => rfl
        | true => exact (diff (e.trans h.symm)).elim
      | false =>
        refine ⟨blockWord y i,blockWord x i,?_,e⟩
        cases h : g (blockWord y i) with
        | false => exact (diff (e.trans h.symm)).elim
        | true => rfl
    obtain ⟨a,b,ha,hb⟩ := both
    have eval (z : Word (k*m)) : φ.eval z = composeFn f g z :=
      (outer.formula.subst_eval σ z).trans ((outer.formula.eval_ext (y := macroWord g z)
        (fun j => (inner.formula.subst_eval (fun t => .var (blockIndex j t)) z).trans (protocolFormula_eval hg ha hb (blockWord z j)))).trans
        (protocolFormula_eval hf hx hy _))
    exact φ.toProtocol_solves x y ((eval x).trans hx) ((eval y).trans hy)
  · change φ.toProtocol.depth ≤ _
    rw [φ.toProtocol_depth]
    exact Nat.le_trans cost.1 (Nat.add_le_add outer.depth inner.depth)
  · change φ.toProtocol.leaves ≤ _
    rw [φ.toProtocol_leaves]
    exact Nat.le_trans cost.2 (Nat.mul_le_mul outer.leaves inner.leaves)

theorem joinWord_dist {k r} (a b : Word k) (x y : Word r) :
    wordDist (joinWord a x) (joinWord b y) = wordDist a b + wordDist x y := by
  induction k with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change (if headBit a = headBit b then 0 else 1) +
      wordDist (joinWord (tailWord a) x) (joinWord (tailWord b) y) =
      ((if headBit a = headBit b then 0 else 1) + wordDist (tailWord a) (tailWord b)) + _
    rw [ih,Nat.add_assoc]

theorem total_flatMap {α β : Type} (s : List α) (g : α → List β) (w : β → Nat) :
    total (s.flatMap g) w = total s (fun a => total (g a) w) := by
  induction s with
  | nil => rfl
  | cons a s ih => exact (total_append _ _ _).trans (congrArg (total (g a) w + ·) ih)

theorem total_scale {α : Type} (s : List α) (w : α → Nat) (k : Nat) :
    total s (fun x => w x * k) = total s w * k := by
  induction s with
  | nil => exact (Nat.zero_mul k).symm
  | cons a s ih => exact (congrArg (w a*k + ·) ih).trans (Becoming.add_mul_split ..).symm

theorem rectangle_on {α β : Type} {A : List α} {B : List β} {w v : α → β → Nat}
    (h : ∀ a ∈ A, ∀ b ∈ B, w a b = v a b) : rectangleSum A B w = rectangleSum A B v :=
  total_on (fun a ha => total_on (h a ha))

theorem rectangle_scale {α β : Type} (A : List α) (B : List β) (w : α → β → Nat) (k : Nat) :
    rectangleSum A B (fun a b => w a b*k) = rectangleSum A B w * k :=
  (total_on (fun a _ => total_scale B (w a) k)).trans (total_scale A _ k)

theorem rectangle_add {α β : Type} (A : List α) (B : List β) (u v : α → β → Nat) :
    rectangleSum A B (fun a b => u a b+v a b) = rectangleSum A B u + rectangleSum A B v :=
  (total_on (fun a _ => total_add B (u a) (v a))).trans (total_add A _ _)

theorem rectangle_flatMap {α β γ δ : Type} (A : List α) (B : List β) (s : α → List γ) (t : β → List δ)
    (w : γ → δ → Nat) : rectangleSum (A.flatMap s) (B.flatMap t) w =
      rectangleSum A B (fun a b => rectangleSum (s a) (t b) w) := by
  apply (total_flatMap A s _).trans
  apply total_on
  intro a _
  apply (total_on (fun x _ => total_flatMap B t (w x))).trans
  exact total_exchange (s a) B (fun x b => total (t b) (w x))

def productList {α β γ : Type} (f : α → β → γ) (s : List α) (t : List β) :=
  s.flatMap (fun a => t.map (f a))

theorem rectangle_map {α β γ δ : Type} (f : α → γ) (g : β → δ) (A : List α) (B : List β)
    (w : γ → δ → Nat) : rectangleSum (A.map f) (B.map g) w =
      rectangleSum A B (fun a b => w (f a) (g b)) :=
  (total_map f A _).trans (total_on (fun a _ => total_map g B (w (f a))))

theorem rectangle_product {α β γ δ ε ζ : Type} (f : α → γ → ε) (g : β → δ → ζ)
    (A : List α) (B : List β) (C : List γ) (D : List δ) (w : ε → ζ → Nat) :
    rectangleSum (productList f A C) (productList g B D) w =
      rectangleSum A B (fun a b => rectangleSum C D (fun x y => w (f a x) (g b y))) :=
  (rectangle_flatMap A B _ _ w).trans (rectangle_on (fun a _ b _ => rectangle_map (f a) (g b) C D w))

def equalPairs {n} (A B : List (Word n)) := rectangleSum A B (fun x y => hit (wordDist x y) 0)

theorem hit_add_zero (u v : Nat) : hit (u+v) 0 = hit u 0 * hit v 0 := by
  cases u with
  | zero => rw [Nat.zero_add]; exact (Nat.one_mul _).symm
  | succ u => rw [Nat.succ_add]; exact (Nat.zero_mul _).symm

theorem hit_add_one (u v : Nat) : hit (u+v) 1 = hit u 1 * hit v 0 + hit u 0 * hit v 1 := by
  cases u with
  | zero => rw [Nat.zero_add]; change _ = 0 * _ + 1 * _; rw [Nat.zero_mul,Nat.one_mul,Nat.zero_add]
  | succ u =>
    rw [Nat.succ_add]
    cases u with
    | zero =>
      change hit (0+v).succ 1 = 1 * hit v 0 + 0 * hit v 1
      rw [Nat.zero_add,Nat.one_mul,Nat.zero_mul]; cases v <;> rfl
    | succ u =>
      change hit ((u+1)+v).succ 1 = 0 * hit v 0 + 0 * hit v 1
      rw [Nat.succ_add,Nat.zero_mul,Nat.zero_mul]; rfl

theorem rect_left_scale {α β : Type} (A : List α) (B : List β) (k : Nat) (w : α → β → Nat) :
    rectangleSum A B (fun x y => k * w x y) = k * rectangleSum A B w :=
  (rectangle_on (fun x _ y _ => Nat.mul_comm k (w x y))).trans
    ((rectangle_scale A B w k).trans (Nat.mul_comm ..))

theorem join_equalPairs {k r} (A B : List (Word k)) (C D : List (Word r)) :
    equalPairs (productList joinWord A C) (productList joinWord B D) = equalPairs A B * equalPairs C D := by
  apply (rectangle_product joinWord joinWord A B C D _).trans
  apply Eq.trans _ (rectangle_scale A B _ (equalPairs C D))
  apply rectangle_on
  intro a _ b _
  apply Eq.trans _ (rect_left_scale C D (hit (wordDist a b) 0) _)
  apply rectangle_on
  intro x _ y _
  exact (congrArg (fun d => hit d 0) (joinWord_dist a b x y)).trans (hit_add_zero ..)

theorem join_crossEdges {k r} (A B : List (Word k)) (C D : List (Word r)) :
    crossEdges (productList joinWord A C) (productList joinWord B D) =
      crossEdges A B * equalPairs C D + equalPairs A B * crossEdges C D := by
  apply (rectangle_product joinWord joinWord A B C D _).trans
  apply Eq.trans _ ((rectangle_add A B _ _).trans
    (congrBinary Nat.add (rectangle_scale A B unitEdge (equalPairs C D))
      (rectangle_scale A B (fun a b => hit (wordDist a b) 0) (crossEdges C D))))
  apply rectangle_on
  intro a _ b _
  apply Eq.trans _ ((rectangle_add C D _ _).trans
    (congrBinary Nat.add (rect_left_scale C D (unitEdge a b) (fun x y => hit (wordDist x y) 0))
      (rect_left_scale C D (hit (wordDist a b) 0) unitEdge)))
  apply rectangle_on
  intro x _ y _
  exact (congrArg (fun d => hit d 1) (joinWord_dist a b x y)).trans (hit_add_one ..)

theorem equalPairs_self {n} (A : List (Word n)) (hA : WordNodup A) : equalPairs A A = A.length := by
  have one {s : List (Word n)} (hs : WordNodup s) {x} (hx : x ∈ s) :
      shell x s 0 = 1 := by
    induction s with
    | nil => cases hx
    | cons a s ih =>
      cases Becoming.mem_cons_cases hx with
      | inl e =>
        subst x
        have eq := (wordDist_zero a a).mpr (fun _ => rfl)
        have zero := Becoming.total_eq_zero (as := s) (q := fun b => hit (wordDist a b) 0)
          (fun b hb => if_neg (fun h => hs.1 b hb ((wordDist_zero _ _).mp h)))
        change hit (wordDist a a) 0 + total s _ = 1
        rw [zero,eq]; rfl
      | inr m =>
        have neq : wordDist x a ≠ 0 := fun h => hs.1 x m (fun j => ((wordDist_zero _ _).mp h j).symm)
        change hit (wordDist x a) 0 + shell x s 0 = 1
        rw [ih hs.2 m,hit,if_neg neq]
  exact (total_on (fun x hx => one hA (x := x) hx)).trans ((total_const A 1).trans (Nat.mul_one _))

def DisjointWords {n} (A B : List (Word n)) := ∀ x ∈ A, ∀ y ∈ B, ¬ WordEq x y

theorem equalPairs_disjoint {n} {A B : List (Word n)} (h : DisjointWords A B) : equalPairs A B = 0 :=
  Becoming.total_eq_zero (fun x hx => Becoming.total_eq_zero (fun y hy =>
    if_neg (fun e => h x hx y hy ((wordDist_zero _ _).mp e))))

def fiberSide {n} (A B : List (Word n)) (b : Bool) := if b then A else B

def liftFiber {k} (G H : List (Word k)) : {m : Nat} → Word m → List (Word (k*m))
  | 0, _ => [fun i => i.elim0]
  | m+1, w => productList joinWord (fiberSide G H (headBit w)) (liftFiber (m := m) G H (tailWord w))

def liftList {m k} (G H : List (Word k)) (A : List (Word m)) := A.flatMap (liftFiber G H)

theorem flatMap_length {α β : Type} (s : List α) (f : α → List β) :
    (s.flatMap f).length = total s (fun a => (f a).length) := by
  induction s with
  | nil => rfl
  | cons a s ih => exact (ListTests.length_append ..).trans (congrArg ((f a).length+·) ih)

theorem productList_length {α β γ : Type} (f : α → β → γ) (s : List α) (t : List β) :
    (productList f s t).length = s.length*t.length :=
  (flatMap_length s _).trans ((total_on (fun a _ => Becoming.length_map (f a) t)).trans (total_const s t.length))

theorem fiberSide_length {k} {G H : List (Word k)} (balance : G.length = H.length) (b : Bool) :
    (fiberSide G H b).length = G.length := by cases b <;> first | rfl | exact balance.symm

theorem liftFiber_length {k m} {G H : List (Word k)} (balance : G.length = H.length) (x : Word m) :
    (liftFiber G H x).length = G.length^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (productList_length ..).trans ((congrBinary Nat.mul (fiberSide_length balance _) (ih _)).trans
      (Nat.mul_comm ..))

theorem liftList_length {k m} {G H : List (Word k)} (balance : G.length = H.length) (A : List (Word m)) :
    (liftList G H A).length = A.length * G.length^m :=
  (flatMap_length A _).trans ((total_on (fun x _ => liftFiber_length balance x)).trans (total_const ..))

structure BalancedWitness {k} (G H : List (Word k)) : Prop where
  balance : G.length = H.length
  positive : WordNodup G
  negative : WordNodup H
  disjoint : DisjointWords G H

theorem disjointWords_swap {n} {A B : List (Word n)} (h : DisjointWords A B) : DisjointWords B A :=
  fun x hx y hy eq => h y hy x hx (fun i => (eq i).symm)

theorem side_equalPairs {k} {G H : List (Word k)} (w : BalancedWitness G H) (a b : Bool) :
    equalPairs (fiberSide G H a) (fiberSide G H b) = if a = b then G.length else 0 := by
  cases a <;> cases b
  · exact (equalPairs_self H w.negative).trans w.balance.symm
  · exact equalPairs_disjoint (disjointWords_swap w.disjoint)
  · exact equalPairs_disjoint w.disjoint
  · exact equalPairs_self G w.positive

theorem opposite_edges {k} (G H : List (Word k)) {a b : Bool} (h : a ≠ b) :
    crossEdges (fiberSide G H a) (fiberSide G H b) = crossEdges G H := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim | exact crossEdges_symm H G

theorem fiber_equalPairs {k m} {G H : List (Word k)} (w : BalancedWitness G H) (x y : Word m) :
    equalPairs (liftFiber G H x) (liftFiber G H y) =
      if wordDist x y = 0 then G.length^m else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change equalPairs (productList _ _ _) (productList _ _ _) = _
    rw [join_equalPairs,side_equalPairs w,ih,wordDist]
    cases decEq (headBit x) (headBit y) with
    | isTrue he =>
      rw [if_pos he,if_pos he,Nat.zero_add]
      cases Nat.decEq (wordDist (tailWord x) (tailWord y)) 0 with
      | isTrue h => rw [if_pos h,if_pos h]; exact Nat.mul_comm ..
      | isFalse h => rw [if_neg h,if_neg h,Nat.mul_zero]
    | isFalse he =>
      rw [if_neg he,if_neg he,Nat.zero_mul,Nat.one_add,if_neg (fun h => Nat.noConfusion h)]

theorem fiber_crossEdges {k m} {G H : List (Word k)} (w : BalancedWitness G H)
    (x y : Word m) (different : wordDist x y ≠ 0) :
    crossEdges (liftFiber G H x) (liftFiber G H y) =
      unitEdge x y * (G.length^(m-1) * crossEdges G H) := by
  induction m with
  | zero => exact (different rfl).elim
  | succ m ih =>
    change crossEdges (productList _ _ _) (productList _ _ _) = _
    rw [join_crossEdges,side_equalPairs w,fiber_equalPairs w]
    unfold unitEdge
    rw [wordDist]
    cases decEq (headBit x) (headBit y) with
    | isTrue he =>
      rw [if_pos he,if_pos he,Nat.zero_add]
      have tailNe : wordDist (tailWord x) (tailWord y) ≠ 0 := by
        intro e
        apply different
        rw [wordDist,if_pos he,Nat.zero_add,e]
      rw [if_neg tailNe,Nat.mul_zero,Nat.zero_add,ih _ _ tailNe]
      cases m with
      | zero => exact (tailNe rfl).elim
      | succ m =>
        unfold unitEdge
        cases Nat.decEq (wordDist (tailWord x) (tailWord y)) 1 with
        | isTrue h =>
          rw [if_pos h,Nat.one_mul,Nat.one_mul]
          change G.length * (G.length^m * crossEdges G H) = (G.length^m*G.length) * crossEdges G H
          rw [← Becoming.mul_assoc_nat,Nat.mul_comm G.length (G.length^m)]
        | isFalse h => rw [if_neg h,Nat.zero_mul,Nat.zero_mul,Nat.mul_zero]
    | isFalse he =>
      rw [if_neg he,if_neg he,Nat.zero_mul,Nat.add_zero,opposite_edges G H he,Nat.one_add]
      cases h : wordDist (tailWord x) (tailWord y) with
      | zero => exact (Nat.mul_comm ..).trans (Nat.one_mul _).symm
      | succ d => change crossEdges G H * 0 = 0 * _; rw [Nat.zero_mul,Nat.mul_zero]

theorem lift_crossEdges {k m} {G H : List (Word k)} (w : BalancedWitness G H)
    {A B : List (Word m)} (disjoint : DisjointWords A B) :
    crossEdges (liftList G H A) (liftList G H B) =
      crossEdges A B * G.length^(m-1) * crossEdges G H := by
  apply (rectangle_flatMap A B _ _ unitEdge).trans
  apply Eq.trans _ ((rectangle_scale A B unitEdge _).trans (Becoming.mul_assoc_nat ..).symm)
  exact rectangle_on (fun x hx y hy => fiber_crossEdges w x y
    (fun h => disjoint x hx y hy ((wordDist_zero _ _).mp h)))

theorem joinWord_prefix {k r} (a : Word k) (t : Word r) (i : Fin k) :
    joinWord a t (prefixIndex r i) = a i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    obtain ⟨j,h⟩ := i
    cases j with
    | zero => rfl
    | succ j => exact ih (tailWord a) ⟨j,Nat.lt_of_succ_lt_succ h⟩

theorem joinWord_suffix {k r} (a : Word k) (t : Word r) (i : Fin r) :
    joinWord a t (suffixIndex k i) = t i := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (tailWord a)

theorem blockWord_composeWord {k m} (x : Fin m → Word k) (j : Fin m) :
    WordEq (blockWord (composeWord x) j) (x j) := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    obtain ⟨v,hv⟩ := j
    cases v with
    | zero => exact fun i => joinWord_prefix _ _ i
    | succ v =>
      let t : Fin m := ⟨v,Nat.lt_of_succ_lt_succ hv⟩
      exact fun i => (joinWord_suffix _ _ (blockIndex t i)).trans (ih (fun u => x u.succ) t i)

theorem apart_flatMap {α β : Type} {R : α → α → Prop} {Q : β → β → Prop} {s : List α}
    (hs : ApartList R s) (f : α → List β) (each : ∀ a ∈ s, ApartList Q (f a))
    (between : ∀ a b, R a b → ∀ x ∈ f a, ∀ y ∈ f b, Q x y) : ApartList Q (s.flatMap f) := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    apply apart_append (each a (.head _)) (ih hs.2 (fun b hb => each b (.tail _ hb)))
    intro x hx y hy
    obtain ⟨b,hb,hy⟩ := ListTests.mem_flatMap_iff.mp hy
    exact between a b (hs.1 b hb) x hx y hy

theorem product_nodup {k r} {S : List (Word k)} {T : List (Word r)} (hs : WordNodup S)
    (ht : WordNodup T) : WordNodup (productList joinWord S T) := by
  apply apart_flatMap hs
  · intro a _
    exact apart_map _ (fun x y h e => h (fun i => (joinWord_suffix a x i).symm.trans
      ((e (suffixIndex k i)).trans (joinWord_suffix a y i)))) ht
  · intro a b h x hx y hy e
    obtain ⟨u,_,rfl⟩ := ListTests.mem_map_iff.mp hx
    obtain ⟨v,_,rfl⟩ := ListTests.mem_map_iff.mp hy
    exact h (fun i => (joinWord_prefix a u i).symm.trans ((e (prefixIndex r i)).trans (joinWord_prefix b v i)))

theorem liftFiber_nodup {k m} {G H : List (Word k)} (g : WordNodup G) (h : WordNodup H) (a : Word m) :
    WordNodup (liftFiber G H a) := by
  induction m with
  | zero => exact ⟨(fun _ e => nomatch e),trivial⟩
  | succ m ih =>
    apply product_nodup _ (ih (tailWord a))
    cases headBit a <;> assumption

theorem fiber_reads {k m} {G H : List (Word k)} {a : Word m} {x : Word (k*m)} (hx : x ∈ liftFiber G H a)
    (j : Fin m) : ∃ b ∈ fiberSide G H (a j), WordEq (blockWord x j) b := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    obtain ⟨b,hb,hy⟩ := ListTests.mem_flatMap_iff.mp hx
    obtain ⟨y,htail,rfl⟩ := ListTests.mem_map_iff.mp hy
    obtain ⟨v,hv⟩ := j
    cases v with
    | zero => exact ⟨b,hb,fun i => joinWord_prefix b y i⟩
    | succ v =>
      let t : Fin m := ⟨v,Nat.lt_of_succ_lt_succ hv⟩
      obtain ⟨c,hc,ec⟩ := ih (a := tailWord a) htail t
      exact ⟨c,hc,fun i => (joinWord_suffix b y (blockIndex t i)).trans (ec i)⟩

theorem side_bit_unique {k} {G H : List (Word k)} (h : DisjointWords G H) {a b}
    {x y : Word k} (hx : x ∈ fiberSide G H a) (hy : y ∈ fiberSide G H b) (eq : WordEq x y) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (disjointWords_swap h _ hx _ hy eq).elim
  · exact (h _ hx _ hy eq).elim
  · rfl

theorem fiber_unique {k m} {G H : List (Word k)} (h : DisjointWords G H) {a b : Word m} {x y}
    (hx : x ∈ liftFiber G H a) (hy : y ∈ liftFiber G H b) (eq : WordEq x y) : WordEq a b := by
  intro j
  obtain ⟨u,hu,eu⟩ := fiber_reads hx j
  obtain ⟨v,hv,ev⟩ := fiber_reads hy j
  exact side_bit_unique h hu hv (fun i => (eu i).symm.trans ((eq (blockIndex j i)).trans (ev i)))

theorem liftList_nodup {m k} {A : List (Word m)} {G H : List (Word k)}
    (hA : WordNodup A) (w : BalancedWitness G H) : WordNodup (liftList G H A) :=
  apart_flatMap hA _ (fun a _ => liftFiber_nodup w.positive w.negative a)
    (fun _ _ ne _ hx _ hy eq => ne (fiber_unique w.disjoint hx hy eq))

theorem liftList_label {m k} {A : List (Word m)} {G H : List (Word k)}
    {f : Word m → Bool} {g : Word k → Bool} {b : Bool}
    (ef : ∀ x y, WordEq x y → f x = f y) (eg : ∀ x y, WordEq x y → g x = g y)
    (hf : ∀ a ∈ A, f a = b) (hg : ∀ a ∈ G, g a = true) (hh : ∀ a ∈ H, g a = false)
    {z} (hz : z ∈ liftList G H A) : composeFn f g z = b := by
  obtain ⟨x,hx,hw⟩ := ListTests.mem_flatMap_iff.mp hz
  apply Eq.trans _ (hf x hx)
  apply ef
  intro j
  obtain ⟨u,hu,eq⟩ := fiber_reads hw j
  apply (eg _ _ eq).trans
  cases e : x j <;> rw [e] at hu
  · exact hh _ hu
  · exact hg _ hu

/-- Balanced fibers give the edge identity even at zero outer width, where
disjoint outer lists force the edge count to vanish. -/
theorem khrapchenko_balanced_compose_exact {m k} {A B : List (Word m)} {G H : List (Word k)}
    (hA : WordNodup A) (hB : WordNodup B) (outer : DisjointWords A B) (w : BalancedWitness G H) :
    let X := liftList G H A
    let Y := liftList G H B
    WordNodup X ∧ WordNodup Y ∧
      crossEdges X Y = crossEdges A B * G.length^(m-1) * crossEdges G H ∧
      X.length = A.length * G.length^m ∧ Y.length = B.length * H.length^m :=
  ⟨liftList_nodup hA w,liftList_nodup hB w,lift_crossEdges w outer,liftList_length w.balance A,
    (liftList_length w.balance B).trans (congrArg (fun t => B.length*t^m) w.balance)⟩

theorem balanced_khrapchenko_product {m k} {A B : List (Word m)} {G H : List (Word k)}
    (hm : 1 ≤ m) (outer : DisjointWords A B) (w : BalancedWitness G H) :
    let X := liftList G H A
    let Y := liftList G H B
    (crossEdges X Y)^2 * (A.length*B.length*(G.length*H.length)) =
      (crossEdges A B * crossEdges G H)^2 * (X.length*Y.length) := by
  cases m with
  | zero => exact (Nat.not_succ_le_zero _ hm).elim
  | succ n =>
    dsimp only
    rw [lift_crossEdges w outer,liftList_length w.balance,liftList_length w.balance,← w.balance]
    change (crossEdges A B * G.length^n * crossEdges G H)^2 * _ =
      (crossEdges A B * crossEdges G H)^2 * (A.length*(G.length^n*G.length)*(B.length*(G.length^n*G.length)))
    conv => congr <;> simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Becoming.mul_assoc_nat,Nat.mul_comm,Becoming.mul_turn]

/-- The product lower bound in integer form. Positive area permits cancellation
of the lifted rectangle's size, exactly as in the normalized edge bound. -/
theorem balanced_composed_formula_bound {m k} {A B : List (Word m)} {G H : List (Word k)}
    (hm : 1 ≤ m) (hA : WordNodup A) (hB : WordNodup B) (outer : DisjointWords A B)
    (w : BalancedWitness G H) (φ : DeMorganFormula (k*m))
    (sep : Separates φ (liftList G H A) (liftList G H B))
    (area : 0 < (liftList G H A).length * (liftList G H B).length) :
    (crossEdges A B * crossEdges G H)^2 ≤ φ.leaves * (A.length * B.length * (G.length * H.length)) := by
  let den := A.length * B.length * (G.length * H.length)
  let areaXY := (liftList G H A).length * (liftList G H B).length
  have bound := khrapchenko_formula_leaves_bound φ (liftList_nodup hA w) (liftList_nodup hB w) sep
  apply Nat.le_of_mul_le_mul_right (c := areaXY) _ area
  calc
    _ = (crossEdges (liftList G H A) (liftList G H B))^2 * den :=
      (balanced_khrapchenko_product hm outer w).symm
    _ ≤ (φ.leaves * areaXY) * den := by
      rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      exact Nat.mul_le_mul_right den bound
    _ = (φ.leaves * den) * areaXY := Naturals.mul_right_comm ..

def andTwo (x : Word 2) : Bool := headBit x && headBit (tailWord x)

/-- The full truth sets of XOR₂ composed with AND₂ have 16 edges between
6 positive and 10 negative words. The separate edge counts are 4 and 2. -/
theorem unbalanced_xor_and_khrap_gap :
    let f := parity 2
    let g := andTwo
    let X := onesList (composeFn f g)
    let Y := zerosList (composeFn f g)
    let A := onesList f
    let B := zerosList f
    let G := onesList g
    let H := zerosList g
    (crossEdges X Y = 16 ∧ X.length = 6 ∧ Y.length = 10) ∧
    (crossEdges A B = 4 ∧ A.length = 2 ∧ B.length = 2) ∧
    (crossEdges G H = 2 ∧ G.length = 1 ∧ H.length = 3) ∧
    (crossEdges X Y)^2 * (A.length*B.length*(G.length*H.length)) <
      (crossEdges A B * crossEdges G H)^2 * (X.length*Y.length) := by
  exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,by decide⟩

def toggle (a b : Bool) := if a then !b else b

theorem toggle_assoc (a b c : Bool) : toggle a (toggle b c) = toggle (toggle a b) c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem parity_ext {n} {x y : Word n} (h : WordEq x y) : parity n x = parity n y := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrBinary toggle (h ⟨0,Nat.zero_lt_succ n⟩) (ih (fun j => h j.succ))

theorem parity_split {k r} (x : Word (r+k)) :
    parity (r+k) x = toggle (parity k (fun i => x (prefixIndex r i))) (parity r (fun i => x (suffixIndex k i))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (congrArg (toggle (headBit x)) (ih (tailWord x))).trans (toggle_assoc ..)

theorem parity_blocks {m k} (x : Word (k*m)) : parity (k*m) x = composeFn (parity m) (parity k) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (parity_split (k := k) (r := k*m) x).trans (congrArg
      (toggle (parity k (fun i => x (prefixIndex (k*m) i)))) (ih (fun i => x (suffixIndex k i))))

def iterParity (k : Nat) : (t : Nat) → Word (k^t) → Bool
  | 0 => parity 1
  | t+1 => composeFn (parity k) (iterParity k t)

theorem iterParity_eval (k t : Nat) (x : Word (k^t)) : iterParity k t x = parity (k^t) x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (parity_ext (n := k) (x := macroWord (iterParity k t) x) (y := macroWord (parity (k^t)) x)
      (fun j => ih (blockWord x j))).trans (parity_blocks x).symm

theorem parity_iter_compose {k} (hk : 1 ≤ k) (t : Nat) (φ : DeMorganFormula (k^t))
    (compute : ∀ x, φ.eval x = iterParity k t x) :
    (k^t)*(k^t) ≤ φ.leaves ∧ (k^t)*(k^t) ≤ 2^φ.depth := by
  have pos (a : Nat) : 1 ≤ k^a := by
    induction a with
    | zero => exact Nat.le_refl _
    | succ a ih => exact Nat.mul_le_mul ih hk
  exact parity_formula_leaves_quadratic (pos t) φ (fun x => (compute x).trans (iterParity_eval _ _ _))

theorem universal_relation_compose_depth {m k} {p : KWProtocol ((m+1)*(k+1))}
    (sol : SolvesUniv ((m+1)*(k+1)) p) : m+k ≤ p.depth := by
  have h := univ_depth_lower_bound sol
  apply Nat.le_of_succ_le_succ
  apply Nat.le_trans _ h
  rw [Nat.mul_succ,Nat.succ_mul]
  change (m+k).succ ≤ ((m*k+k)+m).succ
  apply Nat.succ_le_succ
  rw [Nat.add_comm m k]
  exact Nat.add_le_add_right (Nat.le_add_left k (m*k)) m

end CompositionalDepth
