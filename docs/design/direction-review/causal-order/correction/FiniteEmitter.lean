import PanelState
import LiveMessages

/-!
# FiniteEmitter: Computable Five-Signal Node Emission and Panel Stepping

Replaces the `Prop`-based `update5` rule with a computable finite-list emitter `emit` and
connects it to `Panel` updates (`receive`, `query`) at every one-step occurrence:
- `emit` inspects `xs.map forget` computably (order- and duplication-independent) and `emit_eq`
  proves `emit xs = update5 (fun m => m ∈ xs)`.
- `Arrivals` relates a finite list of arriving letters to `heard I r d`, `arrivals_exist`
  establishes existence by filtering the five-letter alphabet, and `emit_at` proves
  `emit xs = v d` at any one-step occurrence.
- `receive` and `query` drive `Panel V` from `emit xs`, and `panel_at` shows exact agreement
  with `forward` and `answer` on `B.grow.model`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System

universe u

private def markEq : Mark.{u} → Mark.{u} → Bool
  | .root, .root => true
  | .low, .low => true
  | .plain, .plain => true
  | .marked, .marked => true
  | _, _ => false

private theorem markEq_eq_true (a b : Mark.{u}) : markEq a b = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

private def hasMark : List Mark.{u} → Mark.{u} → Bool
  | [], _ => false
  | x :: xs, m => markEq m x || hasMark xs m

private theorem hasMark_eq_true (ms : List Mark.{u}) (m : Mark.{u}) :
    hasMark ms m = true ↔ m ∈ ms := by
  induction ms with
  | nil =>
    exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons x xs ih =>
    change (markEq m x || hasMark xs m) = true ↔ m ∈ x :: xs
    cases hmx : markEq m x with
    | true =>
      have heq : m = x := (markEq_eq_true m x).mp hmx
      subst heq
      exact ⟨fun _ => List.mem_cons.mpr (Or.inl rfl), fun _ => rfl⟩
    | false =>
      have hne : m ≠ x := fun heq => by
        have ht := (markEq_eq_true m x).mpr heq
        rw [hmx] at ht
        cases ht
      constructor
      · intro h
        exact List.mem_cons.mpr (Or.inr (ih.mp h))
      · intro h
        rcases List.mem_cons.mp h with rfl | hmem
        · exact False.elim (hne rfl)
        · exact ih.mpr hmem

private theorem hasMark_forget_iff (xs : List Letter.{u}) (m : Mark.{u}) :
    hasMark (xs.map forget) m = true ↔ pushed (fun e => e ∈ xs) m :=
  (hasMark_eq_true (xs.map forget) m).trans List.mem_map

private theorem hasMark_forget_false_iff (xs : List Letter.{u}) (m : Mark.{u}) :
    hasMark (xs.map forget) m = false ↔ ¬pushed (fun e => e ∈ xs) m := by
  cases hm : hasMark (xs.map forget) m with
  | false =>
    exact ⟨(fun _ hp => by
      have ht := (hasMark_forget_iff xs m).mpr hp
      rw [hm] at ht
      cases ht), fun _ => rfl⟩
  | true =>
    exact ⟨(fun h => by cases h), fun hnp => False.elim (hnp ((hasMark_forget_iff xs m).mp hm))⟩

/-- Computable five-signal node emitter over a finite list of arriving letters. -/
def emit (xs : List Letter.{u}) : Letter.{u} :=
  let ms := xs.map forget
  let deep := hasMark ms .plain || hasMark ms .marked
  if hasMark ms .low then
    if deep then .mixed else .two
  else if deep then
    .plain
  else if hasMark ms .root then
    .low
  else
    .root

/-- `emit` computes `update5` on the membership predicate of `xs`. -/
theorem emit_eq (xs : List Letter.{u}) : emit xs = update5 (fun m => m ∈ xs) := by
  unfold emit
  dsimp only
  cases hlow : hasMark (xs.map forget) .low with
  | true =>
    have hpLow : pushed (fun m => m ∈ xs) .low := (hasMark_forget_iff xs .low).mp hlow
    have henc : encode (pushed (fun m => m ∈ xs)) = .marked := encode_of_low hpLow
    cases hplain : hasMark (xs.map forget) .plain with
    | true =>
      exact (update5_of_marked_high henc (Or.inl ((hasMark_forget_iff xs .plain).mp hplain))).symm
    | false =>
      cases hmarked : hasMark (xs.map forget) .marked with
      | true =>
        exact (update5_of_marked_high henc (Or.inr ((hasMark_forget_iff xs .marked).mp hmarked))).symm
      | false =>
        have hnp : ¬(pushed (fun m => m ∈ xs) .plain ∨ pushed (fun m => m ∈ xs) .marked) := by
          rintro (h | h)
          · exact (hasMark_forget_false_iff xs .plain).mp hplain h
          · exact (hasMark_forget_false_iff xs .marked).mp hmarked h
        exact (update5_of_marked_low henc hnp).symm
  | false =>
    have hnpLow : ¬pushed (fun m => m ∈ xs) .low := (hasMark_forget_false_iff xs .low).mp hlow
    cases hplain : hasMark (xs.map forget) .plain with
    | true =>
      exact (update5_of_plain
        (encode_of_high hnpLow (Or.inl ((hasMark_forget_iff xs .plain).mp hplain)))).symm
    | false =>
      cases hmarked : hasMark (xs.map forget) .marked with
      | true =>
        exact (update5_of_plain
          (encode_of_high hnpLow (Or.inr ((hasMark_forget_iff xs .marked).mp hmarked)))).symm
      | false =>
        have hnpHigh : ¬(pushed (fun m => m ∈ xs) .plain ∨ pushed (fun m => m ∈ xs) .marked) := by
          rintro (h | h)
          · exact (hasMark_forget_false_iff xs .plain).mp hplain h
          · exact (hasMark_forget_false_iff xs .marked).mp hmarked h
        cases hroot : hasMark (xs.map forget) .root with
        | true =>
          exact (update5_of_low
            (encode_of_root hnpLow hnpHigh ((hasMark_forget_iff xs .root).mp hroot))).symm
        | false =>
          exact (update5_of_root
            (encode_of_empty hnpLow hnpHigh ((hasMark_forget_false_iff xs .root).mp hroot))).symm

/-- A finite list `xs` matches the messages heard at `d` from record `r` along feed `I`. -/
def Arrivals {S E : Type u} {D : System S} {H : Presentation D E}
    (I : Feed H) (r : E → Letter.{u} → Prop) (d : E) (xs : List Letter.{u}) : Prop :=
  ∀ m, m ∈ xs ↔ heard I r d m

private theorem list_filter_prop {α : Type u} (p : α → Prop) (l : List α) :
    ∃ xs : List α, ∀ m, m ∈ xs ↔ m ∈ l ∧ p m := by
  induction l with
  | nil =>
    exact ⟨[], fun _ => ⟨(fun h => by cases h), (fun h => by cases h.1)⟩⟩
  | cons a as ih =>
    rcases ih with ⟨xs, hxs⟩
    by_cases ha : p a
    · refine ⟨a :: xs, fun m => ?_⟩
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact ⟨List.mem_cons.mpr (Or.inl rfl), ha⟩
        · rcases (hxs m).mp hmem with ⟨has, hpm⟩
          exact ⟨List.mem_cons.mpr (Or.inr has), hpm⟩
      · rintro ⟨hm, hpm⟩
        rcases List.mem_cons.mp hm with rfl | has
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr ((hxs m).mpr ⟨has, hpm⟩))
    · refine ⟨xs, fun m => ?_⟩
      constructor
      · intro hm
        rcases (hxs m).mp hm with ⟨has, hpm⟩
        exact ⟨List.mem_cons.mpr (Or.inr has), hpm⟩
      · rintro ⟨hm, hpm⟩
        rcases List.mem_cons.mp hm with rfl | has
        · exact False.elim (ha hpm)
        · exact (hxs m).mpr ⟨has, hpm⟩

/-- Every heard set of `Letter` messages is represented by some finite list `xs`. -/
theorem arrivals_exist {S E : Type u} {D : System S} {H : Presentation D E}
    (I : Feed H) (r : E → Letter.{u} → Prop) (d : E) :
    ∃ xs : List Letter.{u}, Arrivals I r d xs := by
  let all : List Letter.{u} := [.root, .low, .plain, .two, .mixed]
  have hall : ∀ m : Letter.{u}, m ∈ all := by
    intro m
    cases m with
    | root => exact List.mem_cons.mpr (Or.inl rfl)
    | low => exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    | plain =>
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
    | two =>
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
    | mixed =>
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))
  rcases list_filter_prop (heard I r d) all with ⟨xs, hxs⟩
  exact ⟨xs, fun m => ⟨fun hm => ((hxs m).mp hm).2, fun hp => (hxs m).mpr ⟨hall m, hp⟩⟩⟩

/-- At any one-step occurrence of `d`, `emit` on a finite list of arriving letters equals `v d`. -/
theorem emit_at {S E : Type u} {D : System S} {H : Presentation D E}
    {I : Feed H} {v : E → Letter.{u}} {x y : S} {d : E} {xs : List Letter.{u}}
    (hv : Signals I update5 v) (a : AddsOne H d x y)
    (hxs : Arrivals I (record H v x) d xs) :
    emit xs = v d := by
  rw [emit_eq]
  have hfun : (fun m => m ∈ xs) = heard I (record H v x) d := by
    funext m
    exact propext (hxs m)
  rw [hfun]
  exact update_heard_eq hv a

variable {T V : Type u}

/-- Computable panel transition driven by a wiring flag and a finite list of arriving letters. -/
def receive (P : Panel V) (wire : Bool) (xs : List Letter.{u}) (m : V) : V :=
  if wire then P.push (emit xs) m else m

/-- Computable panel readout driven by a finite list of arriving letters. -/
def query (P : Panel V) (xs : List Letter.{u}) (m : V) : Bool :=
  P.ask (emit xs) m

/-- At any one-step occurrence of `d` in `B.grow.model`, `receive` and `query` on a finite list
of arriving letters agree with `forward` and `answer` on `v d`. -/
theorem panel_at {B : Background T} {v : Node (Plus T) → Letter.{u}}
    (hv : Signals (immediate B.grow.model) update5 v) (P : Panel V)
    {x y : Cut B.grow} {d : Node (Plus T)} {xs : List Letter.{u}}
    (a : AddsOne B.grow.model d x y)
    (hxs : Arrivals (immediate B.grow.model) (record B.grow.model v x) d xs)
    (m : V) :
    receive P (sent d) xs m = forward P v d m ∧
      (query P xs m = true ↔ answer P v d m) := by
  have hemit : emit xs = v d := emit_at hv a hxs
  constructor
  · unfold receive forward
    rw [hemit]
  · unfold query answer
    rw [hemit]

end Intrinsic.Repair.Expansion
