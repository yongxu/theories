import FourNecessary

/-!
# AlphabetSize: Exact Four-Signal Threshold for the Expansion Template Family

Combines `four_suffice` and `four_necessary` into a single exact characterization (`alphabet_iff`)
for the `Expansion` template family: an alphabet `M : Type u` admits a fixed anonymous update rule
`up : (M → Prop) → M` and local readout `read : M → (M → Prop) → Prop` that work on every
background `B : Background T` (with `T : Type u`) if and only if `Mark.{u}` injects into `M`.

A concrete 6-element witness `seed : Background (Seed.{u})` (three chains of lengths 1, 2, 3)
rules out vacuity of the universal quantification over `Background T` in every universe `u`.

Scope limit: this threshold applies specifically to fixed anonymous set-message update rules over
`immediate B.model` with local readouts over `Intrinsic.Repair.shared B.model` on the `Expansion`
template family; it makes no claim about arbitrary causal graphs or general communication protocols.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

private inductive Seed : Type u where
  | p | d0 | d1 | u0 | u1 | u2

private def seedPrec (a b : Seed.{u}) : Prop :=
  (a = .d0 ∧ b = .d1) ∨ (a = .u0 ∧ (b = .u1 ∨ b = .u2)) ∨ (a = .u1 ∧ b = .u2)

private def seed : Background (Seed.{u}) where
  net :=
    { prec := seedPrec
      precIrrefl a h := by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h⟩ <;> cases h
      precTrans hab hbc := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
          · cases h
          · cases h
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
        · rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h }
  finite :=
    ⟨[.p, .d0, .d1, .u0, .u1, .u2], fun x _ => by
      cases x with
      | p => exact List.Mem.head _
      | d0 => exact List.Mem.tail _ (List.Mem.head _)
      | d1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | u0 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      | u1 =>
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      | u2 =>
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
  p := .p
  d := .d1
  u := .u2
  maxP _ h := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  maxD _ h := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  maxU _ h := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  source _ h := by rcases h with ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ <;> cases h
  hasD := ⟨.d0, Or.inl ⟨rfl, rfl⟩⟩
  shortD _ _ hvw hwd := by
    rcases hwd with ⟨rfl, _⟩ | ⟨_, h | h⟩ | ⟨_, h⟩
    · rcases hvw with ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ <;> cases h
    · cases h
    · cases h
    · cases h
  hasU := ⟨.u0, .u1, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- The `Expansion` background family is inhabited in every universe `u` by a concrete witness
whose only maximal elements are `B.p`, `B.d`, and `B.u`. -/
theorem three_chains : ∃ (T : Type u) (B : Background T),
    ∀ i, (∀ j, ¬B.net.prec i j) → i = B.p ∨ i = B.d ∨ i = B.u := by
  refine ⟨Seed.{u}, seed.{u}, ?_⟩
  intro i hi
  cases i with
  | p => exact Or.inl rfl
  | d0 => exact False.elim (hi .d1 (Or.inl ⟨rfl, rfl⟩))
  | d1 => exact Or.inr (Or.inl rfl)
  | u0 => exact False.elim (hi .u1 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
  | u1 => exact False.elim (hi .u2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | u2 => exact Or.inr (Or.inr rfl)

private theorem map_signals {S E A B : Type u} {D : System S} {H : Presentation D E}
    {I : Feed H} {up : (A → Prop) → A} {v : E → A} (hv : Signals I up v)
    (code : A → B) (hinj : ∀ i j, code i = code j → i = j) :
    Signals I (fun n => code (up (fun i => n (code i)))) (fun e => code (v e)) := by
  intro e
  dsimp only
  rw [hv e]
  apply congrArg (fun p => code (up p))
  funext i
  apply propext
  constructor
  · rintro ⟨d, hde, rfl⟩
    exact ⟨d, hde, rfl⟩
  · rintro ⟨d, hde, hEq⟩
    exact ⟨d, hde, hinj (v d) i hEq⟩

private theorem map_bySignals {S E A B : Type u} {D : System S} (H : Presentation D E)
    (a b : E) (v : E → A) (read : A → (A → Prop) → Prop)
    (code : A → B) (hinj : ∀ i j, code i = code j → i = j) :
    bySignals H a b (fun e => code (v e))
      (fun m n => ∃ i, code i = m ∧ read i (fun j => n (code j))) =
    bySignals H a b v read := by
  funext x d
  apply propext
  unfold bySignals
  have hnot :
      (fun j => notice (Intrinsic.Repair.shared H) (record H (fun e => code (v e)) x) d (code j)) =
      notice (Intrinsic.Repair.shared H) (record H v x) d := by
    funext j
    apply propext
    constructor
    · rintro ⟨c, hcd, hxc, hEq⟩
      exact ⟨c, hcd, hxc, hinj (v c) j hEq⟩
    · rintro ⟨c, hcd, hxc, rfl⟩
      exact ⟨c, hcd, hxc, rfl⟩
  dsimp only
  rw [hnot]
  constructor
  · rintro (h | ⟨i, hi, hr⟩)
    · exact Or.inl h
    · exact Or.inr (hinj i (v d) hi ▸ hr)
  · rintro (h | hr)
    · exact Or.inl h
    · exact Or.inr ⟨v d, rfl, hr⟩

/-- An alphabet `M` supports a fixed anonymous update rule and local readout across all
`Expansion` backgrounds if and only if the four-element alphabet `Mark` injects into `M`. -/
theorem alphabet_iff (M : Type u) :
    (∃ (up : (M → Prop) → M) (read : M → (M → Prop) → Prop),
      ∀ {T : Type u} (B : Background T), Works up read B) ↔
    ∃ code : Mark.{u} → M, ∀ i j, code i = code j → i = j := by
  constructor
  · rintro ⟨up, read, ok⟩
    let B0 : Background (Seed.{u}) := seed.{u}
    rcases signals_exist (immediate B0.model) up with ⟨v, hv⟩
    rcases four_necessary up (fun B => ⟨read, ok B⟩) B0 hv with
      ⟨hxy, hxr, hxs, hyr, hys, hrs⟩
    let code : Mark.{u} → M := fun
      | .root => v (.inl B0.p)
      | .low => v (.inl B0.d)
      | .plain => v (.inr report)
      | .marked => v (.inr review)
    refine ⟨code, fun i j hij => ?_⟩
    cases i <;> cases j
    · rfl
    · exact False.elim (hxy hij)
    · exact False.elim (hxr hij)
    · exact False.elim (hxs hij)
    · exact False.elim (hxy hij.symm)
    · rfl
    · exact False.elim (hyr hij)
    · exact False.elim (hys hij)
    · exact False.elim (hxr hij.symm)
    · exact False.elim (hyr hij.symm)
    · rfl
    · exact False.elim (hrs hij)
    · exact False.elim (hxs hij.symm)
    · exact False.elim (hys hij.symm)
    · exact False.elim (hrs hij.symm)
    · rfl
  · rintro ⟨code, hinj⟩
    refine ⟨fun n => code (encode (fun i => n (code i))),
      fun m n => ∃ i, code i = m ∧ readFour i (fun j => n (code j)), ?_⟩
    intro _ B
    rcases four_suffice B with ⟨v, hv, run⟩
    refine ⟨fun e => code (v e), map_signals hv code hinj, ?_⟩
    rw [map_bySignals B.model (.inr first) (.inr second) v readFour code hinj]
    exact run

end Intrinsic.Repair.Expansion
