import CausalMessages

/-!
# FiniteMessages: Finite-Message Compilation of Local Grantors

- `SmallLocal L free b n` refines `Local L free b` by bounding the message
  carrier `M` by an exhaustive list of length at most `n`.
- `finite_table` packages the finite-table encoding of any view `view : E → T`
  covered by a finite event list `ys` into a carrier of size at most
  `ys.length + 1` (one code per recorded view in `ys`, plus `other` outside).
- `small_of_patterns` compiles any tree pattern `pat` covered by a finite
  wired-input-closed event list `ys` into a local machine with at most
  `ys.length + 1` messages via `finite_table`.
- `seen_list` packages the finite past `H.seen x` of a single state `x` as an
  exact event list.
- Scope limit: this only bounds the number of messages; it does not explain how
  a participant learns the table, nor claim computability on arbitrary infinite
  inputs.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System
open Intrinsic.Formation

universe u

/-- Finite exact event list for the seen history of a single state `x`. -/
theorem seen_list {S E : Type u} {D : System S} (H : Presentation D E) (x : S) :
    ∃ es : List E, ∀ e, e ∈ es ↔ H.seen x e := by
  rcases H.finite x with ⟨xs, hxs⟩
  let p : E → Bool := fun e =>
    match Classical.propDecidable (H.seen x e) with
    | isTrue _ => true
    | isFalse _ => false
  have hp : ∀ e, p e = true ↔ H.seen x e := by
    intro e
    change (match Classical.propDecidable (H.seen x e) with
      | isTrue _ => true
      | isFalse _ => false) = true ↔ H.seen x e
    cases Classical.propDecidable (H.seen x e) with
    | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
    | isFalse hn => exact ⟨fun hEq => Bool.noConfusion hEq, fun hseen => False.elim (hn hseen)⟩
  refine ⟨xs.filter p, fun e => ?_⟩
  rw [List.mem_filter]
  exact ⟨fun h => (hp e).mp h.2, fun h => ⟨hxs e h, (hp e).mpr h⟩⟩

/-- Finite-table encoding of a view `view : E → T` over a finite event list `ys`,
using at most `ys.length + 1` messages (`some` for views in `ys`, `none` outside). -/
theorem finite_table {E T : Type u} (view : E → T) (ys : List E) (pat : T → Prop)
    (cover : ∀ t, pat t → ∃ d, d ∈ ys ∧ view d = t) :
    ∃ (M : Type u) (enc : T → M) (other : M) (grant : M → Prop),
      (∀ s t, (∃ d, d ∈ ys ∧ view d = s) → enc s = enc t → s = t) ∧
      (∀ t, enc t = other ↔ ¬ ∃ d, d ∈ ys ∧ view d = t) ∧
      (∀ t, grant (enc t) ↔ pat t) ∧
      ∃ xs : List M, xs.length ≤ ys.length + 1 ∧ ∀ a, a ∈ xs := by
  let InTable : T → Prop := fun t => ∃ d, d ∈ ys ∧ view d = t
  let M : Type u := Option { t : T // InTable t }
  let enc : T → M := fun t =>
    @dite M (InTable t) (Classical.propDecidable _) (fun h => some ⟨t, h⟩) (fun _ => none)
  have enc_pos : ∀ {t : T} (h : InTable t), enc t = some ⟨t, h⟩ := by
    intro t h
    exact dif_pos h
  have enc_neg : ∀ {t : T}, ¬ InTable t → enc t = none := by
    intro t hn
    exact dif_neg hn
  let grant : M → Prop := fun x =>
    match x with
    | none => False
    | some t => pat t.val
  refine ⟨M, enc, none, grant, ?_, ?_, ?_, none :: ys.map (fun d => enc (view d)), ?_, ?_⟩
  · intro s t hs hEq
    rw [enc_pos hs] at hEq
    by_cases ht : InTable t
    · rw [enc_pos ht] at hEq
      exact congrArg Subtype.val (Option.some.inj hEq)
    · rw [enc_neg ht] at hEq
      cases hEq
  · intro t
    constructor
    · intro hEq hIn
      rw [enc_pos hIn] at hEq
      cases hEq
    · exact enc_neg
  · intro t
    by_cases hIn : InTable t
    · rw [enc_pos hIn]
    · rw [enc_neg hIn]
      exact ⟨False.elim, fun hpat => hIn (cover t hpat)⟩
  · rw [List.length_cons, List.length_map]
    exact Nat.le_refl _
  · intro a
    cases a with
    | none => exact List.Mem.head _
    | some t =>
      rcases t with ⟨t, ⟨d, hd, hEq⟩⟩
      apply List.Mem.tail
      have hmem : enc (view d) ∈ ys.map (fun d => enc (view d)) :=
        List.mem_map.mpr ⟨d, hd, rfl⟩
      have hdIn : InTable (view d) := ⟨d, hd, rfl⟩
      have hval : enc (view d) = some ⟨t, ⟨d, hd, hEq⟩⟩ := by
        rw [enc_pos hdIn]
        exact congrArg some (Subtype.ext hEq)
      rw [← hval]
      exact hmem

section

variable {S E A : Type u} {D : System S} {H : Presentation D E} {P : A → Type u}

/-- Local realizability with a finite message carrier of size at most `n`. -/
def SmallLocal (L : Wiring H P) (free b : E → Prop) (n : Nat) : Prop :=
  ∃ (M : Type u) (m : Machine P M) (v : E → M), Runs L m v ∧
    (∀ e, b e ↔ free e ∨ m.grant (v e)) ∧
    ∃ xs : List M, xs.length ≤ n ∧ ∀ a, a ∈ xs

/-- Any finite-message local grantor is in particular a local grantor. -/
theorem SmallLocal.toLocal {L : Wiring H P} {free b : E → Prop} {n : Nat}
    (h : SmallLocal L free b n) : Local L free b :=
  let ⟨M, m, v, hrun, hb, _⟩ := h
  ⟨M, m, v, hrun, hb⟩

/-- Compile any tree pattern `pat` covered by a finite wired-input-closed event
list `ys` into a local machine using at most `ys.length + 1` messages. -/
theorem small_of_patterns (L : Wiring H P) (free : E → Prop) (pat : Tree P → Prop)
    (ys : List E) (down : ∀ d, d ∈ ys → ∀ i, L.src d i ∈ ys)
    (cover : ∀ t, pat t → ∃ d, d ∈ ys ∧ L.view d = t) :
    SmallLocal L free (fun e => free e ∨ pat (L.view e)) (ys.length + 1) := by
  rcases finite_table L.view ys pat cover with
    ⟨M, enc, other, grant, reflcode, missing, coded, size⟩
  let InTable : Tree P → Prop := fun t => ∃ d, d ∈ ys ∧ L.view d = t
  let ChildClosed : Tree P → Prop := fun t =>
    match t with
    | .node _ f => ∀ i, InTable (f i)
  have hclosed : ∀ t, InTable t → ChildClosed t := by
    rintro t ⟨d, hd, hEq⟩
    rw [← hEq, L.view_eq d]
    intro i
    exact ⟨L.src d i, down d hd i, rfl⟩
  have hsame : ∀ {a : A} {f g : P a → Tree P},
      (∀ i, enc (f i) = enc (g i)) → InTable (.node a f) → f = g := by
    intro a f g hfg hIn
    funext i
    exact reflcode (f i) (g i) (hclosed (.node a f) hIn i) (hfg i)
  have hupd : Updates enc := by
    refine (updates_iff enc).mpr fun a f g hfg => ?_
    by_cases hf : InTable (.node a f)
    · have hEq : f = g := hsame hfg hf
      rw [hEq]
    · by_cases hg : InTable (.node a g)
      · have hEq : g = f := hsame (fun i => (hfg i).symm) hg
        rw [hEq]
      · exact ((missing (.node a f)).mpr hf).trans ((missing (.node a g)).mpr hg).symm
  rcases hupd with ⟨step, hstep⟩
  let m : Machine P M :=
    { step := step
      grant := grant }
  let v : E → M := fun e => foldTree m.step (L.view e)
  have hgrant : ∀ e, m.grant (v e) ↔ pat (L.view e) := by
    intro e
    change grant (foldTree step (L.view e)) ↔ pat (L.view e)
    rw [hstep (L.view e)]
    exact coded (L.view e)
  refine ⟨M, m, v, fold_runs L m, ?_, size⟩
  intro e
  exact ⟨fun h => h.elim Or.inl (fun hp => Or.inr ((hgrant e).mpr hp)),
         fun h => h.elim Or.inl (fun hg => Or.inr ((hgrant e).mp hg))⟩

end

end Intrinsic.Repair
