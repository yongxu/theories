import ClaimReplay

/-!
At handoff, keep the rule, selected columns and meaning of the outcome fixed.
A row contains its ID, the selected Boolean readings and the Boolean outcome.
Thus `r ∉ before` includes a changed projection under an old ID. Moving a row
does not change its projection. The browser must separately check bindings,
unresolved cells and which readings the decision maker can actually see.
-/

namespace ReviewCoverage

open ClaimReplay

/-- Any new counterexample must lie outside the old verified projections. -/
theorem allIff (m : Mode) (before after : List Row) (old : ∀ r ∈ before, Claim m r) :
    (∀ r ∈ after, Claim m r) ↔ (∀ r ∈ after, r ∉ before → Claim m r) := by
  refine ⟨fun ok r h _ => ok r h, ?_⟩
  intro check r h
  if yes : Claim m r then exact yes
  else exact check r h (fun known => yes (old r known))

/-- The two executable tests for `holds` in `ClaimReplay.report`. Even when
there are no new projections, a deletion can remove the last support row. -/
theorem holdsIff (m : Mode) (before after : List Row) (old : ∀ r ∈ before, Claim m r) :
    ((counterexamples m after).val.isEmpty = true ∧ (support after).val.isEmpty = false) ↔
    ((∀ r ∈ after, r ∉ before → Claim m r) ∧
      ∃ r ∈ after, r.conditions.all id = true ∧ r.outcome = true) := by
  have none (xs : List String) : xs.isEmpty = true ↔ ∀ k, k ∉ xs := by
    cases xs with
    | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
    | cons k ks => exact ⟨fun h => (nomatch h), fun no => False.elim (no k (.head _))⟩
  have someId (xs : List String) : xs.isEmpty = false ↔ ∃ k, k ∈ xs := by
    cases xs with
    | nil => exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => nomatch h⟩
    | cons k ks => exact ⟨fun _ => ⟨k, .head _⟩, fun _ => rfl⟩
  have bad := (counterexamples m after).property
  have good := (support after).property
  constructor
  · rintro ⟨clean, seen⟩
    obtain ⟨k, hit⟩ := (someId _).mp seen
    obtain ⟨r, hr, _, yes⟩ := (good k).mp hit
    refine ⟨?_, r, hr, yes⟩
    intro s hs _
    if ok : Claim m s then exact ok
    else exact False.elim ((none _).mp clean s.id ((bad s.id).mpr ⟨s, hs, rfl, ok⟩))
  · rintro ⟨checked, r, hr, yes⟩
    refine ⟨(none _).mpr ?_, (someId _).mpr ⟨r.id, (good r.id).mpr ⟨r, hr, rfl, yes⟩⟩⟩
    intro k hit
    obtain ⟨s, hs, _, no⟩ := (bad k).mp hit
    exact no ((allIff m before after old).mpr checked s hs)

/-- A support and a counterexample cannot coexist in a singleton table. -/
theorem twoRowsNeeded (m : Mode) (rows : List Row)
    (hit : ∃ k, k ∈ (support rows).val)
    (bad : ∃ k, k ∈ (counterexamples m rows).val) : 2 ≤ rows.length := by
  obtain ⟨k, h⟩ := hit
  obtain ⟨a, ha, _, c, q⟩ := ((support rows).property k).mp h
  obtain ⟨j, h⟩ := bad
  obtain ⟨b, hb, _, no⟩ := ((counterexamples m rows).property j).mp h
  have ok : Claim m a := by
    cases m with
    | sufficient => exact fun _ => q
    | necessary => exact fun _ => c
    | equivalent => exact ⟨fun _ => q, fun _ => c⟩
  match rows with
  | [] => nomatch ha
  | [_] =>
    cases ha with
    | tail _ h => nomatch h
    | head =>
      cases hb with
      | tail _ h => nomatch h
      | head => exact False.elim (no ok)
  | _ :: _ :: tail => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le tail.length))

/-- Both versions list the same IDs and return exactly the same support.
Only the previously unlisted reading changes, with the outcome fixed. -/
theorem sameSupport :
    let yes : Row := ⟨"a", [true], true⟩
    let other (flag : Bool) : Row := ⟨"b", [flag], false⟩
    let rows (flag : Bool) := [yes, other flag]
    (support (rows false)).val = ["a"] ∧ (support (rows true)).val = ["a"] ∧
    (counterexamples .sufficient (rows false)).val = [] ∧
    (counterexamples .sufficient (rows true)).val = ["b"] ∧
    (support [other false]).val = [] ∧ (counterexamples .sufficient [other false]).val = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms allIff
#print axioms holdsIff
#print axioms twoRowsNeeded
#print axioms sameSupport
end ReviewCoverage
