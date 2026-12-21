import ClaimReplay

/-!
Fix the rule, row slots and meaning of each reading. Supply one predicate
per slot, accepting exactly its possible Boolean projections (including
the fixed ID). Within a row the readings can be correlated. Across rows
we assume independent choices: with a shared hidden constraint, these
local criteria may admit combinations the constraint rules out.

In the order vacuous < holds < refuted a table takes the strongest
contribution of any row. The three criteria below only ask which rows
can supply a given contribution and which can stay at or below it.

As in ReviewCoverage, we use the branch tests in `ClaimReplay.report`
directly. The JSON encoding, visibility and origin of the predicates are
outside the proof.
-/

namespace InquiryLimits
open ClaimReplay

inductive Completion : List (Row → Prop) → List Row → Prop where
  | nil : Completion [] []
  | cons {d ds r rs} : d r → Completion ds rs → Completion (d :: ds) (r :: rs)

def Joint (r : Row) : Prop := r.conditions.all id = true ∧ r.outcome = true

private theorem Completion.members {ds rs} (h : Completion ds rs) :
    (∀ d ∈ ds, ∃ r ∈ rs, d r) ∧ (∀ r ∈ rs, ∃ d ∈ ds, d r) := by
  induction h with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ h => nomatch h⟩
  | @cons d ds r rs allowed _ ih =>
    constructor
    · intro e mem
      cases mem with
      | head => exact ⟨r, .head _, allowed⟩
      | tail _ h =>
        obtain ⟨s, hs, ok⟩ := ih.1 e h
        exact ⟨s, .tail _ hs, ok⟩
    · intro s mem
      cases mem with
      | head => exact ⟨d, .head _, allowed⟩
      | tail _ h =>
        obtain ⟨e, he, ok⟩ := ih.2 s h
        exact ⟨e, .tail _ he, ok⟩

/-- Choose acceptable readings for all slots. We may also prescribe one
acceptable reading at one slot, retaining a witness in the completed table. -/
private theorem choose (ds : List (Row → Prop)) (p : Row → Prop)
    (each : ∀ d ∈ ds, ∃ r, d r ∧ p r) :
    (∃ rs, Completion ds rs ∧ ∀ r ∈ rs, p r) ∧
    (∀ d ∈ ds, ∀ r, d r → p r → ∃ rs, Completion ds rs ∧ (∀ s ∈ rs, p s) ∧ r ∈ rs) := by
  induction ds with
  | nil => exact ⟨⟨[], .nil, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩
  | cons d ds ih =>
    obtain ⟨r, hr, pr⟩ := each d (.head _)
    obtain ⟨⟨rs, h, ok⟩, fixOne⟩ := ih (fun e he => each e (.tail _ he))
    refine ⟨⟨r :: rs, .cons hr h, List.forall_mem_cons.mpr ⟨pr, ok⟩⟩, ?_⟩
    intro e mem s hs ps
    cases mem with
    | head => exact ⟨s :: rs, .cons hs h, List.forall_mem_cons.mpr ⟨ps, ok⟩, .head _⟩
    | tail _ he =>
      obtain ⟨ss, fill, allOk, hit⟩ := fixOne e he s hs ps
      exact ⟨r :: ss, .cons hr fill, List.forall_mem_cons.mpr ⟨pr, allOk⟩, .tail _ hit⟩

private theorem found {rs : List Row} {p : Row → Prop}
    (xs : {ids : List String // ∀ k, k ∈ ids ↔ ∃ r ∈ rs, r.id = k ∧ p r}) :
    xs.val.isEmpty = false ↔ ∃ r ∈ rs, p r := by
  have hit (ids : List String) : ids.isEmpty = false ↔ ∃ k, k ∈ ids := by
    cases ids with
    | nil => exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => nomatch h⟩
    | cons k ks => exact ⟨fun _ => ⟨k, .head _⟩, fun _ => rfl⟩
  constructor
  · intro yes
    obtain ⟨k, hk⟩ := (hit _).mp yes
    obtain ⟨r, hr, _, ok⟩ := (xs.property k).mp hk
    exact ⟨r, hr, ok⟩
  · rintro ⟨r, hr, ok⟩
    exact (hit _).mpr ⟨r.id, (xs.property r.id).mpr ⟨r, hr, rfl, ok⟩⟩

private theorem missing {rs : List Row} {p : Row → Prop}
    (xs : {ids : List String // ∀ k, k ∈ ids ↔ ∃ r ∈ rs, r.id = k ∧ p r}) :
    xs.val.isEmpty = true ↔ ∀ r ∈ rs, ¬p r := by
  constructor
  · intro empty r hr hp
    have clash := (found xs).mpr ⟨r, hr, hp⟩
    exact Bool.noConfusion (empty.symm.trans clash)
  · intro none
    cases h : xs.val.isEmpty with
    | true => rfl
    | false =>
      obtain ⟨r, hr, hp⟩ := (found xs).mp h
      exact False.elim (none r hr hp)

private theorem clean (m : Mode) (rs : List Row) :
    (counterexamples m rs).val.isEmpty = true ↔ ∀ r ∈ rs, Claim m r :=
  ⟨fun h r hr => Decidable.of_not_not ((missing (counterexamples m rs)).mp h r hr),
   fun h => (missing (counterexamples m rs)).mpr (fun r hr no => no (h r hr))⟩

/-- A local counterexample extends to a refutation exactly when the other
slots can be filled. Here we assume each slot admits some reading. -/
theorem refutedIff (m : Mode) (ds : List (Row → Prop)) (inhabited : ∀ d ∈ ds, ∃ r, d r) :
    (∃ rs, Completion ds rs ∧ (counterexamples m rs).val.isEmpty = false) ↔
    ∃ d ∈ ds, ∃ r, d r ∧ ¬Claim m r := by
  constructor
  · rintro ⟨rs, fill, bad⟩
    obtain ⟨r, hr, no⟩ := (found (counterexamples m rs)).mp bad
    obtain ⟨d, hd, allowed⟩ := fill.members.2 r hr
    exact ⟨d, hd, r, allowed, no⟩
  · rintro ⟨d, hd, r, allowed, no⟩
    have each (e) (he : e ∈ ds) : ∃ s, e s ∧ True := by
      obtain ⟨s, hs⟩ := inhabited e he
      exact ⟨s, hs, trivial⟩
    obtain ⟨rs, fill, _, hr⟩ := (choose ds (fun _ => True) each).2 d hd r allowed trivial
    exact ⟨rs, fill, (found (counterexamples m rs)).mpr ⟨r, hr, no⟩⟩

/-- A possible support row suffices once every slot can avoid refutation:
the support itself satisfies every mode, so it can replace that slot's choice. -/
theorem holdsIff (m : Mode) (ds : List (Row → Prop)) :
    (∃ rs, Completion ds rs ∧ (counterexamples m rs).val.isEmpty = true ∧
      (support rs).val.isEmpty = false) ↔
    (∀ d ∈ ds, ∃ r, d r ∧ Claim m r) ∧ (∃ d ∈ ds, ∃ r, d r ∧ Joint r) := by
  constructor
  · rintro ⟨rs, fill, ok, hit⟩
    obtain ⟨r, hr, joint⟩ := (found (support rs)).mp hit
    obtain ⟨d, hd, allowed⟩ := fill.members.2 r hr
    refine ⟨?_, d, hd, r, allowed, joint⟩
    intro e he
    obtain ⟨s, hs, yes⟩ := fill.members.1 e he
    exact ⟨s, yes, (clean m rs).mp ok s hs⟩
  · rintro ⟨each, d, hd, r, allowed, joint⟩
    have ok : Claim m r := by
      cases m with
      | sufficient => exact fun _ => joint.2
      | necessary => exact fun _ => joint.1
      | equivalent => exact ⟨fun _ => joint.2, fun _ => joint.1⟩
    obtain ⟨rs, fill, allOk, hr⟩ := (choose ds (Claim m) each).2 d hd r allowed ok
    exact ⟨rs, fill, (clean m rs).mpr allOk, (found (support rs)).mpr ⟨r, hr, joint⟩⟩

/-- Each slot must simultaneously avoid refutation and support. -/
theorem vacuousIff (m : Mode) (ds : List (Row → Prop)) :
    (∃ rs, Completion ds rs ∧ (counterexamples m rs).val.isEmpty = true ∧
      (support rs).val.isEmpty = true) ↔
    ∀ d ∈ ds, ∃ r, d r ∧ Claim m r ∧ ¬Joint r := by
  constructor
  · rintro ⟨rs, fill, ok, empty⟩ d hd
    obtain ⟨r, hr, allowed⟩ := fill.members.1 d hd
    exact ⟨r, allowed, (clean m rs).mp ok r hr, (missing (support rs)).mp empty r hr⟩
  · intro each
    obtain ⟨rs, fill, ok⟩ := (choose ds (fun r => Claim m r ∧ ¬Joint r) each).1
    exact ⟨rs, fill, (clean m rs).mpr (fun r h => (ok r h).1),
      (missing (support rs)).mpr (fun r h => (ok r h).2)⟩

#print axioms refutedIff
#print axioms holdsIff
#print axioms vacuousIff
end InquiryLimits
