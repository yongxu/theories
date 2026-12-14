import NoPublicClock

/-! What remains true if the actor remembers when it spoke? A cue
can record its own time, its position, both, or neither. Cues here
are independent of the votes, original history and allocations. -/
set_option autoImplicit false
namespace InTime.SharedDecision
open Division.Return.CommonField JointDecision.Attempts Composite Division.Demo
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}

theorem withCue (fr : d.Free) (ne : p ≠ q) (n : ℕ)
    (possible : Release → (Places → Prop) → Prop) {Q : Type*} (cue : Release → Places → Q) :
    (∃ f : Q → View n → Option (Plan G),
      ∀ τ, anySurvivors d p q τ (possible τ) (fun i => f (cue τ i))) ↔
    ∃ use : Q → Prop, ∀ τ l, possible τ l → covers (fun i => use (cue τ i)) τ n l := by
  classical
  constructor
  · rintro ⟨f,ok⟩
    exact ⟨fun x => f x (some false,fun _ => 0) ≠ none,fun τ => volunteers fr ne (ok τ)⟩
  rintro ⟨use,all⟩
  refine ⟨fun x info => if use x then readHere d p q 2 info else none,fun τ => ?_⟩
  exact volunteersAct fr ne (group := fun i => use (cue τ i)) (all τ)

def times (x y : ℕ) : Release := fun i => if i = a then x else if i = b then y else 0

/-- Even with both identity and own time, two cases force abstention
by the two different actors who are both needed as alternatives in a third. -/
theorem threeCases :
    ¬∃ use : Places → ℕ → Prop, ∀ x y, (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 1) →
      covers (fun i => use i (times x y i)) (times x y) 3 (fun i => i = m) := by
  rintro ⟨use,all⟩
  have off (x y : ℕ) (h : (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 1))
      (i : Places) (live : i ≠ m) (late : ¬informed middleHere (times x y) 3 i) :
      ¬use i (times x y i) := by
    obtain ⟨j,_,_,on,rest⟩ := all x y h
    exact rest i live (by rintro rfl;contradiction)
  have left : ¬use a 1 := off 1 2 (by simp) a (by decide)
    (fun ok => (by decide : ¬ times 1 2 b + distance middleHere b a ≤ 3) (ok b))
  have right : ¬use b 1 := off 2 1 (by simp) b (by decide)
    (fun ok => (by decide : ¬ times 2 1 a + distance middleHere a b ≤ 3) (ok a))
  obtain ⟨i,live,go,_⟩ := all 1 1 (by simp)
  rcases i with _|(_|⟨⟨⟩⟩)
  · exact left go
  · exact live rfl
  exact right go

end InTime.SharedDecision
