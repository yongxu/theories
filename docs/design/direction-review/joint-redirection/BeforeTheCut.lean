import LastCrossing

/-! A refusal can arise before the last contact or at any of the
three descendants. Only one will remain able to act. The same
policy must work for every choice of that survivor. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open SharedDecision Composite InTime.AtTheReceiver WhoActs
open JointDecision.Attempts JointDecision.Raw.Four JointDecision.Field Division.Return.CommonField

noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {strict : Bool} {c : ℤ}

def refused (old : Bool) (v : Places → Bool) := old = true ∨ ∃ i, v i = true

def answers (strict : Bool) (d : Two G) (p q : Past) (c : ℤ)
    (τ : Release) {n : ℕ} (f : Rule Places G n) :=
  ∀ way e old w v u,
    inherits (changed d p q way e w (if old then c else 0)) middle v →
    inherits v none u → ∀ votes i,
      let r := family (lastStock way) middle u
      acceptable strict d (which p q e) (refused old votes)
        (f i (localView r τ n votes i))

def inReach (τ : Release) (n : ℕ) := ∀ i, informed middleHere τ n i

/-- Same command, one past requires restoration and the other
requires refusal. Even when both demands are met they require
different pasts, and an ineffectual attempt has to be permissible. -/
theorem twoDemands {e other : Bool} {x : Option (Plan G)} {a b : Prop}
    (yes : acceptable strict d (which p q e) a x) (sa : a)
    (no : acceptable strict d (which p q other) b x) (sb : ¬b) :
    strict = false ∧ e ≠ other := by
  cases x with
  | none => exact (sb no).elim
  | some t =>
    rcases yes with bad | ⟨_,rule,kept⟩
    · exact (bad.1 sa).elim
    rcases no with ⟨_,restored⟩|bad
    · exact ⟨rule,by rintro rfl;exact changesScene restored kept⟩
    exact (sb bad.1).elim

variable {τ : Release} {n : ℕ} {f : Rule Places G n}

theorem deadline (ok : answers strict d p q c τ f) : inReach τ n := by
  intro i
  by_contra late
  let a := changed d p q true true 0 (if false then c else 0)
  let v := portion a middle 0
  let u := portion v none 0
  have both := ok true true false 0 v u (anyShare a _ _) (anyShare v _ _)
  obtain ⟨votes,yes,same⟩ := blindBefore (r := family (lastStock true) middle u)
    (shape (goneAtD true) u) τ n i late
  have h := both votes i
  dsimp only at h
  rw [same] at h
  exact (twoDemands h (.inr yes) (both (noneRaised Places) i)
    (by simp [refused,noneRaised])).2 rfl

end
end InTime.LastCrossing
