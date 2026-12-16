import OnlyWhenDifferent
import SixStillWriting

/-! Separate when an opinion forms from when to write it. Roles are
recovered locally by a private test. At the writing stage only a
veto needs the test and brings its own nonzero amount. At the
decision stage even a silent actor may use a private test. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open SharedDecision AtTheReceiver JointDecision.Raw.Four Division.Demo
open Division.Return.Replies Division.Return.CommonField Composite JointDecision.Attempts
noncomputable section
open scoped Classical

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {strict : Bool} {n : ℕ} {ρ : Release}

/-- A reference schedule for analysis only. -/
def scheduled (ρ : Release) : Release := fun i => max (ρ i) (if i = middleHere then 2 else 1)

theorem enough (ρ : Release) (n : ℕ) :
    fits false (scheduled ρ) n ↔ 3 ≤ n ∧ inReach ρ n := by
  have unit (p : Unit → Prop) : (∀ x, p x) ↔ p () := ⟨fun h => h (),fun h _ => h⟩
  simp [scheduled,fits,inReach,informed,distance,middleHere,a,m,b,Places,I,Option.forall,unit]
  omega

/-- Optimize over every fixed timetable no earlier than availability,
and every decision rule with full local history, even by position. -/
theorem scheduling (fr : d.Free) (ne : p ≠ q) :
    (∃ τ, (∀ i, ρ i ≤ τ i) ∧ ∃ f : Rule Places G n, answers strict d p q 3 τ f) ↔
    3 ≤ n ∧ inReach ρ n := by
  constructor
  · rintro ⟨τ,late,f,ok⟩
    have yes := (sameObjection (same := false) fr ne (n := n) (τ := τ)
      (strict := strict)).mp ⟨f,by simp,ok⟩
    have three : 3 ≤ n := by unfold fits at yes;simp only [Bool.false_eq_true,if_false] at yes;omega
    exact ⟨three,fun i j => (Nat.add_le_add_right (late j) _).trans (deadline ok i j)⟩
  intro time
  exact ⟨_,fun _ => le_max_left ..,_,oneReading fr ne ((enough ρ n).mpr time) strict⟩

/-- Locally run only once the opinion is available. -/
def issue {K : Type} [Fintype K] (row : K → ℤ) (available : ℕ) (opposed : Bool) : ℕ :=
  if opposed then max available (if strong row (WhoActs.request opposed) then 2 else 1)
  else available

def releaseAt (way : Bool) (u : Shares) (ρ : Release) (votes : Places → Bool) : Release :=
  fun i => issue ((family (lastStock way) middle u).rows i) (ρ i) (votes i)

theorem actual (way : Bool) (u : Shares) (ρ : Release) (votes : Places → Bool) (i : Places) :
    releaseAt way u ρ votes i = if votes i then scheduled ρ i else ρ i := by
  by_cases yes : votes i = true
  · simp only [releaseAt,issue,yes,if_true,scheduled]
    rw [whereStrong (shape (goneAtD way) u) _ (by decide)]
    by_cases im : i = m <;> simp [middleHere,im]
  simp [releaseAt,issue,yes]

theorem unchangedView (way : Bool) (u : Shares) (votes : Places → Bool) (i : Places)
    (time : 3 ≤ n ∧ inReach ρ n) :
    let r := family (lastStock way) middle u
    localView r (releaseAt way u ρ votes) n votes i =
      localView r (scheduled ρ) n votes i := by
  intro r
  have available : ρ i ≤ n := by simpa [distance] using time.2 i i
  have bound : scheduled ρ i ≤ n := by
    simp only [scheduled,max_le_iff];split <;> omega
  have e (k : ℕ) (j : Places) :
      entry (releaseAt way u ρ votes) (notes votes) k j = entry (scheduled ρ) (notes votes) k j := by
    by_cases yes : votes j = true
    · simp [entry,actual,yes]
    simp [entry,notes,WhoActs.request,yes]
  apply Prod.ext
  · have off : releaseAt way u ρ votes i ≤ n := by rw [actual];split <;> assumption
    simp [SharedDecision.localView,off,bound]
  funext k
  have eq (t : ℕ) :
      Division.Return.CommonField.run r.rows r.data (releaseAt way u ρ votes) (notes votes) t =
      Division.Return.CommonField.run r.rows r.data (scheduled ρ) (notes votes) t := by
    induction t with
    | zero => simp only [Division.Return.CommonField.run,e]
    | succ t ih => simp only [Division.Return.CommonField.run,e,ih]
  exact congrFun (eq k.val) i

/-- All six sites remain active. Only the last old sender and the
three descendants have a vote, and exactly one descendant can act.
The old sender must speak before that last contact, if opposed. -/
theorem noAssignment (fr : d.Free) (ne : p ≠ q)
    (available : Entire → ℕ) (time : 3 ≤ n ∧ inReach (available ∘ place middle) n)
    (strict way e old : Bool) (w : H → ℤ) {v : Division.Values (Option J)} {u : Shares}
    (x : JointDecision.Field.inherits (changed d p q way e w (if old then 3 else 0)) middle v)
    (y : JointDecision.Field.inherits v none u) (votes : Entire → Bool) (i : Places) :
    let r := whole way u
    let τ := fun j => issue (r.rows j) (available j) (votes j)
    acceptable strict d (which p q e) (refused old (votes ∘ place middle))
      (feel d p q (r.rows (place middle i)) (localView r τ n votes (place middle i))) := by
  intro r τ
  have byRule : τ ∘ place middle =
      releaseAt way u (available ∘ place middle) (votes ∘ place middle) := rfl
  rw [sixWrite,byRule,unchangedView way u _ i time]
  change acceptable _ _ _ _ (feel _ _ _ ((family (lastStock way) middle u).rows i) _)
  rw [sameTest]
  exact oneReading fr ne ((enough _ n).mpr time) strict way e old w v u x y _ i

end
end InTime.LastCrossing
