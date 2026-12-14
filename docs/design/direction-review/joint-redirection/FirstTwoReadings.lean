import BeforeTheCut

/-! For a silent potential actor the successive two-reading sums
reveal every later change. Which increases have already merged into
its first available sum depends on the actor, not just the clock. -/
set_option autoImplicit false
namespace Division.Return.CommonField
open Finset
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
    {s : Stock I K} {m i : I} {τ : I → ℕ} {z : Values I}

def firstRead (m i : I) := if i = m then 1 else 2

theorem arrived (hub : Hub s m) (reg : regular s m) (v : Values I)
    (τ : I → ℕ) (quiet : z i = 0) (k : ℕ) (big : firstRead m i ≤ k) :
    recent s v τ z (size (s m)) k i =
      (∑ j, v j) + ∑ j, if τ j + distance m j i ≤ k then z j else 0 := by
  by_cases im : i = m
  · subst i
    cases k with
    | zero => simp [firstRead] at big
    | succ k =>
      rw [atCentre hub reg,entry,quiet,ite_self,add_zero]
      refine congrArg _ (sum_congr rfl fun j _ => ?_)
      by_cases jm : j = m
      · simp [jm,quiet]
      simp [distance,jm]
  cases k with
  | zero => simp [firstRead,im] at big
  | succ k =>
    cases k with
    | zero => simp [firstRead,im] at big
    | succ k =>
      rw [atLeaf hub im v quiet,atCentre hub reg,add_assoc]
      have e : entry τ z (k+1) m = ∑ j, if j = m then entry τ z (k+1) m else 0 := by simp
      rw [e,← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun j _ => ?_)
      by_cases ji : j = i
      · simp [ji,quiet,im]
      by_cases jm : j = m
      · subst j
        simp only [distance,Ne.symm im,if_false,true_or,if_true,entry]
        split_ifs <;> omega
      simp [distance,jm,ji,im]

end Division.Return.CommonField

namespace InTime.LastCrossing
open Division.Return.CommonField SharedDecision AtTheReceiver JointDecision.Raw.Four WhoActs
variable {τ : Release} {n : ℕ} {i : Places}

/-- An actor with no role cue has to allow for being a leaf. -/
def firstFor (same : Bool) (i : Places) : ℕ :=
  if same then 2 else firstRead middleHere i

theorem length (on : inReach τ n) : 2 ≤ n := by
  have h := on Division.Demo.a Division.Demo.b
  have e : distance middleHere Division.Demo.b Division.Demo.a = 2 := by decide
  rw [e] at h
  omega

theorem validFirst (same : Bool) (i : Places) :
    firstRead middleHere i ≤ firstFor same i ∧ firstFor same i ≤ 2 := by
  unfold firstFor firstRead
  split_ifs <;> decide

def reaches (τ : Release) (i : Places) (v : Places → Bool) (k : ℕ) :=
  ∀ j, v j = true → τ j + distance middleHere j i ≤ k

theorem wholeSum (way : Bool) (u : Shares) (τ : Release) {v : Places → Bool}
    (quiet : v i ≠ true) {k : ℕ} (big : firstRead middleHere i ≤ k)
    (all : reaches τ i v k) :
    let r := family (lastStock way) middle u
    recent r.rows r.data τ (notes v) 2 k i = (∑ j, r.data j) + ∑ j, notes v j := by
  intro r
  have a := arrived (shape (goneAtD way) u) (fromDivision way u).1 r.data τ
    (z := notes v) (by simp [notes,request,quiet]) k big
  rw [(fromDivision way u).2] at a
  rw [a]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  by_cases yes : v j = true
  · simp [all j yes]
  simp [notes,request,yes]

theorem withoutLate (way : Bool) (u : Shares) (τ : Release) {v : Places → Bool}
    (quiet : v i ≠ true) {k : ℕ} (big : firstRead middleHere i ≤ k)
    (e : let r := family (lastStock way) middle u
         recent r.rows r.data τ (notes v) 2 k i = (∑ j, r.data j) + ∑ j, notes v j) :
    reaches τ i v k := by
  let r := family (lastStock way) middle u
  have a := arrived (shape (goneAtD way) u) (fromDivision way u).1 r.data τ
    (z := notes v) (by simp [notes,request,quiet]) k big
  rw [(fromDivision way u).2] at a
  intro j yes
  by_contra late
  have strict : (∑ b, if τ b + distance middleHere b i ≤ k then notes v b else 0) <
      ∑ b, notes v b := by
    apply Finset.sum_lt_sum
    · intro b _
      simp [notes,request];split_ifs <;> decide
    exact ⟨j,Finset.mem_univ _,by simp [late,notes,request,yes]⟩
  exact (add_lt_add_right strict (∑ j, r.data j)).ne (a.symm.trans e)

end InTime.LastCrossing
