import AfterTheChoice
import DifferentRemains

/-! Same preparation. Withdraw just the other partner in two calls,
or leave a result from which earlier order cannot be recovered in
three. Nothing requires wholesale cleanup in the lower bound. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

def leaveMark (old : Bool) : Plan M :=
  if old then .ask (r 4) k .stop (fixed [(r 4,w)])
  else .ask (r 6) k .stop (fixed [(r 2,w)])

theorem faster (old first : Bool) :
    finish (present first) 2 (leaveMark old) =
    insert (if first then k else w) (startWith (if old then first else !first)) := by
  cases old <;> cases first <;> decide

theorem stillTells (old first : Bool) :
    enabled (finish (present first) 2 (leaveMark old)) (r 2) k ↔ first = true := by
  cases old <;> cases first <;> decide

theorem link : connected left right :=
  ⟨[(sr 4,r 6),(sr 4,r 4)],by decide⟩

theorem noSecret :
    ¬forgets left right (sr 6) (sr 4) 2 := by
  intro h
  obtain ⟨g,can,fail⟩ := differentWhenForgotten (by decide) (by decide)
    (by decide) (by decide) (by decide) link h
  have i : left ∩ right = stock := by decide
  rw [i] at can
  exact fail ((samePowers _ _).mpr can)

theorem takesThree :
    forgets left right (sr 6) (sr 4) 3 := by
  apply comesOff (s := stock) (by decide) (by decide) (by decide)
  exact ⟨⟨select true,later true true,later true false⟩,
    ⟨select false,later false true,later false false⟩⟩

/-- The additional traces still work as a pair if the recipient
knows which partner was retained, but not who arrived first. -/
theorem afterEither (result : Bool) (goal : State M) (n : ℕ) :
    serves (insert k (startWith result)) (insert w (startWith result)) goal n ↔
      within (startWith result) goal n := by
  refine (allDeadlines (s := startWith result) (z := k) (w := w) ?_ ?_
    (by decide) ?_ ?_).mpr ⟨⟨w,r 2,?_,.inl rfl,by decide⟩,⟨r 2,k,?_,.inr rfl,by decide⟩⟩
    goal n <;> cases result <;> decide

end InTime.Arrivals.Remainder
