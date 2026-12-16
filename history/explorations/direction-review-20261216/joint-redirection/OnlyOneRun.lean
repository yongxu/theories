import SwitchDirection
import ActualAmounts

/-! Mutually exclusive queries, an actual transmission, and the
receiver's actual new value are three different observations. -/
set_option autoImplicit false
namespace JointDecision.Field.Four
open Division Raw.Four

theorem smallPlan (L : Plan J) (k : J) : Raw.size (Raw.stock split L) k ≤ 1 :=
  ((Raw.lastSize (s := split) (fun i => (unit i).le.trans (by decide)) L).2 k).trans (unit k).le

theorem lastForward : LastUse after := by
  refine lastUse (a := fromA) (d := middle) (smallPlan (pre ++ postPlan)) ?_
  rintro (_|(_|(_|⟨⟩))) alive
  · obtain ⟨j,_,nz⟩ := alive
    exact False.elim (nz (bothGone j).1)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · obtain ⟨j,_,nz⟩ := alive
    exact False.elim (nz (bothGone j).2)

theorem lastBackward : LastUse other := by
  have lost : other Raw.Four.first = 0 := by
    have old := (clears (s := split) (fun k => (unit k).le) legal.1.1.2.2).1
    rw [other,leftOver,otherPlan,Raw.stock,Raw.stock,untouched _ Raw.Four.fork.ab.symm]
    exact old
  refine lastUse (a := last) (d := middle) (smallPlan (pre ++ otherPlan)) ?_
  rintro (_|(_|(_|⟨⟩))) alive
  · obtain ⟨j,h⟩ := alive
    exact False.elim (no_meeting lost _ h)
  · obtain ⟨j,h⟩ := alive
    exact False.elim (no_meeting gone _ h)
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- For each alternative we can match the *whole* list of realized
amounts. The matching background may depend on the list. -/
theorem singleRun {x : ℤ} {w : H → ℤ} {l : List (Move J)} {t : Stock J H} {v : Values J}
    (r : Runs after (now x w) l t v) :
    ∃ u z, Runs after (now 0 u) l t z ∧ amounts after (now x w) l = amounts after (now 0 u) l :=
  lastForward.mask r (u := now 0) (fun _ alive => single alive x w) w

theorem atRecipient (x y : ℤ) (w : H → ℤ) :
    Division.send after (adjust (now x w) middle y) middle fromA fromA = x-y ∧
    Division.send after (adjust (now x w) middle y) fromA middle middle = y-x ∧
    Division.send other (adjust (otherNow x w) middle y) middle last last = y ∧
    Division.send other (adjust (otherNow x w) middle y) last middle middle = y := by
  refine ⟨revised ..,?_,?_⟩
  · obtain ⟨a,_,_,d⟩ := readings x w
    simp only [effect,if_true,adjust,spike,if_neg on.1,a,d,sameAxis]
    ring
  · simp [effect,adjust,spike,otherNow,here,play,other,leftOver,pre,otherPlan,Raw.stock,
      retain,datum,gain,split,family,Fintype.sum_option,fromA,last,Raw.Four.first,middle,
      Demo.a,Demo.b,Demo.m]

/-- With conservative allocations, equality is attainable immediately
at the injection. This is equality of states, before choosing a suffix. -/
theorem sameAtInput {v : Values J} (good : Distributed split v) (x : ℤ) :
    ∃ u, Distributed split u ∧ adjust (play split v pre) fromA x = play split u pre := by
  have eq := balanceAfter legal.1 (L := []) trivial fromA v x
  rw [(initial ..).mp (necessary good).2,lostWeight] at eq
  obtain ⟨u,bal,same⟩ := (reachable legal.1 (L := []) trivial fromA 0
    (remains split pre [] fromA v x)).mpr (by rw [eq];ring)
  refine ⟨u,distribute born bal,?_⟩
  simpa [remains,play,Raw.zero] using same.symm

end JointDecision.Field.Four
