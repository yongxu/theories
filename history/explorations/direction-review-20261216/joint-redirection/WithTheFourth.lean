import SameHistory

/-!
Four participants, the original two contacts and a single field.
Two still active participants can actually remove the common part
in the very next contact, without retaining a reference record.
-/
set_option autoImplicit false
namespace JointDecision.Field.Four
open Division Raw.Four Dao.Core.Continuation

def now (x : ℤ) (w : H → ℤ) := here split fromA pre postPlan x w

def background (w : H → ℤ) := -(w (some (some none)))

theorem readings (x : ℤ) (w : H → ℤ) :
    now x w fromA = background w + x ∧ now x w Raw.Four.first = 0 ∧
    now x w last = x ∧ now x w middle = background w := by
  simp [now,here,play,pre,postPlan,Raw.stock,effect,adjust,spike,retain,
    datum,gain,split,family,Fintype.sum_option,fromA,last,Raw.Four.first,middle,
    Demo.a,Demo.b,Demo.m,background]
  rfl

theorem sameAxis : gain (after fromA) (after middle) = -1 := by
  simp [after,leftOver,Raw.stock,pre,postPlan,retain,effect,
    gain,split,family,Fintype.sum_option,fromA,last,Raw.Four.first,middle,
    Demo.a,Demo.b,Demo.m]

theorem on : Meets after fromA middle := ⟨by decide,by rw [sameAxis];decide⟩

theorem single {i : J} (on' : active after i) (x : ℤ) (w : H → ℤ) :
    ∃ u, now x w i = now 0 u i :=
  stillBlind (s := split) (fun j => by rw [unit j]; decide) fromA x pre postPlan on' w

/-- No single choice of a different field can explain both actual
transfers. No-input and input may each have their own unknown field. -/
theorem jointly {x y : ℤ} (ne : x ≠ y) (w u : H → ℤ) :
    ¬Same step transfers (after,now x w) (after,now y u) := by
  intro h
  have e := (later ..).mp h
  have a := e fromA ⟨_,on⟩
  have d := e middle ⟨_,on.rev⟩
  rw [(readings x w).1,(readings y u).1] at a
  rw [(readings x w).2.2.2,(readings y u).2.2.2] at d
  omega

theorem meeting (x : ℤ) (w : H → ℤ) :
    Division.send after (now x w) middle fromA fromA = x ∧
    Division.send after (now x w) fromA middle middle = -x := by
  obtain ⟨a,_,_,d⟩ := readings x w
  simp only [effect,if_true,a,d,swap (after middle),sameAxis]
  constructor <;> ring

/-- If D has received new evidence y the same contact leaves x-y
instead. No comparison with a recorded reference occurs in the law. -/
theorem revised (x y : ℤ) (w : H → ℤ) :
    Division.send after (adjust (now x w) middle y) middle fromA fromA = x-y := by
  obtain ⟨a,_,_,d⟩ := readings x w
  simp only [effect,if_true,adjust,spike,if_neg on.1,a,d,swap (after middle),sameAxis]
  ring

end JointDecision.Field.Four
