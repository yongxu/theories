import DynamicCut
import ThreeWay

/-! Public entry point. At withdrawal time only a and b remain.
Every subsequent pulse also updates the response at the recipient. -/
namespace Division
section
variable {I K : Type} [Fintype K] [DecidableEq I]
variable {s : Stock I K} {a b m : I}

theorem handoff (ne : a ≠ b) (off : ¬Meets s a b) (am : Meets s a m)
    (mb : Meets s m b) (delta : ℤ) :
    (Correct (retain s m b) (both a b) a b delta ↔
      gain (s a) (s m) * gain (s m) (s b) ∣ delta) ∧
    (Correct (pay s m b) (both a b) a b delta ↔
      Correct (retain s m b) (both a b) a b delta) ∧
    (Correct (retain s b m) (both a b) a b delta ↔ delta = 0) := by
  refine ⟨changing_exit ne off m delta,?_,?_⟩
  · rw [exact_two ne,exact_two ne,survives am.1 mb.1]
  · have z : gain (s a) (s b) = 0 := by by_contra h; exact off ⟨ne,h⟩
    rw [exact_two ne,untouched _ am.1,untouched _ mb.1.symm,z,zero_dvd_iff]

/-- With both old legs available and no direct gain, the first update
does not change the coefficient needed by the second. -/
theorem moving_relay {live : I → Prop} (ne : a ≠ b) (off : ¬Meets s a b)
    (am : Use s live a m) (mb : Use s live m b) :
    Active s live [(a,m),(m,b)] ∧
    influence s [(a,m),(m,b)] a b = influence (retain s m b) [(a,b)] a b := by
  have z : gain (s a) (s b) = 0 := by by_contra h; exact off ⟨ne,h⟩
  have same : gain (retain s a m m) (retain s a m b) = gain (s m) (s b) := by
    rw [swap,change s mb.2.2.1.symm,swap (s b) (s a),z,zero_mul,add_zero,swap]
  refine ⟨⟨am,⟨mb.1,mb.2.1,mb.2.2.1,by rw [same]; exact mb.2.2.2⟩,trivial⟩,?_⟩
  simp only [influence,play,effect,if_true,same,change s ne,z]
  simp [spike,ne.symm,am.2.2.1.symm,mb.2.2.1.symm]

end

namespace Demo

def line := three 0 1 1

theorem origin : Grown line := exclusive _ _
theorem left : Meets line a m := ⟨by decide,by rw [line,am]; decide⟩
theorem right : Meets line m b := ⟨by decide,by rw [line,mb]; decide⟩
theorem apart : ¬Meets line a b := by simp [Meets,line,ab]

theorem length_two : gain (line m) (line m) = -2 := by
  simp [gain,line,three,Fintype.sum_option,m]

/-- Here the new coefficient is precisely the old transported push. -/
theorem from_transport :
    Contact.carry (reflect (line m) length_two) (push (line b)) =
      push (retain line m b b) := by
  rw [retained,transport]

theorem once (delta : ℤ) :
    Correct (retain line m b) (both a b) a b delta ∧
    Correct (pay line m b) (both a b) a b delta ∧
    pay line m b m = (fun _ => 0) ∧
    (Correct (retain line b m) (both a b) a b delta ↔ delta = 0) := by
  have h := handoff (by decide : a ≠ b) apart left right delta
  have unit : gain (line m) (line b) = 1 := by rw [line,mb]; decide
  have e : Correct (retain line m b) (both a b) a b delta := by
    apply h.1.mpr
    rw [unit,mul_one,line,am,show (1:ℤ)^2 - 0*1 = 1 by decide]
    exact one_dvd _
  exact ⟨e,h.2.1.mpr e,spent unit,h.2.2⟩

/-- Zero or two uses leave no correction other than zero. Both
preparatory events are legal in the stock in which they occur. -/
theorem twice_loses (delta : ℤ) :
    Active line (fun _ => True) [(m,b),(m,b)] ∧
    (Correct (retain (retain line m b) m b) (both a b) a b delta ↔ delta = 0) := by
  obtain ⟨ok,rev⟩ := retained_twice right length_two
  refine ⟨⟨⟨trivial,trivial,right⟩,⟨trivial,trivial,ok⟩,trivial⟩,?_⟩
  rw [rev,exact_two (by decide : a ≠ b),line,ab,zero_mul,zero_dvd_iff]

/-- Increase both leg gains from 1 to 2, keeping the endpoints apart.
After one use the endpoint can change by four units but not by one. -/
theorem stronger (delta : ℤ) :
    Correct (retain (three 1 1 1) b m) (both a m) a m delta ↔ (4:ℤ) ∣ delta := by
  have off : ¬Meets (three 1 1 1) a m := by rw [(shares _).2.2.2]; decide
  rw [changing_exit (by decide : a ≠ m) off,ab,swap (three _ _ _ b),mb]
  rfl

end Demo
end Division
