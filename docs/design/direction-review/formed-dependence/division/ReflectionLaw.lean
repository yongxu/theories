import Retention

/-! In the squared-length-two sector the response update is the old
transport law on the actual local operations. -/
namespace Division
open Equiv
variable {I K : Type} [Fintype K] {u : K → ℤ}

theorem twice (h : gain u u = -2) (v : K → ℤ) : tilt u (tilt u v) = v := by
  funext k
  rw [tilt,tilt_source,h,tilt]; ring

def reflect (u : K → ℤ) (h : gain u u = -2) : Perm (Packet K) where
  toFun p := ⟨p.x,tilt u p.w,p.y⟩
  invFun p := ⟨p.x,tilt u p.w,p.y⟩
  left_inv p := by simp [twice h]
  right_inv p := by simp [twice h]

theorem transport (h : gain u u = -2) (v : K → ℤ) :
    Contact.carry (reflect u h) (push v) = push (tilt u v) := by
  apply ((Contact.carry_iff _ _ _).mpr _).symm
  ext p : 1
  change Packet.mk p.x (fun k => tilt u p.w k + p.x * tilt u v k) p.y =
    Packet.mk p.x (tilt u (fun k => p.w k + p.x * v k)) p.y
  congr 1
  funext k
  simp only [tilt,swap u (fun k => _ + _),add_gain,swap p.w u,swap v u]
  ring

variable [DecidableEq I] {s : Stock I K} {m b : I}

theorem retained_twice (mb : Meets s m b) (h : gain (s m) (s m) = -2) :
    Meets (retain s m b) m b ∧ retain (retain s m b) m b = s := by
  constructor
  · refine ⟨mb.1,?_⟩
    rw [untouched s mb.1,retained,tilt_source,h]
    have := mb.2
    omega
  · funext i
    by_cases e : i = b
    · subst i; rw [retained,untouched s mb.1,retained,twice h]
    · rw [untouched _ e,untouched _ e]

/-- Pay for the increment by subtracting it from the source. This
conserves the pair sum, without changing any survivor after m exits. -/
def pay (s : Stock I K) (m b : I) : Stock I K :=
  fun i k => if i = m then s m k - gain (s m) (s b) * s m k else retain s m b i k

theorem paid (ne : m ≠ b) (k : K) :
    pay s m b m k + pay s m b b k = s m k + s b k := by
  simp only [pay,if_true,if_neg ne.symm,retained,tilt]
  ring

theorem survives {a : I} (am : a ≠ m) (mb : m ≠ b) :
    gain (pay s m b a) (pay s m b b) = gain (retain s m b a) (retain s m b b) := by
  have h (i : I) (e : i ≠ m) : pay s m b i = retain s m b i := by
    funext k; rw [pay,if_neg e]
  rw [h a am,h b mb.symm]

theorem spent (one : gain (s m) (s b) = 1) : pay s m b m = (fun _ => 0) := by
  funext k; simp [pay,one]

end Division
