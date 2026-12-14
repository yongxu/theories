import Carried

/-!
Keep the very packet on which the return was made. We first express
three primitive operations using the returned component. OneAtATime
reconstructs that component at the receiver without a second read.
-/
set_option autoImplicit false
namespace Division.Return
variable {I K : Type} [Fintype K]

def prepare (u : Row K) (p : Packet K) : Packet K := (push u)⁻¹ (sample u p)

theorem prepare_eq {x y : Row K} (g : gain x y = 1) (one : size y = 1) :
    prepare (back x y) (during x y) = ⟨1,total x y,0⟩ := by
  rw [(trace x y).1,g,(returns one g).1]
  change Packet.mk 1 (fun k => x k - 1 * scale (-1) y k)
    (1 + gain x (scale (-1) y)) = _
  rw [swap x _,scale_gain,swap y x,g]
  congr 1
  · funext k; simp [scale,total,shift]

/-- The last inverse fills in the component of the next sender. -/
theorem complete {x y z : Row K} (g : gain x y = 1) (one : size y = 1)
    (apart : gain y z = 0) :
    (push (back x y))⁻¹ (sample z (prepare (back x y) (during x y))) =
    during (forth x y) z := by
  rw [prepare_eq g one,(trace _ _).1,(returns one g).1,(returns one g).2]
  change Packet.mk 1 (fun k => total x y k - 1 * scale (-1) y k)
    (0 + gain (total x y) z) = _
  rw [total,shift_gain,shift_gain,apart]
  congr 1
  · funext k; simp only [scale,shift]; ring
  · simp

variable [DecidableEq I] {s : Stock I K} {m b a : I}

def waiting (s : Stock I K) (m b : I) :=
  prepare (step s m b m) (during (s m) (s b))

theorem Hub.pause (h : Hub s m) (bm : b ≠ m) :
    waiting s m b = ⟨1,pay s m b b,0⟩ := by
  rw [waiting,source,(payment (h.forward bm).on (h.link _ bm)).2]
  exact prepare_eq (h.link _ bm) (h.unit _ bm)

/-- In a hub the response is either zero or one. The definition of
the operation itself contains no comparison with the previous sender. -/
theorem Hub.response (h : Hub s m) (bm : b ≠ m) (ab : a ≠ b) :
    gain (waiting s m b).w (step s m b a) = if a = m then 0 else 1 := by
  rw [waiting,source,prepare_eq (h.link _ bm) (h.unit _ bm)]
  change gain (total (s m) (s b)) (step s m b a) = _
  by_cases am : a = m
  · subst a
    rw [if_pos rfl,source,(returns (h.unit _ bm) (h.link _ bm)).1,swap,scale_gain,
      swap _ (total _ _),total,shift_gain,h.link _ bm]
    have one := h.unit _ bm
    unfold size at one; omega
  rw [if_neg am,outside _ am ab,total,shift_gain,h.link _ am,h.apart _ _ bm am ab.symm]
  decide

theorem Hub.effectiveSample (h : Hub s m) (bm : b ≠ m) (ab : a ≠ b) :
    sample (step s m b a) (waiting s m b) ≠ waiting s m b ↔
    New s (step s m b) b a := by
  rw [h.fresh bm]
  have z := h.response bm ab
  change Packet.mk (waiting s m b).x (waiting s m b).w
    ((waiting s m b).y + gain (waiting s m b).w (step s m b a)) ≠ _ ↔ _
  rw [z]
  by_cases am : a = m
  · simp [am]
  rw [if_neg am]
  exact ⟨fun _ => ⟨rfl,ab,am⟩,fun _ e =>
    absurd (congrArg Packet.y e) (by change (waiting s m b).y + 1 ≠ (waiting s m b).y; omega)⟩

theorem Hub.continueAt (h : Hub s m) (bm : b ≠ m) (am : a ≠ m) (ab : a ≠ b) :
    let t := step s m b
    (push (t m))⁻¹ (sample (t a) (waiting s m b)) = during (t b) (t a) := by
  dsimp only [waiting]
  rw [outside _ am ab,source,target _ bm.symm]
  exact complete (h.link _ bm) (h.unit _ bm) (h.apart _ _ bm am ab.symm)

end Division.Return
