import Switches

/-! Travel along a line, cross a gate and return. Translation of
the station index transports all controls and terminal codes. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] (D : TrackPlan G)

theorem reverse {n : ℕ} {i j : Site G} (p : Delivers D.controls n (port i) (port j)) :
    Delivers D.controls n (port j) (port i) := by
  rw [D.direct_iff] at p
  induction p with
  | stay => exact .stay _ _
  | wait _ ih => exact ih.mono (Nat.le_succ _)
  | @next n i j k _ t ih =>
    obtain ⟨d,rfl⟩ := (D.adjacent _ _).mp t
    rw [Nat.add_comm]
    exact (D.sends (D.inverse d j)).serial ih

theorem row (x : G) (k : ℕ) :
    Delivers D.controls k (terminal x ()) (port (x,k,0)) := by
  induction k with
  | zero => exact .stay _ _
  | succ k ih =>
    obtain ⟨p,h⟩ := next_pair k
    exact ih.serial (D.sends (d := .row p) (by simp [swap,h]))

theorem side (x : G) (k j : ℕ) :
    Delivers D.controls j (port (x,k,0)) (port (x,k,j)) := by
  induction j with
  | zero => exact .stay _ _
  | succ j ih =>
    obtain ⟨p,h⟩ := next_pair j
    exact ih.serial (D.sends (d := .spur p) (by simp [swap,h]))

def length (k : ℕ) := k + D.len k + 1 + k

theorem across (x : G) (k : ℕ) :
    Delivers D.controls (D.length k) (terminal x ()) (terminal (x + D.jump k) ()) := by
  have link : D.swap .gate (x,k,D.len k) = (x+D.jump k,k,0) := by
    simp [swap,(D.positive k).ne']
  exact (((D.row x k).serial (D.side x k (D.len k))).serial (D.sends link)).serial
    (D.reverse (D.row _ k))

def move (z : G) (x : Site G) : Site G := (z+x.1,x.2)

theorem equivariant (z : G) (d : Key) (i : Site G) :
    D.swap d (move z i) = move z (D.swap d i) := by
  rcases i with ⟨x,k,j⟩
  cases d with
  | row p => by_cases h : j = 0 <;> simp [swap,move,h]
  | spur p => rfl
  | gate =>
    by_cases h : j = 0
    · simp [swap,move,h,add_sub_assoc]
    by_cases t : j = D.len k
    · simp [swap,move,t,(D.positive k).ne',add_assoc]
    simp [swap,move,h,t]

def slide (z : G) : Rename D.controls where
  move := {
    toFun x i := x (move (-z) i)
    invFun x i := x (move z i)
    left_inv x := by ext i; simp [move]
    right_inv x := by ext i; simp [move] }
  allowed := by
    rintro _ ⟨d,rfl⟩
    refine ⟨d,?_⟩
    funext x i
    change x (move z (D.swap d (move (-z) i))) = x (D.swap d i)
    rw [D.equivariant]
    simp [move]

def medium (h : Function.Surjective D.jump) : Medium D.controls terminal where
  ref := ()
  shift z := by
    refine ⟨D.slide z,fun x _ b w => ?_⟩
    change w (x,0,0) = b ↔ w (-z+(z+x),0,0) = b
    simp
  reach x := by
    obtain ⟨k,rfl⟩ := h x
    exact ⟨D.length k,by simpa using D.across 0 k⟩
  change _ _ := ⟨_,.stay _ _⟩

theorem upper (h : Function.Surjective D.jump) (k : ℕ) :
    (D.medium h).clock.ticks (D.jump k) ≤ D.length k := by
  have r := D.across 0 k
  rw [zero_add] at r
  exact (duration_le _).mpr r

theorem symmetric (h : Function.Surjective D.jump) (x : G) :
    (D.medium h).clock.ticks (-x) = (D.medium h).clock.ticks x := by
  let M := D.medium h
  have le (y : G) : M.clock.ticks (-y) ≤ M.clock.ticks y := by
    have b := D.reverse (i := ground 0) (j := ground y) (fastest (M.reach y))
    simpa using (M.sends y 0 _).mp b
  exact le_antisymm (le x) (by simpa using le (-x))

end
end Relay.TrackPlan
