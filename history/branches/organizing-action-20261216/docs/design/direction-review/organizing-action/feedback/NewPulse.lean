import Fork

/-! An independent signed event reaches the same receiver before
recovery. What do subsequent probes of that receiver reveal? -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback
open Future Dao.Core.Continuation

def hit (h : H) (b : Bool) := contact h (some b)

theorem hit_outside (h : H) (b : Bool) :
    outside (hit h b) = -(outside h + if b then 1 else -1) := by
  rw [hit,contact.eq_def,inject_outside]
  cases b <;> rfl

/-- With a fixed preceding trace, how soon can any policy distinguish
the two possible arrivals? The initial reading is free. -/
theorem first_read (h : H) (n : Nat) :
    (∃ π, record π [] (hit h true) n ≠ record π [] (hit h false) n) ↔ size h ≤ n+1 := by
  unfold size
  constructor
  · rintro ⟨π,ne⟩
    rw [← replay_eq,← replay_eq π [] (hit h false),hit_outside,hit_outside] at ne
    have : clip n (-(outside h + 1)) ≠ clip n (-(outside h + -1)) :=
      fun eq => ne (congrArg (fun z => replay π [] z n) eq)
    unfold clip at this
    repeat' first | omega | split at this
  · intro bound
    refine ⟨oppose,fun eq => ?_⟩
    have e := congrArg decode eq
    simp only [recover,hit_outside,if_true,Bool.false_eq_true,if_false,clip] at e
    repeat' first | omega | split at e

theorem change_at (w : Work) (late : Bool) (n : Nat) :
    (∃ π, record π [] (hit (Fork.ear w late) true) n ≠
      record π [] (hit (Fork.ear w late) false) n) ↔ late = true ∨ 0 < n := by
  rw [first_read,size,Fork.residue_at]
  cases late <;> simp <;> omega

/-- Without the earlier record these are identical for *all* finite
combinations of direct probes and completed passive returns. -/
theorem lost (w : Work) :
    Same (extendStep inject react) (extendAsk observe observe)
      (hit (Fork.ear w true) true) (hit (Fork.ear w false) false) := by
  rw [outside_exact,hit_outside,hit_outside,Fork.residue_at,Fork.residue_at]
  rfl

theorem realize (z : Int) : ∃ h : H, outside h = z := by
  obtain ⟨h,x,y⟩ := realizable z false
  exact ⟨h,by simp [outside,x,y]⟩

/-- The old balance is 2z, with |z| ≤ d. The plan, like the final
reader, may use the old mark. All these initial balances occur. -/
def CanRead {M : Type} (d n : Nat) (mark : Int → M) : Prop :=
  ∃ (plan : M → Policy) (positive : M → Log → Prop), ∀ (h : H) (z : Int) (b : Bool),
    outside h = 2*z → z.natAbs ≤ d →
    (positive (mark z) (record (plan (mark z)) [] (hit h b) n) ↔ b = true)

theorem can_read_iff {M : Type} (d n : Nat) (mark : Int → M) :
    CanRead d n mark ↔ (∀ z : Int, -(d:Int) ≤ z → z < d → mark z ≠ mark (z+1)) ∧
      2*d ≤ n+1 := by
  constructor
  · rintro ⟨π,read,ok⟩
    constructor
    · intro z lo hi same
      obtain ⟨h,x⟩ := realize (2*z)
      obtain ⟨g,y⟩ := realize (2*(z+1))
      have yes := (ok h z true x (by omega)).mpr rfl
      have no := (ok g (z+1) false y (by omega)).mp
      rw [same,← replay_eq,hit_outside,x] at yes
      rw [← replay_eq,hit_outside,y] at no
      have eq : -(2*z + if true then 1 else (-1:Int)) =
          -(2*(z+1) + if false then 1 else -1) := by simp; omega
      rw [eq] at yes
      exact Bool.false_ne_true (no yes)
    · obtain ⟨h,x⟩ := realize (2*(d:Int))
      have ready := ok h d
      have le := (first_read h n).mp ⟨π (mark d),fun eq => by
        have y := (ready true x (by omega)).mpr rfl
        rw [eq] at y
        exact Bool.false_ne_true ((ready false x (by omega)).mp y)⟩
      unfold size at le
      omega
  · rintro ⟨adj,le⟩
    refine ⟨fun _ => oppose, fun m log =>
      ∃ x : Int, x.natAbs ≤ d ∧ mark x = m ∧ clip n (-(2*x+1)) = decode log, ?_⟩
    intro h z b eq bound
    dsimp only
    rw [recover,hit_outside,eq]
    cases b
    · simp only [Bool.false_eq_true,if_false,iff_false]
      rintro ⟨x,hx,same,common⟩
      have step : z = x+1 := by
        unfold clip at common
        repeat' first | omega | split at common
      subst z
      exact adj x (by omega) (by omega) same
    · exact ⟨fun _ => rfl,fun _ => ⟨z,bound,rfl,rfl⟩⟩

end Organizing.Ports.Drafts.Feedback
