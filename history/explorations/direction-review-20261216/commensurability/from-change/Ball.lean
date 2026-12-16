import Front
import Branches

/-! When each successor is selectable, there is a graph-only way to
tell a common solution from a complete ranking. -/
set_option autoImplicit false
namespace Change
open Dao.Core.Unfolding Dao.Core.Composition
universe u
variable {S : Type u} (r : S → S → Prop)

def Within (n : Nat) (s y : S) :=
  ∃ w, Trace (drift r) s w y ∧ w.length ≤ n

variable {s y : S} {n : Nat}
theorem ballFront {X : S → Prop} :
    Front (steer r) n s X ↔ ∃ z, Within r n s z ∧ X = Reach (steer r) z := by
  induction n generalizing s X with
  | zero =>
    constructor
    · exact fun h => ⟨s,⟨[],.nil _,Nat.le_refl _⟩,h⟩
    · rintro ⟨z,⟨w,way,le⟩,rfl⟩
      have nil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)
      subst w
      cases way
      rfl
  | succ n ih =>
    rw [Front]
    constructor
    · rintro (rfl | ⟨a,⟨t,sa,rfl⟩,F,live,rfl⟩)
      · exact ⟨s,⟨[],.nil _,Nat.zero_le _⟩,rfl⟩
      obtain ⟨z,⟨w,tr,le⟩,eq⟩ := ih.mp (live _ ⟨sa,rfl⟩)
      refine ⟨z,⟨PUnit.unit::w,.cons sa tr,Nat.succ_le_succ le⟩,?_⟩
      rw [← eq]
      funext u
      apply propext
      exact ⟨by rintro ⟨_,⟨_,rfl⟩,h⟩; exact h,fun h => ⟨_,⟨sa,rfl⟩,h⟩⟩
    · rintro ⟨z,⟨w,way,le⟩,rfl⟩
      cases way with
      | nil => exact .inl rfl
      | @cons _ t _ _ _ edge tr =>
        have tail := ih.mpr ⟨z,⟨_,tr,Nat.le_of_succ_le_succ le⟩,rfl⟩
        refine .inr ⟨t,⟨t,edge,rfl⟩,fun _ => Reach (steer r) z,?_,?_⟩
        · rintro u ⟨_,rfl⟩
          exact tail
        · funext u
          exact propext ⟨fun h => ⟨_,⟨edge,rfl⟩,h⟩,fun ⟨_,_,h⟩ => h⟩

theorem ballOrder :
    (∃ R : TotalPreorder (Plans (steer r) n s), SafeOrder (passes (steer r) n s) R.le) ↔
    ∀ y z, Within r n s y → Within r n s z →
      Reach (steer r) y z ∨ Reach (steer r) z y := by
  rw [orderIff]
  constructor
  · intro h y z hy hz
    have yF := (ballFront r).mpr ⟨y,hy,rfl⟩
    have zF := (ballFront r).mpr ⟨z,hz,rfl⟩
    exact (h ⟨_,yF⟩ ⟨_,zF⟩).imp (fun sub => sub z (.refl _ _)) (fun sub => sub y (.refl _ _))
  · rintro h ⟨f,F⟩ ⟨g,G⟩
    obtain ⟨y,hy,rfl⟩ := (ballFront r).mp F
    obtain ⟨z,hz,rfl⟩ := (ballFront r).mp G
    exact (h _ _ hy hz).imp (fun p _ q => p.trans q) (fun p _ q => p.trans q)

theorem ballPairs :
    RefinesPairs (steer r) n s ↔ ∀ y z, Within r n s y → Within r n s z →
      ∃ t, Within r n s t ∧ Reach (steer r) y t ∧ Reach (steer r) z t := by
  constructor
  · intro ref y z hy hz
    obtain ⟨X,F,sub⟩ := ref _ _ ((ballFront r).mpr ⟨y,hy,rfl⟩) ((ballFront r).mpr ⟨z,hz,rfl⟩)
    obtain ⟨t,ht,rfl⟩ := (ballFront r).mp F
    exact ⟨t,ht,sub t (.refl _ _)⟩
  · intro h X Y F G
    obtain ⟨y,hy,rfl⟩ := (ballFront r).mp F
    obtain ⟨z,hz,rfl⟩ := (ballFront r).mp G
    obtain ⟨t,ht,yt,zt⟩ := h _ _ hy hz
    exact ⟨_,(ballFront r).mpr ⟨t,ht,rfl⟩,fun _ q => ⟨yt.trans q,zt.trans q⟩⟩

theorem ballLeast :
    Win (steer r) (fun t => ∀ q : Tests (steer r), Win (steer r) q.val n s → q.val t) n s ↔
    ∃ t, Within r n s t ∧ ∀ y, Within r n s y → Reach (steer r) y t := by
  rw [← leastIff]
  constructor
  · rintro ⟨F,f,least⟩
    obtain ⟨t,ht,rfl⟩ := (ballFront r).mp f
    exact ⟨t,ht,fun y hy => least _ ((ballFront r).mpr ⟨y,hy,rfl⟩) t (.refl _ _)⟩
  · rintro ⟨t,ht,top⟩
    refine ⟨_,(ballFront r).mpr ⟨t,ht,rfl⟩,?_⟩
    intro F f
    obtain ⟨y,hy,rfl⟩ := (ballFront r).mp f
    exact fun _ h => (top y hy).trans h

end Change
