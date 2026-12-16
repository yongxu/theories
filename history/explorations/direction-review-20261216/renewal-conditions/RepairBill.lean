import RepairLive

/-!
# Real movements and withdrawals, on the same histories

Count a firing only if it actually moves an occupied site. The cost
per movement is not identified with the cost per withdrawal.
-/
namespace ReturnFuel.Rebuild

open ReturnPass (Piece)
open Trials

def motion (z : Common.World) := sense z.line && (z.line (-10) != z.line (-8))

variable (d e : Piece) (x y : Stream)

def actions := total (fun i => (motion (run d e x y i)).toNat)
def charges := total (fun i => (left (run d e x y i)).toNat + (right (run d e x y i)).toNat)

theorem count (n : Nat) :
    actions d e x y n = changed (request d x) (request e y) n ∧
    charges d e x y n = (single d).paid x n + (single e).paid y n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    let z := run d e x y i
    have fire : motion z = sense (line (request d x) (request e y) i) := by
      have f := (balance (spacing d e x y) i).2
      unfold z motion
      rw [replay]
      dsimp only [expected]
      cases a : sense (line (request d x) (request e y) i)
      · rfl
      · rw [bne_iff_ne.mpr (f a)]; rfl
    have h : left z = request d x i ∧ right z = request e y i := by
      unfold z
      rw [replay]
      exact paidAsAlone ..
    change actions d e x y i + (motion z).toNat = changed (request d x) (request e y) i + (sense (line (request d x) (request e y) i)).toNat ∧
      charges d e x y i + ((left z).toNat + (right z).toNat) =
      (single d).paid x i + (request d x i).toNat + ((single e).paid y i + (request e y i).toNat)
    rw [ih.1,ih.2,fire,h.1,h.2]
    exact ⟨rfl,by omega⟩

theorem charged (n : Nat) :
    actions d e x y n + (scene (request d x) (request e y) n).owing ≤ charges d e x y n := by
  rw [(count d e x y n).1,(balance (spacing d e x y) n).1]
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    let z := run d e x y i
    have h : left z = request d x i ∧ right z = request e y i := by
      unfold z
      rw [replay]
      exact paidAsAlone ..
    change 2 * (doubles (request d x) (request e y) i +
      (request d x i && request e y i).toNat) ≤
      charges d e x y i + ((left z).toNat + (right z).toNat)
    rw [h.1,h.2]
    cases request d x i <;> cases request e y i <;> simp <;> omega

theorem together (n : Nat) : request d x n = request e x n := by
  unfold request single Common.take
  rw [Relay.drawsAt,Relay.drawsAt]

theorem equalBills (n : Nat) :
    doubles (request d x) (request e x) n = (single d).paid x n ∧
    charges d e x x n = 2 * (single d).paid x n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have h : left (run d e x x i) = request d x i ∧ right (run d e x x i) = request d x i := by
      rw [replay]
      obtain ⟨a,b⟩ := paidAsAlone d e x x i
      exact ⟨a,b.trans (together d e x i).symm⟩
    change doubles (request d x) (request e x) i + (request d x i && request e x i).toNat =
      (single d).paid x i + (request d x i).toNat ∧
      charges d e x x i + ((left (run d e x x i)).toNat + (right (run d e x x i)).toNat) =
        2 * ((single d).paid x i + (request d x i).toNat)
    rw [ih.1,ih.2,h.1,h.2,← together d e x i,Bool.and_self]
    exact ⟨rfl,by omega⟩

theorem maximum (n : Nat) {a b : Stream} (ha : Brief n a) (hb : Brief n b) (i : Nat) :
    actions d e a b i ≤ charges d e a b i ∧ charges d e a b i ≤ 2*n + 2 := by
  have c := charged d e a b i
  have p : (single d).paid a i ≤ n+1 := Relay.fixedBill d _ n a ha i
  have q : (single e).paid b i ≤ n+1 := Relay.fixedBill e _ n b hb i
  have r := (count d e a b i).2
  omega

/-- One common history actually attains BOTH maxima together. All
repairs outstanding when the last draw was counted are allowed to finish. -/
theorem attained (n : Nat) :
    ∃ w k, Brief n w ∧ Both d e w w ∧
      actions d e w w k = 2*n+2 ∧ charges d e w w k = 2*n+2 := by
  have fin : (single d).Finite (Brief n) := Relay.finite _ _ _ _ (fun _ _ _ _ _ => rfl)
  have worksOne : (single d).Wins (Brief n) := fun _ h =>
    Relay.easy _ _ (pulses true) _ (stabilizes h)
  obtain ⟨w,i,hw,_,high⟩ := Trials.exceeds fin worksOne (exposedBrief n)
  obtain ⟨k,ik,_,paid⟩ := clearSoon (request d w) (request e w) i
  have h : (single d).paid w i ≤ (single d).paid w k := ReturnFuel.grows _ ik
  have b := (balance (spacing d e w w) k).1
  rw [paid,← (count d e w w k).1,(equalBills d e w k).1] at b
  have cap := maximum d e n hw hw k
  refine ⟨w,k,hw,works _ _ _ _ (stabilizes hw) (stabilizes hw),?_⟩
  omega

#print axioms count
#print axioms charged
#print axioms together
#print axioms equalBills
#print axioms maximum
#print axioms attained

end ReturnFuel.Rebuild
