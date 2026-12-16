import Budget

/-!
# One more surprise and one more carrier

Specialize the class test without evaluating a universal condition
about futures. Connect the obstruction to finite supply to the four
actual pieces left after warm-up.
-/
namespace ReturnFuel

open ReturnPass (Piece)
namespace Trials
variable {t : Trials} {p w : Stream} {D : Stream → Prop}

theorem drawNeedsPulse (access : t.Uses p) {i : Nat}
    (hit : draws (t.input w i) (t.go w i) = true) : p i = true := by
  apply access w i
  cases e : t.input w i
  · rw [e] at hit; contradiction
  · rfl

theorem noMore (access : t.Uses p) {k : Nat} (off : ¬∃ j, k ≤ j ∧ p j = true)
    (w : Stream) {i : Nat} (ki : k ≤ i) : t.paid w i = t.paid w k := by
  induction ki with
  | refl => rfl
  | @step i ki ih =>
    have h : draws (t.input w i) (t.go w i) = false :=
      Bool.eq_false_iff.mpr (fun a => off ⟨i,ki,drawNeedsPulse access a⟩)
    change t.paid w i + (draws (t.input w i) (t.go w i)).toNat = _
    rw [h]; exact ih

/-- Two losses forced after an arbitrary cutoff rule out a last pulse.
Keeping the queue, left and right occupied requires three live carriers.
Even perfect advance stockpiling cannot leave more than four. -/
theorem reserve (access : t.Uses p) (fin : t.Finite D) (wins : t.Wins D)
    (risk : Exposed D 2 w) : Recurrent p := by
  intro k
  apply Classical.byContradiction
  intro stop
  obtain ⟨v,i,hv,ki,loss,_,eq,pos⟩ := forceLoss fin wins risk k
  have low := t.replenished v ((wins v hv).1 i) pos
  have old := copyLoss eq
  rw [noMore access stop v ki] at low
  have h := t.balance v k
  have mat := t.material v k
  omega
end Trials

/-- At most n short ticks anywhere, including none. -/
def Brief (n : Nat) (w : Stream) := ∀ i, total (fun j => (!w j).toNat) i ≤ n

open Trials
variable {n : Nat} {p w : Stream}

theorem stabilizes (hw : Brief n w) : Lasting w := by
  obtain ⟨k,hk⟩ := Relay.maximum _ n hw
  refine ⟨k,fun i ki => ?_⟩
  have low := grows (fun j => (!w j).toNat) ki
  have high := hk (i+1)
  rw [total] at high
  cases h : w i
  · rw [h] at high
    exact False.elim (Nat.not_lt_of_le low high)
  · rfl

def blot (w : Stream) (i : Nat) : Stream := fun j => if j = i then false else w j

private theorem extra (hw : Brief n w) (i : Nat) : Brief (n+1) (blot w i) := by
  have atMost (k : Nat) : total (fun j => (!(blot w i j)).toNat) k ≤
      total (fun j => (!w j).toNat) k + (decide (i < k)).toNat := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [total,total]
      by_cases e : k = i
      · subst k
        rw [decide_eq_false (Nat.lt_irrefl _)] at ih
        rw [decide_eq_true (Nat.lt_succ_self _),show blot w i i = false by simp [blot]]
        change _ + 1 ≤ _ + 1
        exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_add_right _ _))
      · rw [show blot w i k = w k by simp [blot,e],
          show decide (i < k+1) = decide (i < k) by simp [show i < k+1 ↔ i < k by omega]]
        omega
  intro k
  have h : (decide (i < k)).toNat ≤ 1 := by cases decide (i < k) <;> decide
  exact Nat.le_trans (atMost k) (Nat.add_le_add (hw k) h)

theorem depth {D : Stream → Prop} {a : Nat} (hw : Brief a w)
    (cover : ∀ v, Brief (a+n) v → D v) : Exposed D n w := by
  induction n generalizing a w with
  | zero => exact cover w hw
  | succ n ih =>
    refine ⟨cover w (fun i => Nat.le_trans (hw i) (Nat.le_add_right _ _)),?_⟩
    rintro ⟨i,can⟩
    have risk := ih (extra hw (i+1)) (by rw [show a+1+n = a+(n+1) by omega]; exact cover)
    have h := can _ risk (fun j hj => by unfold blot; rw [if_neg (by omega)]) 0
    simp [blot] at h

theorem spotless : Brief 0 (late 0) := by
  intro i
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [total,show late 0 i = true from decide_eq_true (Nat.zero_le _)]
    exact ih

theorem exposedBrief (n : Nat) : Exposed (Brief n) n (late 0) :=
  depth spotless (by rw [Nat.zero_add]; exact fun _ h => h)

theorem unlimited (n : Nat) : Exposed Lasting n (late 0) :=
  depth spotless (fun _ h => stabilizes h)

theorem finiteIff (d : Piece) (p : Stream) :
    (∃ t : Trials, t.tag = d ∧ t.Uses p ∧ t.Finite Lasting ∧ t.Wins Lasting) ↔
    Recurrent p := by
  refine ⟨fun ⟨_,_,a,f,h⟩ => reserve a f h (unlimited 2),fun h => ?_⟩
  exact ⟨localRun remember false d p,rfl,fun _ _ x => x,localFinite _ _ _ _ _,enough d h⟩

theorem unbounded {t : Trials} (fin : t.Finite Lasting) (win : t.Wins Lasting)
    (limit : Nat) : ∃ v i, Lasting v ∧ limit ≤ t.lost v i ∧ limit < t.paid v i :=
  exceeds fin win (unlimited limit)

namespace Relay

theorem shortVisits (p : Stream) (u : Permit) (w : Stream) (i : Nat) :
    (point p u w i).misses ≤ total (fun j => (!w j).toNat) i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [point,total]
    apply Nat.add_le_add ih
    unfold Stage.hit
    cases (point p u w i).atStage.frame.right
    · exact Nat.zero_le _
    · exact Nat.le_refl _

theorem fixedBill (d : Piece) (p : Stream) (n : Nat) : (trial d p free).Limit (Brief n) (n+1) := by
  intro v h i
  rw [bill]
  have c (s : Stage) : s.credit ≤ 1 := by cases s <;> decide
  exact Nat.add_le_add (Nat.le_trans (shortVisits ..) (h i)) (c _)

/-- Exact worst-case withdrawal count. The same fixed device works
for every n. It never reads the width remotely or knows n. -/
theorem quota (d : Piece) (n b : Nat) (power : Recurrent p) :
    (∃ t : Trials, t.tag = d ∧ t.Uses p ∧ t.Finite (Brief n) ∧
      t.Wins (Brief n) ∧ t.Limit (Brief n) b) ↔ n+1 ≤ b := by
  constructor
  · rintro ⟨t,_,_,fin,win,cap⟩
    obtain ⟨v,i,hv,_,high⟩ := exceeds fin win (exposedBrief n)
    exact Nat.le_trans high (cap v hv i)
  · intro le
    exact ⟨trial d p free,rfl,access _ _ _,finite _ _ _ _ (fun _ _ _ _ _ => rfl),
      fun v h => easy d p power v (stabilizes h),
      fun v h i => Nat.le_trans (fixedBill d p n v h i) le⟩

#print axioms Trials.reserve
#print axioms depth
#print axioms finiteIff
#print axioms unbounded
#print axioms fixedBill
#print axioms quota
end Relay
end ReturnFuel
