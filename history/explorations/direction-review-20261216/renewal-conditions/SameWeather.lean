import Product

/-!
# How many recoveries does a common disturbance cost?

On each tick one or both widths may be short. Count that tick once.
The lower bound uses only shared changes on both sides. The upper
bound works on any such collection of ticks, even if the affected
junctions differ from one tick to the next.
-/
namespace ReturnFuel.Common

open Trials
open ReturnPass (Piece)
open Relay (Permit point trial)

def slot (odd : Bool) : Permit := fun _ _ i => decide ((i+1)%2 = odd.toNat)

theorem onSlot (odd : Bool) (p w : Stream) (i : Nat)
    (h : (point p (slot odd) w i).atStage.frame.right = true) : i%2 = odd.toNat := by
  have f := Relay.selected p w (slot odd) (fun _ => odd.toNat)
    (fun _ _ hw => by cases odd <;> exact of_decide_eq_true hw) i
  cases odd <;> exact f.1 h

theorem running (d : Piece) {p w : Stream} (a : Recurrent p) (odd : Bool)
    (h : Lasting w) : Succeeds ((trial d p (slot odd)).state w) := by
  obtain ⟨k,hk⟩ := h
  refine Relay.succeeds _ _ _ _ (k:=k) a ?_ (fun i ki _ => hk i ki)
  intro i _
  have binary : odd.toNat < 2 := by cases odd <;> decide
  by_cases e : (i+1)%2 = odd.toNat
  · exact ⟨i,Nat.le_refl _,decide_eq_true e⟩
  · exact ⟨i+1,Nat.le_succ _,decide_eq_true (show (i+1+1)%2 = odd.toNat by omega)⟩

def weather (x y : Stream) : Stream := fun i => x i && y i

theorem separateHits (p q x y : Stream) (i : Nat) :
    (point p (slot false) x i).atStage.hit (x i) +
    (point q (slot true) y i).atStage.hit (y i) ≤ (!(weather x y i)).toNat := by
  unfold Relay.Stage.hit weather
  cases a : (point p (slot false) x i).atStage.frame.right <;>
    cases b : (point q (slot true) y i).atStage.frame.right
  · exact Nat.zero_le _
  · cases x i <;> cases y i <;> decide
  · cases x i <;> cases y i <;> decide
  · have u : i%2 = 0 := onSlot _ _ _ _ a
    have v : i%2 = 1 := onSlot _ _ _ _ b
    omega

theorem jointHits (p q x y : Stream) (i : Nat) :
    (point p (slot false) x i).misses + (point q (slot true) y i).misses ≤
    total (fun j => (!(weather x y j)).toNat) i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [Relay.point,Relay.point,total]
    dsimp only
    have := separateHits p q x y i
    omega

def stagger (d e : Piece) := priority d e (slot false) (slot true)

theorem staged (d e : Piece) :
    (stagger d e).Wired ∧ (stagger d e).Finite Lasting Lasting ∧
    (stagger d e).Both Lasting Lasting := by
  exact ⟨wired _ _ _ _,finite _ _ _ _ (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl),
    fun x hx y hy => ⟨running d (pulses true) false hx,running e (recurring d _ x) true hy⟩⟩

theorem sharedCap (d e : Piece) {n : Nat} {x y : Stream} (shock : Brief n (weather x y)) (i : Nat) :
    let t := stagger d e
    (t.a y).paid x i + (t.b x).paid y i ≤ n+2 := by
  let p := clock true
  let q := spare d (slot false) x
  change (trial d p (slot false)).paid x i + (trial e q (slot true)).paid y i ≤ _
  rw [Relay.bill,Relay.bill]
  have credit (s : Relay.Stage) : s.credit ≤ 1 := by cases s <;> decide
  have a := credit (point p (slot false) x i).atStage
  have b := credit (point q (slot true) y i).atStage
  have c := Nat.le_trans (jointHits p q x y i) (shock i)
  omega

/-- A general joint class. Quantifying over pairs inside the class
avoids assuming that every recombination of their marginals is legal. -/
def Covers (t : Pair) (R : Stream → Stream → Prop) (budget : Nat) : Prop :=
  ∀ x y, R x y →
    Succeeds ((t.a y).state x) ∧ Succeeds ((t.b x).state y) ∧
    (∀ n, ∃ k, ∀ v z, R v z → Agree k x v → Agree k y z → ∀ i, i ≤ n →
      (t.a y).state x i = (t.a z).state v i ∧ (t.b x).state y i = (t.b v).state z i) ∧
    ∀ i, (t.a y).paid x i + (t.b x).paid y i ≤ budget

def Achieves (t : Pair) (R : Stream → Stream → Prop) (budget : Nat) :=
  t.Wired ∧ Covers t R budget

/-- This lower bound needs no restriction on outlet geometry. -/
theorem sharedLower {t : Pair} {R : Stream → Stream → Prop} {n b : Nat}
    (both : ∀ w, Brief n w → R w w) (ok : Covers t R b) : n+2 ≤ b := by
  have f : t.diagonal.Finite (Brief n) := by
    intro w hw j
    obtain ⟨k,h⟩ := (ok _ _ (both w hw)).2.2.1 j
    exact ⟨k,fun v hv e i hi => (h v v (both v hv) e e i hi).1⟩
  have win : t.diagonal.Wins (Brief n) := fun w hw => (ok _ _ (both w hw)).1
  obtain ⟨w,i,hw,_,high⟩ := exceeds f win (exposedBrief n)
  obtain ⟨_,right,_,cap⟩ := ok _ _ (both w hw)
  obtain ⟨j,hj⟩ := right.2.1
  have low := (t.b w).replenished w (right.1 j) (hj j (Nat.le_refl _))
  have a : n+1 ≤ (t.a w).paid w (max i j) :=
    Nat.le_trans (show n+1 ≤ (t.a w).paid w i from high) (grows _ (Nat.le_max_left _ _))
  have c : 1 ≤ (t.b w).paid w (max i j) :=
    Nat.le_trans (show 1 ≤ (t.b w).paid w j by omega) (grows _ (Nat.le_max_right _ _))
  have joint := Nat.add_le_add a c
  exact Nat.le_trans joint (cap _)

private theorem separates {x y : Stream} {n : Nat}
    (h : Brief n (weather x y)) : Lasting x ∧ Lasting y := by
  obtain ⟨k,hk⟩ := stabilizes h
  exact ⟨⟨k,fun i hi => (Bool.and_eq_true _ _ |>.mp (hk i hi)).1⟩,
    ⟨k,fun i hi => (Bool.and_eq_true _ _ |>.mp (hk i hi)).2⟩⟩

/-- Includes exactly shared weather, arbitrary subsets of the affected
junctions, and any intermediate class satisfying these two inclusions. -/
theorem weatherIff (d e : Piece) {R : Stream → Stream → Prop} {n : Nat}
    (both : ∀ w, Brief n w → R w w)
    (few : ∀ x y, R x y → Brief n (weather x y)) (b : Nat) :
    (∃ t : Pair, (t.a (late 0)).tag = d ∧ (t.b (late 0)).tag = e ∧ Achieves t R b) ↔
      n+2 ≤ b := by
  constructor
  · rintro ⟨_,_,_,ok⟩; exact sharedLower both ok.2
  · intro le
    obtain ⟨wire,fin,ok⟩ := staged d e
    refine ⟨stagger d e,rfl,rfl,wire,?_⟩
    intro x y h
    obtain ⟨hx,hy⟩ := separates (few _ _ h)
    refine ⟨(ok _ hx _ hy).1,(ok _ hx _ hy).2,?_,fun i => Nat.le_trans (sharedCap d e (few _ _ h) i) le⟩
    intro j
    obtain ⟨k,hk⟩ := fin x hx y hy j
    refine ⟨k,fun v z hz => ?_⟩
    obtain ⟨a,c⟩ := separates (few _ _ hz)
    exact hk _ a _ c

theorem sameIff (d e : Piece) (n b : Nat) :
    (∃ t : Pair, (t.a (late 0)).tag = d ∧ (t.b (late 0)).tag = e ∧
      Achieves t (fun x y => x = y ∧ Brief n x) b) ↔ n+2 ≤ b := by
  refine weatherIff d e (fun _ h => ⟨rfl,h⟩) ?_ b
  rintro x y ⟨rfl,h⟩
  have e : weather x x = x := funext (fun i => Bool.and_self _)
  rw [e]; exact h

theorem independentIff (d e : Piece) (n m b : Nat) :
    (∃ t : Pair, (t.a (late 0)).tag = d ∧ (t.b (late 0)).tag = e ∧
      t.Wired ∧ t.Finite (Brief n) (Brief m) ∧ t.Both (Brief n) (Brief m) ∧
      t.TotalCap (Brief n) (Brief m) b) ↔ n+1+(m+1) ≤ b := by
  constructor
  · rintro ⟨_,_,_,_,f,g,c⟩
    exact combinedLower f g (exposedBrief n) (exposedBrief m) c
  · intro le
    let t := priority d e Relay.free Relay.free
    refine ⟨t,rfl,rfl,wired _ _ _ _,finite _ _ _ _ (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl),fun x hx y hy =>
        ordinary d e x (stabilizes hx) y (stabilizes hy),?_⟩
    intro x hx y hy i
    exact Nat.le_trans (Nat.add_le_add (Relay.fixedBill d (clock true) n x hx i)
      (Relay.fixedBill e (spare d Relay.free x) m y hy i)) le

#print axioms onSlot
#print axioms staged
#print axioms jointHits
#print axioms sharedCap
#print axioms sharedLower
#print axioms weatherIff
#print axioms sameIff
#print axioms independentIff
end ReturnFuel.Common
