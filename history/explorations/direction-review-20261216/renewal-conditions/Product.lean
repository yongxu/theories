import FirstClaim

/-!
# Independent width histories on the same regenerating line

A joint controller may share the whole finite observation between
the two junctions. If every pair of histories is admitted, one can
force the second bill *after* freezing the first. The sum bound is
attainable on the actual line, without a second energy source.
-/
namespace ReturnFuel.Common

open Trials
open ReturnPass (Piece)

variable {t : Pair} {D E : Stream → Prop}

theorem onlyA (fin : t.Finite D E) {y : Stream} (hy : E y) : (t.a y).Finite D := by
  intro x hx n
  obtain ⟨k,h⟩ := fin x hx y hy n
  exact ⟨k,fun v hv eq i hi => (h v hv y hy eq (fun _ _ => rfl) i hi).1⟩

theorem onlyB (fin : t.Finite D E) {x : Stream} (hx : D x) : (t.b x).Finite E := by
  intro y hy n
  obtain ⟨k,h⟩ := fin x hx y hy n
  exact ⟨k,fun z hz eq i hi => (h x hx z hz (fun _ _ => rfl) eq i hi).2⟩

/-- No hidden cost input. The physical state prefixes already
determine both the accumulated wear and the number reactivated. -/
theorem sameBill {a b : Trials} {x y : Stream} {n : Nat}
    (h : ∀ i, i ≤ n → a.state x i = b.state y i) : a.paid x n = b.paid y n := by
  have l : a.lost x n = b.lost y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change a.lost x n + (a.state x n).wear = b.lost y n + (b.state y n).wear
      rw [ih (fun i hi => h i (by omega)),h _ (Nat.le_succ _)]
  have c := a.balance x n
  rw [l,h n (Nat.le_refl _)] at c
  have := b.balance y n
  omega

theorem jointCost (fin : t.Finite D E) (ok : t.Both D E)
    {x y : Stream} {n m : Nat} (a : Exposed D n x) (b : Exposed E m y) :
    ∃ v z i, D v ∧ E z ∧ n+1 ≤ (t.a z).paid v i ∧ m+1 ≤ (t.b v).paid z i := by
  have left : (t.a y).Wins D := fun v hv => (ok v hv y (admitted b)).1
  obtain ⟨v,i,hv,_,high⟩ := exceeds (onlyA fin (admitted b)) left a
  obtain ⟨k,hk⟩ := fin v hv y (admitted b) i
  have right : (t.b v).Wins E := fun z hz => (ok v hv z hz).2
  obtain ⟨z,j,hz,_,loss,eq,_,alive⟩ := forceLoss (onlyB fin hv) right b k
  have h := hk v hv z hz (fun _ _ => rfl) eq
  have kept : (t.a y).paid v i = (t.a z).paid v i := sameBill (fun r hr => (h r hr).1)
  have bill := (t.b v).replenished z ((right z hz).1 j) alive
  rw [kept] at high
  exact ⟨v,z,max i j,hv,hz,Nat.le_trans high (grows _ (Nat.le_max_left _ _)),
    Nat.le_trans (show m+1 ≤ (t.b v).paid z j by omega) (grows _ (Nat.le_max_right _ _))⟩

theorem combinedLower (fin : t.Finite D E) (ok : t.Both D E)
    {x y : Stream} {n m l : Nat} (a : Exposed D n x) (b : Exposed E m y)
    (cap : t.TotalCap D E l) : n+1+(m+1) ≤ l := by
  obtain ⟨v,z,i,hv,hz,f,g⟩ := jointCost fin ok a b
  exact Nat.le_trans (Nat.add_le_add f g) (cap v hv z hz i)

private theorem lastLevel {k : Nat} (inhabited : ∃ x, D x)
    (bounded : ∀ n x, Exposed D n x → n ≤ k) :
    ∃ n x, Exposed D n x ∧ ∀ y, ¬ Exposed D (n+1) y := by
  classical
  let f := fun n => if ∃ x, Exposed D n x then n else 0
  have small (n : Nat) : f n ≤ k := by
    unfold f
    split
    · rename_i h
      obtain ⟨x,hx⟩ := h
      exact bounded n x hx
    · exact Nat.zero_le _
  obtain ⟨n,hn⟩ := Relay.maximum f k small
  have yes : ∃ x, Exposed D (f n) x := by
    unfold f
    split
    · assumption
    · exact inhabited
  obtain ⟨x,hx⟩ := yes
  refine ⟨f n,x,hx,fun y hy => ?_⟩
  have a : f (f n+1) = f n+1 := if_pos ⟨y,hy⟩
  exact Nat.not_succ_le_self _ (a ▸ hn (f n+1))

def Affordable (D E : Stream → Prop) (l : Nat) := ∃ n m : Nat,
  n+1+(m+1) ≤ l ∧ (∀ x, ¬ Exposed D (n+1) x) ∧ (∀ y, ¬ Exposed E (m+1) y)

theorem productIff (d e : Piece) (l : Nat) (dx : ∃ x, D x) (ey : ∃ y, E y) :
    (∃ t : Pair, (t.a (late 0)).tag = d ∧ (t.b (late 0)).tag = e ∧
      t.Wired ∧ t.Finite D E ∧ t.Both D E ∧ t.TotalCap D E l) ↔ Affordable D E l := by
  constructor
  · rintro ⟨s,_,_,_,fin,ok,cap⟩
    obtain ⟨x,hx⟩ := dx
    obtain ⟨y,hy⟩ := ey
    obtain ⟨n,v,a,lastA⟩ := lastLevel (k:=l) ⟨x,hx⟩ (fun n v nv => by
      have := combinedLower fin ok nv (n:=n) (m:=0) (y:=y) hy cap
      omega)
    obtain ⟨m,z,b,lastB⟩ := lastLevel (k:=l) ⟨y,hy⟩ (fun m z mz => by
      have := combinedLower fin ok a mz cap
      omega)
    exact ⟨n,m,combinedLower fin ok a b cap,lastA,lastB⟩
  · rintro ⟨n,m,le,a,b⟩
    let u := Relay.permit D n
    let v := Relay.permit E m
    obtain ⟨winA,lowA⟩ := Relay.feasible d (pulses true) a
    have right (x : Stream) := Relay.feasible e (recurring d u x) b
    refine ⟨priority d e u v,rfl,rfl,wired _ _ _ _,finite _ _ _ _ (Relay.past D n) (Relay.past E m),
      fun x hx y hy => ⟨winA x hx,(right x).1 y hy⟩,?_⟩
    exact fun x hx y hy i => Nat.le_trans
      (Nat.add_le_add (lowA x hx i) ((right x).2 y hy i)) le

#print axioms sameBill
#print axioms jointCost
#print axioms productIff
end ReturnFuel.Common
