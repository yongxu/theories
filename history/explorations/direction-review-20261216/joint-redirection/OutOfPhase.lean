import EveryPair

/-! Same six ordered pairs once per round. All offers involving the
third place occur while the other endpoint cannot reach it. -/
set_option autoImplicit false
namespace Division.Return.OpenContact.Phase
open Division.Demo JointDecision.Field

def value (i : I) : ℤ := if i = m then 1 else if i = a then -1 else 0
def start : State I K := ⟨line,value⟩

theorem reachable : Hub start.rows m ∧ Distributed start.rows start.data ∧
    ∃ w, datum start.rows w = start.data := by
  have zero : JointDecision.Field.balanced value := by
    simp [JointDecision.Field.balanced,value,m,a,Fintype.sum_option]
  exact ⟨Demo.reaches.2.1,JointDecision.Field.origin.mpr ⟨Demo.origin.formed,zero⟩,
    (lineExact.range _).mpr zero⟩

def edge : ℕ → I × I
  | 0 => (a,b)
  | 1 => (b,a)
  | 2 => (m,b)
  | 3 => (a,m)
  | 4 => (m,a)
  | _ => (b,m)

def schedule (n : ℕ) := edge (n%6)

theorem once : ∀ i j : I, i ≠ j → ∃! k : Fin 6, edge k.val = (i,j) := by
  simp only [ExistsUnique]
  decide

theorem often : recurs schedule := by
  intro i j ne n
  obtain ⟨k,e,_⟩ := once i j ne
  exact ⟨6*n+k.val,by omega,by rw [schedule,show (6*n+k.val)%6 = k.val by omega,e]⟩

def atCenter (r : State I K) (x y : I) :=
  Hub r.rows x ∧ r.data x = 1 ∧ r.data y = 0 ∧ r.data a = -1

theorem noLink {r : State I K} {x i j : I} (h : Hub r.rows x) (ix : i ≠ x) (jx : j ≠ x) :
    meet r i j = r := by
  apply miss
  intro yes
  have on := ((Amount.admissible h _ _ _).mp yes).2
  exact ((h.exact on.1).mp on).elim ix jx

theorem swaps {r : State I K} {x y : I} (p : atCenter r x y)
    (yx : y ≠ x) (ax : a ≠ x) (ay : a ≠ y) :
    atCenter (meet r x y) y x ∧ meet r x y ≠ r := by
  obtain ⟨hub,hx,hy,ha⟩ := p
  have on := hub.forward yx
  have yes := (Amount.admissible hub r.data x y).mpr ⟨by rw [hx];decide,on⟩
  obtain ⟨e,now,z,d⟩ := fire hub yes
  refine ⟨⟨now,?_,z,((untouched hub yes ax ay).2.trans ha)⟩,d⟩
  rw [e]
  exact (passes_unit r.data on.1 on.2.1).2.trans (by rw [hx,hy,zero_add])

theorem three {x y : I} (yx : y ≠ x) (ax : a ≠ x) (ay : a ≠ y)
    (n : ℕ) (h : atCenter (run start schedule n) x y)
    (one : schedule n = (a,y)) (two : schedule (n+1) = (y,a)) (three : schedule (n+2) = (x,y)) :
    atCenter (run start schedule (n+3)) y x ∧ moved start schedule (n+2) := by
  have first : run start schedule (n+1) = run start schedule n := by
    rw [run,one];exact noLink h.1 ax yx
  have second : run start schedule (n+2) = run start schedule n := by
    rw [run,first,two];exact noLink h.1 yx ax
  have last : run start schedule (n+3) = meet (run start schedule n) x y := by
    rw [run,second,three]
  rw [moved,last,second]
  exact swaps h yx ax ay

theorem whole (n : ℕ) : atCenter (run start schedule (6*n)) m b := by
  induction n with
  | zero => exact ⟨reachable.1,by decide,by decide,by decide⟩
  | succ n ih =>
    have p := three (by decide : b ≠ m) (by decide) (by decide) (6*n) ih
      (by rw [schedule,show 6*n%6 = 0 by omega];rfl)
      (by rw [schedule,show (6*n+1)%6 = 1 by omega];rfl)
      (by rw [schedule,show (6*n+2)%6 = 2 by omega];rfl)
    have q := three (by decide : m ≠ b) (by decide) (by decide) (6*n+3) p.1
      (by rw [schedule,show (6*n+3)%6 = 3 by omega];rfl)
      (by rw [schedule,show (6*n+3+1)%6 = 4 by omega];rfl)
      (by rw [schedule,show (6*n+3+2)%6 = 5 by omega];rfl)
    rw [show 6*n.succ = 6*n+3+3 by omega]
    exact q.1

theorem forever : keepsMoving start schedule := by
  intro n
  exact ⟨6*n+2,by omega,(three (by decide : b ≠ m) (by decide) (by decide) (6*n) (whole n)
      (by rw [schedule,show 6*n%6 = 0 by omega];rfl)
      (by rw [schedule,show (6*n+1)%6 = 1 by omega];rfl)
      (by rw [schedule,show (6*n+2)%6 = 2 by omega];rfl)).2⟩

theorem bypass : omitted start schedule a := by
  obtain ⟨i,p,_⟩ := (exclusion reachable.1 reachable.2.1 forever)
  have e : i = a := by
    have good := p.1
    have nonzero : i ≠ b := by rintro rfl;exact good.2 (by decide)
    have notHub : i ≠ m := by rintro rfl;exact reachable.1.large.ne good.1.symm
    exact (Demo.exhaust m b a i (by decide) (by decide) (by decide) nonzero).resolve_left notHub
  exact e ▸ p

end Division.Return.OpenContact.Phase
