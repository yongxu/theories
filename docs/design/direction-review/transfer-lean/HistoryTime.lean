import PastNeeded
import Prospective

/-!
# What did recording elapsed time add?

At each live physical state one may stop now or move to another live
state. No labels on the edges, choices or clocks are assumed. We use
the existing history construction. For the two proposed accounts,
only the length and endpoint of a history are needed.
-/
set_option autoImplicit false
namespace HistoryTime

open Intrinsic Intrinsic.System Possibility FutureRegions Ongoing Fulfillment
open Beforehand MenuTest Prospective PastNeeded

universe u
variable {S : Type u} {D : System S}

def Branches (D : System S) :=
  ∀ ⦃x⦄, D.Reach D.root x → Live D x →
    (∃ y, D.step x y ∧ Live D y) ∧ (∃ y, D.step x y ∧ ¬ Live D y)

def age (h : D.History) := h.val.2.length
def even (n : Nat) : Bool := n % 2 == 0

theorem tick (D : System S) : Tick D.history age := by
  intro h k e
  exact (congrArg List.length e.2).trans (List.length_cons ..)

theorem available (h : D.History) : Live D.history h ↔ Live D (endpoint h) := by
  constructor
  · exact fun ⟨_,e⟩ => ⟨_,history_step_proj e⟩
  · rintro ⟨_,e⟩
    obtain ⟨_,l,_,_⟩ := history_step_lift_unique h e
    exact ⟨_,l⟩

theorem lift (br : Branches D) : Branches D.history := by
  intro h r live
  obtain ⟨⟨y,e,l⟩,⟨z,g,d⟩⟩ := br (project r) ((available h).mp live)
  obtain ⟨u,hu,rfl,_⟩ := history_step_lift_unique h e
  obtain ⟨v,hv,rfl,_⟩ := history_step_lift_unique h g
  exact ⟨⟨u,hu,(available u).mpr l⟩,⟨v,hv,fun a => d ((available v).mp a)⟩⟩

theorem switch (n : Nat) : even (n+1) ≠ even n := by
  unfold even
  cases h : (n+1)%2 == 0 <;> cases k : n%2 == 0 <;> simp_all <;> omega

theorem supply (br : Branches D) : Supply D.history D.history.root age even := by
  refine ⟨tick D,fun b => ⟨!b,by cases b <;> decide⟩,?_⟩
  intro h r l b
  obtain ⟨⟨y,e,ly⟩,⟨x,d,dx⟩⟩ := lift br r l
  obtain ⟨z,u,dz⟩ := (lift br (r.tail e) ly).2
  have ne : even (age z) ≠ even (age x) := by
    rw [tick D u,tick D e,tick D d]
    exact switch _
  by_cases one : even (age x) = b
  · exact ⟨x,.ofStep d,dx,one⟩
  · refine ⟨z,(Reach.ofStep e).tail u,dz,?_⟩
    cases b <;> cases he : even (age x) <;> cases hz : even (age z) <;> simp_all

theorem repeated (br : Branches D) {s : Sequence D.history}
    (obs : RecordsStops D.history.root s) : Repeated s := by
  intro i
  obtain ⟨x,e,d⟩ := (lift br (Prospective.active obs.1 i) (goes s i)).2
  exact ⟨i,Nat.le_refl _,x,(obs.2 i x).mpr ⟨e,d⟩⟩

theorem meets (dir : DirectedAt D D.root) (h k : D.History) : Meets D.history endpoint h k := by
  apply (PastNeeded.historyIff _ _).mpr
  intro t ht
  exact dir _ _ (project (D.history_laws.rooted k))
    ((project (D.history_laws.rooted h)).trans ht)

/-- One and the same member of *any* explaining family must tell the
immediate stop from arbitrarily late stops at the same physical endpoint.
No assumption that all unchosen live options are rejected. -/
theorem lateSplit (dir : DirectedAt D D.root)
    {s : Sequence D.history} {f : (D.History → Prop) → Prop}
    (fit : ExplainsAll s f)
    {i : Nat} {y : D.History} (denied : s.reject i y) (dead : ¬ Live D.history y) :
    ∃ p, f p ∧ ¬ p y ∧ ∀ n, ∃ u, D.history.Reach (s.atTime n) u ∧
      D.history.Reach (s.atTime (i+1)) u ∧ n ≤ age u ∧ age y < age u ∧ endpoint u = endpoint y ∧ p u := by
  obtain ⟨p,m,hit,miss,_⟩ := atDecision s fit denied (meets dir _ _)
  have live : ∀ n, May D.history (s.atTime n) p :=
    remains s fit m (RouteOpportunity.earlier _ (later s (Nat.zero_le _)) p hit)
  have valid := (CommonOrigin.readIff.mp (fit 0)).1 p m
  have clock (n : Nat) : n ≤ age (s.atTime n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [tick D (s.step n)]
      exact Nat.succ_le_succ ih
  refine ⟨p,m,fun h => miss ⟨y,.refl _,h⟩,?_⟩
  intro n
  let j := max (i+1) (max n (age y+1))
  obtain ⟨u,v,r,w,eq,h,_⟩ := meetsIff.mp (meets dir _ y) p valid (live j) miss
  have high : j ≤ age u := thresholdsStable (tick D) _ ⟨j,rfl⟩ r (clock j)
  have inext : i+1 ≤ j := Nat.le_max_left ..
  have both : max n (age y+1) ≤ j := Nat.le_max_right ..
  have nj := Nat.le_trans (Nat.le_max_left ..) both
  have yj := Nat.le_trans (Nat.le_max_right ..) both
  exact ⟨u,(later s nj).trans r,(later s inext).trans r,Nat.le_trans nj high,
    Nat.le_trans yj high,eq.trans (congrArg endpoint (still dead w)),h⟩

/-- Even a two-state system whose every position can reach the
same stop suffices. This witnesses simultaneous satisfiability of
the premises. No observation or choice function is stored in it. -/
def loop : System Bool where
  root := true
  step x _ := x = true

theorem small :
    Branches loop ∧ DirectedAt loop loop.root ∧ Live loop.history loop.history.root := by
  have go : Live loop true := ⟨false,rfl⟩
  have stop : ¬ Live loop false := fun ⟨_,e⟩ => Bool.false_ne_true e
  have endAt : ∀ x, loop.Reach x false := by
    intro x
    cases x with
    | false => exact .refl _
    | true => exact .ofStep (by rfl)
  refine ⟨?_,fun x y _ _ => ⟨false,endAt x,endAt y⟩,(available _).mpr go⟩
  intro x _ live
  obtain ⟨_,e⟩ := live
  exact ⟨⟨true,e,go⟩,⟨false,e,stop⟩⟩

theorem actual :
    ∃ s : Sequence loop.history, Repeated s ∧
      Reports loop.history.root s (Thresholds age) ∧
      Reports loop.history.root s (Stops loop.history age even) := by
  obtain ⟨br,_,live⟩ := small
  obtain ⟨s,obs⟩ := existsRun (supply br) live
  have both := rules (supply br) s
  exact ⟨s,repeated br obs,both.1.mpr obs,both.2.mpr obs⟩

#print axioms tick
#print axioms available
#print axioms lift
#print axioms switch
#print axioms supply
#print axioms repeated
#print axioms meets
#print axioms lateSplit
#print axioms small
#print axioms actual

end HistoryTime
