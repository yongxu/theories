import Relay

/-!
# Finite budgets, for an arbitrary admitted class of width histories

At the start of a trial with r further losses affordable, ask for a
window only against the histories still exposed at level r. Landing
on a short tick therefore eliminates those histories. This *deduction*
is what makes spending a further carrier legitimate.
-/
namespace ReturnFuel.Relay

open Trials
open ReturnPass (Piece)

variable {D : Stream → Prop} {w : Stream} {p : Stream} {n : Nat}

theorem later (ok : Window D w n) (a : Nat) : Window D w (n+2*a) := by
  intro v hv same j
  rw [show n+2*a+1+2*j = n+1+2*(a+j) by omega]
  exact ok v hv (fun i hi => same i (by omega)) _

private theorem carry {v : Stream} (ok : Window D w n) (h : Agree n w v) :
    Window D v n := fun _ hx a => ok _ hx (fun i hi => (h i hi).trans (a i hi))

/-- The test concerns the set of admitted histories. It may not be
computable. It needs only widths *before* this decision, even when
the impossible competitors in forceLoss can preview finite futures. -/
noncomputable def permit (D : Stream → Prop) (b : Nat) : Permit := by
  classical
  exact fun m w i => decide (Window (Exposed D (b-m)) w i)

theorem yes (D : Stream → Prop) (b m : Nat) (w : Stream) (i : Nat) :
    permit D b m w i = true ↔ Window (Exposed D (b-m)) w i := by
  classical
  exact decide_eq_true_iff

theorem past (D : Stream → Prop) (b m : Nat) (w v : Stream) (i : Nat)
    (h : Agree i w v) : permit D b m w i = permit D b m v i := by
  apply Bool.eq_iff_iff.mpr
  rw [yes,yes]
  exact ⟨fun ok => carry ok h,fun ok => carry ok (fun j a => (h j a).symm)⟩

/-- The condition tracks the pending commitment to the parity chosen
at the last start, even if new information narrows the class further. -/
def Promise (D : Stream → Prop) (w : Stream) (b i : Nat) (x : Point) : Prop :=
  x.misses ≤ b ∧ ¬ Exposed D (b-x.misses+1) w ∧
  (Exposed D (b-x.misses) w →
    match x.atStage with
    | .launch | .receive => ∀ j, w (i+2*j) = true
    | .stay => ∀ j, w (i+1+2*j) = true
    | _ => True)

private theorem landed {b i m : Nat} (hw : D w)
    (hm : m ≤ b) (good : ¬ Exposed D (b-m+1) w)
    (guard : Exposed D (b-m) w → ∀ j, w (i+2*j) = true) :
    Promise D w b (i+1) ⟨m+(!w i).toNat, if w i then .stay else .miss⟩ := by
  cases h : w i
  · have free : ¬ Exposed D (b-m) w := fun a => Bool.noConfusion (h.symm.trans (guard a 0))
    have lt : m < b := by
      apply Nat.lt_of_not_ge
      intro le
      rw [Nat.sub_eq_zero_of_le le] at free
      exact free hw
    refine ⟨lt,?_,fun _ => trivial⟩
    change ¬ Exposed D (b-(m+1)+1) w
    rwa [show b-(m+1)+1=b-m by omega]
  · refine ⟨hm,good,fun a j => ?_⟩
    rw [show i+1+1+2*j = i+2*(j+1) by omega]
    exact guard a _

theorem keep {b : Nat} (hw : D w) (ok : ¬ Exposed D (b+1) w) (i : Nat) :
    Promise D w b i (point p (permit D b) w i) := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,ok,fun _ => trivial⟩
  | succ i ih =>
    rw [point]
    generalize point p (permit D b) w i = x at ih ⊢
    rcases x with ⟨m,s⟩
    obtain ⟨hm,good,guard⟩ := ih
    dsimp only at hm good guard ⊢
    cases s with
    | launch | receive => exact landed hw hm good guard
    | stay => exact ⟨hm,good,guard⟩
    | rest | miss => cases h : p i <;> exact ⟨hm,good,fun _ => trivial⟩
    | ready =>
      cases h : permit D b m w i
      · exact ⟨hm,good,fun _ => trivial⟩
      · exact ⟨hm,good,fun a => (yes ..).mp h w a (fun _ _ => rfl)⟩

private theorem allow {b : Nat} (hw : D w) (ok : ¬ Exposed D (b+1) w) :
    Allowed p (permit D b) w := by
  intro i _
  have q := (keep (p:=p) hw ok i).2.1
  let m := (point p (permit D b) w i).misses
  have h : ∃ n, Window (Exposed D (b-m)) w n := by
    apply Classical.byContradiction
    intro no
    exact q ⟨hw,no⟩
  obtain ⟨n,hn⟩ := h
  exact ⟨n+2*i,by omega,(yes ..).mpr (later hn i)⟩

theorem maximum (f : Nat → Nat) (bound : Nat) (small : ∀ i, f i ≤ bound) :
    ∃ i, ∀ j, f j ≤ f i := by
  classical
  induction bound with
  | zero => exact ⟨0,fun j => Nat.le_trans (small j) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases h : ∃ i, f i = b+1
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun j => by rw [hi]; exact small j⟩
    · exact ih (fun j => by have a := small j; have u : f j ≠ b+1 := fun e => h ⟨j,e⟩; omega)

theorem eventuallyClear {u : Permit} {b : Nat} (small : ∀ i, (point p u w i).misses ≤ b) :
    ∃ k, Clear p u w k := by
  obtain ⟨k,best⟩ := maximum _ b small
  refine ⟨k,fun i ki right => ?_⟩
  have bigger : (point p u w k).misses ≤ (point p u w i).misses := by
    clear right
    induction ki with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  have stop : (point p u w (i+1)).misses ≤ (point p u w k).misses := best _
  rw [point] at stop
  simp only [Stage.hit,right,Bool.true_and] at stop
  cases h : w i
  · rw [h] at stop
    exact False.elim (Nat.not_lt_of_le bigger stop)
  · rfl

theorem feasible (d : Piece) {b : Nat} (power : Recurrent p)
    (empty : ∀ w, ¬ Exposed D (b+1) w) :
    let t := trial d p (permit D b)
    t.Wins D ∧ t.Limit D (b+1) := by
  constructor
  · intro v hv
    obtain ⟨k,clear⟩ := eventuallyClear (p:=p) (u:=permit D b) (w:=v)
      (fun i => (keep hv (empty v) i).1)
    exact succeeds d _ _ _ power (allow hv (empty v)) clear
  · intro v hv i
    rw [bill]
    have a := (keep (p:=p) hv (empty v) i).1
    have c (s : Stage) : s.credit ≤ 1 := by cases s <;> decide
    exact Nat.add_le_add a (c _)

/-- A necessary and sufficient condition stated entirely on the input
class. The upper bound uses a fixed route, a pressure linkage and a
past-width test at starts. Supply can be arbitrarily sparse. -/
theorem budgetIff (d : Piece) (D : Stream → Prop) (b : Nat) (power : Recurrent p) :
    (∃ t : Trials, t.tag = d ∧ t.Uses p ∧ t.Finite D ∧ t.Wins D ∧ t.Limit D (b+1)) ↔
    ∀ w, ¬ Exposed D (b+1) w := by
  refine ⟨fun ⟨_,_,_,fin,win,cap⟩ => necessaryLimit fin win cap, fun empty => ?_⟩
  exact ⟨trial d p (permit D b),rfl,access _ _ _,finite _ _ _ _ (past D b),feasible d power empty⟩

#print axioms past
#print axioms keep
#print axioms feasible
#print axioms budgetIff
end ReturnFuel.Relay
