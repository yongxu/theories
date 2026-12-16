import TableLog
import TwoRanks
import LaterDelivery
import RouteMiss

/-! Fix a single five-event table including all 64 test slots
and a single reversible model that answers it correctly forever.
Any finite run, augmented by arbitrary finite terminal bills and
bounded interactive experiments, agrees with a 3+1 dimensional
model where a particular rejection later fails in both clocks. -/
namespace Relay.TrackPlan
noncomputable section
open Filter Lattice Set Radar Radar.CausalCuts

def SplitCell {H D : TrackPlan Sites} (h : Function.Surjective H.jump)
    (d : Function.Surjective D.jump) (X Y : Stamp) :=
  (H.medium h).Blocked X Y ∧ (H.medium h).BlockedRound X Y ∧
  (¬(D.medium d).Blocked X Y) ∧ (¬(D.medium d).BlockedRound X Y) ∧
  (D.medium d).BothLater X Y

theorem dispute {H D : TrackPlan Sites} (h : Function.Surjective H.jump)
    (d : Function.Surjective D.jump) {p : Fin 5 → Stamp}
    {y z : Set (Fin 5) → Stamp}
    (top : ∀ m : ℕ, 0 < m → (H.medium h).BothTables p y z m)
    (change : (D.medium d).Broken p y z) :
    ∃ (A : Set (Fin 5)) (i : Fin 5), i ∉ A ∧
      (SplitCell (H := H) (D := D) h d (p i) (y A) ∨
       SplitCell (H := H) (D := D) h d (z A) (p i)) := by
  have cell (X Y : Stamp) (later : (D.medium d).BothLater X Y)
      (no : ∀ m : ℕ, 0 < m → ¬(H.medium h).SendsBefore X Y m ∧
        ¬(H.medium h).ReturnsBefore X Y m) :
      SplitCell (H := H) (D := D) h d X Y := by
    obtain ⟨m,a,b,c⟩ := ((eventually_gt_atTop (0:ℕ)).and later).exists
    obtain ⟨u,v⟩ := H.denial h X Y
    obtain ⟨s,t⟩ := D.denial d X Y
    exact ⟨u.mpr (fun ⟨l,i,q⟩ => (no l i).1 q),v.mpr (fun ⟨l,i,q⟩ => (no l i).2 q),
      fun e => s.mp e ⟨m,a,b⟩,fun e => t.mp e ⟨m,a,c⟩,later⟩
  obtain ⟨A,i,n,q⟩ := change
  refine ⟨A,i,n,q.imp (fun b => cell _ _ b ?_) (fun b => cell _ _ b ?_)⟩
  · exact fun m a => ⟨((top m a).1 A i).1.not.mpr n,((top m a).2 A i).1.not.mpr n⟩
  exact fun m a => ⟨((top m a).1 A i).2.not.mpr n,((top m a).2 A i).2.not.mpr n⟩

theorem false_five :
    ∃ (H : TrackPlan Sites) (h : Function.Surjective H.jump)
      (p : Fin 5 → Stamp) (y z : Set (Fin 5) → Stamp),
      H.Shape 4 Lattice.four ∧
      (∀ m : ℕ, 0 < m → (H.medium h).BothTables p y z m) ∧
      ∀ (F : Finset Sites) (N : ℕ),
        ∃ (D : TrackPlan Sites) (d : Function.Surjective D.jump),
          let M := D.medium d
          D.Shape 3 halves ∧ D.SameData H F N ∧
          Medium.FourOnly M.SendsBefore ∧ Medium.FourOnly M.ReturnsBefore ∧
          (∀ m : ℕ, 0 < m → m ≤ max N 1 → M.BothTables p y z m) ∧
          (∃ (A : Set (Fin 5)) (i : Fin 5), i ∉ A ∧
            (SplitCell (H := H) (D := D) h d (p i) (y A) ∨
             SplitCell (H := H) (D := D) h d (z A) (p i))) := by
  classical
  obtain ⟨C⟩ := catalog_exists Sites
  obtain ⟨p,y,z,e⟩ := C.five
  refine ⟨C.slow,C.all,p,y,z,C.high,e,?_⟩
  intro F N
  let B := max N 1
  have k := bills_finite (((finite_range p).union (finite_range y)).union (finite_range z)) B
  obtain ⟨m,_,copy⟩ := C.replicate (F ∪ k.toFinset) B
  let D := C.fast m
  let M := D.medium C.all
  have same : D.SameData C.slow F N := by
    obtain ⟨a,b,clocks,logs,deliver⟩ := copy
    have le : N ≤ B := le_max_left _ _
    exact ⟨a,b,fun x r => clocks x (Finset.mem_union_left _ r),
      fun w i z t => logs w i z (t.trans le),
      fun x y n t => deliver x y n (t.trans le)⟩
  have upTo (l : ℕ) (pos : 0 < l) (le : l ≤ B) : M.BothTables p y z l :=
    copy.tables C.all C.all (fun _ r => Finset.mem_union_right _ (k.mem_toFinset.mpr r))
      le (e l pos)
  obtain ⟨a,b⟩ := C.only_four m
  refine ⟨D,C.all,C.low m,same,a,b,upTo,?_⟩
  have rate : ∀ x, M.clock.rate x = ‖halves x‖ :=
    C.rate halves (C.sizes Lattice.four) m
  have u := (Travel.faithful _ M.clock rate).2
  apply dispute C.all C.all e
  exact M.broken (fun x => (rate x).trans (u x))
    (upTo 1 (by decide) (le_max_right _ _)).1 a.2

end
end Relay.TrackPlan
