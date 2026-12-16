import ReadTogether
import FixedMargin

/-! One instance of the clock experiment with both choices of
switches, the same original calendar, and the same port tests.
A fixed earlier alternative fails uniformly in all large runs. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

open Filter Topology Set Radar Radar.Gradiometer Medium
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : G →+ V}
    {g : Radar.Metric V} {e b c : V} {p : g.Basis3 e b c} {s r d : ℝ} {m k : ℕ → ℕ}

open Real Lattice
local notation "R" => Radar.Gradiometer.radius

def TrialRecord (D : TrackPlan G) (h : Function.Surjective D.jump)
    (a : G →+ V) (d : ℝ) :=
  let M := D.medium h
  ∃ (C B : Stations G) (X Y : ℕ → G) (m k : ℕ → ℕ),
    M.Waits id C ∧ M.Waits id B ∧ (∀ t, (C.visit t).site = 0) ∧ ¬ M.AffineRow a id C ∧
    Representation.Recorded (M := M) (N := id) C B (-arrival d) (-d) 0 ∧
    Representation.Recorded (M := M) (N := id) C B (-d) 0 d ∧
    Representation.Recorded (M := M) (N := id) C B 0 d (arrival d) ∧
    D.NoHeadStart h C B ∧ D.NoHeadStart h B C ∧
    D.Misses X Y k (2*sin d) ∧ Marks C B d X Y m k ∧ Scales m (sin d) ∧ Scales k (R d) ∧
    Scales (fun i => D.bothTime h (X i) (Y i)) (2*sin d + R d) ∧
    ∀ᶠ i in atTop, Fresh D.localKeys (X i) (Y i) (m i) (k i) ∧
      ¬ Together D.controls 0 (X i) (Y i) 0 (k i) ∧
      SeparatedRuns D.controls D.localKeys (X i) (Y i) (m i) (k i)

theorem actual_trial (h : Function.Surjective D.jump)
    (full : Submodule.span ℝ (range a) = ⊤) (rate : ∀ x, (D.medium h).clock.rate x = ‖a x‖)
    (all : (D.medium h).AllTargets a) (p : g.Basis3 e b c) (i : d ∈ Ioo (0:ℝ) 1) :
    D.TrialRecord h a d := by
  obtain ⟨S⟩ := site_table full
  obtain ⟨l,u⟩ := two_lengths i
  obtain ⟨m,k,a1,a2,t,v⟩ := congestion h rate all (Gradiometer.size p) (sine i) l u
    (S.near _) (S.near _)
  obtain ⟨B⟩ := calendar a1 a2 (sine i) l u
  let U := S.encode B h rate all
  obtain ⟨z,y,r,w,q⟩ := U.programmed p i
  refine ⟨U.row (falling p 0),U.row (falling p (mirror d)),_,_,m,k,z,y,?_,
    U.center_nonaffine tendsto_id p,r,w,q,no_head_start h all rate U _ _,
    no_head_start h all rate U _ _,misses h a2 t,S.marks B h rate all p i,a1,a2,t,?_⟩
  · intro s
    change S.addr (Y s 0 • e) = 0
    simp [Y,S.zero]
  filter_upwards [v] with i w
  exact ⟨w.1,w.2,separate_runs w⟩

theorem same_solo :
    ∃ D : TrackPlan (Grid 3), D.Shape 3 (grid 3) ∧
      (∀ k x y, Delivers D.localKeys k (port x) (port y) ↔
        Delivers D.controls k (port x) (port y)) ∧
      ∃ h : Function.Surjective D.jump, (D.medium h).AllTargets (grid 3) ∧
        ∀ d ∈ Ioo (0:ℝ) 1, D.TrialRecord h (grid 3) d := by
  obtain ⟨A⟩ := catalog_exists (Grid 3)
  have ready := A.grid_shape (fun _ => 0) 0
  obtain ⟨all,_,_⟩ := ready.placed A.all
  have z : (euclidean 3).Three := Radar.Metric.of_rank (by simp [E])
  obtain ⟨e,a,b,p⟩ := z
  exact ⟨_,ready,TrackPlan.solo _,A.all,all,fun _ i =>
    actual_trial A.all (full_grid 3) (A.rate _ _ _) all p i⟩

end
end Relay.TrackPlan
