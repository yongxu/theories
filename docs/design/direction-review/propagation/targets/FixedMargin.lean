import TooSoon
import ActualDates

/-! Use the actual date and station assignments to rule out
a fixed earlier reading for both control sets. The second test
keeps simultaneous launch at the designated terminals. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

open Filter Topology Set Radar Radar.Gradiometer Medium
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : G →+ V}
    {g : Radar.Metric V} {e b c : V} {p : g.Basis3 e b c} {s r d : ℝ} {m k : ℕ → ℕ}

def NoHeadStart (D : TrackPlan G) (h : Function.Surjective D.jump) (C B : Stations G) :=
  ∀ s t, ¬ (D.medium h).Timely id (C.visit s) (B.visit t) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, ∀ j,
      (Delivers D.controls j (port (ground ((C.visit s).site i)))
          (port (ground ((B.visit t).site i))) ∨
       Delivers D.localKeys j (port (ground ((C.visit s).site i)))
          (port (ground ((B.visit t).site i)))) →
        ((B.visit t).date i:ℝ) - (C.visit s).date i + i*ε < j

theorem no_head_start (h : Function.Surjective D.jump) (all : (D.medium h).AllTargets a)
    (rate : ∀ x, (D.medium h).clock.rate x = ‖a x‖)
    (U : Representation (D.medium h) a id) {A : Ruler (ℝ × V)} (C B : Clock A.frame p) :
    D.NoHeadStart h (U.row C) (U.row B) := by
  obtain ⟨sync,size⟩ := Travel.faithful a (D.medium h).clock rate
  intro s t fail
  have ok := (U.placed (C.pos s)).excluded (U.placed (B.pos t)) sync
    (uniform_iff.mp (D.medium h).converting) size tendsto_id all
  obtain ⟨ε,e,v⟩ := ok.mp fail
  refine ⟨ε,e,?_⟩
  filter_upwards [v] with i w
  rintro j (z|z)
  · exact w () () j z
  · exact w () () j ((D.solo _ _ _).mp z)

def Misses (D : TrackPlan G) (X Y : ℕ → G) (k : ℕ → ℕ) (v : ℝ) :=
  ∀ ε : ℝ, ε < v → ∀ᶠ i in atTop, ∀ j : ℕ, (j:ℝ) ≤ k i + i*ε →
    ¬ Together D.controls 0 (X i) (Y i) 0 j

theorem misses (h : Function.Surjective D.jump) {X Y : ℕ → G}
    (one : Scales k r) (both : Scales (fun i => D.bothTime h (X i) (Y i)) (s+r)) :
    D.Misses X Y k s := by
  have p : Tendsto (fun i : ℕ =>
      ((D.bothTime h (X i) (Y i):ℝ) - k i) / i) atTop (𝓝 s) := by
    simpa only [sub_div,add_sub_cancel_right] using (Tendsto.sub both one)
  intro ε e
  filter_upwards [p.eventually (lt_mem_nhds e),eventually_gt_atTop 0] with i u z
  have high := (lt_div_iff₀ (Nat.cast_pos.mpr z)).mp u
  intro j b q
  have w := Nat.cast_le (α := ℝ) |>.mpr ((opposite_iff h _ _ _).mp q)
  linarith

end
end Relay.TrackPlan
