import WriteRun
import SharedCalendar

/-! Even fixing the whole initial state cannot help a sequence
of shared switches answer every pair of independent middle launches.
Each final bit has a single input location. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}
  {x y : G} {m k n : ℕ} {z z' : State G}
open scoped Classical

variable {f g : State G → State G} {i j w : Site G}

theorem original (r : Run D.controls n f) (i : Site G) : ∃ j, Carries f j i := by
  apply single_source (D := D) (n := n)
  induction r with
  | empty => exact .empty
  | rest _ ih => exact .rest ih
  | next _ a ih => exact .next ih (D.included _ a)

theorem read_two (r : Run D.controls m f) (t : Run D.controls n g)
    (test : ∀ s u, let q := f (put (put z i s) j u)
                   q w = u ∧ g (put q w false) j = s) :
    Carries f j w ∧ Carries (g ∘ f) i j := by
  obtain ⟨a,ha⟩ := original r w
  obtain ⟨b,hb⟩ := original t j
  obtain ⟨d,hd⟩ := original r b
  have e : a = j := by
    by_contra h
    have v := (test false false).1
    have p := (test false true).1
    rw [ha,elsewhere _ _ _ _ h] at v p
    exact Bool.false_ne_true (v.symm.trans p)
  have k : b ≠ w := by
    rintro rfl
    have v := (test true false).2
    rw [hb,put_self] at v
    contradiction
  have l : d = i := by
    by_contra h
    have v := (test false false).2
    have p := (test true false).2
    rw [hb,elsewhere _ _ _ _ k,hd] at v p
    by_cases q : d = j
    · rw [q,put_self] at p
      contradiction
    rw [elsewhere _ _ _ _ q,elsewhere _ _ _ _ h] at v p
    exact Bool.false_ne_true (v.symm.trans p)
  exact ⟨e ▸ ha,l ▸ hd.serial hb⟩

theorem trial_required (h : Trial D.controls x y m k (fun ok => ∃ z, ok z)) :
    Together D.controls 0 x y 0 k := by
  obtain ⟨l,_,a,b,c,f,g,_,_,_,_,p,q,_,z,r⟩ := h
  let v := c (put (b (put (a (put z (ground 0) false)) (ground 0) false)) (ground x) false)
  refine ⟨m,k-m,by omega,.inl ⟨f,g,p,q,read_two (z := v) p q ?_⟩⟩
  intro s t
  have u := (r false false false s t false false).2.2.2
  exact ⟨u.1,u.2.1⟩

open Filter
theorem TrialRecord.separates {h : Function.Surjective D.jump} {d : ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : G →+ V}
    (p : D.TrialRecord h a d) :
    ∃ C B : Stations G, ∃ X Y : ℕ → G, ∃ m k : ℕ → ℕ,
      Marks C B d X Y m k ∧ D.NoHeadStart h C B ∧ D.NoHeadStart h B C ∧
      D.Misses X Y k (2*Real.sin d) ∧ Scales m (Real.sin d) ∧ Scales k (Radar.Gradiometer.radius d) ∧
      ∀ᶠ i in atTop,
        Trial D.localKeys (X i) (Y i) (m i) (k i) (fun ok => ∀ z, ok z) ∧
        ¬ Trial D.controls (X i) (Y i) (m i) (k i) (fun ok => ∃ z, ok z) := by
  obtain ⟨C,B,X,Y,m,k,_,_,_,_,_,_,_,v,w,t,r,p,q,_,u⟩ := p
  refine ⟨C,B,X,Y,m,k,r,v,w,t,p,q,?_⟩
  filter_upwards [u] with i w
  exact ⟨w.1.trial,fun e => w.2 (trial_required e)⟩

end
end Relay.TrackPlan
