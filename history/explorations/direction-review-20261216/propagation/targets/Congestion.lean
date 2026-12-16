import FreshBits

/-! One and the same choice of stations and dates. A change of
control, invisible to every individual delivery question, decides
whether all six declared transmissions can actually be run. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G] {D : TrackPlan G} {L : Lab (State G)}

open Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : G →+ V}
    (h : Function.Surjective D.jump) {X Y : ℕ → G} {e : V} {s r : ℝ}

def Scales (m : ℕ → ℕ) (s : ℝ) :=
  Tendsto (fun i => (m i:ℝ)/i) atTop (𝓝 s)

variable {m n : ℕ → ℕ}

theorem Scales.plus (p : Scales m s) (b : ℕ) : Scales (fun i => m i + b) s := by
  have k : Tendsto (fun i : ℕ => (b:ℝ)/i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Scales,Nat.cast_add,add_div,add_zero] using (Tendsto.add p k)

theorem Scales.twice (p : Scales m s) : Scales (fun i => 2*m i) (2*s) := by
  simpa only [Scales,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using
    (Tendsto.const_mul (2:ℝ) p)

theorem Scales.before (p : Scales m s) (q : Scales n r) (l : s < r) :
    ∀ᶠ i in atTop, m i < n i := by
  filter_upwards [Tendsto.eventually_lt p q l,eventually_gt_atTop 0] with i a b
  exact Nat.cast_lt (α := ℝ) |>.mp ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr b)).mp a)

theorem adjusted (p : Scales n r) :
    ∃ k : ℕ → ℕ, Scales k r ∧ ∀ i, n i ≤ k i ∧ k i ≤ n i + 4 ∧
      (m i < n i → n i + 5 < 2*m i →
        (D.medium h).clock.ticks (X i) = m i → (D.medium h).clock.ticks (Y i) = n i →
          Six D.localKeys (X i) (Y i) (m i) (k i)) := by
  have each (i : ℕ) : ∃ k, n i ≤ k ∧ k ≤ n i + 4 ∧
      (m i < n i → n i + 5 < 2*m i →
        (D.medium h).clock.ticks (X i) = m i → (D.medium h).clock.ticks (Y i) = n i →
          Six D.localKeys (X i) (Y i) (m i) k) := by
    by_cases ok : m i < n i ∧ n i + 5 < 2*m i ∧
        (D.medium h).clock.ticks (X i) = m i ∧ (D.medium h).clock.ticks (Y i) = n i
    · obtain ⟨a,b,c,d⟩ := ok
      obtain ⟨k,l,u,z⟩ := six_local h _ _ c d a b
      exact ⟨_,l,u,fun _ _ _ _ => z⟩
    · exact ⟨n i,le_rfl,by omega,fun a b c d => (ok ⟨a,b,c,d⟩).elim⟩
  choose k t using each
  refine ⟨k,?_,t⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le p (p.plus 4)
    (fun i => div_le_div_of_nonneg_right (Nat.cast_le.mpr (t i).1) (Nat.cast_nonneg _))
    (fun i => div_le_div_of_nonneg_right (Nat.cast_le.mpr (t i).2.1) (Nat.cast_nonneg _))

theorem congestion (rate : ∀ x, (D.medium h).clock.rate x = ‖a x‖)
    (all : (D.medium h).AllTargets a) (unit : ‖e‖ = 1) (pos : 0 < s)
    (lt : s < r) (up : r < 2*s) (x : Near a id X (s • e)) (y : Near a id Y (r • e)) :
    ∃ m k : ℕ → ℕ, Scales m s ∧ Scales k r ∧
      Scales (fun i => D.bothTime h (X i) (Y i)) (2*s+r) ∧
      ∀ᶠ i in atTop, Fresh D.localKeys (X i) (Y i) (m i) (k i) ∧
        ¬ Together D.controls 0 (X i) (Y i) 0 (k i) := by
  let m := fun i => (D.medium h).clock.ticks (X i)
  let n := fun i => (D.medium h).clock.ticks (Y i)
  have hr := pos.trans lt
  have l : Scales m s := by
    simpa only [Scales,m,id,norm_smul,Real.norm_eq_abs,abs_of_pos pos,unit,mul_one] using
      tick_limit h rate all tendsto_id x
  have u : Scales n r := by
    simpa only [Scales,n,id,norm_smul,Real.norm_eq_abs,abs_of_pos hr,unit,mul_one] using
      tick_limit h rate all tendsto_id y
  have edge : Scales (fun i => D.bothTime h (X i) (Y i)) (2*s+r) := by
    simpa only [Scales,id,← add_smul,norm_smul,Real.norm_eq_abs,abs_of_pos pos,abs_of_pos hr,
      abs_of_pos (add_pos pos hr),unit,mul_one,min_eq_left lt.le,← add_assoc,← two_mul]
      using both_limit h rate all tendsto_id x y
  obtain ⟨k,g,z⟩ := adjusted (X := X) (Y := Y) (m := m) h u
  refine ⟨m,k,l,g,edge,?_⟩
  filter_upwards [l.before u lt,(u.plus 5).before l.twice up,
    g.before edge (by linarith)] with i t b c
  have diff : Y i ≠ 0 := by
    intro w
    have zero : n i = 0 := by simp [n,w,(D.medium h).clock.idle]
    exact (Nat.not_lt_zero _ (zero ▸ t))
  exact ⟨((z i).2.2 t b rfl rfl).fresh diff,fun a => c.not_ge ((opposite_iff h _ _ _).mp a)⟩

end
end Relay.TrackPlan
