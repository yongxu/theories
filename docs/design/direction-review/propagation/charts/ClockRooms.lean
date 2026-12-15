import RoomLimit

/-! A two-pulse substitute for spatial uncertainty. The record
uses only the reachability predicate and local readings of clocks.
All central events fit between two readings of the opening clock. -/
namespace Radar.CausalCuts
noncomputable section
open Filter Topology Set
variable {U I : Type*} {R : U → U → Prop} {W : U → ℝ → U} {x u v : U}
  {K a b r : ℝ} {n : ℕ} {yes : Prop}

def Between (R : U → U → Prop) (W : U → ℝ → U) (x : U) (n : ℕ) (r : ℝ) (u : U) :=
  R x u ∧ R u (W x (n*r))

def BothReadings (R : U → U → Prop) (W : U → ℝ → U) (x : U) (n : ℕ) (r : ℝ)
    (u v : U) (yes : Prop) :=
  Between R W x n r u ∧ Between R W x n r v ∧
    (R u (W v (-r)) ↔ yes) ∧ (R u (W v r) ↔ yes)

def Timed (R : U → U → Prop) (W : U → ℝ → U) (x : U) (n : ℕ) (r : ℝ) (I : Type*) :=
  ∃ p : I → U, ∀ A : Set I, ∃ y z, ∀ i,
    BothReadings R W x n r (p i) y (i ∈ A) ∧ BothReadings R W x n r z (p i) (i ∈ A)

def ByClock (R : U → U → Prop) (W : U → ℝ → U) (x : U) (I : Type*) :=
  ∃ n : ℕ, 0 < n ∧ ∃ᶠ r in 𝓝[>] (0:ℝ), Timed R W x n r I

def ClockExact (R : U → U → Prop) (W : U → ℝ → U) (x : U) (n : ℕ) :=
  ByClock R W x (Fin n) ∧ ¬ByClock R W x (Fin (n+1))

variable [PseudoMetricSpace U]

def Step (R : U → U → Prop) (W : U → ℝ → U) (a b r : ℝ) (v : U) :=
  dist (W v (-r)) v < b*r ∧ dist (W v r) v < b*r ∧
  ∀ z, dist z v < a*r → R (W v (-r)) z ∧ R z (W v r)

structure ClockBounds (R : U → U → Prop) (W : U → ℝ → U) (x : U) (a b : ℝ) : Prop where
  small : 0 < a
  large : 0 < b
  near : ∀ K : ℝ, 0 < K → ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ v, dist v x < K*r → Step R W a b r v
  span : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u, R x u → R u (W x r) → dist u x < b*r

end
end Radar.CausalCuts

/-! Two answers at the receiver bracket a whole ball. The
common closing event bounds how far any label can stray. -/
namespace Radar.CausalCuts
noncomputable section
open Filter Topology Set
variable {U I : Type*} {R : U → U → Prop} {W : U → ℝ → U} {x u v : U}
  {K a b r : ℝ} {n : ℕ} {yes : Prop}

theorem rescale_pos (p : 0 < a) :
    Tendsto (fun r : ℝ => a*r) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have t : Continuous (fun r : ℝ => a*r) := by fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (t.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with r q using mul_pos p q

variable [PseudoMetricSpace U] (c : ClockBounds R W x a b)

theorem BothReadings.cell
    (chain : ∀ {u v w}, R u v → R v w → R u w)
    (near : ∀ v, dist v x < b*(n*r) → Step R W a b r v)
    (span : ∀ u, R x u → R u (W x (n*r)) → dist u x < b*(n*r))
    (eq : b*(n*r) = K*(a*r))
    (t : BothReadings R W x n r u v yes) : Cell R x K (a*r) u v yes := by
  obtain ⟨⟨s,e⟩,⟨l,h⟩,before,after⟩ := t
  have q := span v l h
  refine ⟨(span u s e).trans_eq eq,q.trans_eq eq,s,l,fun w d => ?_⟩
  obtain ⟨i,j⟩ := (near v q).2.2 w d
  exact ⟨fun y => after.mp (chain y j),fun y => chain (before.mpr y) i⟩

include c

theorem ClockBounds.to_rooms (chain : ∀ {u v w}, R u v → R v w → R u w)
    (test : ByClock R W x I) : LocalTest R x I := by
  obtain ⟨m,h,t⟩ := test
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr h
  have l := mul_pos c.large pos
  refine ⟨b*m/a,div_pos l c.small,?_⟩
  unfold Filter.Frequently
  intro no
  obtain ⟨r,⟨p,j⟩,u,v,d⟩ := (t.and_eventually ((c.near _ l).and
    (((rescale_pos pos).eventually c.span).and ((rescale_pos c.small).eventually no)))).exists
  rw [mul_assoc] at u
  have e : b*(m*r) = b*m/a*(a*r) := by
    rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ c.small.ne']
  apply d
  refine ⟨p,fun A => ?_⟩
  obtain ⟨y,z,j'⟩ := j A
  exact ⟨y,z,fun i => ⟨(j' i).1.cell chain u v e,(j' i).2.cell chain u v e⟩⟩

end
end Radar.CausalCuts

/-! One integer number of ticks covers all central events.
The clocks need no common phase or identical rate. -/
namespace Radar.CausalCuts
noncomputable section
open Filter Topology Set
variable {U I : Type*} {R : U → U → Prop} {W : U → ℝ → U} {x u v : U}
  {K a b r : ℝ} {n : ℕ} {yes : Prop}
variable [PseudoMetricSpace U] (c : ClockBounds R W x a b)

theorem Cell.timed (p : 0 < r) (q : K*b < a*n)
    (near : ∀ u, dist u x < K*(b*r) → Step R W a b r u)
    (close : Step R W a b (n*r) x)
    (t : Cell R x K (b*r) u v yes) : BothReadings R W x n r u v yes := by
  obtain ⟨l,d,e,s,h⟩ := t
  have k : K*(b*r) < a*(n*r) := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right q p
  have z := near _ d
  exact ⟨⟨e,(close.2.2 _ (l.trans k)).2⟩,⟨s,(close.2.2 _ (d.trans k)).2⟩,
    h _ z.1,h _ z.2.1⟩

include c

theorem ClockBounds.from_rooms (k : 0 < K)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), Rooms R x K r I) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), Timed R W x n r I := by
  obtain ⟨m,s⟩ := exists_nat_gt (K*b/a)
  have h' := mul_pos k c.large
  have pp : 0 < (m:ℝ) := (div_pos h' c.small).trans s
  have gap := (div_lt_iff₀' c.small).mp s
  refine ⟨m,Nat.cast_pos.mp pp,?_⟩
  filter_upwards [self_mem_nhdsWithin,(rescale_pos c.large).eventually h,
    c.near _ h',(rescale_pos pp).eventually (c.near 1 one_pos)] with r pr t u v
  have p : 0 < r := pr
  have step := v x (by rw [dist_self,one_mul]; exact mul_pos pp p)
  rw [mul_assoc] at u
  obtain ⟨f,y⟩ := t
  refine ⟨f,fun A => ?_⟩
  obtain ⟨j,l,d⟩ := y A
  exact ⟨j,l,fun i => ⟨(d i).1.timed p gap u step,(d i).2.timed p gap u step⟩⟩

end
end Radar.CausalCuts
