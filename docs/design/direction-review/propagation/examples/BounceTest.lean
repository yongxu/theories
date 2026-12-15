import ProbeSignal

/-! The reflector carries no clock. We use the order
between its events only in the proof of the negative answer.
The test itself uses a set of possible reflection events. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Model
variable {M : Model U V} {x : U} {u : ℝ × V} {e : ℝ}

open LocalFrame Jet

def Echo (R : U → U → Prop) (C : ℝ → U) (valid : Set ℝ) (mirror : Set U) (a t : ℝ) :=
  offset (-a) t ∈ valid ∧ offset a t ∈ valid ∧
    ∃ y ∈ mirror, R (C (offset (-a) t)) y ∧ R y (C (offset a t))

def Reads (test : ℝ → ℝ → Prop) (E : ℝ) :=
  0 ≤ E ∧ ∀ a : ℝ, 0 < a →
    (E < 4*a^2 → ∀ᶠ t in 𝓝[>] (0:ℝ), test a t) ∧
    (4*a^2 < E → ∀ᶠ t in 𝓝[>] (0:ℝ), ¬test a t)

variable {R S : ℝ → ℝ → Prop} {E H : ℝ}
theorem Reads.separate (r : Reads R E) (s : Reads S H) (m : E < H) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), R a t ∧ ¬ S a t := by
  have p : 0 < (E+H)/8 := by linarith [r.1]
  let a := Real.sqrt ((E+H)/8)
  have h : 0 < a := Real.sqrt_pos.mpr p
  have k : a^2 = (E+H)/8 := Real.sq_sqrt p.le
  exact ⟨a,h,((r.2 a h).1 (by linarith)).and ((s.2 a h).2 (by linarith))⟩

theorem Reads.unique (r : Reads R E) (s : Reads R H) : E = H := by
  rcases lt_trichotomy E H with h|h|h
  · obtain ⟨a,_,d⟩ := r.separate s h
    obtain ⟨_,p,q⟩ := d.exists
    exact (q p).elim
  · exact h
  obtain ⟨a,_,d⟩ := s.separate r h
  obtain ⟨_,p,q⟩ := d.exists
  exact (q p).elim

def Probe.track (p : M.Probe x u e) := p.path '' (p.domain ∩ Ici 0)

variable (p : M.Probe x u 1) (q : M.Probe x u 0)

def test (g : Metric V) (σ : ℝ → ℝ) :=
  Echo (M.frame.Reaches g) (q.path ∘ σ) (σ ⁻¹' q.domain) p.track

variable [FiniteDimensional ℝ V] {σ : ℝ → ℝ} {k z : ℝ}

theorem Probe.sends (d : M.Compatible g) (t : g.tensor u u = 1) (l : 0 < u.1)
    (w : M.Probe x u e) (c : Jet σ 0 k z) (m : 0 < k) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), σ r ∈ w.domain ∧ M.frame.Reaches g x ((w.path ∘ σ) r) := by
  filter_upwards [c.forward m,c.tend.eventually (w.opened.mem_nhds w.now)] with r a b
  exact ⟨b,w.since d t l b a.le⟩

theorem echo_reading (d : M.Compatible g) (h : M.frame.Tight g)
    (t : g.tensor u u = 1) (l : 0 < u.1) (c : Jet σ 0 k z) (m : 0 < k) :
    Reads (test p q g σ) (k^2 * electricSq g (M.field x) u) := by
  have i : x ∈ M.frame.region := by simpa only [p.start] using p.moves.inside 0 p.now
  have s := d.field _ i
  refine ⟨mul_nonneg (sq_nonneg _) (electric_nonnegative s t l),fun a r => ?_⟩
  have A := leg_sign s t l m r (b := k^2/2) (by ring)
  have B := leg_sign s t l m r (b := -(k^2/2)) (by ring)
  have P := p.sends d t l c m
  have early := q.sends d t l (c.delayed (-a)) m
  have late := q.sends d t l (c.delayed a) m
  have o := outgoing p q c a
  have n := incoming p q c a
  constructor
  · intro y
    filter_upwards [early,late,P,c.forward m,o.arrives g i (A.1 y),n.arrives g i (B.1 y)]
      with b low high w z f j
    exact ⟨low.1,high.1,_,⟨σ b,⟨w.1,z.le⟩,rfl⟩,f,j⟩
  intro y
  filter_upwards [P,o.misses h i (early.mono fun _ j => j.2) (A.2 y),
    n.misses h i (P.mono fun _ j => j.2) (B.2 y)] with b w f j
  rintro ⟨_,_,_,⟨v,⟨v',_⟩,rfl⟩,k₁,k₂⟩
  rcases le_total v (σ b) with z|z
  · exact f (k₁.join (p.route d t l v' w.1 z))
  exact j ((p.route d t l w.1 v' z).join k₂)

theorem proper_reading (d : M.Compatible g) (h : M.frame.Tight g)
    (t : g.tensor u u = 1) (l : 0 < u.1) :
    Reads (test p q g id) (electricSq g (M.field x) u) := by
  have c : Jet (fun t : ℝ => t) 0 1 0 :=
    ⟨rfl,fun _ => 1,rfl,Eventually.of_forall hasDerivAt_id',hasDerivAt_const _ _⟩
  simpa only [one_pow,one_mul] using echo_reading p q d h t l c one_pos

end Model
end
end Radar.Optics.Extra
