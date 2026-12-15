import ShortWindows
import CommonSlice

/-! The same construction can be repeated. Two special cases
keep either the cosmological constant or a purely null field.
Every model here has a genuine chart and permits the order test. -/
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

def Model.Pure (M : Model U V) (g : Metric V) :=
  ∀ x ∈ M.frame.region, ∃ k a, ∃ s : ℝ, Beam g k a ∧ M.field x = s • polar g k a

theorem Split.no_flux (P : Split g h) (u v : W) (s : ℝ) :
    P.addFlux (s • polar g u v) 0 = s • polar h (P.keep u) (P.keep v) := by
  have k (w : W) (y : L) : h.tensor (P.keep w) y = g.tensor w (P.base y) := by
    simp [P.units,keep,dot]
  apply LinearMap.ext
  intro y
  rw [Split.addFlux,P.block_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,polar_apply,polar_apply,k,k]
  apply P.read.injective
  simp [keep,both]

theorem Split.pure (P : Split g h) {M : Model U V} (m : M.Pure g) (μ : ℝ) :
    (P.extend M μ 0).Pure h := by
  intro x i
  obtain ⟨k,a,s,t,v⟩ := m _ i.1
  refine ⟨P.keep k,P.keep a,s,?_,?_⟩
  · simpa only [Beam,P.visible] using t
  change P.addFlux (M.field x.1) 0 = _
  rw [v,P.no_flux]

open LocalFrame CausalCuts

structure World where
  Site : Type
  Space : Type
  [events : NormedAddCommGroup Site]
  [chart : NormedSpace ℝ Site]
  [positions : NormedAddCommGroup Space]
  [inner : InnerProductSpace ℝ Space]
  [finite : FiniteDimensional ℝ Space]
  model : Model Site Space

attribute [instance] World.events World.chart World.positions World.inner World.finite

namespace World
variable (A : World)

abbrev geom : Metric A.Space := spaceMetric A.Space
def size := Module.finrank ℝ (ℝ × A.Space)
def Controlled := ∃ τ, A.model.frame.TimeControl A.geom τ

def add (μ B : ℝ) : World where
  Site := A.Site × Plane
  Space := Enlarged A.Space
  model := (extraPair A.Space).extend A.model μ B

def pairs (μ B : ℝ) : ℕ → World
  | 0 => A
  | n+1 => (pairs μ B n).add μ B

theorem size_add (μ B : ℝ) : (A.add μ B).size = A.size + 2 :=
  (extraPair A.Space).size

theorem size_pairs (μ B : ℝ) (n : ℕ) : (A.pairs μ B n).size = A.size + 2*n := by
  induction n with
  | zero => simp [pairs]
  | succ n ih => rw [pairs,size_add,ih];omega

theorem controls (a : A.Controlled) (μ B : ℝ) (n : ℕ) : (A.pairs μ B n).Controlled := by
  induction n with
  | zero => exact a
  | succ n ih =>
    obtain ⟨τ,t⟩ := ih
    exact ⟨_,(extraPair (A.pairs μ B n).Space).control _ μ t⟩

theorem pure_pairs (a : A.model.Pure A.geom) (μ : ℝ) (n : ℕ) :
    (A.pairs μ 0 n).model.Pure (A.pairs μ 0 n).geom := by
  induction n with
  | zero => exact a
  | succ n ih => exact (extraPair (A.pairs μ 0 n).Space).pure ih μ

theorem common (μ B : ℝ) (n : ℕ) :
    Nonempty (Slice A.model A.geom (A.pairs μ B n).model (A.pairs μ B n).geom
      (n*(B^2/2))) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact ⟨Slice.self _ _⟩
  | succ n ih =>
    obtain ⟨r⟩ := ih
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ⟨r.trans ((extraPair (A.pairs μ B n).Space).slice _ μ B)⟩

theorem laws {κ Λ c : ℝ} (s : A.model.Solution A.geom κ Λ)
    (f : A.model.Fixed κ Λ c) (B : ℝ) (n : ℕ) :
    let D := Λ + n*(c-κ*B^2/2)
    let N := A.pairs (c-κ*B^2) B n
    N.model.Solution N.geom κ D ∧ N.model.Fixed κ D c := by
  dsimp only
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨s,f⟩
  | succ n ih =>
    let P := extraPair (A.pairs (c-κ*B^2) B n).Space
    have e : Λ + ((↑(n+1):ℝ))*(c-κ*B^2/2) = (Λ + n*(c-κ*B^2/2)) + c - κ*B^2/2 := by
      rw [Nat.cast_succ]
      ring
    rw [e]
    exact ⟨P.solution _ B ih.1 ih.2,P.fixed _ B ih.2⟩

theorem clocks (a : A.Controlled) {x} (i : x ∈ A.model.frame.region)
    {f : A.Site × ℝ → A.Site} (t : A.model.frame.Running x f) :
    ClockExact (A.model.frame.Reaches A.geom) (reading f) x A.size := by
  obtain ⟨τ,h⟩ := a
  rw [t.dimension i h.tight,size,Module.finrank_prod,Module.finrank_self]
  exact ⟨inferInstance,Nat.add_comm _ _⟩

end World
end
end Radar.Optics.Extra
