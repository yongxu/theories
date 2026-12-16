import ConfinedMotion
import InitialBundle

/-! The two local probes start with the same unit velocity.
Their initial difference in frame accelerations is the Lorentz
force per unit charge. No knowledge of the connection is needed
to compare the two records. Treat both as test probes. -/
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

def flow (M : Model U V) (e : ℝ) (s : U × W) : U × W :=
  (M.frame.vec s.1 s.2,e • M.field s.1 s.2 - M.Ω s.1 s.2 s.2)

def Ready (M : Model U V) :=
  ∀ x ∈ M.frame.region, ∀ u, ContDiffAt ℝ 1 (fun y : U × W => M.field y.1 y.2) (x,u) ∧
    ContDiffAt ℝ 1 (fun y : U × W => M.Ω y.1 y.2 y.2) (x,u)

theorem Ready.flow (a : M.Ready) (i : x ∈ M.frame.region) (u : W) (e : ℝ) :
    ContDiffAt ℝ 1 (M.flow e) (x,u) := by
  obtain ⟨b,c⟩ := a _ i u
  have w : ContDiffAt ℝ 1 (fun y : U × W => M.frame.vec y.1) (x,u) :=
    ((M.frame.smooth _ i).comp (x,u) contDiffAt_fst).of_le (by simp)
  exact (w.clm_apply contDiffAt_snd).prodMk (((contDiffAt_const (c := e)).smul b).sub c)

structure Probe (M : Model U V) (x : U) (u : W) (e : ℝ) where
  domain : Set ℝ
  opened : IsOpen domain
  connected : IsPreconnected domain
  now : 0 ∈ domain
  path : ℝ → U
  speed : ℝ → W
  start : path 0 = x
  initial : speed 0 = u
  moves : Motion M domain (fun _ => e) 0 path speed

structure Compatible (M : Model U V) (g : Metric V) : Prop where
  field : ∀ x ∈ M.frame.region, Skew g (M.field x)
  metric : ∀ x ∈ M.frame.region, ∀ u,
    g.tensor (M.Ω x u u) u + g.tensor u (M.Ω x u u) = 0

theorem Solution.compatible {κ Λ : ℝ} (a : M.Solution g κ Λ) : M.Compatible g :=
  ⟨fun _ i => (a.free _ i).1,fun _ i v => (a.geometry _ i).levi.metric v v v⟩

variable [FiniteDimensional ℝ V]

theorem Ready.launch (a : M.Ready) (i : x ∈ M.frame.region) (u : W) (e : ℝ) :
    Nonempty (M.Probe x u e) := by
  haveI := (M.frame.move x).toLinearEquiv.finiteDimensional
  haveI := FiniteDimensional.complete ℝ U
  haveI := FiniteDimensional.complete ℝ V
  obtain ⟨y,s,ε,pos,d⟩ := (a.flow i u e).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have f : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt y (M.flow e (y t)) t := by
    filter_upwards [Ioo_mem_nhds (show 0-ε < 0 by linarith)
      (show 0 < 0+ε by linarith)] with t jt using d t jt
  have c := f.self_of_nhds.continuousAt.fst
  have z : (y 0).1 ∈ M.frame.region := by rw [s];exact i
  obtain ⟨l,r,j,b⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (f.and (c.eventually (M.frame.opened.mem_nhds z)))
  refine ⟨⟨Ioo l r,isOpen_Ioo,isPreconnected_Ioo,j,fun t => (y t).1,fun t => (y t).2,
    congrArg Prod.fst s,congrArg Prod.snd s,fun _ h => (b h).2,?_,?_⟩⟩
  · intro t h
    exact (ContinuousLinearMap.fst ℝ U (W)).hasFDerivAt.comp_hasDerivAt t (b h).1
  intro t h
  simp only [Pi.zero_apply,zero_add]
  exact (ContinuousLinearMap.snd ℝ U (W)).hasFDerivAt.comp_hasDerivAt t (b h).1

omit [FiniteDimensional ℝ V] in
theorem Probe.at_start (p : M.Probe x u e) :
    deriv p.speed 0 = e • M.field x u - M.Ω x u u := by
  simpa only [p.initial,p.start,Pi.zero_apply,zero_add] using (p.moves.force 0 p.now).deriv

def difference (g : Metric V) (p : M.Probe x u 1) (q : M.Probe x u 0) :=
  -g.tensor (deriv p.speed 0 - deriv q.speed 0) (deriv p.speed 0 - deriv q.speed 0)

omit [FiniteDimensional ℝ V] in
theorem read_force (g : Metric V) (p : M.Probe x u 1) (q : M.Probe x u 0) :
    difference g p q = electricSq g (M.field x) u := by
  simp [difference,p.at_start,q.at_start,electricSq]

theorem Probe.unit (a : M.Compatible g)
    (p : M.Probe x u e) (t : g.tensor u u = 1) {r} (i : r ∈ p.domain) :
    g.tensor (p.speed r) (p.speed r) = 1 := by
  let Q : (W) →ₗ[ℝ] (W) →L[ℝ] ℝ := {
    toFun := fun y => (g.tensor y).toContinuousLinearMap
    map_add' := fun j k => ContinuousLinearMap.ext fun l => LinearMap.congr_fun (map_add g.tensor j k) l
    map_smul' := fun j k => ContinuousLinearMap.ext fun l => LinearMap.congr_fun (map_smul g.tensor j k) l }
  have d (s) (m : s ∈ p.domain) : HasDerivAt (fun y => g.tensor (p.speed y) (p.speed y)) 0 s := by
    have j := p.moves.inside s m
    have v := p.moves.force s m
    simp only [Pi.zero_apply,zero_add] at v
    let w := p.speed s
    let h := e • M.field (p.path s) w - M.Ω (p.path s) w w
    have eq : 0 = g.tensor h w + g.tensor w h := by
      have c := a.field _ j w w
      have k := a.metric _ j w
      simp only [h,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,c]
      linarith
    rw [eq]
    exact (Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s v).clm_apply v
  exact (unchanged p.opened p.connected d i p.now).trans (by rw [p.initial,t])

end Model
end
end Radar.Optics.Extra
