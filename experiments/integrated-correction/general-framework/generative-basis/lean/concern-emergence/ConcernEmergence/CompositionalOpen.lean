import ConcernEmergence.Core
import OperationalSpace.WillemsDissipative

/-!
# Coordinated open handoffs on dissipative networks

AI-written, 29 November 2026. Each network port tuple witnesses a single coupled move.
Entities keep their component tags, and each local switch draw occurs once in the total.
The two-gain example distinguishes switching both components together from updating one first.
-/

namespace ConcernEmergence.CompositionalOpen

open Becoming Generative OpenOntology OperationalSpace.Willems

universe u

variable {ι : Type u} [Fintype ι]

/-- A local concern stage interprets each physical state and port. Every physical component
transition projects to a step of its stage. The network may impose an additional joint guard. -/
structure ConcernInterpretation (N : CyclicNetwork.{u,u,u,u} ι) where
  stage : ι → ConcernStage.{u}
  state : ∀ i, N.X i ≃ (stage i).base.State
  port : ∀ i, N.U i → (stage i).base.Act
  step : ∀ i x a y, (N.comp i).step x a y →
    (stage i).base.proc.step (state i x) (port i a) (state i y)
  jointGuard : (∀ i, N.X i) → Prop

variable {N M : CyclicNetwork.{u,u,u,u} ι}

/-- The joint process is the physical network itself. A tagged harm observation requires a
single port tuple allowed by its wiring. -/
def networkStage (D : ConcernInterpretation N) : ConcernStage.{u} where
  base := {
    State := ∀ i, N.X i
    Act := ∀ i, N.U i
    Obs := ∀ i, (D.stage i).base.Obs
    Ctx := ∀ i, (D.stage i).base.Ctx
    proc := N.networkProcess
    obs := fun x i => (D.stage i).base.obs (D.state i (x i))
    anchorGuard := fun x => ∀ i, (D.stage i).base.anchorGuard (D.state i (x i))
    localGuard := fun x => D.jointGuard x ∧ ∀ i, (D.stage i).base.localGuard (D.state i (x i))
    reserve := fun x => ∑ i, (D.stage i).base.reserve (D.state i (x i))
    floor := fun x => ∑ i, (D.stage i).base.floor (D.state i (x i))
    ifaceDraw := fun x => ∑ i, (D.stage i).base.ifaceDraw (D.state i (x i))
    stepDraw := fun x a => ∑ i, (D.stage i).base.stepDraw (D.state i (x i)) (D.port i (a i))
    live := fun c x => ∀ i, (D.stage i).base.live (c i) (D.state i (x i))
    anchor_implies_floor := fun x h => Finset.sum_le_sum fun i _ =>
      (D.stage i).base.anchor_implies_floor (D.state i (x i)) (h i) }
  Entity := Σ i, (D.stage i).Entity
  concerned := fun e => (D.stage e.1).concerned e.2
  entityFloor := fun x e => (D.stage e.1).entityFloor (D.state e.1 (x e.1)) e.2
  entityReserve := fun x e => (D.stage e.1).entityReserve (D.state e.1 (x e.1)) e.2
  harm := fun x a e => N.Allowed x a ∧
    (D.stage e.1).harm (D.state e.1 (x e.1)) (D.port e.1 (a e.1)) e.2
  concern_guard_floor := fun _ e h => (D.stage e.1).concern_guard_floor _ e.2 (h e.1)

/-- The projection of an allowed network history is an actual local history. -/
theorem network_reach_projects (D : ConcernInterpretation N) (i : ι)
    {x y : ∀ j, N.X j} (h : Reach N.networkProcess x y) :
    Reach (D.stage i).base.proc (D.state i (x i)) (D.state i (y i)) := by
  obtain ⟨_, tr⟩ := h
  induction tr with
  | nil _ => exact Reach.refl _ _
  | @cons _ _ _ a _ hs _ ih =>
    exact Reach.trans (Reach.of_step (a := D.port i (a i)) (D.step i _ _ _ (hs.2 i))) ih

/-- Lift local anchor projections through the state coordinates of the two networks. -/
def networkAnchorPullback (S : ConcernInterpretation N) (T : ConcernInterpretation M)
    (p : ∀ i, AnchorPullback (S.stage i).base (T.stage i).base) :
    AnchorPullback (networkStage S).base (networkStage T).base where
  projState := fun x i => (S.state i).symm ((p i).projState (T.state i (x i)))
  anchor_guard := fun x h i => by
    simpa using (p i).anchor_guard (T.state i (x i)) (h i)
  anchor_floor := fun x => Finset.sum_le_sum fun i _ => by
    simpa using (p i).anchor_floor (T.state i (x i))

/-- A harmful local action can be realized at its tagged port without violating the joint wiring. -/
def ExtendsHarmPorts (T : ConcernInterpretation M) : Prop :=
  ∀ (x : ∀ j, M.X j) (i : ι) (e : (T.stage i).Entity) (a : (T.stage i).base.Act),
    (T.stage i).harm (T.state i (x i)) a e →
    ∃ b : ∀ j, M.U j, M.Allowed x b ∧ T.port i (b i) = a

/-- Component inclusions compose by preserving the index of every entity. The extension
hypothesis turns a local harm witness into a single jointly allowed port tuple. -/
def networkConcernPullback (S : ConcernInterpretation N) (T : ConcernInterpretation M)
    (p : ∀ i, ConcernPullback (S.stage i) (T.stage i)) (extend : ExtendsHarmPorts T) :
    ConcernPullback (networkStage S) (networkStage T) where
  basePullback := networkAnchorPullback S T fun i => (p i).basePullback
  embedEntity := fun e => ⟨e.1, (p e.1).embedEntity e.2⟩
  embed_inj := by
    rintro ⟨i, e⟩ ⟨j, f⟩ h
    have hij := congrArg Sigma.fst h
    change i = j at hij
    subst j
    exact congrArg (Sigma.mk i) ((p i).embed_inj _ _ (eq_of_heq (Sigma.mk.inj h).2))
  concern_monotone := fun e => (p e.1).concern_monotone e.2
  entity_floor_le := fun x e => by
    simpa [networkStage, networkAnchorPullback] using (p e.1).entity_floor_le (T.state e.1 (x e.1)) e.2
  entity_reserve_le := fun x e => by
    simpa [networkStage, networkAnchorPullback] using (p e.1).entity_reserve_le (T.state e.1 (x e.1)) e.2
  harm_pullback := by
    rintro x ⟨i, e⟩ ⟨a, _, ha⟩
    have localHarm : (S.stage i).harm ((p i).basePullback.projState (T.state i (x i)))
        (S.port i (a i)) e := by simpa [networkAnchorPullback] using ha
    obtain ⟨b, hb⟩ := (p i).harm_pullback _ e ⟨_, localHarm⟩
    obtain ⟨u, hu, hport⟩ := extend x i _ b hb
    exact ⟨u, hu, hport.symm ▸ hb⟩

/-- Dissipativity certifies the additional joint guard. Reach projection separately certifies
all component guards, which can protect distinct floors even with the same total storage. -/
theorem network_sublevel_and_components_certify (T : ConcernInterpretation M) (R : ℝ)
    (hGuard : ∀ x, M.totalStorage x ≤ R → T.jointGuard x)
    {y : ∀ i, M.X i} (hy : M.totalStorage y ≤ R)
    (localSafe : ∀ i, Viability.Kernel (T.stage i).base.proc
      (T.stage i).base.fullGuard (T.state i (y i))) :
    Viability.Kernel M.networkProcess (networkStage T).base.fullGuard y := by
  intro z hz
  have component := fun i => localSafe i _ (network_reach_projects T i hz)
  exact ⟨fun i => (component i).1, M.sublevel_certifies_kernel R hGuard hy z hz,
    fun i => (component i).2⟩

/-- An ordinary concern handoff retains an affordable action. The network version also
retains the evidence that the same action satisfies the wiring. -/
structure NetworkHandoff (S : ConcernStage.{u}) (T : ConcernInterpretation M)
    (x : S.base.State) (y : ∀ i, M.X i) (draw : Nat)
    extends ConcernHandoff S (networkStage T) x y draw where
  allowed_headroom : ∃ a, M.Allowed y a ∧ (networkStage T).base.floor y +
    (networkStage T).base.stepDraw y a + (networkStage T).base.ifaceDraw y ≤ (networkStage T).base.reserve y

/-- Coordinating local handoffs yields an actual joint concern handoff. A tuple of jointly
affordable post-switch actions and membership in the target storage sublevel are checked at the
new configuration. The summed reserve inequality debits each component draw once. -/
def coordinatedNetworkHandoff (S : ConcernInterpretation N) (T : ConcernInterpretation M)
    {x : ∀ i, N.X i} {y : ∀ i, M.X i} (draw : ι → Nat)
    (h : ∀ i, ConcernHandoff (S.stage i) (T.stage i) (S.state i (x i)) (T.state i (y i)) (draw i))
    (extend : ExtendsHarmPorts T)
    (ports : ∃ a, M.Allowed y a ∧ ∀ i,
      (T.stage i).base.floor (T.state i (y i)) +
        (T.stage i).base.stepDraw (T.state i (y i)) (T.port i (a i)) +
        (T.stage i).base.ifaceDraw (T.state i (y i)) ≤ (T.stage i).base.reserve (T.state i (y i)))
    (R : ℝ) (hGuard : ∀ z, M.totalStorage z ≤ R → T.jointGuard z) (hy : M.totalStorage y ≤ R) :
    NetworkHandoff (networkStage S) T x y (∑ i, draw i) := by
  have joint : ∃ a, M.Allowed y a ∧ (networkStage T).base.floor y +
      (networkStage T).base.stepDraw y a + (networkStage T).base.ifaceDraw y ≤
        (networkStage T).base.reserve y := by
    obtain ⟨a, allowed, ha⟩ := ports
    refine ⟨a, allowed, ?_⟩
    simpa [networkStage, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
  exact {
    pullback := networkConcernPullback S T (fun i => (h i).pullback) extend
    baseHandoff := {
      pullback := networkAnchorPullback S T fun i => (h i).pullback.basePullback
      proj_source := by
        funext i
        apply (S.state i).injective
        simpa [networkAnchorPullback, (h i).pullback_agree] using (h i).baseHandoff.proj_source
      afford_switch := by
        simpa [networkStage, Finset.sum_add_distrib] using
          Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).baseHandoff.afford_switch)
      reserve_after_switch := by
        simpa [networkStage, Finset.sum_add_distrib] using
          Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).baseHandoff.reserve_after_switch)
      headroom_cone := joint.imp fun _ hFit => hFit.2
      target_cert := Viability.kernel_iff_certificate.mp
        (network_sublevel_and_components_certify T R hGuard hy fun i =>
          Viability.kernel_iff_certificate.mpr (h i).baseHandoff.target_cert) }
    pullback_agree := rfl
    allowed_headroom := joint }

/-- A concern handoff into the small-gain network bounds the reserve after the switch.
From an initial pair in the storage sublevel, every reachable pair stays in that sublevel
and satisfies the target full guard and the source anchor guard under projection. -/
theorem quadratic_handoff_certifies_kernel {X₁ X₂ : Type}
    (C₁ : RelDissipative X₁ ℝ ℝ) (C₂ : RelDissipative X₂ ℝ ℝ) (γ₁ γ₂ R : ℝ)
    (h₁ : 0 ≤ γ₁) (h₂ : 0 ≤ γ₂) (hp : γ₁ * γ₂ ≤ 1)
    (w₁ : ∀ a b, C₁.supplyRate a b ≤ γ₁ ^ 2 * a ^ 2 - b ^ 2)
    (w₂ : ∀ a b, C₂.supplyRate a b ≤ γ₂ ^ 2 * a ^ 2 - b ^ 2)
    (T : ConcernInterpretation (smallGainNetwork C₁ C₂ γ₁ γ₂ h₁ h₂ hp w₁ w₂))
    {S : ConcernStage.{u}} {s : S.base.State} {y : X₁ × X₂} {draw : Nat}
    (h : ConcernHandoff S (networkStage T) s (pairToBool y) draw)
    (hy : smallGainStorage C₁ C₂ γ₁ γ₂ y ≤ R) :
    draw + (networkStage T).base.reserve (pairToBool y) ≤ S.base.reserve s ∧
    Viability.Kernel (crossFeedbackProcess C₁ C₂)
      (fun z => smallGainStorage C₁ C₂ γ₁ γ₂ z ≤ R ∧
        (networkStage T).base.fullGuard (pairToBool z) ∧
        S.base.anchorGuard (h.pullback.basePullback.projState (pairToBool z))) y := by
  refine ⟨h.baseHandoff.reserve_after_switch, fun z hz => ?_⟩
  have hTarget := Viability.kernel_iff_certificate.mpr h.baseHandoff.target_cert (pairToBool z)
    (crossFeedback_reach_to_smallGainNetwork C₁ C₂ γ₁ γ₂ h₁ h₂ hp w₁ w₂ hz)
  exact ⟨quadratic_small_gain_certifies_kernel C₁ C₂ γ₁ γ₂ R h₁ h₂ hp w₁ w₂
    (fun _ hs => hs) hy z hz, hTarget, h.pullback.basePullback.anchor_guard _ hTarget.1⟩

/-- Each coordinated pair has unit gain product and its own invariant storage sublevels.
Updating the first gain alone gives product four and a reachable escape from every finite
positive-weight sublevel for every nonzero starting pair. -/
theorem asynchronous_small_gain_escape (x : ℝ × ℝ) (hx : x ≠ (0, 0))
    (w₁ w₂ R : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    (∀ (a b : ℝ), ((a, b) = (1 / 2, 2) ∨ (a, b) = (2, 1 / 2)) →
      a * b = 1 ∧ ∀ y : ℝ × ℝ, smallGainStorage (gainComp a) (gainComp b) a b y ≤ R →
        Viability.Kernel (crossFeedbackProcess (gainComp a) (gainComp b))
          (fun z => smallGainStorage (gainComp a) (gainComp b) a b z ≤ R) y) ∧
    ((2 : ℝ) * 2 = 4 ∧ ∃ z : ℝ × ℝ, Reach (crossFeedbackProcess (gainComp 2) (gainComp 2)) x z ∧
      R < w₁ * z.1 ^ 2 + w₂ * z.2 ^ 2) := by
  constructor
  · intro a b hab
    have hg : 0 ≤ a ∧ 0 ≤ b ∧ a * b = 1 := by
      rcases hab with h | h <;> cases h <;> norm_num
    exact ⟨hg.2.2, fun _ hy =>
      quadratic_small_gain_certifies_kernel (gainComp a) (gainComp b) a b R
        hg.1 hg.2.1 hg.2.2.le (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ hs => hs) hy⟩
  · obtain ⟨⟨k, hk, hEsc⟩, _⟩ := small_gain_gt_one_escapes_parametric (γ₁ := 2) (γ₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) hx hw₁ hw₂ R
    exact ⟨by norm_num, (gainLoopRun 2 2 x).state (2 * k), hk, hEsc⟩

/-- In the original mode the boundary state (0,2) moves to (1,0) on the same sublevel.
Changing only the first gain moves it to (4,0) in one allowed step. -/
theorem asynchronous_boundary_step :
    let storage := smallGainStorage (gainComp (1 / 2)) (gainComp 2) (1 / 2) 2
    storage (0, 2) = 1 ∧
    (crossFeedbackProcess (gainComp (1 / 2)) (gainComp 2)).step (0, 2) (2, 0) (1, 0) ∧
    storage (1, 0) = 1 ∧
    (crossFeedbackProcess (gainComp 2) (gainComp 2)).step (0, 2) (2, 0) (4, 0) ∧
    storage (4, 0) = 16 := by
  norm_num [crossFeedbackProcess, crossFeedbackAllowed, gainComp, RelDissipative.ofDet,
    smallGainStorage, smallGainWeight₂]

/-- Two towers with a shared action port. Matching steps preserve the negative reserve storage. -/
noncomputable def synchronizedTowers (k : Nat) : CyclicNetwork Bool where
  X := fun _ => (towerStage k).State
  U := fun _ => TowerState k
  Y := fun _ => Unit
  comp := fun _ => {
    step := (towerStage k).proc.step
    out := fun _ _ => ()
    storage := fun x => -(x.2 : ℝ)
    supplyRate := fun _ _ => 0
    dissipative := by
      rintro x a z ⟨rfl, rfl⟩
      simp [towerStep, towerEq_true_iff.mpr (rfl : x.1 = x.1)] }
  Allowed := fun _ a => a false = a true
  weight := fun _ => 1
  weight_nonneg := fun _ => zero_le_one
  neutral_supply := by simp

/-- The additional guard requires total reserve at least six across the two towers. -/
noncomputable def synchronizedConcern (k : Nat) : ConcernInterpretation (synchronizedTowers k) where
  stage := fun _ => concernTowerStage k
  state := fun _ => Equiv.refl _
  port := fun _ a => a
  step := fun _ _ _ _ h => h
  jointGuard := fun x => 6 ≤ (x false).2 + (x true).2

/-- Each component expands by one entity and debits one unit: the source reserve of four
projects from a post-switch reserve of three. -/
def towerHandoffWithDraw (k : Nat) : ConcernHandoff (concernTowerStage k) (concernTowerStage (k + 1))
    (topState k, 4) (topLiveState (k + 1)) 1 := by
  let p : ConcernPullback (concernTowerStage k) (concernTowerStage (k + 1)) :=
    { concernTowerStepPullback k with
      basePullback := {
        projState := fun z => (towerProj k z.1, z.2 + 1)
        anchor_guard := fun _ h => Nat.le_succ_of_le h
        anchor_floor := fun _ => Nat.le_refl 1 }
      entity_floor_le := fun _ _ => Nat.le_refl 1
      entity_reserve_le := fun _ _ => Nat.le_succ _
      harm_pullback := (concernTowerStepPullback k).harm_pullback }
  exact {
    pullback := p
    baseHandoff := {
      pullback := p.basePullback
      proj_source := rfl
      afford_switch := by change 1 + 1 ≤ 4; decide
      reserve_after_switch := Nat.le_refl 4
      headroom_cone := (towerStepHandoff k).headroom_cone
      target_cert := (towerStepHandoff k).target_cert }
    pullback_agree := rfl }

/-- A coordinated handoff at every tower level. Two local draws of one consume exactly the
available difference between total reserves eight and six. Shared affordable ports exist,
and an infinite constant run realizes a joint post-switch history. -/
theorem synchronized_tower_handoff (k : Nat) :
    Nonempty (NetworkHandoff (networkStage (synchronizedConcern k)) (synchronizedConcern (k + 1))
      (fun _ => (topState k, 4)) (fun _ => topLiveState (k + 1)) 2) ∧
    ∃ r : Run (synchronizedTowers (k + 1)).networkProcess,
      ∀ n i, r.state n i = topLiveState (k + 1) := by
  constructor
  · have h := coordinatedNetworkHandoff (synchronizedConcern k) (synchronizedConcern (k + 1))
        (x := fun _ => (topState k, 4)) (y := fun _ => topLiveState (k + 1))
        (fun _ => 1) (fun _ => towerHandoffWithDraw k)
        (fun _ _ _ a _ => ⟨fun _ => a, rfl, rfl⟩)
        ⟨fun _ => topState (k + 1), rfl, fun _ => (towerSafe_iff_eq _ _ _).mpr rfl⟩ (-6)
        (fun z hz => by
          change 6 ≤ (z false).2 + (z true).2
          change (∑ i, (1 : ℝ) * -((z i).2 : ℝ)) ≤ -6 at hz
          rw [Fintype.sum_bool] at hz
          exact_mod_cast (show (6 : ℝ) ≤ (z false).2 + (z true).2 by linarith))
        (by change (∑ _ : Bool, (1 : ℝ) * -3) ≤ -6; norm_num [Fintype.sum_bool])
    exact ⟨by simpa [Fintype.sum_bool] using h⟩
  · refine ⟨{ state := fun _ _ => topLiveState (k + 1)
              act := fun _ _ => topState (k + 1)
              step := fun _ => ⟨rfl, fun _ => ⟨rfl, ?_⟩⟩ }, fun _ _ => rfl⟩
    simp [topLiveState, towerStep, towerEq_true_iff.mpr (rfl : topState (k + 1) = topState (k + 1))]

end ConcernEmergence.CompositionalOpen
