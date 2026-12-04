import SeeingTheWay.Glyphs
import SeeingTheWay.MindAndContext
import SeeingTheWay.SelectionAndShift
import Becoming.Boundaries
import Becoming.Significance

/-!
# Seeing the Way · Non-Duality, Local Significance & Single-World Coupling (`SeeingTheWay.NonDualityAndWay`)

`0`-axiom (`[]`, zero Mathlib / zero L2–L3) formalization of:
1. World symmetry & non-duality (`dao_invariant_under_automorphism`,
   `seeing_invariant_under_automorphism`, `immanent_common_origin`).
2. Boundary dissolution ↔ `StandpointInvariant` and extent of local significance
   (`non_duality_iff_standpoint_invariance`, `extent_of_local_significance`), strictly honoring
   Firewall 2 (`sig := False` produces zero significance).
3. Single-world coupled configuration (`WeSeeTheWayConfig`) and theorem (`we_see_the_way`,
   plus `cross_species_dao_convergence` — historical glossary alias `«跨种同道收敛»`):
   deriving `seesDao` from `PainResonancePassThrough`, `CommonSight` from individual seeing +
   observation compatibility, `StandpointInvariant` from `BoundaryInvariant`, and `OpenFuture`
   from `Dao`-invariant target reachability + revocable handoff.
-/

namespace SeeingTheWay

open Becoming
open Becoming.Kernel.Modal
open ConstructiveSynthesis.ReflectiveCapture
open Generative

universe u v w z

/-! ## 1. Causal Automorphisms & World Symmetry -/

/-- Causal automorphism of a `DaoField` preserving `step` and contextual `viable`. -/
structure DaoFieldAut {World : Type u} {Context : Type v} (F : DaoField World Context) where
  toFun : World → World
  invFun : World → World
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_step : ∀ x y, F.step x y ↔ F.step (toFun x) (toFun y)
  map_viable : ∀ c x, F.viable c x ↔ F.viable c (toFun x)

/-- Forward transport of `Dao` along a `DaoFieldAut`. -/
theorem dao_map_of_aut {World : Type u} {Context : Type v} {F : DaoField World Context}
    (iso : DaoFieldAut F) : ∀ x, Dao F x → Dao F (iso.toFun x) := by
  let img : World → Prop := fun y => Dao F (iso.invFun y)
  have hS : SoundClosed F img := by
    refine ⟨?_, ?_⟩
    · intro y hy c
      have hV : F.viable c (iso.invFun y) := dao_viableAll F hy c
      have hV' : F.viable c (iso.toFun (iso.invFun y)) := (iso.map_viable c (iso.invFun y)).mp hV
      rw [iso.right_inv y] at hV'
      exact hV'
    · intro y hy z hyz
      have hStep : F.step (iso.toFun (iso.invFun y)) (iso.toFun (iso.invFun z)) := by
        rw [iso.right_inv y, iso.right_inv z]
        exact hyz
      have hPre : F.step (iso.invFun y) (iso.invFun z) :=
        (iso.map_step (iso.invFun y) (iso.invFun z)).mpr hStep
      exact dao_closed F (iso.invFun y) hy (iso.invFun z) hPre
  intro x hx
  have hIn : img (iso.toFun x) := by
    show Dao F (iso.invFun (iso.toFun x))
    rw [iso.left_inv x]
    exact hx
  exact dao_greatest F hS (iso.toFun x) hIn

/-- Inverse causal automorphism. -/
def DaoFieldAut.symm {World : Type u} {Context : Type v} {F : DaoField World Context}
    (iso : DaoFieldAut F) : DaoFieldAut F where
  toFun := iso.invFun
  invFun := iso.toFun
  left_inv := iso.right_inv
  right_inv := iso.left_inv
  map_step := fun x y => by
    constructor
    · intro hxy
      have h1 : F.step (iso.toFun (iso.invFun x)) (iso.toFun (iso.invFun y)) := by
        rw [iso.right_inv x, iso.right_inv y]
        exact hxy
      exact (iso.map_step (iso.invFun x) (iso.invFun y)).mpr h1
    · intro hxy
      have h1 := (iso.map_step (iso.invFun x) (iso.invFun y)).mp hxy
      rw [iso.right_inv x, iso.right_inv y] at h1
      exact h1
  map_viable := fun c x => by
    constructor
    · intro hx
      have h1 : F.viable c (iso.toFun (iso.invFun x)) := by
        rw [iso.right_inv x]
        exact hx
      exact (iso.map_viable c (iso.invFun x)).mpr h1
    · intro hx
      have h1 := (iso.map_viable c (iso.invFun x)).mp hx
      rw [iso.right_inv x] at h1
      exact h1

/-- `Dao` is invariant under causal world automorphisms. -/
theorem dao_invariant_under_automorphism {World : Type u} {Context : Type v}
    {F : DaoField World Context} (iso : DaoFieldAut F) (x : World) :
    Dao F x ↔ Dao F (iso.toFun x) :=
  ⟨dao_map_of_aut iso x, fun h => by
    have hBack := dao_map_of_aut iso.symm (iso.toFun x) h
    show Dao F x
    rw [← iso.left_inv x]
    exact hBack⟩

/-- Conjugate a mind `M` along causal automorphism `iso`. -/
def Mind.conjAut {World : Type u} {Context : Type v} {View : Type w}
    {F : DaoField World Context} (iso : DaoFieldAut F) (M : Mind World View) : Mind World View where
  obs := fun x => M.obs (iso.invFun x)
  recognize := M.recognize
  act := fun x => iso.toFun (M.act (iso.invFun x))

/-- Seeing the Way is invariant under conjugation by causal world automorphisms. -/
theorem seeing_invariant_under_automorphism {World : Type u} {Context : Type v} {View : Type w}
    {F : DaoField World Context} (iso : DaoFieldAut F) (M : Mind World View) :
    seesDao F M ↔ seesDao F (M.conjAut iso) := by
  constructor
  · intro ⟨hRec, hAct⟩
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · show M.recognize (M.obs (iso.invFun x)) ↔ Dao F x
      have hBack : Dao F (iso.invFun x) ↔ Dao F x := by
        have h := dao_invariant_under_automorphism iso (iso.invFun x)
        rw [iso.right_inv x] at h
        exact h
      exact (hRec (iso.invFun x)).trans hBack
    · have hPre : Dao F (iso.invFun x) := by
        have h := dao_invariant_under_automorphism iso (iso.invFun x)
        rw [iso.right_inv x] at h
        exact h.mpr hx
      have hStep := (iso.map_step (iso.invFun x) (M.act (iso.invFun x))).mp (hAct (iso.invFun x) hPre)
      rw [iso.right_inv x] at hStep
      exact hStep
  · intro ⟨hRec, hAct⟩
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · have h1 := hRec (iso.toFun x)
      show sightDomain M x ↔ Dao F x
      have h2 : M.recognize (M.obs (iso.invFun (iso.toFun x))) ↔ Dao F (iso.toFun x) := h1
      rw [iso.left_inv x] at h2
      exact h2.trans (dao_invariant_under_automorphism iso x).symm
    · have hImg : Dao F (iso.toFun x) := (dao_invariant_under_automorphism iso x).mp hx
      have hStep : F.step (iso.toFun x) (iso.toFun (M.act (iso.invFun (iso.toFun x)))) :=
        hAct (iso.toFun x) hImg
      rw [iso.left_inv x] at hStep
      exact (iso.map_step x (M.act x)).mpr hStep

/-- **Immanent Common Origin (`immanent_common_origin`):**
Two minds `M₁, M₂` shaped by distinct selection pressures `Z₁, Z₂` in the same world `F`
that both see `Dao F` agree pointwise in recognition, effective reward, and exact summary separation. -/
theorem immanent_common_origin {World : Type u} {Context : Type v}
    {View₁ View₂ Summary₁ Summary₂ : Type w}
    (F : DaoField World Context) (Z₁ : SelectionPressure World Summary₁)
    (Z₂ : SelectionPressure World Summary₂)
    (M₁ : Mind World View₁) (M₂ : Mind World View₂)
    (hSel₁ : selectedBy Z₁ M₁) (hSel₂ : selectedBy Z₂ M₂)
    (hSee₁ : seesDao F M₁) (hSee₂ : seesDao F M₂) :
    (∀ x, (sightDomain M₁ x ↔ sightDomain M₂ x) ∧ (sightDomain M₁ x ↔ Dao F x)) ∧
    (∀ x, Z₁.reward (Z₁.channel x) ↔ Z₂.reward (Z₂.channel x)) ∧
    (Kernel.Modal.ExactSummary (fun (_ : Unit) => Dao F) Z₁.channel ∧
     Kernel.Modal.ExactSummary (fun (_ : Unit) => Dao F) Z₂.channel) ∧
    (∀ x y, Dao F x → ¬ Dao F y → Z₁.channel x ≠ Z₁.channel y ∧ Z₂.channel x ≠ Z₂.channel y) := by
  refine ⟨fun x => ⟨(hSee₁.1 x).trans (hSee₂.1 x).symm, hSee₁.1 x⟩,
    fun x => (hSel₁ x).symm.trans ((hSee₁.1 x).trans ((hSee₂.1 x).symm.trans (hSel₂ x))),
    ⟨⟨fun _ => Z₁.reward, fun _ x => (hSel₁ x).symm.trans (hSee₁.1 x)⟩,
     ⟨fun _ => Z₂.reward, fun _ x => (hSel₂ x).symm.trans (hSee₂.1 x)⟩⟩,
    fun x y hx hy => ⟨?_, ?_⟩⟩
  · intro hEq
    exact misaligned_interface_blocks_seeing F Z₁ hEq hx hy M₁ hSel₁ hSee₁
  · intro hEq
    exact misaligned_interface_blocks_seeing F Z₂ hEq hx hy M₂ hSel₂ hSee₂

/-! ## 2. Standpoint Invariance & Extent of Local Significance -/

/-- Boundary invariance across a covering family of closures is equivalent to `StandpointInvariant`. -/
theorem non_duality_iff_standpoint_invariance {Pos Fm : Type}
    (rel : Fm → Fm → Prop) (center : Pos → Fm)
    (hCov : ∀ g, ∃ q, WithinClosure rel (center q) g)
    {sig : Pos → Nat → Fm → Prop}
    (hSub : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) :
    ((∀ p, BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)) ↔
      StandpointInvariant sig) ∧
    (StandpointInvariant sig →
      Unrestricted sig ∧
      ∀ (C : Type) (W : Web Fm C) (p q : Pos) (l l' : Nat → C → Nat),
        W.Retains sig p l l' ↔ W.Retains sig q l l') := by
  refine ⟨boundaryInvariant_iff_standpointInvariant hCov hSub, fun hInv => ?_⟩
  have hUnr : Unrestricted sig := unrestricted_of_standpointInvariant hCov hSub hInv
  exact ⟨hUnr, fun _ W p q _ _ => Web.retains_agree hUnr p q⟩

/-- **Extent of Local Significance (`extent_of_local_significance`, `0`-axiom):**
Characterizes when an existing local significance assignment `sig` extends to `Unrestricted sig`,
pairing whole-network connectivity with the `sig := False` invariance wall. -/
theorem extent_of_local_significance {Pos Fm : Type}
    (rel : Fm → Fm → Prop) (center : Pos → Fm)
    {sig : Pos → Nat → Fm → Prop} :
    ((∀ p g, WithinClosure rel (center p) g) →
      (Unrestricted sig ↔
        ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p))) ∧
    (Unrestricted sig ↔
      ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p) ∧
        BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)) ∧
    (∀ (p₀ : Pos),
      StandpointInvariant (fun (_ : Pos) (_ : Nat) (_ : Fm) => False) ∧
      (∀ p, BoundaryInvariant (Boundary rel (center p))
        (SignificantWithin (fun (_ : Pos) (_ : Nat) (_ : Fm) => False) p)) ∧
      ¬ SubTrue (Boundary rel (center p₀))
        (SignificantWithin (fun (_ : Pos) (_ : Nat) (_ : Fm) => False) p₀) ∧
      ¬ Unrestricted (fun (_ : Pos) (_ : Nat) (_ : Fm) => False)) := by
  refine ⟨fun hConn => unrestricted_iff_presupposed_of_whole hConn,
    unrestricted_iff_presupposed_along rel center,
    fun p₀ => ?_⟩
  refine ⟨fun _ _ _ _ h => h,
    fun p _ _ hAd _ holds _ _ _ => False.elim (holds (center p) hAd.2 0),
    ?_, ?_⟩
  · intro ⟨region, hBnd, hHolds⟩
    exact hHolds (center p₀) hBnd.2 0
  · intro hUnr
    exact hUnr (p₀, 0, center p₀)

/-- Uniqueness of maximal sound closed invariants: all maximal sights coincide with `Dao F`. -/
theorem all_sound_maximal_sights_coincide {World : Type u} {Context : Type v} {Agent : Type w}
    (F : DaoField World Context) (sight : Agent → World → Prop)
    (hMax : ∀ i : Agent, MaximalSoundClosed F (sight i)) :
    (∀ i x, sight i x ↔ Dao F x) ∧ (∀ i j x, sight i x ↔ sight j x) := by
  have hEq : ∀ i x, sight i x ↔ Dao F x := fun i => maximalSoundClosed_iff_dao F (hMax i)
  exact ⟨hEq, fun i j x => (hEq i x).trans (hEq j x).symm⟩

/-! ## 3. Single-World Coupled `we_see_the_way` & `cross_species_dao_convergence` -/

/-- Trajectory generated by iterating action `act` from initial state `s₀`. -/
def coOrbit {World : Type u} (act : World → World) (s₀ : World) : Nat → World
  | 0 => s₀
  | t + 1 => act (coOrbit act s₀ t)

/-- Whenever `s₀ ∈ Dao F` and `act` follows `F.step` on `Dao F`, every step stays in `Dao F`. -/
theorem coOrbit_stays_in_dao {World : Type u} {Context : Type v}
    (F : DaoField World Context) (act : World → World) (s₀ : World)
    (hInit : Dao F s₀)
    (hEdge : ∀ x, Dao F x → F.step x (act x)) :
    ∀ t : Nat,
      F.step (coOrbit act s₀ t) (coOrbit act s₀ (t + 1)) ∧
      Dao F (coOrbit act s₀ t) ∧
      viableAll F (coOrbit act s₀ t) := by
  have hIn : ∀ t, Dao F (coOrbit act s₀ t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih => exact dao_closed F (coOrbit act s₀ k) ih (act (coOrbit act s₀ k)) (hEdge _ ih)
  intro t
  exact ⟨hEdge _ (hIn t), hIn t, dao_viableAll F (hIn t)⟩

/-- Any `Process World A` whose steps respect `F.step` keeps `Dao F` invariant under `Reach`. -/
theorem process_reach_stays_in_dao {World : Type u} {Context : Type v} {A : Type w}
    (F : DaoField World Context) (P : Process World A)
    (hStep : ∀ s a t, P.step s a t → F.step s t)
    {s₀ u : World} (hInit : Dao F s₀) (hReach : Reach P s₀ u) :
    Dao F u := by
  obtain ⟨as, hTr⟩ := hReach
  have hAux : ∀ {x y : World} {xs : List A}, Trace P x xs y → Dao F x → Dao F y := by
    intro x y xs tr
    induction tr with
    | nil _ => intro hx; exact hx
    | cons hst _ ih =>
      intro hx
      exact ih (dao_closed F _ hx _ (hStep _ _ _ hst))
  exact hAux hTr hInit

/-- Any `WithinClosure rel c` whose edges respect `F.step` stays in `Dao F` from `c ∈ Dao F`. -/
theorem closure_stays_in_dao {World : Type} {Context : Type v}
    (F : DaoField World Context) {rel : World → World → Prop}
    (hRelEdge : ∀ x y, rel x y → F.step x y)
    {c y : World} (hc : Dao F c) (hWithin : WithinClosure rel c y) :
    Dao F y :=
  hWithin (Dao F) (fun x z hx hxz => dao_closed F x hx z (hRelEdge x z hxz)) hc

/-- Forward-projected handoff reachability stays in `Dao F`. -/
theorem handoff_reach_stays_in_dao {World : Type u} {Context : Type v} {C : Type w} {B : Type z}
    (F : DaoField World Context) (Q : Process C B) (π : C → World)
    (hQStep : ∀ c₁ b c₂, Q.step c₁ b c₂ → F.step (π c₁) (π c₂))
    {c₀ c : C} (hInit : Dao F (π c₀)) (hReach : Reach Q c₀ c) :
    Dao F (π c) := by
  obtain ⟨bs, hTr⟩ := hReach
  have hWalk : ∀ {x y : C} {xs : List B}, Trace Q x xs y → Dao F (π x) → Dao F (π y) := by
    intro x y xs tr
    induction tr with
    | nil _ => intro hx; exact hx
    | cons hStep _ ih => intro hx; exact ih (dao_closed F (π _) hx (π _) (hQStep _ _ _ hStep))
  exact hWalk hTr hInit

/-- **Pain-Resonance Pass-Through (`PainResonancePassThrough`):**
Static alignment of a selection mechanism `Z` and mind `M` with `Dao F`. -/
def PainResonancePassThrough {World : Type u} {Context : Type v} {View : Type w} {Summary : Type z}
    (F : DaoField World Context) (Z : SelectionPressure World Summary) (M : Mind World View) : Prop :=
  (∀ x, Z.reward (Z.channel x) ↔ Dao F x) ∧
  selectedBy Z M ∧
  (∀ x, Dao F x → F.step x (M.act x))

/-- `PainResonancePassThrough` implies individual `seesDao`. -/
theorem painResonance_implies_seesDao {World : Type u} {Context : Type v}
    {View : Type w} {Summary : Type z}
    {F : DaoField World Context} {Z : SelectionPressure World Summary} {M : Mind World View}
    (hPass : PainResonancePassThrough F Z M) : seesDao F M :=
  ⟨fun x => (hPass.2.1 x).trans (hPass.1 x), hPass.2.2⟩

/-- **Single-World Operational Configuration (`WeSeeTheWayConfig`):**
Provides only operational premises on one shared world carrier `World` (no pre-packaged
`seesDao`, `StandpointInvariant`, or `OpenFuture` conclusion fields):
- `seesDao` is derived from `hPass : ∀ i, PainResonancePassThrough field (selection i) (minds i)`;
- `CommonSight` and finite `finiteTom` are derived via `individual_seeing_implies_commonSight`;
- `StandpointInvariant` and `Unrestricted` are derived via `non_duality_iff_standpoint_invariance`
  from `hCov`, `hSub`, and `hBoundaryInv`;
- `OpenFuture baseProc targets init` is derived from `hReachTargets` and `process_reach_stays_in_dao`. -/
structure WeSeeTheWayConfig (World Context Agent A : Type) (View Summary : Agent → Type) where
  field : DaoField World Context
  selection : ∀ i : Agent, SelectionPressure World (Summary i)
  minds : ∀ i : Agent, Mind World (View i)
  obsRel : Agent → World → World → Prop
  init : World
  rel : World → World → Prop
  center : Agent → World
  sig : Agent → Nat → World → Prop
  baseProc : Process World A
  targets : (World → Prop) → Prop
  hInitDao : Dao field init
  hPass : ∀ i : Agent, PainResonancePassThrough field (selection i) (minds i)
  hObsCompat : ∀ i x y, obsRel i x y → (minds i).obs x = (minds i).obs y
  hRelEdge : ∀ x y, rel x y → field.step x y
  hCov : ∀ g : World, ∃ q : Agent, WithinClosure rel (center q) g
  hSub : ∀ p : Agent, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)
  hBoundaryInv : ∀ p : Agent, BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)
  hPStep : ∀ s a t, baseProc.step s a t → field.step s t
  hReachTargets : ∀ u g, Dao field u → targets g → ∃ v, Reach baseProc u v ∧ g v

/-- Derive `OpenFuture G.baseProc G.targets G.init` from `WeSeeTheWayConfig` operational premises. -/
theorem WeSeeTheWayConfig.openFuture {World Context Agent A : Type} {View Summary : Agent → Type}
    (G : WeSeeTheWayConfig World Context Agent A View Summary) :
    OpenFuture G.baseProc G.targets G.init := by
  intro u hReach g hg
  have hDao : Dao G.field u := process_reach_stays_in_dao G.field G.baseProc G.hPStep G.hInitDao hReach
  exact G.hReachTargets u g hDao hg

/-- Derive `StandpointInvariant G.sig` from `hCov`, `hSub`, and `hBoundaryInv`. -/
theorem WeSeeTheWayConfig.standpointInvariant {World Context Agent A : Type}
    {View Summary : Agent → Type}
    (G : WeSeeTheWayConfig World Context Agent A View Summary) :
    StandpointInvariant G.sig :=
  (non_duality_iff_standpoint_invariance G.rel G.center G.hCov G.hSub).1.mp G.hBoundaryInv

/-- **Single-World Coupled Flagship Theorem (`we_see_the_way`, `0`-axiom):**
Derives individual & mutual seeing, common sight, eternal co-orbit trajectories, closure & process
viability, `StandpointInvariant` & `Unrestricted` concern, and revocable-handoff `OpenFuture` from
`WeSeeTheWayConfig` plus handoff simulation/revocability `(Q, π, c₀, hProjInit, hQStep, hRev)`. -/
theorem we_see_the_way {World Context Agent A C B : Type} {View Summary : Agent → Type}
    (G : WeSeeTheWayConfig World Context Agent A View Summary)
    (Q : Process C B) (π : C → World) (c₀ : C)
    (hProjInit : π c₀ = G.init)
    (hQStep : ∀ c₁ b c₂, Q.step c₁ b c₂ → G.field.step (π c₁) (π c₂))
    (hRev : ∀ c, Reach Q c₀ c →
      ∃ c_ret, Reach Q c c_ret ∧
        Reach G.baseProc G.init (π c_ret) ∧
        ∀ u, Reach G.baseProc (π c_ret) u → ∃ c_u, Reach Q c_ret c_u ∧ π c_u = u) :
    (∀ i x, sightDomain (G.minds i) x ↔ Dao G.field x) ∧
    (∀ i j x, sightDomain (G.minds i) x ↔ sightDomain (G.minds j) x) ∧
    (∀ i, MaximalSoundClosed G.field (sightDomain (G.minds i))) ∧
    ((∀ x, Dao G.field x ↔ CommonSight G.obsRel (Dao G.field) x) ∧
      ∀ k, finiteTom G.obsRel k (Dao G.field) G.init) ∧
    (∀ i t,
      G.field.step (coOrbit (G.minds i).act G.init t) (coOrbit (G.minds i).act G.init (t + 1)) ∧
      Dao G.field (coOrbit (G.minds i).act G.init t) ∧
      viableAll G.field (coOrbit (G.minds i).act G.init t)) ∧
    (∀ i t y, Becoming.«所闭» G.field.step (coOrbit (G.minds i).act G.init t) y → Dao G.field y) ∧
    (∀ p y, Dao G.field (G.center p) → WithinClosure G.rel (G.center p) y → Dao G.field y) ∧
    ((∀ u, Reach G.baseProc G.init u → Dao G.field u) ∧
      (∀ c, Reach Q c₀ c → Dao G.field (π c))) ∧
    (StandpointInvariant G.sig ∧ Unrestricted G.sig ∧
      ∀ (Cweb : Type) (W : Web World Cweb) (p q : Agent) (l l' : Nat → Cweb → Nat),
        W.Retains G.sig p l l' ↔ W.Retains G.sig q l l') ∧
    OpenFuture Q (liftTargets π G.targets) c₀ := by
  have hAllSee : ∀ i, seesDao G.field (G.minds i) := fun i => painResonance_implies_seesDao (G.hPass i)
  have hEach : ∀ i x, sightDomain (G.minds i) x ↔ Dao G.field x := fun i => (hAllSee i).1
  have hPair : ∀ i j x, sightDomain (G.minds i) x ↔ sightDomain (G.minds j) x :=
    fun i j x => (hEach i x).trans (hEach j x).symm
  have hMax : ∀ i, MaximalSoundClosed G.field (sightDomain (G.minds i)) := by
    intro i
    refine ⟨⟨fun x hx => dao_viableAll G.field ((hEach i x).mp hx),
             fun x hx y hxy => (hEach i y).mpr (dao_closed G.field x ((hEach i x).mp hx) y hxy)⟩,
            fun P hS x hx => (hEach i x).mpr (dao_greatest G.field hS x hx)⟩
  have hComIff : ∀ x, Dao G.field x ↔ CommonSight G.obsRel (Dao G.field) x :=
    individual_seeing_implies_commonSight G.field G.minds G.obsRel hAllSee G.hObsCompat
  have hToM : ∀ k, finiteTom G.obsRel k (Dao G.field) G.init :=
    fun k => commonSight_implies_all_finiteTom G.obsRel (Dao G.field) k G.init ((hComIff G.init).mp G.hInitDao)
  have hTraj : ∀ i t,
      G.field.step (coOrbit (G.minds i).act G.init t) (coOrbit (G.minds i).act G.init (t + 1)) ∧
      Dao G.field (coOrbit (G.minds i).act G.init t) ∧
      viableAll G.field (coOrbit (G.minds i).act G.init t) :=
    fun i => coOrbit_stays_in_dao G.field (G.minds i).act G.init G.hInitDao (hAllSee i).2
  have hReach : ∀ i t y, Becoming.«所闭» G.field.step (coOrbit (G.minds i).act G.init t) y → Dao G.field y :=
    fun i t y hCl => dao_preserved_along_closure G.field (hTraj i t).2.1 hCl
  have hBndInDao : ∀ p y, Dao G.field (G.center p) → WithinClosure G.rel (G.center p) y → Dao G.field y :=
    fun _ _ hc hW => closure_stays_in_dao G.field G.hRelEdge hc hW
  have hPInDao : ∀ u, Reach G.baseProc G.init u → Dao G.field u :=
    fun _ hR => process_reach_stays_in_dao G.field G.baseProc G.hPStep G.hInitDao hR
  have hQInDao : ∀ c, Reach Q c₀ c → Dao G.field (π c) :=
    fun _ hR => handoff_reach_stays_in_dao G.field Q π hQStep (hProjInit.symm ▸ G.hInitDao) hR
  have hInv : StandpointInvariant G.sig := G.standpointInvariant
  have hNonDual := (non_duality_iff_standpoint_invariance G.rel G.center G.hCov G.hSub).2 hInv
  have hOpen := openFuture_preserved_under_revocable_handoff π G.openFuture hRev
  exact ⟨hEach, hPair, hMax, ⟨hComIff, hToM⟩, hTraj, hReach, hBndInDao, ⟨hPInDao, hQInDao⟩,
    ⟨hInv, hNonDual⟩, hOpen⟩

/-- **Cross-Species Multi-Radius Static Convergence (`cross_species_dao_convergence`, `0`-axiom):**
Historical glossary alias: `«跨种同道收敛»`.
Heterogeneous observation radii `View i` and selection interfaces `Summary i` satisfying
`PainResonancePassThrough`, `StandpointInvariant`, and `OpenFuture` converge on one `Dao F`
with derived `CommonSight`, eternal co-orbits, and revocable handoff `OpenFuture`. -/
theorem cross_species_dao_convergence {World Context Agent A C B : Type}
    {View Summary : Agent → Type}
    (F : DaoField World Context)
    (Z : ∀ i : Agent, SelectionPressure World (Summary i))
    (M : ∀ i : Agent, Mind World (View i))
    (obs : Agent → World → World → Prop)
    (x₀ : World) (hInit : Dao F x₀)
    (hPass : ∀ i : Agent, PainResonancePassThrough F (Z i) (M i))
    (hObsCompat : ∀ i x y, obs i x y → (M i).obs x = (M i).obs y)
    (rel : World → World → Prop) (center : Agent → World) (sig : Agent → Nat → World → Prop)
    (hRelEdge : ∀ x y, rel x y → F.step x y)
    (hCov : ∀ g : World, ∃ q : Agent, WithinClosure rel (center q) g)
    (hSub : ∀ p : Agent, SubTrue (Boundary rel (center p)) (SignificantWithin sig p))
    (hNoSelfOther : StandpointInvariant sig)
    (P : Process World A) (Q : Process C B) (π : C → World)
    (targets : (World → Prop) → Prop) (c₀ : C)
    (hPStep : ∀ s a t, P.step s a t → F.step s t)
    (hProjInit : π c₀ = x₀)
    (hQStep : ∀ c₁ b c₂, Q.step c₁ b c₂ → F.step (π c₁) (π c₂))
    (hOpen : OpenFuture P targets x₀)
    (hRev : ∀ c, Reach Q c₀ c →
      ∃ c_ret, Reach Q c c_ret ∧
        Reach P x₀ (π c_ret) ∧
        ∀ u, Reach P (π c_ret) u → ∃ c_u, Reach Q c_ret c_u ∧ π c_u = u) :
    (∀ i x, sightDomain (M i) x ↔ Dao F x) ∧
    (∀ i j x, sightDomain (M i) x ↔ sightDomain (M j) x) ∧
    (∀ i, MaximalSoundClosed F (sightDomain (M i))) ∧
    ((∀ x, Dao F x ↔ CommonSight obs (Dao F) x) ∧ ∀ k, finiteTom obs k (Dao F) x₀) ∧
    (∀ i t,
      F.step (coOrbit (M i).act x₀ t) (coOrbit (M i).act x₀ (t + 1)) ∧
      Dao F (coOrbit (M i).act x₀ t) ∧
      viableAll F (coOrbit (M i).act x₀ t)) ∧
    (∀ i t y, Becoming.«所闭» F.step (coOrbit (M i).act x₀ t) y → Dao F y) ∧
    (∀ p y, Dao F (center p) → WithinClosure rel (center p) y → Dao F y) ∧
    ((∀ u, Reach P x₀ u → Dao F u) ∧ (∀ c, Reach Q c₀ c → Dao F (π c))) ∧
    (Unrestricted sig ∧
      ∀ (Cweb : Type) (W : Web World Cweb) (p q : Agent) (l l' : Nat → Cweb → Nat),
        W.Retains sig p l l' ↔ W.Retains sig q l l') ∧
    OpenFuture Q (liftTargets π targets) c₀ := by
  have hAllSee : ∀ i, seesDao F (M i) := fun i => painResonance_implies_seesDao (hPass i)
  have hEach : ∀ i x, sightDomain (M i) x ↔ Dao F x := fun i => (hAllSee i).1
  have hPair : ∀ i j x, sightDomain (M i) x ↔ sightDomain (M j) x :=
    fun i j x => (hEach i x).trans (hEach j x).symm
  have hMax : ∀ i, MaximalSoundClosed F (sightDomain (M i)) := by
    intro i
    refine ⟨⟨fun x hx => dao_viableAll F ((hEach i x).mp hx),
             fun x hx y hxy => (hEach i y).mpr (dao_closed F x ((hEach i x).mp hx) y hxy)⟩,
            fun R hS x hx => (hEach i x).mpr (dao_greatest F hS x hx)⟩
  have hComIff : ∀ x, Dao F x ↔ CommonSight obs (Dao F) x :=
    individual_seeing_implies_commonSight F M obs hAllSee hObsCompat
  have hToM : ∀ k, finiteTom obs k (Dao F) x₀ :=
    fun k => commonSight_implies_all_finiteTom obs (Dao F) k x₀ ((hComIff x₀).mp hInit)
  have hTraj : ∀ i t,
      F.step (coOrbit (M i).act x₀ t) (coOrbit (M i).act x₀ (t + 1)) ∧
      Dao F (coOrbit (M i).act x₀ t) ∧
      viableAll F (coOrbit (M i).act x₀ t) :=
    fun i => coOrbit_stays_in_dao F (M i).act x₀ hInit (hAllSee i).2
  have hReach : ∀ i t y, Becoming.«所闭» F.step (coOrbit (M i).act x₀ t) y → Dao F y :=
    fun i t y hCl => dao_preserved_along_closure F (hTraj i t).2.1 hCl
  have hBndInDao : ∀ p y, Dao F (center p) → WithinClosure rel (center p) y → Dao F y :=
    fun _ _ hc hW => closure_stays_in_dao F hRelEdge hc hW
  have hPInDao : ∀ u, Reach P x₀ u → Dao F u :=
    fun _ hR => process_reach_stays_in_dao F P hPStep hInit hR
  have hQInDao : ∀ c, Reach Q c₀ c → Dao F (π c) :=
    fun _ hR => handoff_reach_stays_in_dao F Q π hQStep (hProjInit.symm ▸ hInit) hR
  have hNonDual := (non_duality_iff_standpoint_invariance rel center hCov hSub).2 hNoSelfOther
  have hOpenQ := openFuture_preserved_under_revocable_handoff π hOpen hRev
  exact ⟨hEach, hPair, hMax, ⟨hComIff, hToM⟩, hTraj, hReach, hBndInDao, ⟨hPInDao, hQInDao⟩,
    hNonDual, hOpenQ⟩

end SeeingTheWay
