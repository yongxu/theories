import Becoming.Frame
import Becoming.Viability
import Becoming.PredicateIteration
import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Compositional Partial-Observation Policy Synthesis (`ConstructiveSynthesis.PartialObs`)

AI-written (Wave 3A Crown 1, 28 November 2026).

Eliminates state-oracle / next-state-oracle policy synthesis by formalizing exact
observation-history-only policy synthesis via greatest fixed points on belief states
(Knaster–Tarski), executable finite-state fixed-point synthesis, exact physical probe
resolution–reserve headroom separation, and compositional nonblocking multi-controller
feedback wiring grounded in `Becoming.Frame` and `Becoming.Viability`.

## Main Results
1. **Partial-Observation Knowledge-Game Safety Operator & Greatest Fixed Point:**
   `safetyOp`, `safetyOp_mono`, `WinningBelief`, `winningBelief_unfold`,
   `postfixed_subset_winningBelief`, `deadlock_state_not_winning`,
   `winningBelief_downward_closed`, and `winningBelief_mono_of_obs_refinement`, with the
   anti-deadlock admissibility condition `AdmissibleAct` preventing controllers from winning
   vacuously by deadlocking the plant.
2. **Exact Soundness & Completeness of Pure Observation-History Policies:**
   `mem_beliefAlong_iff_obsRun` and `winningBelief_iff_exists_safe_obs_policy`, proving
   `B₀ ∈ WinningBelief G ↔ ∃ π : List Obs → Act, SafeFrom G B₀ π` with zero hidden-state
   oracle (using `Classical.choose` in `synthPolicy` over arbitrary state spaces; see #3 for
   the computable finite-state twin `execSynthPolicy`), plus
   `winningBelief_closedLoop_viability_kernel` connecting directly to `Becoming.Viability.Kernel`
   and infinite guarded `Becoming.Run` executions.
3. **Executable Finite-State Synthesis:**
   `finSafetyStep_stabilizes`, `mem_finWinningBelief_iff`, and `finite_exec_synthesis`,
   showing the computable finite belief operator stabilizes in at most `2 ^ Fintype.card X`
   iterations and synthesizes the computable safe observation-history policy `execSynthPolicy`.
4. **Sharp Physical Probe Resolution–Reserve Separation Witness:**
   `fullTwoMode_winning_modes`, `coarseTwoMode_ambiguous_not_winning`,
   `probe_resolution_reserve_iff` (`probeInitBelief res ∈ WinningBelief (probeGame floor probeDraw) ↔ floor + probeDraw ≤ res`,
   with pre-subtraction headroom guard preventing `Nat` subtraction truncation), and
   `probe_headroom_strict_separation`.
5. **Compositional Multi-Controller Feedback Wiring:**
   `coupled_winningBelief_prod`, `coupled_partial_obs_nonblocking_viability`,
   `coupled_paired_storage_viability`, and the safety-active shared-bus probe-sag witness
   (`coupledBusWiring`, `coupledBus_winning_iff`, `coupledBus_ignoring_coupling_fails`,
   `coupledBusFeedback_viability`), proving that local winning beliefs compose into a
   nonblocking joint `Becoming.Viability.Kernel` maintaining the combined local reserve floor
   (`floor₁ + floor₂ ≤ res₁ + res₂`) under purely local observation-history policies (zero
   centralized oracle). -/

namespace ConstructiveSynthesis.PartialObs

open Becoming

universe u v w u₁ v₁ w₁ u₂ v₂ w₂

/-! ## 1. Partial-Observation Game Model and Belief-Space Greatest Fixed Point -/

/-- A partial-observation transition game with safety guard `Guard`. -/
structure POGame (X : Type u) (Act : Type v) (Obs : Type w) where
  Step : X → Act → X → Prop
  obs : X → Obs
  Guard : X → Prop

/-- Anti-deadlock admissibility: action `a` must admit at least one successor from every
state in belief `B`, ruling out vacuous safety via plant deadlock. -/
def AdmissibleAct {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B : Set X) (a : Act) : Prop :=
  ∀ x ∈ B, ∃ x', G.Step x a x'

theorem admissibleAct_mono {X : Type u} {Act : Type v} {Obs : Type w}
    {G : POGame X Act Obs} {B₁ B₂ : Set X} {a : Act}
    (hsub : B₁ ⊆ B₂) (hadm : AdmissibleAct G B₂ a) : AdmissibleAct G B₁ a :=
  fun x hx => hadm x (hsub hx)

/-- Belief update along action `a` and resulting observation `o`. -/
def beliefNext {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B : Set X) (a : Act) (o : Obs) : Set X :=
  { x' | G.obs x' = o ∧ ∃ x ∈ B, G.Step x a x' }

theorem beliefNext_mono {X : Type u} {Act : Type v} {Obs : Type w}
    {G : POGame X Act Obs} {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂) (a : Act) (o : Obs) :
    beliefNext G B₁ a o ⊆ beliefNext G B₂ a o :=
  fun _ ⟨ho, x, hx, hstep⟩ => ⟨ho, x, hsub hx, hstep⟩

theorem beliefNext_empty {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (a : Act) (o : Obs) :
    beliefNext G ∅ a o = ∅ := by
  ext x'
  simp [beliefNext]

theorem beliefNext_nonempty_of_step {X : Type u} {Act : Type v} {Obs : Type w}
    {G : POGame X Act Obs} {B : Set X} {a : Act} {x x' : X}
    (hx : x ∈ B) (hstep : G.Step x a x') :
    (beliefNext G B a (G.obs x')).Nonempty :=
  ⟨x', rfl, x, hx, hstep⟩

theorem belief_nonempty_of_beliefNext_nonempty {X : Type u} {Act : Type v} {Obs : Type w}
    {G : POGame X Act Obs} {B : Set X} {a : Act} {o : Obs}
    (hne : (beliefNext G B a o).Nonempty) : B.Nonempty := by
  obtain ⟨_, _, x, hx, _⟩ := hne
  exact ⟨x, hx⟩

/-- Knowledge-game one-step safety operator on sets of belief states. -/
def safetyOp {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (W : Set (Set X)) : Set (Set X) :=
  { B | (∀ x ∈ B, G.Guard x) ∧
        ∃ a : Act, AdmissibleAct G B a ∧
          ∀ o : Obs, (beliefNext G B a o).Nonempty → beliefNext G B a o ∈ W }

theorem safetyOp_mono {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) : Monotone (safetyOp G) := by
  intro W₁ W₂ hW B ⟨hguard, a, hadm, hnext⟩
  exact ⟨hguard, a, hadm, fun o hne => hW (hnext o hne)⟩

/-- Monotone order homomorphism packaging `safetyOp G` for Knaster–Tarski. -/
def safetyOrderHom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) : Set (Set X) →o Set (Set X) :=
  ⟨safetyOp G, safetyOp_mono G⟩

/-- The greatest fixed point of the knowledge-game safety operator. -/
def WinningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) : Set (Set X) :=
  OrderHom.gfp (safetyOrderHom G)

/-- Fixed-point unfolding of `WinningBelief`. -/
theorem winningBelief_unfold {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) :
    WinningBelief G = safetyOp G (WinningBelief G) :=
  (OrderHom.map_gfp (safetyOrderHom G)).symm

/-- Knaster–Tarski coinduction principle: every post-fixed belief set lies in `WinningBelief`. -/
theorem postfixed_subset_winningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    {G : POGame X Act Obs} {W : Set (Set X)}
    (hpost : W ⊆ safetyOp G W) : W ⊆ WinningBelief G :=
  OrderHom.le_gfp (safetyOrderHom G) hpost

theorem winningBelief_guard {X : Type u} {Act : Type v} {Obs : Type w}
    {G : POGame X Act Obs} {B : Set X} (hB : B ∈ WinningBelief G) :
    ∀ x ∈ B, G.Guard x := by
  rw [winningBelief_unfold] at hB
  exact hB.1

/-- Anti-deadlock non-cheating theorem: any belief containing a deadlocked state (no outgoing
transition under any action) is excluded from `WinningBelief`, even if `Guard` holds everywhere. -/
theorem deadlock_state_not_winning {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) {B : Set X} {x : X}
    (hx : x ∈ B) (hdead : ∀ (a : Act) (x' : X), ¬ G.Step x a x') :
    B ∉ WinningBelief G := by
  intro hwin
  rw [winningBelief_unfold] at hwin
  obtain ⟨_, a, hadm, _⟩ := hwin
  obtain ⟨x', hstep⟩ := hadm x hx
  exact hdead a x' hstep

/-- Finer knowledge (a smaller belief set) preserves membership in `WinningBelief`. -/
theorem winningBelief_downward_closed {X : Type u} {Act : Type v} {Obs : Type w}
    {G : POGame X Act Obs} {B' B : Set X}
    (hsub : B' ⊆ B) (hB : B ∈ WinningBelief G) : B' ∈ WinningBelief G := by
  let W : Set (Set X) := { S | ∃ U ∈ WinningBelief G, S ⊆ U }
  have hpost : W ⊆ safetyOp G W := by
    rintro S ⟨U, hU, hSU⟩
    rw [winningBelief_unfold] at hU
    obtain ⟨hguard, a, hadm, hnext⟩ := hU
    refine ⟨fun x hx => hguard x (hSU hx), a, admissibleAct_mono hSU hadm, fun o hne => ?_⟩
    have hsubNext : beliefNext G S a o ⊆ beliefNext G U a o := beliefNext_mono hSU a o
    have hneU : (beliefNext G U a o).Nonempty := hne.mono hsubNext
    exact ⟨beliefNext G U a o, hnext o hneU, hsubNext⟩
  exact postfixed_subset_winningBelief hpost ⟨B, hB, hsub⟩

/-- Observation refinement monotonicity: refining `obs` on the same dynamics and guard
can only enlarge `WinningBelief`. -/
theorem winningBelief_mono_of_obs_refinement
    {X : Type u} {Act : Type v} {Obs₁ : Type w₁} {Obs₂ : Type w₂}
    {G_coarse : POGame X Act Obs₁} {G_fine : POGame X Act Obs₂}
    (hStep : G_fine.Step = G_coarse.Step)
    (hGuard : G_fine.Guard = G_coarse.Guard)
    (hrefine : ∀ x y : X, G_fine.obs x = G_fine.obs y → G_coarse.obs x = G_coarse.obs y) :
    WinningBelief G_coarse ⊆ WinningBelief G_fine := by
  apply postfixed_subset_winningBelief
  intro B hB
  have hB' : B ∈ safetyOp G_coarse (WinningBelief G_coarse) := by
    rwa [← winningBelief_unfold]
  obtain ⟨hguard, a, hadm, hnext⟩ := hB'
  refine ⟨fun x hx => hGuard.symm ▸ hguard x hx, a, fun x hx => ?_, fun o_f hne => ?_⟩
  · simpa [hStep] using hadm x hx
  · obtain ⟨x₀', ho₀, x₀, hx₀, hstep₀⟩ := hne
    let o_c : Obs₁ := G_coarse.obs x₀'
    have hsub : beliefNext G_fine B a o_f ⊆ beliefNext G_coarse B a o_c := by
      rintro y' ⟨hyo, y, hy, hystep⟩
      refine ⟨hrefine y' x₀' (hyo.trans ho₀.symm), y, hy, ?_⟩
      simpa [hStep] using hystep
    have hne_c : (beliefNext G_coarse B a o_c).Nonempty :=
      ⟨x₀', rfl, x₀, hx₀, by simpa [hStep] using hstep₀⟩
    exact winningBelief_downward_closed hsub (hnext o_c hne_c)

/-! ## 2. Pure Observation-History Policies: Soundness, Completeness, and Viability Bridge -/

/-- A pure observation-history policy: chooses actions solely from observed history `List Obs`,
with zero access to hidden state `X` or transition oracles. -/
abbrev ObsPolicy (Obs : Type w) (Act : Type v) : Type (max w v) :=
  List Obs → Act

/-- Operational execution relation under pure observation-history policy `π` starting from
initial belief `B₀`: `hist` records observations received after initialization. -/
inductive ObsRun {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) : List Obs → X → Prop where
  | init {x₀ : X} : x₀ ∈ B₀ → ObsRun G B₀ π [] x₀
  | step {hist : List Obs} {x x' : X} :
      ObsRun G B₀ π hist x → G.Step x (π hist) x' →
      ObsRun G B₀ π (hist ++ [G.obs x']) x'

/-- Policy `π` is safe and nonblocking from initial belief `B₀`: every compatible
observation-history run stays inside `Guard` and admits a valid continuation. -/
def SafeFrom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) : Prop :=
  ∀ hist x, ObsRun G B₀ π hist x → G.Guard x ∧ ∃ x', G.Step x (π hist) x'

/-- Recursive belief evolution along an observation suffix given prefix history `pre`. -/
def beliefFrom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (π : ObsPolicy Obs Act) :
    List Obs → Set X → List Obs → Set X
  | _, B, [] => B
  | pre, B, o :: rest =>
      beliefFrom G π (pre ++ [o]) (beliefNext G B (π pre) o) rest

/-- Exact belief set induced by policy `π` along observation history `hist`. -/
def beliefAlong {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) (hist : List Obs) : Set X :=
  beliefFrom G π [] B₀ hist

theorem beliefFrom_append {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (π : ObsPolicy Obs Act)
    (xs ys : List Obs) :
    ∀ (pre : List Obs) (B : Set X),
      beliefFrom G π pre B (xs ++ ys) =
        beliefFrom G π (pre ++ xs) (beliefFrom G π pre B xs) ys := by
  induction xs with
  | nil =>
    intro pre B
    simp [beliefFrom]
  | cons o xs ih =>
    intro pre B
    simp only [List.cons_append, beliefFrom]
    rw [ih (pre ++ [o]) (beliefNext G B (π pre) o), List.append_assoc]
    rfl

theorem beliefAlong_nil {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act) :
    beliefAlong G B₀ π [] = B₀ := rfl

theorem beliefAlong_snoc {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act)
    (hist : List Obs) (o : Obs) :
    beliefAlong G B₀ π (hist ++ [o]) = beliefNext G (beliefAlong G B₀ π hist) (π hist) o := by
  unfold beliefAlong
  rw [beliefFrom_append]
  simp [beliefFrom]

/-- **Belief-Endpoint Equivalence:** a state `x` belongs to `beliefAlong G B₀ π hist`
if and only if it is reached along observation history `hist` by an operational `ObsRun`. -/
theorem mem_beliefAlong_iff_obsRun {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B₀ : Set X) (π : ObsPolicy Obs Act)
    (hist : List Obs) (x : X) :
    x ∈ beliefAlong G B₀ π hist ↔ ObsRun G B₀ π hist x := by
  constructor
  · induction hist using List.reverseRecOn generalizing x with
    | nil =>
      intro hx
      rw [beliefAlong_nil] at hx
      exact ObsRun.init hx
    | append_singleton hist o ih =>
      intro hx'
      rw [beliefAlong_snoc] at hx'
      obtain ⟨ho, x₀, hx₀, hstep⟩ := hx'
      rw [← ho]
      exact ObsRun.step (ih x₀ hx₀) hstep
  · intro hrun
    induction hrun with
    | init hx₀ =>
      rw [beliefAlong_nil]
      exact hx₀
    | step _ hstep ih =>
      rw [beliefAlong_snoc]
      exact ⟨rfl, _, ih, hstep⟩

/-- One-step action selector on belief sets using `winningBelief_unfold`, with fallback
action outside `WinningBelief`. -/
noncomputable def chooseWinningAct {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) (B : Set X) : Act :=
  @dite _ (B ∈ WinningBelief G) (Classical.propDecidable _)
    (fun h => Classical.choose ((winningBelief_unfold G ▸ h : B ∈ safetyOp G (WinningBelief G)).2))
    (fun _ => fallback)

theorem chooseWinningAct_spec {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) {B : Set X} (hB : B ∈ WinningBelief G) :
    AdmissibleAct G B (chooseWinningAct G fallback B) ∧
      ∀ o : Obs, (beliefNext G B (chooseWinningAct G fallback B) o).Nonempty →
        beliefNext G B (chooseWinningAct G fallback B) o ∈ WinningBelief G := by
  unfold chooseWinningAct
  rw [dif_pos hB]
  exact Classical.choose_spec ((winningBelief_unfold G ▸ hB : B ∈ safetyOp G (WinningBelief G)).2)

/-- Non-circular observation-history belief tracker for synthesized policies. -/
noncomputable def trackBeliefFrom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) : Set X → List Obs → Set X
  | B, [] => B
  | B, o :: rest =>
      trackBeliefFrom G fallback (beliefNext G B (chooseWinningAct G fallback B) o) rest

theorem trackBeliefFrom_append {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) (xs ys : List Obs) :
    ∀ B : Set X,
      trackBeliefFrom G fallback B (xs ++ ys) =
        trackBeliefFrom G fallback (trackBeliefFrom G fallback B xs) ys := by
  induction xs with
  | nil =>
    intro B
    rfl
  | cons o xs ih =>
    intro B
    simp only [List.cons_append, trackBeliefFrom]
    exact ih (beliefNext G B (chooseWinningAct G fallback B) o)

/-- Belief state tracked purely from initial belief `B₀` and observation history `hist`. -/
noncomputable def synthBelief {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) (B₀ : Set X) (hist : List Obs) : Set X :=
  trackBeliefFrom G fallback B₀ hist

/-- Synthesized pure observation-history policy: depends only on `List Obs`. -/
noncomputable def synthPolicy {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) (B₀ : Set X) : ObsPolicy Obs Act :=
  fun hist => chooseWinningAct G fallback (synthBelief G fallback B₀ hist)

theorem synthBelief_nil {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) (B₀ : Set X) :
    synthBelief G fallback B₀ [] = B₀ := rfl

theorem synthBelief_snoc {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) (B₀ : Set X) (hist : List Obs) (o : Obs) :
    synthBelief G fallback B₀ (hist ++ [o]) =
      beliefNext G (synthBelief G fallback B₀ hist) (synthPolicy G fallback B₀ hist) o := by
  unfold synthBelief synthPolicy
  rw [trackBeliefFrom_append]
  rfl

theorem beliefAlong_synthPolicy {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) (B₀ : Set X) (hist : List Obs) :
    beliefAlong G B₀ (synthPolicy G fallback B₀) hist = synthBelief G fallback B₀ hist := by
  induction hist using List.reverseRecOn with
  | nil =>
    rfl
  | append_singleton hist o ih =>
    rw [beliefAlong_snoc, synthBelief_snoc, ih]

theorem synthBelief_mem_winning_of_nonempty {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    ∀ hist : List Obs, (synthBelief G fallback B₀ hist).Nonempty →
      synthBelief G fallback B₀ hist ∈ WinningBelief G := by
  intro hist
  induction hist using List.reverseRecOn with
  | nil =>
    intro _
    exact hB₀
  | append_singleton hist o ih =>
    intro hne
    rw [synthBelief_snoc] at hne ⊢
    have hprevNe : (synthBelief G fallback B₀ hist).Nonempty :=
      belief_nonempty_of_beliefNext_nonempty hne
    have hprevWin : synthBelief G fallback B₀ hist ∈ WinningBelief G := ih hprevNe
    exact (chooseWinningAct_spec G fallback hprevWin).2 o hne

theorem synthPolicy_safeFrom {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (fallback : Act) {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    SafeFrom G B₀ (synthPolicy G fallback B₀) := by
  intro hist x hrun
  have hx : x ∈ synthBelief G fallback B₀ hist := by
    rw [← beliefAlong_synthPolicy G fallback B₀ hist]
    exact (mem_beliefAlong_iff_obsRun G B₀ (synthPolicy G fallback B₀) hist x).mpr hrun
  have hwin : synthBelief G fallback B₀ hist ∈ WinningBelief G :=
    synthBelief_mem_winning_of_nonempty G fallback hB₀ hist ⟨x, hx⟩
  refine ⟨winningBelief_guard hwin x hx, ?_⟩
  exact (chooseWinningAct_spec G fallback hwin).1 x hx

/-- **Flagship Theorem 1 (Soundness & Completeness of Partial-Observation Policy Synthesis):**
An initial belief `B₀` lies in the Knaster–Tarski greatest fixed point `WinningBelief G`
if and only if there exists a pure observation-history-only policy `π : List Obs → Act`
that keeps every compatible run inside `G.Guard` and nonblocking forever. -/
theorem winningBelief_iff_exists_safe_obs_policy {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B₀ : Set X) :
    B₀ ∈ WinningBelief G ↔ ∃ π : ObsPolicy Obs Act, SafeFrom G B₀ π := by
  constructor
  · intro hB₀
    have hB₀' : B₀ ∈ safetyOp G (WinningBelief G) := by
      rwa [← winningBelief_unfold]
    obtain ⟨_, fallback, _, _⟩ := hB₀'
    exact ⟨synthPolicy G fallback B₀, synthPolicy_safeFrom G fallback hB₀⟩
  · rintro ⟨π, hsafe⟩
    let W : Set (Set X) := { B | ∃ hist : List Obs, B = beliefAlong G B₀ π hist }
    have hpost : W ⊆ safetyOp G W := by
      rintro B ⟨hist, rfl⟩
      refine ⟨fun x hx => (hsafe hist x ((mem_beliefAlong_iff_obsRun G B₀ π hist x).mp hx)).1,
        π hist,
        fun x hx => (hsafe hist x ((mem_beliefAlong_iff_obsRun G B₀ π hist x).mp hx)).2,
        fun o _ => ⟨hist ++ [o], (beliefAlong_snoc G B₀ π hist o).symm⟩⟩
    exact postfixed_subset_winningBelief hpost ⟨[], rfl⟩

/-- Initial observation fibre of a prior set `S₀` conditioned on initial observation `o₀`. -/
def initObsFibre {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (S₀ : Set X) (o₀ : Obs) : Set X :=
  { x ∈ S₀ | G.obs x = o₀ }

/-- Conditioning on an initial observation before the first action: a safe policy indexed by
initial observation exists iff every initial observation fibre lies in `WinningBelief G`. -/
theorem exists_init_obs_policy_iff {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (S₀ : Set X) :
    (∀ o₀ : Obs, initObsFibre G S₀ o₀ ∈ WinningBelief G) ↔
      ∃ π : Obs → ObsPolicy Obs Act,
        ∀ o₀ : Obs, SafeFrom G (initObsFibre G S₀ o₀) (π o₀) := by
  constructor
  · intro hall
    have hex : ∀ o₀ : Obs, ∃ p : ObsPolicy Obs Act, SafeFrom G (initObsFibre G S₀ o₀) p :=
      fun o₀ => (winningBelief_iff_exists_safe_obs_policy G (initObsFibre G S₀ o₀)).mp (hall o₀)
    exact ⟨fun o₀ => Classical.choose (hex o₀), fun o₀ => Classical.choose_spec (hex o₀)⟩
  · rintro ⟨π, hsafe⟩ o₀
    exact (winningBelief_iff_exists_safe_obs_policy G (initObsFibre G S₀ o₀)).mpr ⟨π o₀, hsafe o₀⟩

/-! ### Bridge to `Becoming.Frame` and `Becoming.Viability` -/

/-- Closed-loop `Generative.Process` pairing observation history `List Obs` with plant state `X`
under a pure observation-history policy `π`. -/
def closedLoopProcess {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (π : ObsPolicy Obs Act) :
    Generative.Process (List Obs × X) Unit where
  step s _ s' := G.Step s.2 (π s.1) s'.2 ∧ s'.1 = s.1 ++ [G.obs s'.2]

/-- General nonblocking invariant helper: an invariant region with a valid step from every
member generates an infinite `Becoming.Run` staying inside the region forever. -/
theorem exists_run_of_nonblocking_invariant {S : Type u}
    {P : Generative.Process S Unit} {K : S → Prop}
    (hinv : Becoming.Invariant P K)
    (hstep : ∀ s, K s → ∃ s', P.step s () s')
    {s₀ : S} (hs₀ : K s₀) :
    ∃ r : Becoming.Run P, r.state 0 = s₀ ∧ ∀ n, K (r.state n) := by
  let nextSub : { s : S // K s } → { s : S // K s } := fun p =>
    let s' := Classical.choose (hstep p.1 p.2)
    have hps : P.step p.1 () s' := Classical.choose_spec (hstep p.1 p.2)
    ⟨s', hinv p.1 () s' hps p.2⟩
  let seq : Nat → { s : S // K s } := Nat.rec ⟨s₀, hs₀⟩ (fun _ cur => nextSub cur)
  refine ⟨⟨fun n => (seq n).1, fun _ => (), fun n => ?_⟩, rfl, fun n => (seq n).2⟩
  exact Classical.choose_spec (hstep (seq n).1 (seq n).2)

theorem safeFrom_closedLoop_certificate {X : Type u} {Act : Type v} {Obs : Type w}
    {G : POGame X Act Obs} {B₀ : Set X} {π : ObsPolicy Obs Act}
    (hsafe : SafeFrom G B₀ π) :
    Becoming.Viability.Certificate (closedLoopProcess G π)
      (fun p => G.Guard p.2) (fun p => ObsRun G B₀ π p.1 p.2) := by
  refine ⟨fun p hp => (hsafe p.1 p.2 hp).1, fun s _ s' hstep hs => ?_⟩
  rcases hstep with ⟨hgstep, hhist⟩
  rw [hhist]
  exact ObsRun.step hs hgstep

/-- Every belief in `WinningBelief G` admits a pure observation-history policy whose
closed-loop process places every compatible initial state inside `Becoming.Viability.Kernel`
with nonblocking continuations and an infinite guarded `Becoming.Run`. -/
theorem winningBelief_closedLoop_viability_kernel {X : Type u} {Act : Type v} {Obs : Type w}
    {G : POGame X Act Obs} {B₀ : Set X} (hB₀ : B₀ ∈ WinningBelief G) :
    ∃ π : ObsPolicy Obs Act,
      (∀ x₀ ∈ B₀, Becoming.Viability.Kernel (closedLoopProcess G π)
        (fun p => G.Guard p.2) ([], x₀)) ∧
      (∀ x₀ ∈ B₀, ∀ s, Becoming.Reach (closedLoopProcess G π) ([], x₀) s →
        G.Guard s.2 ∧ ∃ s', (closedLoopProcess G π).step s () s') ∧
      (∀ x₀ ∈ B₀, ∃ r : Becoming.Run (closedLoopProcess G π),
        r.state 0 = ([], x₀) ∧ ∀ n, G.Guard (r.state n).2) := by
  obtain ⟨π, hsafe⟩ := (winningBelief_iff_exists_safe_obs_policy G B₀).mp hB₀
  have hcert := safeFrom_closedLoop_certificate hsafe
  refine ⟨π, ?_, ?_, ?_⟩
  · intro x₀ hx₀
    exact hcert.kernel (ObsRun.init hx₀)
  · intro x₀ hx₀ s hreach
    have hs : ObsRun G B₀ π s.1 s.2 := hcert.closed.reach hreach (ObsRun.init hx₀)
    obtain ⟨hguard, x', hstep⟩ := hsafe s.1 s.2 hs
    exact ⟨hguard, (s.1 ++ [G.obs x'], x'), hstep, rfl⟩
  · intro x₀ hx₀
    have hnonblock : ∀ s, ObsRun G B₀ π s.1 s.2 →
        ∃ s', (closedLoopProcess G π).step s () s' := by
      intro s hs
      obtain ⟨_, x', hstep⟩ := hsafe s.1 s.2 hs
      exact ⟨(s.1 ++ [G.obs x'], x'), hstep, rfl⟩
    obtain ⟨r, hr0, hrK⟩ := exists_run_of_nonblocking_invariant hcert.closed hnonblock
      (s₀ := ([], x₀)) (ObsRun.init hx₀)
    exact ⟨r, hr0, fun n => hcert.within (r.state n) (hrK n)⟩

/-! ## 3. Executable Finite-State Synthesis (Stabilization in `≤ 2 ^ |X|` Steps) -/

/-- The finite powerset of all finite belief sets over a finite state space `X`. -/
def allBeliefs (X : Type u) [Fintype X] : Finset (Finset X) :=
  (Finset.univ : Finset X).powerset

theorem card_allBeliefs (X : Type u) [Fintype X] :
    (allBeliefs X).card = 2 ^ Fintype.card X := by
  unfold allBeliefs
  rw [Finset.card_powerset, Finset.card_univ]

/-- Computable belief update on finite state spaces. -/
def finBeliefNext {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq Obs]
    (G : POGame X Act Obs) [∀ x a x', Decidable (G.Step x a x')]
    (B : Finset X) (a : Act) (o : Obs) : Finset X :=
  Finset.univ.filter (fun x' => G.obs x' = o ∧ ∃ x ∈ B, G.Step x a x')

theorem coe_finBeliefNext {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq Obs]
    (G : POGame X Act Obs) [∀ x a x', Decidable (G.Step x a x')]
    (B : Finset X) (a : Act) (o : Obs) :
    (finBeliefNext G B a o : Set X) = beliefNext G (B : Set X) a o := by
  ext x'
  simp [finBeliefNext, beliefNext]

/-- Decidable anti-deadlock admissibility on finite belief sets. -/
abbrev FinAdmissibleAct {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B : Finset X) (a : Act) : Prop :=
  ∀ x ∈ B, ∃ x' : X, G.Step x a x'

theorem finAdmissibleAct_iff {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B : Finset X) (a : Act) :
    FinAdmissibleAct G B a ↔ AdmissibleAct G (B : Set X) a :=
  Iff.rfl

/-- Decidable one-step winning-action predicate relative to candidate finite belief set `W`. -/
abbrev FinGoodAct {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq Obs]
    (G : POGame X Act Obs) [∀ x a x', Decidable (G.Step x a x')]
    (W : Finset (Finset X)) (B : Finset X) (a : Act) : Prop :=
  FinAdmissibleAct G B a ∧
    ∀ o : Obs, finBeliefNext G B a o ≠ ∅ → finBeliefNext G B a o ∈ W

/-- Computable finite-state knowledge-game safety operator. -/
def finSafetyStep {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (W : Finset (Finset X)) : Finset (Finset X) :=
  (allBeliefs X).filter (fun B => (∀ x ∈ B, G.Guard x) ∧ ∃ a : Act, FinGoodAct G W B a)

theorem finSafetyStep_subset_allBeliefs {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (W : Finset (Finset X)) :
    finSafetyStep G W ⊆ allBeliefs X :=
  Finset.filter_subset _ _

theorem finSafetyStep_mono {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {W₁ W₂ : Finset (Finset X)} (hsub : W₁ ⊆ W₂) :
    finSafetyStep G W₁ ⊆ finSafetyStep G W₂ := by
  intro B hB
  simp only [finSafetyStep, Finset.mem_filter] at hB ⊢
  rcases hB with ⟨hmem, hguard, a, hadm, hnext⟩
  exact ⟨hmem, hguard, a, hadm, fun o hne => hsub (hnext o hne)⟩

/-- Iterated finite safety operator starting from all beliefs `allBeliefs X`. -/
def iterFinSafety {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    Nat → Finset (Finset X)
  | 0 => allBeliefs X
  | n + 1 => finSafetyStep G (iterFinSafety G n)

theorem iterFinSafety_antitone_step {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ∀ n : Nat, iterFinSafety G (n + 1) ⊆ iterFinSafety G n
  | 0 => finSafetyStep_subset_allBeliefs G (allBeliefs X)
  | n + 1 => finSafetyStep_mono G (iterFinSafety_antitone_step G n)

theorem iterFinSafety_stationary {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {j : Nat} (hfix : iterFinSafety G (j + 1) = iterFinSafety G j) :
    ∀ m : Nat, iterFinSafety G (j + m) = iterFinSafety G j
  | 0 => rfl
  | m + 1 => by
    change finSafetyStep G (iterFinSafety G (j + m)) = iterFinSafety G j
    rw [iterFinSafety_stationary G hfix m]
    exact hfix

theorem iterFinSafety_card_drop {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ∀ k : Nat, (∀ j < k, iterFinSafety G (j + 1) ≠ iterFinSafety G j) →
      (iterFinSafety G k).card + k ≤ (allBeliefs X).card
  | 0, _ => by simp [iterFinSafety]
  | k + 1, hne => by
    have hih : (iterFinSafety G k).card + k ≤ (allBeliefs X).card :=
      iterFinSafety_card_drop G k (fun j hj => hne j (Nat.lt_succ_of_lt hj))
    have hsub : iterFinSafety G (k + 1) ⊆ iterFinSafety G k :=
      iterFinSafety_antitone_step G k
    have hstrict : iterFinSafety G (k + 1) ⊂ iterFinSafety G k :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne k (Nat.lt_succ_self k)⟩
    have hlt : (iterFinSafety G (k + 1)).card < (iterFinSafety G k).card :=
      Finset.card_lt_card hstrict
    omega

/-- Computable finite winning belief set evaluated at the `2 ^ |X|` stabilization horizon. -/
def finWinningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    Finset (Finset X) :=
  iterFinSafety G (2 ^ Fintype.card X)

/-- **Finite Stabilization Theorem:** `iterFinSafety` stabilizes in at most `2 ^ Fintype.card X`
iterations. -/
theorem finSafetyStep_stabilizes {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    finSafetyStep G (finWinningBelief G) = finWinningBelief G := by
  unfold finWinningBelief
  set N := 2 ^ Fintype.card X
  have hN : (allBeliefs X).card = N := card_allBeliefs X
  by_cases h : ∃ j < N, iterFinSafety G (j + 1) = iterFinSafety G j
  · obtain ⟨j, hj, hfix⟩ := h
    have h1 : iterFinSafety G (j + (N - j)) = iterFinSafety G j :=
      iterFinSafety_stationary G hfix (N - j)
    have h2 : iterFinSafety G (j + (N + 1 - j)) = iterFinSafety G j :=
      iterFinSafety_stationary G hfix (N + 1 - j)
    have heq1 : j + (N - j) = N := Nat.add_sub_cancel' (Nat.le_of_lt hj)
    have heq2 : j + (N + 1 - j) = N + 1 := Nat.add_sub_cancel' (Nat.le_succ_of_le (Nat.le_of_lt hj))
    rw [heq1] at h1
    rw [heq2] at h2
    change iterFinSafety G (N + 1) = iterFinSafety G N
    exact h2.trans h1.symm
  · have hne : ∀ j < N, iterFinSafety G (j + 1) ≠ iterFinSafety G j :=
      fun j hj hfix => h ⟨j, hj, hfix⟩
    have hdrop : (iterFinSafety G N).card + N ≤ (allBeliefs X).card :=
      iterFinSafety_card_drop G N hne
    rw [hN] at hdrop
    have hcard0 : (iterFinSafety G N).card = 0 := by omega
    have hempty : iterFinSafety G N = ∅ := Finset.card_eq_zero.mp hcard0
    have hsub : iterFinSafety G (N + 1) ⊆ iterFinSafety G N :=
      iterFinSafety_antitone_step G N
    rw [hempty] at hsub
    change iterFinSafety G (N + 1) = iterFinSafety G N
    rw [hempty]
    exact Finset.subset_empty.mp hsub

theorem mem_iterFinSafety_of_winningBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')] :
    ∀ (n : Nat) (B : Finset X), (B : Set X) ∈ WinningBelief G → B ∈ iterFinSafety G n
  | 0, B, _ => by
    simp [iterFinSafety, allBeliefs]
  | n + 1, B, hB => by
    have hB' : (B : Set X) ∈ safetyOp G (WinningBelief G) := by
      rwa [← winningBelief_unfold]
    obtain ⟨hguard, a, hadm, hnext⟩ := hB'
    simp only [iterFinSafety, finSafetyStep, Finset.mem_filter]
    refine ⟨by simp [allBeliefs], fun x hx => hguard x hx, a, hadm, fun o hne => ?_⟩
    have hneSet : (beliefNext G (B : Set X) a o).Nonempty := by
      rw [← coe_finBeliefNext G B a o]
      exact Finset.nonempty_iff_ne_empty.mpr hne
    have hwinNext : (finBeliefNext G B a o : Set X) ∈ WinningBelief G := by
      rw [coe_finBeliefNext]
      exact hnext o hneSet
    exact mem_iterFinSafety_of_winningBelief G n (finBeliefNext G B a o) hwinNext

/-- **Exact Correspondence between Finite Fixed Point and Knaster–Tarski `WinningBelief`:** -/
theorem mem_finWinningBelief_iff {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (B : Finset X) :
    B ∈ finWinningBelief G ↔ (B : Set X) ∈ WinningBelief G := by
  constructor
  · intro hB
    let W : Set (Set X) := { S | ∃ U ∈ finWinningBelief G, S = (U : Set X) }
    have hpost : W ⊆ safetyOp G W := by
      rintro S ⟨U, hU, rfl⟩
      rw [← finSafetyStep_stabilizes G] at hU
      simp only [finSafetyStep, Finset.mem_filter] at hU
      rcases hU with ⟨_, hguard, a, hadm, hnext⟩
      refine ⟨fun x hx => hguard x hx, a, hadm, fun o hne => ?_⟩
      have hneFin : finBeliefNext G U a o ≠ ∅ := by
        rw [← coe_finBeliefNext G U a o] at hne
        exact Finset.nonempty_iff_ne_empty.mp hne
      exact ⟨finBeliefNext G U a o, hnext o hneFin, (coe_finBeliefNext G U a o).symm⟩
    exact postfixed_subset_winningBelief hpost ⟨B, hB, rfl⟩
  · intro hB
    exact mem_iterFinSafety_of_winningBelief G (2 ^ Fintype.card X) B hB

/-- Computable action selector searching an explicit action enumeration `acts : List Act`. -/
def execChooseAct {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (B : Finset X) : Act :=
  (acts.find? (fun a => decide (FinGoodAct G (finWinningBelief G) B a))).getD fallback

theorem execChooseAct_spec {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {acts : List Act} (hacts : ∀ a : Act, a ∈ acts) (fallback : Act)
    {B : Finset X} (hB : B ∈ finWinningBelief G) :
    FinGoodAct G (finWinningBelief G) B (execChooseAct G acts fallback B) := by
  have hB' : B ∈ finSafetyStep G (finWinningBelief G) := by
    rwa [finSafetyStep_stabilizes G]
  simp only [finSafetyStep, Finset.mem_filter] at hB'
  obtain ⟨_, _, a₀, hgood₀⟩ := hB'
  unfold execChooseAct
  cases hfind : acts.find? (fun a => decide (FinGoodAct G (finWinningBelief G) B a)) with
  | none =>
    have hfalse := (List.find?_eq_none.mp hfind) a₀ (hacts a₀)
    exact absurd (decide_eq_true hgood₀) hfalse
  | some a =>
    have hdec := List.find?_some (p := fun x => decide (FinGoodAct G (finWinningBelief G) B x)) hfind
    simpa only [Option.getD_some] using of_decide_eq_true hdec

/-- Computable finite belief tracker along an observation history. -/
def execTrackBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) : Finset X → List Obs → Finset X
  | B, [] => B
  | B, o :: rest =>
      execTrackBelief G acts fallback
        (finBeliefNext G B (execChooseAct G acts fallback B) o) rest

theorem execTrackBelief_append {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (xs ys : List Obs) :
    ∀ B : Finset X,
      execTrackBelief G acts fallback B (xs ++ ys) =
        execTrackBelief G acts fallback (execTrackBelief G acts fallback B xs) ys := by
  induction xs with
  | nil =>
    intro B
    rfl
  | cons o xs ih =>
    intro B
    simp only [List.cons_append, execTrackBelief]
    exact ih (finBeliefNext G B (execChooseAct G acts fallback B) o)

/-- Computable finite-state observation-history policy (zero `Classical.choice`). -/
def execSynthPolicy {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (B₀ : Finset X) : ObsPolicy Obs Act :=
  fun hist => execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)

theorem coe_execTrackBelief {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (acts : List Act) (fallback : Act) (B₀ : Finset X) (hist : List Obs) :
    (execTrackBelief G acts fallback B₀ hist : Set X) =
      beliefAlong G (B₀ : Set X) (execSynthPolicy G acts fallback B₀) hist := by
  induction hist using List.reverseRecOn with
  | nil =>
    rfl
  | append_singleton hist o ih =>
    rw [execTrackBelief_append, beliefAlong_snoc, ← ih]
    simpa [execTrackBelief, execSynthPolicy] using
      coe_finBeliefNext G (execTrackBelief G acts fallback B₀ hist)
        (execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)) o

theorem execTrackBelief_mem_finWinning_of_nonempty {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {acts : List Act} (hacts : ∀ a : Act, a ∈ acts) (fallback : Act)
    {B₀ : Finset X} (hB₀ : B₀ ∈ finWinningBelief G) :
    ∀ hist : List Obs, (execTrackBelief G acts fallback B₀ hist).Nonempty →
      execTrackBelief G acts fallback B₀ hist ∈ finWinningBelief G := by
  intro hist
  induction hist using List.reverseRecOn with
  | nil =>
    intro _
    exact hB₀
  | append_singleton hist o ih =>
    intro hne
    rw [execTrackBelief_append] at hne ⊢
    change (finBeliefNext G (execTrackBelief G acts fallback B₀ hist)
      (execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)) o).Nonempty at hne
    have hprevNe : (execTrackBelief G acts fallback B₀ hist).Nonempty := by
      have hneSet : (beliefNext G (execTrackBelief G acts fallback B₀ hist : Set X)
          (execChooseAct G acts fallback (execTrackBelief G acts fallback B₀ hist)) o).Nonempty := by
        rw [← coe_finBeliefNext]
        exact hne
      exact belief_nonempty_of_beliefNext_nonempty hneSet
    have hprevWin : execTrackBelief G acts fallback B₀ hist ∈ finWinningBelief G := ih hprevNe
    exact (execChooseAct_spec G hacts fallback hprevWin).2 o
      (Finset.nonempty_iff_ne_empty.mp hne)

/-- **Flagship Theorem 2 (Executable Finite-State Synthesis):**
On any finite decidable partial-observation game with action enumeration `acts`,
`finWinningBelief G` stabilizes in `≤ 2 ^ Fintype.card X` steps, decides existence of a
safe observation-history policy, and extracts a computable safe policy `execSynthPolicy`. -/
theorem finite_exec_synthesis {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    {acts : List Act} (hacts : ∀ a : Act, a ∈ acts) (fallback : Act)
    (B₀ : Finset X) :
    (B₀ : Set X) ∈ WinningBelief G →
      B₀ ∈ finWinningBelief G ∧
        SafeFrom G (B₀ : Set X) (execSynthPolicy G acts fallback B₀) := by
  intro hwin
  have hB₀ : B₀ ∈ finWinningBelief G := (mem_finWinningBelief_iff G B₀).mpr hwin
  refine ⟨hB₀, ?_⟩
  intro hist x hrun
  have hx : x ∈ execTrackBelief G acts fallback B₀ hist := by
    have hxSet : x ∈ (execTrackBelief G acts fallback B₀ hist : Set X) := by
      rw [coe_execTrackBelief]
      exact (mem_beliefAlong_iff_obsRun G (B₀ : Set X)
        (execSynthPolicy G acts fallback B₀) hist x).mpr hrun
    exact hxSet
  have hcur : execTrackBelief G acts fallback B₀ hist ∈ finWinningBelief G :=
    execTrackBelief_mem_finWinning_of_nonempty G hacts fallback hB₀ hist ⟨x, hx⟩
  have hcur' : execTrackBelief G acts fallback B₀ hist ∈ finSafetyStep G (finWinningBelief G) := by
    rwa [finSafetyStep_stabilizes G]
  simp only [finSafetyStep, Finset.mem_filter] at hcur'
  refine ⟨hcur'.2.1 x hx, ?_⟩
  exact (execChooseAct_spec G hacts fallback hcur).1 x hx

/-- Decidable finite-state equivalence for existence of a safe observation-history policy. -/
theorem finWinningBelief_iff_exists_safe_obs_policy {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X] [Fintype Act] [Fintype Obs] [DecidableEq Obs]
    (G : POGame X Act Obs) [DecidablePred G.Guard] [∀ x a x', Decidable (G.Step x a x')]
    (B₀ : Finset X) :
    B₀ ∈ finWinningBelief G ↔ ∃ π : ObsPolicy Obs Act, SafeFrom G (B₀ : Set X) π :=
  (mem_finWinningBelief_iff G B₀).trans
    (winningBelief_iff_exists_safe_obs_policy G (B₀ : Set X))

/-! ## 4. Sharp Physical Probe Resolution–Reserve Separation Witness -/

/-- Two persistent safe modes requiring opposite actions plus an absorbing unsafe sink. -/
inductive TwoModeState where
  | m0
  | m1
  | sink

/-- Opposite stabilizing actions for `m0` and `m1`. -/
inductive TwoModeAct where
  | act0
  | act1

/-- Deterministic mode-matched transitions; action mismatch enters the unsafe sink. -/
def twoModeStep : TwoModeState → TwoModeAct → TwoModeState → Prop
  | .m0, .act0, s' => s' = .m0
  | .m1, .act1, s' => s' = .m1
  | .m0, .act1, s' => s' = .sink
  | .m1, .act0, s' => s' = .sink
  | .sink, _, s' => s' = .sink

/-- Guard holds on the two persistent modes and fails at the sink. -/
def twoModeGuard : TwoModeState → Prop
  | .sink => False
  | _ => True

/-- Full-state observation game on the 2-mode plant. -/
def fullTwoModeGame : POGame TwoModeState TwoModeAct TwoModeState where
  Step := twoModeStep
  obs := id
  Guard := twoModeGuard

/-- Coarse-observation game merging `m0` and `m1` into the same alive observation `true`. -/
def coarseTwoModeGame : POGame TwoModeState TwoModeAct Bool where
  Step := twoModeStep
  obs := fun s => match s with | .sink => false | _ => true
  Guard := twoModeGuard

/-- Under full observability, both mode singletons (the initial observation fibres of
`{m0, m1}`) belong to `WinningBelief`. -/
theorem fullTwoMode_winning_modes :
    ({TwoModeState.m0} : Set TwoModeState) ∈ WinningBelief fullTwoModeGame ∧
      ({TwoModeState.m1} : Set TwoModeState) ∈ WinningBelief fullTwoModeGame := by
  constructor
  · let W0 : Set (Set TwoModeState) := { {TwoModeState.m0} }
    have hpost : W0 ⊆ safetyOp fullTwoModeGame W0 := by
      rintro B rfl
      refine ⟨?_, .act0, ?_, ?_⟩
      · intro x hx
        rcases hx with rfl
        trivial
      · intro x hx
        rcases hx with rfl
        exact ⟨.m0, rfl⟩
      · intro o hne
        obtain ⟨x', ho, x, hx, hstep⟩ := hne
        rcases hx with rfl
        rcases hstep with rfl
        ext y
        simp only [beliefNext, fullTwoModeGame, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, z, rfl, rfl⟩
          rfl
        · rintro rfl
          exact ⟨ho, .m0, rfl, rfl⟩
    exact postfixed_subset_winningBelief hpost rfl
  · let W1 : Set (Set TwoModeState) := { {TwoModeState.m1} }
    have hpost : W1 ⊆ safetyOp fullTwoModeGame W1 := by
      rintro B rfl
      refine ⟨?_, .act1, ?_, ?_⟩
      · intro x hx
        rcases hx with rfl
        trivial
      · intro x hx
        rcases hx with rfl
        exact ⟨.m1, rfl⟩
      · intro o hne
        obtain ⟨x', ho, x, hx, hstep⟩ := hne
        rcases hx with rfl
        rcases hstep with rfl
        ext y
        simp only [beliefNext, fullTwoModeGame, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, z, rfl, rfl⟩
          rfl
        · rintro rfl
          exact ⟨ho, .m1, rfl, rfl⟩
    exact postfixed_subset_winningBelief hpost rfl

/-- Under coarse observation merging `m0` and `m1`, the initial observation fibre
`{m0, m1}` does NOT belong to `WinningBelief` (even though `∅` trivially does). -/
theorem coarseTwoMode_ambiguous_not_winning :
    ({TwoModeState.m0, TwoModeState.m1} : Set TwoModeState) ∉ WinningBelief coarseTwoModeGame := by
  intro hwin
  rw [winningBelief_unfold] at hwin
  obtain ⟨_, a, _, hnext⟩ := hwin
  cases a with
  | act0 =>
    have hmem : TwoModeState.sink ∈
        beliefNext coarseTwoModeGame {TwoModeState.m0, TwoModeState.m1} .act0 false :=
      ⟨rfl, .m1, Or.inr rfl, rfl⟩
    have hwinSink : beliefNext coarseTwoModeGame {TwoModeState.m0, TwoModeState.m1} .act0 false ∈
        WinningBelief coarseTwoModeGame := hnext false ⟨.sink, hmem⟩
    exact winningBelief_guard hwinSink .sink hmem
  | act1 =>
    have hmem : TwoModeState.sink ∈
        beliefNext coarseTwoModeGame {TwoModeState.m0, TwoModeState.m1} .act1 false :=
      ⟨rfl, .m0, Or.inl rfl, rfl⟩
    have hwinSink : beliefNext coarseTwoModeGame {TwoModeState.m0, TwoModeState.m1} .act1 false ∈
        WinningBelief coarseTwoModeGame := hnext false ⟨.sink, hmem⟩
    exact winningBelief_guard hwinSink .sink hmem

/-- Consequently, no pure observation-history policy is safe from `{m0, m1}` under coarse
observation. -/
theorem coarseTwoMode_no_safe_policy :
    ¬ ∃ π : ObsPolicy Bool TwoModeAct,
      SafeFrom coarseTwoModeGame ({TwoModeState.m0, TwoModeState.m1} : Set TwoModeState) π := by
  rw [← winningBelief_iff_exists_safe_obs_policy]
  exact coarseTwoMode_ambiguous_not_winning

/-- Physical state of the two-mode plant augmented with a mode-revealing probe and reserve. -/
structure ProbeState where
  mode : Bool
  revealed : Bool
  alive : Bool
  res : Nat

/-- Actions for the probe-augmented plant: mode-stabilizing actions or a physical probe. -/
inductive ProbeAct where
  | act0
  | act1
  | actProbe

/-- Observations emitted by the probe-augmented plant. -/
inductive ProbeObs where
  | hidden
  | seenMode0
  | seenMode1
  | failed

/-- Coarse before probing (`hidden` for both modes), mode-revealing after probing. -/
def probeObs (s : ProbeState) : ProbeObs :=
  if !s.alive then .failed
  else if !s.revealed then .hidden
  else if !s.mode then .seenMode0
  else .seenMode1

/-- Safety guard: alive and reserve at or above `floor`. -/
def probeGuard (floor : Nat) (s : ProbeState) : Prop :=
  s.alive = true ∧ floor ≤ s.res

/-- Transition relation with explicit pre-subtraction reserve headroom check
`floor + probeDraw ≤ s.res` on `actProbe`, preventing `Nat` subtraction truncation. -/
def probeStep (floor probeDraw : Nat) (s : ProbeState) (a : ProbeAct) (s' : ProbeState) : Prop :=
  if s.alive = false then
    s' = s
  else
    match a with
    | .act0 =>
        if s.mode = false then s' = s
        else s' = { s with alive := false }
    | .act1 =>
        if s.mode = true then s' = s
        else s' = { s with alive := false }
    | .actProbe =>
        if floor + probeDraw ≤ s.res then
          s' = { s with revealed := true, res := s.res - probeDraw }
        else
          s' = { s with alive := false, res := s.res - probeDraw }

/-- The probe-augmented partial-observation game. -/
def probeGame (floor probeDraw : Nat) : POGame ProbeState ProbeAct ProbeObs where
  Step := probeStep floor probeDraw
  obs := probeObs
  Guard := probeGuard floor

/-- Initial ambiguous belief at reserve `res`: both modes alive and unrevealed. -/
def probeInitBelief (res : Nat) : Set ProbeState :=
  { ⟨false, false, true, res⟩, ⟨true, false, true, res⟩ }

/-- **Flagship Theorem 3 (Sharp Physical Probe Resolution–Reserve Separation):**
The initial ambiguous two-mode belief at reserve `res` is winning in `probeGame floor probeDraw`
if and only if `floor + probeDraw ≤ res` (strictly ruling out `Nat` subtraction truncation
even when `floor = 0`). -/
theorem probe_resolution_reserve_iff (floor probeDraw res : Nat) :
    probeInitBelief res ∈ WinningBelief (probeGame floor probeDraw) ↔
      floor + probeDraw ≤ res := by
  constructor
  · intro hwin
    rw [winningBelief_unfold] at hwin
    obtain ⟨_, a, _, hnext⟩ := hwin
    cases a with
    | act0 =>
      let sFail : ProbeState := ⟨true, false, false, res⟩
      have hmem : sFail ∈ beliefNext (probeGame floor probeDraw) (probeInitBelief res) .act0 .failed := by
        refine ⟨rfl, ⟨true, false, true, res⟩, Or.inr rfl, ?_⟩
        simp [probeGame, probeStep, sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
    | act1 =>
      let sFail : ProbeState := ⟨false, false, false, res⟩
      have hmem : sFail ∈ beliefNext (probeGame floor probeDraw) (probeInitBelief res) .act1 .failed := by
        refine ⟨rfl, ⟨false, false, true, res⟩, Or.inl rfl, ?_⟩
        simp [probeGame, probeStep, sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
    | actProbe =>
      by_contra hlt
      let sFail : ProbeState := ⟨false, false, false, res - probeDraw⟩
      have hmem : sFail ∈
          beliefNext (probeGame floor probeDraw) (probeInitBelief res) .actProbe .failed := by
        refine ⟨rfl, ⟨false, false, true, res⟩, Or.inl rfl, ?_⟩
        simp [probeGame, probeStep, hlt, sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
  · intro hres
    let s0 : ProbeState := ⟨false, false, true, res⟩
    let s1 : ProbeState := ⟨true, false, true, res⟩
    let r0 : ProbeState := ⟨false, true, true, res - probeDraw⟩
    let r1 : ProbeState := ⟨true, true, true, res - probeDraw⟩
    let Binit : Set ProbeState := probeInitBelief res
    let B0 : Set ProbeState := { r0 }
    let B1 : Set ProbeState := { r1 }
    let W : Set (Set ProbeState) := { Binit, B0, B1 }
    have hfloorRes : floor ≤ res := by omega
    have hfloorSub : floor ≤ res - probeDraw := by omega
    have hpost : W ⊆ safetyOp (probeGame floor probeDraw) W := by
      intro B hB
      rcases hB with rfl | rfl | rfl
      · refine ⟨?_, .actProbe, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨rfl, hfloorRes⟩
          · exact ⟨rfl, hfloorRes⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨r0, by simp [probeGame, probeStep, hres, r0]⟩
          · exact ⟨r1, by simp [probeGame, probeStep, hres, r1]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, hstep⟩ := hne
          rcases hx with rfl | rfl
          · have hx' : x' = r0 := by
              simpa [probeGame, probeStep, hres, r0] using hstep
            subst hx'
            have ho' : o = .seenMode0 := by
              simpa [probeGame, probeObs, r0] using ho.symm
            subst ho'
            refine Or.inr (Or.inl ?_)
            ext y
            constructor
            · rintro ⟨hyo, z, hz, hzstep⟩
              rcases hz with rfl | rfl
              · simpa [probeGame, probeStep, hres, r0] using hzstep
              · have hyr1 : y = r1 := by
                  simpa [probeGame, probeStep, hres, r1] using hzstep
                subst hyr1
                simp [probeGame, probeObs, r1] at hyo
            · rintro rfl
              exact ⟨rfl, s0, Or.inl rfl, by simp [probeGame, probeStep, hres, s0, r0]⟩
          · have hx' : x' = r1 := by
              simpa [probeGame, probeStep, hres, r1] using hstep
            subst hx'
            have ho' : o = .seenMode1 := by
              simpa [probeGame, probeObs, r1] using ho.symm
            subst ho'
            refine Or.inr (Or.inr ?_)
            ext y
            constructor
            · rintro ⟨hyo, z, hz, hzstep⟩
              rcases hz with rfl | rfl
              · have hyr0 : y = r0 := by
                  simpa [probeGame, probeStep, hres, r0] using hzstep
                subst hyr0
                simp [probeGame, probeObs, r0] at hyo
              · simpa [probeGame, probeStep, hres, r1] using hzstep
            · rintro rfl
              exact ⟨rfl, s1, Or.inr rfl, by simp [probeGame, probeStep, hres, s1, r1]⟩
      · refine ⟨?_, .act0, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl
          exact ⟨rfl, hfloorSub⟩
        · intro x hx
          rcases hx with rfl
          exact ⟨r0, by simp [probeGame, probeStep, r0]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, hstep⟩ := hne
          rcases hx with rfl
          have hx' : x' = r0 := by
            simpa [probeGame, probeStep, r0] using hstep
          subst hx'
          refine Or.inr (Or.inl ?_)
          ext y
          constructor
          · rintro ⟨_, z, rfl, hzstep⟩
            simpa [probeGame, probeStep, r0] using hzstep
          · rintro rfl
            exact ⟨ho, r0, rfl, by simp [probeGame, probeStep, r0]⟩
      · refine ⟨?_, .act1, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl
          exact ⟨rfl, hfloorSub⟩
        · intro x hx
          rcases hx with rfl
          exact ⟨r1, by simp [probeGame, probeStep, r1]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, hstep⟩ := hne
          rcases hx with rfl
          have hx' : x' = r1 := by
            simpa [probeGame, probeStep, r1] using hstep
          subst hx'
          refine Or.inr (Or.inr ?_)
          ext y
          constructor
          · rintro ⟨_, z, rfl, hzstep⟩
            simpa [probeGame, probeStep, r1] using hzstep
          · rintro rfl
            exact ⟨ho, r1, rfl, by simp [probeGame, probeStep, r1]⟩
    exact postfixed_subset_winningBelief hpost (Or.inl rfl)

/-- Policy-level corollary of `probe_resolution_reserve_iff`. -/
theorem probe_exists_safe_policy_iff (floor probeDraw res : Nat) :
    (∃ π : ObsPolicy ProbeObs ProbeAct,
      SafeFrom (probeGame floor probeDraw) (probeInitBelief res) π) ↔
        floor + probeDraw ≤ res :=
  (winningBelief_iff_exists_safe_obs_policy (probeGame floor probeDraw) (probeInitBelief res)).symm.trans
    (probe_resolution_reserve_iff floor probeDraw res)

/-- Concrete strict separation witness:
1. At `floor = 3, probeDraw = 2, res = 4`, every state in `probeInitBelief 4` satisfies `Guard`,
   yet `probeInitBelief 4 ∉ WinningBelief (probeGame 3 2)`.
2. At `res = 5`, `probeInitBelief 5 ∈ WinningBelief (probeGame 3 2)`.
3. At `floor = 0, probeDraw = 2, res = 1`, `probeInitBelief 1 ∉ WinningBelief (probeGame 0 2)`,
   confirming zero `Nat`-subtraction truncation loophole. -/
theorem probe_headroom_strict_separation :
    (∀ x ∈ probeInitBelief 4, probeGuard 3 x) ∧
    probeInitBelief 4 ∉ WinningBelief (probeGame 3 2) ∧
    probeInitBelief 5 ∈ WinningBelief (probeGame 3 2) ∧
    probeInitBelief 1 ∉ WinningBelief (probeGame 0 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl <;> exact ⟨rfl, by decide⟩
  · exact fun h => by
      have hle := (probe_resolution_reserve_iff 3 2 4).mp h
      omega
  · exact (probe_resolution_reserve_iff 3 2 5).mpr (by omega)
  · exact fun h => by
      have hle := (probe_resolution_reserve_iff 0 2 1).mp h
      omega

/-! ## 5. Compositional Two-Controller Partial-Observation Feedback Wiring -/

/-- Assume-guarantee coupled wiring between two partial-observation games `G₁` and `G₂`:
joint transitions project soundly into both local transition relations and remain jointly
nonblocking whenever both local actions are enabled. -/
structure CoupledWiring
    {X₁ : Type u₁} {Act₁ : Type v₁} {Obs₁ : Type w₁}
    {X₂ : Type u₂} {Act₂ : Type v₂} {Obs₂ : Type w₂}
    (G₁ : POGame X₁ Act₁ Obs₁) (G₂ : POGame X₂ Act₂ Obs₂) where
  CoupledStep : (X₁ × X₂) → (Act₁ × Act₂) → (X₁ × X₂) → Prop
  proj₁ : ∀ x₁ x₂ a₁ a₂ x₁' x₂',
    CoupledStep (x₁, x₂) (a₁, a₂) (x₁', x₂') → G₁.Step x₁ a₁ x₁'
  proj₂ : ∀ x₁ x₂ a₁ a₂ x₁' x₂',
    CoupledStep (x₁, x₂) (a₁, a₂) (x₁', x₂') → G₂.Step x₂ a₂ x₂'
  jointNonblocking : ∀ x₁ x₂ a₁ a₂,
    (∃ x₁', G₁.Step x₁ a₁ x₁') → (∃ x₂', G₂.Step x₂ a₂ x₂') →
      ∃ x₁' x₂', CoupledStep (x₁, x₂) (a₁, a₂) (x₁', x₂')

/-- The joint partial-observation game induced by a `CoupledWiring`. -/
def coupledPOGame
    {X₁ : Type u₁} {Act₁ : Type v₁} {Obs₁ : Type w₁}
    {X₂ : Type u₂} {Act₂ : Type v₂} {Obs₂ : Type w₂}
    {G₁ : POGame X₁ Act₁ Obs₁} {G₂ : POGame X₂ Act₂ Obs₂}
    (W : CoupledWiring G₁ G₂) :
    POGame (X₁ × X₂) (Act₁ × Act₂) (Obs₁ × Obs₂) where
  Step := W.CoupledStep
  obs := fun p => (G₁.obs p.1, G₂.obs p.2)
  Guard := fun p => G₁.Guard p.1 ∧ G₂.Guard p.2

/-- Local winning beliefs compose into the coupled game's winning belief region, even under
non-product cross-coupled feedback transitions. -/
theorem coupled_winningBelief_prod
    {X₁ : Type u₁} {Act₁ : Type v₁} {Obs₁ : Type w₁}
    {X₂ : Type u₂} {Act₂ : Type v₂} {Obs₂ : Type w₂}
    {G₁ : POGame X₁ Act₁ Obs₁} {G₂ : POGame X₂ Act₂ Obs₂}
    (W : CoupledWiring G₁ G₂)
    {B₁ : Set X₁} {B₂ : Set X₂}
    (hB₁ : B₁ ∈ WinningBelief G₁) (hB₂ : B₂ ∈ WinningBelief G₂) :
    B₁ ×ˢ B₂ ∈ WinningBelief (coupledPOGame W) := by
  let Wprod : Set (Set (X₁ × X₂)) :=
    { B | ∃ U₁ ∈ WinningBelief G₁, ∃ U₂ ∈ WinningBelief G₂, B ⊆ U₁ ×ˢ U₂ }
  have hpost : Wprod ⊆ safetyOp (coupledPOGame W) Wprod := by
    rintro B ⟨U₁, hU₁, U₂, hU₂, hsub⟩
    have hU₁' : U₁ ∈ safetyOp G₁ (WinningBelief G₁) := by
      rwa [← winningBelief_unfold]
    have hU₂' : U₂ ∈ safetyOp G₂ (WinningBelief G₂) := by
      rwa [← winningBelief_unfold]
    obtain ⟨hguard₁, a₁, hadm₁, hnext₁⟩ := hU₁'
    obtain ⟨hguard₂, a₂, hadm₂, hnext₂⟩ := hU₂'
    refine ⟨fun p hp => ⟨hguard₁ p.1 (hsub hp).1, hguard₂ p.2 (hsub hp).2⟩,
      (a₁, a₂), ?_, ?_⟩
    · intro p hp
      obtain ⟨hp₁, hp₂⟩ := hsub hp
      obtain ⟨x₁', x₂', hstep⟩ := W.jointNonblocking p.1 p.2 a₁ a₂ (hadm₁ p.1 hp₁) (hadm₂ p.2 hp₂)
      exact ⟨(x₁', x₂'), hstep⟩
    · rintro ⟨o₁, o₂⟩ hne
      obtain ⟨⟨x₁', x₂'⟩, ho, ⟨x₁, x₂⟩, hmem, hstep⟩ := hne
      obtain ⟨hx₁, hx₂⟩ := hsub hmem
      have ho₁ : G₁.obs x₁' = o₁ := congrArg Prod.fst ho
      have ho₂ : G₂.obs x₂' = o₂ := congrArg Prod.snd ho
      have hne₁ : (beliefNext G₁ U₁ a₁ o₁).Nonempty :=
        ⟨x₁', ho₁, x₁, hx₁, W.proj₁ x₁ x₂ a₁ a₂ x₁' x₂' hstep⟩
      have hne₂ : (beliefNext G₂ U₂ a₂ o₂).Nonempty :=
        ⟨x₂', ho₂, x₂, hx₂, W.proj₂ x₁ x₂ a₁ a₂ x₁' x₂' hstep⟩
      refine ⟨beliefNext G₁ U₁ a₁ o₁, hnext₁ o₁ hne₁,
        beliefNext G₂ U₂ a₂ o₂, hnext₂ o₂ hne₂, ?_⟩
      rintro ⟨y₁', y₂'⟩ ⟨hyo, ⟨y₁, y₂⟩, hymem, hystep⟩
      obtain ⟨hy₁, hy₂⟩ := hsub hymem
      exact ⟨⟨congrArg Prod.fst hyo, y₁, hy₁, W.proj₁ y₁ y₂ a₁ a₂ y₁' y₂' hystep⟩,
        ⟨congrArg Prod.snd hyo, y₂, hy₂, W.proj₂ y₁ y₂ a₁ a₂ y₁' y₂' hystep⟩⟩
  exact postfixed_subset_winningBelief hpost ⟨B₁, hB₁, B₂, hB₂, Set.Subset.rfl⟩

/-- Decentralized closed-loop `Generative.Process` for two coupled controllers driven solely
by their own local observation histories `List Obs₁` and `List Obs₂` (zero centralized oracle). -/
def coupledClosedLoopProcess
    {X₁ : Type u₁} {Act₁ : Type v₁} {Obs₁ : Type w₁}
    {X₂ : Type u₂} {Act₂ : Type v₂} {Obs₂ : Type w₂}
    {G₁ : POGame X₁ Act₁ Obs₁} {G₂ : POGame X₂ Act₂ Obs₂}
    (W : CoupledWiring G₁ G₂)
    (π₁ : ObsPolicy Obs₁ Act₁) (π₂ : ObsPolicy Obs₂ Act₂) :
    Generative.Process ((List Obs₁ × List Obs₂) × (X₁ × X₂)) Unit where
  step s _ s' :=
    W.CoupledStep s.2 (π₁ s.1.1, π₂ s.1.2) s'.2 ∧
    s'.1.1 = s.1.1 ++ [G₁.obs s'.2.1] ∧
    s'.1.2 = s.1.2 ++ [G₂.obs s'.2.2]

/-- **Flagship Theorem 4 (Compositional Multi-Controller Partial-Observation Feedback Wiring):**
Given local winning beliefs `B₁ ∈ WinningBelief G₁` and `B₂ ∈ WinningBelief G₂` wired through
a nonblocking assume-guarantee coupling `W : CoupledWiring G₁ G₂` with local reserve floors
`floor₁ ≤ res₁` and `floor₂ ≤ res₂`, there exist purely local observation-history policies
`π₁ : List Obs₁ → Act₁` and `π₂ : List Obs₂ → Act₂` (zero centralized state or cross-history
oracle!) that form a nonblocking joint `Becoming.Viability.Kernel` maintaining the combined
local reserve floor `floor₁ + floor₂ ≤ res₁ + res₂` and admitting infinite guarded
`Becoming.Run` executions. -/
theorem coupled_partial_obs_nonblocking_viability
    {X₁ : Type u₁} {Act₁ : Type v₁} {Obs₁ : Type w₁}
    {X₂ : Type u₂} {Act₂ : Type v₂} {Obs₂ : Type w₂}
    {G₁ : POGame X₁ Act₁ Obs₁} {G₂ : POGame X₂ Act₂ Obs₂}
    (W : CoupledWiring G₁ G₂)
    {B₁ : Set X₁} {B₂ : Set X₂}
    (hB₁ : B₁ ∈ WinningBelief G₁) (hB₂ : B₂ ∈ WinningBelief G₂)
    (res₁ : X₁ → Nat) (res₂ : X₂ → Nat) (floor₁ floor₂ : Nat)
    (hres₁ : ∀ x₁, G₁.Guard x₁ → floor₁ ≤ res₁ x₁)
    (hres₂ : ∀ x₂, G₂.Guard x₂ → floor₂ ≤ res₂ x₂) :
    ∃ (π₁ : ObsPolicy Obs₁ Act₁) (π₂ : ObsPolicy Obs₂ Act₂),
      let P := coupledClosedLoopProcess W π₁ π₂
      let JointGuard : ((List Obs₁ × List Obs₂) × (X₁ × X₂)) → Prop :=
        fun s => G₁.Guard s.2.1 ∧ G₂.Guard s.2.2 ∧
          floor₁ + floor₂ ≤ res₁ s.2.1 + res₂ s.2.2
      (∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂,
        Becoming.Viability.Kernel P JointGuard (([], []), (x₁, x₂))) ∧
      (∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂, ∀ s,
        Becoming.Reach P (([], []), (x₁, x₂)) s →
          JointGuard s ∧ ∃ s', P.step s () s') ∧
      (∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂,
        ∃ r : Becoming.Run P,
          r.state 0 = (([], []), (x₁, x₂)) ∧ ∀ n, JointGuard (r.state n)) := by
  obtain ⟨π₁, hsafe₁⟩ := (winningBelief_iff_exists_safe_obs_policy G₁ B₁).mp hB₁
  obtain ⟨π₂, hsafe₂⟩ := (winningBelief_iff_exists_safe_obs_policy G₂ B₂).mp hB₂
  refine ⟨π₁, π₂, ?_⟩
  dsimp only
  let P := coupledClosedLoopProcess W π₁ π₂
  let JointGuard : ((List Obs₁ × List Obs₂) × (X₁ × X₂)) → Prop :=
    fun s => G₁.Guard s.2.1 ∧ G₂.Guard s.2.2 ∧
      floor₁ + floor₂ ≤ res₁ s.2.1 + res₂ s.2.2
  let K : ((List Obs₁ × List Obs₂) × (X₁ × X₂)) → Prop :=
    fun s => ObsRun G₁ B₁ π₁ s.1.1 s.2.1 ∧ ObsRun G₂ B₂ π₂ s.1.2 s.2.2
  have hwithin : ∀ s, K s → JointGuard s := by
    intro s ⟨hr₁, hr₂⟩
    have hg₁ : G₁.Guard s.2.1 := (hsafe₁ s.1.1 s.2.1 hr₁).1
    have hg₂ : G₂.Guard s.2.2 := (hsafe₂ s.1.2 s.2.2 hr₂).1
    exact ⟨hg₁, hg₂, Nat.add_le_add (hres₁ s.2.1 hg₁) (hres₂ s.2.2 hg₂)⟩
  have hclosed : Becoming.Invariant P K := by
    rintro ⟨⟨h₁, h₂⟩, ⟨x₁, x₂⟩⟩ _ ⟨⟨h₁', h₂'⟩, ⟨x₁', x₂'⟩⟩ ⟨hcstep, hh₁, hh₂⟩ ⟨hr₁, hr₂⟩
    dsimp only at hcstep hh₁ hh₂ hr₁ hr₂
    rw [hh₁, hh₂]
    exact ⟨ObsRun.step hr₁ (W.proj₁ x₁ x₂ (π₁ h₁) (π₂ h₂) x₁' x₂' hcstep),
      ObsRun.step hr₂ (W.proj₂ x₁ x₂ (π₁ h₁) (π₂ h₂) x₁' x₂' hcstep)⟩
  have hcert : Becoming.Viability.Certificate P JointGuard K := ⟨hwithin, hclosed⟩
  have hnonblock : ∀ s, K s → ∃ s', P.step s () s' := by
    rintro ⟨⟨h₁, h₂⟩, ⟨x₁, x₂⟩⟩ ⟨hr₁, hr₂⟩
    obtain ⟨_, hstep₁⟩ := hsafe₁ h₁ x₁ hr₁
    obtain ⟨_, hstep₂⟩ := hsafe₂ h₂ x₂ hr₂
    obtain ⟨x₁', x₂', hcstep⟩ := W.jointNonblocking x₁ x₂ (π₁ h₁) (π₂ h₂) hstep₁ hstep₂
    exact ⟨((h₁ ++ [G₁.obs x₁'], h₂ ++ [G₂.obs x₂']), (x₁', x₂')), hcstep, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂
    exact hcert.kernel ⟨ObsRun.init hx₁, ObsRun.init hx₂⟩
  · intro x₁ hx₁ x₂ hx₂ s hreach
    have hs : K s := hclosed.reach hreach ⟨ObsRun.init hx₁, ObsRun.init hx₂⟩
    exact ⟨hwithin s hs, hnonblock s hs⟩
  · intro x₁ hx₁ x₂ hx₂
    obtain ⟨r, hr0, hrK⟩ :=
      exists_run_of_nonblocking_invariant hclosed hnonblock
        (s₀ := (([], []), (x₁, x₂))) ⟨ObsRun.init hx₁, ObsRun.init hx₂⟩
    exact ⟨r, hr0, fun n => hwithin (r.state n) (hrK n)⟩

/-- Paired-storage compositional viability (compressed `Becoming.Viability.Kernel.mono`
corollary of `coupled_partial_obs_nonblocking_viability`): local storage bounds `V₁ ≤ R₁`
and `V₂ ≤ R₂` compose under the same local observation-history policies into paired storage
`V₁ + V₂ ≤ R₁ + R₂` throughout the joint `Becoming.Viability.Kernel`. -/
theorem coupled_paired_storage_viability
    {X₁ : Type u₁} {Act₁ : Type v₁} {Obs₁ : Type w₁}
    {X₂ : Type u₂} {Act₂ : Type v₂} {Obs₂ : Type w₂}
    {G₁ : POGame X₁ Act₁ Obs₁} {G₂ : POGame X₂ Act₂ Obs₂}
    (W : CoupledWiring G₁ G₂)
    {B₁ : Set X₁} {B₂ : Set X₂}
    (hB₁ : B₁ ∈ WinningBelief G₁) (hB₂ : B₂ ∈ WinningBelief G₂)
    (V₁ : X₁ → Nat) (V₂ : X₂ → Nat) (R₁ R₂ : Nat)
    (hV₁ : ∀ x₁, G₁.Guard x₁ → V₁ x₁ ≤ R₁)
    (hV₂ : ∀ x₂, G₂.Guard x₂ → V₂ x₂ ≤ R₂) :
    ∃ (π₁ : ObsPolicy Obs₁ Act₁) (π₂ : ObsPolicy Obs₂ Act₂),
      let P := coupledClosedLoopProcess W π₁ π₂
      let StorageGuard : ((List Obs₁ × List Obs₂) × (X₁ × X₂)) → Prop :=
        fun s => G₁.Guard s.2.1 ∧ G₂.Guard s.2.2 ∧
          V₁ s.2.1 + V₂ s.2.2 ≤ R₁ + R₂
      (∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂,
        Becoming.Viability.Kernel P StorageGuard (([], []), (x₁, x₂))) ∧
      (∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂,
        ∃ r : Becoming.Run P,
          r.state 0 = (([], []), (x₁, x₂)) ∧ ∀ n, StorageGuard (r.state n)) :=
  let ⟨π₁, π₂, hkern, _, hrun⟩ :=
    coupled_partial_obs_nonblocking_viability W hB₁ hB₂
      (fun _ => 0) (fun _ => 0) 0 0 (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  let hlift : ∀ s : (List Obs₁ × List Obs₂) × (X₁ × X₂),
      (G₁.Guard s.2.1 ∧ G₂.Guard s.2.2 ∧ 0 + 0 ≤ 0 + 0) →
        G₁.Guard s.2.1 ∧ G₂.Guard s.2.2 ∧ V₁ s.2.1 + V₂ s.2.2 ≤ R₁ + R₂ :=
    fun s ⟨hg₁, hg₂, _⟩ => ⟨hg₁, hg₂, Nat.add_le_add (hV₁ s.2.1 hg₁) (hV₂ s.2.2 hg₂)⟩
  ⟨π₁, π₂,
    fun x₁ hx₁ x₂ hx₂ => (hkern x₁ hx₁ x₂ hx₂).mono hlift,
    fun x₁ hx₁ x₂ hx₂ =>
      let ⟨r, hr0, hrG⟩ := hrun x₁ hx₁ x₂ hx₂
      ⟨r, hr0, fun n => hlift (r.state n) (hrG n)⟩⟩

/-! ### Safety-Active Non-Product Coupled Feedback Witness (Shared-Bus Probe Sag) -/

/-- State of a probe subsystem on a shared power bus: in addition to mode, revelation,
liveness, and reserve, `partnerSagged` tracks whether the partner's one-time probe sag has
already hit this subsystem (not directly observed in `coupledLocalObs`). -/
structure CoupledProbeState where
  mode : Bool
  revealed : Bool
  partnerSagged : Bool
  alive : Bool
  res : Nat

/-- Observation map of the coupled probe subsystem (same coarse/revealed channel as
`probeObs`; `partnerSagged` remains hidden). -/
def coupledLocalObs (s : CoupledProbeState) : ProbeObs :=
  probeObs ⟨s.mode, s.revealed, s.alive, s.res⟩

/-- Safety guard: alive and reserve at or above `floor`. -/
def coupledLocalGuard (floor : Nat) (s : CoupledProbeState) : Prop :=
  s.alive = true ∧ floor ≤ s.res

/-- Deterministic one-step dynamics given a boolean `sag` indicating whether the partner
subsystem induces a cross-bus draw `crossDraw` on this step. Every debit checks
`floor + totalDraw ≤ s.res` BEFORE `Nat` subtraction to rule out truncation loopholes. -/
def coupledLocalNext (floor probeDraw crossDraw : Nat)
    (s : CoupledProbeState) (a : ProbeAct) (sag : Bool) : CoupledProbeState :=
  if s.alive = false then
    s
  else
    let extra : Nat := if sag then crossDraw else 0
    let sagged' : Bool := s.partnerSagged || sag
    match a with
    | .act0 =>
        if s.mode = false ∧ floor + extra ≤ s.res then
          { s with partnerSagged := sagged', res := s.res - extra }
        else
          { s with alive := false, partnerSagged := sagged', res := s.res - extra }
    | .act1 =>
        if s.mode = true ∧ floor + extra ≤ s.res then
          { s with partnerSagged := sagged', res := s.res - extra }
        else
          { s with alive := false, partnerSagged := sagged', res := s.res - extra }
    | .actProbe =>
        if floor + (probeDraw + extra) ≤ s.res then
          { s with revealed := true, partnerSagged := sagged', res := s.res - (probeDraw + extra) }
        else
          { s with alive := false, partnerSagged := sagged', res := s.res - (probeDraw + extra) }

/-- Local assume-guarantee transition relation: partner bus sag may arrive at most once
(only when `s.partnerSagged = false`), modeled locally as a nondeterministic disturbance. -/
def coupledLocalStep (floor probeDraw crossDraw : Nat)
    (s : CoupledProbeState) (a : ProbeAct) (s' : CoupledProbeState) : Prop :=
  ∃ sag : Bool,
    (sag = true → s.partnerSagged = false) ∧
    s' = coupledLocalNext floor probeDraw crossDraw s a sag

/-- Local partial-observation assume-guarantee game for one bus-coupled probe subsystem. -/
def coupledLocalGame (floor probeDraw crossDraw : Nat) :
    POGame CoupledProbeState ProbeAct ProbeObs where
  Step := coupledLocalStep floor probeDraw crossDraw
  obs := coupledLocalObs
  Guard := coupledLocalGuard floor

/-- Initial ambiguous belief at reserve `res`: both modes alive, unrevealed, unsagged. -/
def coupledLocalInitBelief (res : Nat) : Set CoupledProbeState :=
  { ⟨false, false, false, true, res⟩, ⟨true, false, false, true, res⟩ }

/-- Exact headroom threshold for one local bus-coupled probe game: winning requires reserve
headroom covering `floor + probeDraw + crossDraw`. -/
theorem coupledLocal_winning_iff (floor probeDraw crossDraw res : Nat) :
    coupledLocalInitBelief res ∈ WinningBelief (coupledLocalGame floor probeDraw crossDraw) ↔
      floor + probeDraw + crossDraw ≤ res := by
  constructor
  · intro hwin
    rw [winningBelief_unfold] at hwin
    obtain ⟨_, a, _, hnext⟩ := hwin
    cases a with
    | act0 =>
      let sFail : CoupledProbeState := ⟨true, false, false, false, res⟩
      have hmem : sFail ∈
          beliefNext (coupledLocalGame floor probeDraw crossDraw)
            (coupledLocalInitBelief res) .act0 .failed := by
        refine ⟨rfl, ⟨true, false, false, true, res⟩, Or.inr rfl, false, ?_, ?_⟩
        · intro h
          exact Bool.noConfusion h
        · simp [coupledLocalNext, sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
    | act1 =>
      let sFail : CoupledProbeState := ⟨false, false, false, false, res⟩
      have hmem : sFail ∈
          beliefNext (coupledLocalGame floor probeDraw crossDraw)
            (coupledLocalInitBelief res) .act1 .failed := by
        refine ⟨rfl, ⟨false, false, false, true, res⟩, Or.inl rfl, false, ?_, ?_⟩
        · intro h
          exact Bool.noConfusion h
        · simp [coupledLocalNext, sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
    | actProbe =>
      by_contra hlt
      have hlt' : ¬ floor + (probeDraw + crossDraw) ≤ res := by omega
      let sFail : CoupledProbeState :=
        ⟨false, false, true, false, res - (probeDraw + crossDraw)⟩
      have hmem : sFail ∈
          beliefNext (coupledLocalGame floor probeDraw crossDraw)
            (coupledLocalInitBelief res) .actProbe .failed := by
        refine ⟨rfl, ⟨false, false, false, true, res⟩, Or.inl rfl, true, fun _ => rfl, ?_⟩
        simp [coupledLocalNext, hlt', sFail]
      have hguard := winningBelief_guard (hnext .failed ⟨sFail, hmem⟩) sFail hmem
      exact Bool.noConfusion hguard.1
  · intro hres
    let s0 : CoupledProbeState := ⟨false, false, false, true, res⟩
    let s1 : CoupledProbeState := ⟨true, false, false, true, res⟩
    let r0u : CoupledProbeState := ⟨false, true, false, true, res - probeDraw⟩
    let r0s : CoupledProbeState := ⟨false, true, true, true, res - (probeDraw + crossDraw)⟩
    let r1u : CoupledProbeState := ⟨true, true, false, true, res - probeDraw⟩
    let r1s : CoupledProbeState := ⟨true, true, true, true, res - (probeDraw + crossDraw)⟩
    let Binit : Set CoupledProbeState := coupledLocalInitBelief res
    let B0 : Set CoupledProbeState := { r0u, r0s }
    let B1 : Set CoupledProbeState := { r1u, r1s }
    let W : Set (Set CoupledProbeState) := { Binit, B0, B1 }
    have hfloorRes : floor ≤ res := by omega
    have hfloorProbe : floor + probeDraw ≤ res := by omega
    have hfloorBoth : floor + (probeDraw + crossDraw) ≤ res := by omega
    have hfloorSubProbe : floor ≤ res - probeDraw := by omega
    have hfloorSubCross : floor + crossDraw ≤ res - probeDraw := by omega
    have hfloorSubBoth : floor ≤ res - (probeDraw + crossDraw) := by omega
    have hsubEq : res - probeDraw - crossDraw = res - (probeDraw + crossDraw) :=
      Nat.sub_sub res probeDraw crossDraw
    have hpost : W ⊆ safetyOp (coupledLocalGame floor probeDraw crossDraw) W := by
      intro B hB
      rcases hB with rfl | rfl | rfl
      · refine ⟨?_, .actProbe, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl | rfl <;> exact ⟨rfl, hfloorRes⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨r0u, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorProbe, r0u]⟩
          · exact ⟨r1u, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorProbe, r1u]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, sag, _, hstep⟩ := hne
          rcases hx with rfl | rfl
          · have ho' : o = .seenMode0 := by
              cases sag
              · have hx' : x' = r0u := by simpa [coupledLocalNext, hfloorProbe, r0u] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r0u] using ho.symm
              · have hx' : x' = r0s := by simpa [coupledLocalNext, hfloorBoth, r0s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r0s] using ho.symm
            subst ho'
            refine Or.inr (Or.inl ?_)
            ext y
            constructor
            · rintro ⟨hyo, z, hz, zsag, _, hzstep⟩
              rcases hz with rfl | rfl
              · cases zsag
                · exact Or.inl (by simpa [coupledLocalNext, hfloorProbe, r0u] using hzstep)
                · exact Or.inr (by simpa [coupledLocalNext, hfloorBoth, r0s] using hzstep)
              · cases zsag
                · have hy : y = r1u := by simpa [coupledLocalNext, hfloorProbe, r1u] using hzstep
                  subst hy
                  simp [coupledLocalGame, coupledLocalObs, probeObs, r1u] at hyo
                · have hy : y = r1s := by simpa [coupledLocalNext, hfloorBoth, r1s] using hzstep
                  subst hy
                  simp [coupledLocalGame, coupledLocalObs, probeObs, r1s] at hyo
            · rintro (rfl | rfl)
              · exact ⟨rfl, s0, Or.inl rfl, false, fun h => Bool.noConfusion h,
                  by simp [coupledLocalNext, hfloorProbe, s0, r0u]⟩
              · exact ⟨rfl, s0, Or.inl rfl, true, fun _ => rfl,
                  by simp [coupledLocalNext, hfloorBoth, s0, r0s]⟩
          · have ho' : o = .seenMode1 := by
              cases sag
              · have hx' : x' = r1u := by simpa [coupledLocalNext, hfloorProbe, r1u] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r1u] using ho.symm
              · have hx' : x' = r1s := by simpa [coupledLocalNext, hfloorBoth, r1s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r1s] using ho.symm
            subst ho'
            refine Or.inr (Or.inr ?_)
            ext y
            constructor
            · rintro ⟨hyo, z, hz, zsag, _, hzstep⟩
              rcases hz with rfl | rfl
              · cases zsag
                · have hy : y = r0u := by simpa [coupledLocalNext, hfloorProbe, r0u] using hzstep
                  subst hy
                  simp [coupledLocalGame, coupledLocalObs, probeObs, r0u] at hyo
                · have hy : y = r0s := by simpa [coupledLocalNext, hfloorBoth, r0s] using hzstep
                  subst hy
                  simp [coupledLocalGame, coupledLocalObs, probeObs, r0s] at hyo
              · cases zsag
                · exact Or.inl (by simpa [coupledLocalNext, hfloorProbe, r1u] using hzstep)
                · exact Or.inr (by simpa [coupledLocalNext, hfloorBoth, r1s] using hzstep)
            · rintro (rfl | rfl)
              · exact ⟨rfl, s1, Or.inr rfl, false, fun h => Bool.noConfusion h,
                  by simp [coupledLocalNext, hfloorProbe, s1, r1u]⟩
              · exact ⟨rfl, s1, Or.inr rfl, true, fun _ => rfl,
                  by simp [coupledLocalNext, hfloorBoth, s1, r1s]⟩
      · refine ⟨?_, .act0, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨rfl, hfloorSubProbe⟩
          · exact ⟨rfl, hfloorSubBoth⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨r0u, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorSubProbe, r0u]⟩
          · exact ⟨r0s, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorSubBoth, r0s]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, sag, hsag, hstep⟩ := hne
          have ho' : o = .seenMode0 := by
            rcases hx with rfl | rfl
            · cases sag
              · have hx' : x' = r0u := by simpa [coupledLocalNext, hfloorSubProbe, r0u] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r0u] using ho.symm
              · have hx' : x' = r0s := by
                  simpa [coupledLocalNext, hfloorSubCross, hsubEq, r0u, r0s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r0s] using ho.symm
            · cases sag
              · have hx' : x' = r0s := by simpa [coupledLocalNext, hfloorSubBoth, r0s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r0s] using ho.symm
              · exact Bool.noConfusion (hsag rfl)
          subst ho'
          refine Or.inr (Or.inl ?_)
          ext y
          constructor
          · rintro ⟨_, z, hz, zsag, hzsag, hzstep⟩
            rcases hz with rfl | rfl
            · cases zsag
              · exact Or.inl (by simpa [coupledLocalNext, hfloorSubProbe, r0u] using hzstep)
              · exact Or.inr (by simpa [coupledLocalNext, hfloorSubCross, hsubEq, r0u, r0s] using hzstep)
            · cases zsag
              · exact Or.inr (by simpa [coupledLocalNext, hfloorSubBoth, r0s] using hzstep)
              · exact Bool.noConfusion (hzsag rfl)
          · rintro (rfl | rfl)
            · exact ⟨rfl, r0u, Or.inl rfl, false, fun h => Bool.noConfusion h,
                by simp [coupledLocalNext, hfloorSubProbe, r0u]⟩
            · exact ⟨rfl, r0s, Or.inr rfl, false, fun h => Bool.noConfusion h,
                by simp [coupledLocalNext, hfloorSubBoth, r0s]⟩
      · refine ⟨?_, .act1, ?_, ?_⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨rfl, hfloorSubProbe⟩
          · exact ⟨rfl, hfloorSubBoth⟩
        · intro x hx
          rcases hx with rfl | rfl
          · exact ⟨r1u, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorSubProbe, r1u]⟩
          · exact ⟨r1s, false, fun h => Bool.noConfusion h, by simp [coupledLocalNext, hfloorSubBoth, r1s]⟩
        · intro o hne
          obtain ⟨x', ho, x, hx, sag, hsag, hstep⟩ := hne
          have ho' : o = .seenMode1 := by
            rcases hx with rfl | rfl
            · cases sag
              · have hx' : x' = r1u := by simpa [coupledLocalNext, hfloorSubProbe, r1u] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r1u] using ho.symm
              · have hx' : x' = r1s := by
                  simpa [coupledLocalNext, hfloorSubCross, hsubEq, r1u, r1s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r1s] using ho.symm
            · cases sag
              · have hx' : x' = r1s := by simpa [coupledLocalNext, hfloorSubBoth, r1s] using hstep
                subst hx'
                simpa [coupledLocalGame, coupledLocalObs, probeObs, r1s] using ho.symm
              · exact Bool.noConfusion (hsag rfl)
          subst ho'
          refine Or.inr (Or.inr ?_)
          ext y
          constructor
          · rintro ⟨_, z, hz, zsag, hzsag, hzstep⟩
            rcases hz with rfl | rfl
            · cases zsag
              · exact Or.inl (by simpa [coupledLocalNext, hfloorSubProbe, r1u] using hzstep)
              · exact Or.inr (by simpa [coupledLocalNext, hfloorSubCross, hsubEq, r1u, r1s] using hzstep)
            · cases zsag
              · exact Or.inr (by simpa [coupledLocalNext, hfloorSubBoth, r1s] using hzstep)
              · exact Bool.noConfusion (hzsag rfl)
          · rintro (rfl | rfl)
            · exact ⟨rfl, r1u, Or.inl rfl, false, fun h => Bool.noConfusion h,
                by simp [coupledLocalNext, hfloorSubProbe, r1u]⟩
            · exact ⟨rfl, r1s, Or.inr rfl, false, fun h => Bool.noConfusion h,
                by simp [coupledLocalNext, hfloorSubBoth, r1s]⟩
    exact postfixed_subset_winningBelief hpost (Or.inl rfl)

/-- Indicator for whether a partner action is a physical probe. -/
def isProbeAct : ProbeAct → Bool
  | .actProbe => true
  | _ => false

/-- Shared-bus sag trigger: fires when the local subsystem is unsagged and its partner probes. -/
def busSagFlag (s : CoupledProbeState) (partnerAct : ProbeAct) : Bool :=
  !s.partnerSagged && isProbeAct partnerAct

theorem busSagFlag_eq_true_imp_unsagged {s : CoupledProbeState} {a : ProbeAct}
    (h : busSagFlag s a = true) : s.partnerSagged = false := by
  unfold busSagFlag at h
  cases hps : s.partnerSagged with
  | false => rfl
  | true => simp [hps] at h

/-- Safety-active non-product feedback wiring between two probe subsystems on a shared power
bus: whenever partner `2` executes `actProbe` while subsystem `1` is unsagged, subsystem `1`
suffers a real reserve debit `cross₁` (and symmetrically for subsystem `2`). -/
def coupledBusWiring (floor₁ draw₁ cross₁ floor₂ draw₂ cross₂ : Nat) :
    CoupledWiring
      (coupledLocalGame floor₁ draw₁ cross₁)
      (coupledLocalGame floor₂ draw₂ cross₂) where
  CoupledStep p a p' :=
    p'.1 = coupledLocalNext floor₁ draw₁ cross₁ p.1 a.1 (busSagFlag p.1 a.2) ∧
    p'.2 = coupledLocalNext floor₂ draw₂ cross₂ p.2 a.2 (busSagFlag p.2 a.1)
  proj₁ x₁ _ _ a₂ _ _ h :=
    ⟨busSagFlag x₁ a₂, busSagFlag_eq_true_imp_unsagged, h.1⟩
  proj₂ _ x₂ a₁ _ _ _ h :=
    ⟨busSagFlag x₂ a₁, busSagFlag_eq_true_imp_unsagged, h.2⟩
  jointNonblocking x₁ x₂ a₁ a₂ _ _ :=
    ⟨coupledLocalNext floor₁ draw₁ cross₁ x₁ a₁ (busSagFlag x₁ a₂),
      coupledLocalNext floor₂ draw₂ cross₂ x₂ a₂ (busSagFlag x₂ a₁), rfl, rfl⟩

/-- Exact winning characterization of the coupled bus-sag plant: because both ambiguous
subsystems must probe at step 0, mutual bus sag occurs immediately, so the joint initial belief
is winning iff BOTH subsystems carry full coupled headroom `floorᵢ + drawᵢ + crossᵢ ≤ resᵢ`. -/
theorem coupledBus_winning_iff
    (floor₁ draw₁ cross₁ res₁ floor₂ draw₂ cross₂ res₂ : Nat) :
    (coupledLocalInitBelief res₁ ×ˢ coupledLocalInitBelief res₂) ∈
      WinningBelief (coupledPOGame (coupledBusWiring floor₁ draw₁ cross₁ floor₂ draw₂ cross₂)) ↔
        floor₁ + draw₁ + cross₁ ≤ res₁ ∧ floor₂ + draw₂ + cross₂ ≤ res₂ := by
  let W := coupledBusWiring floor₁ draw₁ cross₁ floor₂ draw₂ cross₂
  constructor
  · intro hwin
    rw [winningBelief_unfold] at hwin
    obtain ⟨_, ⟨a₁, a₂⟩, _, hnext⟩ := hwin
    have hfail1 : ∀ (x₁ : CoupledProbeState) (x₂ : CoupledProbeState),
        x₁ ∈ coupledLocalInitBelief res₁ → x₂ ∈ coupledLocalInitBelief res₂ →
        (coupledLocalNext floor₁ draw₁ cross₁ x₁ a₁ (busSagFlag x₁ a₂)).alive = false → False := by
      intro x₁ x₂ hx₁ hx₂ halive
      let p' : CoupledProbeState × CoupledProbeState :=
        (coupledLocalNext floor₁ draw₁ cross₁ x₁ a₁ (busSagFlag x₁ a₂),
         coupledLocalNext floor₂ draw₂ cross₂ x₂ a₂ (busSagFlag x₂ a₁))
      have hmem : p' ∈ beliefNext (coupledPOGame W)
          (coupledLocalInitBelief res₁ ×ˢ coupledLocalInitBelief res₂) (a₁, a₂)
          ((coupledPOGame W).obs p') :=
        ⟨rfl, (x₁, x₂), ⟨hx₁, hx₂⟩, rfl, rfl⟩
      have hguard := winningBelief_guard (hnext ((coupledPOGame W).obs p') ⟨p', hmem⟩) p' hmem
      have : p'.1.alive = true := hguard.1.1
      rw [halive] at this
      exact Bool.noConfusion this
    have hfail2 : ∀ (x₁ : CoupledProbeState) (x₂ : CoupledProbeState),
        x₁ ∈ coupledLocalInitBelief res₁ → x₂ ∈ coupledLocalInitBelief res₂ →
        (coupledLocalNext floor₂ draw₂ cross₂ x₂ a₂ (busSagFlag x₂ a₁)).alive = false → False := by
      intro x₁ x₂ hx₁ hx₂ halive
      let p' : CoupledProbeState × CoupledProbeState :=
        (coupledLocalNext floor₁ draw₁ cross₁ x₁ a₁ (busSagFlag x₁ a₂),
         coupledLocalNext floor₂ draw₂ cross₂ x₂ a₂ (busSagFlag x₂ a₁))
      have hmem : p' ∈ beliefNext (coupledPOGame W)
          (coupledLocalInitBelief res₁ ×ˢ coupledLocalInitBelief res₂) (a₁, a₂)
          ((coupledPOGame W).obs p') :=
        ⟨rfl, (x₁, x₂), ⟨hx₁, hx₂⟩, rfl, rfl⟩
      have hguard := winningBelief_guard (hnext ((coupledPOGame W).obs p') ⟨p', hmem⟩) p' hmem
      have : p'.2.alive = true := hguard.2.1
      rw [halive] at this
      exact Bool.noConfusion this
    cases a₁ with
    | act0 =>
      exfalso
      exact hfail1 ⟨true, false, false, true, res₁⟩ ⟨false, false, false, true, res₂⟩
        (Or.inr rfl) (Or.inl rfl) (by simp [coupledLocalNext])
    | act1 =>
      exfalso
      exact hfail1 ⟨false, false, false, true, res₁⟩ ⟨false, false, false, true, res₂⟩
        (Or.inl rfl) (Or.inl rfl) (by simp [coupledLocalNext])
    | actProbe =>
      cases a₂ with
      | act0 =>
        exfalso
        exact hfail2 ⟨false, false, false, true, res₁⟩ ⟨true, false, false, true, res₂⟩
          (Or.inl rfl) (Or.inr rfl) (by simp [coupledLocalNext])
      | act1 =>
        exfalso
        exact hfail2 ⟨false, false, false, true, res₁⟩ ⟨false, false, false, true, res₂⟩
          (Or.inl rfl) (Or.inl rfl) (by simp [coupledLocalNext])
      | actProbe =>
        constructor
        · by_contra hlt
          have hlt' : ¬ floor₁ + (draw₁ + cross₁) ≤ res₁ := by omega
          exact hfail1 ⟨false, false, false, true, res₁⟩ ⟨false, false, false, true, res₂⟩
            (Or.inl rfl) (Or.inl rfl) (by simp [coupledLocalNext, busSagFlag, isProbeAct, hlt'])
        · by_contra hlt
          have hlt' : ¬ floor₂ + (draw₂ + cross₂) ≤ res₂ := by omega
          exact hfail2 ⟨false, false, false, true, res₁⟩ ⟨false, false, false, true, res₂⟩
            (Or.inl rfl) (Or.inl rfl) (by simp [coupledLocalNext, busSagFlag, isProbeAct, hlt'])
  · rintro ⟨h₁, h₂⟩
    exact coupled_winningBelief_prod W
      ((coupledLocal_winning_iff floor₁ draw₁ cross₁ res₁).mpr h₁)
      ((coupledLocal_winning_iff floor₂ draw₂ cross₂ res₂).mpr h₂)

/-- Safety-active coupling separation: at `floor = 3, probeDraw = 2, crossDraw = 2, res = 5`,
each subsystem passes the isolated probe check (`probeInitBelief 5 ∈ WinningBelief (probeGame 3 2)`),
yet ignoring the partner's bus-sag coupling loses safety in the coupled plant (`∉ WinningBelief`),
whereas provisioning full coupled headroom (`res = 7`) restores safety. -/
theorem coupledBus_ignoring_coupling_fails :
    probeInitBelief 5 ∈ WinningBelief (probeGame 3 2) ∧
    (coupledLocalInitBelief 5 ×ˢ coupledLocalInitBelief 5) ∉
      WinningBelief (coupledPOGame (coupledBusWiring 3 2 2 3 2 2)) ∧
    (coupledLocalInitBelief 7 ×ˢ coupledLocalInitBelief 7) ∈
      WinningBelief (coupledPOGame (coupledBusWiring 3 2 2 3 2 2)) := by
  refine ⟨(probe_resolution_reserve_iff 3 2 5).mpr (by omega), ?_, ?_⟩
  · intro h
    have ⟨h1, _⟩ := (coupledBus_winning_iff 3 2 2 5 3 2 2 5).mp h
    omega
  · exact (coupledBus_winning_iff 3 2 2 7 3 2 2 7).mpr ⟨by omega, by omega⟩

/-- Non-vacuous instantiation of `coupled_partial_obs_nonblocking_viability` on the
safety-active shared-bus coupled probe plant: whenever both subsystems satisfy coupled
headroom `floorᵢ + drawᵢ + crossᵢ ≤ resᵢ`, purely local observation-history policies maintain
the joint `Becoming.Viability.Kernel` and the combined local reserve floor
`floor₁ + floor₂ ≤ res₁ + res₂`. -/
theorem coupledBusFeedback_viability
    (floor₁ draw₁ cross₁ res₁ floor₂ draw₂ cross₂ res₂ : Nat)
    (h₁ : floor₁ + draw₁ + cross₁ ≤ res₁) (h₂ : floor₂ + draw₂ + cross₂ ≤ res₂) :
    let G₁ := coupledLocalGame floor₁ draw₁ cross₁
    let G₂ := coupledLocalGame floor₂ draw₂ cross₂
    let W := coupledBusWiring floor₁ draw₁ cross₁ floor₂ draw₂ cross₂
    let B₁ := coupledLocalInitBelief res₁
    let B₂ := coupledLocalInitBelief res₂
    ∃ (π₁ : ObsPolicy ProbeObs ProbeAct) (π₂ : ObsPolicy ProbeObs ProbeAct),
      let P := coupledClosedLoopProcess W π₁ π₂
      let JointGuard : ((List ProbeObs × List ProbeObs) ×
          (CoupledProbeState × CoupledProbeState)) → Prop :=
        fun s => G₁.Guard s.2.1 ∧ G₂.Guard s.2.2 ∧
          floor₁ + floor₂ ≤ s.2.1.res + s.2.2.res
      (∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂,
        Becoming.Viability.Kernel P JointGuard (([], []), (x₁, x₂))) ∧
      (∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂,
        ∃ r : Becoming.Run P,
          r.state 0 = (([], []), (x₁, x₂)) ∧ ∀ n, JointGuard (r.state n)) := by
  have hB₁ := (coupledLocal_winning_iff floor₁ draw₁ cross₁ res₁).mpr h₁
  have hB₂ := (coupledLocal_winning_iff floor₂ draw₂ cross₂ res₂).mpr h₂
  obtain ⟨π₁, π₂, hkern, _, hrun⟩ :=
    coupled_partial_obs_nonblocking_viability
      (coupledBusWiring floor₁ draw₁ cross₁ floor₂ draw₂ cross₂)
      hB₁ hB₂
      (fun s => s.res) (fun s => s.res) floor₁ floor₂
      (fun _ hg => hg.2) (fun _ hg => hg.2)
  exact ⟨π₁, π₂, hkern, hrun⟩

/-! ## 6. Bridge to `Becoming.PredicateIteration`: Constructive Covered Fixed-Point Computation -/

/-- `safetyOp G` viewed as a predicate transformer satisfies `Becoming.Iteration.MonotoneStep`. -/
theorem safetyOp_monotoneStep {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) :
    Iteration.MonotoneStep (fun (W : Set X → Prop) (B : Set X) => B ∈ safetyOp G W) :=
  fun hSub _ hB => safetyOp_mono G (fun U hU => hSub U hU) hB

/-- **Constructive Fixed-Point Correspondence (`winningBelief_iff_predicateIteration`):**
For any finite list `all : List (Set X)` covering all guarded belief states
`V₀ B := ∀ x ∈ B, G.Guard x`, the Knaster–Tarski greatest fixed point `WinningBelief G` coincides
pointwise with the `0`-axiom `Becoming.Iteration.iter` operator evaluated at horizon `all.length`. -/
theorem winningBelief_iff_predicateIteration {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (all : List (Set X))
    (hCover : ∀ B : Set X, (∀ x ∈ B, G.Guard x) → B ∈ all) (B : Set X) :
    B ∈ WinningBelief G ↔
      Iteration.iter (fun (W : Set X → Prop) (U : Set X) => U ∈ safetyOp G W)
        (fun U => ∀ x ∈ U, G.Guard x) all.length B := by
  have hMono : Iteration.MonotoneStep (fun (W : Set X → Prop) (U : Set X) => U ∈ safetyOp G W) :=
    fun hSub _ hU => safetyOp_mono G (fun V hV => hSub V hV) hU
  have hStart : ∀ U, U ∈ safetyOp G (fun V => ∀ x ∈ V, G.Guard x) → ∀ x ∈ U, G.Guard x :=
    fun _ hU => hU.1
  have hLargest := Iteration.iter_largest hMono hStart hCover
  constructor
  · intro hWin
    exact hLargest.2.2 (WinningBelief G)
      (fun U hU => winningBelief_guard hU)
      (fun U hU => by rwa [← winningBelief_unfold])
      B hWin
  · intro hIter
    have hPost :
        { U : Set X | Iteration.iter (fun (W : Set X → Prop) (V : Set X) => V ∈ safetyOp G W)
            (fun V => ∀ x ∈ V, G.Guard x) all.length U } ⊆
          safetyOp G { U : Set X |
            Iteration.iter (fun (W : Set X → Prop) (V : Set X) => V ∈ safetyOp G W)
              (fun V => ∀ x ∈ V, G.Guard x) all.length U } :=
      fun U hU => hLargest.2.1 U hU
    exact postfixed_subset_winningBelief hPost hIter

/-- **Finite-State Specialization via `Becoming.PredicateIteration` (`winningBelief_iff_predicateIteration_fintype`):**
Over any `[Fintype X] [DecidableEq X]`, listing all finite belief subsets gives a covering list of
length `2 ^ Fintype.card X`, unifying `WinningBelief G`, `finWinningBelief G`, and
`Becoming.Iteration.iter` at the exact `2 ^ |X|` stabilization horizon. -/
theorem winningBelief_iff_predicateIteration_fintype {X : Type u} {Act : Type v} {Obs : Type w}
    [Fintype X] [DecidableEq X]
    (G : POGame X Act Obs) :
    let all : List (Set X) := (allBeliefs X).toList.map (fun (U : Finset X) => (U : Set X))
    all.length = 2 ^ Fintype.card X ∧
    ∀ B : Set X,
      B ∈ WinningBelief G ↔
        Iteration.iter (fun (W : Set X → Prop) (U : Set X) => U ∈ safetyOp G W)
          (fun U => ∀ x ∈ U, G.Guard x) all.length B := by
  classical
  let all : List (Set X) := (allBeliefs X).toList.map (fun (U : Finset X) => (U : Set X))
  have hLen : all.length = 2 ^ Fintype.card X := by
    dsimp only [all]
    rw [List.length_map, Finset.length_toList, card_allBeliefs]
  have hCover : ∀ B : Set X, (∀ x ∈ B, G.Guard x) → B ∈ all := by
    intro B _
    let U : Finset X := Finset.univ.filter (fun x => x ∈ B)
    have hUmem : U ∈ allBeliefs X := by simp [allBeliefs]
    have hUeq : (U : Set X) = B := by
      ext x
      simp [U]
    exact List.mem_map.mpr ⟨U, Finset.mem_toList.mpr hUmem, hUeq⟩
  exact ⟨hLen, fun B => winningBelief_iff_predicateIteration G all hCover B⟩

end ConstructiveSynthesis.PartialObs
