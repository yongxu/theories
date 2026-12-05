import Becoming.Frame
import Becoming.Viability
import Becoming.Kernel.PredicateIteration
import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Compositional Partial-Observation Policy Synthesis (`ConstructiveSynthesis.PartialObs`)

Wave 3A Crown 1, 28 November 2026.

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


/-! ## 6. Bridge to `Becoming.PredicateIteration`: Constructive Covered Fixed-Point Computation -/

/-- `safetyOp G` viewed as a predicate transformer satisfies `Becoming.Iteration.MonotoneStep`. -/
theorem safetyOp_monotoneStep {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) :
    Iteration.MonotoneStep (fun (W : Set X → Prop) (B : Set X) => B ∈ safetyOp G W) :=
  fun hSub _ hB => safetyOp_mono G (fun U hU => hSub U hU) hB

/-- A belief is winning exactly when it is in `Becoming.Kernel.Modal.Gfp` of the safety operator:
Mathlib's `OrderHom.gfp` and the union of the classes the operator preserves are the same set
here. From `winningBelief_unfold` and `postfixed_subset_winningBelief`. -/
theorem mem_winningBelief_iff_gfp {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (B : Set X) :
    B ∈ WinningBelief G ↔
      Becoming.Kernel.Modal.Gfp
        (fun (W : Set X → Prop) (U : Set X) => U ∈ safetyOp G W) B :=
  ⟨fun hB => ⟨WinningBelief G,
      fun U (hU : U ∈ WinningBelief G) => (winningBelief_unfold G).subset hU, hB⟩,
   fun ⟨W, hPost, hB⟩ =>
     postfixed_subset_winningBelief (W := W) (fun U hU => hPost U hU) hB⟩

/-- **Constructive Fixed-Point Correspondence (`winningBelief_iff_predicateIteration`):**
For any finite list `all : List (Set X)` covering all guarded belief states
`V₀ B := ∀ x ∈ B, G.Guard x`, the Knaster–Tarski greatest fixed point `WinningBelief G` coincides
pointwise with the `0`-axiom `Becoming.Iteration.iter` operator evaluated at horizon `all.length`. -/
theorem winningBelief_iff_predicateIteration {X : Type u} {Act : Type v} {Obs : Type w}
    (G : POGame X Act Obs) (all : List (Set X))
    (hCover : ∀ B : Set X, (∀ x ∈ B, G.Guard x) → B ∈ all) (B : Set X) :
    B ∈ WinningBelief G ↔
      Iteration.iter (fun (W : Set X → Prop) (U : Set X) => U ∈ safetyOp G W)
        (fun U => ∀ x ∈ U, G.Guard x) all.length B :=
  (mem_winningBelief_iff_gfp G B).trans
    (Iteration.iter_iff_gfp (safetyOp_monotoneStep G) (fun _ _ h => h.1) hCover B).symm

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
