import ConstructiveSynthesis.PartialObsSynthesisTheory

/-!
# Coupled Two-Controller Partial-Observation Feedback Wiring (`ConstructiveSynthesis.PartialObsSynthesisCoupling`)

Split compositional wiring theory for `ConstructiveSynthesis.PartialObsSynthesis`: Part 5
(`CoupledWiring`, `coupledPOGame`, `coupled_winningBelief_prod`, `coupled_closedLoop_viability_kernel`).
-/

namespace ConstructiveSynthesis.PartialObs

open Becoming

universe u v w u₁ v₁ w₁ u₂ v₂ w₂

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

end ConstructiveSynthesis.PartialObs
