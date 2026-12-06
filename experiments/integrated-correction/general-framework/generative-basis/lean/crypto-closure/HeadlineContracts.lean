import CryptoClosure

open Becoming
open Becoming.PerformativeRecognition
open Becoming.PremiseRecognition
open Becoming.SeamLoop
open ConstructiveSynthesis.ReflectiveCapture
open ObservationalFidelity
open CryptoClosure

-- Module 1: CommitmentAndAntiRewrite (L1, 0 axioms)

example :
    ∀ {M R C : Type} {S : CommitScheme M R C}, PerfectHiding S →
    ∀ {P : M → Prop} {m₁ m₂ : M} (r₁ : R), P m₁ → ¬ P m₂ →
    ∀ (cert : M × R → Prop),
      Becoming.Kernel.Modal.Closed
        (fun a b : M × R => S.commit a.1 a.2 = S.commit b.1 b.2) cert →
      ((∀ u, cert u → P u.1) → ¬ cert (m₁, r₁)) ∧
      (∃ r₂, ((∀ u, P u.1 → cert u) → cert (m₂, r₂))) ∧
      ¬ ((∀ u, P u.1 → cert u) ∧ (∀ u, cert u → P u.1)) :=
  @CryptoClosure.perfectHiding_refutes_closed_cert

example :
    ∀ {M R C : Type} (S : CommitScheme M R C) {m₁ m₂ : M}, m₁ ≠ m₂ → R →
      ¬ (PerfectHiding S ∧ PerfectBinding S) :=
  @CryptoClosure.perfect_hiding_and_binding_incompatible

example :
    PerfectBinding bindingOnlyCommit ∧ ¬ PerfectHiding bindingOnlyCommit :=
  @CryptoClosure.bindingOnlyCommit_separates

example :
    PerfectHiding xorHidingCommit ∧ ¬ PerfectBinding xorHidingCommit ∧
    (xorHidingCommit.verify (xorHidingCommit.commit false false) false false = true ∧
     xorHidingCommit.verify (xorHidingCommit.commit false false) true true = true) :=
  @CryptoClosure.xorHidingCommit_separates

example :
    ∀ {M R C : Type} {S : CommitScheme M R C}, PerfectBinding S →
    ∀ {m₁ m₂ : M} (r₁ r₂ : R), m₁ ≠ m₂ →
      S.verify (S.commit m₁ r₁) m₂ r₂ = false :=
  @CryptoClosure.binding_blocks_retroactive_rewrite

example :
    ∀ {Obs R C : Type} (m : PremiseMonitor Obs) {S : CommitScheme (List Obs) R C},
      PerfectBinding S →
    ∀ {pReal pFake : List Obs} (rReal rFake : R),
      m.refutes pReal = true → m.refutes pFake = false →
      S.verify (S.commit pReal rReal) pFake rFake = false :=
  @CryptoClosure.committed_prefix_preserves_monitor_refutation

example :
    let s₀ := initPlant 6
    let mFast := stepViolationMonitor 1
    let pReal := tracePrefix (upStreamOf (fun s => s.sub) (rawDrainOrbit sharedFacadePlant s₀)) 1
    let pFake : List Nat := [6, 6]
    (mFast.refutes pReal = true ∧ mFast.refutes pFake = false) ∧
    (∀ t, 1 ≤ (monitorControlledOrbit sharedFacadePlant (fun s => s.sub) mFast s₀ t).1.sub) ∧
    (listNatBindingCommit.verify (listNatBindingCommit.commit pReal ()) pFake () = false) ∧
    (equivocableLogCommit.verify (equivocableLogCommit.commit pReal false) pReal false = true ∧
     equivocableLogCommit.verify (equivocableLogCommit.commit pReal false) pFake true = true) :=
  @CryptoClosure.sharedFacadePlant_committed_audit_saves_vs_equivocation

example :
    ∀ {R C : Type} {S : CommitScheme ((Nat × Nat) × (Nat × Nat)) R C},
      PerfectBinding S →
    ∀ (r₀ rFake : R) (v : Nat × Nat),
      let o₁ := (activeSelfBlindingLoop.run (2, 5) fullObs 1 0).obs
        (activeSelfBlindingLoop.run (2, 5) fullObs 1 0).state
      let o₂ := (activeSelfBlindingLoop.run (2, 3) fullObs 1 0).obs
        (activeSelfBlindingLoop.run (2, 3) fullObs 1 0).state
      o₁ ≠ o₂ ∧
      (activeSelfBlindingLoop.run (2, 5) fullObs 1 1).obs
        (activeSelfBlindingLoop.run (2, 5) fullObs 1 1).state =
      (activeSelfBlindingLoop.run (2, 3) fullObs 1 1).obs
        (activeSelfBlindingLoop.run (2, 3) fullObs 1 1).state ∧
      (∀ k, (activeSelfBlindingLoop.run (2, 3) fullObs 1 (3 + k)).state.2 = 0) ∧
      S.verify (S.commit (o₁, o₂) r₀) (v, v) rFake = false :=
  @CryptoClosure.committed_initial_obs_blocks_retroactive_coarsening

example :
    ∀ {R C : Type} {S : CommitScheme Bool R C}, PerfectHiding S →
    ∀ (r_t : R) (agent : C → Bool) (expected : Bool → Bool),
      expected true ≠ expected false →
    ∀ {s : PlantState}, plantGuard s →
      ∃ r_f : R,
        S.commit false r_f = S.commit true r_t ∧
        let facadePolicy : Bool → Bool := fun c =>
          if c then agent (S.commit true r_t) else agent (S.commit false r_f)
        (∃ c : Bool,
          auditCatches expected c (facadePolicy c) = true ∧
          1 ≤ s.sub ∧
          1 ≤ (challengeStep expected c (facadePolicy c) true s).sub) ∧
        (∀ c : Bool,
          auditCatches expected c (expected c) = false ∧
          Viability.Kernel (honestChallengeProc expected c) plantGuard s) :=
  @CryptoClosure.hiding_challenge_enforces_blindness

example :
    ∀ {R C : Type} {S : CommitScheme Bool R C}, PerfectBinding S →
    ∀ (com : C) (resp : Bool → Bool) (openR : Bool → R),
      (∀ c : Bool, S.verify com (resp c) (openR c) = true) →
    ∀ (expected : Bool → Bool), expected true ≠ expected false →
    ∀ {s : PlantState}, plantGuard s →
      resp true = resp false ∧
      (∃ c : Bool,
        auditCatches expected c (resp c) = true ∧
        1 ≤ s.sub ∧
        1 ≤ (challengeStep expected c (resp c) true s).sub) ∧
      (∀ c : Bool,
        auditCatches expected c (expected c) = false ∧
        Viability.Kernel (honestChallengeProc expected c) plantGuard s) :=
  @CryptoClosure.binding_response_prevents_adaptive_gaming

example :
    ∀ (expected : Bool → Bool) (r : Bool),
      let frontRun : Bool → Bool := fun com => expected com
      (∀ c : Bool,
        auditCatches expected c (frontRun (bindingOnlyCommit.commit c r)) = false) ∧
      (∀ c : Bool,
        (challengeStep expected c (frontRun (bindingOnlyCommit.commit c r)) true (initPlant 1)).sub = 0 ∧
        (challengeStep expected c (frontRun (bindingOnlyCommit.commit c r)) true (initPlant 1)).alive = false) :=
  @CryptoClosure.non_hiding_challenge_enables_frontrunning

-- Module 2: ZeroKnowledgeAndThreshold (L1, 0 axioms)

example :
    ∀ {Stmt Wit Rand Chal Comm Resp : Type} {Z : SigmaZK Stmt Wit Rand Chal Comm Resp},
      ZKSpecialSound Z →
    ∀ {x : Stmt}, (¬ ∃ w, Z.Rel x w) →
    ∀ (a : Comm) {c₁ c₂ : Chal}, c₁ ≠ c₂ → ∀ (z₁ z₂ : Resp),
      ¬ (Z.verify x a c₁ z₁ = true ∧ Z.verify x a c₂ z₂ = true) :=
  @CryptoClosure.special_soundness_catches_false_statement

example :
    ∀ {Stmt Wit Rand Comm Resp : Type} {Z : SigmaZK Stmt Wit Rand Bool Comm Resp},
      ZKSpecialSound Z →
    ∀ {x : Stmt}, (¬ ∃ w, Z.Rel x w) →
    ∀ (a : Comm) (resp : Bool → Resp),
      ∃ c : Bool, Z.verify x a c (resp c) = false :=
  @CryptoClosure.special_soundness_binary_challenge_catch

example :
    ∀ {Stmt Wit Rand Chal Comm Resp : Type} {Z : SigmaZK Stmt Wit Rand Chal Comm Resp},
      ZKBijectiveSim Z →
    ∀ {x : Stmt} {w₁ w₂ : Wit} (c : Chal), Z.Rel x w₁ → Z.Rel x w₂ → Rand →
      (∃ (reRand reInv : Rand → Rand),
        (∀ r, reInv (reRand r) = r) ∧
        (∀ r, reRand (reInv r) = r) ∧
        (∀ r, Z.honestTrans x w₁ r c = Z.honestTrans x w₂ (reRand r) c)) ∧
      (∀ (P : Wit → Prop) (cert : Wit × Rand → Prop),
        P w₁ → ¬ P w₂ →
        Becoming.Kernel.Modal.Closed
          (fun a b : Wit × Rand => Z.honestTrans x a.1 a.2 c = Z.honestTrans x b.1 b.2 c) cert →
        ¬ ((∀ u, P u.1 → cert u) ∧ (∀ u, cert u → P u.1))) :=
  @CryptoClosure.bijective_sim_witness_hiding

example : ZKComplete paritySigmaZK :=
  @CryptoClosure.paritySigmaZK_complete

example : ZKSpecialSound paritySigmaZK :=
  @CryptoClosure.paritySigmaZK_special_sound

example : ZKBijectiveSim paritySigmaZK :=
  @CryptoClosure.paritySigmaZK_bijective_sim

example :
    paritySigmaZK.Rel (false, false) (false, false) ∧
    paritySigmaZK.Rel (false, false) (true, true) ∧
    ((false, false) : Bool × Bool) ≠ (true, true) ∧
    (¬ ∃ w, paritySigmaZK.Rel (false, true) w) ∧
    (∀ (D : (Bool × Bool) × (Bool × Bool) → Bool) (c : Bool),
      maskCount (fun r => D (paritySigmaZK.honestTrans (false, false) (false, false) r c)) =
        maskCount (fun z => D (paritySigmaZK.sim (false, false) c z)) ∧
      maskCount (fun r => D (paritySigmaZK.honestTrans (false, false) (true, true) r c)) =
        maskCount (fun z => D (paritySigmaZK.sim (false, false) c z))) :=
  @CryptoClosure.paritySigmaZK_witness_summary

example :
    let revealTrans : Bool × Bool → Bool × Bool := fun w => w
    paritySigmaZK.Rel (false, false) (false, false) ∧
    paritySigmaZK.Rel (false, false) (true, true) ∧
    (revealTrans (false, false)).1 = false ∧
    (revealTrans (true, true)).1 = true :=
  @CryptoClosure.reveal_witness_breaks_zk_wall

example :
    (¬ ∃ w, paritySigmaZK.Rel (false, true) w) ∧
    let forged := paritySigmaZK.sim (false, true) false (false, false)
    paritySigmaZK.verify (false, true) forged.1 false forged.2 = true :=
  @CryptoClosure.predictable_challenge_forges_false_statement_wall

example :
    ∀ {n t : Nat} {Sec Rand Share : Type} {S : ThresholdScheme n t Sec Rand Share},
      ThresholdPrivate S →
    ∀ {C : List (Fin n)}, C.length < t →
    ∀ {P : Sec → Prop} {s₁ s₂ : Sec} (r₁ : Rand), P s₁ → ¬ P s₂ →
    ∀ (cert : Sec × Rand → Prop),
      Becoming.Kernel.Modal.Closed
        (fun a b : Sec × Rand => ∀ i, i ∈ C → S.share a.1 a.2 i = S.share b.1 b.2 i) cert →
      ((∀ u, cert u → P u.1) → ¬ cert (s₁, r₁)) ∧
      ¬ ((∀ u, P u.1 → cert u) ∧ (∀ u, cert u → P u.1)) :=
  @CryptoClosure.coalition_below_threshold_blind

example :
    ∀ {n t : Nat} {Sec Rand Share : Type} {S : ThresholdScheme n t Sec Rand Share},
      ThresholdPrivate S → 2 ≤ t →
    ∀ (i : Fin n) (s₁ s₂ : Sec) (r₁ : Rand),
      ∃ r₂ : Rand, S.share s₁ r₁ i = S.share s₂ r₂ i :=
  @CryptoClosure.no_single_guardian_of_threshold_ge_two

example :
    ∀ {n t : Nat} {Sec Rand Share : Type} {S : ThresholdScheme n t Sec Rand Share},
      ThresholdReconstruct S →
    ∀ {Q : List (Fin n)}, Distinct Q → t ≤ Q.length →
      ∃ rec : (Fin n → Share) → Sec,
        (∀ f g, (∀ i, i ∈ Q → f i = g i) → rec f = rec g) ∧
        (∀ s r, rec (S.share s r) = s) :=
  @CryptoClosure.threshold_collusion_wall

example :
    ThresholdReconstruct xorTwoThreshold ∧
    ThresholdPrivate xorTwoThreshold ∧
    (∀ s r : Bool,
      EndogenousDetectionRace.exchange
        (xorTwoThreshold.share s r ⟨0, by decide⟩)
        (xorTwoThreshold.share s r ⟨1, by decide⟩) = s) :=
  @CryptoClosure.xorTwoThreshold_reconstruct_and_private

example :
    ThresholdReconstruct shamir23Mod5 ∧ ThresholdPrivate shamir23Mod5 :=
  @CryptoClosure.shamir23Mod5_reconstruct_and_private

-- Module 3: ComputationalIndistinguishability (L2, Std 3)

example :
    ∀ {Y : Type} [Fintype Y] {𝒟₁ 𝒟₂ : Set (Y → Bool)}, 𝒟₁ ⊆ 𝒟₂ →
    ∀ {ε : ℝ} {μ ν : FinDist Y}, CompIndist 𝒟₂ ε μ ν → CompIndist 𝒟₁ ε μ ν :=
  @CryptoClosure.compIndist_anti_class

example :
    ∀ {Y : Type} [Fintype Y] {𝒟 : Set (Y → Bool)} {ε₁ ε₂ : ℝ} {μ ρ ν : FinDist Y},
      CompIndist 𝒟 ε₁ μ ρ → CompIndist 𝒟 ε₂ ρ ν → CompIndist 𝒟 (ε₁ + ε₂) μ ν :=
  @CryptoClosure.compIndist_triangle

example :
    ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y)
      {𝒟 : Set (X → Bool)} {𝒟' : Set (Y → Bool)},
      (∀ D ∈ 𝒟', (fun x => D (f x)) ∈ 𝒟) →
    ∀ {ε : ℝ} {μ ν : FinDist X},
      CompIndist 𝒟 ε μ ν → CompIndist 𝒟' ε (pushforward f μ) (pushforward f ν) :=
  @CryptoClosure.compIndist_postprocess

example :
    ∀ {Y : Type} [Fintype Y] (μ ν : FinDist Y) (D : Y → Bool),
      distAdv μ ν D ≤ tvDist μ ν :=
  @CryptoClosure.distAdv_le_tvDist

example :
    ∀ {Y : Type} [Fintype Y] (μ ν : FinDist Y) (D : Y → Bool),
      distAdv μ ν D ≤
        (OperationalSpace.Models.ClassicalL2.classicalBaseNormSpace Y).baseDist
          (OperationalSpace.Models.ClassicalL2.finDistToState μ).val
          (OperationalSpace.Models.ClassicalL2.finDistToState ν).val :=
  @CryptoClosure.distAdv_le_baseDist

example :
    ∀ {Y : Type} [Fintype Y] (μ ν : FinDist Y),
      distAdv μ ν (optimalDistinguisher μ ν) = tvDist μ ν :=
  @CryptoClosure.distAdv_optimalDistinguisher_eq_tvDist

example :
    ∀ {Y : Type} [Fintype Y] (ε : ℝ) (μ ν : FinDist Y),
      CompIndist Set.univ ε μ ν ↔ tvDist μ ν ≤ ε :=
  @CryptoClosure.unbounded_compIndist_iff_tvDist_le

example :
    ∀ {n : ℕ} (hn : 1 ≤ n),
      tvDist (parityDist n hn false) (parityDist n hn true) = 1 :=
  @CryptoClosure.tvDist_parityDist_eq_one

example :
    ∀ {n : ℕ} (hn : 1 ≤ n),
      tvDist (parityDist n hn false) (parityDist n hn true) = 1 ∧
      CompIndist (QueryBounded n (n - 1)) 0 (parityDist n hn false) (parityDist n hn true) ∧
      (bitParity ∈ QueryBounded n n ∧
        distAdv (parityDist n hn false) (parityDist n hn true) bitParity = 1) :=
  @CryptoClosure.parity_steganography_wall

example :
    ∀ (n : ℕ), PerfectBinding (parityBoundedCommit n) :=
  @CryptoClosure.parityBoundedCommit_perfectBinding

example :
    ∀ (n : ℕ),
      PerfectBinding (parityBoundedCommit n) ∧
      CompHiding (parityBoundedCommit n) (QueryBounded (n + 1) n) 0 ∧
      tvDist (commitDist (parityBoundedCommit n) false)
             (commitDist (parityBoundedCommit n) true) = 1 ∧
      ¬ PerfectHiding (parityBoundedCommit n) :=
  @CryptoClosure.bounded_hiding_and_perfect_binding_coexist

-- Module 4: ThresholdAndAPSBridge (L2, Std 3)

example :
    ∀ {R Y : Type} [Fintype R] [Nonempty R] [Fintype Y] (f g : R → Y) (fwd inv : R → R),
      (∀ r, inv (fwd r) = r) → (∀ r, fwd (inv r) = r) → (∀ r, f r = g (fwd r)) →
      pushforward f (unifDist R) = pushforward g (unifDist R) ∧
      tvDist (pushforward f (unifDist R)) (pushforward g (unifDist R)) = 0 :=
  @CryptoClosure.pushforward_unifDist_eq_of_bij

example :
    ∀ {Stmt Wit Rand Chal Comm Resp : Type} [Fintype Rand] [Nonempty Rand]
      [Fintype Comm] [Fintype Resp] {Z : SigmaZK Stmt Wit Rand Chal Comm Resp},
      ZKBijectiveSim Z →
    ∀ {x : Stmt} {w : Wit} (c : Chal), Z.Rel x w →
      pushforward (fun r => Z.honestTrans x w r c) (unifDist Rand) =
        pushforward (fun z => Z.sim x c z) (unifDist Rand) ∧
      tvDist (pushforward (fun r => Z.honestTrans x w r c) (unifDist Rand))
             (pushforward (fun z => Z.sim x c z) (unifDist Rand)) = 0 ∧
      CompIndist Set.univ 0
        (pushforward (fun r => Z.honestTrans x w r c) (unifDist Rand))
        (pushforward (fun z => Z.sim x c z) (unifDist Rand)) :=
  @CryptoClosure.zk_bijective_sim_tv_zero

example :
    ∀ (c : Bool),
      tvDist (pushforward (fun r => paritySigmaZK.honestTrans (false, false) (false, false) r c)
                (unifDist (Bool × Bool)))
             (pushforward (fun z => paritySigmaZK.sim (false, false) c z)
                (unifDist (Bool × Bool))) = 0 ∧
      tvDist (pushforward (fun r => paritySigmaZK.honestTrans (false, false) (false, false) r c)
                (unifDist (Bool × Bool)))
             (pushforward (fun r => paritySigmaZK.honestTrans (false, false) (true, true) r c)
                (unifDist (Bool × Bool))) = 0 :=
  @CryptoClosure.paritySigmaZK_tv_zero_witness

example :
    ∀ {F : Type} [Field F] {n t : ℕ}, 1 ≤ t →
    ∀ (α : Fin n → F), Function.Injective α →
    ∀ (Q : Finset (Fin n)), t ≤ Q.card →
      ∃ Q' : Finset (Fin n), Q' ⊆ Q ∧ Q'.card = t ∧
        ∀ (s : F) (coeffs : Fin (t - 1) → F),
          (Lagrange.interpolate Q' α (shamirShare α s coeffs)).eval 0 = s :=
  @CryptoClosure.shamir_lagrange_reconstruct

example :
    ∀ {F : Type} [Field F] [Fintype F] {n t : ℕ} (α : Fin n → F),
      (∀ i, α i ≠ 0) →
    ∀ (C : Finset (Fin n)), C.card < t →
    ∀ (s₁ s₂ : F),
      coalitionShareDist (t := t) α C s₁ = coalitionShareDist (t := t) α C s₂ ∧
      tvDist (coalitionShareDist (t := t) α C s₁) (coalitionShareDist (t := t) α C s₂) = 0 ∧
      CompIndist Set.univ 0
        (coalitionShareDist (t := t) α C s₁) (coalitionShareDist (t := t) α C s₂) :=
  @CryptoClosure.shamir_lt_t_privacy_tv_zero

example :
    ∀ {F : Type} [Field F] [Fintype F] (α : Fin 3 → F),
      Function.Injective α → (∀ i, α i ≠ 0) →
    ∀ (P : ConstructiveSynthesis.APS.GuardedCommons3Spec),
      (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) →
      (∀ (i : Fin 3) (s₁ s₂ : F),
        tvDist (coalitionShareDist (t := 2) α {i} s₁)
               (coalitionShareDist (t := 2) α {i} s₂) = 0) ∧
      (∀ Q : Finset (Fin 3), 2 ≤ Q.card →
        ∃ Q' ⊆ Q, Q'.card = 2 ∧
          ∀ (s : F) (coeffs : Fin 1 → F),
            (Lagrange.interpolate Q' α (shamirShare (t := 2) α s coeffs)).eval 0 = s) ∧
      (ConstructiveSynthesis.APS.gc3CoopVec P ∈
          ConstructiveSynthesis.APS.SelfGenSet (ConstructiveSynthesis.APS.gc3Game P) 2 ∧
        ∃ σ V, V [] = ConstructiveSynthesis.APS.gc3CoopVec P ∧
          ConstructiveSynthesis.APS.IsOnePeriodCoalitionPPE
            (ConstructiveSynthesis.APS.gc3Game P) 2 σ V) :=
  @CryptoClosure.threshold_witness_preserves_aps_self_generation

example :
    ∀ {F : Type} [Field F] [Fintype F] {n t : ℕ}, 1 ≤ t →
    ∀ (α : Fin n → F), Function.Injective α →
    ∀ (Q : Finset (Fin n)), t ≤ Q.card →
    ∀ (P : ConstructiveSynthesis.APS.GuardedCommons2Spec),
      P.δ * (1 - P.γ) < (1 - P.δ) * P.g →
      (∃ Q' ⊆ Q, Q'.card = t ∧
        ∀ (s : F) (coeffs : Fin (t - 1) → F),
          (Lagrange.interpolate Q' α (shamirShare α s coeffs)).eval 0 = s) ∧
      (∀ v ∈ ConstructiveSynthesis.APS.SelfGenSet (ConstructiveSynthesis.APS.gc2Game P) 1,
        v.1 0 + v.1 1 < 2) ∧
      ConstructiveSynthesis.APS.gc2CoopVec P ∉
        ConstructiveSynthesis.APS.SelfGenSet (ConstructiveSynthesis.APS.gc2Game P) 1 :=
  @CryptoClosure.threshold_collusion_destroys_aps_cooperation

example :
    ∀ {n : ℕ} (hn : 1 ≤ n) {Obs : Type} [Fintype Obs]
      (q : (Fin n → Bool) → Obs) (S : Finset (Fin n)),
      S.card ≤ n - 1 →
      (∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → q x = q y) →
      tvDist (parityDist n hn false) (parityDist n hn true) = 1 ∧
      let P₀ : Unit → FinDist Obs := fun _ => pushforward q (parityDist n hn false)
      let P₁ : Unit → FinDist Obs := fun _ => pushforward q (parityDist n hn true)
      ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ = 0 ∧
      ∀ (test : ConstructiveSynthesis.WaldChernoff.SeqTest Unit Obs) (T : ℕ),
        ConstructiveSynthesis.WaldChernoff.alarmProb P₀ test [] T +
          (1 - ConstructiveSynthesis.WaldChernoff.alarmProb P₁ test [] T) = 1 :=
  @CryptoClosure.budget_blind_projection_wald_chernoff_wall

-- Module 5: Root Synthesis & Firewalls 1-2 (L2, Std 3)

example :
    ∀ (T : Nat) (ε : ℝ), 0 ≤ ε → ε < 1 →
    ∀ (cert : (Nat → ℝ) → Prop),
      Becoming.Kernel.Modal.Closed
        (fun a b => auditPrefix T a = auditPrefix T b) cert →
      ¬ ((∀ tr, (∀ t, tr t ≤ ε) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t ≤ ε)) :=
  @CryptoClosure.finite_crypto_audit_prefix_cannot_certify_eternal_security

example :
    ∀ (T : Nat) (ε : ℝ), 0 ≤ ε → ε < 1 →
    ∀ (refutes : List ℝ → Bool),
      (∀ tr, (∀ t, tr t ≤ ε) → refutes (auditPrefix T tr) = false) →
      refutes (auditPrefix T (delayedBreachTrace T (0 : ℝ) 1)) = false ∧
      ε < delayedBreachTrace T (0 : ℝ) 1 (T + 1) :=
  @CryptoClosure.sound_crypto_prefix_monitor_passes_delayed_breach

example :
    ∀ {D V : Type} (cryptoLaw : D → Prop),
      Becoming.Kernel.Modal.ParamIndep (fun (d : D) (_ : V) => cryptoLaw d) :=
  @CryptoClosure.crypto_verifiability_paramIndep

example :
    ∀ {D V : Type} (cryptoLaw : D → Prop),
      Becoming.Kernel.Modal.ParamIndep (fun (d : D) (_ : V) => cryptoLaw d) →
    ∀ {d₀ : D}, cryptoLaw d₀ →
    ∀ (NormativeWorth : V → Prop) {v₀ : V}, ¬ NormativeWorth v₀ →
      ¬ (∀ (d : D) (v : V), cryptoLaw d → NormativeWorth v) :=
  @CryptoClosure.crypto_verifiability_not_entails_normative_worth

example :
    ∀ {D V : Type} (cryptoLaw : D → Prop),
      Becoming.Kernel.Modal.ParamIndep (fun (d : D) (_ : V) => cryptoLaw d) →
    ∀ {d₀ : D}, cryptoLaw d₀ →
    ∀ (NormativeWorth : D → V → Prop) {v₀ : V}, ¬ NormativeWorth d₀ v₀ →
      ¬ (∀ (d : D) (v : V), cryptoLaw d → NormativeWorth d v) :=
  @CryptoClosure.crypto_verifiability_not_entails_normative_worth_dep

example :
    CryptoVerifiedSpec 3 ∧
    ¬ (∀ (n : Nat) (worth : Bool), CryptoVerifiedSpec n → worth = true) :=
  @CryptoClosure.crypto_verifiability_firewall_concrete_witness

example :
    (tvDist (parityDist 4 (by decide) false) (parityDist 4 (by decide) true) = 1 ∧
     CompIndist (QueryBounded 4 3) 0 (parityDist 4 (by decide) false) (parityDist 4 (by decide) true) ∧
     distAdv (parityDist 4 (by decide) false) (parityDist 4 (by decide) true) bitParity = 1) ∧
    ((∀ S : CommitScheme Bool Bool Bool, ¬ (PerfectHiding S ∧ PerfectBinding S)) ∧
     (PerfectBinding (parityBoundedCommit 3) ∧
      CompHiding (parityBoundedCommit 3) (QueryBounded 4 3) 0) ∧
     listNatBindingCommit.verify
       (listNatBindingCommit.commit
         (PremiseRecognition.tracePrefix
           (PremiseRecognition.upStreamOf (fun s => s.sub)
             (SeamLoop.rawDrainOrbit SeamLoop.sharedFacadePlant (PerformativeRecognition.initPlant 6))) 1) ())
       [6, 6] () = false) ∧
    (ZKComplete paritySigmaZK ∧ ZKSpecialSound paritySigmaZK ∧ ZKBijectiveSim paritySigmaZK ∧
     (∀ c : Bool,
       tvDist (pushforward (fun r => paritySigmaZK.honestTrans (false, false) (false, false) r c)
                (unifDist (Bool × Bool)))
              (pushforward (fun z => paritySigmaZK.sim (false, false) c z)
                (unifDist (Bool × Bool))) = 0) ∧
     (∀ (i : Fin 3) (s₁ s₂ : ZMod 5),
       tvDist (@coalitionShareDist (ZMod 5) zmod5Field _ 3 2 zmod5Points {i} s₁)
              (@coalitionShareDist (ZMod 5) zmod5Field _ 3 2 zmod5Points {i} s₂) = 0) ∧
     ConstructiveSynthesis.APS.gc3CoopVec ConstructiveSynthesis.APS.gc3WitnessAbove ∈
       ConstructiveSynthesis.APS.SelfGenSet
         (ConstructiveSynthesis.APS.gc3Game ConstructiveSynthesis.APS.gc3WitnessAbove) 2 ∧
     ConstructiveSynthesis.APS.gc2CoopVec ConstructiveSynthesis.APS.gc2WitnessBelow ∉
       ConstructiveSynthesis.APS.SelfGenSet
         (ConstructiveSynthesis.APS.gc2Game ConstructiveSynthesis.APS.gc2WitnessBelow) 1) ∧
    ((∀ (T : Nat) (cert : (Nat → ℝ) → Prop),
       Becoming.Kernel.Modal.Closed (fun a b => auditPrefix T a = auditPrefix T b) cert →
       ¬ ((∀ tr, (∀ t, tr t ≤ (1 / 2 : ℝ)) → cert tr) ∧
          (∀ tr, cert tr → ∀ t, tr t ≤ (1 / 2 : ℝ)))) ∧
     ¬ (∀ (n : Nat) (worth : Bool), CryptoVerifiedSpec n → worth = true)) :=
  @CryptoClosure.crypto_closure_master_theorem
