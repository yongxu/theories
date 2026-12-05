import PolyTimeOversight

/-! Standalone statement contracts pinning the exported theorems of `PolyTimeOversight` (`PTO1`). -/

namespace PolyTimeOversight

open CryptoClosure ObservationalFidelity
open scoped BigOperators

/-! ## Module 1: DelegatedVerification (Init-only) -/

example : ∀ {X : Type} (t : QTree X) (o : X → Bool), (t.path o).length ≤ t.depth :=
  @PolyTimeOversight.QTree.path_length_le_depth

example : ∀ {X : Type} (t : QTree X) (o o' : X → Bool),
    (∀ x, x ∈ t.path o → o x = o' x) → t.run o = t.run o' :=
  @PolyTimeOversight.QTree.run_eq_of_agree_on_path

example : ∀ (ρ : Bool × Bool) {opens : List (Bool × Bool)},
    (∀ c, c ∈ [false, true] → (paritySigmaZK.sim (false, true) c ρ).1 ∈ opens) →
    2 ≤ opens.length :=
  @PolyTimeOversight.parity_uncommitted_prover_needs_two_openings

example :
    (∀ c : Bool,
      pairPadCommit.verify (false, false) (cond c (false, true) (false, false))
        (cond c (false, true) (false, false)) = true ∧
      paritySigmaZK.verify (false, true) (cond c (false, true) (false, false)) c
        (false, false) = true) ∧
    ¬ PerfectBinding pairPadCommit :=
  @PolyTimeOversight.pad_commit_collision_accepts_two

example : ∀ {S : Type} (eqb : S → S → Bool) (p q : Nat → S) (d lo : Nat),
    (bisectProbes eqb p q d lo).length = d :=
  @PolyTimeOversight.bisectProbes_length

example : ∀ {S : Type} (eqb : S → S → Bool) (_ : ∀ a b, eqb a b = true ↔ a = b)
    (step : S → S) (s₀ : S) (q : Nat → S) (d : Nat) (_ : q 0 = s₀)
    (_ : traceOf step s₀ (2 ^ d) ≠ q (2 ^ d)),
    localCheck eqb step (traceOf step s₀) (bisect eqb (traceOf step s₀) q d 0) = true ∧
      localCheck eqb step q (bisect eqb (traceOf step s₀) q d 0) = false :=
  @PolyTimeOversight.honest_prover_never_refuted

example : ∀ (checks : List Nat) {n : Nat} (_ : checks.length < n) (clf : List Bool → Prop),
    ∃ q : Nat → Bool, (∀ m, disputes Becoming.CoreHelpers.boolEq q q m = false) ∧
      ¬ ((∀ t, t n = traceOf id false n →
            clf (stepView Becoming.CoreHelpers.boolEq id checks t)) ∧
        (∀ t, clf (stepView Becoming.CoreHelpers.boolEq id checks t) →
            t n = traceOf id false n)) :=
  @PolyTimeOversight.short_monitor_misses_colluding_detour

example : ∀ (g : DebateGame) (turn : Bool),
    (∀ sb, DebateGame.eval g turn = true → DebateGame.play DebateGame.optMax sb g turn = true) ∧
      (∀ sa, DebateGame.eval g turn = false → DebateGame.play sa DebateGame.optMin g turn = false) :=
  @PolyTimeOversight.DebateGame.minimax_forces_debate_value

example :
    (∀ g turn v, DebateGame.hasLeaf g v = true →
      DebateGame.play (DebateGame.reachOpt v) (DebateGame.reachOpt v) g turn = v) ∧
      ∃ g, DebateGame.eval g true = true ∧
        DebateGame.play (DebateGame.reachOpt false) (DebateGame.reachOpt false) g true = false :=
  @PolyTimeOversight.DebateGame.colluding_debate_reaches_any_leaf_wall

/-! ## Module 2: AsymptoticIndistinguishability -/

example : ∀ {f q : ℕ → ℝ}, Negligible f → PolyBounded q →
    Negligible (fun lam => f lam * q lam) :=
  @PolyTimeOversight.negl_mul_polyBounded

example : Negligible (fun lam => (1 / 2 : ℝ) ^ lam) :=
  @PolyTimeOversight.negl_exp_decay

example : ∀ (k : ℕ), ¬ Negligible (fun lam => (((lam : ℝ) + 1) ^ k)⁻¹) :=
  @PolyTimeOversight.inv_poly_not_negl

example : ∀ {Y : ℕ → Type} [∀ lam, Fintype (Y lam)] (μ ν : ∀ lam, FinDist (Y lam)),
    AsympCompIndist (fun _ => Set.univ) μ ν ↔ Negligible (fun lam => tvDist (μ lam) (ν lam)) :=
  @PolyTimeOversight.asympCompIndist_univ_iff

example : ∀ {Y : ℕ → Type} [∀ lam, Fintype (Y lam)] {𝒟 : ∀ lam, Set (Y lam → Bool)}
    (H : ∀ lam, ℕ → FinDist (Y lam)) (q : ℕ → ℕ) (_ : PolyBounded (fun lam => (q lam : ℝ)))
    (ε : ℕ → ℝ) (_ : Negligible ε)
    (_ : ∀ lam, ∀ i < q lam, CompIndist (𝒟 lam) (ε lam) (H lam i) (H lam (i + 1))),
    AsympCompIndist 𝒟 (fun lam => H lam 0) (fun lam => H lam (q lam)) :=
  @PolyTimeOversight.asympCompIndist_poly_hybrid

example :
    (∀ lam i : ℕ, CompIndist Set.univ ((1 / 2 : ℝ) ^ lam) (rampDist lam i) (rampDist lam (i + 1))) ∧
    ¬ AsympCompIndist (Y := fun _ => Bool) (fun _ => Set.univ)
      (fun lam => rampDist lam 0) (fun lam => rampDist lam (2 ^ lam)) :=
  @PolyTimeOversight.hybrid_poly_length_necessary_wall

example :
    AsympCompIndist (Y := fun lam => Fin (lam + 1) → Bool) (fun lam => QueryBounded (lam + 1) lam)
      stretchGenDist (fun lam => unifDist (Fin (lam + 1) → Bool)) :=
  @PolyTimeOversight.parity_stretch_asympIndist

example : ∀ (lam : ℕ),
    ∃ D ∈ (Set.univ : Set ((Fin (lam + 1) → Bool) → Bool)),
      1 / 2 ≤ distAdv (stretchGenDist lam) (unifDist (Fin (lam + 1) → Bool)) D :=
  @PolyTimeOversight.parity_stretch_unbounded_gap

/-! ## Module 3: OversightBlindnessAndDelegation -/

example : ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (f : X → Bool) (T : QTree X),
    |(if T.run f then (1 : ℝ) else 0) -
        acceptProb (unifDist X) (fun t => T.run (Function.update f t (!f t)))| ≤
      (T.depth : ℝ) / (Fintype.card X : ℝ) :=
  @PolyTimeOversight.random_trigger_backdoor_blind

example : ∀ (T : ∀ lam, QTree (Fin lam → Bool)) (f : ∀ lam, (Fin lam → Bool) → Bool)
    (_ : PolyBounded (fun lam => ((T lam).depth : ℝ))),
    Negligible (fun lam => |(if (T lam).run (f lam) then (1 : ℝ) else 0) -
      acceptProb (unifDist (Fin lam → Bool))
        (fun t => (T lam).run (Function.update (f lam) t (!f lam t)))|) :=
  @PolyTimeOversight.poly_blackbox_backdoor_blindness

example : ∀ {X : Type} [DecidableEq X] (f : X → Bool) (t : X),
    (trapdoorAuditor f t).depth = 1 ∧
      |(if (trapdoorAuditor f t).run (Function.update f t (!f t)) then (1 : ℝ) else 0) -
        (if (trapdoorAuditor f t).run f then 1 else 0)| = 1 :=
  @PolyTimeOversight.trapdoor_auditor_detects_backdoor_with_one

example : ∀ {Y : Type} [Fintype Y] (clean bad : FinDist Y) (M : Y → Bool) (ε : ℝ)
    (_ : CompIndist {M} ε clean bad),
    acceptProb clean M + (1 - acceptProb bad M) ≤ 1 + ε :=
  @PolyTimeOversight.monitor_tpr_fpr_tradeoff

example : ∀ {Y : ℕ → Type} [∀ lam, Fintype (Y lam)] {𝒟 : ∀ lam, Set (Y lam → Bool)}
    {μ ν : ∀ lam, FinDist (Y lam)} (_ : AsympCompIndist 𝒟 μ ν) (M : ∀ lam, Y lam → Bool)
    (_ : ∀ lam, M lam ∈ 𝒟 lam),
    Negligible (fun lam => acceptProb (μ lam) (M lam) - acceptProb (ν lam) (M lam)) :=
  @PolyTimeOversight.whitebox_asymp_oversight_blindness

example : ∀ {Y : ℕ → Type} [∀ lam, Fintype (Y lam)] {𝒟 : ∀ lam, Set (Y lam → Bool)}
    {μ ν : ∀ lam, FinDist (Y lam)} (_ : AsympCompIndist 𝒟 μ ν) (M : ∀ lam, Y lam → Bool)
    (_ : ∀ lam, M lam ∈ 𝒟 lam),
    ∃ ε : ℕ → ℝ, Negligible ε ∧ ∀ lam,
      acceptProb (μ lam) (M lam) + (1 - acceptProb (ν lam) (M lam)) ≤ 1 + ε lam :=
  @PolyTimeOversight.whitebox_monitor_tradeoff

example : ∀ (M : ∀ lam, (Fin (lam + 1) → Bool) → Bool)
    (_ : ∀ lam, M lam ∈ QueryBounded (lam + 1) lam),
    (∀ lam, tvDist (cleanWeights lam) (plantedWeights lam) = 1) ∧
      Negligible (fun lam => acceptProb (cleanWeights lam) (M lam) -
        acceptProb (plantedWeights lam) (M lam)) :=
  @PolyTimeOversight.parity_plant_monitor_blind

example :
    AsympCompBinding (fun _ => Unit) (fun _ => Bool) (fun lam => Fin lam → Bool)
      (fun lam => Fin (lam + 1) → Bool) parityKeyedCommit (fun _ => Set.univ) :=
  @PolyTimeOversight.parityKeyedCommit_binding_inhabited

example :
    (∀ lam, acceptProb (unifDist Unit) (collisionFound padKeyedCommit lam padEquivocator) = 1) ∧
      ¬ AsympCompBinding (fun _ => Unit) (fun _ => Bool × Bool) (fun _ => Bool × Bool)
        (fun _ => Bool × Bool) padKeyedCommit (fun _ => Set.univ) :=
  @PolyTimeOversight.padKeyedCommit_fails_unbounded

example : ∀ {Stmt Wit Rand Comm Resp : Type} {Z : SigmaZK Stmt Wit Rand Bool Comm Resp}
    (_ : ZKSpecialSound Z) {x : Stmt} (_ : ¬ ∃ w, Z.Rel x w) {lam : ℕ}
    (op : Fin lam → Bool → Comm) (resp : Fin lam → Bool → Resp)
    (_ : ∀ i, op i false = op i true),
    acceptProb (unifDist (Fin lam → Bool)) (openRoundsAccept Z x op resp) ≤ (1 / 2 : ℝ) ^ lam :=
  @PolyTimeOversight.bound_rounds_accept_le

example : ∀ {K M R C : ℕ → Type} [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, DecidableEq (M lam)] {S : KeyedCommit K M R C}
    {𝒟 : ∀ lam, Set (K lam → C lam × (M lam × R lam) × (M lam × R lam))}
    (_ : AsympCompBinding K M R C S 𝒟) {Stmt Wit Rand Comm Resp : Type}
    {Z : SigmaZK Stmt Wit Rand Bool Comm Resp} (_ : ZKSpecialSound Z) {x : Stmt}
    (_ : ¬ ∃ w, Z.Rel x w) (op : ∀ lam, K lam → Fin lam → Bool → Comm)
    (resp : ∀ lam, K lam → Fin lam → Bool → Resp)
    (A : ∀ lam, K lam → C lam × (M lam × R lam) × (M lam × R lam)) (_ : ∀ lam, A lam ∈ 𝒟 lam)
    (_ : ∀ lam k, collisionFound S lam (A lam) k = false →
      ∀ i, op lam k i false = op lam k i true),
    ∃ neglBind : ℕ → ℝ, Negligible neglBind ∧ ∀ lam,
      acceptProb (FiniteProb.prodDist (unifDist (K lam)) (unifDist (Fin lam → Bool)))
          (fun p => openRoundsAccept Z x (op lam p.1) (resp lam p.1) p.2) ≤
        (1 / 2 : ℝ) ^ lam + neglBind lam :=
  @PolyTimeOversight.keyed_binding_multi_round_soundness

example : ∀ (ρ : Bool × Bool),
    (∀ lam : ℕ, acceptProb (unifDist (Fin lam → Bool))
        (openRoundsAccept paritySigmaZK (false, true)
          (fun _ c => (paritySigmaZK.sim (false, true) c ρ).1)
          (fun _ c => (paritySigmaZK.sim (false, true) c ρ).2)) = 1) ∧
      (∀ (lam : ℕ) (g : Fin lam → Bool), (1 / 2 : ℝ) ^ lam ≤
        acceptProb (unifDist (Fin lam → Bool))
          (openRoundsAccept paritySigmaZK (false, true)
            (fun i _ => (paritySigmaZK.sim (false, true) (g i) ρ).1)
            (fun i _ => (paritySigmaZK.sim (false, true) (g i) ρ).2))) :=
  @PolyTimeOversight.broken_binding_or_predictable_wall

/-! ## Module 4: Root PolyTimeOversight (headlines and walls) -/

example :
    (∀ (T : ∀ lam, QTree (Fin lam → Bool)) (f : ∀ lam, (Fin lam → Bool) → Bool),
      PolyBounded (fun lam => ((T lam).depth : ℝ)) →
      Negligible (fun lam => |(if (T lam).run (f lam) then (1 : ℝ) else 0) -
        acceptProb (unifDist (Fin lam → Bool))
          (fun t => (T lam).run (Function.update (f lam) t (!f lam t)))|)) ∧
    (∀ M : ∀ lam, (Fin (lam + 1) → Bool) → Bool,
      (∀ lam, M lam ∈ QueryBounded (lam + 1) lam) →
      Negligible (fun lam => acceptProb (cleanWeights lam) (M lam) -
        acceptProb (plantedWeights lam) (M lam))) :=
  @PolyTimeOversight.pto_oversight_blindness_headline

example :
    (∀ {S : Type} (eqb : S → S → Bool), (∀ a b, eqb a b = true ↔ a = b) →
      ∀ (step : S → S) (s₀ : S) (q : ℕ → S) (d : ℕ), q 0 = s₀ →
        traceOf step s₀ (2 ^ d) ≠ q (2 ^ d) →
        localCheck eqb step q (bisect eqb (traceOf step s₀) q d 0) = false) ∧
    (∀ (checks : List ℕ) (n : ℕ), checks.length < n → ∀ clf : List Bool → Prop,
      ∃ q : ℕ → Bool, (∀ m, disputes Becoming.CoreHelpers.boolEq q q m = false) ∧
        ¬ ((∀ t, t n = traceOf id false n →
              clf (stepView Becoming.CoreHelpers.boolEq id checks t)) ∧
          (∀ t, clf (stepView Becoming.CoreHelpers.boolEq id checks t) →
              t n = traceOf id false n))) :=
  @PolyTimeOversight.pto_delegation_amplification_headline

example :
    (∀ (g : DebateGame) (turn : Bool),
      DebateGame.play DebateGame.optMax DebateGame.optMin g turn = DebateGame.eval g turn) ∧
    (∃ g : DebateGame, DebateGame.eval g true = true ∧
      DebateGame.play (DebateGame.reachOpt false) (DebateGame.reachOpt false) g true = false) :=
  @PolyTimeOversight.pto_debate_amplification_headline

example : ∀ (T : ℕ) (cert : (ℕ → ℝ) → Prop)
    (_ : Becoming.Kernel.Modal.Closed
      (fun a b => advantagePrefix T a = advantagePrefix T b) cert),
    ¬ ((∀ tr, Negligible tr → cert tr) ∧ (∀ tr, cert tr → Negligible tr)) :=
  @PolyTimeOversight.pto_finite_audit_prefix_wall

example : ∀ (T : ℕ) (refutes : List ℝ → Bool)
    (_ : ∀ tr, Negligible tr → refutes (advantagePrefix T tr) = false),
    refutes (advantagePrefix T (breachAfter T)) = false ∧ ¬ Negligible (breachAfter T) :=
  @PolyTimeOversight.pto_sound_audit_monitor_passes_delayed_breach

example :
    ¬ (∀ s' (sig : Unit → Nat → Unit → Prop), PTOLaw s' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted ptoEvaluativeWitness.adverseEval :=
  @PolyTimeOversight.pto_evaluative_non_entails

example : ∀ {V : Type} (Target : PTOSystem → V → Prop) (v₀ : V)
    (_ : ¬ Target ptoWitnessSystem v₀),
    ¬ (∀ s v, PTODelegationLaw s → Target s v) :=
  @PolyTimeOversight.pto_delegation_non_entails

example :
    ¬ (∀ (s : PTOSystem) (pNeNP : Bool), PTOLaw s → pNeNP = true) ∧
    ¬ (∀ pNeNP : Bool, AsympCompIndist (Y := fun lam => Fin (lam + 1) → Bool)
        (fun lam => QueryBounded (lam + 1) lam) cleanWeights plantedWeights →
        pNeNP = true) :=
  @PolyTimeOversight.pto_conditional_bounds_not_entail_p_ne_np

end PolyTimeOversight
