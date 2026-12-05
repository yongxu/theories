import ComplexityBarriers

/-! CB1 headline contracts. Each type is checked against its named declaration
in a separate compilation after the package has been built. -/

open Becoming Becoming.Kernel.Modal ProjectionAudit ComplexityBarriers

example : ∃ L : Language, InEXP emptyOracle L ∧ ¬ InP emptyOracle L :=
  @ComplexityBarriers.time_hierarchy_P_strict_subset_EXP

example : ∀ (O : Oracle) (L : Language) (_ : InNP O L),
    InEXP O L :=
  @ComplexityBarriers.inNP_imp_inEXP

example : ∀ (O : Oracle) (L : BitString → Bool) (_ : InP O L),
    InNP O L :=
  @ComplexityBarriers.inP_imp_inNP

example : ∀ (O : Oracle) (L : BitString → Bool) (_ : InP O L),
    InEXP O L :=
  @ComplexityBarriers.inP_imp_inEXP

example : ¬ InP emptyOracle diagonalLanguage :=
  @ComplexityBarriers.diagonalLanguage_not_inP

example : InEXP emptyOracle diagonalLanguage :=
  @ComplexityBarriers.diagonalLanguage_inEXP

example : ∃ A : Oracle, ∀ L, InNP A L ↔ InP A L :=
  @ComplexityBarriers.bgs_oracle_collapse

example : ∃ B : Oracle, ∃ L, InNP B L ∧ ¬ InP B L :=
  @ComplexityBarriers.bgs_oracle_separation

example : ∀ {Law : Unit → Oracle → Prop}
    (_ : Becoming.Kernel.Modal.ParamIndep Law) {O : Oracle} (_ : Law () O),
    (¬ ∀ d A, Law d A → OracleEquality A) ∧ (¬ ∀ d A, Law d A → ¬ OracleEquality A) :=
  @ComplexityBarriers.relativization_firewall_cannot_settle_P_vs_NP

example : ∀ (ψ : BitString → BitString → Bool),
    (fun D : Prop => (¬ ∀ O, (¬ D) → OracleEquality O) ∧ (¬ ∀ O, (¬ D) → ¬ OracleEquality O))
      (Becoming.Kernel.Diagonal.Says Eq ψ (Becoming.Kernel.Diagonal.gap Bool.not ψ)) :=
  @ComplexityBarriers.diagonal_relativization_firewall

example : ∀ {n : ℕ} (cs : BoolCSP n) (_ : ConstantValid false cs),
    constantValidSolve cs = true ↔ SatBoolCSP cs :=
  @ComplexityBarriers.zeroValid_sat_trivial

example : ∀ {n : ℕ} (cs : BoolCSP n) (_ : ConstantValid true cs),
    constantValidSolve cs = true ↔ SatBoolCSP cs :=
  @ComplexityBarriers.oneValid_sat_trivial

example : ∀ {n : Nat} (rs : List (Gaussian.Row n)),
    affineSolve rs = true ↔ Gaussian.Sat (List.finRange n) rs :=
  @ComplexityBarriers.affineSolve_iff_sat

example : ∀ {n : Nat} (rs : List (Gaussian.Row n)),
    (Gaussian.run (List.finRange n) rs).2 ≤ n * (rs.length * (n + 3)) + rs.length :=
  @ComplexityBarriers.affineSolve_work_bound

example : ∀ {n : Nat} (rs : List (Vector Bool n × Bool)),
    affineMatrixSolve rs = true ↔
      ∃ v, ∀ r ∈ rs, boolField.value (List.finRange n) (affineMatrixRow r) v = r.2 :=
  @ComplexityBarriers.affineMatrixSolve_iff_sat

example : ∀ {n : Nat} (cs : List (HornClause n)),
    hornSolve cs = true ↔ HornSat cs :=
  @ComplexityBarriers.hornSolve_iff_sat

example : ∀ {n : Nat} (cs : List (HornClause n)),
    (HornPropagation.run cs (n+1) ∅).2 ≤ n * cs.length + cs.length :=
  @ComplexityBarriers.hornSolve_clause_inspections

example : ∀ {n : Nat} (cs : List (HornClause n)),
    dualHornSolve cs = true ↔ ∃ v, ∀ c ∈ cs, dualHornHolds c v :=
  @ComplexityBarriers.dualHornSolve_iff_sat

example : ∀ {n : Nat} (m : TwoSAT.Matrix n),
    twoSatSolve m = true ↔ ∃ v, TwoSAT.Satisfies m v :=
  @ComplexityBarriers.twoSatSolve_iff_sat

example : ∀ {n : Nat} (m : TwoSAT.Matrix n),
    (twoSatRun m).2 ≤ (2*n)^2 + (2*n)^3 + n :=
  @ComplexityBarriers.twoSatSolve_steps

example : ∀ {F : Type} (Fd : DiscreteField F),
    IsMaltsev (fun a => fieldAffineOp Fd (a 0) (a 1) (a 2)) :=
  @ComplexityBarriers.fieldAffineOp_isMaltsev

example : ∀ {n : Nat} (xs : List (Fin n)) (r : ParityConstraint (Fin n)),
    IsMaltsev boolXor3 ∧ PreservesRel boolXor3 (fun v => r.value xs v = r.odd) :=
  @ComplexityBarriers.f2_parity_preserved_by_xor3

example : ∀ {n : Nat} {Q : Type*}
    (a : Becoming.StandpointReports.Answers n Q) (g : Bipartite.Graph n)
    (_ : ∀ i j, g i j = true ↔ Becoming.StandpointReports.Conflict a i j),
    (twoColorSolve g).2 ≤ n * n ∧
    ((twoColorSolve g).1 = true ↔ ∃ c : Fin n → Bool, ∀ i j, g i j = true → c i ≠ c j) ∧
    ((twoColorSolve g).1 = true ↔ Becoming.StandpointReports.Reporting a 2) :=
  @ComplexityBarriers.two_coloring_and_two_reporting_decidable_poly

example : ¬ PreservesThreeClauses boolConst0 ∧ ¬ PreservesThreeClauses boolConst1 ∧
    ¬ PreservesThreeClauses boolAnd ∧ ¬ PreservesThreeClauses boolOr ∧
    ¬ PreservesThreeClauses boolMaj ∧ ¬ PreservesThreeClauses boolXor3 :=
  @ComplexityBarriers.three_sat_breaks_all_six_schaefer_ops

example : (¬ ∃ f, IsMaltsev f ∧ PreservesRel f (fun p : Fin 2 → Fin 3 => p 0 ≠ p 1)) ∧
    (¬ ∃ f, IsMajority f ∧ PreservesRel f (fun p : Fin 2 → Fin 3 => p 0 ≠ p 1)) ∧
    (¬ ∃ f : (Fin 2 → Fin 3) → Fin 3,
      (∀ x y, f ![x,y] = f ![y,x]) ∧
      PreservesRel f (fun p : Fin 2 → Fin 3 => p 0 ≠ p 1)) :=
  @ComplexityBarriers.k3_disequality_no_maltsev_or_majority

example : ∀ (φ : ThreeCNF),
    Satisfiable3CNF φ ↔ Becoming.StandpointReports.Reporting (reduceAnswers φ) 3 :=
  @ComplexityBarriers.three_sat_iff_standpoint_three_reports

example : ∀ (φ : ThreeCNF),
    Satisfiable3CNF φ ↔ ∃ c : Fin (reduceVertices φ) → Fin 3,
      Becoming.StandpointReports.Proper (reduceGraph φ) c :=
  @ComplexityBarriers.three_sat_iff_reduceGraph_three_colorable

example : ∀ (φ : ThreeCNF),
    reduceVertices φ = 3 + 2 * φ.numVars + 6 * φ.clauses.length :=
  @ComplexityBarriers.reduceGraph_linear_size

example : ∀ (φ : ThreeCNF),
    (reduceEdges φ).length = 3 + 3 * φ.numVars + 12 * φ.clauses.length :=
  @ComplexityBarriers.reduceGraph_edge_count

example : ∀ (φ : ThreeCNF),
    (reduceGraphRun φ).1 = reduceEdges φ ∧ (reduceGraphRun φ).2 =
      6 + 7 * φ.numVars + 26 * φ.clauses.length :=
  @ComplexityBarriers.reduceGraphRun_spec

example : ∀ {V : Type*} [DecidableEq V] {F : Set (Clause V)}
    {π : List (Clause V)} (_ : ResRefutation F π),
    ¬ ∃ α, SatisfiesCNF α F :=
  @ComplexityBarriers.resolution_sound

example : ∀ (n : ℕ),
    ¬ ∃ α, SatisfiesCNF α (phpCNF n) :=
  @ComplexityBarriers.php_unsatisfiable

example : ∀ n : ℕ, ∃ lines, ResRefutation (phpCNF n) lines :=
  @ComplexityBarriers.php_resolution_refutation_exists

example : ∀ (n : ℕ) (_ : 6 ≤ n)
    (lines : List (Clause (PHPVar n))) (_ : ResRefutation (phpCNF n) lines),
    27^(n/2) ≤ 26^(n/2) * lines.length :=
  @ComplexityBarriers.php_resolution_exponential_lower_bound_nat

example : ∀ (n : ℕ) (_ : 6 ≤ n)
    (lines : List (Clause (PHPVar n))) (_ : ResRefutation (phpCNF n) lines),
    ((27 : ℝ)/26)^(n/2) ≤ (lines.length : ℝ) :=
  @ComplexityBarriers.php_resolution_exponential_lower_bound

example : ∀ (n : ℕ) (_ : 6 ≤ n)
    (lines : List (Clause (PHPVar n))) (_ : ResRefutation (phpCNF n) lines),
    36^(n/2) ≤ 35^(n/2) * lines.length :=
  @ComplexityBarriers.php_resolution_size_exp_nat

example : ∀ (n : ℕ) (_ : 6 ≤ n)
    (lines : List (Clause (PHPVar n))) (_ : ResRefutation (phpCNF n) lines),
    ((36 : ℝ)/35)^(n/2) ≤ (lines.length : ℝ) :=
  @ComplexityBarriers.php_resolution_size_exp_real

example : ∀ (k c : ℕ),
    ∃ n : ℕ, 6 ≤ n ∧ ∀ lines : List (Clause (PHPVar n)),
      ResRefutation (phpCNF n) lines → ¬ lines.length ≤ c*(n+1)^k :=
  @ComplexityBarriers.php_resolution_superpolynomial

example : ∀ {Input : Type*} {Enc : Type*} {Model : Type*}
    (Audit : (Input → Enc) → Prop) (Separation : Model → Prop)
    {a b : Input → Enc} {m r : Model}
    (_ : Audit a) (_ : ¬ Audit b) (_ : Separation m) (_ : ¬ Separation r),
    (¬ ∀ e s, Audit e → Separation s) ∧ (¬ ∀ e s, Audit e → ¬ Separation s) ∧
    (¬ ∀ s e, Separation s → Audit e) ∧ (¬ ∀ s e, Separation s → ¬ Audit e) :=
  @ComplexityBarriers.projection_vs_computation_firewall

example : ∀ {Input : Type*}
    (Tractable : (Input → Prop) → Prop) {hard : Input → Prop} (_ : ¬ Tractable hard),
    (VerbalInvariant id hard ∧ ¬ Tractable hard) ∧
    ¬ (∀ L, VerbalInvariant id L → Tractable L) :=
  @ComplexityBarriers.lossless_does_not_imply_tractable

example : Situational List.length Parity ∧ LinearTimeDecidable Parity :=
  @ComplexityBarriers.situational_coarse_projection_does_not_imply_intractable

example : ∀ (n : Nat) (x : Fin n → Bool),
    eval (parityCircuit n) x = parity x :=
  @ComplexityBarriers.parityCircuit_correct

example : ∀ {k : Nat} (seed : Bool) (n : Nat) (wire : Fin n → Fin k),
    circuitSize (parityNetwork seed n wire) = 4 * n :=
  @ComplexityBarriers.parityNetwork_size

example : ∀ (n : Nat),
    circuitSize (parityCircuit n) ≤ 5 * n :=
  @ComplexityBarriers.parityCircuit_size_le

example : ∀ {n : Nat} (_ : 2 ≤ n) (c : BoolCircuit n)
    (_ : IsMonotoneCircuit c),
    ¬ ∀ x, eval c x = parityFold false x :=
  @ComplexityBarriers.parity_impossible_for_monotone_circuit

example : ∀ {n : Nat} (_ : 1 ≤ n) (c : BoolCircuit n)
    (_ : IsMonotoneCircuit c),
    ¬ ∀ x, eval c x = parityFold true x :=
  @ComplexityBarriers.even_parity_impossible_for_monotone_circuit

example : ∀ {n : Nat} (c : BoolCircuit n) (_ : IsMonotoneCircuit c)
    {x y : Fin n → Bool} (_ : ∀ i, x i ≤ y i),
    eval c x ≤ eval c y :=
  @ComplexityBarriers.monotone_circuit_is_monotone

example : ∀ {n : Nat} (_ : 2 ≤ n),
    ¬ ∀ (f : (Fin n → Bool) → Bool) k,
      CircuitLowerBound IsMonotoneCircuit f k → CircuitLowerBound (fun _ => True) f k :=
  @ComplexityBarriers.monotone_lower_bound_cannot_entail_general_lower_bound

example : ∀ (a b : Bool),
    (Bool.not ((!a) || (!b))) = (a && b) :=
  @ComplexityBarriers.de_morgan_cancellation

example : ∀ (s a b : Bool),
    (((!s) && a) || (s && b)) = (if s then b else a) ∧
    (((!s) && a) || (s && a)) = a :=
  @ComplexityBarriers.shannon_expansion_cancellation

example : IsMonotoneCircuit fourTermDNF ∧ ¬ IsMonotoneCircuit complementedProduct ∧
    (∀ x, eval complementedProduct x = eval fourTermDNF x) ∧
    circuitSize complementedProduct < circuitSize fourTermDNF :=
  @ComplexityBarriers.non_monotone_cancellation_beats_expanded_monotone_dnf

example : ∀ {n : Nat} (t : QueryTree n) (_ : DecidesOR t) (i : Fin n),
    i ∈ t.falsePath :=
  @ComplexityBarriers.or_queries_every_index

example : ∀ {n : Nat} (t : QueryTree n) (_ : DecidesOR t),
    n ≤ t.depth :=
  @ComplexityBarriers.or_query_tree_depth_ge_n

example : ∀ (n : Nat),
    VerbalInvariant id (@HasOne n) ∧
    (DecidesOR (orScan n id) ∧ (orScan n id).depth = n) ∧
    (∀ t : QueryTree n, DecidesOR t → n ≤ t.depth) ∧
    LinearTimeDecidable (fun xs => HasOne xs.get) :=
  @ComplexityBarriers.query_lower_bound_witness_vs_whitebox

example : ∀ {n : Nat} (_ : 0 < n),
    (fun Audit : ((Fin n → Bool) → (Fin n → Bool)) → Prop =>
      (¬ ∀ e b, Audit e → ORWithin n b) ∧ (¬ ∀ e b, Audit e → ¬ ORWithin n b) ∧
      (¬ ∀ b e, ORWithin n b → Audit e) ∧ (¬ ∀ b e, ORWithin n b → ¬ Audit e))
      (fun e => VerbalInvariant e HasOne) :=
  @ComplexityBarriers.or_projection_budget_independence

example : ∀ (O : Oracle) (L : Language),
    PolyReadout O id L ↔ InP O L :=
  @ComplexityBarriers.full_input_readout_iff

example : ∀ {O : Oracle} {L : Language} (_ : ¬ InP O L),
    VerbalInvariant id (fun x => L x = true) ∧ ¬ PolyReadout O id L :=
  @ComplexityBarriers.full_input_outside_P

example : InEXP emptyOracle diagonalLanguage ∧
    VerbalInvariant id (fun x => diagonalLanguage x = true) ∧
    ¬ PolyReadout emptyOracle id diagonalLanguage :=
  @ComplexityBarriers.diagonal_full_input_outside_P

example : ∃ O L, InNP O L ∧ VerbalInvariant id (fun x => L x = true) ∧ ¬ PolyReadout O id L :=
  @ComplexityBarriers.bgs_full_input_outside_oracle_P

example : ∀ (n : Nat),
    Situational List.length (@HornSat (n+1)) ∧
    ∀ cs : List (HornClause (n+1)), (hornSolve cs = true ↔ HornSat cs) ∧
      (HornPropagation.run cs (n+2) ∅).2 ≤ (n+1) * cs.length + cs.length :=
  @ComplexityBarriers.horn_clause_count_misses_solver

example : ∀ (n : ℕ) (_ : 6 ≤ n),
    (VerbalInvariant id (phpCNF n) ∧ ¬ Situational id (phpCNF n)) ∧
    (∃ lines, ResRefutation (phpCNF n) lines) ∧
    ∀ lines, ResRefutation (phpCNF n) lines → ((27 : ℝ)/26)^(n/2) ≤ (lines.length : ℝ) :=
  @ComplexityBarriers.php_full_input_resolution_lower_bound

example : ∀ (k c : ℕ),
    ∃ n : ℕ, 6 ≤ n ∧ (VerbalInvariant id (phpCNF n) ∧ ¬ Situational id (phpCNF n)) ∧
      (∃ lines, ResRefutation (phpCNF n) lines) ∧
      ∀ lines, ResRefutation (phpCNF n) lines → ¬ lines.length ≤ c*(n+1)^k :=
  @ComplexityBarriers.php_full_input_resolution_superpolynomial

example : ∀ (T : Nat) (f : Nat → Nat)
    (cert : (Nat → Nat) → Prop) (_ : Closed (fun a b => ∀ n ≤ T, a n = b n) cert),
    (∀ g, cert g → PolyBound g) → ¬ cert f :=
  @ComplexityBarriers.finite_cost_prefix_cannot_certify_polyBound

example : ∀ (T : Nat) (O : Oracle)
    (cert : Oracle → Prop) (_ : Closed (fun a b => ∀ x : BitString, x.length ≤ T → a x = b x) cert)
    (_ : ∀ A, cert A → ∀ x, A x = O x),
    ¬ cert O :=
  @ComplexityBarriers.finite_oracle_prefix_cannot_certify_agreement

example : ∀ (V : Type*),
    ParamIndep (fun L (_ : V) => BarrierLaw L) :=
  @ComplexityBarriers.complexity_barrier_param_independent

example : ∀ {V : Type*} (target : V → Prop)
    (v₀ : V) (_ : ¬ target v₀),
    ¬ ∀ L v, BarrierLaw L → target v :=
  @ComplexityBarriers.complexity_barrier_cannot_entail_target

example : ∀ {Pos F : Type} (_ : Pos) (_ : F),
    ¬ ∀ L (sig : Pos → Nat → F → Prop), BarrierLaw L → Becoming.Unrestricted sig :=
  @ComplexityBarriers.complexity_barrier_cannot_entail_unrestricted
