# What can a diagonal separate? Complexity barriers and restricted-model separations

[Home](../../../README.md) · [中文](COMPLEXITY-BARRIERS.zh.md) · [Formal kernel](../KERNEL.md) · [Canonical map](../CANONICAL-MAP.md) · [CB1 workboard row][row]

**This repository has not proved P ≠ NP.** CB1 constructs a language outside polynomial time by making it disagree with each polynomially clocked machine on that machine’s own code. A second machine decides the language in exponential time. This gives $\mathrm P\subsetneq\mathrm{EXP}$, but supplies no polynomially checkable witness for membership in the diagonal language. There is a further obstacle. Give both deciders and verifiers the same oracle, and one choice of oracle makes their classes equal while another separates them. The abstract diagonal argument survives both choices. Any conclusion about P versus NP needs a step that distinguishes them or singles out computation without an oracle. [Ren’s question][route] · [Lean contracts][contracts] · [Clay problem statement][clay]

## 1. The map in one glance

```mermaid
flowchart TD
    D["Becoming.Kernel.Diagonal"]
    M["Becoming.Kernel.Modal"]
    F["Becoming.Kernel.FiniteCounting"]
    G["Becoming.LinearGluing · FieldElimination · StandpointReports"]
    A["ProjectionAudit"]
    T["TimeHierarchyAndBGS · clocks and oracles"]
    P["PolymorphismAndReductions · constraints and reports"]
    H["ProofComplexityPHP · length of a refutation"]
    Q["ProjectionVsComputation · observation and cost"]
    R["ComplexityBarriers.lean · full-input, Horn and PHP joins"]
    J["Same PHP clause set: lossless observation + existing long refutations"]
    E["Firewall 1 · finite evidence"]
    V["Firewall 2 · evaluative independence"]
    D --> T
    M --> T
    F --> T
    F --> H
    G --> P
    A --> Q
    M --> Q
    T --> R
    P --> R
    H --> J
    A --> J
    J --> R
    Q --> R
    R --> E
    R --> V
```

The arrows trace dependencies. Finite counting does two different jobs here. In an oracle run it finds a word the machine never queried. In a pigeonhole formula it rules out a satisfying assignment. A further argument about the permitted proof steps is needed to say how long a refutation must be. The PHP join keeps the same clause set throughout: full-clause observation is lossless, refutations exist, and every refutation obeys the lower bound. The 67 headline contracts are listed individually in §7.

## 2. Time hierarchy and the Baker–Gill–Solovay relativization firewall

**What counts as a step?** The bit-stack oracle machine (预言机), called “OracleMachine” in the route sketch, is defined in `TimeHierarchyAndBGS.lean`. A program, an input, and a query are lists of bits. The Lean names are `Machine := BitString` and `Oracle := BitString → Bool`. A two-way instruction head reads unary fields for the operation and its two successor labels. There is an input stack, two work stacks and a query port. Writing a query costs one step per bit. Asking consumes a step, branches on the oracle’s answer and clears the port. A run of $t$ steps can ask at most $t$ questions, each at most $t$ bits long. The universal loader reproduces the guest’s result and ordered log of adaptive queries in $t+2\,\mathrm{length}(M)+3$ steps on framed input. This simulation compares two runs of the bit-stack model. An equivalence with a separately defined multitape Turing-machine model would require a further simulation theorem. [Machine definitions and simulations][time]

With $n$ the input length, `InP O` requires a machine returning the correct Boolean answer within $c(n+1)^k$ steps on every input. For `InNP O`, a yes-instance has some witness of length at most $d(n+1)^m$ accepted within $c(n+1)^k$ steps on the framed witness and input, and only yes-instances have one. `InEXP O` allows $2^{c(n+1)^k}$ steps. The empty witness and an exhaustive, compiled search of the bounded witness tree give $\mathrm P^O\subseteq\mathrm{NP}^O\subseteq\mathrm{EXP}^O$ for every $O$.

At `emptyOracle` every query returns false. Encode a machine together with the coefficient and exponent of its clock. On code $z$, `diagonalLanguage` complements `clockedReading z z`. A polynomial decider for that language would agree with its complement on its own clock code, which `Becoming.Kernel.Diagonal.gap_unsaid` excludes. For the upper bound a compiled machine parses the code, constructs the clock, simulates the bounded run and complements the answer. The kernel supplies the contradiction. The simulation supplies the EXP bound. [Time hierarchy][time]

| Oracle | Construction | Checked conclusion |
|---|---|---|
| $A$ | `recursiveOracle z` evaluates a padded verifier request by bounded witness search. Its suboracle recurses on $q$ only when `q.length < z.length` and answers false otherwise. Lean terminates the definition by `z.length`. Padding makes every query actually reached in the verifier run strictly shorter, so one polynomially constructed request reproduces the search. | $\exists A,\ \mathrm P^A=\mathrm{NP}^A$. The separate `expHaltingOracle` answers bounded acceptance of closed programs and gives an EXP-hardness result. |
| $B$ | `separatingOracle` treats each clocked candidate at a fresh length $n$ with more words than queries. On input $0^n$, keep the transcript fixed and set membership of an unqueried word so the candidate gets the length predicate wrong. Later stages preserve the committed answers. A verifier can guess a yes-word of length $n$ and query it. | $\exists B,L,\ L\in\mathrm{NP}^B\setminus\mathrm P^B$. The predicate asks whether *any* word of the input’s length receives yes. |

Formally, let `Law : Unit → Oracle → Prop` hold at one oracle and transport across all oracles (`ParamIndep Law`). Then neither equality nor inequality follows **uniformly** from that law. For any fixed Boolean reading family $\psi$, the fact that no row expresses its complemented diagonal has exactly this independence. BGS rules out both uniform implications. It leaves the truth at the particular `emptyOracle` open. [Relativization contracts][contracts]

## 3. Which constraint systems admit a polynomial solver?

A polymorphism (多态运算) combines satisfying tuples coordinate by coordinate and preserves the relation. For the cancellative systems of `Becoming.LinearGluing`, three supported assignments can be combined by a Maltsev operation when, on each claimed coordinate, the first two or the last two agree. The identities $p(x,y,y)=p(y,y,x)=x$ specify which entry survives. For field rows, $p(x,y,z)=x-y+z$ preserves solutions for arbitrary triples. Over the two-element field this is ternary XOR. Gaussian elimination decides the Boolean rows. On rejection, `affineSolve_false_certificate` proves the **existence** of a weighted-row contradiction certificate through `Becoming.FieldElimination`; the solver itself returns `Bool`, not the certificate. [Polymorphisms and reductions][poly]

**The six tractable cases of Schaefer’s Boolean dichotomy.** Here $n$ counts variables and $m$ counts input clauses or rows. Each bound belongs to the indicated representation. Schaefer’s classical classification concerns **fixed Boolean relation languages**. Costed translation from arbitrary Boolean relations with the relevant polymorphisms into these solver encodings, and compilation into bit-stack `Machine` steps, are outside the proved scope. [Solver definitions and cost models][poly]

| Family | Preserved operation or promise | How the decider works |
|---|---|---|
| 0-valid | Every constraint accepts the all-zero tuple. | The all-zero assignment solves the instance. Under the validity promise, `constantValidSolve` is a constant return of `true`; no input scan or promise-checking cost is included. |
| 1-valid | Every constraint accepts the all-one tuple. | The all-one assignment gives the same constant return under its validity promise; no promise-checking cost is included. |
| Horn | Coordinatewise AND | Propagate forced variables, rejecting a violated headless clause. At most $(n+1)m$ clause inspections, not literal accesses or bit-stack steps. |
| Dual-Horn | Coordinatewise OR | Complement the assignment semantics to reuse the same Horn solver, with at most $(n+1)m$ clause inspections. |
| Bijunctive (2-SAT) | Ternary majority | Close the implication graph on $2n$ literals. Reject when a literal and its complement are mutually reachable. The materialized Warshall round-cell counter charges $(2n)^2$ initialization cells, exactly $(2n)^3$ closure cell updates, and at most $n$ final variable tests (each reads at most two cells). |
| Affine | Ternary XOR | Eliminate columns over $\mathbb F_2$. The coefficient-slot counter is at most $nm(n+3)+m$: pivot scans, dense row updates (pivot test, $n$ coefficients and right-hand side), then a terminal right-hand-side scan. |

The Gaussian bound counts coefficient slots, not the cost of evaluating an arbitrary coefficient function. The `affineMatrixSolve` wrapper takes `Vector Bool n × Bool` rows, providing constant-time indexed coefficient lookup; updates are materialized densely. The 2-SAT matrix represents binary clauses and repeated-literal unit clauses. Empty clauses require a separate rejection check outside this matrix solver: in particular, at $v=0$ its empty matrix is satisfiable and cannot encode an empty clause.

What changes at three literals? For example, $100,010,001$ all satisfy the positive ternary clause. Their coordinatewise majority is $000$. The signed three-clause language has counterexamples to **each** of the two constants, AND, OR, majority and ternary XOR. For disequality on the three colours of $K_3$, the checked obstruction quantifies over *every* Maltsev operation, every majority operation, and every commutative binary operation on those colours. The binary obstruction requires **only commutativity**, with no idempotence premise; this includes the semilattice candidates for AND and OR. A constant collapses any unequal pair. The six Boolean solvers and these two concrete obstructions are the part checked here. Schaefer’s converse classifying every remaining fixed finite Boolean constraint language as NP-complete is an external theorem. [Lean obstructions][poly] · [Schaefer (1978)][schaefer]

**From truth assignments to reports.** In `Reporting a k`, each standpoint is assigned one of $k$ reports. That report must reproduce every answer the standpoint gave. Two standpoints that disagree on a shared question must therefore receive different colours. Given a matrix deciding conflict between $n$ standpoints, breadth-first two-colouring decides `Reporting a 2` in at most $n^2$ adjacency-probe slots. At three colours the claim $\text{3-SAT}\le_p\text{3-Coloring}\to\text{StandpointReports}$ uses the **explicit-variable measure $v+m$**, counting all $v$ declared variables, including unused ones, and $m$ clauses: the graph has $3+2v+6m$ vertices and its edge list has $3+3v+12m$ entries. These sizes are linear in that measure. A sparse binary declaration $v=2^k$ with zero clauses would instead produce an exponential blow-up in its encoded length. The polynomial work claim ends at the numbered edge list; the reporting equivalence has no separate serialized answer-construction bound. A palette triangle fixes the roles false, true and base. A variable and its negation form a triangle with base, so they take opposite truth colours. Two wired triangles per clause admit an extension exactly when at least one of its literals is true. A satisfying assignment thus extends to a colouring, and any colouring decodes to a satisfying assignment. The graph’s edge answers realize precisely its conflicts, hence $\varphi$ is satisfiable iff `Becoming.StandpointReports.Reporting (reduceAnswers φ) 3`. [Graph construction and reporting equivalence][poly]

The constructor charges clause copying, block visits, edge emission and endpoint numbering, totalling $6+7v+26m$ operations. This exact work bound ends at the numbered edge list. It does not bound bit serialization, construction of serialized `reduceAnswers`, or construction of a conflict matrix from arbitrary reports.

## 4. Why does a short counting argument require a long Resolution refutation?

In $\mathrm{PHP}_n$ each of $n+1$ pigeons must occupy at least one of $n$ holes, and distinct pigeons cannot share a hole. From any satisfying assignment choose one occupied hole per pigeon. The collision clauses make the resulting map injective. Applying `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list` directly to the two finite lists proves unsatisfiability for every $n$. [Pigeonhole clauses and proof][php]

A DAG Resolution proof is a list of clauses. A line can introduce an input clause, weaken an earlier line or resolve two earlier lines on opposite pivot literals. Any earlier line may be reused. A refutation contains the empty clause. Soundness follows because any assignment satisfying the input satisfies each derived line, whereas none satisfies the empty clause. The size measure is the number of lines, counting repeated occurrences. `php_resolution_refutation_exists` proves that for **every** $n$, including zero, there exists a DAG Resolution refutation of `phpCNF n`. The lower bounds below therefore apply to nonempty refutation sets.

The Haken (1985) lower bound uses more than unsatisfiability. In the Beame–Pitassi (1996) restriction argument, a critical assignment leaves one pigeon unmatched and bijects the rest with the holes. Along every refutation there is an intermediate clause whose critical assignments force it to cover many pigeon–hole pairs in the proof’s monotone expansion. Matching one pigeon to one hole leaves a refutation of the smaller instance. By counting incidences one can choose the match to leave at most $26/27$ of the large lines at a fixed threshold. After $r=\lfloor n/2\rfloor$ restrictions a large line must still survive. For every $n\ge6$ and every DAG refutation $\pi$ this gives

$$27^r\le 26^r\,\mathrm{length}(\pi),\qquad \mathrm{length}(\pi)\ge(27/26)^r.$$

For every $k,c\in\mathbb N$ there is an $n\ge6$ at which *every* refutation exceeds $c(n+1)^k$ lines. The scope is the Resolution rules above. The short Lean argument using finite counting illustrates what a different proof system can express. [Lean proof][php] · [Haken][haken] · [Beame and Pitassi][bp]

## 5. Can a complete observation still be computationally hard?

`VerbalInvariant e L` means some predicate on the observation $e(x)$ exactly recovers $L(x)$. `Situational e L` exhibits inputs with the same observation and opposite answers. The root adds `PolyReadout O e L`, requiring the recovering Boolean language to lie in $\mathrm P^O$ in the **observed string’s length**. For the identity observation, this is equivalent to `InP O L`. The following witnesses separate preservation of information from the cost of computing an answer or producing a refutation. [Projection audit and cost][projection] · [Root joins][root]

| Observation | What survives? | What does computation cost? |
|---|---|---|
| Full bit string | Identity preserves every predicate, including membership in `diagonalLanguage`. | This very language is in EXP and has no polynomial readout at the empty oracle. The BGS witness likewise lies in $\mathrm{NP}^B$ and has no polynomial readout relative to that same $B$. |
| Full clause of `phpCNF n` | Identity observation exactly preserves membership in this PHP axiom set: `VerbalInvariant id (phpCNF n)` and `¬ Situational id (phpCNF n)`. | For this same set a DAG Resolution refutation exists; for $n\ge6$ every refutation has at least $(27/26)^{\lfloor n/2\rfloor}$ lines. This is proof length, not a decision-time lower bound. |
| Clause count or word length | Both Horn formulas $[x\Rightarrow\bot]$ and $[\top\Rightarrow\bot]$ have one clause. Only the first is satisfiable. The words $00$ and $01$ also have equal length and opposite parity. | Full-input Horn propagation decides the same satisfiability predicate in at most $(n+1)m$ clause inspections on $n$ variables. On the full word a two-state scan decides even parity in one transition per bit. |

There is an explicit two-way independence theorem. Give the audit a passing and a failing encoding, and the computational proposition a true and a false model. Vary either parameter while holding the other fixed. This refutes all four universal implications from a passing audit to either computational verdict and from a true computational proposition to either audit verdict. This abstract theorem is `projection_vs_computation_firewall`. [Four quantified conclusions][projection]

The root’s `php_full_input_resolution_lower_bound` and `php_full_input_resolution_superpolynomial` instead join `ProjectionAudit` and PHP on the **same object**. For every $n\ge6$, full-clause observation preserves axiom membership, a refutation exists, and every refutation has the exponential line bound above. For every $k,c\in\mathbb N$, some $n\ge6$ has all these observation and existence properties while every refutation exceeds $c(n+1)^k$ lines. The observed predicate is clause membership in `phpCNF n`; the costly object is a Resolution refutation of that set. [Same-object PHP joins][root]

**Change the circuit basis.** AND/OR circuits without negation preserve the pointwise order. Ordinary XOR fails this test from two bits onward, and even parity from one bit. With shared wires and negation the parity network uses exactly $4n$ gates. The De Morgan identity and Shannon expansion exhibit cancellation, for example $(\neg s\land a)\lor(s\land a)=a$. For $(a\lor b)\land(c\lor d)$ a complemented circuit uses six gates and the expanded monotone DNF uses seven. The factored monotone expression uses three. `non_monotone_cancellation_beats_expanded_monotone_dnf` compares the six-gate cancelling circuit only with the seven-gate expanded monotone DNF, not with the optimal three-gate monotone circuit. Parity separately refutes universal transfer of monotone size bounds to general circuits: at arity $n\ge2$ ordinary parity has an **empty monotone circuit set**, so every monotone size bound holds vacuously, while a finite general circuit exists. Even parity likewise has no monotone circuit at $n\ge1$. This counterexample is not a finite-versus-finite size gap. [Circuit contracts][projection]

**Change the access model.** In a deterministic adaptive query tree deciding $\mathrm{OR}_n$, the all-zero branch must query every coordinate. Flip any unqueried bit and the same branch would return the wrong answer. Thus depth is at least $n$, even with adaptive choices and repeated queries. A scan reaches depth $n$ exactly, and OR on a full list has a linear streaming decider. For $n>0$, identity versus constant observation and budgets $n$ versus zero realize all four combinations for this *same* OR predicate. [Query trees and sharp bound][projection]

## 6. The two firewalls at the root

**Firewall 1 · Empirical correspondence.** Suppose a positive certificate depends only on costs through length $T$ and is sound for a global polynomial bound. Any observed profile can be continued with a $2^n$ tail, so the certificate accepts no profile. Likewise an oracle can agree with a reference through length $T$ and flip a longer answer. A sound certificate of agreement everywhere, based only on those short answers, cannot accept even the reference oracle. The counterexamples preserve exactly the evidence available to the certificate. [Finite-prefix contracts][root]

**Firewall 2 · Evaluative independence.** `BarrierLaw L` says that $L$ lies in empty-oracle EXP and has no polynomial identity readout. The diagonal language witnesses it. Vary an evaluative parameter $v$ and the statement still holds. If a proposed target fails at $v_0$, `ParamIndep.cannot_entail` rules out the universal inference from the barrier to that target. With an inhabited position and future type, an evaluation failing at time zero refutes the proposed universal conclusion `Becoming.Unrestricted sig`. A cost bound can inform a choice once its evaluative premise is supplied. [Evaluative contracts][root]

## 7. Premise–theorem–boundary ledger

These are the 67 headline declarations whose types Lean 4 checks individually. Each module links to its source. All declarations are in the `ComplexityBarriers` namespace, so the first entry begins with `ComplexityBarriers.time_hierarchy_P_strict_subset_EXP`. [Full Lean signatures][contracts]

| Premise | Source module and verified declarations | Conclusion and boundary |
|---|---|---|
| A fixed oracle for the inclusions, the empty oracle for strictness | [TimeHierarchyAndBGS][time] · `time_hierarchy_P_strict_subset_EXP`, `inNP_imp_inEXP`, `inP_imp_inNP`, `inP_imp_inEXP`, `diagonalLanguage_not_inP`, `diagonalLanguage_inEXP` | P ⊆ NP ⊆ EXP relativizes. The clocked diagonal lies in EXP ∖ P. Its NP membership is unproved. |
| Two oracle witnesses. The firewall requires an inhabited oracle-independent law. | [TimeHierarchyAndBGS][time] · `bgs_oracle_collapse`, `bgs_oracle_separation`, `relativization_firewall_cannot_settle_P_vs_NP`, `diagonal_relativization_firewall` | Equality and separation both occur. Neither follows uniformly from the abstract diagonal fact. |
| All constraints accept the designated constant tuple. | [PolymorphismAndReductions][poly] · `zeroValid_sat_trivial`, `oneValid_sat_trivial` | Immediate acceptance is correct under the promise. Testing the promise is a separate problem. |
| Boolean Gaussian rows, including dense vector input | [PolymorphismAndReductions][poly] · `affineSolve_iff_sat`, `affineSolve_work_bound`, `affineMatrixSolve_iff_sat` | Decision iff satisfiable. The row algorithm has the coefficient-slot bound and dense wrapper in §3. Rejection proves certificate existence; the solver returns Bool. |
| Horn or dual-Horn clauses, or a dense binary-clause matrix | [PolymorphismAndReductions][poly] · `hornSolve_iff_sat`, `hornSolve_clause_inspections`, `dualHornSolve_iff_sat`, `twoSatSolve_iff_sat`, `twoSatSolve_steps` | Exact decisions. Horn and dual-Horn count clause inspections; 2-SAT counts materialized Warshall round-cells plus final variable tests. Units and empty-clause boundary are in §3; no general relation-to-encoding or Machine-step bound is proved. |
| A discrete field, a Boolean parity row, or a matrix deciding report conflicts | [PolymorphismAndReductions][poly] · `fieldAffineOp_isMaltsev`, `f2_parity_preserved_by_xor3`, `two_coloring_and_two_reporting_decidable_poly` | Maltsev identities, ternary XOR closure, or two-report decision in at most n² probes, respectively. |
| All signed ternary clauses, or disequality on Fin 3 | [PolymorphismAndReductions][poly] · `three_sat_breaks_all_six_schaefer_ops`, `k3_disequality_no_maltsev_or_majority` | Six Boolean operations fail on the clause family. The three-colour obstruction excludes Maltsev, majority, and binary commutative operations; the binary part needs no idempotence premise. |
| Any ThreeCNF with explicitly counted variables | [PolymorphismAndReductions][poly] · `three_sat_iff_standpoint_three_reports`, `three_sat_iff_reduceGraph_three_colorable`, `reduceGraph_linear_size`, `reduceGraph_edge_count`, `reduceGraphRun_spec` | Satisfiability iff proper three-colourability iff three reports. Size is linear in the explicit-variable measure v+m; exact work ends at the numbered edge list. No separate serialized answer-construction bound accompanies reporting (§3). |
| A resolution refutation over decidable variable equality, or phpCNF n for any n | [ProofComplexityPHP][php] · `resolution_sound`, `php_unsatisfiable`, `php_resolution_refutation_exists` | Soundness applies to arbitrary input clauses. Finite counting supplies the PHP contradiction independently; a DAG Resolution refutation exists for every n, so its lower bounds are non-vacuous. |
| n ≥ 6, a DAG refutation, r = ⌊n/2⌋ | [ProofComplexityPHP][php] · `php_resolution_exponential_lower_bound_nat`, `php_resolution_exponential_lower_bound`, `php_resolution_size_exp_nat`, `php_resolution_size_exp_real`, `php_resolution_superpolynomial` | The natural and real bounds use bases 27/26 and, as a weaker corollary, 36/35. Every polynomial fails as a uniform line bound. |
| Opposing witnesses on each axis, an outside language, or the even-parity scan | [ProjectionVsComputation][projection] · `projection_vs_computation_firewall`, `lossless_does_not_imply_tractable`, `situational_coarse_projection_does_not_imply_intractable` | The abstract implications fail under the stated witnesses. Word length loses parity, which the full stream decides in linear time. |
| Shared-wire circuits. Ordinary parity needs n ≥ 2 for the monotone obstruction, even parity n ≥ 1. | [ProjectionVsComputation][projection] · `parityCircuit_correct`, `parityNetwork_size`, `parityCircuit_size_le`, `parity_impossible_for_monotone_circuit`, `even_parity_impossible_for_monotone_circuit`, `monotone_circuit_is_monotone`, `monotone_lower_bound_cannot_entail_general_lower_bound` | The network has 4n gates (hence the circuit bound ≤ 5n). At the stated arities the monotone circuit sets are empty; their vacuous lower bounds do not transfer to general circuits. |
| Boolean identities and two specified four-input circuits | [ProjectionVsComputation][projection] · `de_morgan_cancellation`, `shannon_expansion_cancellation`, `non_monotone_cancellation_beats_expanded_monotone_dnf` | Negation and equal cofactors permit cancellation. The six-gate cancelling circuit beats the seven-gate expanded monotone DNF, not the optimal three-gate monotone circuit. |
| Any exact deterministic OR tree. Four-way independence assumes n > 0. | [ProjectionVsComputation][projection] · `or_queries_every_index`, `or_query_tree_depth_ge_n`, `query_lower_bound_witness_vs_whitebox`, `or_projection_budget_independence` | Depth ≥ n is attained. The full-input scan is linear. A query budget controls access to individual bits. |
| Identity observation, keeping language and oracle fixed | [ComplexityBarriers][root] · `full_input_readout_iff`, `full_input_outside_P`, `diagonal_full_input_outside_P`, `bgs_full_input_outside_oracle_P` | A polynomial readout exists iff the language is in oracle P. The empty-oracle EXP and BGS oracle-NP witnesses both lack one. |
| Horn instances with n+1 variables, observing clause count | [ComplexityBarriers][root] · `horn_clause_count_misses_solver` | Clause count splits a satisfiability fibre, while the full-input solver decides that same predicate with at most (n+2)m clause inspections. |
| The same PHP clause set; n ≥ 6 for the bound, arbitrary k,c for growth | [ComplexityBarriers][root] · `php_full_input_resolution_lower_bound`, `php_full_input_resolution_superpolynomial` | Identity is lossless for axiom membership and refutations exist. Every refutation has ≥ (27/26)^(⌊n/2⌋) lines; for every k,c some n ≥ 6 forces every refutation above c(n+1)^k. This is a Resolution proof-length bound. |
| A sound positive certificate closed under agreement through T | [ComplexityBarriers][root] · `finite_cost_prefix_cannot_certify_polyBound`, `finite_oracle_prefix_cannot_certify_agreement` | Finite evidence cannot certify a global polynomial bound or exact global oracle agreement. |
| Inhabited BarrierLaw, a target failing at one value, or witnesses p and f | [ComplexityBarriers][root] · `complexity_barrier_param_independent`, `complexity_barrier_cannot_entail_target`, `complexity_barrier_cannot_entail_unrestricted` | The complexity statement is independent of the value parameter. A value where the target fails refutes universal entailment. The same reasoning applies to Unrestricted. |

### External literature and open problems

| Question | Status beyond the CB1 contracts |
|---|---|
| Natural Proofs (Razborov–Rudich) | Under a sufficiently strong pseudorandomness assumption, a constructive, large property of truth tables cannot be useful against general polynomial-size circuits. This conditional barrier is an external theorem. [Original paper][natural] |
| Algebrization (Aaronson–Wigderson) | In their algebraic oracle model the simulating side can also access a low-degree extension of the oracle. P versus NP requires techniques beyond those that algebrize. CB1’s BGS proof uses ordinary bit-string oracles. [Original paper][alg] |
| General circuit lower bounds | An unconditional superpolynomial size lower bound for SAT against unrestricted nonuniform Boolean circuits would imply P ≠ NP and remains open. CB1’s line, basis and query bounds quantify over the models in §§4–5. [P versus NP][clay] |
| Tardos’s exponential monotone gap (1988) | A polynomial-time computable monotone function family has an exponential gap between monotone and general circuit complexity. This compares asymptotically optimal sizes. The concrete six-versus-seven comparison in CB1 does not establish it. [Original paper][tardos] |

## 8. Verification and reproduction

The existing receipt records a passing run with `leanprover/lean4:v4.30.0-rc2`. The four pillars and root contain **376 authored theorems** with **67 headline type contracts**. All **30 tamper, counterexample and control cases** passed. Summing `authored` and `other_constants` across modules gives **3,010 audited constants**, including generated declarations. The exact union of audited axioms is `{Classical.choice, Quot.sound, propext}`; each constant uses a subset. The import closure contains **zero `UniversalKernel` imports**. SHA-256 digests cover the five Lean source modules and three verification files. [JSON receipt][receipt]

| Source module | Authored theorems | Headline contracts | Audited constants |
|---|---:|---:|---:|
| [TimeHierarchyAndBGS][time] | 197 | 10 | 2,174 |
| [PolymorphismAndReductions][poly] | 89 | 20 | 443 |
| [ProofComplexityPHP][php] | 43 | 8 | 174 |
| [ProjectionVsComputation][projection] | 35 | 17 | 204 |
| [ComplexityBarriers][root] | 12 | 12 | 15 |
| **Total** | **376** | **67** | **3,010** |

The eta-expanded unused-premise audit transparently records four type-only premise occurrences in **three** compiler-generated `mk.sizeOf_spec` reflexivity equations: `ComplexityBarriers.ComplexityModel.mk.sizeOf_spec` (`hardOutside`), `ComplexityBarriers.Extension.mk.sizeOf_spec` (`keeps`, `defeat`), and `ComplexityBarriers.StackCode.PolyMap.mk.sizeOf_spec` (`correct`). These are the receipt’s `generated_type_only_binders`, not unused premises in authored theorems.

The receipt’s explicit `trust_boundary` is: “Local repository verification harness for reviewed source. Read-only source snapshots and a temporary build directory do not provide an OS sandbox against arbitrary untrusted Lean compiler plugins.”

From the repository root, use the parent Lake project’s built dependencies. The first Python command rebuilds in a temporary directory with warnings as errors, checks the headline types, runs the controls and rewrites the JSON receipt. The second replays the controls independently. A pass has exit code zero, `status` equal to `passed`, and true values for `headline_contracts_verified`, `tampers_checked` and `frozen_paths_checked_untouched`. [Checker][checker] · [Controls][controls]

```sh
cd experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers
python3 -B -O check_complexity_barriers.py
python3 -B -O test_complexity_barriers_tampers.py
```

[row]: ../../../_process/BECOMING-WORKBOARD.md
[route]: ../../../sources/15-codex-theory-conversations/2026-12-03-complexity-barriers-p-vs-np-route-a.md
[time]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/TimeHierarchyAndBGS.lean
[poly]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/PolymorphismAndReductions.lean
[php]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/ProofComplexityPHP.lean
[projection]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers/ProjectionVsComputation.lean
[root]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/ComplexityBarriers.lean
[contracts]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/HeadlineContracts.lean
[receipt]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/complexity-barriers-verification.json
[checker]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/check_complexity_barriers.py
[controls]: ../../../experiments/integrated-correction/general-framework/generative-basis/lean/complexity-barriers/test_complexity_barriers_tampers.py
[schaefer]: https://doi.org/10.1145/800133.804350
[haken]: https://www.sciencedirect.com/science/article/pii/0304397585901446
[bp]: https://homes.cs.washington.edu/~beame/papers/focsclause.pdf
[natural]: https://doi.org/10.1006/jcss.1997.1494
[alg]: https://www.scottaaronson.com/papers/alg.pdf
[tardos]: https://doi.org/10.1007/BF02122563
[clay]: https://www.claymath.org/millennium/p-vs-np/
