# READ-7-opening: the opening of FRONT.md against the Lean (joined-7)

Read Lean first (statements and docstrings only; no Lean run), then the top of FRONT.md only.

## Step 1: what the ten statements prove, in my words

For a determined law T on any type, and a step count k at which k steps twice equal k steps once (an idempotent scale, k >= 1): the configurations fixed by k steps are exactly those that return (inCore_iff_returns). On that core, powers of T are indexed by residues mod k, acting onto the family of powers (coreFamily_eq_resAct); two residues can act alike (resAct_not_faithful, three-cycle at 6), so the family's own group is not built. On a course no iterate of which returns, any listed finite family of readings into a listed (finite) space reads two distinct stages alike (family_blind_on_open_course). For a trace-preserving Kraus channel and any matrix A: A and A*A fixed by the dual map iff A commutes with every Kraus operator (fixed_and_square_iff_commute). The quantum square gap is a sum of squares, zero iff A K_i = K_i (dual A) (gap_eq_sum_sq, gap_eq_zero_iff). For a finite stochastic chain with P f = f, the expectation of (M-f)(f-m) after one step is that spread minus the gap, for any constants m, M (avg_spread); summed iterated gaps converge to a variance over closed classes (gaps_sum_tendsto_classes); the chain law is the commutative case of the Kraus law (conserved_and_square_iff_by_kraus).
Not proved: that physical laws return, or that "symmetry" (covariance) equals commuting; that readings are blind in open systems without the finite-listing premise; anything about real systems. Residues are not the group of powers; no claim about idempotent scales existing for a given law.

## Findings

1. "Where a law returns, it can be undone and its powers act as a group."
Lean: two different premises are merged. The group action needs only k >= 1 and x in the k-core (T^k x = x): residues Z/k act on Core T k, with a two-sided inverse among powers (coreFamily_two_sided, resAct_mul, resAct_inv). "Core = what returns" needs an idempotent scale (inCore_iff_returns), and Cycles.return_without_uniform_period shows laws where every configuration returns yet no idempotent scale exists. The group is the residue group Z/k acting onto the powers; resAct_not_faithful says it is not the powers' own group (the docstring of coreFamily_eq_resAct says so).
Verdict: dropped premise (idempotent scale; fixed k), and "act as a group" overstated (acts through a quotient-free residue group, not faithfully).
Reword: "Where a law has a step count k at which k steps twice equal k steps once, the configurations that return are exactly those k steps fix; on them the law can be undone, and its powers are the action of the residues modulo k, not always faithfully."

2. "every finite family of finite readings goes blind".
Lean: the family is a List (S -> Q); "finite readings" means each lands in Q for which a list l holds every element (all : forall y, y in l); the law is a determined T : S -> S and the course must never return at any stage (never : forall n, not Returns T (orbit T s n)); "blind" means two different stages i < j of that one course get equal values from every listed reading, i.e. no reading separates them. Not "blind everywhere", not for every course.
Verdict: dropped premise (course that never returns; readings into a listed space) and "blind" unexplained.
Reword: "Along a course that never returns, any finite list of readings into finite sets fails to tell some two different stages apart."

3. "the square gap of a reading conserved on average is exactly the rate at which what is still open gets spent".
Lean: avg_spread: rows of P sum to one, P f = f, finite state space, any constants m, M: (P V) i = V i - gap P f i with V = (M-f)(f-m). So "what is still open" is the bounded spread V relative to chosen constants m, M (free); the identity is per step, in expectation, at each state. "Exactly" is right for the identity. What is not in the Lean is any link from V to "open" in the project's sense; V is a variance-like quantity, and its meaning depends on m, M. The limit result (gaps_sum_tendsto_classes) gives a variance over closed classes, nothing about rate in time.
Verdict: unmarked reading (V = "what is still open"); "exactly" fine for the identity.
Reword: "in a finite chain, for a reading conserved on average, the expected spread (M-f)(f-m) after one step is the spread now minus the square gap, exactly, for any bounds m, M. Reading: that spread is what is still open to the reading."

4. "the same gap, for quantum channels, is a sum of squares that vanishes exactly where symmetry and conservation meet".
Lean: gap_eq_zero_iff says gap Phi A = 0 iff A K_i = K_i (Phi^dagger A) for every Kraus operator: intertwining A with its own image. With A fixed (Phi^dagger A = A) this is commuting with every Kraus operator (gap_eq_commutator_sum_of_fixed; fixed_and_square_iff_commute). The Lean never says "symmetry" here: covariance (Phi(A X A^dagger) = A Phi(X) A^dagger) is a different notion, and the module shows commuting is sufficient not necessary for it (ampDamp_covariant_not_commuting) and that a conserved Hermitian observable need not generate a symmetry (wall_conserved_not_symmetry, tiltChannel). The gap of a non-conserved A can also be zero or nonzero; "vanishes where symmetry and conservation meet" is vague about the clause "conserved".
Verdict: wrong as worded (symmetry is not what the Lean proves) / unmarked reading.
Reword: "vanishes exactly where the matrix commutes with every Kraus operator, when the dual map fixes it; in general, exactly where it intertwines each Kraus operator with its image."

4b. "the same gap" as the classical gap, by proof term.
Lean: classical_gap_of_conserved (SchwarzGap): for stochastic P, f with P f = f, the quantum gap of diag f at classicalChannel hP equals diag of the classical gap (MarkovConserved.gap, sum_j P i j (f j - f i)^2), proved by calling SymmetryLadderG.avg_sq_of_conserved. classical_gap_diagonal gives the general form (variance of one step, P(f^2) - (P f)^2), which equals the classical gap only when f is conserved. conserved_and_square_iff_by_kraus calls fixed_and_sq_iff_commute_of_hermitian at the channel with Kraus operators sqrt(P i j)|j><i|. So "same gap" is true for diagonal readings of that channel, with the conservation premise, not for every f, and "by proof term" holds as a call. Different definitions (MarkovConserved.gap vs SchwarzGap.gap); equal by theorem, not identical.
Verdict: fine but unclear; dropped premise (diagonal reading, conserved) in the opening line.
Reword: "the quantum square gap of a reading is, for the classical channel of a chain and a conserved reading, the chain's own square gap on the diagonal."

5. The line marked "Reading:" ("the symmetric laws physics states describe what returns. The theory's own subject, persistence that does not return, begins where they stop.")
It is marked as an interpretation, and it is one. But it is stronger than Finding 1 supports: the Lean gives a group on the core of a determined law at a fixed k, and says nothing of "the symmetric laws physics states". Also, "begins where they stop" is a claim about the theory's subject, outside the Lean. The second sentence is the project's own and is fine as a Reading; the first sentence reads as physics fact.
Verdict: unmarked reading inside the Reading (physics claim); the Reading itself is correctly labelled.
Reword: "Reading: if one takes the symmetric laws of physics to be laws on what returns, they sit on the core; persistence that does not return lies outside it."

6. Outside "Reading:", interpretations dressed as proof.
- "The kernel had no group as an object, no theorem relating symmetry to conservation in an open system, and no account of what survives a change of scale." This is a claim of absence, with no sweep named in the opening; also "relating symmetry to conservation in an open system" is now proved only as commuting (and the opening later says the Lean wall: conserved is not symmetry). Verdict: overstated; reword "found no" and say what is now proved ("commuting with every Kraus operator").
- "Three proved results carry the account" is fine as a count, but the "account" is an interpretation; the three sentences each need the premises of 1-4.
- "several tied to it by proof": needs "to the kernel" named (e.g. Becoming.Kernel.Enriched import in SchwarzGap); RESULT.md lists SchwarzGap importing landed Becoming.Kernel.Enriched and ConjugateDV/ReflectionPairing/RealStorage importing core modules. Supportable, but unnamed.

7. "17 Lean files" and "without contradiction".
RESULT.md: six core modules (ConjugatePairing, WeightedCourses, SymmetryLadder, CoarserSteps, RecurrentCore, ReturnInReadings) and eleven Mathlib-side files, = 17. Supportable. "Without contradiction": RESULT.md supports "every file compiles; core modules with_axioms {} ; Mathlib side only propext, Classical.choice, Quot.sound; no sorry/axiom/native_decide in source". That shows no extra axioms and that the files compile together under the Lean kernel, not "without contradiction" as a claim about the account; consistency of Lean's theory is not shown by this. The core is also built in a separate scratch package from the Mathlib files (they import core oleans). The seventh part itself says no reader has read this join and that the core was restored from cache (`ran: []`).
Verdict: 17 fine; "without contradiction" overstated/unclear.
Reword: "in 17 Lean files that compile together; the core six use no axiom, the other eleven only the standard three."

## Summary of severity
Most serious: (4) "symmetry" for what is commuting/intertwining, with the Lean itself proving conserved is not symmetry; (1) the dropped idempotent-scale premise and "act as a group" while the family's own group is not built. Then (2) dropped "never returns" and listed spaces; (3) "what is still open" is an unmarked reading of a spread with free bounds.
