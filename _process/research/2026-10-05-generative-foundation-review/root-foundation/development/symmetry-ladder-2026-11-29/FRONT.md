# Return, symmetry and the square gap

*AI-written, 30 November 2026. Board row SY. Nothing here is landed. About 12 minutes. Every proved claim is listed with its theorem, file and premises in [INDEX.md](INDEX.md).*

## The question

Ren asked on 29 November 2026: "We have not really delved into group theory and quantum physics, and the most fundamental understandings of frontier physics. Uh, is our theory missing some pieces from there, and can they be put together coherently?"

## The answer

Yes. In what was swept on 29 November, the kernel had no group as an object, no theorem relating symmetry to conservation in an open system, and no account of what survives a change of scale. These are now proved in 17 Lean files beside the kernel, which build on at most the standard axioms. They fit together in this sense: they compile with the kernel, and several are proved by calling it (they build on `Kernel.Modal`, `Kernel.DissipativeOpen`, `Kernel.Enriched`, `Kernel.Diagonal`, `OperationalSpace` and the operator layer). Three results carry the account:
- At a step count k where taking k steps twice is the same as taking them once, what those k steps leave fixed is exactly what returns, and there the law can be undone.
- Along a course that never returns, any finite family of readings into a listed space reads two different stages alike.
- In a finite chain, for a reading conserved on average, the expected value of the spread (M − f)(f − m) falls at every step by exactly the square gap. In a quantum channel the analogous gap is a sum of squares, and for an observable conserved on average it is zero exactly where the observable commutes with every Kraus operator.

*Reading:* the spread is what is still open, and the square gap is the rate at which it is spent. If one takes the symmetric laws physics states as laws on what returns, then the theory's own subject, persistence that does not return, begins where they stop.

## Words used

- A **law** is a rule giving each configuration its next one. A configuration **returns** if some positive number of steps brings it back.
- A **reading** is a function of the configuration, what an observer sees of it. A **listed space** is one a finite list holds.
- A reading is **conserved on average** if its expected value after one step equals its value now. Its **square gap** at a state is the expected square of its change over one step.
- A **closed class** of a chain is a set of states the chain cannot leave and can move around in.
- A quantum **channel** is given by **Kraus operators**, matrices that together describe one step; its **dual map** says how an observable changes under that step.
- A **potential** assigns a value in a group to each point so that across each step the value after is the value before combined with the step's weight.
- An **orbit** is the sequence of configurations a law produces from a start; a **pre-period** and a **period** say after how many steps it starts repeating, and how often.
- Project words (kernel, Lean, board row, lane) are as in the repository's `theories/becoming/KERNEL.md` and `AGENTS.md`; named results from outside (Specker, CHSH, Mermin–Peres, Donsker–Varadhan) are in the table below.

For example: in a chain with two absorbing states, the chance of ending in the first is conserved on average. Its square gap at a state is the expected squared change of that chance in the next step; it is zero at the two absorbing states.

## What was found

**1. What returns at a fixed scale.** Take a determined law and a step count k at which taking k steps twice is the same as taking them once. The configurations those k steps fix are exactly the ones that return (`inCore_iff_returns`). There the residues modulo k form a group acting on those configurations, and every power of the law is the action of one residue (`coreFamily_eq_resAct`). Two residues can act alike (`resAct_not_faithful`), so the group of the powers themselves is not built. Such a k exists exactly where all orbits share one pre-period and one period (`idempotent_scale_iff`). Wherever every orbit returns from one common step on, what returns is exactly what can be reached at every step (`returns_iff_reachable_of_returning_after`). The statement of the repository's older `Law.returns_iff_always_reachable`, for a listed space, is now one call of it (`returns_iff_always_reachable_as_case`); the landed theorem keeps its own proof.

**2. Readings go blind on an open course.** Take a reading into a listed space that commutes with a reduced law on that space; from some step on it returns, at a coarser step k at which the reduced law's k steps twice are k steps once (`eventually_returning`). So a coarse reading of configurations and a coarse step in time meet in one statement. If no stage of a course returns, any finite family of readings into a listed space reads two different stages alike (`family_blind_on_open_course`). A single such reading does so from every step on, within a window the length of the list (`blind_from_every_step`). Under the successor on the natural numbers, the counters modulo m + 1 together tell every two numbers apart, while each one alone is blind (`successor_witness`).

**3. Symmetry and conservation in quantum channels.** For a trace-preserving channel given by Kraus operators:
- a matrix A and Aᴴ A are both fixed by the dual map exactly where A commutes with every Kraus operator (`fixed_and_square_iff_commute`); for a Hermitian observable, Aᴴ A is its square;
- a conserved isometry is always a symmetry of the channel (`covariant_of_fixed_isometry`);
- a conserved Hermitian observable need not generate one: a three-state channel conserves one whose exponential at time π is unitary and not a symmetry (`wall_conserved_not_symmetry`);
- under a faithful invariant state, conserved means commuting with every Kraus operator, with no condition on the square (`fixed_iff_commute_of_faithful_state`).

The quantum square gap is a sum of squares over the Kraus operators, so never negative, and it is zero exactly where the matrix intertwines each Kraus operator with its image (`gap_eq_sum_sq`, `gap_eq_zero_iff`). Where the channel's image of the identity is positive definite (`dualFaithful_iff_posDef`), the dual map restricts to an algebra automorphism of the subalgebra of matrices whose gap is zero at every iterate (`stable_automorphism`).

**4. The square gap and the spread still to come.** In a finite chain whose rows sum to one, take a reading f conserved on average and any bounds m and M. The expected value of (M − f)(f − m) after one step is its value now minus the square gap (`avg_spread`). For every stochastic chain, the expected gaps from any start sum to a convergent total (`gaps_sum_tendsto`). That total is the variance of f's value on the closed class the run enters (`gaps_sum_tendsto_classes`). Readings conserved on average correspond exactly to assignments of one value to each closed class (`conserved_eq_sum_classes`, `sum_conserved_classes`). A reading's diagonal commutes with the chain exactly where every distribution keeps both its mean and its mean square under one step (`baezFong_thm3`). The chain form of finding 3, that a reading and its square are conserved exactly where it is constant along every possible step, is the commutative case of the quantum theorem by proof term (`conserved_and_square_iff_by_kraus`).

**5. Potentials, loops and contextuality.** Give each step a weight in a group, let every step have a reverse of inverse weight, and choose a course from a base to every point. The products along the chosen courses form a potential exactly where every loop at the base has trivial weight (`potential_iff_loops_trivial`). Over the two-element group, Specker's three boxes and the CHSH game are cycles of odd weight (`Specker3.noGlobal`, `CHSH4.noGlobal`). The exact boundary, given decided equality of claims: a context of a parity system is the set of readings of some potential, hidden configurations allowed, exactly where it counts no claim, or two claims, an odd number of times (`readings_iff_oddCounted`). Every line of the Mermin–Peres square counts three, so lies outside (`MerminPeres.line_not_edges`). Separately: where the closure of a relation runs both ways, its invariants are closed under negation; the converse, over the types of one universe, is equivalent to double-negation elimination (`closure_symm_iff_dne`), and with the double negation left in it has an axiom-free proof (`closure_symm_unrefuted`).

**6. With finitely many states and actions, a storage exists exactly where no returning course gains.** For real-valued supplies, a nonnegative storage exists exactly where every returning course has nonnegative total supply (`storage_exists_iff_of_finite`). With infinitely many actions this fails even on two states (`Fan.no_storage`). On any space, a storage exists exactly where what courses can extract from each state is bounded (`storage_exists_iff`). In the axiom-free core, over an ordered scale whose addition is associative and commutative, a storage bounds every course, and with right cancellation one gaining cycle refutes every storage. Walls show each of these premises needed (`Walls.assoc_needed`, `Walls.course_needs_commuting`, `Walls.cycle_needs_commuting`, `Walls.cancellation_needed`).

**7. One conjugate for truth values and for relative entropy.** A conjugate is defined once, for a pairing valued in any ordered scale. At truth values, what a family of moves keeps and what a family of readings cannot see are conjugates (`kept_conj`, `unseen_conj`). Over the reals, with a full-support prior and θ > 0, the log-moment function and relative entropy divided by θ are conjugates of each other (`logMoment_conj`, `klCost_conj'`). The two instances share uniqueness and the triconjugate law, each on both sides (`conj_unique`, `conj'_unique`, `triconj_le_both`, `biconj_le_both`).

## What is known and what is ours

Most of the mathematics is known; this work adds the joins, the forms and the checking. Sources are in `review/LITERATURE.md`. "Secondary" means reached only through pages citing the source; "snippets" means through search snippets only.

| Finding | Literature |
|---|---|
| 1: what returns at a fixed scale | The idempotent power and the cyclic kernel of a finite monogenic semigroup |
| 2: counters separate the naturals | Residual finiteness of the integers (verified) |
| 3: gap, zero-gap algebra, multiplicativity | Choi 1974 (Schwarz inequality, multiplicative domain; secondary) |
| 3: conserved means commuting | Arias, Gheondea and Gudder 2002, for unital channels (secondary); here under a faithful invariant state instead |
| 3: conserved without commuting; the new tilt wall | Albert and Jiang 2014 show conserved quantities that do not commute (continuous time); the tilt wall was not compared with them |
| 3: the stable set and its automorphism | Rahaman 2017, unital trace-preserving case, in content; here under the faithfulness premise, which covers amplitude damping |
| 4: conserved readings and their squares; the commutation form | Baez and Fong 2013, Theorem 3, at a finite state space |
| 4: closed classes, absorption | Harmonic functions of a finite chain (snippets); the absorbing case after Kemeny and Snell (secondary) |
| 4: summed gaps as a variance | Doob's decomposition, here without a path measure |
| 5: potentials and parity cycles | Gain-graph balance (Zaslavsky, snippets); the odd-cycle case of Abramsky and co-authors' parity obstruction |
| 6: storage | Willems 1972, available storage (secondary; continuous time); Gallai on potentials and negative cycles (secondary) |
| 7: `Kept` and `Unseen`; the conjugate laws | Birkhoff polarity; Willerton's nucleus of a profunctor; Fenchel–Moreau. The Donsker–Varadhan side was not looked up |

Searched and not found, so ours in this form: the Mermin–Peres statement line by line, and faithfulness as the premise for the stable automorphism. Not searched as joins: the exact count of zero or two, the classical gap as the commutative case of the quantum one, and one conjugate law at both the polarity and relative entropy. The blindness of finite families is a pigeonhole argument.

## Reading

Where configurations can be listed, a law is invertible on what returns, and what returns is what a fixed scale leaves fixed. If physics' symmetric laws are laws on what returns, this is where they can hold. In a chain, a reading conserved on average is the average, over the closed classes a run may enter, of one value per class, and the square gap is the rate at which the spread still open is spent. In an open system nothing need return. Every listed reading that commutes with a reduced law returns eventually, and every finite family of listed readings is blind somewhere along a course that does not. That is the formal shape of the sentence in `AGENTS.md` that "A fixed value cannot be counted on to do this, ours included". Applying any of this to a real system is a recognition of premises, not a proof.

## Where the line ends

Recorded, each with its obstacle in the lane reports:
- removing decided equality from the parity theorem (no axiom-free proof found, and classically no counterexample can exist);
- Choi's characterization beyond one step, and Rahaman's splitting and peripheral spectrum;
- the faithful form of the residue group (finding the least period is classical);
- mixing of Kraus operators as necessary for covariance (needs uniqueness of Kraus representations);
- a rate of convergence, and a path measure.

Outside the finitary core by design: the thermodynamic limit, criticality and the continuum.

## How to check

The current tree is `joined-7/`; its `RESULT.md` has the commands.
- **Core:** six modules, 370 theorems, one joint scratch build, empty axiom report.
- **Mathlib side:** eleven files, 416 theorems, each compiled once. Axioms printed for every theorem: 414 on `propext`, `Classical.choice` and `Quot.sound`, 2 on none, none on anything else.
- **Reads:** two independent reads of the Lean, by readers who did not write it, on Opus and Sonnet (`review/READ-5-*.md`, `review/READ-6-*.md`); their findings were fixed, pushed to the end or recorded. This page was read by three more, on Sonnet and Haiku (`review/READ-7-*.md`), and corrected.
- **Not done:** no core run, render or gate. Nothing is registered or landed.

The earlier page, [THE-LADDER.md](NOTE.md), is kept as history.
