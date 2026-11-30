# Return, symmetry and the square gap

*AI-written, 30 November 2026. Board row SY. Of this, the blindness of readings in finding 2 is landed in `Recurrence`; the rest is a study. About 15 minutes. Every proved claim is listed with its theorem, file and premises in [INDEX.md](INDEX.md).*

## The question

Ren asked on 29 November 2026: "We have not really delved into group theory and quantum physics, and the most fundamental understandings of frontier physics. Uh, is our theory missing some pieces from there, and can they be put together coherently?"

## The answer

Yes. In what was swept on 29 November, the kernel had no group as an object, no theorem relating symmetry to conservation in an open system, and no account of what survives a change of scale. These are now proved in 22 Lean files beside the kernel, which build on at most the standard axioms. They fit together in this sense: they compile with the kernel, and several are proved by calling it (they build on `Kernel.Modal`, `Kernel.DissipativeOpen`, `Kernel.Enriched`, `Kernel.Diagonal`, `OperationalSpace` and the operator layer). Three results carry the account:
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
- An **orbit** is the sequence of configurations a law produces from a start; a **pre-period** and a **period** say after how many steps it starts repeating, and how often. The **least period** is the smallest such period.
- A type has **decided equality** if for any two of its elements one can tell whether they are equal; classically every type has it, but the axiom-free core cannot assume it. **Weak excluded middle** says that every proposition is either refuted or cannot be refuted. It is weaker than excluded middle and has no axiom-free proof.
- Project words (kernel, Lean, board row, lane) are as in the repository's `theories/becoming/KERNEL.md` and `AGENTS.md`; named results from outside (Specker, CHSH, Mermin–Peres, Donsker–Varadhan) are in the table below.

For example: in a chain with two absorbing states, the chance of ending in the first is conserved on average. Its square gap at a state is the expected squared change of that chance in the next step; it is zero at the two absorbing states.

## What was found

**1. What returns at a fixed scale.** Take a determined law and a step count k at which taking k steps twice is the same as taking them once. The configurations those k steps fix are exactly the ones that return (`inCore_iff_returns`). There the residues modulo k form a group acting on those configurations, and every power of the law is the action of one residue (`coreFamily_eq_resAct`). Two residues can act alike (`resAct_not_faithful`). Where r is the least period of the law on those configurations, r divides k, two residues act alike exactly when they agree modulo r, and the residues modulo r act faithfully (`resAct_faithful_of_least`). The least period is found wherever a list holds those configurations and, for each listed configuration and each positive step count below k, it is decided whether that many steps bring it back if it is one of them (`resAct_faithful_of_listed`). That the residues act faithfully modulo some r for every law on every type of one universe, with nothing decided, is equivalent to weak excluded middle together with decided equality of every type (`resFaithful_iff_wem_deceq`). With classical logic the least period always exists, and the faithful group is `ZMod r` (`residue_period`). Such a k exists exactly where all orbits share one pre-period and one period (`idempotent_scale_iff`). Wherever every orbit returns from one common step on, what returns is exactly what can be reached at every step (`returns_iff_reachable_of_returning_after`). The statement of the repository's older `Law.returns_iff_always_reachable`, for a listed space, is now one call of it (`returns_iff_always_reachable_as_case`); the landed theorem keeps its own proof.

**2. Readings go blind on an open course.** Take a reading into a listed space that commutes with a reduced law on that space; from some step on it returns, at a coarser step k at which the reduced law's k steps twice are k steps once (`eventually_returning`). So a coarse reading of configurations and a coarse step in time meet in one statement. If no stage of a course returns, any finite family of readings into a listed space reads two different stages alike (`family_blind_on_open_course`). A single such reading does so from every step on, within a window the length of the list (`blind_from_every_step`). Both are landed, as `Law.family_blind_on_open_course` and `Law.blind_from_every_step` in `Recurrence`. Under the successor on the natural numbers, the counters modulo m + 1 together tell every two numbers apart, while each one alone is blind (`successor_witness`).

**3. Symmetry and conservation in quantum channels.** For a trace-preserving channel given by Kraus operators:
- a matrix A and Aᴴ A are both fixed by the dual map exactly where A commutes with every Kraus operator (`fixed_and_square_iff_commute`); for a Hermitian observable, Aᴴ A is its square;
- a conserved isometry is always a symmetry of the channel (`covariant_of_fixed_isometry`);
- a conserved Hermitian observable need not generate one: a three-state channel conserves one whose exponential at time π is unitary and not a symmetry (`wall_conserved_not_symmetry`);
- under a faithful invariant state, conserved means commuting with every Kraus operator, with no condition on the square (`fixed_iff_commute_of_faithful_state`).

The quantum square gap is a sum of squares over the Kraus operators, so never negative, and it is zero exactly where the matrix intertwines each Kraus operator with its image (`gap_eq_sum_sq`, `gap_eq_zero_iff`). Where the channel's image of the identity is positive definite (`dualFaithful_iff_posDef`), the dual map restricts to an algebra automorphism of the subalgebra of matrices whose gap is zero at every iterate (`stable_automorphism`).

Choi's characterization holds at every step. The channel taken k times is a channel. Its zero-gap set is Choi's one-sided multiplicative domain of the dual map taken k times, and its multiplicative domain is the two-sided one (`iterChannel`, `coe_zeroGap_iterChannel`, `coe_multDomain_iterChannel`). With no premise, the stable set is the intersection of these zero-gap sets (`stableZeroGap_eq_iInf_zeroGap`). For every channel, the matrices split into two parts: the span of the dual map's eigenvectors for eigenvalues of modulus one, and the matrices whose iterates under the dual map tend to zero (`isCompl_peripheral_decaying`). Under a faithful invariant state, the first part is the stable set. The modulus-one eigenvectors lie in it, the matrices split as the stable set plus the decaying part, and the dual map's spectrum there is its spectrum of modulus one (`peripheral_splitting_of_faithful_state`). The same splitting and spectrum hold for Rahaman's own object, the set of matrices in the two-sided multiplicative domain of every iterate, and there the dual map is an automorphism whose inverse is given by the state (`stableMultDomain_rahaman_of_faithful_state`). For unital channels, the case where the state is the identity, these are the automorphism, splitting and spectral parts of his theorem as the literature notes record it.

Two lists of Kraus operators give the same channel exactly where a unitary on the index mixes one into the other (`kraus_unitary_freedom`). So a channel commutes with conjugation by a matrix A exactly where such a mixing u satisfies Kᵢ A = A ∑ⱼ uᵢⱼ Kⱼ (`covariant_iff_mixing`). Every matrix has zero gap exactly where the channel is conjugation by one unitary (`zeroGap_eq_top_iff_conj`).

**4. The square gap and the spread still to come.** In a finite chain whose rows sum to one, take a reading f conserved on average and any bounds m and M. The expected value of (M − f)(f − m) after one step is its value now minus the square gap (`avg_spread`). For every stochastic chain, the expected gaps from any start sum to a convergent total (`gaps_sum_tendsto`). That total is the variance of f's value on the closed class the run enters (`gaps_sum_tendsto_classes`). Readings conserved on average correspond exactly to assignments of one value to each closed class (`conserved_eq_sum_classes`, `sum_conserved_classes`). A reading's diagonal commutes with the chain exactly where every distribution keeps both its mean and its mean square under one step (`baezFong_thm3`). The chain form of finding 3, that a reading and its square are conserved exactly where it is constant along every possible step, is the commutative case of the quantum theorem by proof term (`conserved_and_square_iff_by_kraus`).

**5. Potentials, loops and contextuality.** Give each step a weight in a group, let every step have a reverse of inverse weight, and choose a course from a base to every point. The products along the chosen courses form a potential exactly where every loop at the base has trivial weight (`potential_iff_loops_trivial`). Over the two-element group, Specker's three boxes and the CHSH game are cycles of odd weight (`Specker3.noGlobal`, `CHSH4.noGlobal`). The exact boundary, with nothing decided: a context of a parity system is the set of readings of some potential, hidden configurations allowed, exactly where the assignments on which the context's sum is even include the all-true one and are closed under conjunction (`readings_iff_evenClosed`). Up to a double negation, this says the context's sum is even under every assignment, or equals the sum of two listed claims (`evenClosed_iff_two`). Removing the double negation is equivalent to weak excluded middle, given a weak form of function extensionality as a premise (`two_form_iff_wem`). This is asked of every such context whose counted claims are, up to a double negation, equal or told apart by a map to the truth values. With decided equality of claims the boundary is a count: no claim, or two claims, counted an odd number of times (`readings_iff_oddCounted`). Every line of the Mermin–Peres square counts three, so lies outside (`MerminPeres.line_not_edges`). Separately: where the closure of a relation runs both ways, its invariants are closed under negation; the converse, over the types of one universe, is equivalent to double-negation elimination (`closure_symm_iff_dne`), and with the double negation left in it has an axiom-free proof (`closure_symm_unrefuted`).

**6. With finitely many states and actions, a storage exists exactly where no returning course gains.** For real-valued supplies, a nonnegative storage exists exactly where every returning course has nonnegative total supply (`storage_exists_iff_of_finite`). With infinitely many actions this fails even on two states (`Fan.no_storage`). On any space, a storage exists exactly where what courses can extract from each state is bounded (`storage_exists_iff`). In the axiom-free core, over an ordered scale whose addition is associative and commutative, a storage bounds every course, and with right cancellation one gaining cycle refutes every storage. Walls show each of these premises needed (`Walls.assoc_needed`, `Walls.course_needs_commuting`, `Walls.cycle_needs_commuting`, `Walls.cancellation_needed`).

**7. One conjugate for truth values and for relative entropy.** A conjugate is defined once, for a pairing valued in any ordered scale. At truth values, what a family of moves keeps and what a family of readings cannot see are conjugates (`kept_conj`, `unseen_conj`). Over the reals, with a full-support prior and θ > 0, the log-moment function and relative entropy divided by θ are conjugates of each other (`logMoment_conj`, `klCost_conj'`). The two instances share uniqueness and the triconjugate law, each on both sides (`conj_unique`, `conj'_unique`, `triconj_le_both`, `biconj_le_both`).

## What is known and what is ours

Most of the mathematics is known; this work adds the joins, the forms and the checking. Sources are in `review/LITERATURE.md`. "Secondary" means reached only through pages citing the source; "snippets" means through search snippets only.

| Finding | Literature |
|---|---|
| 1: what returns at a fixed scale; the least period | The idempotent power, the index and period, and the cyclic kernel of a finite monogenic semigroup; the period as `orderOf` in Mathlib |
| 2: counters separate the naturals | Residual finiteness of the integers (verified) |
| 3: gap, zero-gap algebra, multiplicativity | Choi 1974 (Schwarz inequality, multiplicative domain; secondary) |
| 3: conserved means commuting | Arias, Gheondea and Gudder 2002, for unital channels (secondary); here under a faithful invariant state instead |
| 3: conserved without commuting; the new tilt wall | Albert and Jiang 2014 show conserved quantities that do not commute (continuous time); the tilt wall was not compared with them |
| 3: the stable set and its automorphism | Rahaman 2017, unital trace-preserving case, in content; here under the faithfulness premise, which covers amplitude damping |
| 3: Choi at every step; the splitting and spectrum | Choi 1974 applied to powers; Rahaman 2017, Theorem 2.5, for unital channels (from the full text). Under a faithful invariant state, known in substance: Carbone and Jenčová 2019, and earlier work, as a reader summarised it from abstracts and memory |
| 3: unitary freedom; covariance as mixing; zero gap everywhere | Standard (unitary freedom of Kraus operators; a unital map multiplicative on all matrices is a unitary conjugation); not looked up here. The Lean's zero-gap form is for trace-preserving channels |
| 4: conserved readings and their squares; the commutation form | Baez and Fong 2013, Theorem 3, at a finite state space |
| 4: closed classes, absorption | Harmonic functions of a finite chain (snippets); the absorbing case after Kemeny and Snell (secondary) |
| 4: summed gaps as a variance | Doob's decomposition, here without a path measure |
| 5: potentials and parity cycles | Gain-graph balance (Zaslavsky, snippets); the odd-cycle case of Abramsky and co-authors' parity obstruction |
| 5: the boundary without decided equality | Classically, linear algebra over the two-element field; the constructive forms were looked for only lightly |
| 6: storage | Willems 1972, available storage (secondary; continuous time); Gallai on potentials and negative cycles (secondary) |
| 7: `Kept` and `Unseen`; the conjugate laws | Birkhoff polarity; Willerton's nucleus of a profunctor; Fenchel–Moreau. The Donsker–Varadhan side was not looked up |

Searched and not found, so ours in this form: the Mermin–Peres statement line by line, and faithfulness as the premise for the stable automorphism. Not searched as joins: the exact count of zero or two, the classical gap as the commutative case of the quantum one, and one conjugate law at both the polarity and relative entropy. The equivalences with weak excluded middle in findings 1 and 5 were looked for only lightly, by a reader with two web searches and memory, who judged them probably unwritten in this form and routine. The blindness of finite families is a pigeonhole argument.

## Reading

Where configurations can be listed, a law is invertible on what returns, and what returns is what a fixed scale leaves fixed. If physics' symmetric laws are laws on what returns, this is where they can hold. In a chain, a reading conserved on average is the average, over the closed classes a run may enter, of one value per class, and the square gap is the rate at which the spread still open is spent. In an open system nothing need return. Every listed reading that commutes with a reduced law returns eventually, and every finite family of listed readings is blind somewhere along a course that does not. That is the formal shape of the sentence in `AGENTS.md` that "A fixed value cannot be counted on to do this, ours included". Applying any of this to a real system is a recognition of premises, not a proof.

## Where the line ends

The five items the fifth part left recorded are the parity boundary with nothing decided (finding 5), Choi's characterization at every step, Rahaman's splitting and spectrum (finding 3), the faithful residue group (finding 1), and mixing as necessary for covariance (finding 3). A critic on another model judged each at its end, by the Lean signatures, before a last pass built the join of the channel items and corrected the remaining wording. Each ends in a theorem, or in a theorem saying why it cannot go further together with its strongest true form. Each premise is walled in the Lean, apart from the open entries below, with two exceptions. The parity item's premise on claims listed without repetition is bracketed between two principles. Its stability premise is reduced exactly to a principle, which is walled to double-negation elimination under one further premise.

Still short, each with its end form as one Lean line in `review/REGISTER-SIX.md`:
- joins across the items, not made. These are the iterates of a channel against its two parts; zero gap everywhere across the three channel files; a unitary symmetry keeping the gap's sets; and the residue group's order in the spectrum of the channel a determined law gives. The last is the one place where the row's group and its spectrum would meet;
- smaller ends inside the items: a sharper bound on the step where the stable set is reached; whether one equal step of the iterates gives the next without faithfulness; the two parts as invariants of the Kraus freedom; the Gram step as an equivalence on a finite span; and the decaying stable matrices as an ideal;
- whether the two-claim parity form, for claims listed without repetition, is exactly the principle that distinct points are told apart by a map to the truth values;
- four facts about models, and one wall for the converse of a spectral equality, argued and not stated in Lean;
- a rate of convergence, and a path measure.

Outside the finitary core by design: the thermodynamic limit, criticality and the continuum.

One small part has landed in the axiom-free core, on 30 November in train TR-30B: the windowed pigeonhole and the blindness of readings behind finding 2, now in `Recurrence`. They call the kernel's pigeonhole law (`Prelude.revisits_within`), and the older `Recurrence.revisits_from` and `present_forgets` are now their calls. What returns at a fixed scale (finding 1) is the first candidate after it, if row KP gives return a row of its own or another region comes to call it. It would go into `Attraction`, with its period lemma re-proved from `Prelude.revisits_within`, or into a landed module that imports both `Attraction` and `Learning`. The rest stays here as a study.

## How to check

The current tree is `joined-9/`; its `RESULT.md` has the commands.
- **Core:** six modules, 556 theorems, one joint scratch build, empty axiom report.
- **Mathlib side:** sixteen files, 885 theorems, each compiled once. Axioms printed for every theorem: 871 on `propext`, `Classical.choice` and `Quot.sound`, 8 on `propext` and `Quot.sound`, 4 on `propext` alone, 2 on none, none on anything else.
- **Reads:** two independent reads of the Lean of the first five parts, by readers who did not write it, on Opus and Sonnet (`review/READ-5-*.md`, `review/READ-6-*.md`); their findings were fixed, pushed to the end or recorded. The sixth part's five items were each read by four adversarial readers and judged by a critic on another model (`review/SIX-CRITIC.md`). Then they were closed with one more reader per item, a second critic and a last read (`review/REGISTER-SIX.md`). This page was read by three readers on Sonnet and Haiku before the sixth part (`review/READ-7-*.md`), and its sixth-part sentences by one more.
- **Not done** for the study: no core run, render or gate, and nothing of it is registered. The landed part is in the core receipt `20261130T063548.155827Z`.

The earlier page, [THE-LADDER.md](NOTE.md), is kept as history.
