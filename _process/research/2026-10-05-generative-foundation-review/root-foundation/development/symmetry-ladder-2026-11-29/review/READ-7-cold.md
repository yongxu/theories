# READ-7: cold read of FRONT.md

Reader: educated newcomer, knows mathematics and physics in general terms, has not seen this project, does not read Lean. Read once, top to bottom. No other file opened.

## 1. What I understood (at most 120 words)

The page asks whether a theory of persistence and wisdom is missing pieces from group theory and quantum physics, and whether they fit together. Its answer is yes: seven additions, proved in Lean and set beside the kernel. Three results carry it. First, where a law returns, it can be undone and its powers form a group. Second, on a course that never returns, every finite set of readings is blind: two different stages look alike. Third, in a finite chain, and for quantum channels, a "square gap" measures how fast what is still open gets spent, and it vanishes where symmetry and conservation meet. The closing reading says symmetric laws describe what returns, and the theory's subject begins where they stop.

## 2. Where I got lost

- "The kernel had no group as an object" (answer section). "Kernel" is never defined; I could not tell whether it is a theory, a file or a set of laws.
- "These now stand beside the kernel in 17 Lean files, without contradiction, several tied to it by proof." Which ones are tied, and by what proof, is not said. "Lean" is named but not explained.
- "Take a reading into a space a list holds." "Reading" is the page's central word and is never defined. "A space a list holds" is unclear.
- "its powers are residues modulo k acting onto the group the powers form, though not always faithfully." "Residues", "acting onto", and "faithfully" are each undefined and stacked in one clause.
- "Such a k exists exactly where all orbits share one pre-period and one period." "Orbit", "pre-period" and "period" are not explained.
- "the repository's older `Law.returns_iff_always_reachable` is now a call of it." Internal naming; a reader cannot tell what "a call of" means.
- "reads two different stages alike, and does so from every step on." "Stages" and "blind" are used without a plain meaning. The next sentence (counters modulo m) is the first hint, and "counters" is not explained either.
- "a conserved isometry is always a symmetry of the channel", "its exponential at time π is unitary and not a symmetry". "Isometry", "exponential of an observable", "unitary" and "symmetry of a channel" are stacked with no gloss.
- "an observable and its square are both conserved by the dual map exactly where the observable commutes with every Kraus operator." "Dual map", "conserved", "commutes" and "Kraus operator" are all undefined. This is the first place a newcomer is fully stuck.
- "The quantum square gap is a sum of squares over the Kraus operators ... zero exactly where the matrix intertwines each Kraus operator with its image." "Intertwines", "image" and "the matrix" are not explained; "square gap" itself is never given a formula in words.
- "the dual map is an algebra automorphism of the matrices whose gap is zero at every step." Dense; "stable" and "automorphism" are not glossed.
- "take a reading f conserved on average and bounds m and M." "Bounds" and "conserved on average" are undefined, and "f" appears without saying it is a reading.
- "The spread still to come, (M − f)(f − m), falls in expectation by exactly the square gap at every step." The square gap has still not been defined, so the claim cannot be followed. "Spread still to come" is a metaphor with no formal anchor on the page.
- "the variance of f's value on the closed class the run enters." "Closed class" and "the run" are not defined.
- "A reading's diagonal commutes with the chain exactly where every distribution keeps both its mean and its mean square under one step." Several undefined objects in one sentence ("diagonal", "chain", "distribution" as an object acted on).
- "Give each step a weight in a group ... a course from a base to every point is chosen". "Weight", "base", "course", "step" and "potential" are used in quick succession. "Course" is also used for what finding 2 calls a "course that never returns", so the term reads as a settled concept but is not defined.
- "Over the two-element group this is the parity of a cycle: Specker's three boxes and the CHSH game are odd cycles." "Specker's three boxes", "CHSH game" and "odd cycle" get no explanation. This is the densest sentence on the page.
- "a context of a parity system is the set of readings of some potential, hidden configurations allowed, exactly where it counts no claim, or two claims, an odd number of times." This is the hardest sentence to parse. "Context", "parity system", "claims" and "hidden configurations" are not explained, and "counts ... an odd number of times" has no referent.
- "Every line of the Mermin–Peres square counts three, so lies outside (`line_not_edges`)." Counts what? The Mermin–Peres square is not introduced.
- "where the closure of a relation runs both ways, its invariants are closed under negation ... is exactly double-negation elimination." Logic jargon, and "axiom-free" (appears in section 5) is a Lean term not explained anywhere.
- "a nonnegative storage exists exactly where every returning course has nonnegative total supply." "Storage" and "supply" are undefined; the notion of storage is never described in words.
- "With infinitely many actions this fails even on two states (`Fan.no_storage`)." "Actions" and "states" are not introduced in the answer's terms; "Fan" is an internal name.
- "a conjugate is defined once, for a pairing valued in any ordered scale. At truth values, what a family of moves keeps and what a family of readings cannot see are conjugates." Almost no words here are explained. "Conjugate", "pairing", "ordered scale", "moves" and "truth values" are all new.
- "the log-moment function and relative entropy are conjugates of each other." Relative entropy is standard, but "log-moment function" and "full-support prior" are not.
- "The ... triconjugate law, each on both sides." Undefined.
- Table in "What is known and what is ours": "Birkhoff polarity", "Willerton's nucleus of a profunctor", "Fenchel–Moreau", "Gain-graph balance (Zaslavsky, snippets only)", "the idempotent power and the cyclic kernel of a finite monogenic semigroup", "Doob's decomposition". These are names for a specialist reader; none is explained.
- "Where the line ends": "removing decided equality from the parity theorem", "the faithful form of the residue group", "mixing of Kraus operators as necessary for covariance (needs uniqueness of Kraus representations)". Nobody without the project can parse these.
- "Donsker–Varadhan side was not looked up." Named but unexplained, and it is unclear why it matters.
- "Board row SY" (header) and "lane reports", "joined-7/", "RESULT.md", "scratch build", "axioms printed" (How to check). Project-internal references that a newcomer cannot follow.

## 3. Sentences that read as claims I could not tell were checked, or that sound bigger than the page supports

- "Yes. The kernel had no group as an object, no theorem relating symmetry to conservation in an open system, and no account of what survives a change of scale." This is the page's main answer and it is a strong negative claim about an existing theory. The page does not say how the kernel was checked to lack these, beyond the "sweep" in the table.
- "can they be put together coherently?" answered with "without contradiction." No consistency argument is given; "without contradiction" reads as a checked fact, and "How to check" says nothing about it.
- "The theory's own subject, persistence that does not return, begins where they stop." A philosophical claim stated as the reading of a formal result; the page's own rule (a reading is not a proof) is not applied to it.
- "the square gap ... is exactly the rate at which what is still open gets spent." "Spent" is a metaphor. The theorem (`avg_spread`) concerns an expected decrease of a spread; calling it "what is still open gets spent" goes beyond it.
- "every finite family of finite readings goes blind." "Goes blind" overstates the theorem, which says two different stages read alike, under stated premises (an open course, the reading not returning).
- Reading paragraph: "In an open system nothing need return, every finite reading returns anyway, and every finite family of readings is blind somewhere." This contradicts finding 2, where a reading returns only if it commutes with some coarser law. The paragraph drops that condition and states something stronger than the findings support.
- "which is where symmetric laws of the kind physics states can hold." Asserted, not shown; no example of a physical law is worked through.
- "the formal shape of the project's sentence that a fixed value cannot be counted on, ours included." It claims a correspondence with an unnamed project sentence. A reader cannot check it.
- "the same gap, for quantum channels, is a sum of squares that vanishes exactly where symmetry and conservation meet." Stated as a single neat unification; "symmetry and conservation meet" is not defined or tied to a named theorem in the answer.
- "Most of the mathematics is known; this work adds the joins, the forms and the checking." A modest and fair statement. It sits uneasily beside "Not found in what was searched, so ours in this form," which is a claim of novelty resting on a search that is not described.
- "Every proved claim is listed with its theorem, file and premises in INDEX.md." INDEX.md was not read by me (instructed not to open it), so I cannot confirm this.
- "Axioms printed for every theorem: 414 on `propext`, `Classical.choice` and `Quot.sound`, 2 on none." Checkable only by a Lean reader; a newcomer has to take it on trust.
- "The last round's new Lean has not been read separately." Honest, but it sits in the middle of "How to check" and can be missed.

## 4. Jargon a newcomer would need explained

Most important, and not explained on the page:
- **reading** (the page's central word; never defined)
- **square gap** (named repeatedly; no formula in words)
- **Kraus operator** and **trace-preserving channel** (quantum; not explained)
- **dual map** (not explained)
- **conserved / conserved on average** (used throughout; not defined)
- **closed class**, **chain** (stochastic), **rows sum to one** (only partly explained by the table entry)
- **potential** (partly defined by the condition in finding 5, not in words)
- **conjugate** (named as "defined once, for a pairing"; no gloss of the idea)
- **storage** and **supply** (not explained)
- **orbit**, **pre-period**, **period**, **residue group**, **faithful**, **automorphism**, **isometry**, **unitary** (the first few are standard in algebra but not glossed for a non-specialist)

Named with no explanation at all (specialist or internal): Specker's three boxes; CHSH game; Mermin–Peres square; parity system; context; decided equality; double-negation elimination; axiom-free; Birkhoff polarity; Willerton's nucleus of a profunctor; Fenchel–Moreau; triconjugate law; log-moment function; Donsker–Varadhan; Gallai; Zaslavsky gain graph; Doob's decomposition; Kemeny and Snell; Rahaman splitting; Choi characterization; monogenic semigroup; Board row SY; Lean; kernel.

Explained or partly explained: "conserved" (via "returns"/"invariant" in the reading paragraph, loosely), "blind" (via counters modulo m), "the spread" (via the formula (M − f)(f − m)), "Lean" (only as "17 Lean files").

## 5. Did the page answer its question?

Partly. It answers "yes, there are pieces missing and they are added," and it gives seven numbered findings with theorem names. But the question's second half, whether the pieces "can be put together coherently," is answered by a single phrase ("without contradiction") and by a short closing reading. The seven findings read as a catalogue of separate results: I could not see how the group, the blindness, the square gap, the potentials and the conjugate are one thing, and the page does not show it. The reading paragraph is the nearest thing to a unifying argument, but it is short, uses terms the page never defined, and contradicts finding 2 on whether every finite reading returns. The one change that would help most: a short glossary at the top defining four terms in plain words (reading, square gap, Kraus operator or channel, closed class), plus one worked example from a physical system, and a rewrite of the reading paragraph so that it states the commuting condition from finding 2 and says what coherence means here.
