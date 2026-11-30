# Row OE3 reads and fixes (1 December 2026)

The chain-length readers confirmed both bounds. The logic readers checked six underivability results witnessed by three frames. Claude Opus coordinated. Codex agents (`gpt-6.2-astra`, xhigh effort for the builds and high for the reads) wrote, read and revised the two modules. The reports below refer to the revisions their readers saw. The final source and axiom receipts are in the [OE3 results](../joined-9/RESULT.md#row-oe3-1-december-2026-chain-length-and-higher-order-logic).

## Chain length · `oe3-len`

The first reader found two medium issues and ten low ones. The original printer had skipped the attributed theorem `changes_zero`. The state-map inverse in the prose needed the bistochastic hypothesis. Amplitude damping shows why the distinction matters even on the identity. The other findings concerned dimension and invariance premises, the staircase witness, what the projection and kernel lemmas actually count, and the transfer from the papers. [First read](oe3-reads/oe3-len-READ-1.md)

The first revision added 12 theorems. It gives the exact two-Kraus witness, both inverse identities in the bistochastic case, and the criterion for a general channel’s state power to undo the dual power on the cumulative step. It proves the amplitude-damping counterexample for every positive power. The new example gives strictly nested algebras with identical ordinary projection images, both excluding (1,0). Their second-coordinate images over scalar first coordinates distinguish them. If B preserves W, the joint kernel of its actions on W and V/W embeds linearly in Hom(V/W,W). If B also preserves a complement of W, this kernel vanishes. The literature report supplies a paper construction attaining the general unital algebra height and corrects the block count, byline and theorem locators. The printer checks its list against the imported namespace and the log prints every one of the 78 names. [Revised module](../joined-9/symmetry-ladder/LengthFaithful.lean.txt) · [Literature report](LITERATURE-OE3.md)

The second reader confirmed the two headline bounds, all 12 additions and the complete receipt. One medium finding concerned finite dimension in the kernel-growth argument. Four low findings concerned the endpoint of the increasing chain, which power fixes the identity and on which domains the inverses act, invariance for the kernel estimate, and the witness’s adjacent-equality criterion at every k. After READ-2 the length lane made a second fix round covering all five docstring findings. The archived `LengthFaithful` is that final version. The module and its printer then both exited zero. [Recheck](oe3-reads/oe3-len-READ-2.md)

## Higher-order logic · `oe3-hol`

The first reader matched all 27 rules to soundness cases and checked that each of the six underivability proofs validates its entire premise theory in its countermodel. Two medium findings concerned placement of double negation and the use of a binary tree for P2. Four low findings concerned the axiom regimes of the original questions, underivability versus forcing a negation, maximal extensions in a preorder, and the universal quantifier over common future worlds in the potential equation. [First read](oe3-reads/oe3-hol-READ-1.md)

The revision derived weakening and shared-context cut, the double-negated WEM instance and its universal closure. It distinguished the latter from the underivable double negation of universally quantified WEM. The head identifies the binary-tree witness, the sheaves-on-ℝ question and the type-theoretic boundary. The forcing lemmas now specify an extension with no further distinct extension and test the potential equation at every common future world. [Revised module](../joined-9/symmetry-ladder/HigherOrder.lean.txt)

The second reader verified all six fixes and both derived structural rules. The logic lane’s final fix round addressed all four low findings from READ-2 in the archived `HigherOrder`. The P2 sentence identifies the register’s proposed sheaf interpretation, cut specifies its shared theory and remaining context, the local Boolean-map lemma states its two-point separation conclusion, and the extension lemma states validity of separation at every simple type. The final module and printer both exited zero. [Recheck](oe3-reads/oe3-hol-READ-2.md)

## Independent prose read

The independent reader reported four medium and nine low findings on 1 December. Each correction below was checked against the stored sources. The rows follow the order of the [original report](oe3-reads/READ-PROSE-OE3.md).

| Finding | Correction | Evidence |
|---|---|---|
| M1 · Path law | The front gives the stochastic kernel, finite law with the one-step property, natural filtration at deterministic n, and measurability and integrability from each state charged at n. | `PathUnique:657` |
| M2 · P1 | The register now gives both premises of the parity equivalence, unique choice into Bool and equality of the two constant Boolean functions on each empty proposition. | `ParityChoice:109` |
| M3 · P4 | The register identifies the equivalence for uniform readings on one claim. Its double-negation elimination result assumes both uniform readings and double-negation stability of solvability. | `WeightedCourses:2478,2493` |
| M4 · Channel powers | The front, index, results and register identify the two-sided domain as that of the j-fold **dual** map. Faithfulness gives equality with the stable domain for N > 0 and every j ≥ 2N − 2. | `IteratedChannel:435`, `LengthFaithful:651` |
| L1 · WEM | The glossary names excluded middle as the propositional comparison and decided equality at Ω as the higher-order question. | `PropModels:574`, `HigherOrder:137,752` |
| L2 · SOLV | The front and results place the state and action types, relation and weights outside the equivalence for each Q. Its right side asks whether that particular process admits a potential. | `HigherOrder:834–846` |
| L3 · Bistochasticity | The register gives the two steps. Dual faithfulness identifies the cumulative step with the right domain. Equal traces of the positive Schwarz gaps identify the right domain with the two-sided one. | `LengthFaithful:108`, `IteratedChannel:466` |
| L4 · P3 | The heading now specifies Boolean separation at every simple type in presheaf models on finite posets. | `HigherOrder:776,786` |
| L5 · Joint kernel | The lane summary and literature note give invariance of W for the embedding and invariance of a complement as well for vanishing. | `LengthFaithful:777,789,827` |
| L6 · Product example | The lane summary identifies two strictly nested algebras with equal ordinary projection images, both excluding (1,0). Their scalar fibers distinguish this pair. | `LengthFaithful:402` |
| L7 · Damping | The register and literature identify the numerical matrix and first-step example with the study’s specific channel `ampDamp`. | `GeneratorExchange:243`, `SchwarzGap:498,1370`, `LengthFaithful:267` |
| L8 · Open questions | The front and register scope the undetermined one-sided maxima to this study and name the faithful and unrestricted classes. The front likewise scopes the missing decay constants and the untested sharpness of the absorbing-chain factor. | `LengthFaithful:59–63`, `RateEnds:99–110` |
| L9 · Proof links | All five literature links to the Lean proof now resolve to the archived source. | [Stored LengthFaithful](../joined-9/symmetry-ladder/LengthFaithful.lean.txt) |

A script checked 238 index locators against declarations on the cited source lines. All 13 OE3 names also matched their qualified entries in the axiom logs.
