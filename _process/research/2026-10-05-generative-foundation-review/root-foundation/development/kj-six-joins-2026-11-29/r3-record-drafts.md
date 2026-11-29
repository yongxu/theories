# Record drafts for row KJ's third round

These drafts are for the batch that takes branch `claude/kj-round3-20261130`. Under board rule 10, the feature branch stops at its own Lean and its record drafts. The texts below need the core run's receipt before they can be bound, so they are not yet in the records. After the core run and `proof_uses.py`, apply them, re-point both records with `repoint.py --paths`, and render. Each `en` text is meant to be used as written. Shorten it only where a length check refuses it.

## polynomial-dynamic-interfaces-and-coupled-laxity

**`statement.en`:** unchanged.

**`laws`: add two entries after the SealedPairWitness law.**

1. *Every depth of sealing.*
   - `en`: "SealTree: over every finite tree of products (OpenSubLaxSim.compose) and sealings (OpenSubLaxSim.hide), the accumulated gain bound is bounded by the max of part gains and, at each seal, the hidden substrate's gain at the inner draw modulus (SealTree.gain_le, by induction with hide_gain_le as its seal step). Under one absorption condition, one outer excursion bound and one excursion bound per seal, the tree closes beside an outer substrate by one call of closed_lax_kernel_with (sealTree_closed_lax_kernel). hide_closed_absorb and hide_closed_lax_kernel are its case at pair (seal (leaf simC)) (leaf simD), with unchanged statements. NestedCellsWitness: for every n, a chain of n + 1 cells, each sealed with its own hidden substrate of range 240, keeps every level at or above 162 under every disturbance at Δ = ρ = 39, stride 1 (nest_lax_kernel). If every cell also leaks a constant 10 onto every kept site above, the absorption fails at 5 cells for every Δ ≤ 51 (leak_absorb_fails), and the outer level reaches 160 (leak_leaves)."
   - `declarations`: `Becoming.PolyComposition.SealTree`, `Becoming.PolyComposition.SealTree.gain_le`, `Becoming.PolyComposition.sealTree_closed_absorb`, `Becoming.PolyComposition.sealTree_closed_lax_kernel`, `Becoming.PolyComposition.hide_closed_absorb`, `Becoming.PolyComposition.hide_closed_lax_kernel`, `Becoming.PolyComposition.NestedCellsWitness.nest_tree`, `Becoming.PolyComposition.NestedCellsWitness.nestCert`, `Becoming.PolyComposition.NestedCellsWitness.nest_absorb`, `Becoming.PolyComposition.NestedCellsWitness.nest_lax_kernel`, `Becoming.PolyComposition.NestedCellsWitness.leak_absorb_fails`, `Becoming.PolyComposition.NestedCellsWitness.leak_leaves`. Check the namespaces against the receipt's audit before binding.
2. *Stride bound 2 or more.*
   - `en`: "With a stride bound Mstride ≥ 2, whatever σ, every closing's margin contains one drawn substrate step from the start, under any draw, because step_excursion holds for every macro draw (SubstrateLaxSim.drawn_step_le_of_excursion; closed_margin_drawn_step, composeList_floor_drawn_step, hide_margin_drawn_step, hide_margin_hidden_drawn_step). Over G240 every step is at least 120 (g240_step_ge), so the three-part composite that three_part_lax_kernel keeps at 188 at stride 1 certifies no floor above 120 at any stride bound of 2 or more (three_part_floor_le_of_stride_bound)."
   - `declarations`: the 11 theorems of `Becoming.StridedLaxComposition`, as named in its audit.

**`does_not_show`.**
- Replace "Every instance has block stride 1, so the excursion accumulation (β, η, the iterate) is proved and not exercised." with: "Every instance has block stride 1, so the excursion accumulation (β, η, the iterate, and SealTree's per-seal conditions) is proved and not exercised. At stride bound 2 or more each margin contains a fully drawn substrate step (closed_margin_drawn_step and its siblings), so over G240 the three-part composite certifies no floor above 120 (three_part_floor_le_of_stride_bound); no coupled instance at stride 2 or more is built. A fix would measure the substrate's excursion against a macro path within the block."
- Replace the "Depth is stated at 2 only: …" entry with: "One theorem covers every finite tree of sealings, but one sampling schedule σ serves every level, the kept half of the inner epoch is existential in time, and the hidden sites receive no environment draw. Gains and ε combine by max, and draw moduli add only within a level. Each seal passes inner draws outward only through its supplied kept modulus. In NestedCellsWitness that modulus is constant in depth by the instance's own lemma (nestKeep_lip), not by the tree; with the inner draw modulus in its place nothing absorbs below Δ = 400 for n = 1 to 9 (computed outside Lean)."
- Add a `non-implication` entry, with witness `Becoming.PolyComposition.NestedCellsWitness.nest_lax_kernel`: "The nested instance shows the theorem over depth applies, not that it is needed: enumeration outside Lean finds least level 193 at 1 to 4 cells, against the theorem's 162. The leak contrast shows a weight the macro omits, summed through the seals: one cell leaking 50 gives the same outer course."
- Replace the `non-implication` entry on ThreePartWitness ("the box x ∈ [194,198] … is inductive") with: "The instance shows the N-part theorem applies, not that it is needed. At unit stride no instance can show more: the set the theorem certifies is itself a fine certificate (unit_stride_certificate; for this instance three_part_fine_certificate, floor 188), and the box x ∈ [194,198], u_i ∈ [97,100] is inductive (exhaustive enumeration, not Lean), floor 194 against 188. floor_not_inductive_under_caps is about the caps' box u ≤ 121."

**`next_delta.en`:** "A sampling schedule per level (needs an open-boundary block coarsening), environment draws on hidden sites, a kept modulus computed by the tree, and a substrate excursion measured within a block, so that a coupled instance at stride 2 or more exists; \"needed\" for a family over a parameter; then dynamic re-registration and coupled envelopes in the whole spine."

**`proof_bindings`:** add `Becoming.StridedLaxComposition`, with the same receipt and pointer shape as the other modules. `Becoming.SealedLaxComposition` and `Becoming.OpenLaxComposition` are already bound and will drift, so re-point them.

**`history`:** add an entry dated 30 November 2026: "Row KJ, third round (Ren's word 'Yes, and explore'): SealTree, one closing over every depth of sealing, with depth 2 as its case and NestedCellsWitness over every n; StridedLaxComposition, the obstruction at stride bound 2 or more; at unit stride the certified set is a fine certificate, so 'needed' is withdrawn there."

## lax-multi-scale-viability

**`laws`: add one entry.**
- `en`: "At unit stride, the set the lax theorem certifies (LaxSim.certifiedSet: the slack balls of radius Δ around the macro certificate's points, in their epochs) is invariant under the fine step, from sim_block at a one-letter word and α Δ + ε ≤ Δ (certifiedSet_invariant). With the margin, it is a fine Viability.Certificate (unit_stride_certificate). So at stride 1 the theorem's floor is the floor of a closed set of that shape."
- `declarations`: `Becoming.LaxSim.certifiedSet`, `Becoming.LaxSim.certifiedSet_start`, `Becoming.LaxSim.certifiedSet_invariant`, `Becoming.LaxSim.unit_stride_certificate`, `Becoming.PolyComposition.ThreePartWitness.three_part_fine_certificate`.

**`does_not_show`:** add a `scope` entry: "Against every closed set, no instance makes the lax theorem needed at any stride, since the reachable set is closed and gives the true floor. At unit stride it is not needed even against unions of |K| boxes cut by the epochs. What the theorem gives is a certificate from macro data, not a floor that no search over such sets would find."

**`proof_bindings`:** re-point `Becoming.MultiScaleViability` and `Becoming.OpenLaxComposition` after the core run.

**`history`:** add an entry dated 30 November 2026, for row KJ's third round, naming `unit_stride_certificate`.

## Other owed items for the batch

- Core run on the branch tree. It is the first compile of the root `Becoming.lean` with `import Becoming.StridedLaxComposition`. `check_becoming.py` CORE and the rule-nine pin are already at 463.
- The repin chain after the core run, including `EXPECTED_FROZEN_CORE_BECOMING_TREE_AUDITED` in `check_concern_emergence.py`, which goes up by one for the new core file.
- `proof_uses.py --build`, the package receipts whose inherited core bytes changed, the re-point of the two records above, and the render.
- From branch `claude/kj-round3-tellings-20261130`: the KERNEL.md sealing paragraph cites both records above, so it lands with their changes in the same batch; re-point `scale-irreducibility-hierarchy` (its reviewed source `experiments/scale-irreducibility-lab/README.md` changed in its correction paragraph), and render `concern-emergence-and-open-ontology-phases` after its receipt stamp was brought to `20261129T205009.403701Z` in the JSON. Generated pages (`LEAN-INDEX.md`, the lean-declarations parts, the atlas) come from the render and are not edited by hand.
