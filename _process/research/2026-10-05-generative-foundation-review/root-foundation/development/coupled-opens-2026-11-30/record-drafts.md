# Record drafts for row CL

These drafts are for the batch that takes branch `claude/coupled-opens-20261130`. Under board rule 10, the row stops at its own Lean and its record drafts. The texts below need the core run's receipt before they can be bound.

Order of work:
1. Core run.
2. `proof_uses.py`.
3. Apply these drafts.
4. Re-point the records with `repoint.py --paths`.
5. Render.

Each `en` text is meant to be used as written, and the batch writes the `zh` beside it. Before binding a declaration, check its namespace against the receipt's audit. Before a text says "X calls Y", check what the proof-use lister prints.

## polynomial-dynamic-interfaces-and-coupled-laxity

**`laws`: add three entries after law 12 (the stride bound).**

1. **Environment draws on hidden sites.**
   - `en`: "The world may draw on a sealed cluster's hidden sites. A lax simulation of the undrawn hidden substrate and a world draw at most E give one of the drawn substrate, with gain and one-step excursion at the draw radius shifted by E (SubstrateLaxSim.drawShift, drawShift_gain_β by rfl). OpenComponent.hideEnv, OpenSubLaxSim.hideEnv and the SealTree constructor sealEnv carry it. OpenComponent.hide is hideEnv at no draw by rfl, and OpenSubLaxSim.hide and the theorem SealTree.seal keep their statements as the case at no draw. hide_port_step_split, hide_excursion_bound and hide_gain_le were widened in place; their old statements are not kept as cases. HiddenDrawWitness: with the world's draw E = 12 on the hidden site of the sealed pair, at Δ = ρ = 39 and stride 1, the outer level stays at or above 161 and the hidden level at or above 146 under every disturbance (env_pair_lax_kernel; sealTree_closed_lax_kernel at the tree pair (sealEnv (leaf (clusterSim 2))) (leaf partSim)). The condition fails at every Δ ≤ 38 (env_pair_absorb_fails; without the draw it holds at 11, with floors 189 and 174). A four-step course takes the hidden level to 173 while the outer level rises to 201 (env_hidden_leaves), so the zero-draw hidden floor 174 is not a kernel once the world draws (env_breaks_zero_floor)."
   - `declarations`: `SubstrateLaxSim.drawShift`, `SubstrateLaxSim.drawShift_gain_β`, `OpenComposition.OpenComponent.hideEnv`, `OpenSubLaxSim.hideEnv`, `SealTree.sealEnv`, `HiddenDrawWitness.env_pair_absorb`, `HiddenDrawWitness.env_pair_lax_kernel`, `HiddenDrawWitness.env_pair_absorb_fails`, `HiddenDrawWitness.env_hidden_leaves`, `HiddenDrawWitness.env_breaks_zero_floor`.
2. **The excursion measured within a block.**
   - `en`: "Measured along a path within the block, the substrate's excursion no longer forces a fully drawn step into every margin. SubstratePathSim and OpenSubPathSim carry a path for each macro block, a drift δ bounding its moves, and a margin asked only along the paths of guarded macro states. closed_path_excursion_bound, closed_pathLaxSim and closed_path_lax_kernel_with close a component over a substrate in this form. closed_excursion_bound and closed_lax_kernel_with keep their statements and are its calls at the block-start path (toPath, δ = 0), and the type of closed_laxSim is unchanged. OpenSubPathSim.compose and composeListPathSim give the products. StrideTwoWitness: the closed three-part system and start that the block-start form caps at 120 certify floor 190 at block stride 2 (three_part_stride_two_lax_kernel; δ = 0, Δ = 7, one-point certificate at the fixed point tripleFix), and 189 with a path that moves inside the block (three_part_drift_one_lax_kernel; δ = 1, Δ = 8). At the whole-epoch drift δ = 120, this sufficient condition fails at every Δ ≤ 123 (uniform_drift_absorb_fails)."
   - `declarations`: the new declarations of `PolyComposition`, `OpenLaxComposition` and `StridedLaxComposition` named above, as their audits name them.
3. *(No third law; (c) and (a) are not built.)*

**Law 12 (the stride bound): change one clause.** Change "certifies no floor above 120 at any stride bound of 2 or more" to "certifies no floor above 120 at any stride bound of 2 or more under SubstrateLaxSim's block-start excursion".

**`does_not_show`.**
- **Replace DNS 5** ("Every instance has block stride 1, …") with: "Under the block-start excursion, every margin at stride bound 2 or more contains a fully drawn substrate step (closed_margin_drawn_step and its siblings), so over G240 the three-part composite certifies no floor above 120 (three_part_floor_le_of_stride_bound). Measured along a path within the block, the same system certifies 190 at stride 2 (StrideTwoWitness). That instance shows the path closing applies, not that stride 2 is needed: stride 1 certifies 188. SealTree's per-seal conditions and the hidden draw's + E are proved and not exercised (stride 1)."
- **Replace DNS 6.** Change "and the hidden sites receive no environment draw" to "the hidden sites receive a world draw only through hideEnv and sealEnv, which charge the hidden substrate the whole draw modulus of the cluster". Leave the rest of DNS 6 as it is.
- **Add a `non-implication` entry**, witness `HiddenDrawWitness.env_pair_lax_kernel`: "The hidden-draw instance shows the theorem applies, not that it is needed: enumeration outside Lean finds 1813 reachable states with least outer level 199 and least hidden level 172, against the theorem's 161 and 146."

**`next_delta.en`:** "A sampling schedule per level, through coarsenings that produce path simulations, with StrideTwoWitness's two-step simulations as their case (the boundary decided between a time-exact letter hypothesis and PhaseFree); a per-site draw modulus carried by the tree, with the hidden substrate charged its own sites; path versions of hide and SealTree; whether stride 2 is ever needed; then dynamic re-registration and coupled envelopes in the whole spine."

**`proof_bindings`:** re-point `OpenComposition`, `PolyComposition`, `OpenLaxComposition`, `SealedLaxComposition` and `StridedLaxComposition`.

**`history`:** add an entry dated 30 November 2026: "Row CL (the opens row KJ left): environment draws on hidden sites (hideEnv, sealEnv), with hide and SealTree.seal their case at no draw; the substrate excursion measured along a path within the block, with the old closings its calls and a coupled instance at stride 2 certifying 190 where the block-start form caps it at 120."

## lax-multi-scale-viability

**`laws`: add two entries.**

1. **The path form.**
   - `en`: "PathLaxSim measures a lax simulation's excursion along a path within each macro block, with a drift δ bounding the path's moves and a margin asked only at offsets inside a block. path_lax_kernel_of_certificate carries a macro certificate to a fine kernel under α Δ + ε ≤ Δ and that margin. lax_kernel_of_certificate keeps its statement and is its call at LaxSim.toPath, the block-start path with δ = 0."
   - `declarations`: `Becoming.PathLaxSim`, `Becoming.LaxSim.toPath`, `Becoming.path_lax_kernel_of_certificate`.
2. **A certificate for a family.**
   - `en`: "One lax certificate for a family of fine processes (FamilyLaxViability). A fine set serves the whole family when it is a certificate of the pooled law, in which the member may change at every step (Viability.certificate_pooled_iff). 'Needed for a family' is a proposition that can fail (LaxSim.FamilyNeeded, LaxSim.LaxNeededForFamily): the shared macro data certify every member with common epochs, and no set of a given shape containing the start is a certificate of the pooled law. Against every set this is the pooled law having no kernel at the start (familyNeeded_iff, a call of Viability.kernel_iff_certificate). At unit stride, with common epochs and a member, it never holds (unit_stride_not_needed): the union of the members' certified sets is a certificate of the pooled law (family_unit_stride_certificate, which calls unit_stride_certificate and certifiedSet_invariant). A JoinClosed family needs nothing (JoinClosed.pooled_kernel). At stride two, SwitchedDrainWitness is a family that one identity macro with σ k = 2k, K = {40} and Δ = 0 certifies at floor 39 for each member, while the pooled law reaches (40 − n, n) for every n (needed, lax_needed). That family is not JoinClosed, and no unit-stride family with common epochs certifies its members (stride_needed). Held for a whole block, the same data keep the floor (dwell_kernel). With epochs specific to each member, the weaker Certifies holds together with FamilyNeeded (orbit_weak_needed, orbit_not_common), which is why common epochs are in the definition."
   - `declarations`: the declarations of `Becoming.FamilyLaxViability` named above, as its audit names them.

**`does_not_show`.**
- **Change the scope entry on "needed".** It currently says "Against every closed set, no instance makes the lax theorem needed …". Add: "For a family over a parameter it can be needed: at stride two SwitchedDrainWitness is certified for every member while the pooled law has no kernel; at unit stride with common epochs it cannot (unit_stride_not_needed)."
- **Add a `scope` entry:** "The general dwell-time law is not proved: that uniform block-level certification is robust when switches cannot fall inside a block is a reading of SwitchedDrainWitness and dwell_kernel, not a theorem. The hypotheses of stride_needed are shown satisfiable only by argument."

**`next_delta.en`:** "certifiedSet, unit_stride_certificate and comp for PathLaxSim; the dwell-time law for families; a coupled family at stride 2 or more; real or stochastic contraction bounds for the macro guarantees in a Mathlib periphery module."

**`proof_bindings`:**
- Add `Becoming.FamilyLaxViability`, with the same receipt and pointer shape as the other modules.
- Re-point `Becoming.MultiScaleViability`.

**`dependencies`:** add `becoming-context-coherence`, the record that holds `pooledLaw`. Check that it exists under that id.

**`history`:** add an entry dated 30 November 2026: "Row CL: the excursion measured along a path within the block (PathLaxSim), with lax_kernel_of_certificate its call; a certificate for a family (FamilyLaxViability): needed as a proposition that can fail, never needed at unit stride with common epochs, needed at stride two."

## kept-at-the-length-of-a-list

**Law 1, after its first sentence, add:**
"Exactly: given a monotone step, a start inside V₀ and a list holding V₀, the iterate at the list's length is the kernel at every state exactly when every class the step preserves lies in V₀ (Iteration.iter_iff_gfp_iff_bounded). iter_iff_gfp is one call of Iteration.iter_iff_gfp_of_bounded, which needs only that bound. In OneMoveKeeps the kernel's verdict at 0, 1 and 2 is reached by evaluation (box_kernel_computed). Without the guard in the step, every other premise holds and the bound fails: state 1 is in the guard and the kernel but not in the iterate (unguarded). For a step that is not monotone (the observed-control operator of ObservedControl's Fork), the iterates oscillate, and at the guard list's length the iterate is not the kernel (Fork.iterate_not_kernel)."

`declarations`: add `Becoming.Iteration.iterDecidable`, `Becoming.Iteration.iter_iff_gfp_of_bounded`, `Becoming.Iteration.iter_iff_gfp_iff_bounded`, `Becoming.Iteration.gfpDecidable`, `Becoming.GuardHorizon.OneMoveKeeps.box_kernel_computed`, `Becoming.GuardHorizon.OneMoveKeeps.unguarded`, `Becoming.ObservedControl.Fork.iterate_premises`, `Becoming.ObservedControl.Fork.iterate_not_kernel`, `Becoming.ObservedControl.Fork.iterate_at_all_states`. Check each namespace.

**`proof_bindings`:** re-point `PredicateIteration`, `CommonResponse`, `GuardHorizon` and `ObservedControl`.

**`history`:** add an entry dated 30 November 2026: "Row CL: iter_iff_gfp a call of iter_iff_gfp_of_bounded, with the exact boundary (iter_iff_gfp_iff_bounded), an evaluated instance and contrasts inside the guard and for a step that is not monotone."

## Other owed items for the batch

- The core run on the branch tree. It is the first compile of the root with `import Becoming.FamilyLaxViability`. `check_becoming.py` CORE and the rule-nine pin are already at 497.
- The repin chain after the core run, including `EXPECTED_FROZEN_CORE_BECOMING_TREE_AUDITED` (+1 for the new core file).
- `proof_uses.py --build`, the package receipts whose inherited core bytes changed (all of the composition stack is under `OpenComposition`), the re-point of the three records above, and the render.
- **Ring direction:** `FamilyLaxViability` imports `MultiScaleViability` and `ContextArrivalTraces`, neither of which is in INSTANCES or APPLICATIONS (checked by the lane).
