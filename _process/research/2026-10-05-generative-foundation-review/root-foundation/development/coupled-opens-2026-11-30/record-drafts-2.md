# Record drafts for row CL's second round, items (c) and (a)

These drafts apply on top of the round-1 record texts on `claude/cl-records-20261130` (`fdea5609a`), which train TR-30E carries. Apply them after that train's records, the core run of the round-2 branch, and `proof_uses.py`. Then re-point and render.

Each law's declarations must also be listed under `references`, by proof file; the check requires it. Check each namespace against the receipt's audit before binding. The `en` texts are meant to be used as written; the batch writes the `zh` beside them. The texts are as long as their content needs. Shorten one only where the 400-character schema limit on `next_delta` refuses it.

## polynomial-dynamic-interfaces-and-coupled-laxity

**Law 11 (SealTree): change the nested-instance sentence.**

Change "NestedCellsWitness: for every n, a chain of n + 1 cells, each sealed with its own hidden substrate of range 240, keeps every level at or above 162 under every disturbance at Δ = ρ = 39, stride 1 (nest_lax_kernel)." to:

"NestedCellsWitness: for every n, a chain of n + 1 cells, each sealed with its own hidden substrate of range 240 and each sealing charging the hidden substrate the nest's draw on the sealed site only (SealTree.sealWith, nestHideMod), keeps every level at or above 181 under every disturbance at Δ = ρ = 20, stride 1 (nest_lax_kernel)."

**`laws`: add two entries after the hidden-draw and path-closing laws that round 1 added.**

1. *The hidden substrate charged the hidden sites only.*
   - `en`: "A sealing may charge its hidden substrate a modulus of the cluster's draws on the hidden sites only (drawModHide, with draw_lip_hide on the sites Sum.inr j), not the whole draw modulus simC.drawMod, which also counts the kept sites. hideOneStepGainWith takes it as a number function; hide_excursion_bound, OpenSubLaxSim.hideEnv, hide_gain_le and the SealTree constructor sealEnv take it with draw_lip_hide. OpenSubLaxSim.hideWith and SealTree.sealWith are the forms at no world draw. hideOneStepGain, OpenSubLaxSim.hide and the theorem SealTree.seal keep their statements as the case drawModHide := simC.drawMod. In NestedCellsWitness the sealed site's draw is the top cell's u / 3 plus the inner nest's kept draw on its parent (nestHide_lip). Charged so, the nest closes at Δ = ρ = 20 with floor 181 at every depth (nest_absorb, nest_lax_kernel). Charged the whole modulus, its top hidden term fails at every Δ ≤ 38 from 2 cells (whole_hidden_absorb_fails); at one cell both charges close at 20."
   - `declarations`: `Becoming.PolyComposition.hideOneStepGainWith`, `Becoming.PolyComposition.hideOneStepGainWith_mono`, `Becoming.PolyComposition.le_hideOneStepGainWith`, `Becoming.PolyComposition.OpenSubLaxSim.hideWith`, `Becoming.PolyComposition.SealTree.sealWith`, `Becoming.PolyComposition.NestedCellsWitness.nestHideMod`, `Becoming.PolyComposition.NestedCellsWitness.nestCellHide_lip`, `Becoming.PolyComposition.NestedCellsWitness.nestHide_lip`, `Becoming.PolyComposition.NestedCellsWitness.nestHideMod_le`, `Becoming.PolyComposition.NestedCellsWitness.whole_hidden_absorb_fails`.
2. *A stride-1 simulation read in blocks.*
   - `en`: "A lax simulation at unit stride whose macro is a deterministic step keeping its macro epoch, and whose macro epochs (and, for an open component, the substrate's fine epoch) do not read time, is, read in blocks of n + 1 steps, a path simulation at block stride n + 1 onto that step held under one draw (SubstrateLaxSim.coarsenPath, heldMacro) or held at one substrate macro value (OpenSubLaxSim.coarsenPath, heldMacroOpen). A block is within the (n + 1)-th iterate of r ↦ gain r _ + ε (held_chain, one sim_block per fine step), and one step along the path is within max r (gain r _) + ε. At block length 1 the gain is the fine gain (coarsenPath_gain_one). StrideTwoWitness's simX240x2 and partPathSim are the coarsenings at n = 1 of simX240 and partSim, so the three-part system closes at stride 2 with floor 190 from simulations built at stride 1. Time-free epochs are the premise on which an open component reads the substrate epoch its letter carries."
   - `declarations`: `Becoming.PolyComposition.heldMacro`, `Becoming.PolyComposition.heldMacroOpen`, `Becoming.PolyComposition.SubstrateLaxSim.held_chain`, `Becoming.PolyComposition.SubstrateLaxSim.coarsenPath`, `Becoming.PolyComposition.SubstrateLaxSim.coarsenPath_gain_one`, `Becoming.PolyComposition.OpenSubLaxSim.held_chain`, `Becoming.PolyComposition.OpenSubLaxSim.coarsenPath`, `Becoming.PolyComposition.StrideTwoWitness.simX240x2`, `Becoming.PolyComposition.StrideTwoWitness.partPathSim`.

**`does_not_show`.**
- **Replace DNS 6** with: "One theorem covers every finite tree of sealings. Levels share one sampling schedule unless their simulations are coarsened to a common stride: coarsenPath needs a deterministic macro and epochs that do not read time, and sealed levels have no path form. The kept half of the inner epoch is existential in time. Gains and ε combine by max, and draw moduli add only within a level. Each seal passes inner draws outward through its supplied kept modulus, and charges its hidden substrate a supplied hidden-site modulus. In NestedCellsWitness both are the instance's own lemmas (nestKeep_lip, nestHide_lip), not computed by the tree. With the inner draw modulus as kept modulus, nothing absorbs below Δ = 400 for n = 1 to 9 (computed outside Lean)."
- **DNS 11:** change "least level 193 at 1 to 4 cells, against the theorem's 162" to "least level 193 at 1 to 4 cells, against the theorem's 181".

**`next_delta.en`:** "Per-site moduli computed by the tree from its leaves; path versions of hide and SealTree, so a sealed level coarsens; coarsenings for relational macros and for epochs that read time; whether stride 2 is ever needed; then dynamic re-registration and coupled envelopes in the whole spine."

**`proof_bindings`:** re-point `SealedLaxComposition` and `StridedLaxComposition`.

**`history`:** add an entry: "30 November 2026 (row CL, second round): the hidden substrate charged the cluster's draws on the hidden sites only (hideWith, sealWith), with hide and SealTree.seal its case at the whole modulus, and the nest closing at 20 with floor 181 where the whole modulus closes at 39; a stride-1 simulation read in blocks is a path simulation at any stride (coarsenPath), with StrideTwoWitness's simulations its case."

## Other owed items for the batch

- **The independent read** of the round's two commits was done on Codex (see the study note's "Checked, second round"). Its findings are fixed on the branch.
- **The core run.** No module was added: CORE stays at 497 and the rule-nine pin is unchanged. `SealedLaxComposition` and `StridedLaxComposition` change, so the run recompiles them and their importers.
- **The kernel page.** `KERNEL.md` §2.3, both languages, cites `NestedCellsWitness` at 162. Change that to 181 at Δ = ρ = 20, and add the coarsening clause.
