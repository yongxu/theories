# Record drafts for row CL's third round

These drafts apply on top of rounds 1 and 2: `record-drafts.md`, already applied on `claude/cl-records-20261130`, and [record-drafts-2.md](record-drafts-2.md). Apply them after the core run of `claude/cl-round3-20261130` and `proof_uses.py`. Each law's declarations must also be listed under `references`, by proof file.

## lax-multi-scale-viability

**Law "One lax certificate for a family" (round 1): change two sentences.**
- Change "Held for a whole block, the same data keep the floor (dwell_kernel)." to "Under the dwell law, where a member may change only at block starts, the same data keep the floor (dwell_kernel, a case of LaxSim.dwell_lax_kernel)."
- Add after it: "Switching only at block starts keeps what one certificate with common bounds keeps: dwellLaw P σ carries a clock and the active member, whose step is always the one taken and which may change only on arriving at a block start; a dwell trace with no block start inside is one member's trace (dwell_held_trace, no_start_inside); the members' lax simulations with common epochs and common bounds give one of the dwell law (LaxSim.dwellSim), and one macro certificate keeps the guard under every choice of members at the block starts (LaxSim.dwell_lax_kernel)."

`declarations`: add `Becoming.dwellLaw`, `Becoming.dwell_held_trace`, `Becoming.no_start_inside`, `Becoming.LaxSim.dwellSim` and `Becoming.LaxSim.dwell_lax_kernel`. Check the namespaces against the audit.

**`does_not_show`.** Change the scope entry "The general dwell-time law is not proved: …" to: "The dwell-time law is proved for switches at block starts (LaxSim.dwell_lax_kernel), and the pooled law can drain (SwitchedDrainWitness.needed); the hypotheses of stride_needed are shown satisfiable only by argument."

**`next_delta.en`:** "certifiedSet, unit_stride_certificate and comp for PathLaxSim; a coupled family at stride 2 or more; real or stochastic contraction bounds for the macro guarantees in a Mathlib periphery module."

**`history`:** "30 November 2026 (row CL, third round): the dwell law (LaxSim.dwell_lax_kernel): switching only at block starts keeps a uniformly certified family's guard; SwitchedDrainWitness.dwell_kernel its case."

## polynomial-dynamic-interfaces-and-coupled-laxity

**Law 8 (ThreePartWitness) or the stride-2 law (round 1): add a sentence.** "At stride 1 the same condition holds at Δ = 7 and the system keeps 191 (three_part_stride_one_seven); below 7 it fails for every ρ ≥ Δ (triple_absorb_fails_six). The stride-2 condition fails below 7 as well (StrideTwoWitness.triple2_absorb_fails_six), and at 7 its path radius is 8, so at Δ = 7 the stride-2 certificate gives 190 against stride 1's 191. That no larger radius does better with this certificate is an argument outside Lean."

`declarations`: `Becoming.PolyComposition.StrideTwoWitness.triple_absorb_seven`, `…triple_margin_seven`, `…three_part_stride_one_seven`, `…triple_absorb_fails_six`, `…triple2_absorb_fails_six`.

**`does_not_show`:** in the round-1 replacement of DNS 5 ("… stride 1 certifies 188"), change "stride 1 certifies 188" to "stride 1 certifies 191 at its least radius 7 (three_part_stride_one_seven)".

**`history`:** "30 November 2026 (row CL, third round): at stride 1 the three-part system keeps 191 at radius 7, its least; the stride-2 condition also fails below 7, and at 7 it gives 190."

## Other owed items

- The core run of the branch: no module added, so CORE stays 497. `FamilyLaxViability` and `StridedLaxComposition` change.
- The kernel page and the direction page: wherever the stride-2 floor 190 is set against a stride-1 floor, use 191.
