# HA4 Phase 1 Static Audit & Resolution Notes (`EXACT_LEAN=0`)

**Reviewers:** Split read-only `claude -p --model sonnet --effort high --permission-mode plan` audits from `/tmp` across L1 modules (Audit A) and L2 + Lab artifacts (Audit B). Zero `lake`/`lean` invocations occurred (`EXACT_LEAN=0`).

## Resolutions Applied

### Audit A (`ProbeAliasingObstruction.lean` & `MultiCycleGraphFrustration.lean`)
- Eliminated `funext` (`Quot.sound` leak) from `ProbeAliasingObstruction.lean` by replacing `Fin P → Bool` vectors with inductive `probeObsList : List Bool`, and removed all `List.filter` / `List.length_map` / `List.mem_map_of_mem` dependencies via pure `Init` list recursion (`filterNatList`, `mapNatList`, `Nat.decLt`), ensuring zero `propext` / `Quot.sound` routes in L1 helpers.
- Fixed dependent `Nat.decLt` rewrite binders via non-dependent `probeOriginVal`, eliminated `Nat.lt_or_eq_of_le`, fixed `filterNatList_length_le` / `← hIdx` / unused binder `_`, imported `HarmonyAesthetics.SixWordBoundaryFirewall` for `EvalTriple`, and included `¬ SafeStream (fun _ => faceBreachProfile j₀)` directly in Theorems 2 and 5.
- Fixed `MultiCycleGraphFrustration.lean` arithmetic chain (`Nat.add_comm rest.length 1`), weighted `hUnw.2` bound chain, unused `_`, replaced potential-dependent `EdgeDisjointCycleFamily` with combinatorial `DisjointCycleDecomposition`, made `thetaSharedCycle1` (`0→1→2→0`) & `thetaSharedCycle2` (`0→1→3→0`) distinct 4-vertex theta cycles, and aligned docstrings cleanly.

### Audit B (`AsymmetricTwoTimescaleISS.lean`, `AestheticMirrorHA4.lean`, & `HA4` Lab)
- Fixed `let`-bound atom tactics (`hbNonneg`, `hRLe`, `hRadNonneg`, `hBound`, `hIdL/hIdR` in `paramSatPhi_nonlinear`), connected `asymISSMechanicsLaw` directly to Theorem 1/2 parameters (removing unused `rad`), included `¬ RealTracking closedEcho` in Theorem 4 (`synthetic_prefix_monitor_passes_closed_echo.2.2.1`), separated linear `issGainSub` runaway from `paramSatPhi` small-gain sufficiency caveats, and labeled all Phase 1 files explicitly as `EXACT_LEAN=0` awaiting Phase 2 `lake build` & `#print axioms`.
- Clarified `POSTHOC-DIAGNOSTICS.md` (preserving frozen lab files byte-for-byte untouched) on exact `0/80` Type-I error, `theta` vs figure-8 terminology, and `runaway_asym` linear clipping vs `DualTimescale` frozen drift.
