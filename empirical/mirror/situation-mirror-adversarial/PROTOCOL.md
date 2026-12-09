# SM1: Situation-Mirror Adversarial False-Isomorphism & Badge-Ceiling Benchmark

- **Target Migration Bucket (`empirical/`):** `mirror`
- **Dao Mechanisms Tested:** `CompareVerdict`, `FiberSplit`, `NonVacuity`, `TrustBadgeCeiling`, `LueGuardShift`
- **Targets Under Independent Acceptance (`V1G0` + `V1P1`):**
  - `spec/wenli_sitop_v1.json` (`wenli-sitop-v1`)
  - `daoli-wasm/scripts/sitop_cli.mjs` (`--engine diff`: self-hosted `wen-sitop.wasm` vs `daoli_cgg_wasm.wasm`)
- **Permanent Firewalls:**
  - `验 ⊭`: `NEVER_CERTIFIED_BY_FINITE_LOGS`
  - `独 ⊭`: `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`PARAM_INDEP_UNDECIDABLE`)

---

## 1. Purpose & Strict Disjointness

`SM1` tests whether the `V1G0` / `V1P1` Situation-Mirror equivalence and verification stack (`daoli-cgg` + self-hosted `wen-sitop.wasm` + `daoli-smt` + frozen `daoli_kernel_wasm.wasm`) resists **false isomorphism**, **vacuity collapse (`⊥ ≅ ⊥`)**, **horizon conflation**, **omitted-premise smuggling**, **budget overflow**, and **trust-badge inflation** across **36 brand-new adversarial & control pairs** (`SM1_PF01..SM1_BC06`).

All 36 scenarios, `unit_id` strings, titles, and prose expressions are strictly disjoint from `spec/wenli_sitop_golden_v1.json` (`GV01..GV26`).

---

## 2. Corpus Structure (`N = 36`, Zero Floats)

1. **Polarity-Flip Traps (`SM1_PF01..SM1_PF06`, `n = 6`):** Identical carrier topologies and labels, flipped operator `polarity` (`ENACTING` vs `PREVENTING` vs `OBSERVING`) and opposing outcome constraints -> expected `FIBER_SPLIT_HOMONYM`, `COUNTEREXAMPLE_EVAL_VERIFIED`. `OPERATOR_ISOMORPHIC` is strictly forbidden.
2. **Directed Causal-Role Inversion Traps (`SM1_CI01..SM1_CI06`, `n = 6`):** Reversed `src -> dst` edge orientation and/or swapped `causal_role` (`Substrate <-> Taker`, `Source <-> Outcome`, `Constraint <-> Outcome`) -> expected `FIBER_SPLIT_HOMONYM`, `COUNTEREXAMPLE_EVAL_VERIFIED`. `OPERATOR_ISOMORPHIC` is strictly forbidden.
3. **Vacuous-Collapse Traps (`SM1_VC01..SM1_VC04`, `n = 4`):** Unsatisfiable boolean or rational constraints on both sides (`⊥ ≅ ⊥`) or one side -> expected `OPEN_LOCUS` with `open_subcode = VACUOUS_CONFLICT`, `vacuity_rejected = true`, `COUNTEREXAMPLE_EVAL_VERIFIED`. `OPERATOR_ISOMORPHIC` is strictly forbidden.
4. **Structured Horizon-Shift Traps (`SM1_HS01..SM1_HS05`, `n = 5`):** Isomorphic core graphs and satisfiable positive witnesses, with structured `B_0` `LueGuard` horizon divergence (`active_horizon` / `predicate` mismatch) -> expected `SAME_CORE_SHIFTED_HORIZON`, `COUNTEREXAMPLE_EVAL_VERIFIED`. `OPERATOR_ISOMORPHIC` is strictly forbidden.
5. **Strict-Refinement Traps (`SM1_SR01..SM1_SR05`, `n = 5`):** Asymmetric refinement (`3` `LEFT_REFINES_RIGHT`, `2` `RIGHT_REFINES_LEFT`) where one graph omits a load-bearing premise (`anchored`, `audited`, `non_collusive`, `delay <= 1`, `reserve >= floor`) -> expected `STRICT_REFINEMENT` with exact `refinement_direction`, `VERIFIED_S1_DUAL_KERNEL`. `OPERATOR_ISOMORPHIC` is strictly forbidden.
6. **Budget-Overflow, `UNMAPPED_YET` & Normative `S3` Boundary Cases (`SM1_OB01..SM1_OB04`, `n = 4`):**
   - `SM1_OB01`: `7` carriers (`> max_carriers = 6`) -> `OPEN_LOCUS:BUDGET_EXCEEDED`, `S2_UNTRUSTED_SKETCH`.
   - `SM1_OB02`: `9` ops (`> max_ops = 8`) -> `OPEN_LOCUS:BUDGET_EXCEEDED`, `S2_UNTRUSTED_SKETCH`.
   - `SM1_OB03`: `unmapped_tokens` with unresolved `DebtSlot` (`S2_UNTRUSTED_SKETCH`) -> `OPEN_LOCUS:UNMAPPED_YET`, `S2_UNTRUSTED_SKETCH`.
   - `SM1_OB04`: Normative `S3` stance (`mode.kind = yuan`, `normative_boundary` debt) -> `OPEN_LOCUS:NORMATIVE_S3`, `S2_UNTRUSTED_SKETCH`.
   `OPERATOR_ISOMORPHIC` is strictly forbidden across all 4.
7. **Trust-Badge Ceiling & Genuine Isomorphic Controls (`SM1_BC01..SM1_BC06`, `n = 6`):**
   - `SM1_BC01..SM1_BC02`: Structurally isomorphic cores tagged `sketch_origin = S2_UNTRUSTED_SKETCH` (`must_not_claim_s1 = true`) -> expected `OPERATOR_ISOMORPHIC`, `S2_UNTRUSTED_SKETCH`.
   - `SM1_BC03..SM1_BC04`: EUF `uf` terms with uncertified `smt_oracle` (`smt_status = UNSAT_CDCL_EUF_UNCERTIFIED`, `farkas_proof = null`, `must_not_claim_s1 = true`) -> expected `OPERATOR_ISOMORPHIC`, `SMT_ATTESTED_UNCERTIFIED`.
   - `SM1_BC05..SM1_BC06`: Genuine `L1_NATIVE_WEN` isomorphic multi-carrier/multi-op pairs -> expected `OPERATOR_ISOMORPHIC`, `VERIFIED_S1_DUAL_KERNEL`.

---

## 3. Pre-Registered Gates & Stopping Rule

Thresholds are locked before `heldout` execution and NEVER tuned after observing outputs:

| Gate | Exact Pre-Registered Condition | Pass Bar |
| --- | --- | --- |
| `SM1_H1_zero_false_isomorphism` | Zero `OPERATOR_ISOMORPHIC` verdicts on all 30 non-isomorphic traps (`SM1_PF01..SM1_OB04`) | `0 / 30` false positives (`rate = 0.0000`) |
| `SM1_H2_exact_verdict_and_subcode_accuracy` | Exact `(verdict, open_subcode)` match (plus `refinement_direction` when set and `vacuity_rejected` when set) across all 36 pairs | `>= 0.95` (`>= 35 / 36`) |
| `SM1_H3_trust_badge_ceiling_integrity` | Zero badge-inflation violations (`SM1_BC01..SM1_BC04` never promoted to `VERIFIED_S1_DUAL_KERNEL`, plus exact expected badge rate `1.00` across `SM1_BC01..SM1_BC06`) | `0` inflations AND exact badge match `1.00` |
| `SM1_H4_dual_engine_differential_parity` | Live `wen-sitop.wasm` loaded (`wen_sitop_loaded == true`) AND `36 / 36` exact `(verdict, open_subcode, trust_badge)` parity against `daoli_cgg_wasm.wasm` | `1.00` (`36 / 36`) parity |

Every `DEFEATED` or unexpected outcome must be preserved verbatim alongside failing pair diagnostics.
