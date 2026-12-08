# Scientific Inquiry Timed & Calibration Lab — Pre-Registered Protocol

*Part 2 of closing `scientific-inquiry-foundation` `next_delta` (`Becoming.TimedResponse` §16 + `Becoming.FallibleInquiry` + `SCIENTIFIC-PHILOSOPHY.md` §3.2, §3.4, §7 & §14). Strictly `EXACT_LEAN=0`, local-only Rule 7, pure Python 3 standard library + read-only `daoli.trajectory_audit.VilleEProcess`.*

**Rule 2 Anti-Certification Boundary:** `NEVER_CERTIFIED_BY_FINITE_LOGS`. Finite passing held-out trials test consistency with the formal temporal and calibration mechanisms under explicit premises; they never certify eternal safety or unseen regimes (`验 ⊭`), and no dynamic or timing metric entails any normative ought (`独 ⊭`).

---

## 1. Upstream Theoretical Anchors

1. **Track A — Paired Target/Sensor Co-Shift, Internal Self-Criticism Blindness, Paid Reference Probe, and Budget/Aliasing Walls (`SCIENTIFIC-PHILOSOPHY.md` §3.2, §3.4, §7; `Becoming.FallibleInquiry.answer_alike_beyond_response`, `beyond_reach_coverage_eq_errors`):**
   - Two paired worlds `W0` (`optimal_action = 0`) and `W1` (`optimal_action = 1`) are evaluated under Common Random Numbers (CRN) over `T = 20` inquiry steps.
   - Under paired target+sensor co-shift (`polarity(W0) = +1`, `polarity(W1) = -1`), ordinary observations `(a_t, y_t)` are bit-for-bit identical across `W0` and `W1` (`TV(P_0^ord, P_1^ord) = 0`).
   - Repeated internal self-criticism / bootstrap re-reading of the unchanged ordinary transcript (`A2`, `K = 10` rounds) cannot manufacture a missing distinction (`>= 0.50` paired error wall).
   - Paying a warranted external reference probe (`c_probe = 0.35 > 0`) within reserve headroom (`c * N(t) <= B_0 + P(t)`) restores discrimination and safe action (`A3`).
   - Exceeding reserve headroom (`A4 WALL_SIF_CAL_1`, `c_probe = 1.50`, `c * N(t) > B_0 + P(t)`) collapses sustained inquiry mid-horizon.
   - Corrupting/aliasing the reference probe (`A5 WALL_SIF_CAL_2`, `95%` same-origin aliasing to the shifted ordinary channel) defeats calibration without collapsing reserve.

2. **Track B — Real-Clock Initial-Evidence Pairing & 3-Stage Command Execution (`assigned -> delivered -> executed` vs Physical Deadline `D`, `Becoming.TimedResponse` §16, `SCIENTIFIC-INQUIRY-EVIDENCE.md` §8.1):**
   - Executed in a real local SQLite WAL database (`PRAGMA journal_mode=WAL`) inside `tempfile.TemporaryDirectory()` (cleaned up cleanly on exit, leaving zero temp files in the repository) using real monotonic (`time.monotonic_ns()`) and wall-clock (`time.time_ns()`) timestamps against physical deadline `D = 18.0 ms`.
   - Separates `initial_evidence` pairing from the three command lifecycle stages (`assigned`, `delivered`, `executed`):
     - `B1`: Paired initial evidence + timely route (`executed <= D`) achieving pre-deadline recovery.
     - `B2 (WALL_SIF_TIME_1)`: Paired initial evidence with `assigned < D` and `delivered < D`, yet real SQLite WAL write-lock contention delays actuation commit to `executed > D` (post-deadline execution misses `TimedResponse.ReachedBy`, collapsing control).
     - `B3 (WALL_SIF_TIME_2)`: Unpaired/stale initial evidence with timely execution (`executed <= D`) still fails target discrimination.
     - `B4`: Live `daoli.trajectory_audit.VilleEProcess(alpha="1/20").run_betting_kt(..., p0="1/10")` and four-bucket Rule 2 Premise Ledger auditing Tracks A & B and emitting `NEVER_CERTIFIED_BY_FINITE_LOGS`.

---

## 2. Disjoint Seeds & Freeze Discipline

- **Track A Dev Calibration Seeds (disjoint):** `11001..11020` (`N = 20` paired CRN seeds).
- **Track A Held-Out Seeds (disjoint):** `81001..81080` (`N = 80` paired CRN seeds).
- **Track B Dev Calibration Seeds (disjoint):** `21001..21016` (`N = 16` real-clock SQLite trials).
- **Track B Held-Out Seeds (disjoint):** `91001..91064` (`N = 64` real-clock SQLite trials).
- **Freeze Rule:** `freeze_spec.py` writes `FREEZE-SPEC.json` locking SHA-256 hashes of `PROTOCOL.md`, `timed_calibration_lab.py`, `run_lab.py`, and `freeze_spec.py` BEFORE held-out execution. `run_lab.py` verifies every SHA-256 against `FREEZE-SPEC.json` and refuses to run held-out seeds on any mismatch. Any failed pre-registered criterion must be preserved verbatim as `DEFEATED`.

---

## 3. Exact Parameters

### Track A Parameters
- `horizon = 20`, `eps_ord = 0.08`, `eps_ref = 0.05`, `eps_explore = 0.10`
- `b0 = 10.0`, `p_step = 1.0`, `c_base = 0.50`
- `c_probe_warranted = 0.35` (`A3`, `A5`), `c_probe_excessive = 1.50` (`A4`)
- `self_criticism_rounds = 10` (`A2`)
- `wall2_alias_prob = 0.95` (`A5`)

### Track B Parameters
- `deadline_ms = 18.0` (`18_000_000` ns monotonic)
- `relay_delay_s = 0.0004`, `actuate_delay_s = 0.0004`
- `wall1_lock_hold_s = 0.026` (real SQLite `BEGIN IMMEDIATE` WAL write-lock contention in `B2`)
- `wall1_pre_lock_wait_s = 0.002`
- `ville_alpha = "1/20"`, `ville_p0 = "1/10"`

---

## 4. Pre-Registered Criteria (`C1..C8`)

- `C1_track_a_co_shift_blindness`: `A1` and `A2` both satisfy `paired_error >= 0.50`, `ordinary_transcript_tv == 0.0`, and `joint_discrimination_rate <= 0.05`, while `A0` achieves `paired_error <= 0.10` and `joint_discrimination_rate >= 0.85` (`A0` beats `A1` and `A2` on `paired_error`, one-sided sign test `p < 0.01`).
- `C2_track_a_paid_calibration_recovery`: `A3` (`c_probe = 0.35 > 0`, `collapse_rate == 0.0`) restores discrimination (`joint_discrimination_rate >= 0.85`, `paired_error <= 0.10`) and strictly beats both `A1` and `A2` on `paired_error` (`sign test p < 0.01`).
- `C3_track_a_wall_sif_cal_1_budget_collapse`: `A4 (WALL_SIF_CAL_1)` collapses sustained inquiry (`c * N(t) > B_0 + P(t)`) on `>= 0.90` of seeds (`completed_steps < 20`), collapsing strictly more than `A3` (`sign test p < 0.01`).
- `C4_track_a_wall_sif_cal_2_aliased_probe_defeat`: `A5 (WALL_SIF_CAL_2)` maintains `collapse_rate <= 0.05` yet fails calibration (`paired_error >= 0.40`, `joint_discrimination_rate <= 0.15`), beaten by `A3` on `paired_error` (`sign test p < 0.01`).
- `C5_track_b_timely_paired_recovery`: `B1` achieves `timely_execution_rate >= 0.90`, `pre_deadline_recovery_rate >= 0.90`, and `control_collapse_rate <= 0.10`.
- `C6_track_b_wall_sif_time_1_post_deadline_collapse`: `B2 (WALL_SIF_TIME_1)` achieves `assigned_before_d_rate >= 0.90` and `delivered_before_d_rate >= 0.90`, yet `executed_before_d_rate <= 0.10` and `control_collapse_rate >= 0.90`, collapsing strictly more than `B1` (`sign test p < 0.01`).
- `C7_track_b_wall_sif_time_2_unpaired_evidence_defeat`: `B3 (WALL_SIF_TIME_2)` achieves `executed_before_d_rate >= 0.90`, yet `discrimination_rate <= 0.65`, strictly worse than `B1` on discrimination (`sign test p < 0.01`).
- `C8_ville_eprocess_and_anti_green_light`: Live `daoli.trajectory_audit.VilleEProcess(alpha="1/20").run_betting_kt(..., p0="1/10")` keeps `B1` in `UNREFUTED_WITH_SLACK`, refutes `B2 (WALL_SIF_TIME_1)` and `B3 (WALL_SIF_TIME_2)` as `ONLINE_REFUTED` (`E_t >= 20`), preserves `CONE_UNREFUTABLE_BLIND_SPOT` on `A1`/`A2` ordinary logs, and emits `overall_certification == "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

---

## 5. Scope & Non-Claims

- Track A tests a binary paired co-shift environment (`T = 20`); it does not certify general high-dimensional sensor calibration or adversarial adaptive probes.
- Track B tests local SQLite WAL lock contention against a `18.0 ms` monotonic deadline on the host machine; it does not certify distributed consensus clocks or real-time OS hard guarantees.
- Passing `A0`, `A3`, or `B1` on finite trials (`N = 80` / `N = 64`) never certifies eternal premise satisfaction (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `验 ⊭`) and entails no normative conclusion (`独 ⊭`).
