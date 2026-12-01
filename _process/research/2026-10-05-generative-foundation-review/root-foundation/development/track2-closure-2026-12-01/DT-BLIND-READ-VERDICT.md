# Row DT Blind Read Verdict: Zhu Xi (`生生之谓易`) → `two-kinds-breeding-into-each-other-forget-their-start`

- **Date:** 2026-12-01
- **Handoff inspected:** [`tmp/session-handoffs-2026-12-01/handoffs/07-row-DT-awaiting-blind-read.md`](../../tmp/session-handoffs-2026-12-01/handoffs/07-row-DT-awaiting-blind-read.md)
- **Target link:** [`theories/becoming/results/wisdom/passes/r-dt-deeper-themes/links.jsonl#L9`](../../theories/becoming/results/wisdom/passes/r-dt-deeper-themes/links.jsonl#L9) (`checked: false`)
- **Saying:** `s-chinese-zhuxi-benyi-shengsheng` ([`sayings.jsonl`](../../theories/becoming/results/wisdom/passes/r-dt-deeper-themes/sayings.jsonl)):
  `生生之謂易〈隂生陽陽生隂其變無窮理與書皆然也〉` (`YD-ZX7.txt:14`)
- **Case record:** [`two-kinds-breeding-into-each-other-forget-their-start`](../../theories/becoming/results/records/two-kinds-breeding-into-each-other-forget-their-start.json) (`Becoming.ShareMixing`)
- **Rules applied:** [`theories/becoming/results/wisdom/registry.json`](../../theories/becoming/results/wisdom/registry.json) (`relation_definitions` v6 under which DT read, and current v7)

---

## Verdict: `AGREE` (Overall Relation = `divergence`)

I **agree** with the link's overall relation **`divergence`**, confirm there is no missing `other_law` (DT already keeps separate checked links to `renewal-from-an-opening` and `where-a-run-turns`), and confirm **every premise and step of Reading (b)'s argued witness** against Law 0 (`Becoming.ShareMixing.course_gap`) as well as the arithmetic behind Reading (a).

At the same time, an independent skeptical check shows **two precision caveats in Reading (a)'s sub-label** (which do not alter the overall `divergence` verdict under either v6 or v7; recorded cleanly below).

---

## 1. Step 1 & Step 2 Check

1. **Step 1 (Matter match):**
   - `隂生陽陽生隂` ("yin produces yang and yang produces yin") speaks of two kinds, each producing the other.
   - `two-kinds-breeding-into-each-other-forget-their-start` (`Becoming.ShareMixing`) models two-kind reproduction on `CarrierCounts` (`carrier` and `other`, with `other_pos : 0 < other` in `Becoming/RuleCapture.lean:483-486`), rule `u, v : CarrierCounts`, generation step `Drawn.pool u v x` (`Becoming/ClosedCapture.lean:658-660`), and orbit `course u v x t := Law.orbit (Drawn.pool u v) x t` (`Becoming/ShareMixing.lean:117`).
   - Reading is strictly of the dynamics clause (`隂生陽陽生隂其變無窮`); `理與書皆然也` ("principle and the text are both so") adds a non-dynamical conjunct (`書`), which is not entailed.

2. **Step 2 (Saying's own conditions & open readings):**
   - Saying's own conditions: each kind produces the other (`0 < u.other` and `0 < v.carrier`). Notice `0 < u.other`, `0 < v.other`, `0 < x.other` hold structurally by `CarrierCounts.other_pos`, while `0 < v.carrier` is the condition of Law 3 (`forgets_iff`, `ShareMixing.lean:525-530`), an `"exactly-where"` iff theorem—so `0 < v.carrier` is not entailed by Law 3 and stays part of the saying's own restriction when judging other laws of the record (`course_gap`, Law 9).
   - Quantifier: `其變無窮` is a plain general claim, read as an **always-claim** (no tendency marker).
   - Open readings left by `其變無窮` ("its changes are without end"):
     - **Reading (a):** every generation renews the population and never leaves it as it was.
     - **Reading (b):** the share between the two kinds keeps shifting and never settles.

---

## 2. Premise-by-Premise Verification of Reading (b)'s Argued Witness (`Law 0: course_gap`)

DT specifies `(u, v, x)` where `u = ⟨2, 1⟩`, `v = ⟨1, 2⟩`, `x = ⟨1, 1⟩`, `y = Drawn.pool u v x = ⟨3, 3⟩`, `e = 3`, `g = 0`. Every hypothesis in Lean checks identically:

| Requirement / Hypothesis | Exact Lean Definition / Theorem | Witness Instantiation & Arithmetic Check | Status |
|---|---|---|---|
| `CarrierCounts.other_pos` on `u, v, x` | `Becoming/RuleCapture.lean:483-486`: `structure CarrierCounts` (`other_pos : 0 < other`) | `u = ⟨2, 1, Nat.zero_lt_one⟩`, `v = ⟨1, 2, Nat.succ_pos 1⟩`, `x = ⟨1, 1, Nat.zero_lt_one⟩` (`1 > 0, 2 > 0, 1 > 0`) | **Verified** |
| Saying's own conditions (`隂生陽陽生隂`) | Each kind leaves positive count of the other (`0 < u.other ∧ 0 < v.carrier`) | `u.other = 1 > 0`, `v.carrier = 1 > 0` (and `(⟨2,1⟩, ⟨1,2⟩)` is explicitly named in Law 9 of the record) | **Verified** |
| One generation `y = Drawn.pool u v x` | `Becoming/ClosedCapture.lean:658-660`: `⟨x.carrier * u.carrier + x.other * v.carrier, x.carrier * u.other + x.other * v.other, _⟩` | `y.carrier = 1 * 2 + 1 * 1 = 3`, `y.other = 1 * 1 + 1 * 2 = 3`, `0 < 3`; `y = ⟨3, 3, _⟩` | **Verified** |
| `course_gap` hypothesis `rule` | `Becoming/ShareMixing.lean:283`: `Gap (u.carrier * v.other) (v.carrier * u.other) e` (`Gap a b g := a = b + g ∨ b = a + g` at `:106`) | `u.carrier * v.other = 2 * 2 = 4`, `v.carrier * u.other = 1 * 1 = 1`, `e = 3`; `4 = 1 + 3` (`Gap 4 1 3`) | **Verified** |
| `course_gap` hypothesis `pop` | `Becoming/ShareMixing.lean:284`: `Gap (x.carrier * y.other) (y.carrier * x.other) g` | `x.carrier * y.other = 1 * 3 = 3`, `y.carrier * x.other = 3 * 1 = 3`, `g = 0`; `3 = 3 + 0` (`Gap 3 3 0`) | **Verified** |
| `course_gap` conclusion at all `t : Nat` | `Becoming/ShareMixing.lean:285-287`: `Gap ((course u v x t).carrier * (course u v y t).other) ((course u v y t).carrier * (course u v x t).other) (e ^ t * g)` | `3 ^ t * 0 = 0`, so `Gap A B 0` gives exact equality `(course u v x t).carrier * (course u v y t).other = (course u v y t).carrier * (course u v x t).other` for all `t` | **Verified** |
| Shifted orbit equals generation `t + 1` | `Becoming/ShareMixing.lean:117` (`course := Law.orbit (Drawn.pool u v)`) + `Becoming/Recurrence.lean:268-270` (`Law.orbit_shift`) | `course u v x (t + 1) = Law.orbit (Drawn.pool u v) (Drawn.pool u v x) t = course u v y t` (directly yielding `course u v x t = ⟨3^t, 3^t⟩`, constant share `1/2`, zero shift at every `t`) | **Verified** |

**Result on Reading (b):**
- Under **v6**: this argued witness refutes Reading (b) within the saying's own conditions (`0 < u.other ∧ 0 < v.carrier`), giving **`contrary-reading`**.
- Under **v7** (does Reading (b) hold anywhere to become `situational`?):
  - DT's Reading (b) claims the conjunction *"the share between the two kinds keeps shifting **and never settles**"*. Under Law 9 (`no_share_kept_golden`), `(⟨2, 1⟩, ⟨1, 1⟩)` prevents fixed 1-step shares (`pool x ≠ share x`), **not** asymptotic settling (`does_not_show` explicitly notes limit shares are not stated, and `forgets_iff` shows every pair of starts converges in cross-gap over spread when `0 < v.carrier`). Thus even under v7, no law proves the full claim *"keeps shifting and never settles"* in any situation, keeping Reading (b) at **`contrary-reading`** (only if "and never settles" were dropped to pure 1-step share change would `(⟨2, 1⟩, ⟨1, 1⟩)` via `no_share_kept_golden` vs `(⟨2, 1⟩, ⟨1, 2⟩)` via `course_gap` make that narrower reading `situational`).

---

## 3. Skeptical Check of Reading (a) & `no_share_kept_golden` (Law 9)

DT states:
> *"Reading (a), the population is renewed at every generation and never stays as it was. No law of the record proves a case against it, and every population with others leaving carriers grows (argued, not stated). Law 9's rule ⟨2, 1⟩, ⟨1, 1⟩ proves it: no_share_kept_golden says no population keeps its share in one generation, so along every course the population changes at every generation. Restricted to that rule's premises, the saying is a case of law 9: scope."*

Independent check yields **three concrete findings**:

1. **Arithmetic check confirming no counterexample exists to Reading (a):**
   Under `Drawn.pool u v x` (`ClosedCapture.lean:658-660`),
   `(pool u v x).carrier + (pool u v x).other = x.carrier * (u.carrier + u.other) + x.other * (v.carrier + v.other)`.
   Since `u.other ≥ 1` (`CarrierCounts.other_pos`), `x.other ≥ 1` (`CarrierCounts.other_pos`), `v.other ≥ 1` (`CarrierCounts.other_pos`), and `v.carrier ≥ 1` (saying condition `隂生陽`), we always have `u.carrier + u.other ≥ 1` and `v.carrier + v.other ≥ 2`, so:
   `(pool u v x).carrier + (pool u v x).other ≥ x.carrier + 2 * x.other > x.carrier + x.other`.
   Hence total population strictly grows at every generation under *every* `(u, v)` meeting `隂生陽陽生隂`, so no population can ever stay unchanged or revisit an earlier count pair. (However, DT accurately marks this total-count growth as **"argued, not stated"** in Lean.)

2. **What `no_share_kept_golden` actually proves (`Becoming/ShareMixing.lean:1053-1057`):**
   ```lean
   theorem no_share_kept_golden (x : CarrierCounts) :
       (Drawn.pool ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ x).carrier * x.other ≠
         x.carrier * (Drawn.pool ⟨2, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ x).other
   ```
   - Taking contrapositive on `z = course ⟨2,1⟩ ⟨1,1⟩ x t`, if `course ... (t + 1) = course ... t`, then `(Drawn.pool ⟨2,1⟩ ⟨1,1⟩ z).carrier * z.other = z.carrier * (Drawn.pool ⟨2,1⟩ ⟨1,1⟩ z).other`, contradicting `no_share_kept_golden z`.
   - **Caveat 1:** `no_share_kept_golden` alone only proves 1-step non-equality (`course(t + 1) ≠ course(t)`), **not** non-revisiting across arbitrary earlier generations (`∀ i < j, course i ≠ course j`) without supplying the unformalized total-count monotonicity lemma. Reading (a)'s phrase *"never stays as it was"* holds literally for 1-step transition `course(t + 1) ≠ course(t)`.
   - **Caveat 2 (Over-narrowing vs. `registry.json` Step 2/4):** `no_share_kept_golden` hardcodes the single witness rule `u = ⟨2, 1⟩, v = ⟨1, 1⟩`. Restricting the saying to that specific rule's premises does make Reading (a) (1-step change) follow as a weaker consequence (`scope` under Law 9), and `does_not_show[5]` treats `no_share_kept_golden` under `kind: "scope"`. Note that under a stricter reading refusing to equate a general saying's scope with a single hardcoded numerical witness `⟨2, 1⟩, ⟨1, 1⟩`, Reading (a) would be `divergence` rather than `scope`.

3. **Combined open-readings verdict unchanged under both v6 and v7:**
   - Under **v6** (`registry.json` Step 2): `(scope, contrary-reading)` (or `(divergence, contrary-reading)`) ≠ all `scope`/`agreement`, hence **`divergence`**.
   - Under **v7** (`registry.json` Step 2/3): an open-reading link holds only where *every* open reading holds (empty or at most the single witness rule `⟨2,1⟩, ⟨1,1⟩` if narrowed) and fails only where *every* open reading fails (empty: at `(⟨2,1⟩, ⟨1,2⟩, ⟨1,1⟩)` Reading (b) fails while Reading (a) succeeds since `⟨1,1⟩ → ⟨3,3⟩ → ⟨9,9⟩ → ...` triples every step!). Since the fails intersection is empty and Reading (b)'s full claim has no holds side (so the holds intersection is also empty), v7 likewise yields **`divergence`**.

---

## 4. Hygiene & Provenance Check

- `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/deeper-themes-2026-11-29/read.json` and `tmp/worktree-salvage-2026-12-01/dt-read.json` are **byte-identical** (`diff -u` exit `0`, zero differences).
- `theories/becoming/results/wisdom/passes/r-dt-deeper-themes/read.json` (`25` links, `"checked": false` on link 9 alone) matches `links.jsonl` line 9 cleanly. Once Ren / coordinator records this blind verdict into `wisdom/checks/` and sets line 9 `"checked": true` (leaving or slightly tightening Reading (a)'s `no_share_kept_golden` 1-step note per §3 above), Row DT's pass is `25/25` blind-checked.
