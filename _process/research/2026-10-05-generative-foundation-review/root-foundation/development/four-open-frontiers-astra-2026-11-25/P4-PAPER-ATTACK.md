# P4 Paper Attack: Endogenous Acquisition of Costly Transferred Concern for One-Way Dependents

AI-written analysis (`26 November 2026`), operationalizing Open Problem 4 (`08-METHOD.md §12` item 12) from [ASTRA-ULTRA-FOUR-FRONTIERS.md](ASTRA-ULTRA-FOUR-FRONTIERS.md).

## 1. The Structural Obstruction vs. The Acquisition Question

- **Already established (`EndogenousOrder`, `CausalConeDownstream`, `Significance`):**
  1. `CausalConeDownstream.universal_causal_cone_invariance` proves that when upstream dynamics/observation never consult downstream state, fixing the upstream mechanism and prefix leaves upstream observations, internal states, and actions unchanged regardless of downstream variations.
  2. `Becoming.Significance.ReadsOnlyDynamics.not_entails` and `dynamicsLaw_cannot_entail_unrestricted` prove that no satisfiable dynamics-only law can entail `Unrestricted` across free significance assignments.
- **What remained open:** Given an independently stated inductive bias / shared-template architecture (never reading downstream loss), **when** does a live learner acquire a transferable protective feature at the terminal one-way context `m - 1`, **when** does that acquired feature induce a paid choice reversal (`0 < c < G`), and **where** do ties, weak co-usage links, greedy optimizers, and reversed causal twins break it?

## 2. Finite `m`-Template Chain Energy & Exact Characterization

Consider `m = edges + 1 ≥ 1` ordered public action-context templates `0, 1, ..., edges`. Only template `0` yields private return contrasts (`N` concordant evidence units favoring protective feature retention `b_0 = true`). Neighboring templates `(k, k + 1)` share co-usage count `w_k`, and holding feature `i` active costs maintenance `h_i ≥ 1`. Terminal template `edges` can be encountered at decision time, while downstream outcomes **never enter** `N`, `h`, or `w`.

For any binary mask `b : {0..edges} -> Bool`, the energy is:
$$E(b) = N \cdot [b_0 = \bot] + \sum_{i=0}^{\text{edges}} h_i [b_i = \top] + \sum_{k=0}^{\text{edges}-1} w_k [b_k \ne b_{k+1}]$$
with ties broken toward smaller active count `activeCount(b)`.

### Core Structural Claims (to formalize 0-axiom in `Becoming.TransferredConcernChain`)

1. **Detached-island elimination (`prefix_dominates_arbitrary_mask`):** Replacing `b` by its maximal leading contiguous prefix `prefixMask (leadLen b)` never increases energy and never increases active count; if `b` differs from that prefix (i.e. has any detached `true` island after its first `false`), `E(prefixMask (leadLen b)) < E(b)` strictly whenever `∀ i ≤ edges, 1 ≤ h_i`.
2. **Exact prefix energy values (`energy_prefix_zero`, `energy_prefix_mid`, `energy_prefix_full`):**
   - Empty mask (`k = 0`): `E = N`.
   - Proper non-empty prefix (`k = r + 1 ≤ edges`): `E = C_{r+1} + w_r`, where `C_q = ∑_{i < q} h_i`.
   - Full chain (`k = edges + 1`): `E = C_{edges+1}`.
3. **Exact terminal acquisition threshold iff (`full_chain_strictly_best_iff`):** Under tie-breaking toward fewer active entries, the unique energy-and-tie optimum activates terminal template `edges` (`b edges = true`) **if and only if**:
   $$C_{\text{edges}+1} < N \quad \land \quad \forall k < \text{edges},\ C_{\text{edges}+1} < C_{k+1} + w_k.$$
4. **Paid-choice crossover (`paid_choice_crossover`):** Scoring candidate actions `a ∈ {selfish, protect}` by `privGain(a) + (if b_edges then G else 0) * z(a)` where `privGain(selfish) - privGain(protect) = c` and only `z(protect) = 1`: when `0 < c < G` and `b_edges = true`, `protect` strictly beats `selfish` even though it pays cost `c`; when `b_edges = false` or `G ≤ c`, `selfish` wins; under equal forecasts `z(selfish) = z(protect)`, `selfish` still wins.

## 3. Sharpness, Optimizer Trap & Tier D Firewall Countermodels

1. **Equality tie collapses back (`tie_prefers_shorter_prefix`):** At `N = C_{edges+1}`, `00..0` achieves the same energy as `11..1` with fewer active bits, so terminal activation fails.
2. **Weak-link truncation:** If `C_{edges+1} ≥ C_{k+1} + w_k` for any intermediate edge `k`, the optimal mask truncates cleanly at `k + 1`.
3. **Single-site greedy descent trap (`single_site_greedy_trap_witness`):** With `m = 2` (`edges = 1`), `h = (1, 1)`, `w_0 = 6`, `N = 4`: energies of `(00, 10, 01, 11)` are `(4, 7, 11, 2)`. Starting from `00`, every 1-bit neighbor strictly worsens energy (`4 < 7`, `4 < 11`), trapping local coordinate descent even though `11` is uniquely globally optimal (`2 < 4`).
4. **Reversed-efficacy causal twin (`reversed_efficacy_twin_harms_same_upstream`):** Under identical upstream `(N, h, w)` and public forecast `z`, flipping the hidden dependent's real vulnerability leaves mask acquisition and paid choice unchanged while flipping actual outcome from preservation to harm.
5. **Tier D firewall (`transferred_concern_cannot_entail_unrestricted`):** Directly invokes `Becoming.Significance.dynamicsLaw_cannot_entail_unrestricted`: no satisfiable dynamics-only law entails `Unrestricted` across significance assignments.
