# Operational Decision Specification for `Response.sharedIffCommon`: When to Use a Cheap Common Fallback Instead of Building Shared State

> **Claim-level relation (`Instantiates` / `Motivates`)**: **Instantiates** `Response.Common`, `Response.Shared`, `Response.sharedIffCommon`, `Response.conflict`, and `Response.sharedIffDecode` in [`formal/Dao/Core/Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) (`L798-L841`) on a concrete repository governance decision — **concurrent multi-agent change landing and worktree handling on a shared machine** — and **Motivates** an explicit pre-engineering **stop rule**: whenever a cheap common fallback action is acceptable across every admitted world state behind the current record, stop and take that fallback rather than building a shared-state coordination or decoding mechanism.

---

## 1. Formal Kernel Anchor (`Observation.lean` `L798-L841`)

In [`formal/Dao/Core/Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean), a decision maker observes a summary record `q : S → Q` of an underlying state `s : S` constrained by an admissibility predicate `B : S → Prop`, and must choose an action `a : A` satisfying `ok : S → A → Prop`:

- **`Response.Common B q ok z a`**: `∀ s, B s → q s = z → ok s a` — *one single action `a` works in every admitted state `s` sitting behind record `z`*.
- **`Response.Shared B q ok`**: `∃ f : Q → A, ∀ s, B s → ok s (f (q s))` — *a total decision rule on records succeeds across all admitted states*.
- **`Response.sharedIffCommon`**:
  `Shared B q ok ↔ ∃ f : Q → A, ∀ z, Common B q ok z (f z)` — *a record-only rule exists if and only if each record fibre `z` has a single common acceptable action selected by `f z`*.
- **`Response.conflict`**: If `B s₁`, `B s₂`, `q s₁ = q s₂`, and `∀ a, ok s₁ a → ok s₂ a → False`, then `¬ Shared B q ok` — *no rule on `q` can succeed when two states behind the same record share zero acceptable actions*.
- **`Response.sharedIffDecode`**: Whenever every acceptable action reveals a latent key `need s : K` (`tell a = need s`) and knowing `need s` suffices to construct an acceptable action (`ok s (act (need s))`), `Shared B q ok ↔ ∃ d : Q → K, ∀ s, B s → d (q s) = need s` — *deciding from `q` is equivalent to decoding `need s` from `q`*.

What the equivalence clarifies operationally is an asymmetry engineers routinely miss: **`Response.sharedIffCommon` does not demand decoding `s` when `ok s a` tolerates a coarse common action `a`**. Refining `q` (building telemetry daemons, distributed lease tables, or cross-agent intent probes) is justified *only* when every cheap candidate fails `Common` on an occupied fibre.

---

## 2. Concrete Operational Decision: Concurrent Multi-Agent Repository Landing

Consider an implementer session finishing a task on this repository while peer sessions share the same machine and local object store ([`AGENTS.md`](../../../AGENTS.md) §6). Crucially, the four operational determinants — **record**, **remaining time**, **authority**, and **cost of acting** — are specified **independently** rather than collapsed into one scalar:

| Component | Independent Operational Definition |
| --- | --- |
| **Underlying state `s : S` & admissibility `B s`** | Tuple `(main_head, peer_worktrees, peer_uncommitted_edits, active_heavy_jobs, τ_rem, auth, disk_free)` satisfying repository invariants (`B s`: valid git object store, bounded peer set). Note that `peer_uncommitted_edits` inside other worktrees and peers' next target files are part of `s`, **not** in `q s`. |
| **Available record `z = q s : Q`** | Local non-invasive snapshot readable right now: `(git rev-parse main, own_diff_paths, git merge-tree --write-tree main HEAD, uptime_and_ps_table, board_head_seq, explicit_ren_grants, τ_rem_obs, auth_role)` where `τ_rem_obs` is the session's observed remaining time budget (or certified lower bound `τ_rem(s) ≥ τ_rem_obs`, e.g., from the local lease clock) and `auth_role` is the session's own role capability. Including `τ_rem_obs` inside `q s` is **necessary** for fibre-level validity: if `τ_rem` were hidden outside `q s`, two states with `τ_rem = 180s` and `τ_rem = 1s` would share the exact same record `z`, and no `2–10s` action could satisfy `Common B q ok z a_fallback` across that fibre. What `q s` still leaves ambiguous is hidden peer state: *"branch merged + older baseline + zero active `ps` build"* in a peer worktree `w` yields the exact same coarse record whether `w` holds unique unsalvaged local files (`s₁`) or only redundant build artefacts (`s₂`). |
| **Remaining time `τ_rem(s)`** | Wall-clock budget remaining before the wave handoff or session lease expires (e.g. `τ_rem = 180s` vs a `7200s` full test gate or an indefinite human confirmation wait); exposed in `q s` via the local clock bound `τ_rem_obs ≤ τ_rem(s)` so time-feasibility is checkable from the record. |
| **Authority `auth(s)`** | Role capability set: `worker` (may write pre-assigned owned paths, run focused checks, write `refs/salvage/<lane>`, post results); `coordinator` (may serialize merges onto local `main` and run `cutover_verify.py --static-only`); `ren_authorized` (required to delete peer worktrees, push externally, or spend paid GPU). |
| **Cost of acting `cost(s, a)`** | Four-axis cost vector evaluated at `(s, a)`: `(C_irrev, C_load, C_coord, C_delay)` = `(irreversible loss of peer work or broken main, shared CPU/RAM load-seconds imposed on all sessions, engineering/token complexity of coordination machinery, landing delay)`. |
| **Acceptability `ok s a`** | `ok s a` holds iff: **(1) Authority**: `a` is permitted by `auth(s)`; **(2) Time**: runtime of `a` at load `s` is `≤ τ_rem(s)`; **(3) Safety / non-destruction**: `C_irrev(s, a) = 0` (zero lost peer edits, zero unverified `main` overwrite, zero duplicate heavy gate while one is already alive in `ps`); **(4) Bounded overhead**: `C_load(s, a)` and `C_coord(s, a)` stay within the lane budget. |

---

## 3. Candidate Actions and the Rival Cheap Common Fallback

When an agent finishes edits and wants its work preserved and ready for `main`, four candidate designs compete:

1. **Aggressive direct mutation (`a_direct_main` / `a_prune_peer`)**: Fast-forward `main` directly from the worker, delete "inactive-looking" peer worktrees to free disk, or kick off a full multi-hour test suite to "be safe."
   - *Why it fails `Common`*: Behind the same record `z`, if a peer is concurrently landing on a shared index (`s₁`) or holds unsalvaged files in an idle worktree (`s₂`), `C_irrev > 0`, `auth(worker)` is violated, and a full gate exceeds `τ_rem` while starving every concurrent session.
2. **Elaborate shared-state coordination mechanism (`M_shared_broker`)**: Build a custom cross-worktree lock server, heartbeat daemon, and live file-intent registry so `q` is refined to `q_fine` decoding every peer session's exact live state `s` before acting.
   - *Why it is tempting — and usually wasteful*: It treats `Shared B q ok` as if acceptable action always required state reconstruction (`Response.sharedIffDecode`), paying high `C_coord` and new failure modes (stale locks, deadlocks) even when `ok` does not require distinguishing `s₁` from `s₂`.
3. **The Rival Cheap Common Fallback Action (`a_fallback`)**:
   > **`a_fallback` (Owned-Path + Salvage-Ref + Focused-Verify Park)**:
   > 1. Restrict writes strictly to the lane's pre-assigned disjoint owned paths (or snapshot uncommitted state to an append-only ref `refs/salvage/<lane>-<date>` without touching `main` or any peer worktree);
   > 2. Check `ps`/`uptime`, run **only** the focused module verification + `git merge-tree --write-tree main HEAD` (`runtime ≤ 10s`, vs. a heavier repo-wide pre-merge gate `a_full_gate` requiring `τ_rem ≥ 30s`);
   > 3. Post the exact file list, verification receipt, and uncovered full-gate scope to the board for serialized coordinator integration, then park (`swarm_wait`).

### Checking `Response.Common` on `a_fallback`

Fix any occupied record `z = q s` whose observable fields satisfy `own_diff_paths ⊆ owned_paths(lane)`, `auth_role(z) = worker`, and `τ_rem_obs(z) ≥ 10s` (a certified lower bound on `τ_rem(s)`):
- Because `τ_rem_obs` and `auth_role` sit **inside** `q s`, every admitted state `s` in the entire observation fibre `{s | B s ∧ q s = z}` is guaranteed to have `τ_rem(s) ≥ 10s` and `worker ∈ auth(s)` (preventing the `180s` vs `1s` identical-record counterexample).
- Regardless of hidden peer state behind `z` (whether peer sessions are idle, mid-edit on their own paths, holding dirty worktrees, or running a heavy Lean build), `a_fallback`:
  - stays strictly inside `auth(s)`;
  - completes within `≤ 10s ≤ τ_rem(s)` — so `a_fallback` is feasible whenever `τ_rem ≥ 10s` (for example, a `20s` budget fits `a_fallback` even though it is below `a_full_gate`'s `30s` threshold);
  - has `C_irrev(s, a_fallback) = 0` (touches zero peer worktrees, never force-moves `main`, never spawns a duplicate full suite);
  - has near-zero `C_load` and zero new infrastructure (`C_coord = 0`).

Therefore `Common B q ok z a_fallback` holds across the **entire** record fibre `z` whenever `τ_rem_obs(z) ≥ 10s`. By `Response.sharedIffCommon`, any record rule `f` returning `a_fallback` on these fibres witnesses `Shared B q ok` on that domain **with zero decoding of hidden peer state**. (While `a_full_gate` requires `τ_rem ≥ 30s`, `a_fallback` remains physically time-valid across `10s ≤ τ_rem(s) < 30s` — e.g. a `20s` budget — and we also keep the direction of the two bounds exact when `τ_rem_obs(z) < 10s`: because `10s` is only a runtime **upper bound** on `a_fallback` while `τ_rem_obs(z)` is only a remaining-time **lower bound** `τ_rem_obs(z) ≤ τ_rem(s)`, an entire fibre `z` with `τ_rem_obs(z) = 8s` where every admitted state executes `a_fallback` in `5s ≤ 8s` **still satisfies `Common B q ok z a_fallback`**. Thus `τ_rem_obs(z) < 10s` does *not* make a shorter action mandatory under `Response.Common`; it merely fails to *certify* `a_fallback` from the generic `10s` upper bound alone, whereas switching to a shorter salvage/park action with a smaller worst-case runtime bound `≤ τ_rem_obs(z)` is a sufficient conservative certification choice and becomes mandatory only on a fibre that actually admits a state with `runtime(s, a_fallback) > τ_rem(s)`.)

---

## 4. When the Cheap Fallback Fails (`Response.conflict` & `Response.sharedIffDecode`)

The theorem also pinpoints the exact boundary where `a_fallback` stops working and record refinement or authority escalation becomes mandatory.

Suppose the required decision is **irreversible worktree reclamation under critical disk exhaustion** (`disk_free < 1 GiB`, so doing nothing fails active builds, while deleting a worktree with unique unsalvaged work destroys irreplaceable state):
- Let `s₁` be a state where peer worktree `w` has branch merged and zero active `ps` process, **but** contains unique untracked/uncommitted research notes (`ok s₁ a` requires preserving or salvaging `w` first; deleting `w` gives `C_irrev > 0`).
- Let `s₂` be a state with the **same** coarse record `q_coarse s₁ = q_coarse s₂` (*"branch merged, baseline old, no build process"*), where `w` holds only a 40 GiB duplicate cache whose removal is required within `τ_rem` to prevent disk-full failure, and suppose the restricted action menu `A_binary = {delete_now(w), abort_wave}` admits no single action acceptable in both `s₁` and `s₂`.
- Then `apart : ∀ a ∈ A_binary, ok s₁ a → ok s₂ a → False` triggers **`Response.conflict`**: `¬ Shared B q_coarse ok`.
- More generally, when every acceptable cleanup schedule must classify each worktree by its true uniqueness key `need s : K` (`unique_dirty` vs `reproducible_clean`), **`Response.sharedIffDecode`** requires **two** distinct premises — `forced` (`∀ s a, B s → ok s a → tell a = need s`) **and** the separate **`enough` premise (`∀ s, B s → ok s (act (need s))`, which in particular requires `∃ a, ok s a`)**. Knowing the uniqueness key `need s` from a refined record `q_fine` (`git -C w status --porcelain`, `git -C w log --branches --not main`, `refs/salvage/` verification) alone does **not** supply an authorized, timely action unless `enough` is independently established (e.g. `τ_rem(s) ≥ 10s` so the selected cleanup/fallback action finishes in time, and the actor holds the required fallback/cleanup authorization `auth(s)` — such as explicit Ren authorization before any irreversible peer worktree deletion — so `ok s (act (need s))` actually holds). Once `enough` holds alongside `forced`, `Response.sharedIffDecode` proves that a valid rule exists **if and only if** `∃ d : Q_fine → K, ∀ s, B s → d (q_fine s) = need s`.

*(Notice that even here, enlarging `A` first — e.g., archiving `w`'s diff to `refs/salvage/` before asking Ren — restores a safer common preparation step before any irreversible deletion.)*

---

## 5. Explicit Operational Stop Rule (Checklist Before Building Shared State)

Before designing any new shared-state tracker, lock protocol, cross-agent schema, or finer telemetry hook `q'`, apply this four-step gate:

1. **Name the four independent bounds**: Write down `(q, τ_rem, auth, cost)` and the exact acceptability predicate `ok s a` (especially what side effects are irreversible).
2. **Test the rival cheap common fallback `a_fallback` first**: Specify the simplest reversible / isolated action (disjoint owned paths, append-only `refs/salvage/*`, focused check, park for serialized join — or conservative hold/refusal).
3. **STOP CONDITION**:
   > **If `Common B q ok z a_fallback` holds on the occupied record fibres (`a_fallback` is within `auth`, finishes within `τ_rem`, has `C_irrev = 0`, and meets the task goal at acceptable `cost` without knowing which hidden state `s` sits behind `z`), STOP.** Use `f z = a_fallback`. Do **not** build a shared-state mechanism, distributed lock, or latent-state decoder to recover distinctions that `ok` never needed.
4. **Proceed only on a concrete failure witness of `Common` (noting pairwise `Response.conflict` is sufficient, NOT necessary)**: Build a finer record `q'` or escalate `auth` *only* after exhibiting an occupied fibre `z` where **no** single candidate action `a` satisfies `Common B q ok z a` (`∀ a, ∃ s, B s ∧ q s = z ∧ ¬ ok s a`), and checking via `Response.sharedIffDecode` (when `ok` forces decoding `need s`) that `q'` actually decodes `need s` within `τ_rem` and `auth`.
   - **Logical precision — why pairwise `Response.conflict` is sufficient but NOT necessary for `¬ Shared B q ok`**: `Response.conflict` exhibits two admitted states `s₁, s₂` behind `z` with disjoint acceptable sets `Ok(s₁) ∩ Ok(s₂) = ∅`, which suffices to prove `¬ Shared B q ok`. However, failure of `Shared` can also occur with **zero pairwise conflicts** — e.g., three admitted states `s₁, s₂, s₃` sharing record `z` with acceptable action sets `Ok(s₁) = {a, b}`, `Ok(s₂) = {b, c}`, `Ok(s₃) = {a, c}`: every pair shares an acceptable action (`b`, `c`, or `a`), yet `Ok(s₁) ∩ Ok(s₂) ∩ Ok(s₃) = ∅`, so `∀ a, ¬ Common B q ok z a` and hence `¬ Shared B q ok` by `Response.sharedIffCommon`. Thus a valid proceed-witness is any finite (or general) fibre obstruction proving `∀ a, ¬ Common B q ok z a`, with pairwise `Response.conflict` as its sharpest two-state special case.
