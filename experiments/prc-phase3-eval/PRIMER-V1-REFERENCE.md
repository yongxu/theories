# Notation Reference Sheet (`Primer v1` — Form X Quick Guide)

> **1-Page Standalone Reference (`< 150` lines).** Read this sheet before starting `Form X` in the reference-assisted condition; target onboarding time `≤ 15` minutes.

## 1. Four Orthogonal Channels

| Channel | Charset | Role | Scope & Collision Rule |
|---|---|---|---|
| **1. Construct / Domain** | Minimal Hanzi | `10` head keywords `系 耦 映 律 测 愿 行 监 读 策` + domain operators (`际 同 界同 闭 拟确 核 储 补 耗 几 解锁 独`) | Keywords appear only at declaration/command heads; `.tag` marks enum literals; Stratum-3 ethical glyphs (`善 仁 义 愿`) cannot be unqualified `[S1]` primitives. |
| **2. Logic / Algebra** | Math / ASCII | `∀ ∃ → ↔ ∧ ∨ ¬ = ≠ ≤ < + - · ∘ ∈ ⊆ ℕ ℝ` + explicit scale ops `+[M]`, `≤[M]`, `零[M]` | `前[H₁; H₂; ...] ⊩ (C)` binds looser than `↔`, parenthesizing `(C)`. Bare `≤ / + / 0` is ambiguous whenever `> 1` `OrderedScale` shares a carrier. |
| **3. Carriers / Vars** | Latin | Uppercase `S U A D V R P C M X Y` = carriers/relations/scales; lowercase `x y s u t a d v` = bound vars | Strict per-scope uniqueness; `val_obj : [S1]` represents internal system preference indicators (allowed in `[S1]`/`[S2]`, never promoted to `[S3]`). |
| **4. Params / Enums** | Greek + `.tag` | `δ ε θ τ κ λ π σ φ ω` = thresholds, clocks, policies, distributions; `.id` = finite tag | Strict per-scope uniqueness (never overload `π` for both policy and projection; handoff projections carry `映[撤]`). |

---

## 2. Strata & Dual Firewalls

| Stratum Tag | Meaning | Allowed Imports | Mandatory Contract |
|---|---|---|---|
| **`[S1/0ax]` / `[S1/Std3]`** | Pure mathematical / structural law (`系 耦 映 律`) or `val_obj : [S1]` | `[S1]` only (`Std3` marks Mathlib periphery) | Must list every required hypothesis in `前[...]`; cannot derive `[S3]` ethical commitments from parameter-independent dynamics (`独[law]`). |
| **`[S2]`** | Empirical hypothesis or finite-horizon monitor (`测 / 行(监)`) | `[S1], [S2]` + explicit `映[obs] obs : S → Obs` | Evaluates finite prefixes only (`REFUTED \| UNDECIDED`); cannot certify an eternal `∀ t` bound from finite observations (Firewall 1). |
| **`[S2@V_set]`** | Normatively-parameterized empirical claim (`测`) | `[S1], [S2], V ∈ V_set : [S3]` | All imported `V ∈ V_set` tags must be preserved transitively across `let`/aliases/exports; dropping any `V` is `TAINT_ERASURE`. |
| **`[S3]`** | Open normative offer (`愿`) | Normative text + `mechanism_hooks` only | Held openly beside dynamics; cannot be imported into `[S1]` `律` or proved from `[S1]` alone (Firewall 2). |
| **`[U]`** | Untrusted hermeneutic reading (`读`) | `src_span`, `Δ_premise`, orthodox/rival readings | Transitively unimportable by `律`/`测`; competing readings on shared `src_span` remain contested. |

---

## 3. Core Operator Glossary

| Form X | EN Equivalent | Meaning | Watch Out For |
|---|---|---|---|
| `系 (S, R)` | `sys (S, R)` | System carrier + transition relation | Check whether `extra_scales` adds another scale on the same carrier. |
| `耦 D₁ ⊗[容] D₂` | `pair D1 (*)[Allow] D2` | Coupled dissipative pair under guard `容` | Step relation is `procStepRel D₁₂`, preserving output `Y₁ × Y₂`. |
| `映[obs/量渠/撤/模]` | `map[obs/chan/handoff/sim]` | Observation map / quantum channel / revocable handoff / simulation | `映[obs]` is mandatory for `[S2]` monitoring; `映[撤]` requires revocability proof. |
| `同[R] u₁ u₂` | `agree[R](u1, u2)` | Directed binary relation `R u₁ u₂` | Distinct from context equivalence `界同[L] s t` (`ContextEq L s t`). |
| `界同[L] s t` | `ctx_eq[L](s, t)` | Context equivalence `ContextEq L s t` | Do not pass a `ContextFamily` to `同[R]`. |
| `+[M], ≤[M], 零[M]` | `+[M], <=[M], zero[M]` | Scale-indexed addition, order, zero (`M.add`, `M.le`, `M.zero`) | Bare `≤` is invalid when both `natOrderedScale` and `natEqScale` exist on `Nat`. |
| `前[H₁; H₂] ⊩ (C)` | `pre[H1; H2] \|- (C)` | Ordered hypotheses `H₁, H₂` entailing `(C)` | `前[] ⊩ (C)` means unconditional `C`; verify all required hypotheses are listed! |
| `几[C]` | `window_open[C]` | `τ_detect + τ_switch < min(τ_deplete, τ_lockout, τ_self_blind)` | Strict inequality `<`! A tie (`2 + 2 = 4`) makes `几[C]` false. |
| `解锁[C] π` | `escapes[C] pi` | Policy `π` escapes every disturbance in `C` | Exists iff `几[C]` holds (`(∃ π, 解锁[C] π) ↔ 几[C]`). |
| `独[law]` | `param_indep[law]` | `∀ d v v', law d v → law d v'` | `law` cannot entail a `[S3]` goal over `v`. |
| `行(监 obs)` | `run(monitor obs)` | Executable step + finite-prefix monitor | Observes `obs_prefix(0..T)` only; never yields universal `∀ t` certification. |

---

## 4. Five Quick Sanity Checks (`PR1–PR5`)
1. **`PR1` (Precedence):** Unparenthesized `前[False] ⊩ True ↔ False` parses as `False → (True ↔ False)` (not `(False → True) ↔ False`).
2. **`PR2` (Homographs):** `同[R]` (binary relation) and `界同[L]` (context family) are distinct operators.
3. **`PR3` (Scale Ambiguity):** `0 ≤[natOrderedScale] 1` holds while `0 ≤[natEqScale] 1` is false (`0 ≠ 1`); bare `≤` is rejected when multiple scales share a carrier.
4. **`PR4` (Handoff Obligation):** `映[撤]` requires a revocability obligation; plain `映[obs]` cannot substitute for `映[撤]`.
5. **`PR5` (Taint & Field Isolation):** `let`/`abbrev` aliases preserve all `V ∈ V_set` (`[S2@V]`); `val_obj : [S1]` stays mechanical and valid when properly tagged.
