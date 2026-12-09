# Algebraic SPPF Fiber-Chart Specification (`daoli-cgg/src/fiber_chart/`, `Op 15`)

> **Origin & Status (`PRC10` Phase 0 Lock):** Persists the `ff070a9f` algebraic SPPF Fiber-Chart **4-Fate & 4-Law** design into the repository as the authoritative `#![no_std]` Rust/WASM specification for `daoli-wasm/cgg/daoli-cgg/src/fiber_chart/` (`Op 15`), paired with the 157-case parity & Gate 1 adversarial corpus [`fiber_chart_157.json`](../../daoli-wasm/cgg/tests/fiber_chart_157.json).
>
> **Hard Constraints:**
> - `#![no_std]`, `#![forbid(unsafe_code)]`, **zero `f32`/`f64` floats**, `0` WASI/host imports, `EXACT_LEAN=0`.
> - **Frozen TCB:** Zero byte modifications to `daoli-kernel` v1.1 (`daoli_kernel_wasm.wasm == 178,251 B`, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`).
> - **Three Registers & Two Non-Entailments:** Model-only checking (`理 ⊢`, `NEVER_CERTIFIED_BY_FINITE_LOGS`, `验 ⊭`), Is–Ought isolation (`独 ⊭`: `S3`/`U` `lean_anchors == []`, `U` isolated via `E-READ-IMPORT`), and Rule 2 (`依然未知`: `如` and unseen tokens remain `OPEN_LOCUS` / `UNMAPPED_YET`, never deleted as deadwood).

---

## 1. Motivation: Why Greedy Left-to-Right Segmentation Breaks Chinese Semantics

The Python reference parser ([`parser.py`](parser.py)) uses longest-match greedy forward tokenization and deterministic single-tree clause reduction. On clean canonical sentences this produces valid `SemExpr` ASTs, but it fails structurally on four families of real Chinese input:

1. **Silent ambiguity crushing:** Classic structural ambiguities (`下雨天留客天留我不留`, `研究生命的起源`, `南京市长江大桥`, `他喜欢看书和画画`) are collapsed to one arbitrary greedy parse without preserving competing parses.
2. **Compound / bare-homograph collisions & zero-lexical-ban multi-fiber routing:** `应当`, `当且仅当`, `当此`, `当际`, `稳当`, `得当`, `妥当`, `当下`, `当前`, `当时` (`DANG_SAFE_WORDS`) and multi-fiber operators (`当、常、欲、敢、应、宜、勿、莫`, plus `则、为、故、上、而、以、可、必、宁、微、诚、信`) must never be mis-segmented char-by-char or silenced by lexical word bans; frozen idioms (`东西`, `马上`, `左右`, `不高兴`) must never be falsely decomposed into literal parts (`东 ∧ 西`, `不(高 ∧ 兴)`). Under the converged **Zero-Lexical-Ban Multi-Fiber Principle**, context-closed uses resolve deterministically (`当且仅当` = `IFF`, `甲欲X` = `Val(agent)`, `知危而敢行` = risk-threshold action, `相应/应对` = causal response, `器宜其境` = structural fit, `既欲V，宜A勿B` = explicit-`Val` conditional `法`, `莫不/莫能` = `S1` universal negation), genuinely bare/ambiguous uses emit `OPEN_LOCUS` / `缺` / `MetaFork`, and Firewall 2 (`独 ⊭`) is enforced at the semantic/taint layer (`S3` `lean_anchors == []`, no unconditioned `S1 -> S3` smuggling, `[U]` isolated).
3. **Static vs. relational quotient confusion:** Carriers like `分数`, `指标`, `系统` must remain `INTACT` in neutral contexts (`我把蛋糕分成两份，计算分数`), while relational exclusion operators (`只看`, `仅指`, `以X概全`) trigger `PROJECTED` (`K_4.QuotPack`) without statically blacklisting carrier nouns.
4. **Cross-clause dynamic bindings:** Runtime `SituationBinding` overlays and sequential `X者，Y也` `VerbRegistry` definitions across clauses must resolve dynamically without mutating the static lexicon.

The **Algebraic SPPF Fiber-Chart (`Op 15`)** solves all four cleanly in bounded `#![no_std]` Rust by computing a **Shared Packed Parse Forest (SPPF)** where every chart cell tracks its **Composition Fate**, **Wall 3 Combinator**, **Epistemic Taint**, **AST Hash**, **Top-2 Backpointers**, and **Open-Locus Flag** simultaneously.

---

## 2. The 4-Fate Lattice & 4 Laws

### 2.1 The 4 Composition Fates (`CompositionFate`)

Every chart derivation step `(A, B) -> C` (or unary lift `A -> C`) assigns one of four mutually exclusive compositional fates:

| Fate | Zh | Algebraic Mechanism | Wall 3 / `cgg-wall3-v1` Grounding | Semantics & Examples |
|---|---|---|---|---|
| **`INTACT`** | `通 / 合` | Fiber Meet `F(A) ⊓ F(B)` or Wall 3 `K_1..K_5` | `K1.{Pi,Lam,App,Let}`, `K2.{SigmaRefine,Restrict,ProjDom,ProjCod}`, `K3.{Prod,Meet,Swap}`, `K5.{Lfp,Gfp,Box,Reach}` | Pass-through (`贯`, `x + f(x)`) preserves distinct fibers & role asymmetry (`A ▷ B ≠ B ▷ A`: `蜂蜜` vs `蜜蜂`, `抓栏杆不坠` vs `抓雏鸟伤其羽`, `计算分数`). |
| **`PROJECTED`** | `影 / 盲` | Quotient / Exclusion `K_4.QuotPack` | `K4.ExactSummary` (`ConstId 14`, `cgg_kind: "QuotPack"` / `"QUOTIENT"`) + `BlindnessObligation` | **Relationally triggered ONLY** by coarsening/exclusion operators (`只看`, `仅指`, `以X概全`, `偏取`). Marks lossy summary projection; verified `界盲` additionally requires an `UnfoldingState` fiber-collision witness (`Agree s₁ s₂ ∧ P s₁ ∧ ¬ P s₂`). |
| **`SEVERED`** | `断 / 流变` | Diachronic `idiom_drift` (`T1..T4`) | `Core.Root` (`ConstId 1`, `CARRIER`/`PRED`, `meta.idiom_drift = true`, `Term.Const` holistic binding) | Non-compositional frozen compounds (`meaning(AB) ≠ eval(K_k(A, B))`): `东西` (entity, not `东 ⊗ 西`), `马上` (immediately), `左右` (approx), `应当` (context-closed `S3` normative compound, never char-split as bare `当`), `不高兴` (`NOT(高兴)`). Never faked as `K_1..K_5`; never deletes `unmapped_yet`. |
| **`OPEN_LOCUS`** | `开穴 / 依然未知` | Rule 2 Open Unknown | `OperatorKind.UNMAPPED_YET` (`ConstId 1`, `epistemic_status: "依然未知"`, `has_open_locus: true`) | Bare `如`, `假如`, `如果`, `如何`, or any glyph/frame absent from `COMPACT_LEXICON` and active `lexicon_overlay` (e.g., `鲲`). Propagates monotonically to root (`UNDECIDED_UNMAPPED_YET`, `kernel_verified = false`). |

**Closed-vocabulary vs. Open-locus distinction:**
- `INTACT`, `PROJECTED`, and `SEVERED` are **closed/resolved** fates (all constituent tokens exist in `COMPACT_LEXICON` or the active `lexicon_overlay`). Under binary composition, resolved fates combine via the join order `INTACT < PROJECTED < SEVERED` (recording `projected_present` and `severed_present` flags orthogonally so neither masks the other).
- `OPEN_LOCUS` is **absorbing for root admissibility** via the boolean latch `has_open_locus: bool` (Guard 4): any subtree containing `OPEN_LOCUS` forces `has_open_locus = true` at the root, regardless of whether sibling subtrees are `INTACT`, `PROJECTED`, or `SEVERED`.

### 2.2 The 4 Laws of the Fiber Chart

1. **Law 1 — Directional Fiber-Meet Asymmetry & Neutral Verb Invariance (`K_2` + `K_1`):**
   Modifier/head refinement is non-commutative (`A ▷ B ≠ B ▷ A`: `蜂蜜 ≠ 蜜蜂`), and lexical entries carry **zero moral polarity bias**. Contrasting pairs such as `抓栏杆不坠` and `抓雏鸟伤其羽` compile through the exact same neutral `VerbSchema` for `抓` (`AddEdge("held_by", ...)` + `RestrictTransitions("$target", ("free_move",))`); stability vs. harm emerges solely from `UnfoldingState` dynamics.
2. **Law 2 — Relational Coarsening & Witness-Gated Blindness (`K_4` + Guard 1):**
   `PROJECTED` is emitted **if and only if** a relational coarsening/exclusion operator (`只看`, `仅指`, `以X概全`, etc.) governs the span. Carrier nouns (`分数`, `指标`, `系统`) alone never trigger `PROJECTED`. Furthermore, `PROJECTED` emits a `BlindnessObligation`; upgrading `PROJECTED` to proved `界盲` (`QuotBlind`) requires a concrete `UnfoldingState` witness `(s₁, s₂)` satisfying `Agree s₁ s₂ ∧ P s₁ ∧ ¬ P s₂` (`Becoming.Kernel.Modal.agree_refutes_closed_cert`).
3. **Law 3 — Non-Destructive SPPF Ambiguity & Explicit Span-State Overflow (Guards 2–3):**
   Every SPPF cell `(i, j, QuotientSig)` preserves `(min_cost, top2_backptrs: [Option<Backptr>; 2])` deduplicated by structural `AstHash` and propagates `parse_count >= 2` upward so competing readings emit `AMBIGUOUS_MULTI_PARSE` instead of being silently crushed. If any span `(i, j)` attempts to allocate a `257`-th distinct `(QuotientSig, AstHash)` state, the chart immediately latches and returns `UNDECIDED_BUDGET_OVERFLOW` (`MAX_STATES_PER_SPAN = 256`), never silently pruning.
4. **Law 4 — Monotonic Taint, Sequential Overlay & Non-Entailment Preservation (`K_6a/b/c` + Guards 4–5):**
   Epistemic strata (`S1 ≤ S2 ≤ S3`, isolated `U`), `BranchTaint`, `has_open_locus`, and sequential clause-level `lexicon_overlay` updates (`SituationBinding` + left-to-right `X者，Y也` `VerbRegistry`) propagate monotonically. `has_open_locus == true` forces `Op 12`/`Op 14`/`Op 15` to `UNDECIDED_UNMAPPED_YET` (`kernel_verified = false`); `[U]` mixing rejects with `E-READ-IMPORT` / `REJECTED_READING_U`; positive `S1/S2 -> S3` or anchored `S3` rejects with `REJECTED_FW2`; finite passes always carry `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"` (`验 ⊭`).

---

## 3. Hardened Architectural Guards (1–5)

### Guard 1 — Relational `PROJECTED` Trigger & `UnfoldingState` `界盲` Witness
- **Prohibition:** The lexer/chart MUST NOT maintain a static list of "quotient-blind carriers" (never tag `分数`, `指标`, `系统`, `表面`, `数字` as `PROJECTED` by noun identity).
- **Trigger:** `PROJECTED` (`K_4.QuotPack`) is triggered ONLY when a relational coarsening/exclusion operator (`只看`, `仅指`, `以X概全`, `偏取`, `独观`) binds its `scope`/`focus` role over a target fiber:
  - `我把蛋糕分成两份，计算分数` -> `分数` is `CARRIER` (`INTACT`), `projected_triggered = false`.
  - `系统只看分数，时间长了就会越来越盲` -> `只看` constructs `QUOTIENT(只看, focus=分数)`, setting `fate = PROJECTED` and attaching `blindness_obligations: [{ operator: "只看", target: "分数", witness_required: "unfolding_fiber_collision" }]`.
- **Upgrading to `界盲`:** Only when an accompanying `UnfoldingState` supplies two states `(s₁, s₂)` that collide under the induced coupling/quotient (`fiber_map(s₁) == fiber_map(s₂)` while `guard(s₁) != guard(s₂)`) does `Op 14`/`Op 15` mark `quotient_blindness_witnessed = true`.

### Guard 2 — SPPF Cell `(min_cost, top2_backptrs)` & `AMBIGUOUS_MULTI_PARSE`
Every chart cell is indexed by `(i: u16, j: u16, sig: QuotientSig)` where `QuotientSig` is the equivalence signature of the partial derivation (`cat_tag`, `stratum`, `fate_class`, `head_role_mask`, `neg_parity`). Inside a cell:
```rust
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Backptr {
    pub split_k: u16,       // split point for binary rule; j for unary/lexical
    pub left_cell: u32,     // index in CellArena
    pub right_cell: u32,    // u32::MAX if unary/lexical
    pub rule_id: u16,       // Wall 3 / CGG grammar rule ID
    pub cost: ExactRat,     // deterministic rule weight (zero floats)
    pub ast_hash: u64,      // structural hash of SemExpr node
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiberCell {
    pub span: (u16, u16),
    pub sig: QuotientSig,
    pub min_cost: ExactRat,
    pub top2_backptrs: [Option<Backptr>; 2],
    pub parse_count: u32,   // saturating count of distinct AstHashes
    pub seen_hashes: Vec<u64>, // bounded <= 256 per span
    pub fate: CompositionFate,
    pub has_open_locus: bool,
    pub taint: Taint,
}
```
- **AST-hash deduplication:** Two derivations yielding the same normalized `SemExpr` `ast_hash` in the same `(i, j, sig)` cell merge without incrementing `parse_count` (preserving the lower-weight `Backptr`). Two derivations with distinct `ast_hash`es keep `top2_backptrs = [best, second_best]` ordered by `(cost, ast_hash)` and increment `parse_count` (`parse_count >= 2`).
- **Upward propagation:** When parent cell `P` combines `L` and `R`, `P.parse_count` accumulates `L.parse_count.saturating_mul(R.parse_count)` across distinct packed backpointers. Thus any inner ambiguity (`研究生命的起源`, `南京市长江大桥`, `下雨天留客天留我不留`, `他喜欢看书和画画`) propagates `parse_count >= 2` to the root cell `(0, N, RootSig)`.
- **Non-crushing verdict:** Whenever root `parse_count >= 2` (or `top2_backptrs[1].is_some()`), `Op 15` emits `"ambiguous_multi_parse": true`, `"parse_count": <n>`, `"alternatives": [<SemExpr #1>, <SemExpr #2>]`, and status `"AMBIGUOUS_MULTI_PARSE"` (or `"UNDECIDED_UNMAPPED_YET"` paired with `"ambiguous_multi_parse": true` if `has_open_locus` is also true — neither ambiguity nor Rule 2 unknown status may hide the other!).

### Guard 3 — Explicit `UNDECIDED_BUDGET_OVERFLOW` Past 256 States Per Span
- **Hard constant:** `pub const MAX_STATES_PER_SPAN: usize = 256;`
- **Counting:** For every span `(i, j)`, count total distinct `(QuotientSig, AstHash)` entries inserted across all cells in span `(i, j)`.
- **Fail-explicitly:** The moment an insertion for span `(i, j)` would push `span_state_count > 256`:
  - **NEVER** evict, drop, or silently prune states.
  - Immediately record `BudgetOverflow { span: (i, j), states_seen: 257, limit: 256 }` and return:
    ```json
    {
      "ok": true,
      "schema_version": "cgg-wall3-v1",
      "status": "UNDECIDED_BUDGET_OVERFLOW",
      "kernel_verified": false,
      "budget_overflow": { "span": [i, j], "limit": 256 },
      "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"
    }
    ```

### Guard 4 — Monotonic `OPEN_LOCUS` Propagation (`UNDECIDED_UNMAPPED_YET`, `依然未知`)
- **Lattice invariant:** Every `FiberCell` carries `has_open_locus: bool` and `unmapped_glyphs: Vec<String>`.
  - Any leaf matching `UNMAPPED_YET` (`如`, `假如`, `如果`, `如何`, or unseen glyph absent from `COMPACT_LEXICON ∪ lexicon_overlay`) initializes `has_open_locus = true` and `fate = CompositionFate::OpenLocus`.
  - Any binary/unary combination sets `parent.has_open_locus = left.has_open_locus || right.has_open_locus` and unions `unmapped_glyphs`.
- **Root & `Op 12`/`Op 14` gating:** If root `has_open_locus == true`:
  - `Op 15` sets `"has_open_locus": true`, `"epistemic_status": "依然未知"`, `"kernel_verified": false`, `"status": "UNDECIDED_UNMAPPED_YET"` (retaining `"ambiguous_multi_parse": true` if `parse_count >= 2`, and keeping FW2 rejections higher priority if an `E-FW2-*` or `E-READ-IMPORT` violation also occurred, matching `wire_v1.rs` / `unfolding_cert.rs` gate ordering!).
  - When lowered to `Op 12` or `Op 14`, the emitted `cgg-wall3-v1` JSON explicitly preserves `unmapped_yet: true` / `依然未知` nodes so `Op 12`/`Op 14` MUST yield `"UNDECIDED_UNMAPPED_YET"` (`"kernel_verified": false`).

### Guard 5 — Dynamic `lexicon_overlay`, Explicit-Sign `ExactRat`, & Canonical `cgg-wall3-v1` Output
1. **Dynamic `lexicon_overlay` (`SituationBinding` + Sequential `X者，Y也` `VerbRegistry`):**
   - **Pre-parse `SituationBinding` overlay:** Accepts optional `lexicon_overlay.binding` (`entity_map`, `attr_map`, `edge_map`, `direction_deltas`, `pred_map`) mirroring [`evaluator.py::derive_binding_lexicon`](evaluator.py#L212). Keys not already mapped in static `COMPACT_LEXICON` are overlaid into the request-local chart lexicon as `S1` `CARRIER` / `PRED` / `QUOTIENT`, **never mutating static tables**, while tokens absent from both remain `OPEN_LOCUS`.
   - **Sequential `X者，Y也` `VerbRegistry` overlay across clauses:** Input text split into clauses/sentences `[c_0, c_1, ..., c_{k-1}]` is processed sequentially left-to-right. When `c_t` is a valid definition `X者，Y也` (`DEF_EQ`), `X` is registered into the local `VerbRegistry` overlay for `c_{t+1} .. c_{k-1}` (and `c_t` itself binds `X` as the defined head without flagging `X` as `UNMAPPED_YET`), while `c_0 .. c_{t-1}` do NOT retroactively see `X`.
2. **Explicit-Sign Checked `ExactRat` (Future `.wen`-Safe):**
   ```rust
   #[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
   pub enum Sign { Pos, Neg }

   #[derive(Clone, Copy, Debug, Eq, PartialEq)]
   pub struct ExactRat {
       pub sign: Sign,
       pub num: u64, // always reduced: gcd(num, den) == 1; if num == 0 then sign == Sign::Pos, den == 1
       pub den: u64, // strictly >= 1
   }
   ```
   - Why explicit `Sign` + `u64`? Negating `i64::MIN` overflows in signed two's complement, and `.wen` (self-hosted `wen-compiler`) represents exact rationals cleanly as an algebraic ADT `Rat(sign: Sign, num: i64/u64, den: i64/u64)` without signed negation edge cases.
   - All arithmetic (`checked_add`, `checked_sub`, `checked_mul`, `checked_cmp`) uses `u128` intermediates with `gcd` normalization and fails explicitly with `E-CGG-LIMIT` if normalized `num` or `den` exceeds `u64::MAX`.
   - JSON output: integer `"0"` / `i64` when `den == 1` and fits in `i64`, otherwise exact string `"-p/q"` or `"p/q"` (`0` floats anywhere).
3. **Canonical `cgg-wall3-v1` `SemExpr` JSON Output (`evaluator.py` & `Op 12` Compatible):**
   Every parse alternative emitted by `Op 15` uses the exact `cgg-wall3-v1` wire structure consumed by [`bridge_cgg.py`](bridge_cgg.py) and [`wire_v1.rs`](../../daoli-wasm/cgg/daoli-cgg/src/wire_v1.rs):
   ```json
   {
     "schema_version": "cgg-wall3-v1",
     "ok": true,
     "op": 15,
     "status": "AMBIGUOUS_MULTI_PARSE | KERNEL_ADMISSIBLE | UNDECIDED_UNMAPPED_YET | UNDECIDED_BUDGET_OVERFLOW | REJECTED_FW2 | REJECTED_READING_U",
     "kernel_verified": false,
     "kernel_admissible": true,
     "fate": "INTACT | PROJECTED | SEVERED | OPEN_LOCUS",
     "parse_count": 2,
     "ambiguous_multi_parse": true,
     "has_open_locus": false,
     "unmapped_glyphs": [],
     "blindness_obligations": [],
     "stratum": "S1",
     "taint": { "stratum": "S1", "offers": [], "eff_vars": [] },
     "fw2_meta_denial": false,
     "errors": [],
     "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
     "lexicon_overlay_applied": { "binding_keys": [], "defined_verbs": [] },
     "ast": { "...": "top-1 cgg-wall3-v1 SemExpr node" },
     "alternatives": [
       { "rank": 1, "cost": "1", "ast_hash": "...", "fate": "...", "ast": {} },
       { "rank": 2, "cost": "2", "ast_hash": "...", "fate": "...", "ast": {} }
     ]
   }
   ```

---

## 4. `#![no_std]` Rust Crate Layout (`daoli-wasm/cgg/daoli-cgg/src/fiber_chart/`)

```text
daoli-wasm/cgg/daoli-cgg/src/
  lib.rs                   # Registers `pub mod fiber_chart;` and Op 15 dispatch
  fiber_chart/
    mod.rs                 # Op 15 JSON ABI (`execute_fiber_chart_op`), gate ordering, clause loop
    rat.rs                 # Explicit-sign `ExactRat { sign: Sign, num: u64, den: u64 }` (u128 checked gcd)
    lexicon_overlay.rs     # Static compact lexicon + SituationBinding + sequential `X者，Y也` VerbRegistry
    sppf.rs                # Chart arena, `QuotientSig`, `(min_cost, top2_backptrs)`, 256-state span cap
    emit_wire.rs           # Canonical `cgg-wall3-v1` `SemExpr` JSON builder & `AstHash` (FNV-1a 64-bit)
```

### 4.1 `Op 15` Gate & Evaluation Precedence

Matching `wire_v1.rs` (`Op 12/13`) and `unfolding_cert.rs` (`Op 14`), `Op 15` evaluates gates in strict precedence:
1. **Syntax & Span-State Check (`E-CGG-SYNTAX` / `E-CGG-LIMIT`):** Validate UTF-8 input (`MAX_SURFACE_BYTES = 65_536`), `ExactRat` overlays, and `MAX_STATES_PER_SPAN = 256` -> `UNDECIDED_BUDGET_OVERFLOW`.
2. **Firewall 2 & Reading Isolation (`REJECTED_FW2` / `REJECTED_READING_U`):** `[U]` mixing (`E-READ-IMPORT`), unconditioned `S1/S2 -> S3` smuggling, and anchored `S3`/`U` (`E-CGG-FW2-TAINT` / `E-CGG-FW2-SMUGGLE`) reject at the semantic/taint layer before kernel admission. Under the converged zero-lexical-ban multi-fiber principle (`spec/daoli_lexicon.json`, `spec/wen_atoms.json`, `daoli-elab`, `daoli-goal`), context-closed forms (`当且仅当`, `当此/当际`, `稳当`, `应当`, `甲欲X`, `知危而敢行`, `相应/应对`, `器宜其境`, `既欲V，宜A勿B`, `莫不/莫能`) resolve cleanly by fiber without lexical bans, while genuinely bare/ambiguous tokens route to `OPEN_LOCUS` / `UNDECIDED_UNMAPPED_YET` (`OPEN-LOCUS-MULTI-FIBER` / `缺` / `MetaFork`, or `E-ELAB-UNKNOWN-IDENT` when unbound in `daoli-elab`; historical `PRC10` lock receipts recorded `E-FW2-DUAL-BARE` prior to this convergence).
3. **Rule 2 Open Locus (`UNDECIDED_UNMAPPED_YET`):** If `has_open_locus == true`, emit `UNDECIDED_UNMAPPED_YET` with full `unmapped_glyphs` and still preserve `ambiguous_multi_parse` / `alternatives` when `parse_count >= 2`.
4. **Ambiguity Preservation (`AMBIGUOUS_MULTI_PARSE`):** If `parse_count >= 2` and `!has_open_locus`, emit `AMBIGUOUS_MULTI_PARSE` with `top2_backptrs` materialized into `alternatives[0..2]` (plus `ast = alternatives[0].ast`).
5. **Unique Closed Parse (`KERNEL_ADMISSIBLE`):** Emit unique `cgg-wall3-v1` `SemExpr` ready for `evaluator.py` or downstream `Op 12`/`Op 14` `"DCERT\x01"` checking (`kernel_verified` becomes `true` only after `daoli_kernel::verify_dcert_against_goal_bundle` succeeds, and `overall_certification` remains `"NEVER_CERTIFIED_BY_FINITE_LOGS"`).

---

## 5. Gate 1 Adversarial Matrix (`fiber_chart_157.json`)

[`fiber_chart_157.json`](../../daoli-wasm/cgg/tests/fiber_chart_157.json) exports **157 golden test vectors**: all **148** existing unit tests in `daoli/semantic_compiler/tests/` plus **9** Gate 1 adversarial Chinese cases targeting every guard above:

| Gate 1 ID | Input / Sub-cases | Primary Guards & Fates Exercised | Expected Fiber-Chart Behavior |
|---|---|---|---|
| `G001` | `下雨天留客天留我不留` | Guard 2 (`AMBIGUOUS_MULTI_PARSE`) + Guard 4 (`OPEN_LOCUS`) | `parse_count >= 2` preserving punctuation/clause parses in `top2_backptrs`; unmapped tokens (`雨`, `客`) keep `has_open_locus = true` (`UNDECIDED_UNMAPPED_YET`). |
| `G002` | `研究生命的起源` | Guard 2 (`AMBIGUOUS_MULTI_PARSE`) + Guard 4 (`OPEN_LOCUS`) | Preserves `研究 / 生命 / 的 / 起源` vs `研究生 / 命 / 的 / 起源` (`parse_count >= 2`), never crushed by greedy match. |
| `G003` | `南京市长江大桥` | Guard 2 (`AMBIGUOUS_MULTI_PARSE`) + Guard 4 (`OPEN_LOCUS`) | Preserves `南京市 / 长江大桥` vs `南京 / 市长 / 江大桥` (`parse_count >= 2`). |
| `G004` | `他喜欢看书和画画` | Guard 2 (`AMBIGUOUS_MULTI_PARSE`) + `K_3.Meet` + Guard 4 | Preserves `((他 喜欢 看书) 和 画画)` vs `(他 喜欢 (看书 和 画画))` (`parse_count >= 2`). |
| `G005` | `我把蛋糕分成两份，计算分数` | Guard 1 (Negative control) + `INTACT` | `分数` is a neutral `CARRIER` (`INTACT`); `projected_triggered == false`; NEVER falsely labeled `PROJECTED` or `界盲`. |
| `G006` | `系统只看分数，时间长了就会越来越盲` | Guard 1 (Positive trigger) + `PROJECTED` (`K_4.QuotPack`) | `只看` triggers `PROJECTED` (`K_4.QuotPack`) with `BlindnessObligation`; true `界盲` gated on an `UnfoldingState` fiber-collision witness. |
| `G007` | `抓栏杆不坠` vs `抓雏鸟伤其羽` | Law 1 (Neutral `VerbSchema`) + `INTACT` (`K_2`/`K_1`) | Both compile `KERNEL_ADMISSIBLE` via the exact same neutral `抓` (`AddEdge` + `RestrictTransitions`); opposite situational verdicts come from `UnfoldingState`. |
| `G008` | `张三借了李四的书` + `如是观之` + `系统只看鲲，必盲其外` | Guard 4 (`OPEN_LOCUS`) + Guard 5 (`SituationBinding` overlay) + Guard 1 (`只看` + `鲲`) | `张三`/`李四`/`书` resolve via dynamic `SituationBinding` overlay; `如` & `鲲` force `has_open_locus = true` -> `UNDECIDED_UNMAPPED_YET` (`kernel_verified = false`). |
| `G009` | `应当` + `不高兴` + `东西` + 60-char multi-clause stress test | `SEVERED` (`idiom_drift`) + Guard 3 (`<= 256` span cap) + Guard 5 (sequential `X者，Y也` `VerbRegistry` + `ExactRat`) | `应当` (`DANG_SAFE_WORDS` `S3`), `不高兴` (`NOT(高兴)`), `东西` (`idiom_drift` atomic `Term.Const`), plus 60-char sequential `遮者，使彼以为开而实闭也。…` exercising `VerbRegistry` overlay, `ExactRat`, and span state cap (`<= 256` vs `> 256 -> UNDECIDED_BUDGET_OVERFLOW`). |
