# Bonfire Semantic Remediation Ledger & Ratchet Gate (2026-12-08)

[Review Packet](README.md) · [Bonfire External Review (2026-12-06)](BONFIRE-REVIEW-2026-12-06.md) · [Human Review Kit](HUMAN-REVIEW-KIT-2026-12.md) · [DAG JSON](../results/data/daoli-glyph-dag.json) · [Ratchet Test](../../../tools/research/tests/test_daoli_glyph_semantics.py)

> **Status:** `PARTIALLY_REMEDIATED_IN_V3_1_0` + `RATCHET_ACTIVE` (`2026-12-08`); **`206 / 239` derived glyphs remain *name_checked_only* awaiting Lean-signature semantic sign-off**, and **`0` external human reviews** have signed off the semantic table (see [`HUMAN-REVIEW-KIT-2026-12.md`](HUMAN-REVIEW-KIT-2026-12.md)).

This note operationalizes [`BONFIRE-REVIEW-2026-12-06.md`](BONFIRE-REVIEW-2026-12-06.md) against the live [`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) (*schema_version*: v3.1.0) and live Lean 4 sources, backed by the `-B -O`-safe ratchet test [`test_daoli_glyph_semantics.py`](../../../tools/research/tests/test_daoli_glyph_semantics.py).

---

## 1. Semantic Drift Audit (`续/显/解/存/环/锥/异/亡/入/间` + `动/立/及`)

In v3.1.0, the `10` primary §1.2/§1.3 drift glyphs and `3` §1.2 companions (`动/立/及`) were updated in `daoli-glyph-dag.json` and cross-checked directly against live Lean declarations in [`test_daoli_glyph_semantics.py`](../../../tools/research/tests/test_daoli_glyph_semantics.py):

| Glyph | Bonfire v3.0.0 Drift | Live v3.1.0 *def_expr* / `gloss` & Status | Live Lean Anchor Verified | Remediation Status |
|---|---|---|---|---|
| **续** | `从一步之态由际仍有后步` (dropped class `E`, described `«有后»`) | `两态由际而合且同于界` (*verified_against_lean*) | [`Grammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L139) (`def «续» := «合» R E`) | **Fixed & ratcheted** |
| **显** | `态与序于界上可分而各名` anchored to `ContextEq` | `两态于闭界一有而一无则必分而不同` (*verified_against_lean*) | [`Modal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L150) (`widening_pair_breaks_agree`) | **Fixed & ratcheted** *(also aliased to `共显` in domain_hijack_registry)* |
| **解** | `由界读而分其所同之态` (inverted fiber exactness) | `依读有某同读之态在界唯同读皆同界乃无失` (*verified_against_lean*) | [`Modal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L254-L260) (`fiberDecode`, `fiberDecode_exact_iff`) | **Fixed & ratcheted** |
| **存** | `态虽迭步而仍不入亡` (one-sided `«不穷»`) | `一态既有由续至之者亦由续至某态` (*verified_against_lean*) | [`Grammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L157) (`«住» := «有前» ∧ «有后»`) | **Fixed & ratcheted** |
| **环** | `从一态由二以上步际而再至自态` (excluded 1-step self-loop) | `从一态由及而再至自态` (*verified_against_lean*) | [`Grammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L234) (`«无环»`) + [`FiniteCounting.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/FiniteCounting.lean#L241) (`Reach.one`) | **Fixed & ratcheted** |
| **锥** | `于正基上合多态而闭且唯一可分之界` (`唯一可分` unsupported) | `正基上凡正皆闭之态界唯限在一以下乃与可分态同` (*verified_against_lean*) | [`QuantumCone.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/QuantumCone.lean#L327) (`quantum_classical_equiv_iff_subsingleton`, `Subsingleton n`) | **Fixed & ratcheted** |
| **异** | `非同` (dropped `«续»` + finer `F`) | `两态于一界相续而于他界非同` (*verified_against_lean*) | [`Grammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L160) (`«异» R E F x y := «续» R E x y ∧ ¬ F x y`) | **Fixed & ratcheted** |
| **亡** | `态入际后再无后步可至` (dropped class `E`) | `于一态无某态由续自其而至` (*verified_against_lean*) | [`Grammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L154) (`«亡» R E x := ¬ «有后» R E x`) | **Fixed & ratcheted** |
| **入** | `落入、属于或步入某区域（∈ / enter）` | `有不返之入（drawn in）…非静态集合属于 ∈` (*verified_against_lean*) | [`GrammarLaws.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GrammarLaws.lean#L1493) (`«入»`) | **Fixed & ratcheted** |
| **间** | Conflated `Optimum.Room` (余地) with headroom (`裕/余`) | Liberated to *lexical_substrate* (`之间 / between`); `Optimum.Room` -> `余地`, headroom -> `裕/余` | [`Optimum/Base.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Optimum/Base.lean#L560) (`Room`) | **Fixed & ratcheted** (`0` headroom glyphs `压/借/裕/余/探/托` contain `间`) |
| **动** | `态入际而异于先态` on `«有后»` | `一态有某态自此由续而至` (*verified_against_lean*) | [`Grammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L148) (`«有后»`) | **Fixed & ratcheted** |
| **立** | Shared `tierB_li` with `实` + `且为此一态可名` | `有某态在界` (*verified_against_lean*); `实` liberated | [`ThreeTierBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-basis/StructuralBasis/ThreeTierBoundary.lean#L90) (`tierB_li P := ∃ x, P x`) | **Fixed & ratcheted** |
| **及** | `一步至二以上步` (`derived` dropped 1-step) | `从一态由一或二以上步际而至其态` (*verified_against_lean*) | [`Grammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L80) (`«及» := Reach R`) | **Fixed & ratcheted** |

---

## 2. Common-Word Hijacking (`间/中/实/随/共/未/先/后`) & Residual Uses

In v3.1.0, all `8` common words (`间`, `中`, `实`, `随`, `共`, `未`, `先`, `后`) were removed from `roots`/`derived`, placed into *lexical_substrate*, and catalogued under *domain_hijack_registry.substrate_liberations* with compound aliases (`裕间 / 余地`, `中界`, `有限实`, `随流`, `共衡`, `未验`, `先记`, `后步`). Because they now sit in *lexical_substrate*, [`daoli_glyph_dag.py`](../../../tools/research/daoli_glyph_dag.py) no longer builds formal DAG dependency edges on them.

However, **bare occurrences of these `8` characters persist inside downstream *def_expr* strings**, and two `derived` entries still use a liberated common word in its narrow technical sense instead of its designated compound alias:

| Liberated Char | Canonical Alias | `derived` Uses (Ratchet Max) | *classical_wisdom_map* Uses (Ratchet Max) | Residual Un-aliased Hijack / Audit Note |
|---|---|---:|---:|---|
| **间** | `裕间` / `余地` | `8` (`窗/效/差/纵/滞/隙/叠/媒`) | `5` (`辨/平/睦/中/妙`) | Clean: all `13` remaining uses mean "between/interval"; `0` uses in `压/借/裕/余/探/托`. |
| **中** | `中界` | `7` (`复/折/决/功/和/点/媒`) | `15` | Ordinary "in/among" in downstream *def_expr*s; no new uses permitted. |
| **实** | `有限实` | `6` (`盲/廉/情/敌/延/点`) | `24` | Ordinary "actual/real"; existential witness moved to `立`. |
| **随** | `随流` | `10` | `20` | **Open residual:** `鞅` still writes `全正且由随而不增之率流` (bare `随` instead of `随流`). |
| **共** | `共衡` | `14` | `17` | **Open residual:** `孤` still writes `非共之二态不可为同渠并传而各保自态` (bare `共` instead of `共衡`). |
| **未** | `未验` | `6` (`预/持/接/溃/新/惑`) | `12` | Adverbial "not yet" in downstream *def_expr*s. |
| **先** | `先记` | `42` | `43` | High-frequency ordinary temporal/logical "prior"; compound alias `先记` not yet rolled through all `42` entries. |
| **后** | `后步` | `20` | `6` | Ordinary "after / subsequent"; `窗` uses `后步`. |

[`test_daoli_glyph_semantics.py`](../../../tools/research/tests/test_daoli_glyph_semantics.py) ratchets the exact per-character baseline sets (`<=` subset check), rejecting any **new** uncatalogued `derived` or *classical_wisdom_map* usage of `间/中/实/随/共/未/先/后` while permitting cleanups that shrink those sets.

---

## 3. Remaining Open Bonfire Gaps (Honest Inventory & Ratchet Bounds)

1. **Unverified `derived` majority (name_checked_only = `206 / 239`, `86.2%`):** Only `29` roots + `31` derived (`60 / 269`) carry *verified_against_lean* (`3` carry *normative_zero_anchor*). Check 1–24 in `daoli_glyph_dag.py` still only confirm declaration-name existence and syntactic well-formedness for the remaining `206` derived glyphs. Ratchet bound: `<= 206`.
2. **Grammar symbols absent from formal `roots`/`derived` (`类`, `一`, Grammar `«生»`/`«生生»`):** [`Grammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L90) defines `«类»`, `«一»`, `«生»`, and `«生生»`, yet `类` and `一` remain absent from `roots`/`derived` (`类` appears only in *syntactic_fibers* / *legacy_grammar_bridge*, `一` only in *finite_numerals* / *legacy_grammar_bridge*), and `生` in `roots` is strictly the *normative_zero_anchor* (`THEWAY.md`).
3. **`核` homonym unresolved at single-glyph level:** `derived['核']` is anchored to [`Modal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L456) (`Gfp`, a region `α → Prop`), while [`Grammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L388) `«核»` is a relation (`α → α → Prop`). Both exist in Lean and the homonym note is preserved and ratcheted.
4. **`b0_irreducible` vs `roots` split (§1.6):** *three_tier_boundary_law.tier_b_universal_process.b0_irreducible* (`化反成坏体用立`) has `0/7` characters in `roots` (`化/成/坏/立` in `derived`; `反/体/用` in *lexical_substrate*).
5. **Formal / *classical_wisdom_map* homograph overlap (`19` chars) & single-use `derived` glyphs (`114 / 239`):** `2` roots (`正`, `义`) + `17` derived (`宽/容/私/信/权/和/常/化/成/定/进/虚/取/舍/观/变/断`) also appear in *classical_wisdom_map*, and `114 / 239` derived glyphs appear in no other derived *def_expr*. Both are ratcheted (`<= 19` overlap, `<= 114` single-use) against uncatalogued growth.
6. **Check 1–24 WASM environment note:** Full `daoli_glyph_dag.py --verify` invokes *daoli_core_wasm* in Check 20; in worktrees without a built WASM binary (`daoli-wasm/target/...`), [`test_daoli_glyph_semantics.py`](../../../tools/research/tests/test_daoli_glyph_semantics.py) runs standalone in pure stdlib Python (`< 0.1s`) as part of `make research-test`.
