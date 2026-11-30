# MP6 tree lane · Stage 2

For all natural link weights `p, q` and depths `n`, the tree’s first-moment bound now follows from the bounded-degree web theorem at in-degree two. On every course, first arrival of the root at distance `n` equals reach from the leaves by step `n`. At depth zero the root is a start. At positive depth it is unreached at the preceding step.

## Declarations

| Declaration | Statement and proof calls |
|---|---|
| `Becoming.TreeWeb.exactly_root` | For every `n, w`, `WebSubcritical.exactly (treeUps n) w (leaves n) n (root n) = reach n w n (root n)`. The zero case is definitional. The successor case uses `TreeWeb.root_before`, `Nat.lt_succ_self` and `Bool.and_true`. |
| `Becoming.TreeThreshold.share_le_first_moment` | For all `p, q, n`, `reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n`. Its proof calls `WebSubcritical.target_bound` at `N = len n` and `Δ = 2`. It supplies `TreeWeb.treeUps_degree` and `TreeWeb.treeUps_oneLink`, and transports the masses using `TreeWeb.reached_web`, `TreeWeb.whole_closed`, `WebSubcritical.event_mass_congr` and `TreeWeb.exactly_root`. |

The bound retains its qualified name and its original two statement lines byte for byte. Its elaborating module is now `Becoming.TreeWeb`. The existing call in `TreeSubcritical.subcritical_rate` builds through the new import.

## Last guarded build

**Clean.** The single focused run of all four modules exited 0 with `unclean: []` and empty stderr. The copied web source is byte-identical to the web lane’s file. [Build receipt](build.json)

| Overlay file | Theorems | Declarations | `with_axioms` | SHA-256 |
|---|---:|---:|---|---|
| [WebSubcritical.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/WebSubcritical.lean) | 43 | 57 | `{}` | `0df3a5a4414592692dc80b52cdeeb3a211fb332969cacb2297668af583fc7507` |
| [TreeThreshold.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeThreshold.lean) | 74 | 92 | `{}` | `d6067db0531d49413bd65d94c4c8a81c6e6b3c27f1640da15a4b31699569d7ed` |
| [TreeWeb.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeWeb.lean) | 37 | 59 | `{}` | `69985757b75c6e854ca9a10d201653f2767102fa89932360f3e6d255c5e1d536` |
| [TreeSubcritical.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeSubcritical.lean) | 7 | 7 | `{}` | `f16afcd88e9bfee5d66327d211c8003f7203a1406ea0efb3437e0c4a3df91958` |

## Statement diffs and callers

- **TreeThreshold.** The supplied statement lister shows 96 declarations in stock and 92 in the overlay. The only removals are `lines_pos`, `entry_le`, `reached_le_moment`, and the moved `share_le_first_moment`. Every surviving statement matches in order. [Statement diff](treethreshold-statements.diff)
- **TreeSubcritical.** The statement diff is empty, with seven declarations in both listings. A separate byte comparison confirmed that replacing its import is the only file change. [Statement diff](treesubcritical-statements.diff)
- **Caller search.** From the worktree, `rg -n -w 'lines_pos|entry_le|reached_le_moment' --glob '*.lean' experiments/integrated-correction/general-framework/generative-basis/lean` covered the core and Mathlib-side packages. In stock `TreeThreshold.lean`, `lines_pos` calls itself at lines 408 and 412. Its only other caller is `entry_le` at 420. The only caller of that helper is `reached_le_moment` at 428, whose only caller is the old bound at 499. The remaining code matches are a separate `Becoming.entry_le` in `Weighted.lean` at 547 and its uses at 563 and 581. A worktree-wide Lean source search found no further callers.

## Retained equality and review

`TreeThreshold.moment_closed` and its proof through `moment_succ` remain intact. No other proof now calls that equality. The optional derivation through `WebSubcritical.kept_chains_moment` would require identifying `lines t` with the count of kept chains on `code t`; this stage does not prove that identity. The optional lower-bound corollary in `TreeWeb` was omitted because importing its source, `TreeSubcritical`, would create an import cycle.

The overlay is prepared for independent review. The owner’s separate-commit and review conditions apply to installation. At installation, the receipt for the moved theorem must bind `Becoming.TreeWeb`, and the two landed tree records must be re-pinned against the new receipt. [Owner’s conditions](OWNER-YES.md)
