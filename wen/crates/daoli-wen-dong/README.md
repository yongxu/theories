# daoli-wen-dong — 懂 · 辨认 · 说

**Status: prototype. Untrusted analysis; every non-未 answer is re-checked by the law.**

One object, `境 Γ ⊢ 路 p : 结论 C`, read three ways over the native stack (`daoli-wen-ti` 体,
`daoli-wen-li` 理). The law decides 证. This crate reads the other two readings off terms the
law has already checked:

| module | reading | gives |
|---|---|---|
| `telescope` | 境 ⊢ 结论 | an item's ordered, typed, dependent entries and its conclusion |
| `usage` | 重建境 | which entries a proof cites and where (sites, frames); which laws it applies, at which assignment |
| `shift` | 移境 | an entry dropped: the law without it (定), or typed holes and a checked residual law (未) |
| `recognize` | 辨认 | a law's 境 found in a context: the checked instance (定) or the checked residual law (未) |
| `speak` | 说 | every law recognised in a context, with what each still needs; frontiers under a caller's preorder, never a winner |

Every answer is a `Verdict`. 定, 缺 and 悖 carry a `Witness`, a sealed unit that
`Witness::recheck` puts before the store's gates and `WenLiLaw` inside a scoped rehearsal, so
the corpus is never changed. 未 carries obligations, and the residual law as a witness of its own
when it can be built. An empty search result is silence, never a negative. Nothing is stored:
every analysis works in a transient `Pool`. `no_std`, no `unsafe`, no floats; every walk is
bounded by `MAX_DEPTH` and charges `Fuel`.

## Tests

From the repository root:

```sh
CARGO_BUILD_JOBS=2 RUSTFLAGS='-D warnings' cargo test --manifest-path wen/Cargo.toml -p daoli-wen-dong
```

Add `-- --nocapture` to see the site tables, holes, candidates and frontiers the tests print.
The tests load the whole native corpus (`wen/wen-native/*.wenz`) into one store. The corpus-wide
counts they pin are in `tests/common/mod.rs` (`corpus`). Adding laws to `wen/wen-native` changes
those counts and `tests/data/uncited_entries.txt`: re-read the printed tables before you
re-freeze them.

## More

- `DESIGN.md`: the algorithms, what is built and what is a stub, the pinned results, the
  findings so far, and the next step.
- `docs/design/wen-unification/ONE-WEN.zh.md`: the source design.
