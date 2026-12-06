# Ren: Continue Render & Train Speedup (`BO5`)

6 December 2026, ~15:55 WIB. Ren's words in Antigravity Desktop chat in the local repository (conversation `ce7ec221-0403-4527-8181-3df5aa37b7ac`), preserved verbatim; AI context separated.

## Verbatim message from Ren

### Message 1 (`2026-12-06T15:55:23+07:00`)

> 好，继续吧。完成后 merge 一下。

## AI reading (not Ren's words)

- Establishes Board Row `BO5` (`_process/board/rows/BO5.md`) in isolated CoW worktree `.claude/worktrees/bo5-render-speed` (`antigravity/bo5-render-speed-20261206`, strictly `EXACT_LEAN=0` and local per Rule 7):
  1. **Bitmask solver & single-pass title layout in `tools/research/lineage.py`**: deduplicate `title_rows()` inside `svg()` and replace the 63M-call `clash()` generator loop with precomputed integer bitmask conflict tables (`~16.7s -> <0.3s`, byte-identical).
  2. **Spatial grid & AABB pruning in `tools/research/spine.py`**: squared-distance `clear_of_circle`, spatial grid + early-exit pruning in `place_box`, and curve AABB bounds in `nearest_is` (`~14.3s -> <0.5s`, byte-identical).
  3. **SHA-256 AST parse cache & symlink-guarded string `local_link` fast path in `tools/research/lean_catalogue.py`**: content-addressed cache under `<git-common-dir>/lean-catalogue-parse-cache-v1.json` and pure-string link normalization when no symlink component is present (`~21.9s -> ~1.5s`, byte-identical).
  4. **Regex `_split` & cached `_references` in `tools/research/completion.py`**: replace char-by-char `_split` with compiled token regex and cache `_references(decls)` across `reaches()` calls (`~6.2s -> <1.0s`, byte-identical).
  5. **Gate `test_wen2_full_map` mapping & `merge_train.py` CLI polish**: map `test_wen2_full_map` in `tools/research/gate.py`, surface board `waiting` cards in `merge_train.py status`, and support repeatable `--close-row` in `merge_train.py run`.
