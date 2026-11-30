I wrote one record draft and one home draft for lane `lin`, both in the lane folder. Neither has been checked by `research.py lint`; I checked the field lengths with a short script instead.

**Record id:** `a-linear-controller-generating-the-signal-carries-the-observed-exosystem-modes`, status "open", one record for this Mathlib-side file.

**Files written**
- `tmp/mp-round3-2026-11-30/lanes/lin/record-draft.json`
  - The statement is 278 characters, the seven laws are each at most 312, and `validation_scope` is 488.
  - The reference points at the landing path `…/lean/internal-model/LinearInternalModel.lean` with the current sha256 `fbe88a07…653c`. It names all 34 declarations in the file (27 theorems and 7 definitions), and every declaration in the laws and walls is among them.
  - `does_not_show` has seven items:
    - Francis and Wonham's principle, kind correspondence.
    - Three walls (`observation_wall`, `unobserved_mode_wall`, `noninjective_input_tracking_without_generation`).
    - The converse for finite-dimensional controllers, kind converse: the shift witness on `ℕ → U` is infinite-dimensional.
    - That zero error, the tracked course and the existence of Π are only premises.
    - The infinite-dimensional minimal-polynomial remark is argued in a docstring, not stated in Lean.
  - The correspondence calls the result the algebraic core of the necessity half under exact regulation on one course. It says plainly that it is not Francis and Wonham's theorem: structural stability, a stable loop, plant perturbation and the per-channel copies are not reproduced.
  - `history` ends with "draft; status set to recorded-checked with the periphery receipt at landing".
- `tmp/mp-round3-2026-11-30/lanes/lin/HOME-draft.txt`
- No `crosswalk-edits.json`.

**Where the paragraph goes:** in `03-KNOWING.md`, section 12 (#the-reading-loop). It goes directly after row MP2's paragraph `#r-a-held-regulator-runs-by-itself-and-the-world-is-read-off-it` and its "**Reading** [new]." paragraph, and before `<a id="r-common-responses-across-question-languages">`. It is a Theorem paragraph plus a Reading paragraph. The draft also gives one optional line edit to MP2's Reading paragraph. The sentence "The linear, structurally stable statement… not proved; holding is assumed, not achieved by feedback." gains a pointer to the linear form below it.

**Crosswalk:** I touched no entry. `correspondences.json` has no entry for the internal model principle, and `cx-syscyb-good-regulator` is still true as written.

**Unsure of**
1. **The compiled bytes are older than the bytes I hashed.** `build.log` and the olean are from 17:22. The file changed at 17:24, and the implementer reports that only the two docstrings were reworded, with the file to be recompiled at assembly. `validation_scope` says this. The sha256 is of the current bytes, so it must be re-pinned if the landing removes the lane wording "row MP2" from the module header.
2. **No dependencies.** The file imports only Mathlib and calls no record's law, so `dependencies` is `[]`. MP2's `a-held-regulator-runs-by-itself-and-the-world-is-read-off-it` appears under `related`. I found that id in MP2's lane draft but not as an installed record in the worktree. The prompt says MP2's seven ids are on main first, and I took that on trust.
3. **Family `F01`** is copied from the imp neighbour. Its listed meaning is "process core", which may not be the best family for a linear-algebra file.
4. **Correspondence locators.** Francis and Wonham 1975 (Applied Mathematics and Optimization 2), 1976 (Automatica 12(5)) and Francis 1977 (SIAM Journal on Control and Optimization 15(3)) are from memory and marked unverified.
5. **MP2's imp record has a now-stale `next_delta`.** It says "give a linear form with robustness on the Mathlib side". This lane gives the linear form without robustness, so that field may want updating at landing. I did not edit it.
