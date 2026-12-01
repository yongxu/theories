I drafted one record and its home paragraph for lane perron2. Row MP2's 08-METHOD paragraph now needs one line edit (C1 below), and the §8 Loops cell needs two (C2, C3). I ran no Lean and changed no file outside the lane folder.

**Record id:** `every-kind-breeding-into-every-kind-in-k-steps-settles-at-every-step`. It is Mathlib side, status `open`, family F01. Its statement is 294 characters and `validation_scope` is 523.
- **Laws:**
  1. `range_preserved` and `spread_nonincreasing`.
  2. `primitive_left_eigen`.
  3. `primitive_settles` and `exists_primitive_settling`.
  4. `primitive_generalized`.
- **does_not_show:** the three walls as witnesses, the bound not being the second eigenvalue's modulus, simplicity as a root of the characteristic polynomial, the irreducible case where no power is positive, and the correspondence item.
- **References:** at the landing path. `PerronPrimitive.lean` is bound at `1e0c7bdc…502be2`, the file as it now stands. `PerronGap.lean` (`0c758739…`) and `Perron.lean` (`89f802df…`) are bound at the worktree's bytes, with the declarations the proofs call.
- **Dependencies:** `every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root` (one of row MP2's seven ids, so it lands on main first) and `rate-of-a-nonnegative-web-read-off-positive-profiles` (already in the worktree's records).

**Where the paragraph goes:** `theories/becoming/chapters/08-METHOD.md`, §4 "Premise card", under "What the commitments cost". It goes directly after row MP2's paragraph `#r-every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root` and before `<a id="what-a-summary-keeps"></a>`.

**Line edits:** each old string was checked to occur exactly once in the worktree's 08-METHOD.md.
- **C1:** row MP2's paragraph, the sentence ending "…or the settling of a primitive web through its positive power." It now points to the new paragraph for primitive settling and its line of generalized eigenvectors.
- **C2:** the §8 Loops cell, which lists what the account does not state. "and a primitive web, not only a positive one, settles into its proportions" is dropped from that list.
- **C3:** the same cell gains a clause on settling at every step, with a link to the new anchor.
- **C4 (optional):** a `related` entry for the owner of row MP2's record.

**Crosswalk:** no entries touched, and I wrote no `crosswalk-edits.json`. `cx-asc-compounding-channels` targets[5] quotes strings that C2 and C3 keep word for word, and it says nothing about settling.

**Where I was unsure:**
- **Bytes not rebuilt.** The build in `build.log` (17:20) was of the bytes before the module-note sentence was reworded (file saved 17:22). The record binds the current bytes and says so in `validation_scope`. I compared the change only against my earlier read of the file, not byte for byte. The batch's periphery run will be the first build of these bytes.
- **`ρ > 0` for a given `v`.** No theorem exports it; it is derived only inside `primitive_settles`. Only `exists_primitive_settling` gives `ρ > 0`, and only for the eigenvector it supplies. The hypotheses and the paragraph are worded to match.
- **Record id.** It is long. "In k steps" stands for "`M ^ k` is positive", meaning every kind breeds into every kind in exactly `k` generations.
- **Placeholder time.** `reviewed_at_utc` is set to `2026-11-30T18:00:00+00:00`.
- **Unverified locators.** The correspondence citations (Perron 1907, Frobenius 1912, Doeblin, Dobrushin 1956, Seneta 1981) are from my knowledge and marked unverified.
- **C2 and C3 ordering.** They rewrite a cell that row MP2's edit B2 already changed. They assume B2 is in, as it is on the worktree.

Files are in tmp/mp-round3-2026-11-30/lanes/perron2:
- record-draft.json
- HOME-draft.txt
- reader/make_record.py
- reader/make_home.py
