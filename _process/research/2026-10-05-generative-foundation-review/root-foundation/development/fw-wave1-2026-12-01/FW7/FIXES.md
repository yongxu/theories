All the requested fixes for FW7 are applied, and the module builds clean on the last build: `unclean` is `[]`, `with_axioms` is `{}`, 114 theorems. That took 8 Lean runs. I changed only `/Users/ren/theories/tmp/frontier-wave1-1201/FW7/Becoming/PooledDraws.lean` (now 1440 lines, was 1256). No git commands, records or board edits.

## Findings and what I did

- **§2.1, the `typical_order` case claim: fixed in Lean.**
  - New theorem `typical_order_positive`. With `u, d, v, z > 0` and `G p q u d < G p q v z`, it proves `RuinAndTime.typical_order`'s exact conclusion from `typical_order_parts`. It uses the alphabet `bits`, the classes "win" and "loss", and `pushforward` to read the courses back.
  - New helpers: `drawWeight_bits`, `bit_parts`, `bit_parts_pos`.
  - The `typical_order_parts` docstring and the module docstring now cite it, so "extends" is literally true for positive factors.
- **§2.2, the `mass_meetsEach` wording: fixed in prose**, in the module docstring and the `ruin_deferred` docstring, in the reader's corrected wording.
- **§3, `ruin_wall`: fixed in Lean, name kept.**
  - It is now `ruin_wall (p u m) (up : 0 < u)`.
  - It proves that at `q = 0`, for any number of bearers and every horizon `T`, the survival weight equals the whole weight (from `ruin_deferred`).
  - It also proves that `ruin_in_time`'s conclusion fails there, already at `r = 1`.
- **§3, walls proved only at instances: fixed in Lean, each for all other values.**
  - `equal_blocks_same`: equal blocks at `u = d`, for any weights and number of bearers.
  - `equal_blocks_one_sided`: equal blocks when `p = 0` or `q = 0`, for any factors and number of bearers.
  - `equal_blocks_one`: equal blocks with one bearer (taken as well, since it was cheap).
  - Helpers: `block_congr_pow`, `lone_same`, `succ_not_zero`, `lone_uniform`, `loss_or_null`, `win_or_null`, `length_pos`.
  - `raised_walls` is unchanged in content. Its docstring now says the cases are instances and names the general theorems. `d = 0` stays an instance.
- **§3, the unlike-bearer wall: fixed in prose**, in the reader's wording, adding that `pooled` models only exchangeable bearers. Changed in the module docstring and the `raised_walls` docstring.
- **§4.1, "n times the lone block": fixed in Lean and prose.**
  - New theorem `lone_block (p q u d m)`. It proves that the block of `(m+1)·lone` is `(m+1)^((p+q)^(m+1)) · u^(p·(p+q)^m) · d^(q·(p+q)^m)`, and that the lone block is `G p q u d ^ ((p+q)^m)`.
  - `block_raised` now uses it in place of its internal `have`.
  - The module (iii) and the `block_raised` docstring now say "`n^N` times the lone block … which is `G(u,d)^((p+q)^(n−1))`".
- **Notes I also took, prose only:**
  - §4.2: the `block_raised` docstring marks the real-valued typical-factor sentence as a reading.
  - §4.4: the `pooled_grows_witness` docstring marks the join with `lone_ruined` as a reading, because the two live on different course spaces.
- **Skipped:**
  - The §6 Situations rule-4 refactor (large), as you said.
  - The §6 "two pooled bearers" negative witness: the reader did not mark it cheap, and it is outside the list you gave.
  - §2.3 and §4.3 are wording in the board row, which the brief does not let me edit; they are listed below for the coordinator.

No existing theorem was renamed. The 15 new theorems are the ones named above.

## Record sentences the fixes make wrong

- **`REPORT.md` l. 3:** "1249 lines, 99 theorems" is now 1440 lines and 114 theorems.
- **`REPORT.md` l. 74:** "`mass_all` (the constant case of `ConditionalWeights.mass_meetsEach`)" should use the corrected wording from §2.2.
- **`REPORT.md` l. 79 and l. 96:** "It is not literally a case relation" and "`typical_order` is not literally a case of it" are now false for positive factors. `typical_order_positive` derives it. The zero-factor cases are still not covered.
- **`REPORT.md` l. 82 and l. 86:**
  - "`raised_walls`, by `decide`" stays true, but the general walls are now `equal_blocks_same`, `equal_blocks_one_sided` and `equal_blocks_one`.
  - "`ruin_wall`, by `decide`: at `q = 0` the pooled group survives every course" is now wrong. `ruin_wall` is a general theorem, not `decide`: survival weight equals the whole weight at every `T`, and `ruin_in_time`'s conclusion fails.
- **Board row FW7:**
  - "with u ≠ d positive the pooled geometric block exceeds the lone one" needs the §4.3 correction: n ≥ 2, p, q > 0, and the comparison is against the block of n times the lone factor.
  - "joins … with `ConditionalWeights.mass_meetsEach`" needs the §2.3 correction. The join list can now add `typical_order` as proved for positive factors.