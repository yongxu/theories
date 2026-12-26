Repo root. Read-only: do not edit, build, or run lake/tests. Answer in Chinese.

Three Opus readers classified Rank 1–3 theorems of `formal/Dao` (Analysis/Learning/Alignment) by how their proofs connect to Rank 0 `Dao.Core`. The class definitions are in <work>/brief.md (section "Classes"). Read it first.

Your job: an independent check of the 40 rows they marked 辨认 (instance), 提升 (quantitative lift) or 差一步 (one seam away), in <work>/to-check.json (name, file, line–end, class, core, why, seam). For each row read the statement and the proof in the file and decide:
- for 辨认/提升: `agree`, or `down:<class>` (to 副本/拼接/差一步/名义/独立) — be strict: the Core object must be built from the concrete object itself (not given as the answer), and the Core theorem must do real work toward the headline conclusion, not just a side conjunct; a 提升 must have non-trivial ε>0 content AND provably recover the Core statement at ε=0.
- for 差一步: `agree` if the named seam is real and is one identifiable piece, else `down:<class>` or `seam-wrong`.
Also flag any row you would raise (e.g. 差一步 that is already 辨认).

Write JSON Lines to <work>/astra-verdicts.jsonl: `{"name":..., "verdict":"agree|down:<class>|up:<class>|seam-wrong", "why":"<one Chinese sentence, concrete>"}` one per row, in input order. Then reply with ≤200 words: counts, every disagreement by name, and any pattern.
