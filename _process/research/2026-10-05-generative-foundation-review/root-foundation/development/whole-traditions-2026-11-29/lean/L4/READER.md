# L4 reader: `Becoming.NamesLostInATotal`

*29 November 2026. Independent reader (Claude Opus); read only, no Lean run; AI-written. Lines are of `lean/all/Becoming/NamesLostInATotal.lean` (same as the L4 copy).*

**Verdict: sign with fixes.** The ledger law is correct and faithful to the reading. The join as built is decorative; fixes 1–2 are needed to meet the lane's join test.

## 1. The law
- `cleared_eq_retained_add_repeats` (:114) is the card's law: cleared = retained + Σ over `names` of `w x * (periodCount x ps - 1)`. It is a real computation through `cleared_charges` (:53) and `retained_charges` (:68), not a definition. No premise makes it vacuous.
- `strict_excess_iff_recurrence` (:136) has a hidden strengthening. Its premise `∀ x, 0 < w x` covers all of `α`, yet the forward direction (:142–147) never uses it. **Fix 3:** state the premise-free iff, `… ↔ ∃ x ∈ names ps, 1 < periodCount x ps ∧ 0 < w x`.
- The docstring of `names` (:33) says "listed once each". That comes from Init's `eraseDups` and is not proved here, which is harmless. Say so.

## 2. The join
- `Becoming.total_map` (Flow.lean:169) is called only in `total_cannot_decide_receipt` (:170–171), and no theorem uses that lemma. Inside it, `total [a] w = total [b] w` unfolds to `w a + 0 = w b + 0`, which `congrArg (· + 0) same` gives directly. So the join is decorative twice: the lemma is unused, and `total_map` is a utility (76 core uses), not a law of what a total keeps.
- The core law exists and `import Becoming.Flow` already brings it into scope: `Becoming.Kernel.Modal.exactSummary_iff_fibers` (Kernel/Modal.lean:196) and `agree_refutes_closed_cert` (:125). With `q r := base + total r w` and `live _ r := a ∈ r`, the L4 lemma is `¬ ExactSummary` at the fibre `[a]`, `[b]`. `RelationsAcrossScales.no_total_only_protection` (RelationsAcrossScales.lean:176) has the same shape. Under board rule 9, the lemma lands beside the kernel law.
  - **Fix 1:** derive the lemma from `exactSummary_iff_fibers` (a few lines, not built). It then becomes a case of a kernel anchor.
  - Folding the periphery law onto the kernel is for its owners.
- The main law never reaches the step where a total stops telling its parts. Clearing is the stipulated flag `retain = false` (:46), so the title's claim is not a theorem. **Fix 2:** prove the link.
  - Premises: `a ≠ b`, `w a = w b`, `0 < w a`.
  - Claim: no ledger like `run`, whose test after a boundary is a function of the carried standing, equals `standing true base w` on both `[[a],[a]]` and `[[b],[a]]`.
  - Why: the carried totals agree after the first period, but the retained results differ by `w a`.

  The proof would use Fix 1. Without it, the telling should say the clearing is assumed.

## 3. The cases
- `threeMergers` (:183) follows the reading (reads/chinese-beyond.md:78–80):
  - the Song charges again after Yang Yan (V3Q02.txt:115);
  - 雜役 return after the Single Whip (:116);
  - Ni Yuanlu's merger is followed by an empty period, at the reading's qualified level.

  I checked 7 against 5 by hand.
- **Fix 4:** `.household` (:177) stands for 丁身 = 庸、調. Rename it, for example `personAndHousehold`.
- **Fix 5:** `within_period_repeat_adds_no_excess` (:193) is labelled a "Control for Huang's 「重出之賦」 (V3Q02.txt:115)". It models no passage and lacks the recurrence that 重出 names. Drop that citation and the phrase "varies the requests at those boundaries" (:14).

## 4. The walls
- `zero_rate_recurrence` (:201) drops exactly positivity and meets every other premise. Correct.
- The card's wall (lanes/L4.md:15) is `retaining_eq_single_period` (:153). It is a correct corollary, not a counterexample.

## 5. Telling outside the module
- **Fix 6:** SYNTHESIS.md:90 and lanes/L4.md:3 name 王安石. The passage names Yang Yan's 兩稅, the 一條鞭法 and Ni Yuanlu's 合三餉 (V3Q02.txt:115–116), as L4/NOTE.md:13 already notes. Correct SYNTHESIS.md:90 before landing.
- L4/NOTE.md:10 names `total_map` as the join. After fixes 1–2 it should name the kernel law.

## 6. Names
The theorem names fit what they prove. The module name claims more than the Lean shows until fix 2.

## Second read (30 November 2026)

*Same reader; read only, no Lean run. Lines are of the revised module.*

**Verdict: sign with fixes (telling only).** The Lean is correct as stated, and each of fixes 1–5 is met. Two small fixes remain outside the module.

**The fixes**
- Fix 1, met. `total_cannot_decide_receipt` (:199) now gets its conclusion from `Kernel.Modal.exactSummary_iff_fibers` (:210), with the two singleton histories as the fibre. The statement now needs `read` to be right on only those two histories (:201–202), so it is stronger than before. `total_map` is gone.
- Fix 2, met. `total_update_cannot_match_both` (:216) covers any `update : Nat → α → Nat`. With `a ≠ b`, `w a = w b` and `0 < w a`, the update cannot match the retained ledger on both `[[a],[a]]` and `[[b],[a]]`. I checked the proof (:220–230). It takes `read z := update z a = z` and uses `positive` to rule out the second history. Each premise is needed:
  - with `w a = 0`, the update `fun z _ => z` matches both histories;
  - with `w a ≠ w b`, the update can tell the totals apart;
  - with `a = b`, the two histories are the same.
- Fix 3, met. The iff at :137–139 has no premise, and its forward direction (:142–149) also yields `0 < w x`.
- Fix 4, met (:233). Fix 5, met (:249, module doc :12–16).
- Fix 6, met in SYNTHESIS.md:90. The card (lanes/L4.md:3) still names 王安石. It is the brief as given and can stay.

**Is the title claim a theorem?** Yes, at the level of `total_update_cannot_match_both`. A memory that keeps only the carried total cannot reproduce charge-once receipts.
- The main identity (:116) still covers the clearing set by `retain = false`. It is not derived from total-only memory.
- An optional corollary would tie the two together. If an update matches the retained ledger on `[[b],[a]]`, then on `[[a],[a]]` it gives `base + w a + w a`, which is `standing false base w [[a],[a]]`. That is the cleared ledger's double charge, Huang's 復斂.

**Is the kernel join real?** Yes, and it is a case of the kernel law, not a decoration. The ledger theorem calls the receipt lemma (:223), and the receipt lemma calls the kernel law (:210). It is the kernel law at a two-point fibre, which is shallow, but the kernel law is now the reason the result holds.

**Remaining fixes**
- L4/NOTE.md:17 says the corollary "belongs beside the kernel law". Board rule 9 asks for a law derived below the general one, which is what was done. Say "derived from the kernel law, as its case".
- SYNTHESIS.md:90 gives the join as "what a total keeps", the periphery record. Name `Kernel.Modal.exactSummary_iff_fibers`.

**One fragility.** `retained_two_requests` (:176–180) reaches into Init's implementation of `eraseDups` through `change`. A Lean upgrade could break it. This is not a correctness issue.
