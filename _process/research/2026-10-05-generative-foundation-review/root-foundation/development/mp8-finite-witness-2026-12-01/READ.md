# Row MP8: the independent reads

One Opus reader, who wrote none of the Lean or the prose, read three times. Each report is given whole, as returned. The reader ran no build. After the third read its one remaining point (an antecedent for "that universe" on the row's page) was changed to the wording it proposed.

## First read (the first round of Lean, and the prose as first drafted)

**Verdict: ready after fixes.** I found nothing false. Every sentence I read about the 18 added declarations matches its Lean. What remains: one bound that is nearly free and left unproved, a mismatch between the page and the record about what is still open, a citation gap behind "the same `p`", and some loose wording.

## Findings, most serious first

**1. STOPS SHORT: the witness's dimension bound is left unproved, though the proof already gives it.**
- **Where:** `lane/LinearInternalModel.lean`, `cyclicSpan_finiteDimensional_of_annihilated` (lines 175–190). The page, `study/README.md` §3, says: "Nothing here bounds the witness's dimension. On paper it is at most the degree of the failing polynomial; the Lean states only that it is finite."
- **Lean:** the proof is `Module.Finite.of_surjective evalSmall`, where `evalSmall` is a map from `degreeLT 𝕜 p.natDegree` onto the cyclic span. That domain has finrank `p.natDegree`.
- **What it could say:** `Module.finrank 𝕜 (cyclicSpan S w) ≤ p.natDegree` follows from the same surjection in about one more line (a range-finrank lemma, or `LinearMap.finrank_le_finrank_of_surjective`-style).
- **Proposal:** add `cyclicSpan_finrank_le_natDegree (hp : p ≠ 0) (hw : aeval S p w = 0) : Module.finrank 𝕜 (cyclicSpan S w) ≤ p.natDegree`, and a corollary for `signalSpan` under `¬ ObservableOnOrbit` (the witness has dimension at most the degree of a failing `p`). Then drop the §3 item. If it is not done, see finding 2.

**2. STALE / inconsistent: the page's "stays unproved" list and the record's new `next_delta` disagree.**
- **Where:** `drafts/edits.json` `record.next_delta.new` lists only Francis and Wonham, plus existence of a tracking map and reaching the course. README §3 also lists "Nothing here bounds the witness's dimension."
- **Problem:** the record has no trace of the bound.
- **Proposal:** prove it (finding 1), or add one sentence to `next_delta`: "Bound the dimension of the restricted-shift witness by the degree of a failing polynomial (the surjection from polynomials of lower degree is in the proof of `cyclicSpan_finiteDimensional_of_annihilated`)."
- **Also missing:** the history note says "the next step keeps only Francis and Wonham's setting", but not why the old quotient-witness item (finite-dimensional unobservable `M`) is dropped. Proposal: add "the quotient construction is superseded: the restricted shift gives a finite-dimensional witness with no premise on the dimension of `M`."

**3. STOPS SHORT (affects how the hypothesis reads): the universe clause is the statement's choice, not a limit of the mathematics.**
- **Where:**
  - the Lean: `section Transfer`, all three `observable_iff_…`, `V : Type u` with `U : Type u`;
  - the record's added hypothesis: "the controller's vector space ranges over the universe of the output space U, where the witness lives";
  - the chapter, SCOPE and README make the same claim.
- **Lean:** the backward direction needs one witness in `Type u`; `signalSpan ⊆ ℕ → U` supplies it.
- **Why it matters:**
  - For the two finite-dimensional equivalences, any witness is linearly equivalent to `Fin n → 𝕜`. So the equivalence holds with controllers on `Fin n → 𝕜`, which is free of `U`'s universe.
  - For the unrestricted one, `ULift` gives any universe at least `u`.
- **Every sentence is true as written.** But "where the witness lives" invites the reading that the restriction is needed.
- **Proposal:** in the hypothesis, add "(the restriction is the statement's; it is not shown to be needed, and for finite-dimensional controllers coordinate spaces would suffice)". Or state a matrix form of `observable_iff_finite_annihilators_transfer` over `Fin n → 𝕜`. That would need a transport lemma for `Generates` along a `LinearEquiv`.

**4. UNCLEAR: "the same `p` kills its start" is not stated by the theorems cited for it.**
- **Where:** `drafts/edits.json` `home[0].new`: "the shift restricted to that span generates the signal, the same `p` kills its start, and its minimal polynomial does not kill `w` under `S` (`…signalSpan_finiteDimensional_of_not_observable`, `…signalController_generates`, `…not_observable_iff_signalController_witness`, `…signalController_minpoly_not_annihilates`)".
- **Lean:** `not_observable_iff_signalController_witness` gives only `∃ p`. That the same `p` works follows from `coe_aeval_restrict_apply`, or from `signalController_aeval_start` together with `signalShift_generates_at`. Neither is cited.
- **Same issue in the lane docstring** of `not_observable_iff_shift_witness`: "The shift restricted … gives the same witness on a space that is finite-dimensional …".
- **Proposal:**
  - chapter: add `LinearInternalModel.signalController_aeval_start` to the citation list. It is the theorem that makes "the same `p`" follow.
  - docstring: "gives a witness of the same failure on a space that is finite-dimensional whenever observability fails".

**5. LOW: generation stated under a condition it does not need.**
- **Where:**
  - the record's added law: "If M is not observable, the shifts … span a finite-dimensional space; the shift restricted to it, … generates the signal for any S, Γ and w; …";
  - SCOPE: "When observability on M fails, … the shift restricted to it, … generates the signal, …".
- **Lean:** `signalController_generates` has no premise.
- **Proposal:** take generation out of the conditional. For example: "For any S, Γ and w, the shift restricted to the span of the output sequence's shifts, read at zero and started at that sequence, generates the signal; if M is not observable that span is finite-dimensional, some p kills its start while p(S)w ≠ 0, and its minimal polynomial does not kill w under S."

**6. LOW: the added law's text omits three of the 18 declarations it binds.**
- **Where:** `record.laws_append[0].en`.
- **Problem:** `signalController_aeval_start`, `coe_aeval_restrict_apply` and `aeval_cyclic_restrict_eq_zero_iff` are in the declaration list, but the law states none of them. The existing laws do state their helpers, for example law 1 states `aeval_apply_pow`.
- **Proposal:** add "for every p, p of the restricted shift applied to its start is t ↦ Γ(S^t p(S) w); a polynomial in a step restricted to an invariant subspace acts as that polynomial in the step, and it kills the step restricted to the span of the T^t v exactly when it kills v."

**7. LOW / UNCLEAR: "this transfer" has a vague referent.**
- **Where:** `home[0].new`, opening: "For this transfer the premise is exact, among all generating controllers and among the finite-dimensional ones."
- **Problem:** the sentence just before it is about minimal-polynomial divisibility, not about annihilator transfer.
- **Proposal:** "For the transfer of annihilators (`p(F) z = 0` giving `p(S) w = 0`), observability is the exact premise, among all generating controllers and among the finite-dimensional ones."

**8. LOW: one README bullet can be read as saying something was proved that was only argued.**
- **Where:** `study/README.md` §1, first bullet: "the file proved that observability is needed only through one controller, the shift on the space `ℕ → U` …, and that space is not finite-dimensional for a nonzero `U`".
- **Problem:** at that time this was only argued. The fourth bullet says so, so the two bullets conflict.
- **Proposal:** "…the shift on the space `ℕ → U` of all output sequences (`not_observable_iff_shift_witness`), a space argued, not proved, to be infinite-dimensional for a nonzero `U`;".

**9. LOW: sloppy wording in a docstring.**
- **Where:** the lane docstring of `not_observable_iff_shift_witness`: "leaves a nonzero state at the exosystem start".
- **Lean:** `aeval S p w ≠ 0`.
- **Proposal:** "while `p(S) w` is nonzero".

**10. LOW: the record's correspondence field is not stale, but it does not mention the new result.**
- **Where:** the record's `correspondence`.
- **Problem:** nothing in it is false, but it still describes only the observable direction.
- **Proposal (optional):** add "Observability on the excited span is exactly the premise of the annihilator transfer, among finite-dimensional controllers too."

**11. LOW: bookkeeping left for assembly.**
- README links `payload-build.log`, `statements.diff`, `BRIEF.md`, `REPORT.md` and `READ.md` relative to `study/`. Only `README.md` is there now; `BRIEF.md` is at the row root and `REPORT.md` is in `lane/`.
- The record's `references[0].sha256` (`8ed265…`) still names the old bytes. `edits.json` does not update it; README §4 leaves it to the train. Make sure it is not forgotten.

## Checked and found right

**A. The Lean statements**
- **Earlier statements unchanged:** the diff changes no earlier statement.
  - The only earlier proof that changed is `Generates.cyclic_minpoly_dvd`. It now calls `aeval_cyclic_restrict_eq_zero_iff`; its statement (lines 150–152) is unchanged.
  - Earlier docstrings changed: the module header, `cyclic_minpoly_dvd`, and `not_observable_iff_shift_witness`.
- **General cyclic-span laws:** `cyclicSpan_finiteDimensional_of_annihilated`, `cyclicSpan_finiteDimensional_iff` and `cyclic_minpoly_eq_zero_iff` are stated for an arbitrary `S : Module.End 𝕜 W` and start `w` (implicit file variables, any `W`). "For any linear step and start" is accurate.
- **No dimension premise:** `signalSpan_finiteDimensional_of_not_observable` carries only the module instances on `W` and `U`, no dimension premise.
- **`signalController_minpoly_not_annihilates`:** the proof does not use finite dimension. `minpoly.dvd` holds in general, and a zero minimal polynomial would force `p = 0`, contradicting `p(S) w ≠ 0`. So the statement needs no unstated premise.
- **The three equivalences:**
  - `U : Type u` shadows the outer `U`, and `Γ` is rebound; `S`, `w` and `p` come from the outer variables.
  - `V : Type u` is bound inside the `∀` with instance binders, and `[FiniteDimensional 𝕜 V]` appears in the two finite forms.
  - The forward directions are the earlier universe-polymorphic `annihilates_of_observable` and `minpoly_annihilates_of_observable`.
  - The backward directions instantiate the witness in `Type u`, with `letI` from finite dimension.
  - None is vacuous.
- **`not_finiteDimensional_signalSpace`:** `[Nontrivial U]` matches "nonzero output space" for a module.
- **Counts:** base has 27 theorems and 7 defs/abbrevs (34). Lane has 41 theorems and 11 defs/abbrevs (52). That is 18 added: 14 theorems and 4 definitions, as README says.

**B. Docstrings and header**
- All 14 new docstrings and the three changed ones match their statements, apart from findings 4 and 9.
- The header's first paragraph is accurate. It omits the minimal-polynomial equivalence, which is allowed: it says less, not more.

**C. SCOPE**
- The new sentences match the Lean, apart from finding 5.
- The two retracted sentences ("no finite-dimensional witness guarantee", "argued in prose") are correctly removed.
- No other part of the checker needs changing.

**D. `edits.json`**
- **Chapter:**
  - "exact … among all … and among the finite-dimensional ones" is backed by the two transfer equivalences.
  - "no premise on the dimension of the exosystem or of the output space" is true.
  - The Reading replacement is accurate.
- **Record statement:**
  - The parenthetical reason for finite dimension is correct. A nonzero `p(S) w` forces `p ≠ 0`, and vanishing future output gives `aeval σ p o = 0`. The span then follows from the preceding sentence.
  - "whatever S, Γ and w are" is backed by `signalController_generates`, which has no premise.
  - The three "exactly when" clauses and the universe clause match the Lean.
  - "All of it is proved" is now right: no statement sentence remains that is only a consequence drawn in prose.
- **The added law's 18 names:** all exist in the lane file under `Becoming.LinearInternalModel.`
- **The added hypothesis:** true. `annihilates_of_observable` takes `V : Type*` independent of `U`. Its wording is subject to finding 3.
- **The withdrawn not-shown items:** both withdrawals are right. The finite-dimensional witness is `signalSpan_finiteDimensional_of_not_observable` together with `signalController_generates` and `not_observable_iff_signalController_witness`. The zero minimal polynomial is `cyclic_minpoly_eq_zero_iff`.
- **The remaining record:**
  - The remaining not-shown items, laws 1–7 and the hypotheses are still true.
  - The title is still true.
  - `observation_wall` is still a valid witness to "generation alone does not force".
- **Regions note:** accurate.
- **History:** accurate for what I could check. The record has seven laws now, so the new one is the eighth.
- **Validation scope:** internally consistent; 52 / 41 / 18 / 34 match the file.

**E. README**
- The Result, §2 and §4 claims match the Lean, apart from findings 1, 2, 8 and 11.
- §3's three items are indeed unproved here.
- Missing from §3: finding 3's universe point. Neither the bound tying the witness's size to the excited span modulo its silent states, nor any minimality of the witness, is claimed anywhere, so there is nothing false on that side.

**F. Stopping short**
- Findings 1 and 3. I saw no premise that is plainly unnecessary.

## Not checked

- That the file compiles, its axiom audit, and the "60 constants" figure. These come from the implementer's builds; I ran no build.
- Ren's quoted words in the history note.
- The record at MP7's frozen tip: I read the uncommitted draft named in the brief.
- Whether the `edits.json` "old" strings match the record byte for byte. Checked by eye only for the chapter; both chapter "old" strings occur in `03-KNOWING.md` (lines 697, 699).
- The Chinese editions and the rendered `.md` record.

## Second read (the second round of Lean, and the fixes)

**Verdict: ready after fixes.** The eight new statements say what their prose says, and the T10 argument is sound. One sentence overstates: README "Result" credits the minimal-polynomial form to all controllers, but it is proved only for finite-dimensional ones. The new not-shown item places the universe obstruction at the output space, where the argument places it at the field. The rest is low.

## Findings, most serious first

**1. OVERSTATED: README Result gives the minimal-polynomial form for all generating controllers.**
- **Where:** `study/README.md`, Result: "So the excited span is observable exactly when the transfer holds for every generating controller, exactly when it holds for every finite-dimensional one, and exactly when it holds for every generating controller on coordinates `Fin n → 𝕜`; the same holds with 'the controller's minimal polynomial kills the exosystem's start' in place of the transfer."
- **Lean:** only two minimal-polynomial forms exist: `observable_iff_finite_minpoly_annihilates` (with `[FiniteDimensional 𝕜 V]`) and `observable_iff_coordinate_minpoly_annihilates`. There is none over all generating controllers. Over an infinite-dimensional `V`, `minpoly 𝕜 F` can be `0`, and then it kills everything.
- **Proposal:** "…and exactly when it holds for every generating controller on coordinates `Fin n → 𝕜`. For finite-dimensional controllers, in that universe or on coordinates, the same holds with 'the controller's minimal polynomial kills the exosystem's start' in place of the transfer."

**2. UNCLEAR, bordering on misleading: the universe obstruction is placed at the output space, but the argument places it at the field.**
- **Where:** the record's `does_not_show_append`: "The equivalences over general spaces with the controller's space in a universe chosen independently of the output space's. Argued, not proved in Lean, to fail in general: over a field too large for a universe, every vector space in that universe is zero, … A form for every universe at least the output space's is not stated either." README §3, third item, says the same.
- **The argument:** it breaks only universes too small to hold the field. For any universe at least `𝕜`'s, `ULift (Fin n → 𝕜)` with the transport lemmas carries the coordinate witness up. So every form, the general unrestricted one included, would hold for `V` in any universe at least the field's. Its backward direction needs only one witness, and the witness is finite-dimensional.
- **The sentences are true but aimed wrong.** A reader would conclude the output space's universe is the relevant bound. The sharper unstated form is "any universe at least the field's".
- **Proposal (record and README alike):** "The equivalences over general spaces with the controller's space in an arbitrary universe. Argued, not proved in Lean, to fail in general. For a nonzero vector z, a ↦ a • z embeds the field in the space. So over a field too large for a universe, every vector space over that field in that universe is zero: no controller there generates a nonzero signal, and the transfer holds vacuously. Yet observability fails for the signal of `observation_wall`, which is stated over every field. A form for every universe at least the field's (through `ULift` of coordinates) is not stated; the coordinate forms make it unnecessary."
- **Two smaller fixes in the same sentence:**
  - add "over that field" to "every vector space in that universe is zero" (record), and the same in README §3;
  - "fail in general" presupposes that a field too large for some universe exists. It does (rational functions in indeterminates indexed by a type of the larger universe), but this too is argued only. The "Argued, not proved" label covers it.

**3. LOW: the implementer's report calls a public declaration private.**
- **Where:** `lane/REPORT.md` Round two. The table says "`exists_surjective_cyclicSpan_of_annihilated` (private)", and its diff shows `private theorem …`.
- **Lean:** the lane file (line 182) and `study/statements.diff` have a plain `theorem`. `grep private` finds nothing.
- **Consequence:** the record lists it as a declaration of the first new law. That is right only because it is public.
- **Proposal:** correct the report, or note that the coordinator removed `private`.

**4. LOW: SCOPE uses `k` without introducing it.**
- **Where:** `lane/check_linear_internal_model.py` SCOPE: "on coordinates Fin n -> k for every n". Nowhere does SCOPE name the field.
- **Proposal:** "on coordinates Fin n -> K for every n, K the field", or open SCOPE with "Over a field K".

**5. LOW: "carries `p(F) z` to its image" is vague.**
- **Where:** `home[0].new`: "a linear equivalence of controller spaces preserves generation and carries `p(F) z` to its image". The same phrase is in SCOPE.
- **Lean:** `aeval_conj_apply`, `aeval (e.conj F) p (e z) = e (aeval F p z)`; and `generates_conj_iff`.
- **Proposal:** "a linear equivalence `e` of controller spaces carries `(F, K, z)` to `(e F e⁻¹, K e⁻¹, e z)`, which generates exactly when `(F, K, z)` does, and `p(e F e⁻¹)(e z) = e(p(F) z)`". This is the record's wording.

**6. LOW, still open from my first read (finding 10): the correspondence field.**
- `edits.json` has no edit to the record's `correspondence`. That field still describes only the observable direction.
- It is not false. The optional sentence stands: "Observability on the excited span is exactly the premise of the annihilator transfer, among finite-dimensional controllers too."

**7. LOW, still open from my first read (finding 11): assembly.**
- `study/` now holds `payload-build.log` and `statements.diff`.
- README still links `BRIEF.md`, `REPORT.md`, `FOLLOWUP.md` and `READ.md` relative to `study/`. Those files are at the row root, in `lane/`, or not yet written; the first read is saved as `READ-1.md`, so "[READ.md](READ.md), second part" depends on concatenating the two reads.
- `references[0].sha256` is still left to the train.

## Note, not a finding: an unnecessary premise better kept

`cyclicSpan_finrank_eq_minpoly_natDegree` carries an instance premise, `[FiniteDimensional 𝕜 (cyclicSpan S w)]`, that it does not need. Without it, both sides are `0`: `finrank` by convention, and the minimal polynomial by `cyclic_minpoly_eq_zero_iff`, with `natDegree 0 = 0`. The unconditional equation would be true only by convention, so keep the premise. Every prose sentence about it says "where the span is finite-dimensional" or "otherwise" (after the infinite case). That is right.

## Status of my eleven first-read findings

1. **Closed.**
   - `cyclicSpan_finrank_le_natDegree` and `signalSpan_finrank_le_natDegree` are proved.
   - The two share one surjection with the finite-dimension theorem: `exists_surjective_cyclicSpan_of_annihilated`, and `cyclicSpan_finiteDimensional_of_annihilated` is now read off it.
   - The exact equality is proved too.
   - README §3 no longer lists the bound.
2. **Closed.** The bound is proved, so `next_delta` needs nothing. The history now says the quotient construction is superseded.
3. **Closed in the Lean.** The coordinate forms, with `generates_conj_iff` and `aeval_conj_apply`, have no universe clause. The hypothesis and the new not-shown item say so; their framing is finding 2 above.
4. **Closed.**
   - The chapter cites `signalController_aeval_start` for "the same `p`".
   - The docstring now reads "gives a witness of the same failure".
5. **Closed.** In SCOPE, law 2 and the record statement, generation is now unconditional ("Whatever S, Γ and w are…", "For any S, Γ and w…"). The finite-dimension clause follows it separately.
6. **Closed.** Each of the three laws states every declaration it binds (checked one by one below).
7. **Closed.** The chapter now reads "For the transfer of annihilators (`p(F) z = 0` giving `p(S) w = 0`)…".
8. **Closed.** README §1's first bullet now says "a space argued, not proved, to be infinite-dimensional".
9. **Closed.** The docstring now reads "while `p(S) w` is nonzero".
10. **Open, low** (finding 6 above).
11. **Partly closed** (finding 7 above).

## Checked and found right

**A. The eight new statements**
- **`exists_surjective_cyclicSpan_of_annihilated`**
  - It binds implicit `S`, `w` and `p` with `hp : p ≠ 0` and `hw`.
  - It concludes a surjective linear map `(Fin p.natDegree → 𝕜) →ₗ cyclicSpan S w`. The docstring matches.
  - It is public in the file.
- **`cyclicSpan_finrank_le_natDegree`**
  - It has the same premises as `cyclicSpan_finiteDimensional_of_annihilated`, which gives finite dimension under exactly those premises.
- **`signalSpan_finrank_le_natDegree`**
  - Premises: `hp` on the restricted start, and `hs : aeval S p w ≠ 0`.
  - Finite dimension under the same premises follows from two named theorems: `not_observable_iff_signalController_witness.mpr` gives non-observability, then `signalSpan_finiteDimensional_of_not_observable` applies.
  - Every prose mention of the bound states finite dimension separately, by a named theorem. That holds in the header, SCOPE, `home[0].new`, the record statement, laws 1 and 2, and README §2. None infers finite dimension from the `finrank` bound.
- **`cyclicSpan_finrank_eq_minpoly_natDegree`**
  - Its instance premise is `[FiniteDimensional 𝕜 (cyclicSpan S w)]`.
  - Prose states it only where the span is finite-dimensional.
- **`aeval_conj_apply` and `generates_conj_iff`**
  - Here `e : V ≃ₗ V'`, and `e.conj F` is `e ∘ F ∘ e.symm`. The readout is `K.comp e.symm`, the start `e z`.
  - Generation is an iff. This matches "(e F e⁻¹, K e⁻¹, e z)".
- **The two coordinate forms**
  - They sit after `end Transfer`. In scope there are the file's variables `{𝕜 V U W : Type*}`, each in its own universe, and the implicit `S`, `Γ`, `w`, `p`. The section variable `V'` is closed.
  - So `𝕜`, `U` and `W` have independent universes, and the quantified spaces `Fin n → 𝕜` sit in `𝕜`'s universe. "No universe clause" is accurate.
  - The backward direction calls `observable_iff_finite_…` at `u := ` the universe of `U`.
  - The minimal-polynomial coordinate form is `aeval S (minpoly 𝕜 F) w = 0` for `F` on `Fin n → 𝕜`, as the prose says.
- **Statement stability:**
  - All 34 base statements are unchanged.
  - The 18 first-round statements are unchanged, per `study/statements.diff`, which shows only additions.
  - In this round only the proof of `cyclicSpan_finiteDimensional_of_annihilated` changed.

**B. The T10 argument**
- The argument is sound as written in the report, in README §3 and in the record item.
  - A nonzero `z` gives an injection `a ↦ a • z` from the field into the space.
  - So if no type in the universe receives an injection from the field, every vector space over the field there is zero, and every controller output is `0`.
  - `observation_wall` is stated for every field, and its signal is constant one and nonzero. It is unobservable.
  - So the right-hand sides hold vacuously while the left-hand side fails.
- "Argued, not proved in Lean" appears in both README §3 and the record item. The report says "a mathematical argument".
- "Can fail" is backed: README cites `observation_wall`. The record item should cite it too (finding 2).

**D. The rewritten prose**
- **Header:** its two new sentences match `observable_iff_coordinate_annihilators_transfer` and `signalSpan_finrank_le_natDegree`.
- **SCOPE's new sentences:** they match, apart from findings 4 and 5.
- **`home[0].new`:** every clause is backed by the theorems cited for it.
- **Record statement replacement:** every clause is right, including "where the span is finite-dimensional" and "with no universe clause".
- **The three laws:**
  - Law 1's text states all eight of its declarations: the two helpers, the surjection, finite dimension, the bound, the equality, the iff, and the zero minimal polynomial.
  - Law 2's text states all eleven, including `signalController_aeval_start` and `not_finiteDimensional_signalSpace`.
  - Law 3's text states all seven.
  - No law states anything it does not bind.
  - All 26 names exist in the lane file, and the list matches `references_declarations_append`.
- **Hypothesis:** accurate. `annihilates_of_observable` is universe-polymorphic in `V`.
- **Validation scope:**
  - The counts check against the lane file: 60 declarations, 49 theorems, 11 definitions; 26 added, of which 18 in the first round and 8 in the second; 34 earlier.
  - It is internally consistent.
  - Its account of my reads, and the history's ("found nothing false, asked for the dimension bound and the universe point, and read the second round and the fixes"), describe my two reads correctly. Should this read's findings be counted as "false", note that I found one overstatement here (finding 1), in the README, not in the record.
- **README:**
  - §2's count (twenty-two theorems, four definitions) is right.
  - "68 constants" in §4 matches `study/payload-build.log`; I cannot check it independently.
  - The sections otherwise match the Lean, apart from findings 1 and 2.

**E. Stopping short**
- Nothing new beyond the field-universe form named in finding 2. The coordinate forms already cover that content, so it is a wording matter, not a Lean gap.

## Not checked

- That the file compiles, its axioms, and the 60 or 68 counts in the receipt; I ran no build.
- The `regions` and Reading edits, beyond confirming they did not change since my first read.
- `apply_edits.py`, and the `trial/` folder.
- Whether the `edits.json` "old" strings match MP7's frozen tip.
- Ren's quoted words.

## Third read (the corrections the second read asked for)

**Verdict: ready after one fix.** Finding 1's new sentence says "in that universe", but nothing earlier in the Result paragraph names a universe. Every other correction stands as applied, and the changed sentences contain nothing new that is false.

## Findings from the second read

**1. Not closed: "that universe" has no antecedent.**
- **Where:** `study/README.md`, Result.
- **Now reads:** "For finite-dimensional controllers, in that universe or on coordinates, the same holds with 'the controller's minimal polynomial kills the exosystem's start' in place of the transfer."
- **What is wrong:** the paragraph never names a universe before this sentence. The overstatement itself is gone: the minimal-polynomial form is now limited to finite-dimensional controllers, as the Lean has it.
- **Proposal:** replace "in that universe" with "in the output space's universe". The earlier "every generating controller" can stay without a universe clause. Read as "in every universe together", it is still true: the forward direction holds in any universe, and the backward direction needs only the universe of `U`.

**2. Closed.**
- `study/README.md` §3 (third item) and `record.does_not_show_append[0].en` both match my proposal word for word, including "over that field" and the citation of `observation_wall`, "which is stated over every field".
- The text matches the argument:
  - The embedding `a ↦ a • z` shows that over a field too large for a universe, every vector space over that field in that universe is zero. Every controller there outputs `0`.
  - `observation_wall`'s signal is constant one, so it is nonzero, and the wall is unobservable. The transfer therefore holds vacuously while observability fails.
  - "A form for every universe at least the field's" is the right bound.
- Both places say "Argued, not proved in Lean".

**3. Closed.** README §4, first bullet: "(it shows one lemma as private; this session made it public before the last build)". This matches the lane file, which has no `private`, and `study/statements.diff`.

**4. Closed.** SCOPE: "on coordinates Fin n -> k for every n, k the field". Lower-case `k` does not clash with the readout `K`.

**5. Closed.** The transport sentence in `home[0].new` and in SCOPE matches `generates_conj_iff` and `aeval_conj_apply`: `e.conj F = e ∘ F ∘ e.symm`, readout `K.comp e.symm`, start `e z`.

**6. Closed.** In the record's correspondence field, the added sentence ("Observability on the excited span is exactly the premise of the annihilator transfer, among finite-dimensional controllers too.") follows the divisibility sentence and comes before the "Under generation, S w = μ • w …" sentence. It sits correctly there: it is the iff that comes after the observable direction just stated. It is true through `observable_iff_finite_annihilators_transfer` and `observable_iff_coordinate_annihilators_transfer`.

**7. Closed in substance.** The page's §4 bullet ("the universe point aimed at the wrong space") matches finding 2 of my second read.

## The record of my reads (point 7)

The validation scope ("confirmed the corrections that read asked for"), the history ("and confirmed the corrections") and README §4 ("and confirmed the corrections") become true once "that universe" is fixed as proposed above. No further read is needed for that one-phrase change. If it is not fixed, they should say "confirmed the corrections but one, an antecedent left missing on the row's page". The descriptions of my first and second reads are accurate.

## Not checked

- Builds, which this read did not run.
- The assembly in point 8.
- The parts of `edits.json` that did not change since my second read.
