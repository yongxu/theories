# Row DT field changes

The install comparison uses main at `9a5f01d10`. The review comparison uses the reviewed draft snapshot (kept outside the repository, at `tmp/deeper-themes-2026-11-29/drafts/scratch/review-input.tar.gz`) and its [independent read](READ.md). Array positions are zero-based. Removed positions refer to the source, and added or replaced positions refer to the resulting draft. An added object or record includes its children. Source declarations keep their full Lean names in the linked JSON.

The proposed bilingual `Fin k` precision is [filed separately](FIN-K-PROPOSAL.md). The install retains inquiry law 0, including its Chinese.

A **zh owed** line covers every English sentence at each listed path. The same paths are marked in a bilingual history entry in the installable JSON. For a bilingual field the active Chinese describes the current English.

The choice converse moved verbatim from inquiry law 9 in the reviewed draft to common-response law 7. In the holding record, `cell_policy_iff` takes choice over readings from `finite-continuation-plans`. Its correspondence with inquiry is a related link. Inquiry can therefore name its three holding proof inputs without introducing a dependency cycle.

## Revisions of existing records

### [a-response-common-over-a-reading](records/a-response-common-over-a-reading.json)

Against main. **Replaced** `status`, `reviewed_at_utc`, `validation_scope.en`, `validation_scope.zh`, `dependencies[2].detail.en`, `dependencies[2].detail.zh`, `references[0].sha256`, `references[3].sha256`. **Removed** `does_not_show[1]`, `references[2].declarations[0]`. **Added** `laws[7]`, `dependencies[4].interface`, `references[2]`, `references[4]`, `proof_bindings[2]`, `history[2]`, `history[3]`.

This revision was first drafted after the independent read.

**zh owed** — `laws[7]`, `dependencies[4].interface.output`, `dependencies[4].interface.input`, `dependencies[4].interface.conditions`, `history[2]`.

### [eventual-widening](records/eventual-widening.json)

Against main. **Replaced** `status`, `reviewed_at_utc`, `statement.en`, `statement.zh`, `does_not_show[0].en`, `does_not_show[0].zh`, `references[1].sha256`. **Removed** `proof_bindings[1]`. **Added** `related[5]`, `history[10]`.

This revision was first drafted after the independent read.

All revised text is bilingual.

### [feedback-and-reach](records/feedback-and-reach.json)

Against main. **Replaced** `status`, `reviewed_at_utc`, `validation_scope.en`, `references[0].sha256`. **Removed** `validation_scope.zh`, `proof_bindings[0]`. **Added** `laws[10]`, `hypotheses[6]`, `related[4]`, `references[1]`, `history[24]`, `history[25]`.

Since the independent read. **Added** `history[25]`.

**zh owed** — `laws[10]`, `hypotheses[6]`, `validation_scope`, `related[4].detail`, `history[24]`.

### [what-holding-for-a-reading-is-worth](records/what-holding-for-a-reading-is-worth.json)

Against main. **Replaced** `status`, `reviewed_at_utc`, `references[0].sha256`, `references[4].sha256`. **Removed** `dependencies[2]`. **Added** `dependencies[2]`, `related[3]`, `references[4].declarations`, `history[5]`.

This revision was first drafted after the independent read.

All revised text is bilingual.

### [what-keeping-widening-needs](records/what-keeping-widening-needs.json)

Against main. **Replaced** `status`, `reviewed_at_utc`, `does_not_show[0].en`, `does_not_show[0].zh`, `references[0].sha256`, `references[3].sha256`, `references[7].sha256`. **Removed** `proof_bindings[0]`. **Added** `related[3]`, `history[10]`.

This revision was first drafted after the independent read.

All revised text is bilingual.

### [when-to-inquire-and-when-to-respond](records/when-to-inquire-and-when-to-respond.json)

Against main. **Replaced** `status`, `reviewed_at_utc`, `does_not_show[2].en`, `validation_scope.en`, `next_delta.en`, `references[0].sha256`, `references[1].sha256`, `references[6].sha256`. **Removed** `does_not_show[2].zh`, `validation_scope.zh`, `next_delta.zh`, `related[0]`, `references[0].declarations[0]`, `references[0].declarations[1]`, `references[0].declarations[2]`, `references[0].declarations[3]`. **Added** `laws[7]`, `laws[8]`, `hypotheses[2]`, `hypotheses[3]`, `does_not_show[3]`, `does_not_show[4]`, `dependencies[0]`, `dependencies[1]`, `references[1].declarations[0]`, `references[1].declarations[1]`, `references[1].declarations[2]`, `references[1].declarations[3]`, `references[1].declarations[6]`, `references[2]`, `references[3]`, `history[4]`, `history[5]`, `history[6]`, `history[7]`.

Since the independent read. **Replaced** `reviewed_at_utc`, `laws[0].en`, `history[4].zh`, `history[5].en`, `history[6].en`, `history[6].zh`, `history[7].en`. **Removed** `laws[9]`, `does_not_show[3]`, `does_not_show[5]`, `counterexamples[2]`, `counterexamples[3]`, `related[3]`, `references[0].declarations[6]`, `references[2].declarations[3]`, `references[3].declarations[3]`, `references[3].declarations[4]`. **Added** `laws[0].zh`, `dependencies[1]`, `history[7].zh`.

**zh owed** — `laws[7–8]`, `hypotheses[2–3]`, `does_not_show[2–4]`, `validation_scope`, `next_delta`, `dependencies[0–1].interface.output`, `dependencies[0–1].interface.input`, `dependencies[0–1].interface.conditions`, `dependencies[1].detail`, `history[5]`.

## New records

Each of these eight JSON files is an addition against main. Each contains the following fields.

`schema_version`, `id`, `title`, `kind`, `status`, `family`, `reviewed_at_utc`, `statement`, `laws`, `hypotheses`, `does_not_show`, `standard_boundaries`, `counterexamples`, `validation_scope`, `next_delta`, `correspondence`, `canonical_source`, `aliases`, `dependencies`, `related`, `references`, `proof_bindings`, `history`.

### [comparing-courses-by-keeping-widening](records/comparing-courses-by-keeping-widening.json)

Since the independent read. **Replaced** `laws[0].en`. **Added** `history[1]`.

**zh owed** — `title`, `statement`, `laws[0–6]`, `hypotheses[0–3]`, `does_not_show[0–4]`, `counterexamples[0–1].detail`, `validation_scope`, `next_delta`, `correspondence`, `dependencies[0–4].detail`, `dependencies[0–4].interface.output`, `dependencies[0–4].interface.input`, `dependencies[0–4].interface.conditions`, `history[0]`.

### [counted-levels-that-carry-an-opening](records/counted-levels-that-carry-an-opening.json)

Since the independent read. **Added** `history[1]`.

**zh owed** — `title`, `statement`, `laws[0–4]`, `hypotheses[0–2]`, `does_not_show[0–1]`, `counterexamples[0–1].detail`, `validation_scope`, `next_delta`, `correspondence`, `dependencies[0–1].detail`, `dependencies[0–1].interface.output`, `dependencies[0–1].interface.input`, `dependencies[0–1].interface.conditions`, `related[0].detail`, `history[0]`.

### [how-much-of-a-fresh-reading-keeps-a-margin](records/how-much-of-a-fresh-reading-keeps-a-margin.json)

Since the independent read. **Replaced** `laws[2].en`. **Added** `history[1]`.

**zh owed** — `title`, `statement`, `laws[0–3]`, `hypotheses[0–2]`, `does_not_show[0–2]`, `counterexamples[0–1].detail`, `validation_scope`, `next_delta`, `correspondence`, `dependencies[0–1].detail`, `dependencies[0–1].interface.output`, `dependencies[0–1].interface.input`, `dependencies[0–1].interface.conditions`, `history[0]`.

### [renewal-from-an-opening](records/renewal-from-an-opening.json)

Since the independent read. **Replaced** `does_not_show[1].en`. **Added** `does_not_show[5]`, `history[1]`.

**zh owed** — `title`, `statement`, `laws[0–3]`, `hypotheses[0–2]`, `does_not_show[0–5]`, `counterexamples[0–1].detail`, `validation_scope`, `next_delta`, `correspondence`, `dependencies[0–1].detail`, `dependencies[0–1].interface.output`, `dependencies[0–1].interface.input`, `dependencies[0–1].interface.conditions`, `history[0]`.

### [the-cost-of-acting-on-old-readings](records/the-cost-of-acting-on-old-readings.json)

Since the independent read. **Added** `history[1]`.

**zh owed** — `title`, `statement`, `laws[0–5]`, `hypotheses[0–2]`, `does_not_show[0–3]`, `counterexamples[0–1].detail`, `validation_scope`, `next_delta`, `correspondence`, `dependencies[0–1].detail`, `dependencies[0–1].interface.output`, `dependencies[0–1].interface.input`, `dependencies[0–1].interface.conditions`, `related[0–1].detail`, `history[0]`.

### [what-does-not-end-holds-room](records/what-does-not-end-holds-room.json)

Since the independent read. **Replaced** `dependencies[0].detail.en`, `dependencies[0].interface.output.en`. **Added** `history[1]`.

**zh owed** — `title`, `statement`, `laws[0–2]`, `hypotheses[0–2]`, `does_not_show[0–1]`, `counterexamples[0–1].detail`, `validation_scope`, `next_delta`, `correspondence`, `dependencies[0–2].detail`, `dependencies[0–2].interface.output`, `dependencies[0–2].interface.input`, `dependencies[0–2].interface.conditions`, `history[0]`.

### [when-an-older-reading-helps](records/when-an-older-reading-helps.json)

Since the independent read. **Replaced** `family`. **Added** `history[1]`.

**zh owed** — `title`, `statement`, `laws[0–5]`, `hypotheses[0–2]`, `does_not_show[0–3]`, `counterexamples[0].detail`, `validation_scope`, `next_delta`, `correspondence`, `dependencies[0–1].detail`, `dependencies[0–1].interface.output`, `dependencies[0–1].interface.input`, `dependencies[0–1].interface.conditions`, `history[0]`.

### [where-two-classmates-split](records/where-two-classmates-split.json)

Since the independent read. **Added** `history[1]`.

**zh owed** — `title`, `statement`, `laws[0–6]`, `hypotheses[0–3]`, `does_not_show[0–6]`, `counterexamples[0–3].detail`, `validation_scope`, `next_delta`, `correspondence`, `dependencies[0–1].detail`, `dependencies[0–1].interface.output`, `dependencies[0–1].interface.input`, `dependencies[0–1].interface.conditions`, `history[0]`.

## Home drafts and check evidence

In [HOMES.md](HOMES.md) the introduction updates the counts. §1 adds the Markov and least-name citations. §9 identifies the near-definitional order. The second replacement under 07 §2 points to the carrier theorem. The new replacement at 08 §known-results qualifies the throughput claim. The existing-home index identifies the two previously stated chapter 03 theorems and the two revised chapter 07 records. The introduction marks the chapter translation debt.

**zh owed** — every sentence in the ten proposed English insertions (§§1–10) and in the nine new replacement passages in HOMES.md. The copies of historical wording serve as locators.

The report and both scratch check outputs were replaced for the fourteen-record scope. The baseline checked the six revision IDs present at the frozen tip. The installed check included all fourteen IDs.
