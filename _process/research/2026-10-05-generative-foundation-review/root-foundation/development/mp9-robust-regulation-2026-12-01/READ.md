# Row MP9: the independent reads

Two Opus readers, neither of whom wrote the Lean. Each report is given whole, as returned; none ran a build. The implementer's own reads of the record drafts are in [REPORT-R.md](REPORT-R.md), section "Round three". After the last confirm, its one low finding and two style points were applied in its words.

## First reader, lane R rounds one and two (Opus; it then drafted the records)

**Verdict: ready after fixes.** No statement is false and none is vacuous. Three docstring or header sentences need rewording. Three joins stop short; one of them (carrying the model transfers annihilators without nonresonance) is worth a few lines of Lean.

## Findings

1. **STOPS SHORT**, the join from `CarriesInternalModel` to the round-one conclusions.
   - **What exists:** nothing derives annihilator transfer from `CarriesInternalModel` directly. The only route is `regulates_all_iff_carries` (which needs loop nonresonance) followed by `annihilator_transfer` (which also needs `Nonresonant L.A S`).
   - **What is true, argued on paper and not built:** `CarriesInternalModel F G S → [Nontrivial Y] → aeval F p = 0 → aeval S p = 0`, with no nonresonance premise and no dimension premise.
   - **Argument:** apply `sylvester_telescopes F S p (G ∘ₗ ν)` for any `ν : W →ₗ Y`. With `p(F) = 0` it gives `X∘S = F∘X + G∘(ν∘p(S))`. Carrying the model then forces `ν∘p(S) = 0` for every `ν`. Pick `ν = φ.smulRight y` as in `annihilator_transfer`.
   - **Proposal:** add `CarriesInternalModel.annihilator_transfer`, with a `minpoly_dvd` corollary for finite-dimensional `V`. This joins the equivalence half to the necessity half by proof, and it shows the plant-nonresonance premise is not needed once the controller carries the model.

2. **STOPS SHORT**, passing from one fixed `E₀` to `E = 0` over a general field.
   - The necessity theorems assume `∀ D, Regulates L S 0 D`. That is what brief (d) intends, and it is the weaker premise, so the theorems are the stronger ones.
   - The passage from "for one `E₀` and every `D`" to that premise is one `R.sub_mem` in `regulable`. It is done inline in `regulates_of_open_matrices`, but only over ℝ with coordinate spaces; with `O = univ` that theorem gives it there. Over a general field it is argued, not stated.
   - **Proposal:** `theorem regulates_zero_of_fixed {E₀} (h : ∀ D, Regulates L S E₀ D) (D) : Regulates L S 0 D`. A one-line companion `∀ D, Regulates L S E₀ D` could also be added as a conclusion of `regulates_of_open_matrices`.

3. **UNCLEAR**, module header: "Only the exosystem couplings vary. The plant maps are fixed".
   - Compared with: `CarriesInternalModel.regulates_plant`, which quantifies over every `A, B, C, K`.
   - **Proposed wording:** "In the necessity theorems only the exosystem couplings vary and the plant maps are fixed. The one statement over varying plants (`CarriesInternalModel.regulates_plant`) assumes loop nonresonance for each plant and involves no neighbourhood."

4. **UNCLEAR**, module header: "Each excited eigenvalue has a controller eigenspace…".
   - Compared with: `eigenspace_embedding`, which takes any nonzero eigenvector `w` of `S`. There is no start and no cyclic span, so "excited" (which means "in the cyclic span of a start" in `LinearInternalModel`) misleads.
   - **Proposed wording:** "Each eigenvalue of the exosystem step has a controller eigenspace into which the output space embeds."

5. **STOPS SHORT**, the positive eigenvalue statement is missing.
   - Both walls state `¬ L.F.HasEigenvalue 1`, but no positive theorem states `HasEigenvalue`. The reader has to supply the step from "injective map into the eigenspace" to "eigenvalue".
   - **Proposal:** add `hasEigenvalue_of_regulates [Nontrivial Y] … : L.F.HasEigenvalue μ`. It is about one line from `eigenspace_embedding`.

6. **LOW**, header: "A monic exosystem annihilator gives a companion controller" drops the premise `0 < natDegree`, which `companion_carries` needs. Add "of positive degree".

7. **LOW**, `carries_of_taps`: the premise `hd : 0 < b.natDegree` looks unnecessary. With degree 0, `b = 1` and `aeval S 1 = 0` makes `W` trivial, so `N = 0` anyway. It can stay, but it should not be read as needed.

8. **LOW**, two docstrings to reword:
   - `companion_carries`, "carries the internal model on one output-valued coordinate for each degree below its leading term". Proposed: "The companion controller on `Fin d → Y` for a monic exosystem annihilator of positive degree `d` carries the internal model."
   - `CarriesInternalModel.regulates_plant`, "any choice of plant and output gain". Proposed: "any plant maps `A, B, C` and controller output map `K`".

9. **LOW STOPS SHORT**, other joins not stated:
   - No lemma says a `RegulatedCourse` gives an `IsRun`. `regulates_iff_run_errors` builds one inline.
   - The proof of `exists_common_readout` also shows `π` is a linear function of `σ`; that is not stated.
   - `nonresonant_of_coprime_minpoly` has no converse.
   - Nothing shows the companion of the restricted minimal polynomial is similar to `S` on `cyclicSpan`, so `companion_scalar_copies` is not joined to `cyclic_copies`.
   - No theorem exhibits a loop meeting the premises `hr ∧ hn`, or `Nonresonant loopStep ∧ CarriesInternalModel`. Both are satisfiable, for example `S = 1` with `A = 0`, `B = C = 1`, an integrator `F = G = 1` and `K = −1`. This was checked on paper only.

## Checked and found right

- **Variables.** `variable {L S}` makes both implicit after line 70. `regulable` re-binds them explicitly. In `regulates_of_open_matrices`, the `[Module 𝕜 _]` instances are not pulled in, because `𝕜` is unused there.
- **Definitions, read in their bodies:**
  - `RegulatedCourse`: its three fields are exactly equations 1–3.
  - `Regulates` and `Nonresonant` are as in the brief.
  - `loopStep`, `loopInput` and `InvariantCourse` match (h).
  - `IsRun` and `runError` match (j). The right-hand side of `regulates_iff_run_errors` quantifies over every `w` and every run `ξ`; `ξ 0` is free, so every initial state is covered.
  - `CarriesInternalModel` matches (l).
  - `companionStep`: entry `i` is `c(i+1)` when `i+1 < d`, and `−Σ b_j c_j` otherwise. `companionInput` puts `y` at entry `d−1`.
- **`exists_common_readout`:** the order is `∃ H, ∀ {D π σ}`, so one `H` serves every `D`. Its only premise is `hn`, and the docstring matches.
- **`eigenspace_embedding` and `finrank_le_eigenspace`:** geometric multiplicity only. `FiniteDimensional V` is needed for finrank. If `Y` is infinite-dimensional the finrank statement is trivial (finrank 0), but the embedding still says it.
- **Copies:** `cyclic_copies`, `finite_cyclic_copies` and `exists_observable_readout` have premises and conclusions as their docstrings say. The `w = 0` edge case is handled by the `q = 0` branch.
- **`regulates_all_of_plant`:** no nonresonance premise; as stated in (f).
- **Walls:**
  - `resonant_plant_wall` with `L = ⟨1,0,1,0,0,0⟩`: all six conjuncts are as the docstring says.
  - `unreachable_output_wall` (all maps 0): the premises of `regulates_all_of_plant` hold with `D₀ = 0`, and its conclusion fails at `(0, 1)`.
  - `resonant_loop_wall` with `L = ⟨1,0,0,1,1,0⟩`: the loop carries the model, `E = 1` is regulated for no `D`, and the loop step is resonant.
- **Sylvester and the equivalence:** `Nonresonant.existsUnique_sylvester` is a true `∃!`. In `regulates_all_iff_carries` both directions use the loop nonresonance; the forward direction goes through uniqueness. `annihilator_of_run_errors` is a genuine call of `regulates_iff_run_errors` and `annihilator_transfer`.
- **`regulates_of_open_matrices`:** Mathlib's matrix topology (product of the entries). `E₀` is fixed, and the conclusion is at `E = 0`, as its docstring says.
- **Overclaiming:** neither "Francis and Wonham" nor "robust" is claimed in any docstring. "Robust" appears only in the module and namespace name.
- **Implementer's report:** its statements match the file. The count is 53 (2 structures, 11 definitions, 40 theorems).

## Not checked

I did not build or run anything, by instruction. Whether the proofs compile is taken from the coordinator's rebuild. I did not check the Francis–Wonham or Paunonen–Pohjolainen texts. The joint satisfiability example in finding 9 is argued on paper only.

## Files written (Part 2)

- `/Users/ren/theories/tmp/mp9-2026-12-01/drafts/record-necessity.json`: 11 laws binding 27 declarations.
- `/Users/ren/theories/tmp/mp9-2026-12-01/drafts/record-equivalence.json`: 10 laws binding 26 declarations. Its `dependencies` lists the first record.
- `/Users/ren/theories/tmp/mp9-2026-12-01/drafts/home-paragraphs.md`
- `/Users/ren/theories/tmp/mp9-2026-12-01/drafts/scope.txt`: ASCII only, no backticks or double quotes.

A script checked that the 53 declarations are each bound exactly once and match the Lean file, and both JSON files parse. The generator script is `/private/tmp/claude-501/-Users-ren-theories/549efc9a-b7b0-4fe5-99b5-4688fb1db305/scratchpad/make_records.py`.

Things in the drafts I am unsure of:

- I put the unproved joins from findings 1, 2, 5 and 9 in `does_not_show` as kind `scope`, and the converse of `nonresonant_of_coprime_minpoly` as kind `converse`. If the Lean is extended, those entries must move into `laws`.
- I added aliases and a `related` entry to each record. They may not match the coordinator's conventions.
- The citation "Automatica 12" has no issue number. The existing record gives "12(5)", and I did not verify either.
- The home paragraphs are long, following the existing paragraph's form.
- The history line names the Fable freeze as the brief instructed. I could not confirm it from the files.

## First reader, its revision of the drafts after the implementer checked them

I've revised all four drafts for the third round. The binding check passes: 61 declarations, each bound exactly once, all in the file. I applied every finding from "Round three" except one placement (`RegulatedCourse.isRun`), explained below.

**Binding check output:**
```
declarations in file: 61 record 1: 29 record 2: 32 total: 61
bound more than once: []
in file, unbound: []
bound, not in file: []
written
```
Both JSON files parse. A second check: `home-paragraphs.md` cites all 61 names, none unknown. `scope.txt` is pure ASCII, with no backticks or double quotes.

I read the 8 new declarations and the changed `carries_of_taps` in the file. Each says what the report says. `integrator_loop` is `⟨0, 1, 1, 1, 1, −1⟩`, the example I had argued on paper.

## Finding by finding

1. **Results now proved, moved into laws: applied.**
   - **Necessity record:**
     - law 2 now binds `regulates_zero_of_fixed`;
     - law 8 binds `hasEigenvalue_of_regulates`, with `[Nontrivial Y]` and no dimension premise.
   - **Equivalence record:**
     - a new law 6 binds `CarriesInternalModel.annihilator_transfer`, `.minpoly_dvd`, `.injective` (`W` nontrivial) and `.not_nonresonant` (`W` and `Y` nontrivial);
     - law 10 binds `integrator_loop` together with `resonant_loop_wall`.
   - **Where `integrator_loop` sits:** it is bound in the equivalence record, because its conjuncts are carrying the model, loop nonresonance and regulation of every pair. The necessity record names it in its statement and in its synthesis-scope entry.
   - **Removed from `does_not_show`, `next_delta` and the scope line:** the three necessity exclusions and the equivalence exclusion that are now proved. "Existence of a controller" is now "a synthesis theorem for a prescribed plant", with the integrator named as one loop meeting the premises.

2. **`RegulatedCourse.isRun`: not applied as proposed.** The implementer put it in necessity law 1. I bound it in the equivalence record's runs law (law 3) instead. Its statement uses `IsRun` and `runError`, which that record binds, and the equivalence record depends on the necessity record, not the other way round. Binding it in necessity law 1 would make that law use definitions from the dependent record.

3. **Title and headline overstated: applied. This was my error.** My reading had said "one embedded copy of the exosystem's eigenspace … per output direction", but `eigenspace_embedding` embeds the output space `Y` in the controller's eigenspace.
   - The new necessity title is "Regulating every error coupling with a nonresonant plant puts the exosystem's annihilators, eigenvalues and observed motion in the controller".
   - The reading now says: at each exosystem eigenvalue, the controller's eigenspace holds a copy of the output space; and per independent output direction, the controller holds a copy of the observed cyclic motion.
   - A new scope line says no embedding of the exosystem's whole eigenspace per output is shown.
   - The id is unchanged, as you fixed it. The old title is kept as an alias.

4. **`resonant_plant_wall` wording: applied.** All three texts now say "a controller annihilator `X` (`X(F) = 0`) that does not kill `S`".

5. **Premises per theorem: applied.**
   - `vanishes_on` is stated with one course and "no other coupling need be regulated".
   - For `exists_common_readout`, the text says `H` exists from plant nonresonance alone and its equation is asserted only on regulated courses.
   - A hypotheses entry lists which theorem uses which premise.
   - For `regulates_all_of_plant`, the text says it supplies the regulation premise but not the nonresonance premise.

6. **Topology on P, U, V: applied.** The text now reads "any real vector spaces (no topology on them is required)".

7. **Readout: applied.** The readout exists on `W`, and the copies follow "with no readout supplied".

8. **`unreachable_output_wall` is one example: applied.** The wall entries now say "need not", "in one example" and "can".

9. **"Share no mode": applied.** Every premise is stated as the polynomial condition. "Share no mode" appears only in readings and correspondence, marked as a gloss. I also added that nonresonance is not shown equivalent to the absence of a common eigenvalue, and that `not_nonresonant` does not exhibit a common eigenvalue.

10. **Same witness `a`: applied.** The texts say "this same `a`". The phrase "only the loop's own modes" is gone from the statement. A scope entry gives its precise content via `IsRun.sub_course`, and the reading glosses it through the displacement formula.

11. **`regulates_all_iff_carries` is collective, not pointwise: applied.** The texts read "(every pair (E, D) is regulated) holds exactly when …".

12. **Tap criterion at degree zero; companion conjugates the step only: applied.**
    - `carries_of_taps` is now stated for any degree, with the last tap only "if d > 0".
    - `companion_carries` and `companionInput` keep d > 0.
    - `companion_scalar_copies` "concerns the step only, not the input map".

13. **"Whenever the exosystem is at v": applied.** It now reads "on this course".

14. **Run displacement: applied.** The formula is stated exactly, `ξ t − X(S^t w) = step^t(ξ 0 − X w)`.

15. **History and fixed fields: applied.** The history entry has the added sentence about the implementer reading the drafts after its third round and the drafter revising them. `sha256`, `reviewed_at_utc` and `validation_scope` are as before.

Files, all under `/Users/ren/theories/tmp/mp9-2026-12-01/drafts/`: `record-necessity.json`, `record-equivalence.json`, `home-paragraphs.md` and `scope.txt`. The generator is `/private/tmp/claude-501/-Users-ren-theories/549efc9a-b7b0-4fe5-99b5-4688fb1db305/scratchpad/make_records.py`, with the round-one version kept beside it as `make_records_r1.py`.

## Still unsure

- The necessity id still says "forces the exosystem into the controller", which is looser than the new title. Changing it is your call.
- The new title is long.
- The Francis and Wonham and Paunonen–Pohjolainen descriptions remain unchecked against the papers, and "Automatica 12" still has no issue number.
- The Fable freeze named in the history line is taken from the brief.

## Second reader, lane U round one, the linear record's edit and the README section (Opus)

**Verdict: ready after fixes.** The nine Lean declarations say what the brief asked for. The prose has three false sentences: two in the README section and one in the record's validation scope. Several other sentences claim more than the Lean states or leave out a premise.

## Findings, most serious first

**1. FALSE.** `drafts/readme-section.md`, group 1, bullet "It cannot be faked…"
- Quoted: "In the axiom-free core, no regulator with listed states holds its sensed value against a world that never returns"
- Compared with: the requisite-variety record proves this only "where a blanket detects the world". Its own not-shown item, with witness `RequisiteVariety.detects_needed`, says: "Without detection … a one-state regulator holds in one list against a world that never returns." As written, the sentence is refuted by the record's own witness.
- Proposed: "In the axiom-free core, where what a regulator senses fixes the world's start, no regulator with listed states holds its sensed value against a world that never returns; without that detection, one can (record link)."

**2. FALSE.** README, bullet "Only what is observed is carried."
- Quoted: "a keeper that reproduces the world's signal at every step carries the world's observed modes, and observability is exactly what that needs, among finite-dimensional keepers too"
- Compared with: `Generates.hasEigenvalue_of_observed_mode` needs a finite-dimensional controller and `S w = μ • w`, `Γ w ≠ 0`. Its docstring says "No observability on the span is needed." Observability is exactly the premise of the annihilator transfer (`observable_iff_*`), not of carrying modes. Here "that" refers to carrying modes.
- Proposed: "*Proved:* a finite keeper that reproduces the world's signal at every step has as an eigenvalue each mode the world starts in and the reading sees, with no observability premise; and the world's motion from its start is observable exactly when every polynomial that kills a reproducing keeper's start kills the world's start, among all keepers and among finite-dimensional ones."

**3. FALSE (stale).** `drafts/edits-linear.json` `validation_scope_replacements`, applied on top of row MP8's.
- The whole now reads: "…bound by source hash to these bytes … audited each of its 69 declarations… Before that run, row MP8's compile of these bytes with warnings as errors exited 0…"
- Compared with: row MP8 compiled its own 60-declaration bytes, not these.
- Proposed: "Before that run, row MP9's compile of these bytes with warnings as errors exited 0 and its audit found only those three axioms across the module's constants; against row MP8's bytes the source differs only by three imports, one header sentence and the nine new declarations. Row MP8's compile of its own bytes had done the same, and a statement lister showed the 34 earlier declarations unchanged." Then drop "compiled and audited the same way" from the appended row MP9 sentence.
- Further fixes to the same field:
  - "every earlier statement byte for byte by the same lister" lacks a verb.
  - `stmts.py` stops at the first `:=`, so for `let` statements (`observation_wall`, `unobserved_mode_wall`, `noninjective_input_tracking_without_generation`) it compares only "let I : Module.End 𝕜 𝕜". My full `diff` of base against lane-u confirms nothing earlier changed. Cite the full diff, not the lister.
  - "(a wall and three forms)" undercounts the nine: a subsingleton lemma, the field, three walls, the closed wall, three forms.
  - Carry over row MP8's note that 69/58 are true only once the receipt is made. My count matches: 58 `theorem` plus 11 `def`/`abbrev`.

**4. OVERSTATED: non-generation is said in prose but stated nowhere.**
- Places:
  - Record statement: "so no controller there generates the constant signal…"
  - Law: "for every controller on a space in that universe generation fails, so … hold vacuously"
  - Not-shown item: "they hold with nothing to test"
  - Chapter: "so the tests pass with nothing to test"
  - `scope_linear`: "hold vacuously"
  - `not_small_observation_wall` docstring: "every controller in the smaller universe already fails to match the first sample"
- Compared with: the wall states only `¬ ObservableOnOrbit S Γ w ∧ (∀ V : Type u …, Generates … → aeval F p z = 0 → aeval S p w = 0)`. Non-generation is inside the proof (`gen 0` gives `0 = 1`), not in any statement. The record then says "All of it is proved in Lean".
- Preferred repair: prove it. Add a conjunct to `not_small_observation_wall`, or add `not_small_not_generates (h : ¬ Small.{u} 𝕜) : ∀ (V : Type u) [AddCommGroup V] [Module 𝕜 V] (F : Module.End 𝕜 V) (K : V →ₗ[𝕜] 𝕜) (z : V), ¬ Generates F K z S Γ w` (same `let`s). The proof is the existing three lines.
- Otherwise reword: "…all hold for every controller on a space in that universe while the excited span is not observable (in the proof, because no controller there generates the signal: its first sample is 1 and every controller output there is 0)."

**5. STOPS SHORT: a universe gap remains, and the record no longer records it.**
- Compared with: `_max` covers controller universes at least the field's declared universe. The walls cover universes where the field is not small. Neither covers a universe below the field's declared one in which the field is still small (for example `ULift.{1} ℚ` with controllers in `Type 0`). The exact line is `Small.{u} 𝕜`. Row MP9 removes the not-shown item, so nothing records this case. Ren's item was "an arbitrary universe".
- Preferred repair: state the three forms under `[Small.{u} 𝕜]` with `V : Type u`, through `Shrink.{u} (Fin n → 𝕜)`, `Shrink.linearEquiv` and `small_Pi`.
  - All three exist in the pinned Mathlib. `Shrink.linearEquiv` is used in `RingTheory/Flat/Basic.lean`; `small_Pi` is in `Logic/Small/Basic.lean`.
  - Then "the equivalences hold over `Type u` exactly when the field is small there" is proved, and the `_max` forms become corollaries.
  - The `Small` form also avoids a Lean usage limit: a `V : Type w` with `w` an independent universe variable cannot be fed to `Type (max k v)`.
- Otherwise keep a scope item: "A universe below the field's in which the field is still small: neither the forms for universes at least the field's nor the walls apply; argued, through a shrunk copy of the coordinates, to hold."

**6. OVERSTATED.** README bullet "The model and the keeping are one motion."
- Quoted: "a regulator that holds what it senses runs by itself from the first step on and the world is read off its run"
- Compared with: the record proves "Where the blanket also fixes the world's start, the world's part is read off…". Its sister record's not-shown item says "Without detection, holding fixes no world."
- Proposed: "…runs by itself from the first step on, and, where what it senses fixes the world's start, the world is read off its run."

**7. OVERSTATED.** README group 1 uses "share no mode" with no gloss.
- Compared with: both new records' not-shown items say "Read as 'plant (or loop) and exosystem share no mode' … that reading is a gloss, not a theorem about eigenvalues". The necessity record's converse item says only the direction from coprimality is stated. A general reader will take "share no mode" as "no common eigenvalue", and that equivalence is not proved.
- Proposed, in the group intro: "Two steps *share no mode* here in a precise polynomial sense: some polynomial kills the one and has a polynomial inverse at the other (coprime minimal polynomials give it, in finite dimension); reading it as 'no common eigenvalue' is a gloss." Also define "things held": "the regulated outputs, the space the error lives in".

**8. OVERSTATED (missing premises).** README bullets 2 and 4.
- Bullet 2: "every polynomial that kills the keeper's step kills the world's; each eigenvalue of the world's step is one of the keeper's". `annihilator_transfer` and `hasEigenvalue_of_regulates` need `[Nontrivial Y]`.
- Bullet 4: "loses no nonzero error on its way in" needs `[Nontrivial W]` (`CarriesInternalModel.injective`). "no polynomial that kills its step is invertible at the world's" needs `[Nontrivial W] [Nontrivial Y]`.
- Proposed for bullet 2: "*Proved:* if, with the world's coupling into the body held fixed, a course with zero error exists for every way the world enters the error, and body and world share no mode, then the space of things held embeds in the keeper's eigenspace at each eigenvalue of the world's step; where there is anything to hold, every polynomial that kills the keeper's step kills the world's, and each eigenvalue of the world's step is one of the keeper's; and for each motion…"
- Proposed for bullet 4: "for a world with more than one state, a keeper that carries the model loses no nonzero error on its way in, and, with anything to hold as well, no polynomial that kills its step is invertible at the world's".

**9. OVERSTATED.** README bullet 4.
- Quoted: "a loop closed through an integrator meets every premise above at once"
- Compared with: `integrator_loop` is one scalar loop, `⟨0, I, I, I, I, -I⟩`, against the constant scalar world `S = 1`.
- Proposed: "against a constant world, a scalar loop closed through an integrator meets every premise above at once".

**10. OVERSTATED.** README bullet 2, Stops.
- Quoted: "if the body itself moves as the world does, the keeper need carry nothing, and a wall shows it"
- Compared with: `resonant_plant_wall` is one scalar example, which the record words as "in one example the plant alone regulates".
- Proposed: "in one scalar example the body moves as the world does, regulates every coupling by itself, and the keeper carries none of the world's mode".

**11. STOPS SHORT.** README bullet 1, Stops.
- Quoted: "it does not say that wanting readiness produces the structure…"
- Compared with: the records' real limits are that regulation means a zero-error course exists, not that the loop reaches it (no stability or decay), and that no synthesis theorem exists (no keeper is built whose loop with a given body is nonresonant).
- Proposed: "*Stops:* the course is shown to exist, not to be reached: nothing here concerns stability or the error dying away; and no theorem builds, for a given body, a keeper whose loop shares no mode with the world."

**12. OVERSTATED.** README "Caring for your own continuation…"
- Quoted: "meets every requirement derived from wanting its own continuation"
- Compared with: the record's statement says "derived here", and its hypothesis says "those of this group of results … not every conceivable requirement".
- Proposed: "meets every requirement this group of results derives from wanting its own continuation (being fed from beyond, taking jointly within what is given, renewing what it depends on, supported activity)".

**13. STOPS SHORT.** README "Trusting your own proofs…"
- Quoted: "under the derivability conditions, 'if P is provable then P' is provable exactly where P is"
- Compared with: the statement also needs a Löb sentence for P, and the hypotheses say this is supplied, with no diagonal lemma.
- Proposed Proved: "where provability meets six derivability conditions and some sentence is provably equivalent to its own provability implying `P`, …"
- Proposed Stops: "the conditions and that sentence are hypotheses (no arithmetic, no diagonal lemma); whether a given mind's provability meets them is a recognition."

**14. UNCLEAR.** Chapter edit 1 (`edits-linear.json`, home[0]).
- Its `old` ends just before row MP8's "; a linear equivalence `e` of controller spaces carries…". After both edits, that clause, which justified the coordinate forms, hangs off "…`exists_field_observation_wall`)".
- Proposed: insert the new sentence after "(`LinearInternalModel.generates_conj_iff`, `LinearInternalModel.aeval_conj_apply`)." The `_max` proofs use that transport, so it belongs there.

**15. UNCLEAR.** README "Optimize hard…"
- Quoted: "leaves each thing beyond as low as some eligible outcome leaves it"
- Compared with: the optimum is itself eligible, so this is trivially true. The law says "at the least level beyond, condition by condition".
- Proposed: "leaves each condition beyond at the least level any eligible outcome leaves it".

**16. UNCLEAR.** README group 2 heading.
- Quoted: "proved in a stated relational model with natural-number amounts and discrete steps"
- Compared with: Löb's record and the copied-witnesses record have neither amounts nor steps.
- Proposed: "with discrete steps and natural-number amounts where steps and amounts enter".

**17. LOW.**
- README "Each can stay within…": "the joint excess ends the renewal". The record says an excess ends renewal only once it outlasts what was held ("n consecutive steps … from a level below n + m"). Proposed: "a joint excess cannot outlast what was held, and where renewal depends on what it renews, an excess that outlasts it ends the renewal".
- README "A warning helps…": the statement says "can read", the bullet says "reads". The saying "helps" is undercut by its own Stops. Proposed saying: "A warning can come in time only before the point of no return."
- README bullet 5: "and the proof constructs it" describes the proof, not the statement. Drop it, or write "(the proof builds that coupling from the keeper's failing course)".
- README bullet 6: "over the reals … is enough". The theorem is for finite real coordinate spaces, and the conclusion is every error coupling with none into the body. Proposed: "with the world's and the error's spaces finite real coordinate spaces, for one fixed coupling into the body, a nonempty open set of couplings into the error gives every coupling into the error with none into the body".
- README "What your act would have done…": "for determined processes". The record says fixing is "relative to determinacy … not an assumption about the unfolding". Proposed: "relative to determinacy (over every determined process the record admits)".
- `exists_field_not_small`, its docstring and the record ("the rational functions over ℚ …") name a witness the statement does not state. Preferred: state it, `¬ Small.{u} (FractionRing (MvPolynomial (Type u) ℚ))`, and derive the existence from that.
- Docstrings that should say what is stated:
  - `exists_field_observation_wall` ("there is a transfer test that passes…" is garbled). Proposed: "For every universe `u` there is a field in `Type (u+1)` over which the orbit of `observation_wall` is unobservable yet passes the transfer test from every controller on a space in `Type u`."
  - `observable_iff_annihilators_transfer_max` ("All controllers test transfer…"). Proposed: "Observability is equivalent to transfer of start annihilators from every generating controller on a space in a universe at least the field's."
  - `not_small_minpoly_observation_wall` omits the premise and the universe.
  - The header could also cite `exists_field_not_small`. Without it, "can fail" might be vacuous.
- Record law: "for some field in the next universe this is one closed statement" holds only for the all-controllers form. Proposed: "for the transfer from every controller this is, for some field in the next universe, one closed statement".
- Not-shown item: it covers three tests but cites only `not_small_observation_wall`. Name all three walls in the text.
- `related_append` detail for the equivalence record lacks "for a loop nonresonant with the exosystem". The necessity detail "varies how the exosystem enters plant and error" is mainly the error coupling.
- `next_delta` "what stays" omits synthesis: a controller making a given plant's loop nonresonant. The new records list it as outside.

**18. STYLE.** README links and layout.
- Give each bullet its own link. "(same home)", "(same homes)" and "(second home above)" are hard to follow, and bullet 5's Lean half has no link at all.
- "The first screen already tells two" reads better as "The opening of this page tells two", with links to the records behind those two.

## Part A: checked and right

- `diff` of base against lane-u shows only additions: three imports, one header sentence, and the section. The lister's `a2`/`b2` diff shows only the nine names added. The worktree's `LinearInternalModel.lean` is byte-identical to lane-u's.
- **U1** is exact. 𝕜 has its own universe, `V : Type u`, conclusion `Subsingleton V`.
- **U2** is exact: `∃ 𝕜 : Type (u+1), Field ∧ ¬ Small.{u}`. The field is the fraction field of `MvPolynomial (Type u) ℚ`, using `not_small_type.{u,u}`.
- **U3**: each of the three walls states `¬ ObservableOnOrbit` together with the test holding for every controller on `V : Type u`. The output space is 𝕜 itself, outside `Type u`. They really are walls: the right-hand side holds while the left fails. The closed wall is hypothesis-free in `Type (u+1)`.
- **U4**: 𝕜 is in `Type k`, `V` in `Type (max k v)`, and `U`, `W` in `Type*`. The proofs go through the coordinate forms with `ULift.moduleEquiv.symm`, `generates_conj_iff`, `aeval_conj_apply` and `minpoly.algEquiv_eq`.
- Variable shadowing is sound. The section's `variable {𝕜 : Type k}` shadows the outer one and pulls in no outer instances. `universe u` is re-declared after `end Transfer`.
- `Type (max k v)`, read as a schema over `v`, is exactly the universes at least `k`. So "every universe at least as high as the field's" is right, subject to finding 5's gap and usage caveat.
- The header's new sentence is true. "Can fail" is weaker than what is proved.
- Audit, from the report and log and not rerun: three standard axioms.

## Part B: checked and right

- Every `old` string occurs exactly once in row MP8's `new` text or the current chapter: the statement, hypotheses, removed not-shown item, next step, both scope fragments, and both chapter strings.
- The `_max` sentences in the statement, law, hypothesis, chapter and scope are true, including "whatever the universes of U and W".
- "Single point" is fine for a subsingleton module.
- Counts: 69 declarations and 58 theorems match the file.
- The sentences naming the two new records are true of `lane-r/RobustInternalModel.lean`. Its header says the exosystem couplings vary and the plant maps stay fixed. `RegulatedCourse.generates` gives generation in the linear record's sense.
- Ren's quote matches `sources/15-codex-theory-conversations/2026-12-01-what-is-not-proved-needs-to-be-done.md`. The implementer was gpt-6.2-astra (`cx-u.log`).
- The worktree checker already carries the new `scope_linear` text.

## Part C: checked and right

- Under the dictionary these are right:
  - Bullet 1's Proved: `regulates_all_iff_carries`, and `regulates_plant`, which varies `K` as well as the body.
  - Bullet 2's eigenspace embedding and copies: `eigenspace_embedding`, `cyclic_copies`, `finite_cyclic_copies`.
  - Bullet 3's Lean half: `intertwines`, `run`/`isRun`.
  - Bullet 5: the contrapositive and `CarriesInternalModel.minpoly_dvd` with "anything to hold".
  - Bullet 6's subspace and span: `regulable`, `regulates_of_span_eq_top`.
  - Bullet 4's Stops.
- Group 2:
  - The "old readings", "sealed off" and "copied witnesses" lines match their records whole (statement, hypotheses and not-shown items).
  - All nine `canonical_source` paths are under `lean/becoming/Becoming/`, which `lean-architecture.json` lists as the 0-axiom, Init-only layer, and so are the two core records.
- Links from `_process/navigation/` resolve: all twelve record pages and `AGENTS.md#what-to-work-on`. The first screen does tell the two sayings.
- Links waiting on installation:
  - `03-KNOWING.md#r-a-nonresonant-loop-regulates-every-coupling-exactly-when-its-controller-carries-the-model` (bullet 1)
  - `03-KNOWING.md#r-regulation-under-every-coupling-forces-the-exosystem-into-the-controller` (bullet 2, and the "same home" / "second home above" references)
  - The chapter's new "[below]" link and the record's `related` ids.
  - The anchors match `drafts/home-paragraphs.md`.
- **As writing**, the saying / Proved / Stops pattern works, and group 2's sayings are memorable. Group 1 is too technical and too long for a README.
  - I would cut bullet 6 to its record and fold bullet 4 into bullet 5.
  - Define "share no mode" and "things held" once.
  - Put group 2 first, since it is more accessible.
  - Some Proved lines stay opaque to a general reader ("first step apart", "an order rising with what couples in"). A half-clause gloss each would help.

## What I did not check

- I did not compile or audit anything. The audit results come from the logs and reports.
- I did not read in full the drafts of the two new records, `home-paragraphs.md` or `lane-r/REPORT.md`; I read their hypotheses, not-shown items and anchors.
- I did not check the Lean sources behind the nine core records, only the records.
- I did not check the README generator's link adaptation, the gate tests on the lead, or any Chinese counterpart.
- I did not re-read row MP8's own sentences except where they join row MP9's.

## Second reader, the fixes, lane U round two, and the two new records

**Verdict: ready after fixes.** The Lean from lane U's second round is right: the six new statements say what is asked, none of my nine statements changed, and every docstring now matches its statement. Every one of my round-one findings is closed or moved. Four items remain worth fixing before landing: one false sentence in the README, a reversed direction in the necessity record's title, a misplaced chapter sentence, and stale validation and history sentences. The two new records match their Lean law by law; the rest of what I found in them is wording.

## Findings, most serious first

**1. FALSE.** `drafts/readme-section.md`, bullet "What is carried…", Stops.
- Quoted: "in one scalar example the body moves as the world does, keeps every coupling by itself, and the keeper carries none of the world's mode"
- Compared with: `resonant_plant_wall` states `∀ D, Regulates L I 0 D`, which covers error couplings only, with zero coupling into the body. With `A = S = 1` and `B = 0`, the plant equation reads `π = π + E`, so no coupling into the body with `E ≠ 0` is kept. Bullet 1 has just defined "every coupling" to include the body.
- Proposed: "in one scalar example the body moves as the world does and, with the world kept out of the body, keeps every coupling into the error by itself, while the keeper carries none of the world's mode."

**2. UNCLEAR (direction reversed).** The necessity record's `title`, the title of its chapter paragraph, and the equivalence record's chapter Reading ("that property by itself puts the exosystem's annihilators in the controller").
- Quoted: "…puts the exosystem's annihilators, eigenvalues and observed motion in the controller"
- Compared with: `annihilator_transfer` and `CarriesInternalModel.annihilator_transfer` prove `p(F) = 0 → p(S) = 0`. The controller's annihilators kill the exosystem. The exosystem's annihilators need not kill the controller. Read the way the title reads "eigenvalues in the controller", "the exosystem's annihilators in the controller" says the reverse.
- Proposed title: "Regulating every error coupling with a nonresonant plant puts the exosystem's minimal polynomial, eigenvalues and observed motion in the controller". This is not shorter. I found no shorter title that says the same.
- Proposed Reading: "…that property by itself, where there is anything to hold, makes every polynomial killing the controller's step kill the exosystem's…"

**3. UNCLEAR.** `drafts/edits-linear.json`, home[0], placement after the transport clause.
- In row MP8's text the next sentence is "The witness is the shift on output sequences…", which explained the failing direction of the equivalences. With the universe sentences inserted before it, "The witness" now follows `exists_field_observation_wall` and reads as the wall's witness.
- Proposed: insert the universe sentences at the end of row MP8's block, after "(`LinearInternalModel.cyclicSpan_finrank_eq_minpoly_natDegree`).", or else write "The witness for these equivalences is the shift…".

**4. OVERSTATED (LOW).** The same chapter sentence.
- Quoted: "In a universe in which the field is not small every vector space over it is a single point, no controller there generates a nonzero signal"
- Compared with: `subsingleton_of_not_small` is about spaces in that universe. `not_small_not_generates` states non-generation only for the signal of `observation_wall`. The record statement and the checker scope say this correctly.
- Proposed: "…every vector space over it in that universe is a single point, no controller there generates the signal of the exosystem of `LinearInternalModel.observation_wall`, and on that unobservable exosystem all three tests hold…"

**5. STALE.** `edits-linear.json`, the third validation-scope replacement, and `history_append`.
- Quoted: "At row MP9 an independent AI reader read the 15 declarations on universes against their targets, … and the reader confirmed them."
- Compared with: my first read covered 9 declarations. The 6 added at its findings are read now. The history's "confirmed the second round" is true only if this read is taken as the confirmation, after items 3 and 4 are fixed.
- Proposed: "…read the first 9 declarations on universes against their targets, with this record's edit; the implementer then proved what that read found stopping short (non-generation stated, the forms for a field small in the controller universe, the witness field named), 6 declarations, and the reader read them with the revised edit and confirmed them."
- Minor: the header gained one sentence, not "header sentences".

**6. STALE.** `history` of both new records.
- Quoted: "wrote the module in two rounds against targets frozen on Fable … After its third round of Lean the implementer read the drafts"
- Compared with: `lane-r/REPORT.md` has three Lean rounds, the third at `FIX-R.md`, the first reader's findings.
- Proposed: "wrote the module in three rounds, the third at the first reader's findings, against targets frozen on Fable; an independent Opus reader read the first two rounds and drafted this record; after the third round the implementer read the drafts against its Lean and the drafter revised them; a second independent Opus reader read the records against the Lean."

**7. UNCLEAR (LOW).** `record-necessity.json`, not-shown items copied from the equivalence record.
- In this record no theorem varies the plant, and no theorem assumes nonresonance of the loop step. The run characterization is not in this record.
- Quoted: "the plant's maps A, B, C and the controller are fixed in every theorem but one corollary"; "nonresonance … of the plant or of the loop step with S is a premise"; "and the run characterization is annihilation…"
- Proposed: "…are fixed in every theorem of this record (one corollary in the record on the nonresonant loop ranges over plants)"; "…nonresonance of the plant with S…"; drop the run clause, or write "(the run characterization, in the record on the nonresonant loop, is …)".

**8. STOPS SHORT (LOW).** `home-paragraphs.md`, necessity theorem.
- Quoted: "over the reals the same follows from regulation of `(E₀, M)` for every matrix `M` in a nonempty open set"
- Compared with: `regulates_of_open_matrices` requires `W = Fin n → ℝ` and `Y = Fin r → ℝ`. The record says so; the chapter paragraph does not.
- Proposed: "over the reals, with the exosystem and error spaces `Fin n → ℝ` and `Fin r → ℝ`, the same follows…"

**9. UNCLEAR (LOW).** `home-paragraphs.md`, necessity Reading.
- Quoted: "Multiplicity is geometric only."
- Compared with: `cyclic_copies` embeds r copies of `S` restricted to the cyclic span, intertwined with `F`. That is more structure than geometric multiplicity, though no algebraic multiplicity is stated. The record's not-shown item words this correctly.
- Proposed: "Multiplicity is stated as geometric multiplicity at an eigenvalue and as copies of one observed cyclic part; algebraic multiplicity and invariant factors are not stated."

**10. OVERSTATED (LOW).** `record-equivalence.json`, not-shown item on "the loop's own modes".
- Quoted: "the precise content is that the error is C applied to the first component of step^t applied to the initial displacement from the course (IsRun.sub_course)"
- Compared with: `IsRun.sub_course` states the displacement. The error formula follows on a regulated course; it is used inside `regulates_iff_run_errors`'s proof but is not stated.
- Proposed: "…(a one-line consequence of IsRun.sub_course on a regulated course, not stated as a theorem)".

**11. UNCLEAR (LOW, my own round-one wording).** README "Each can stay within…".
- Quoted: "a joint excess cannot outlast what was held; … an excess that outlasts it ends the renewal"
- As written this reads as a contradiction. The record says n steps of excess need a level of at least n, and that n steps from a level below n + m end renewers at need m.
- Proposed: "a joint excess lowers what is held at every step, so it cannot last longer than what was held allows; and where renewal depends on what it renews, an excess that runs what is held below the renewers' need ends the renewal".

**12. LOW.**
- `record-necessity.json` correspondence: "the conclusions are polynomial" covers an eigenspace embedding and copies. Proposed: "algebraic".
- `lane-u` docstring of `not_small_finite_observation_wall` still has no premise. Proposed: "If the field is not small in `Type u`, the same wall holds for finite-dimensional controllers."

**13. STYLE.** README bullets 1 and 2 use two different premises: the loop shares no mode with the world, and the body shares no mode with the world. Both match the Lean. A general reader will not notice the difference; a half-clause such as "(here the body alone)" would help.

## Part 1: checked and found right

**Lean (lane U):**
- 75 declarations, 64 of them theorems. The worktree file is byte-identical to `lane-u`.
- `not_small_fractionRing` names the witness field. `not_small_not_generates` states non-generation, and the three walls now call it.
- The three `_of_small` forms take `[Small.{u} 𝕜]`, `V : Type u`, the field in `Type k`, and `U`, `W` in any universes. They go through coordinates and `Shrink.linearEquiv`.
- `small_iff_transfer_characterizes` states exactly `Small.{u} 𝕜 ↔ (Obs ↔ all-controllers test in Type u)` for the wall's exosystem, with output space 𝕜.
- The `_max` forms follow by `small_max`.
- None of my nine statements changed; I compared them line by line against my round-one copy. Proofs changed for the three walls and the three `_max` forms, and seven docstrings changed. This matches the report's proof and docstring lists; its V3 line covers only `exists_field_not_small`.
- Every changed docstring and the new header sentence match their statements.

**Edits (`edits-linear.json`):**
- Every `old` string is unique in row MP8's text or the worktree chapter.
- The record statement, law, hypothesis, not-shown item (naming all three walls), related details (premises added), next step (synthesis added), checker scope, and the 75/64 counts with their receipt note match the Lean.
- My round-one findings 3, 4, 5, 14 and 17 are closed, apart from items 3, 4 and 5 above.

**README:**
- My round-one findings 1, 2, 6–13 and 15–18 are closed. The dictionary, the polynomial meaning of "share no mode" and the definition of "carries the model" are each faithful to the Lean.
- Every premise I asked for is now present. Each bullet has its own link.
- The two opening records (`selection-through-couplings`, `closed-capture`) exist and say what the opening says.
- Two anchors are still pending: the two new chapter paragraph anchors. They match `home-paragraphs.md`.

## Part 2: checked and found right

- Both statements read sentence by sentence against the Lean, and all 21 laws against the declarations they bind. They are right, including:
  - the premise attributions per theorem (which take `Nontrivial Y` / `Nontrivial W`, finite-dimensional `V`, one regulated course or all, plant or loop nonresonance);
  - the scalar walls' maps;
  - the integrator `⟨0, 1, 1, 1, 1, −1⟩`;
  - `carries_of_taps` at any degree;
  - the companion conjugating the step only;
  - the regulation equivalence read as "(every pair regulated) ↔ carries the model", not pair by pair.
- The 29 + 32 bindings partition all 61 declarations, with none missing and none bound twice (checked by script).
- Hypotheses, the other not-shown items, the next steps, and the related and dependency fields are right.
- The correspondence sections are labelled as readings, and their literature claims are marked unchecked.
- In `home-paragraphs.md`, the theorem paragraphs are right apart from items 2, 8 and 9. Every sentence of `scope.txt` matches the Lean.
- In `RobustInternalModel.lean`, every header sentence and docstring matches its statement.

## What I did not check

- I ran no build or audit; I relied on the reports and logs.
- I did not check the Francis–Wonham or Paunonen–Pohjolainen descriptions against the papers.
- I did not check whether round-two and round-three targets were frozen on Fable.
- I did not check the README generator or link adapter, gate tests, or any Chinese counterpart.
- I did not check the records' schema validity beyond parsing, or the `sha256`, `reviewed_at_utc` and validation-scope placeholders.
- I did not re-read row MP8's own sentences except where they join row MP9's.

## Second reader, the last confirm

**Verdict: ready.** All twelve findings from my second read are closed. I found one new low-severity inaccuracy and two style points; none needs another read.

## Findings 1–12: all closed

1. **Closed.** README bullet 2, Stops: "in one scalar example the body moves as the world does and, with the world kept out of the body, keeps every coupling into the error by itself, while the keeper carries none of the world's mode." This matches `resonant_plant_wall`.
2. **Closed.** The necessity record and its chapter paragraph are now titled "Regulating every error coupling with a nonresonant plant puts the exosystem's minimal polynomial, eigenvalues and observed motion in the controller". The old title survives only as an alias. The equivalence Reading now says "…where there is anything to hold, makes every polynomial killing the controller's step kill the exosystem's…", which is the right direction.
3. **Closed.** The chapter insertion now follows "(`LinearInternalModel.cyclicSpan_finrank_eq_minpoly_natDegree`)." That string appears exactly once in row MP8's text and once in the worktree chapter. The text then joins to "Under the same equality of the two output courses…", and the shift witness stays next to its equivalences.
4. **Closed.** The chapter now reads: "every vector space over it in that universe is a single point, no controller there generates the signal of the exosystem of `LinearInternalModel.observation_wall`".
5. **Closed.** The validation scope now reads "…read the first 9 declarations on universes … 6 declarations, and the reader read them with the revised edit and confirmed them." The history now reads "read the first round with this edit, and read the second round with the revised edit and confirmed it."
6. **Closed.** Both records' history reads "wrote the module in three rounds, the third at the first reader's findings … a second independent Opus reader read the records against the Lean, and its findings were applied."
7. **Closed.** The necessity record's not-shown items now read "fixed in every theorem of this record (one corollary in the record on the nonresonant loop ranges over plants)", "…of the plant with S…", and "(the run characterization, in the record on the nonresonant loop, is …)".
8. **Closed.** The chapter's reals clause reads "over the reals, with the exosystem and error spaces `Fin n → ℝ` and `Fin r → ℝ`, the same follows…".
9. **Closed.** The multiplicity sentence reads "Multiplicity is stated as geometric multiplicity at an eigenvalue and as copies of one observed cyclic part; algebraic multiplicity and invariant factors are not stated."
10. **Closed.** The equivalence record now says "…(a one-line consequence of IsRun.sub_course on a regulated course, not stated as a theorem)".
11. **Closed.** README "Each can stay within…" reads "a joint excess lowers what is held at every step, so it cannot last longer than what was held allows; and where renewal depends on what it renews, an excess that runs what is held below the renewers' need ends the renewal". This matches the record's laws.
12. **Closed.** The necessity correspondence now says "the conclusions are algebraic". The Lean docstring now reads "If the field is not small in `Type u`, the same wall holds for finite-dimensional controllers on spaces in `Type u`." A `diff` against the base file still shows only the imports, the header line and the added section.

## New in the changed sentences

- **LOW**, `edits-linear.json` validation scope: "the source differing by imports, one header sentence, docstrings and 15 added declarations". Against row MP8's bytes no earlier docstring changed; the only base line altered is the header line. I propose dropping "docstrings,".
- **STYLE**, README bullet 2: "and the body (here the body alone, not the whole loop) shares no mode" says "body" twice. I propose "and the body alone, not the whole loop, shares no mode with the world".
- **STYLE**, chapter: "the first equivalence" now sits several sentences after the list it points back to. I propose "the equivalence with transfer from every controller".

## Are the history notes and the validation scope true?

Yes, after this read.
- **Both new records:** I read them against the Lean in my second read, and every finding was applied as checked above. "Its findings were applied" is true. Appending "and it confirmed them" would make the sentence complete.
- **Linear record:** "the reader read them with the revised edit and confirmed them" and "confirmed it" are true now that this read confirms. That holds whether or not the low-severity "docstrings" fix is taken.
- **Not checked:** I did not check whether the round-two Lean targets were frozen on Fable, as both notes say.
