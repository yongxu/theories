# Lane six-PAR: report (saved by the row SY session from the workflow's structured output, 30 November 2026)

## The end

PAR ends resolved, not recorded. (b) The law needs no decision at all: `readings_iff_evenClosed` says a parity context's possibilities are a set of potential readings (hidden configurations allowed) exactly where its even assignments contain all-true and are closed under conjunction (`EvenClosed`), with no `DecidableEq`, no `Distinct` and no premise on the required parity; `evenClosed_iff_two` says what that closure is: up to double negation, the context constrains nothing or reads the sum at two listed claims. On the claims themselves the same holds given a point (`potential_set_iff_evenClosed`), with a wall that the point is needed (`potential_set_needs_point`); underneath is a decision-free characterization of two-valued potential sets (`potential_set_iff_uniform_form`, removing the recorded `decided` premise of `potential_set_iff_form`), with a reverse wall that its stability premise gives double-negation elimination when dropped (`uniform_form_needs_stable`). (a) Decided equality is needed only to state the count, and the count form needs exactly one premise, `Apart`: assignments tell apart, up to double negation, the distinct counted listed claims (`evenClosed_iff_counted`, `readings_iff_counted_of_apart`); decided equality gives it, so the old forms are cases, and `evenClosed_iff_oddCounted` reads `EvenClosed` through decided equality. (c) The reverse wall is exact: the three-counted theorem at `Option (Option C)` gives `BoolSeparated C`, and assumed for every type it is equivalent to `PropSeparated`, one statement about Bool-valued functions on `Prop`. The brief's guesses do not come out and are not claimed: `Distinct` already decides equality among the listed claims (`distinct_decides`), so that premise is not what the proof needs, and neither decided equality of every type nor the weak excluded middle is derived.

## Outcomes

### 1. EvenClosed with contextValue_add and contextValue_congr

- outcome: **pushed**
- theorems: def EvenClosed S k := S.value k (fun _ => true) = false ∧ ∀ u₁ u₂, S.value k u₁ = false → S.value k u₂ = false → S.value k (fun c => u₁ c && u₂ c) = false; contextValue_add : S.value k (fun c => addParity (u c) (w c)) = addParity (S.value k u) (S.value k w); contextValue_congr : (∀ c, c ∈ S.claims → S.counts k c = true → u c = w c) → S.value k u = S.value k w; contextValue_false : S.value k (fun _ => false) = false
- obstacle: none

### 2. even_of_unseparated (constructive finite Stone step) with nn_indicator and nn_interpolate; round 2: walls for `closed` and `one`

- outcome: **pushed**
- theorems: nn_indicator, nn_interpolate (recursion on the list, splitting only Bool values); even_of_unseparated : EvenClosed S k → (∀ x y, x ∈ S.claims → y ∈ S.claims → (∀ e, S.value k e = false → e x = e y) → d x = d y) → S.value k d = false. NEW walls: even_of_unseparated_needs_closed : ∃ (S : ParitySystem Unit Unit) (d : Unit → Bool), (∀ x y, x ∈ S.claims → y ∈ S.claims → (∀ e, S.value () e = false → e x = e y) → d x = d y) ∧ ¬ S.value () d = false (witness: one claim [()] counted, even parity, d = const true); nn_interpolate_needs_one : ∃ (B : (Unit → Bool) → Prop) (u : Unit → Bool) (M : List Unit), B (fun _ => false) ∧ (∀ s t, B s → B t → B (s + t)) ∧ (∀ s t, B s → B t → B (s && t)) ∧ (∀ x y, x ∈ M → y ∈ M → (∀ w, B w → w x = w y) → u x = u y) ∧ ¬ ∃ T, B T ∧ ∀ x, x ∈ M → T x = u x (witness: B = {T | T () = false}, u = const true, M = [()]). The nn_interpolate docstring now says `zero` follows from `one` and `add`.
- obstacle: none

### 3. ReadingClosed, readings_closed, evenClosed_of_readingClosed, evenClosed_of_readings (necessity)

- outcome: **pushed**
- theorems: def ReadingClosed X := (∀ v, X v → X (flip v)) ∧ ∀ v v₁ v₂, X v → X v₁ → X v₂ → X (majority form); readings_closed : (∀ v, X v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)) → ReadingClosed X; evenClosed_of_readingClosed : ReadingClosed (S.support k) → EvenClosed S k; evenClosed_of_readings : (∃ C' A P w ι, readings rep) → EvenClosed S k
- obstacle: none

### 4. readings_of_uniform_form, decision-free sufficiency with hidden configurations: its `stable` premise (round 2: Lean reduction) and its `around` premise (round 2: wall)

- outcome: **partial**
- theorems: readings_of_uniform_form {C : Type} : (∀ v, ¬¬ X v → X v) → ∀ E, (around) → ∃ (C' : Type u) (A : Type v) P w ι, ∀ v, X v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c) (unchanged); support_stable : ¬¬ S.support k v → S.support k v, with no premise. NEW reduction: uniform_readings_give_solvability (h : ∀ (X : (Unit → Bool) → Prop) (E : Unit → Unit → Prop), around → ∃ (C' : Type u) (A : Type v) P w (ι : Unit → C'), ∀ v, X v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)) (Q : Prop) : ∃ (C' : Type u) (A : Type v) (P : Process C' A) (w : C' → A → Bool), Q ↔ ∃ φ, Potential parityGroup P w φ. NEW wall: uniform_form_needs_around : ∃ X : (Unit → Bool) → Prop, (∀ v, ¬¬ X v → X v) ∧ (¬ ∃ (C' : Type u) (A : Type v) P w ι, ∀ v, X v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)) ∧ ¬ ∃ (A : Type u) (P : Process Unit A) w, ∀ v, X v ↔ Potential parityGroup P w v (witness X v := v () = true, which is not flip-closed; uses readings_flip and Potential.translate). It is cited in readings_of_uniform_form, potential_set_of_uniform_form, the section 5 head and the module head.
- obstacle: `stable` is not walled in Lean. It is recorded as the open end: the Lean reduction ends at "every proposition Q is the solvability of a two-valued system", which is not a named principle. That this fails, so that `stable` is needed, is argued and not stated in Lean. Take a Kripke model on two worlds w₀ < w₁ with Q forced only at w₁. A potential at w₁, read back along the restriction, is a potential at w₀. So solvability forced at w₁ is forced at w₀, where Q is not. The docstring now says "argued needed". The main law does not depend on this, because support_stable discharges `stable` for parity contexts.

### 5. evenClosed_uniform_form and readings_iff_evenClosed (the parity law with no decidability)

- outcome: **pushed**
- theorems: evenClosed_uniform_form : EvenClosed S k → (∀ v, ¬¬ S.support k v → S.support k v) ∧ ∀ v₀, S.support k v₀ → ∀ v, S.support k v ↔ ∀ x y, (∀ e, S.value k e = false → e x = e y) → addParity (v x) (v₀ x) = addParity (v y) (v₀ y); readings_iff_evenClosed {K C : Type} (S) (k) : (∃ (C' : Type u) (A : Type v) P w ι, ∀ v, S.support k v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)) ↔ EvenClosed S k. No DecidableEq, no Distinct, no premise on S.odd k.
- obstacle: none

### 6. The double negation of evenClosed_iff_two / evenClosed_iff_pair, and `distinct` of evenClosed_iff_two_apart (round 2: pushed from the pair-choice reduction to an exact reverse-mathematics equivalence with WEM)

- outcome: **reverse-wall**
- theorems: evenClosed_iff_two : EvenClosed S k ↔ ¬¬(Z ∨ Pair), where Z := ∀ v, S.value k v = false and Pair := ∃ c₁ c₂, c₁ ∈ S.claims ∧ c₂ ∈ S.claims ∧ ∀ v, S.value k v = addParity (v c₁) (v c₂); evenClosed_iff_pair (mem : c ∈ S.claims) : EvenClosed S k ↔ ¬¬ Pair; evenClosed_iff_two_apart : Distinct → CountedApart → (EvenClosed ↔ Z ∨ Pair); two_form_gives_pair_choice (unchanged). NEW: eq_of_empty_domain (fe : ∀ A : Prop, ¬A → (fun _ : A => false) = fun _ => true) (na : ¬A) (f g : A → Bool) : f = g; sum_apart (fe) : ∀ x y : (A → Bool) ⊕ (B → Bool), ¬¬(x = y ∨ ∃ e, ¬ e x = e y); defs evalLeft, evalRight, sumSide; two_form_gives_de_morgan (fe) (h : ∀ K C S k, CountedApart S k → EvenClosed S k → Z ∨ Pair) (A B : Prop) : ¬(A ∧ B) → ¬A ∨ ¬B; two_form_gives_wem (fe) (h) : ∀ Q : Prop, ¬Q ∨ ¬¬Q; exists_mem_of_nn (dec : ∀ a, P a ∨ ¬P a) : ∀ L, ¬¬(∃ a, a ∈ L ∧ P a) → ∃ a, a ∈ L ∧ P a; decided_of_wem; bool_all_stable; evenClosed_two_of_wem (wem : ∀ Q, ¬Q ∨ ¬¬Q) (S) (k) : EvenClosed S k → Z ∨ Pair (no CountedApart, no Distinct); two_form_iff_wem (fe) : (∀ K C S k, CountedApart S k → EvenClosed S k → Z ∨ Pair) ↔ ∀ Q : Prop, ¬Q ∨ ¬¬Q; two_form_of_pair_form (hp : ∀ K C S k c, c ∈ S.claims → CountedApart S k → EvenClosed S k → Pair) : ∀ K C S k, CountedApart S k → EvenClosed S k → Z ∨ Pair; pair_form_gives_wem (fe) (hp) : ∀ Q, ¬Q ∨ ¬¬Q. NEW wall: evenClosed_iff_pair_needs_mem : ∃ S : ParitySystem Unit Unit, EvenClosed S () ∧ ¬ ∃ c₁ c₂, c₁ ∈ S.claims ∧ c₂ ∈ S.claims ∧ ∀ v, S.value () v = addParity (v c₁) (v c₂) (the empty listing).
- obstacle: none. Function extensionality on empty domains is a hypothesis `fe` (its constant case only, the weakest form; it follows from funext, which Lean proves from Quot.sound), so the module still audits with_axioms: {}. The Kripke-fork prose and the line "no wall to a named decision principle was found" are gone from evenClosed_iff_two, two_form_gives_pair_choice and the module head. Those docstrings, and those of evenClosed_iff_pair and evenClosed_iff_two_apart, now cite this wall.

### 6b. The premise `apart` of evenClosed_iff_two_apart with `distinct` kept

- outcome: **recorded**
- theorems: none new. The evenClosed_iff_two_apart docstring records this premise as open.
- obstacle: A direct Lean witness would need claims listed without repetition that no map to Bool separates. Classically every type has decided equality, so no closed counterexample can exist, and only a reverse form could show the premise is needed. Such a reverse form needs distinct points whose separability depends on a proposition. On the inputs looked at, every route found (Prop points, or points tagged by Bool) needs a premise that classical logic refutes (a uniformity of maps from Prop to Bool), or makes the points separable. So neither a proof without `apart` nor a reverse form is given. doubledPair does not wall it: its parity is identically false, so the two-claim form holds.

### 7a. potential_set_iff_uniform_form (removes the premise `decided`)

- outcome: **pushed**
- theorems: potential_stable : ¬¬ Potential parityGroup P w v → Potential parityGroup P w v; potential_set_of_uniform_form (c₀ : C) : stable → ∀ E, around → ∃ (A : Type u) P w, ∀ v, X v ↔ Potential parityGroup P w v; potential_set_iff_uniform_form {C : Type u} (c₀ : C) : (∃ (A : Type u) P w, ∀ v, X v ↔ Potential parityGroup P w v) ↔ ((∀ v, ¬¬ X v → X v) ∧ ∃ E, ∀ v₀, X v₀ → ∀ v, X v ↔ ∀ x y, E x y → addParity (v x) (v₀ x) = addParity (v y) (v₀ y)). Its `around` is walled by uniform_form_needs_around (round 2).
- obstacle: none

### 7b. uniform_form_needs_stable (reverse wall)

- outcome: **reverse-wall**
- theorems: uniform_form_needs_stable : (∀ (X : (Unit → Bool) → Prop) (E : Unit → Unit → Prop), around → ∃ (A : Type) P w, ∀ v, X v ↔ Potential parityGroup P w v) → ∀ Q : Prop, ¬¬ Q → Q
- obstacle: none

### 7c. potential_set_needs_point (wall for c₀)

- outcome: **wall**
- theorems: potential_set_needs_point : (∃ X : (Empty → Bool) → Prop, stable ∧ around (empty relation) ∧ ¬ ∃ (A : Type u) P w, ∀ v, X v ↔ Potential parityGroup P w v) ∧ ∃ S : ParitySystem Unit Empty, EvenClosed S () ∧ ¬ ∃ (A : Type u) P w, ∀ v, S.support () v ↔ Potential parityGroup P w v
- obstacle: none

### 8. potential_set_iff_evenClosed (the law on the claims themselves)

- outcome: **pushed**
- theorems: potential_set_iff_evenClosed {K C : Type} (S) (k) (c₀ : C) : (∃ (A : Type) (P : Process C A) w, ∀ v, S.support k v ↔ Potential parityGroup P w v) ↔ EvenClosed S k
- obstacle: none

### 9. The count forms as cases of the law

- outcome: **pushed**
- theorems: def CountedApart; countedApart_of_decidableEq [DecidableEq C]; oddOver_indicator; value_false_of_uncounted; threeCounted_not_evenClosed : Distinct → CountedApart → 3 ≤ countedClaims S k → ¬ EvenClosed S k; evenClosed_iff_counted : Distinct → CountedApart → (EvenClosed S k ↔ countedClaims S k = 0 ∨ = 2); readings_iff_counted_apart; readings_iff_counted_as_case [DecidableEq C]; evenClosed_oddSystem; evenClosed_iff_oddCounted [DecidableEq C]; readings_iff_oddCounted_as_case; potential_set_iff_counted_apart; potential_set_iff_counted_as_case; potential_set_iff_oddCounted_as_case. The older readings_iff_counted, readings_iff_oddCounted, potential_set_iff_counted and potential_set_iff_oddCounted are kept with their own proofs.
- obstacle: none

### 9b. counted_form_iff_separated: the premise CountedApart for every type; round 2: candidate (a) "equality decided among the listed claims" shown not to replace it

- outcome: **pushed**
- theorems: counted_form_iff_separated (statement unchanged; its → half is now one call of separated_of_counted_form). NEW: def ListedDecided S := ∀ x y, x ∈ S.claims → y ∈ S.claims → x = y ∨ ¬ x = y; doubledPair_fst, fst_decided, prod_decided; doubledPair_decided (ne : ¬ x = y) : ListedDecided (doubledPair x y); separated_of_counted_form (h : ∀ K C S, Distinct S.claims → ListedDecided S → ∀ k, (readings over Type, Type) ↔ (countedClaims S k = 0 ∨ countedClaims S k = 2)) (C) (x y : C) : ¬ x = y → ¬ ∀ e : C → Bool, e x = e y. Kept: separated_of_decidableEq [DecidableEq C] : ¬ x = y → ¬ ∀ e, e x = e y.
- obstacle: none. The count form asked only of listings with equality decided among the listed claims already gives the separation principle. So decided equality on the list cannot replace CountedApart for every type, and item 9c bounds the cost below.

### 9c. counted_form_refutes_uniformity strengthened, and the separation principle walled to ¬¬WEM (round 2)

- outcome: **reverse-wall**
- theorems: counted_form_refutes_uniformity: hypothesis WEAKENED to the ListedDecided form of item 9b, so the theorem is stronger: (h) : ¬ ∀ e : Prop → Bool, e False = e True, proved by separated_of_counted_form at Prop. NEW: wem_of_separating (pe : ∀ {a b : Prop}, (a ↔ b) → a = b) {e : Prop → Bool} (ne : ¬ e False = e True) (P : Prop) : ¬P ∨ ¬¬P; counted_form_gives_nn_wem (pe) (h : the ListedDecided count form for every type) : ¬¬ ∀ P : Prop, ¬P ∨ ¬¬P.
- obstacle: none in Lean: propext is a hypothesis `pe` and the module audits with_axioms: {}. That ¬¬WEM has no axiom-free proof is the standard fact that sheaves on ℝ refute it: WEM holds on no nonempty open set, because none is extremally disconnected, and that topos satisfies propext. This is argued, not stated in Lean, and it replaces the earlier sheaf sketch about locally constant maps and the words "status open". The docstrings also say, as argued, that the principle gives no decision principle outright: it holds in every finite Kripke model, where WEM fails at the root of a fork.

## builds

Core, run twice through the queue: cd L/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/six-PAR/joined/overlay Becoming.ConjugatePairing Becoming.WeightedCourses Becoming.SymmetryLadder Becoming.CoarserSteps Becoming.RecurrentCore Becoming.ReturnInReadings. Both runs exited 0 with unclean: [] and no `failed` key. The first followed the Lean edits; the second, final run followed a one-phrase docstring fix to the module head. Audits on the final run: ConjugatePairing 20 theorems / 26 declarations with_axioms {}; WeightedCourses 222 / 284 {} (was 199 / 257); SymmetryLadder 56 / 86 {}; CoarserSteps 30 / 34 {}; RecurrentCore 58 / 67 {}; ReturnInReadings 62 / 76 {}. Logs: /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/six-PAR/core-build-fix2-1.log and core-build-fix2-2.log. No Mathlib-side run was needed, since no Mathlib-side file was touched. The full suite, gate and lake build were deliberately not run, under the lane rules.

## leanRuns

2

## fixRounds

2

## publicNamesChanged

No name was removed or renamed, and no statement was weakened. One statement changed: the hypothesis of counted_form_refutes_uniformity is now the weaker ListedDecided count form, so the theorem is stronger. No other file in the joined tree uses it. counted_form_iff_separated keeps its statement; its → proof is now a call of separated_of_counted_form. New public names: ListedDecided, doubledPair_fst, fst_decided, prod_decided, doubledPair_decided, separated_of_counted_form, wem_of_separating, counted_form_gives_nn_wem, evalLeft, evalRight, sumSide, eq_of_empty_domain, sum_apart, two_form_gives_de_morgan, two_form_gives_wem, exists_mem_of_nn, decided_of_wem, bool_all_stable, evenClosed_two_of_wem, two_form_iff_wem, two_form_of_pair_form, pair_form_gives_wem, uniform_readings_give_solvability, uniform_form_needs_around, even_of_unseparated_needs_closed, nn_interpolate_needs_one, evenClosed_iff_pair_needs_mem.

## doubts

(1) leanRuns counts only this round's 2 runs. The lane's logs show at least 4 earlier core runs (core-build-1, -2, -3, -fix1), so the cumulative total is about 6 or more. (2) The previous report reached me cut off after item 9b's separated_of_decidableEq. I rebuilt the items after that point from the file, so some of their wording may differ from the earlier report. (3) Two premises remain without a Lean wall. One is `stable` of readings_of_uniform_form, which has a Lean reduction to \"every proposition is a solvability\" and a two-world Kripke argument. The other is `apart` of evenClosed_iff_two_apart with `distinct` kept, which is open with a stated reason. (4) Three facts are argued in docstrings and not stated in Lean: sheaves on ℝ refute ¬¬WEM; the separation principle holds in finite Kripke models; and the two-world model refutes the solvability principle. (5) One reader asked for a wall with Quot.sound as its premise. The premise `fe` used here is the constant, empty-domain case of funext, which Lean proves from Quot.sound, so the Quot.sound form follows and is not stated separately. (6) The last reader finding was cut off in the task text. I took it to be about the old \"status open / no route\" wording of counted_form_iff_separated and counted_form_refutes_uniformity, and rewrote both docstrings. (7) A pre-round backup of the file is at /private/tmp/claude-501/-Users-ren-theories/7d49e4fd-011f-44a0-bbfc-8beb76b42ea4/scratchpad/par/WeightedCourses.round2-before.lean.

## Open findings left after two fix rounds

- **[still-short/medium] readings_of_uniform_form (premise `stable`; Lean reduction uniform_readings_give_solvability)**

  `theorem readings_of_uniform_form {C : Type} {X : (C → Bool) → Prop} (stable : ∀ v, ¬ ¬ X v → X v) (E : C → C → Prop) (around : ∀ v₀, X v₀ → ∀ v, X v ↔ ∀ x y, E x y → addParity (v x) (v₀ x) = addParity (v y) (v₀ y)) : ∃ (C' : Type u) (A : Type v) P w ι, ∀ v, X v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)`. The docstring says the premise `stable` is "argued needed, not walled in Lean". The Lean part stops at `uniform_readings_give_solvability`, whose conclusion (`∀ Q, ∃ C' A P w, Q ↔ ∃ φ, Potential parityGroup P w φ`) is not a named principle. That this conclusion fails is prose: a Kripke model on two worlds. I checked the argument and it holds. A potential φ₁ at w₁, composed with the restriction C'(w₀) → C'(w₁), is a potential at w₀, because steps persist and the weights are natural. So the premise really cannot be dropped. Still, there is neither a counterexample nor a reverse wall in Lean, and the brief says a recorded obstacle written as prose is not an end. The main law does not depend on this, since `support_stable` discharges `stable` for parity contexts.

  Proposed: End form: `(∀ (X : (Unit → Bool) → Prop) (E : Unit → Unit → Prop), around → ∃ C' A P w ι, ∀ v, X v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)) → ∀ Q : Prop, ¬¬Q → Q` (or the same with another named principle on the right), or a proof without `stable`. Otherwise keep it recorded as open in the register, as now.

- **[still-short/low] evenClosed_iff_two_apart (premise `apart` with `distinct` kept)**

  `theorem evenClosed_iff_two_apart (S) (distinct : Distinct S.claims) (k) (apart : CountedApart S k) : EvenClosed S k ↔ ((∀ v, S.value k v = false) ∨ ∃ c₁ c₂, c₁ ∈ S.claims ∧ c₂ ∈ S.claims ∧ ∀ v, S.value k v = addParity (v c₁) (v c₂))`. The docstring records it as open whether `apart` is needed when `distinct` is kept. The premise `distinct` is walled: the form without it is the supposition of `two_form_gives_wem`. The premise `apart` has neither a proof without it nor a reverse form. My own check of why this is hard: any instance with three or more distinct counted claims meeting `EvenClosed` already needs two counted claims that no map to Bool separates. That is classically false, so a reverse form would have to derive its principle under anti-separation hypotheses. `doubledPair` gives nothing, as the implementer notes, because its parity is identically false.

  Proposed: End form: either `Distinct S.claims → (EvenClosed S k ↔ Z ∨ Pair)` with no `apart`, or `(fe) → (∀ K C S k, Distinct S.claims → EvenClosed S k → Z ∨ Pair) → P` for a named principle P. Until then, keep it as a register entry, not as prose in the docstring alone.

- **[wall-defective/low] even_of_unseparated_needs_closed (and the module-head pairing with nn_interpolate_needs_one)**

  `theorem even_of_unseparated_needs_closed : ∃ (S : ParitySystem Unit Unit) (d : Unit → Bool), (∀ x y, x ∈ S.claims → y ∈ S.claims → (∀ e, S.value () e = false → e x = e y) → d x = d y) ∧ ¬ S.value () d = false`. The witness is `⟨[()], fun _ _ => true, fun _ => false⟩` with `d = const true`. It breaks only the first clause of `EvenClosed` (the all-`true` assignment is odd). The conjunction clause `EvenClosed.2` holds there, since `false && x = false`. That first clause is the same premise that `nn_interpolate_needs_one` walls (`one`). The module head says "the closure and the constant `true` are needed, `even_of_unseparated_needs_closed`, `nn_interpolate_needs_one`", which reads as two different premises walled. In fact the conjunction half (`closed.2` here, `conj` in `nn_interpolate`) has no wall.

  Proposed: Add a witness for the conjunction clause. Use four distinct listed claims of a type with decided equality, all counted, even parity required. The all-`true` assignment is even, so `EvenClosed.1` holds. `d` is the indicator of one claim, which is odd. Any two distinct listed claims are separated by an even two-claim indicator, so `respects` holds. Otherwise reword the head and docstring to say the all-`true` clause is needed.

- **[still-short/medium] readings_of_uniform_form (premise `stable`); uniform_readings_give_solvability**

  `theorem readings_of_uniform_form {C : Type} {X} (stable : ∀ v, ¬ ¬ X v → X v) (E) (around : …) : ∃ (C' : Type u) (A : Type v) P w ι, ∀ v, X v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)`. `stable` has no wall in Lean. The Lean part stops at `uniform_readings_give_solvability (h : no-stable form on Unit) (Q : Prop) : ∃ C' A P w, Q ↔ ∃ φ, Potential parityGroup P w φ` (call it SOLV), which is not a named principle. That the premise is needed is argued in prose: a two-world Kripke model w₀ < w₁ with Q forced only at w₁. I checked the argument in presheaf semantics and it holds. φ₁ ∘ (C'(w₀) → C'(w₁)) is a natural element of C' → Bool at w₀. Steps persist upward and Bool is constant, so the Potential equations hold at w₀. It also works on any rooted frame with a top world. Two observations for the end. (1) On Unit, `around` forces X to be constant (X v₀ → ∀ v, X v), so the no-stable form at Unit is exactly SOLV. The converse needs only a fresh isolated point added to C' for ι. (2) An unverified check of my own on the fork w₀ < w₁, w₀ < w₂ finds every one of the five sieves at w₀ realized as a solvability (for {w₁,w₂}, two points with step weight 0 at w₁ only and weight 1 at w₂ only). So SOLV seems to hold there while WEM fails, and this reduction may admit no reverse wall to WEM or DNE. The docstrings label all of this as argued, which is honest, but under the brief prose is not an end.

  Proposed: End form: a Lean `uniform_readings_iff_solvability` (the no-stable form at Unit ↔ SOLV, an exact reduction), with SOLV's refutation in rooted frames with a top filed in the register as argued. Otherwise a Lean reverse wall from the no-stable form, at some C, to a named non-constructive principle.

- **[still-short/medium] evenClosed_iff_two_apart (premise `apart`, with `distinct` kept)**

  `theorem evenClosed_iff_two_apart (S) (distinct : Distinct S.claims) (k) (apart : CountedApart S k) : EvenClosed S k ↔ (Z ∨ Pair)`. `distinct` has a reverse wall: dropping it gives exactly the supposition of `two_form_gives_wem`, so WEM given `fe`. I checked this. The fourClaims points on (A → Bool) ⊕ (B → Bool) meet CountedApart (`sum_apart`) and EvenClosed, and fail Distinct exactly where ¬A or ¬B. `apart` with `distinct` kept is only described as open in the docstring and module head. No proof without it and no reverse form is given. My own analysis agrees that it is hard. With n ≥ 4 distinct counted claims, the form without `apart` asks for a choice from ¬¬(p~q ∨ r~s) among provably distinct points. Any Lean reverse form needs points whose inseparability depends on a proposition, such as False/True in Prop, which is classically refutable. A sheaf model with p~q holding on one open and r~s on a disjoint dense open seems likely to refute the form, but that is unchecked.

  Proposed: End form: evenClosed_iff_two_apart proved without `apart`, or a Lean theorem (∀ K C S k, Distinct S.claims → EvenClosed S k → Z ∨ Pair) → P for a named principle P (possibly under a uniformity premise on Prop → Bool). Failing that, a register entry for the argued sheaf countermodel.

- **[still-short/low] nn_interpolate, nn_indicator, evenClosed_uniform_form, evenClosed_of_readingClosed, threeCounted_not_evenClosed, even_of_unseparated (premises with no wall)**

  Premises of the new theorems with no wall in Lean:
- nn_interpolate: `add`, `conj` and `resp`. `zero` follows from `one` and `add` and is kept as a premise.
- nn_indicator: `one`, `conj`, `shift` and the separation hypothesis.
- even_of_unseparated: `respects`.
- evenClosed_uniform_form: `closed`.
- evenClosed_of_readingClosed: `closed`.
- threeCounted_not_evenClosed: `three`.
- member_of_guarded (helper): `stable`, `around`, `edge`, `hidden`.
- wem_of_separating: `pe`.
- sum_apart and the `fe`-taking theorems: `fe` (true in all intended models).
Cheap witnesses:
- `add` of nn_interpolate: B s := (s true = true → s false = true) on Bool, u = ind{true}, M = [false, true]. B has both constants and is &&-closed, but ind{false} + const true ∉ B, and no member matches u.
- `closed` of evenClosed_uniform_form: one counted claim with odd parity. v₀ = const true, and the right side holds for every v on Unit, yet const false is no possibility.

  Proposed: Add one-line walls for nn_interpolate `add` and `conj` and for evenClosed_uniform_form `closed`, and drop `zero` from nn_interpolate or say in the statement that it is derivable. List the rest as premises whose necessity is the content of the theorem.

- **[still-short/medium] evenClosed_iff_two_apart (item 6b: the premise `apart` with `distinct` kept)**

  `theorem evenClosed_iff_two_apart {K C : Type} (S : ParitySystem K C) (distinct : Distinct S.claims) (k : K) (apart : CountedApart S k) : EvenClosed S k ↔ ((∀ v, S.value k v = false) ∨ ∃ c₁ c₂, c₁ ∈ S.claims ∧ c₂ ∈ S.claims ∧ ∀ v, S.value k v = addParity (v c₁) (v c₂))`. The docstring and module head say whether `apart` is needed with `distinct` kept "is open", and "Neither a proof without `apart` nor a reverse form is given." That is a prose obstacle, so by the brief it is not an end. The obstacle the report gives is that every route needs a classically refuted uniformity of maps from Prop to Bool. The same double-negation case split that `counted_form_gives_nn_wem` already uses removes it. Assume the distinct-only form `h`, a type C, points `ne : ¬ x = y`, and `all : ∀ e : C → Bool, e x = e y`. Take the four points (x, .inl fun _ => false), (y, .inl fun _ => true), (x, .inr fun _ => false), (y, .inr fun _ => true) of `C × ((A → Bool) ⊕ (B → Bool))`. (1) They are pairwise distinct with no premise, by the first component (x ≠ y) or the side. (2) `¬A` makes the first two inseparable (`fe` and `all` at `fun c => e (c, .inl f)`), and `¬B` does the same for the last two, so `¬(A ∧ B)` gives the doubly negated disjunction. (3) `fourClaims` then meets the closure condition, by the `closed` proof of `two_form_gives_pair_choice`, which does not use `apart`. (4) The chosen pair is decoded by `evalRight b ∘ Prod.snd`, `evalLeft a ∘ Prod.snd` and `sumSide ∘ Prod.snd`, as in `two_form_gives_de_morgan`. This gives WEM. At C := Prop, x := False, y := True, from `¬WEM` the function `all` follows by `wem_of_separating`, and that gives a contradiction.

  Proposed: End form, looks in reach: `theorem two_form_distinct_gives_nn_wem (pe : ∀ {a b : Prop}, (a ↔ b) → a = b) (fe : ∀ A : Prop, ¬ A → (fun _ : A => false) = fun _ => true) (h : ∀ (K C : Type) (S : ParitySystem K C) (k : K), Distinct S.claims → EvenClosed S k → (∀ v, S.value k v = false) ∨ ∃ c₁ c₂, c₁ ∈ S.claims ∧ c₂ ∈ S.claims ∧ ∀ v, S.value k v = addParity (v c₁) (v c₂)) : ¬ ¬ ∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q`. It goes through `(fe) (h) {C : Type} {x y : C} (ne : ¬ x = y) (all : ∀ e : C → Bool, e x = e y) : ∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q`. Beside it, the separation principle implies `h` (sep gives CountedApart, as in the second half of `counted_form_iff_separated`, then `evenClosed_iff_two_apart`). WEM outright cannot follow, since sep holds in finite Kripke models (argued), so ¬¬WEM is the end. Replace the "open" prose.

- **[still-short/low] readings_of_uniform_form / uniform_readings_give_solvability (item 4: premise `stable`)**

  `theorem readings_of_uniform_form {C : Type} {X : (C → Bool) → Prop} (stable : ∀ v, ¬ ¬ X v → X v) (E : C → C → Prop) (around : …) : ∃ (C' : Type u) (A : Type v) P w ι, ∀ v, X v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)`. Its premise `stable` is "argued needed, not walled". In Lean the argument ends at `uniform_readings_give_solvability`: every Q is the solvability of a two-valued system (SOLV). Why this is not an end: SOLV implies neither WEM nor DNE. It holds (argued) in the three-world fork w₀ < w₁, w₂, where both fail at the root, because every upset there is a solvability. ∅ is a weight-true self-loop. {w₁} is a weight-true self-loop whose label exists only at w₂. {w₁,w₂} is two parallel steps a→b of weight false (label only at w₁) and weight true (label only at w₂), which no family over w₀ satisfies. The top is the empty system. So no wall to a named decision principle is reachable, and the current docstring does not say so. The main law does not depend on this premise (`support_stable`).

  Proposed: State in the docstring that the reduction is the Lean end and that SOLV gives no WEM or DNE (fork, argued). Optionally put the two-world argument into one Lean premise: `(h : the form without stable) (ss : ∀ (C' : Type u) (A : Type v) (P : Process C' A) (w : C' → A → Bool), ¬ ¬ (∃ φ, Potential parityGroup P w φ) → ∃ φ, Potential parityGroup P w φ) : ∀ Q : Prop, ¬ ¬ Q → Q`. This is in reach and trivial from the reduction. `ss` holds in the two-world chain.

- **[still-short/low] nn_interpolate, even_of_unseparated_needs_closed**

  `theorem nn_interpolate {C : Type} {B} (zero : B (fun _ => false)) (one : B (fun _ => true)) (add : …) (conj : …) (u) : ∀ M, … → ¬ ¬ ∃ T, B T ∧ ∀ x, x ∈ M → T x = u x` keeps a premise its own docstring calls redundant: "`zero` follows from `one` and `add`". The necessity of `add` and `conj` is not walled. `even_of_unseparated_needs_closed` refutes only the first conjunct of `EvenClosed` (the all-`true` assignment is odd on one claim). Nothing shows the conjunction half is needed.

  Proposed: Drop `zero` from `nn_interpolate`: it is `add` at `one`, `one` with `addParity_self`. Add `even_of_unseparated_needs_conj`: four claims of `Bool × Bool`, all counted, even parity. The all-true value is false. Any two different claims are separated by an even pair indicator, so the indicator of one claim meets `respects`, yet it is odd. In reach.
