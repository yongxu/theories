# Row MP6, piece 1: a universal member in the axiom-free core, and halting as a call of the kernel's diagonal

*Scout report, read-only, 30 November 2026. AI-written. Nothing was built and nothing in the repository was edited.*

`L` = `experiments/integrated-correction/general-framework/generative-basis/lean`.

**In short.** The halting obstruction needs no new model of computation. It is `Kernel.Diagonal.claims_gap` read at the predicate "member `e` halts on input `x`". That holds for **every** family, with no premise. The decider form and the universal member's form follow by short calls under explicit closure premises. Design B (a real self-interpreter) is out of reach in one session. Design A is in reach as a variant I call **A′**: it runs on numbers directly and has no inductive `Code` and no total `decode`. A′ adds two things to `toy`: universality under `word''` (so `chaitin_limit_word''` holds for a core family with nothing left open), and closure under the schemes, which makes the halting theorems non-vacuous in the core. The record must say plainly that its universal member is a primitive.

---

## 1. What exists already

All statements below were read in full unless marked *(docstring only)*.

### `L/becoming/Becoming/Kernel/Diagonal.lean` (core, `Init` + `Prelude`)
- l.34 `def Says (same : B → B → Prop) (ψ : A → A → B) (g : A → B) : Prop := ∃ a, ∀ x, same (ψ a x) (g x)`
- l.38 `def gap (f : B → B) (ψ : A → A → B) (x : A) : B := f (ψ x x)`
- l.42 `def Moves (same : B → B → Prop) (f : B → B) : Prop := ∀ b, ¬ same b (f b)`
- l.46 `theorem gap_unsaid {same : B → B → Prop} {f : B → B} (moves : Moves same f) (ψ : A → A → B) : ¬ Says same ψ (gap f ψ)`
- l.52 `theorem fixed_of_complete {same : B → B → Prop} (ψ : A → A → B) (all : ∀ g, Says same ψ g) (f : B → B) : ∃ b, same b (f b)`
- l.68 `theorem moves_not : Moves Iff Not`
- l.74 `theorem claims_incomplete (ψ : A → A → Prop) : ¬ ∀ g : A → Prop, Says Iff ψ g`
- l.79 `theorem claims_gap (ψ : A → A → Prop) : ¬ Says Iff ψ (fun x => ¬ ψ x x)` (proof: `gap_unsaid moves_not ψ`)
- `Becoming.Diagonal` (`Becoming/Diagonal.lean` l.68–105) re-exports these under `Becoming.Diagonal.*` and adds `Unfolds`, `stock_unheld`, the completion runs, and `Frame.self_incomplete`. *(module list and statement heads read)*

### Cases of the kernel's diagonal by proof term, to copy the manner of
1. `Becoming/WorldRepresentation.lean` l.518:
   `theorem Diagonal.no_injection_of_predicates (i : (Nat → Prop) → Nat) : ¬ ∀ A B, i A = i B → A = B`
   The proof is `fun inj => Diagonal.claims_incomplete (fun n m => ∃ B, i B = n ∧ B m) (fun g => ⟨i g, …⟩)`. It builds the witness family and hands it to the kernel.
2. `Becoming/LobDerivability.lean` l.104 and l.111: a `Moves` lemma first, then one call.
   `theorem lob_moves (D : Derivability imp box Prov) {P : Sen} (trust : Prov (imp (box P) P)) (unproved : ¬ Prov P) : Kernel.Diagonal.Moves (ProvEq imp Prov) (fun s => imp (box s) P)`
   `theorem diagonal_unrepresentable … : ¬ Kernel.Diagonal.Says (ProvEq imp Prov) sub (Kernel.Diagonal.gap (fun s => imp (box s) P) sub) := Kernel.Diagonal.gap_unsaid (lob_moves D trust unproved) sub`
   **This is the pattern piece 1 should copy.**
3. `Becoming/Undecided.lean` l.744: `theorem incomplete {A : Type u} (ψ : A → A → Value) : ¬ ∀ g, Diagonal.Says Eq ψ g` (by `Diagonal.fixed_of_complete ψ all rotate` and `rotate_moves`).
4. Also `OpenOntology/Core.lean` l.1068 (`claims_gap vocab`, twice) and `ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean` l.672 (`Diagonal.gap_unsaid hMoves ψ`).

Every importer of `Kernel.Diagonal` that a grep for `Kernel.Diagonal|gap_unsaid|claims_gap|fixed_of_complete|claims_incomplete` found was read: `Becoming.lean`, `Diagonal`, `Undecided`, `WorldRepresentation`, `ReflexivePrediction` (docstring only), `LobDerivability`, `OpenOntology/Core`, `ReflectiveCaptureAndOpenFuture`, and `history/…/DiagonalRuns` (history, not read). **None of them is about computation, fuelled runs or halting.**

### `L/becoming/Becoming/DescriptionComplexity.lean` (core, read in full)
- l.81 `def size : Nat → Nat`; l.129 `theorem size_le_iff {w k : Nat} : size w ≤ k ↔ w < 2 ^ k`
- l.234 `abbrev Family := Nat → Nat → Nat → Option Nat`
- l.237 `def FuelMonotone (run : Family) : Prop := ∀ e w f x, run e w f = some x → run e w (f + 1) = some x`
- l.241 `def Computes (run : Family) (e w x : Nat) : Prop := ∃ f, run e w f = some x`
- l.246 `def Universal (run : Family) (U : Nat) (pair : Nat → Nat → Nat) : Prop := ∀ e w x, Computes run U (pair e w) x ↔ Computes run e w x`
- l.251 `def Described (run : Family) (e k x : Nat) : Prop := ∃ w, size w ≤ k ∧ Computes run e w x`
- l.255 `theorem none_ne_some {x : Nat} : (none : Option Nat) ≠ some x`
- l.257 `theorem more_fuel {run : Family} (mono : FuelMonotone run) {e w f x : Nat} (h : run e w f = some x) : ∀ d, run e w (f + d) = some x`
- l.264 `theorem computes_unique {run : Family} (mono : FuelMonotone run) {e w x x' : Nat} : Computes run e w x → Computes run e w x' → x = x'`
- l.311 `def Sound (run : Family) (U s : Nat) : Prop := ∀ n x, Computes run s n x → ¬ Described run U n x`
- l.317 `silent_where_room`, l.351 `chaitin_limit`, l.357 `chaitin_limit_word`, l.364 `chaitin_limit_word'`, l.381 `no_certifier_without_bound`
- **The toy family.** l.395 `half`; l.414 `def split : Nat → Nat → Nat × Nat` (fuel is the first argument); l.419 `theorem split_word : ∀ (e w f : Nat), e < f → split f (word e w) = (e, w)`. Then:
  - l.434 `def toyStep (rest : Nat → Nat → Option Nat) : Nat → Nat → Option Nat | 0, v => rest (split v v).1 (split v v).2 | 1, w => some w | e + 2, _ => some e`
  - l.440 `def toyRun : Nat → Nat → Nat → Option Nat | 0, _, _ => none | f + 1, e, w => toyStep (toyRun f) e w`
  - l.445 `def toy : Family := fun e w f => toyRun f e w`
  - l.453 `toy_mono : FuelMonotone toy`; l.457 `toy_universal : Universal toy 0 word`

  **Manner:** structural recursion on fuel only. The step takes the previous-fuel function `rest`, and every call inside the step goes to `rest`, so the fuel drops by one at every call. The proofs use `match`, `Eq.subst` with explicit motive, and `absurd … none_ne_some`. Index 0 of `toy` is universal **by construction**: it is a primitive that decodes a word and runs the member that word names.
- l.517–527 `wall`: a second fuelled family in the same manner. A third would follow the same template.

Apart from `toy` and `wall`, the core has no fuelled interpreter (not found in what was read). A grep for `fuel` over the core found the word in about 40 modules. The candidates opened were `Countdown` (a `CountedWork` structure, not an evaluator), `Grammar` (the word `fuel` is a flame's fuel) and `TreeSearch`. A grep for `^inductive` naming code, term, expression or program found only `CodeAcquisition.Expr` (two atoms, `join` and `twice`; no self-reference) and `DoubleKernel` terms.

### `L/becoming/Becoming/DescriptionPairing.lean` (core, read in full)
- l.29 `def word'' (e w : Nat) : Nat := word' (size e) (w * 2 ^ size e + e)`
- l.33 `theorem word''_overhead : Overhead word'' (fun e => size e + 2 * size (size e) + 1)`
- l.49 `def readBlock (width v : Nat) : Nat × Nat` (by `/` and `-`); l.55 `theorem readBlock_pack {width e : Nat} (fits : e < 2 ^ width) (w : Nat) : readBlock width (w * 2 ^ width + e) = (e, w)`
- l.63 `def readWord' (v : Nat) : Nat × Nat`; l.68 `theorem readWord'_word' (e w : Nat) : readWord' (word' e w) = (e, w)`
- l.74 `def readWord'' (v : Nat) : Nat × Nat`; l.79 `theorem readWord''_word'' (e w : Nat) : readWord'' (word'' e w) = (e, w)`
- l.85 `theorem word''_inj {e w e' w' : Nat} (h : word'' e w = word'' e' w') : e = e' ∧ w = w'`
- l.137 `theorem chaitin_limit_word'' {run : Family} {U s n : Nat} (univ : Universal run U word'') (sound : Sound run U s) (big : let h := size s + 2 * size (size s) + 1; h + size h + 1 ≤ n) (x : Nat) : ¬ Computes run s n x`
- l.320 `no_constant_index_allowance`

These decoders are total and work on all of `Nat`. They are what a number-level design needs; nothing like `Nat.pair`/`unpair` exists in the core beyond them (not found in what was read). This module already uses `rw`, `calc` and `obtain` inside the core.

### Other core modules swept
- `Becoming/Undecided.lean` (header and l.700–750 read): three-valued revision. It is not about computation.
- `Becoming/LobFrame.lean` (header read): frame correspondence for Löb's axiom. It is not about computation.
- `Becoming/Unfolding.lean` (header read): process and world splits. Nothing on halting.
- `Becoming/ShortDescriptions.lean` (header read; l.454 `UndescribedBySearchAt`, l.471 `search_not_all_described`): descriptions found by search are calibrated against `LLPO`. It has no universal member and no halting.
- `Becoming/ReadingSchedule.lean` (header read): pinwheel scheduling. Not relevant beyond `kraft_reads`.
- `Becoming/Change.lean` l.361 `def LPO : Prop := ∀ s : Nat → Bool, (∃ n, s n = true) ∨ ∀ n, s n = false`; `Becoming/Likeness.lean` l.1631 `def LLPO`. These matter here only as a scope note: deciding "halts within some fuel" for a decided fuel test is exactly an instance of `LPO`. The theorems below need neither principle.
- A grep for `halt` across the core found only `Witnesses.halted` (a process with no steps), constructor-theory wording in `Tasks`, and a configuration named `halts` in `Likeness`. **No statement about the halting of a member of a numbered family exists in the core** (not found in what was read).

### Mathlib side
- `L/description-complexity/KolmogorovCodes.lean` (read in full). `codeRun : Family := fun e w fuel => Code.evaln fuel (ofNat Code e) w`. It proves `codeRun_mono : FuelMonotone codeRun` and `computes_iff_eval : Computes codeRun e w x ↔ x ∈ (ofNat Code e).eval w`. It shows that `index_partrec` and `every_partrec_has_index` make the family exactly the partial recursive functions. `exists_universal_of (hp : Primrec₂ pair) (inj : …) : ∃ U, Universal codeRun U pair` builds a universal member through `decodeRun`: `Nat.rfind` searches for the pair `k` with `pair k.unpair.1 k.unpair.2 = v`, then runs `Code.eval`. It is partial recursive by `Partrec.rfind` and `Code.eval_part`, and `Code.exists_code` gives the code. **The universal member is Mathlib's `eval_part`, which rests on Mathlib's primitive recursiveness of `evaln`; the file itself does no interpreter work.** The rest of the file covers `K` (classical, `Nat.find`), `K_invariance`, `K_invariant` and `chaitin_K*`.
- `L/description-complexity/KolmogorovPairing.lean` (read in full): `primrec_word''`, `exists_universal_word'' : ∃ U, Universal codeRun U word''`, `chaitin_K_word''`, `chaitin_K_word''_closed`.
- Mathlib itself (`.lake/packages/mathlib/Mathlib/Computability/Halting.lean`, theorem names grepped): `rice`, `rice₂`, `halting_problem_re (n)`, `halting_problem (n) : ¬ComputablePred fun c => (eval c n).Dom`, `halting_problem_not_re (n)`. These are proved through Rice and `Code.fixed_point`, and they fix the input `n`. The diagonal set `x ↦ (eval x x).Dom` over code numbers is not stated there (not found by name grep). Nothing in `L` uses `halting_problem` or `ComputablePred` for this purpose (grep).

### Records (read: `statement`, `does_not_show`, `next_delta`)
- `readings-within-what-they-read.json`, does_not_show: *"Gödel's incompleteness and the halting problem lie outside its laws: arithmetic coding and provability are not stated."* **Piece 1 answers the halting half of this.**
- `sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead.json`, does_not_show (scope): *"In the core no family is shown to run every computable function … and no family with a member universal under word' is built"*. A′ answers the second half for `word''`, and only in part for the first: it gives closure under the schemes, not "every computable function".
- `sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms.json`, does_not_show: *"In the core, universality under word'' is a premise"*. A′ discharges it for one core family.
- `partial-recursive-codes-have-a-universal-member-*.json` (both): their does_not_show and next_delta items concern a formal theory's enumeration, the least threshold, and prefix-free complexity. **This piece does not answer them.**
- `short-descriptions-by-counting.json`: does_not_show says *"No universal machine is built here …"*. This is superseded already by `DescriptionComplexity`; nothing new for piece 1.
- `self-reference-does-not-certify-itself.json`: a type-carrying fragment (`Generative.ReflectiveIdentity`). Not related to halting; nothing for piece 1.

### Homes
The description-complexity paragraphs are in `theories/becoming/chapters/03-KNOWING.md` §6 (理: lumping, which begins at l.248). They are the anchors `r-short-descriptions-by-counting` (l.293), `r-sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead` (l.296), `r-partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead` (l.299), `r-sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms` (l.302), `r-partial-recursive-codes-have-a-universal-member-under-the-length-first-pairing` (l.305) and `r-prefix-free-words-weigh-at-most-one-and-one-schedule-reads-them` (l.308). The diagonal's home is in the same section: `r-readings-within-what-they-read` (l.352), with `r-self-trust-only-for-what-is-proved` (l.358) beside it.

---

## 2. The candidate targets, judged

Write `Halts run e x := ∃ y, Computes run e x y` (member `e` halts on input `x`).

### 2a. The base case is the kernel verbatim and needs no premise
`¬ ∃ g, ∀ x, Halts run g x ↔ ¬ Halts run x x` is, by definition, `Kernel.Diagonal.claims_gap (fun e x => Halts run e x)`. **It holds for every `run : Family` and needs no premise at all, not even `FuelMonotone`.** In words: the set of `x` on which member `x` does not halt is the halting set of no member. This is the semi-decision form of the diagonal halting problem, stated in the family's own terms. A one-line theorem; it is the join.

### 2b. The brief's decider theorem: true, but it can be stated more cleanly
The brief's form: premise `∀ d, ∃ g, ∀ x, Halts run g x ↔ Computes run d x 0`; conclusion `¬ ∃ d, ∀ x, (Computes run d x 0 ∨ Computes run d x 1) ∧ (Computes run d x 1 ↔ Halts run x x)`.

**True with `FuelMonotone`.** Take `g` for `d`. Then `Halts g x ↔ Computes d x 0`. Next, `Computes d x 0 ↔ ¬ Halts x x`:
- (→) If also `Halts x x`, then `Computes d x 1`, and `computes_unique` gives `0 = 1`.
- (←) `¬ Halts x x` gives `¬ Computes d x 1`, so the disjunction yields `Computes d x 0`.

So `⟨g, …⟩ : Says Iff Halts (fun x => ¬ Halts x x)`, which contradicts 2a. **The proof calls 2a, that is, `claims_gap`.** It is constructive.

**Cleaner and stronger form.** Under the same closure premise, the conclusion `¬ ∃ d, ∀ x, Computes run d x 0 ↔ ¬ Halts run x x` needs **no `FuelMonotone` and no totality**: no member outputs `0` exactly where the diagonal does not halt. The brief's 0/1 decider is then a corollary, and `FuelMonotone` is used only there, for the 0-or-1 uniqueness. The minimal premise is the closure "a gate after `d`". It is needed: see the wall in 3.

### 2c. The universal member's halting: true
Premises:
- `Universal run U pair`;
- a member `δ` with `∀ x y, Computes run δ x y ↔ y = pair x x`;
- closure under composition: `∀ a b, ∃ c, ∀ x z, Computes run c x z ↔ ∃ y, Computes run b x y ∧ Computes run a y z`.

From a decider `d` of `v ↦ Halts run U v` you get `d' = d ∘ δ`. By universality, `Halts U (pair x x) ↔ Halts x x`, so `d'` decides the diagonal, and 2b applies. The cleaner way to state it is with a single premise, so that it does not need composition in general: `∀ d, ∃ d', ∀ x y, Computes run d' x y ↔ Computes run d (pair x x) y` (the "diagonal precomposition" premise). **Its proof calls 2b.** One caution: in this direction it uses only the `mp` half of `Universal`'s iff for `Halts U (pair x x) → Halts x x`, and the `mpr` half for the converse. Both halves are needed, because the decider's spec is an iff.

### 2d. The total-function form through `gap_unsaid` with `same := Eq`, `f := Nat.succ`: true, and with lighter premises than the Prop forms
- Abstract: `Kernel.Diagonal.gap_unsaid succ_moves ψ : ¬ ∃ a, ∀ x, ψ a x = ψ x x + 1` for any `ψ : Nat → Nat → Nat`. Here `succ_moves : Kernel.Diagonal.Moves Eq Nat.succ`, from `Becoming.succ_ne_self` (Prelude l.181: `theorem succ_ne_self (n : Nat) : n + 1 ≠ n`), with the equation flipped. On its own this is the kernel verbatim, so it is not worth stating; its content appears in an instance.
- **Instance, a universal member has no total table.** Premises: `FuelMonotone run`, `Universal run U pair` (**only `mpr`**), and the one-directional closure `∀ x y, Computes run U (pair x x) y → Computes run g x (y + 1)` for some `g`. Conclusion: `¬ ∃ T : Nat → Nat → Nat, ∀ e x, Computes run U (pair e x) (T e x)`. Proof: `T g x = T x x + 1`, by universality and uniqueness, is `Says Eq T (gap succ T)`, which contradicts `gap_unsaid`. **A call of `gap_unsaid`, in the manner of `LobDerivability.diagonal_unrepresentable`.**
- **A sharper form, the universal member diverges at an exhibited word.** Under the same premises, `¬ Halts run U (pair g g)`. If `U` computes `y` there, then `g` computes `y + 1` on `g`, so `U` computes `y + 1` there, and uniqueness gives `y = y + 1`. This is the kernel's `Moves Eq succ` applied at one point. It is **constructively stronger** than the table form: a table needs data `T`, and from `∀ v, ∃ y, …` Lean cannot form `T` without `Classical.choice`. So "¬ total" in the `∀∃` sense follows from the pointwise form and **not** from the table form.

  The tension with "a call of the diagonal, not proved again" is this. The pointwise form calls `Moves` (that is, `succ_ne_self`), not `gap_unsaid`. `gap_unsaid`'s own proof *is* `moves (ψ a a) (h a)`, so this is the same step at the point `a = x = g`, not a second proof of it. I recommend stating both:
  - `no_total_table`, as the join, by `gap_unsaid`;
  - `diverges_at`, as the sharp form, citing `succ_moves`.

  Then let the freeze decide whether `no_total_table` is kept or derived from `diverges_at`. If it is derived, it is no longer a call of `gap_unsaid`.

### 2e. Is any of this already proved? No (in what was read)
Nothing in the core, the periphery folders grepped, or the records states the halting of a member of a numbered family. Mathlib's `halting_problem` is for a fixed input and goes through Rice. It is a different statement (2f).

### 2f. Which forms apply on the Mathlib side to `codeRun`
All of them, once the closure premises are met for `codeRun`. Each premise is a short `Partrec` argument through `Code.exists_code`:
- the gate `x ↦ if x = 0 then 0 else ⊥`;
- the diagonal word `x ↦ word'' x x` (`primrec_word''`);
- `succ ∘ eval U ∘ (x ↦ word'' x x)` (`Code.eval_part` composed).

The instances would say:
- (i) no code outputs `0` exactly where code `x` does not halt on `x`; no code decides `x ↦ (eval x x).Dom`. This is a diagonal form, distinct from Mathlib's fixed-input `halting_problem` and in the same territory as `halting_problem_not_re`.
- (ii) the universal code `U` of `exists_universal_word''`, and **every** code universal under `word''`, diverges at an exhibited word. That is new as a statement and cheap.

Mathlib-side cost is about 60–100 lines in one new periphery file. It can only be a separate lane, and it is optional. One risk: `Code.exists_code` gives `eval c = f`, and the gate needs `Part` reasoning (`Part.bind`, `Part.mem_some_iff`), which is routine with `simp`.

---

## 3. Better forms, exact conditions and walls

**The proposed abstract layer.** These go in one small core module, about 120 lines with the walls. All are calls of the kernel, and the instances follow from them.
1. `halts_gap (run) : ¬ ∃ g, ∀ x, Halts run g x ↔ ¬ Halts run x x`, which is `Kernel.Diagonal.claims_gap _`. No premise.
2. `no_zero_set_of_unhalted (gate : ∀ d, ∃ g, ∀ x, Halts run g x ↔ Computes run d x 0) : ¬ ∃ d, ∀ x, Computes run d x 0 ↔ ¬ Halts run x x`. It calls 1.
3. `no_halting_decider (mono : FuelMonotone run) (gate : …) : ¬ ∃ d, ∀ x, (Computes run d x 0 ∨ Computes run d x 1) ∧ (Computes run d x 1 ↔ Halts run x x)`. It calls 2.
4. `no_universal_halting_decider (mono) (gate) (univ : Universal run U pair) (diag : ∀ d, ∃ d', ∀ x y, Computes run d' x y ↔ Computes run d (pair x x) y) : ¬ ∃ d, ∀ v, (Computes run d v 0 ∨ Computes run d v 1) ∧ (Computes run d v 1 ↔ Halts run U v)`. It calls 3.
5. `universal_no_total_table (mono) (univ) (succAfter : ∃ g, ∀ x y, Computes run U (pair x x) y → Computes run g x (y + 1)) : ¬ ∃ T : Nat → Nat → Nat, ∀ e x, Computes run U (pair e x) (T e x)`. It calls `gap_unsaid` with `succ_moves`.
6. `universal_diverges_at (mono) (univ) {g} (hg : ∀ x y, Computes run U (pair x x) y → Computes run g x (y + 1)) : ¬ Halts run U (pair g g)`. It is the pointwise `Moves Eq succ`.

Only `univ.mpr` is used in 5 and 6. The implementer should state those premises as the `mpr` half, so that it is visible that half of universality suffices.

**Walls.** Each is a witness that a premise is needed.
- **The gate premise is needed in 2–4.** The constant family `fun e _ _ => some e` is `FuelMonotone`, and every member halts everywhere. Member `1` outputs `1` everywhere, so it decides the diagonal halting set, which is everything. This is about 10 lines.
- **`succAfter` is needed in 5 and 6.** The family `fun _ _ _ => some 0` is `FuelMonotone`, and `0` is universal under any pairing, because every member computes `0` everywhere. It has the total table `T := fun _ _ => 0` and halts everywhere. This is about 10 lines.
- **`FuelMonotone` is needed in 3 (not in 2).** A non-monotone family can give `d` both 0 and 1 on one input. A three-member witness is possible, but it is low value; I suggest stating that 2 needs no `FuelMonotone` and leaving it there.

**A join in the other direction (optional).** `DescriptionComplexity`'s `no_certifier_without_bound` and form 6 both say what a universal member cannot do: Berry's argument against certifying beyond the certifier's size, and the diagonal against total tables. They are two different obstructions, not one theorem. **No proof term joins them** (I looked for one and found none). They belong side by side in the home, not folded together.

---

## 4. The designs

### Design A as written (an inductive `Code` with `self`, `encode`, and a total `decode`)
**Attack.** A total `decode : Nat → Code` with `decode (encode c) = c` needs recursion on the number with children smaller than the parent. In the core that means either well-founded recursion, which risks `propext` through `decreasing_by`, or fuel equal to the number, as `split` does. Fuel equal to the number then needs a lemma that every child's code is below its parent's. That is avoidable work. The evaluator needs no `Code` at all.

### Design A′ (recommended): a family on numbers, an index read as a tag and two children, fuel driving all recursion
- **Index form.** `mk t a b := word'' a b * 2 ^ 4 + t` for `t < 16`. The step reads `(t, p) := readBlock 4 e` and `(a, b) := readWord'' p`. Every number is a member, because both decoders are total. Children need not be smaller than the parent, since fuel drives the recursion. Decoding uses only `readBlock_pack` and `readWord''_word''`, both stock.
- **Step.** Uniform fuel, as in `toyStep`: every inner call goes to `rest`. Inputs that need two arguments are read by `readWord''`. Tags:
  - `zero`: gives 0.
  - `succ`.
  - `id`.
  - `left`, `right`: the parts of `readWord'' w`.
  - `pair a b`: `word''` of the two outputs.
  - `comp a b`: `b`, then `a`.
  - `search a`: on input `word'' x k`, run `a` on `word'' x k`; output `k` if that gives 0, else call **its own index** on `word'' x (k + 1)`.
  - `prec a b`: optional, see below.
  - `self`: on `v`, `rest (readWord'' v).1 (readWord'' v).2`.

  The step receives its own index `e`, so `search` and `prec` recurse through `rest e …`. In the code, write the zero test as a `match r with | 0 => … | _ + 1 => …`, not an `if`.
- **What it proves.**
  - `FuelMonotone`.
  - `Universal run (mk self 0 0) word''`, in the manner of `toy_universal`. So `chaitin_limit_word''` holds for a core family with only `Sound` left as premise.
  - Closure lemmas, each an iff on `Computes`: zero, succ, id, left, right, pair, comp and search, and prec if included.
  - From these, the premises of forms 2–6 are discharged:
    - gate `:= comp (search left) (pair id zero)`, which on `x` gives `0` if `x = 0` and halts nowhere else;
    - diag `:= pair id id`;
    - succAfter `:= comp succ (comp self diag)`.

    So forms 2–6 hold for this family with no premise left. In particular, **its universal member is not total, and its halting is decided by none of its members.**
- **What it adds over `toy`.**
  - (i) Universality under the logarithmic `word''` instead of `word`. This closes one record's scope item.
  - (ii) Closure under composition, pairing and unbounded search. That makes the halting theorems non-vacuous in the core. `toy` meets none of their closure premises: it has no composition, and its members are constants, the identity and the primitive.

  Whether this is worth a module: yes, if and only if it carries the halting theorems' instances. A′ only for (i) would be a 5-line variant of `toy`.
- **The honest name.** `Universal` is a defined predicate and `mk self 0 0` meets it, so "a member universal under `word''`" is accurate. "**A universal program**", "Turing's universal machine" and "Kleene's normal form" are **not** accurate. The record must say:
  - the universal member is a primitive that reads a word and runs the member it names, as `toy`'s index 0 does;
  - no member built from the other schemes is shown universal;
  - that the family's functions are exactly the partial recursive ones is not proved in the core.
- **`prec`.** It is needed only to claim "closed under the partial recursive schemes". Without it, the wording is "closed under composition, pairing and unbounded search". `prec` is definable from `search` plus `pair` only through a course-of-values coding, which is not worth it. I recommend `prec` as the last target, droppable if the lane runs long.

### Design B: a real self-interpreter, judged out of reach for one implementer in one session
The smallest honest design I found is Jones's WHILE over binary trees. It has one variable, `cons`, `hd`, `tl`, `:=`, `;` and `while`. Its universal program is a page of WHILE code: one `while` loop over a code stack and a value stack, interpreting the program given as a tree.
- **Simulation invariant.** For every program `p`, input `d`, fuel `f` and value `r`: if `exec f p d = some r`, then the interpreter's loop, from state `(code stack [p], value stack [], store d)`, reaches `(code stack [], …, store r)` within `c · f` iterations. The converse also has to be proved: every halting run of the interpreter decomposes into such segments.
- **Estimate in the core's term style:**
  - semantics with fuel: about 200 lines;
  - tree ↔ `Nat` coding with a fuelled total decoder: about 150;
  - the universal program as tree constants: about 100;
  - the forward simulation, case by case over the six constructs with stack framing: about 800–1200;
  - the **converse**, interpreter halting ⇒ program halting with the same value: about 800–1500.

  That is **2000–3000+ lines**.
- **The hardest step.** The converse direction: an inversion lemma for a stack machine's run against fuel-indexed big-step semantics, with `while` re-entering. That is the classic tangled induction, and without `simp` or `omega` every arithmetic step about fuel is hand-written.

McCarthy's `eval` over S-expressions has the same shape, with environments added, so it is larger. The schemes with an explicit universal code amount to Kleene's normal form: Mathlib's `evaln_prim` and `eval_part` take about 1000 automated lines, which would be several thousand in the core. Mogensen-style λ self-interpreters need β-reduction and confluence for `Computes` to be single-valued, which is larger still.

**The nearest form in reach is A′ together with the abstract halting theorems.** Their content does not depend on how universality is obtained.

### Design C: abstract first
This is less a third model than an ordering. The forms in 3 are stated for **any** family under named premises, as `chaitin_limit` already is. Their instances then come from (a) A′ in the core and (b) `codeRun` on the Mathlib side. The halting theorems are thereby told once, at full generality, as calls of the kernel; A′ and `codeRun` are two places where their premises are met. This matches how `DescriptionComplexity` already separates `chaitin_limit` from `toy` and `KolmogorovCodes`.

I considered and rejected making Kleene's recursion theorem a call of `fixed_of_complete`. Lawvere's fixed point needs `ψ` to say **every** map `A → B`, and codes say only the computable ones, so the premise fails. That would need an internalized Lawvere (a point-surjective internal hom), which the kernel does not have.

---

## 5. Size and risk

| Part | Lines (core term style) | Hardest step |
|---|---|---|
| Abstract forms 1–6 and two walls (new module) | 110–150 | 2b's `Computes d x 0 ↔ ¬ Halts x x` with `computes_unique`; trivial otherwise |
| A′ definitions, decode-at-index lemma | 80–120 | rewriting `run (mk t a b) w (f+1)` to the tag's case: the `readBlock`/`readWord''` decode sits under a `match`. Use the `Eq.subst (motive := …)` style of `toy_universal`, not `rw` inside a match |
| A′ `FuelMonotone` | 50–80 | a step-monotonicity lemma by cases on the tag, with `bind_eq_some` (Prelude l.409) |
| A′ `Universal … word''` | 25–40 | none (copy `toy_universal`) |
| Closure: zero, succ, id, left, right, pair, comp | 120–180 | both directions of `comp` and `pair`: fuels combined by `more_fuel` at `f₁ + f₂`, as `computes_unique` does |
| Closure: search | 120–180 | **the hardest lemma of the lane**: `Computes (search a) (word'' x k) y ↔ ∃ n, y = k + n ∧ Computes a (word'' x (k + n)) 0 ∧ ∀ j, j < n → ∃ r, r ≠ 0 ∧ Computes a (word'' x (k + j)) r`. Induction on `n` for ←, combining `n + 1` fuels; induction on fuel for → |
| Closure: prec (optional) | 120–180 | the same pattern on the recursion counter |
| Gate, diag, succAfter; instances of 2–6; `chaitin_limit_word''` instance | 60–100 | gate's "halts only at 0", via search's → direction and `left` |
| **Total** | **≈ 700–1000 with prec; ≈ 580–850 without** | |

What could make the lane fail:
- (a) The unfolding of `run (f+1) (mk t a b) w` gets stuck because `readBlock` uses `/` and `-`. Avoid it by proving one lemma, `readIdx (mk t a b) = (t, a, b)`, from `readBlock_pack` and `readWord''_word''`, then `Eq.subst` everything through it.
- (b) `Nat.decEq` or `if` in the step brings in `propext` through `decide` lemmas. Use `match` on `0 | _ + 1`.
- (c) Fuel arithmetic without `omega` inflates the search lemma.
- (d) The scratch build is the only check of axioms on new defs. Run `#print axioms` on every target in the overlay.

A one-session implementer can do the abstract module plus A′ without `prec` with margin; `prec` is the item to drop first.

---

## 6. Imports and the ring rule

- **New abstract module** (suggested name `Becoming.HaltingGap`): `import Becoming.DescriptionComplexity` (for `Family`, `Computes`, `Universal`, `FuelMonotone`, `computes_unique`) and `import Becoming.Kernel.Diagonal`. `Kernel.Diagonal` is in `CORE` (check_becoming.py l.119) and already reaches `DescriptionComplexity` transitively through `ShortDescriptions → … → Becoming.Diagonal`; the explicit import is for readers.
- **New family module** (suggested name `Becoming.SchemeFamily`; or `Becoming.WordFamily`, if `prec` is dropped and "schemes" would claim too much): `import Becoming.HaltingGap` and `import Becoming.DescriptionPairing` (for `word''`, `readWord''`, `readBlock_pack` and `chaitin_limit_word''`).
- `INSTANCES` (l.140): Hexagrams…, PlaceTransitionNets, RoomNet, RoomRuns, ReaderRebuilding, RuleRebuilding, SinkTriangleFirings. `APPLICATIONS` (l.141): Dispatch, GuardHorizon, ResponseLearning, Coverage, SeedReach, ScopedReach, OpenedCorrection. **None of the imports above is in either list**, so the ring rule holds. The new modules must be appended to `CORE` after `Becoming.DescriptionPairing`, and added to `Becoming.lean`.
- **Optional periphery file** (for example `L/description-complexity/KolmogorovHalting.lean`): imports `KolmogorovPairing`. It must be registered in `periphery-manifest.json` and `lakefile.toml` (a train's work).
- **Modules not touched.** `DescriptionComplexity` (`toy`) and `DescriptionPairing` are not edited. Row MP5's helpers are not involved.

---

## 7. Records and homes

**Home.** `03-KNOWING.md` §6. Put one paragraph after `r-partial-recursive-codes-have-a-universal-member-under-the-length-first-pairing` (l.305) and before `r-prefix-free-words-…` (l.308), with a new anchor such as `r-halting-is-a-case-of-the-diagonal-gap`. It should link back to `r-readings-within-what-they-read` (l.352) as the law it is a case of, and to `r-sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms` for the family's `chaitin_limit_word''` instance.

A sentence should also be added to the `r-readings-within-what-they-read` paragraph, pointing forward: the halting problem is now a case. The record's does_not_show item changes from "lie outside its laws" to "the halting half is a case (link); Gödel's half is not". That is the record owner's change, and goes through the queue.

**Records answered.**
- `readings-within-what-they-read`, does_not_show item 1 (the halting half).
- `sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead`, does_not_show item 4, second clause: a core family with a member universal under `word''`, though not under `word'`. Under `word'` it would need only the decoder `readWord'` (also stock), so a `word'` version could be a second `self` tag. It is probably not worth one.
- `sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms`, does_not_show item 5 ("universality under word'' is a premise"): met for the core family A′.
- New record(s) to draft: "halting is a case of the diagonal gap" (forms 1–6 and the walls), and "a core family closed under the schemes, universal under word''" (A′). Their premises and walls are listed in 3.

---

## Recommendation: targets an implementer could be frozen to

**The design:** abstract first (C), then A′. B is out of reach and is reported with where it stopped (section 4).

Module `Becoming.HaltingGap` (core):
1. `def Halts (run : Family) (e x : Nat) : Prop := ∃ y, Computes run e x y`.
2. `halts_gap (run : Family) : ¬ ∃ g, ∀ x, Halts run g x ↔ ¬ Halts run x x`, by `Kernel.Diagonal.claims_gap`.
3. `no_zero_set_of_unhalted`, as form 2 in §3 (gate premise only; calls 2).
4. `no_halting_decider`, as form 3 (`FuelMonotone` plus gate; calls 3).
5. `no_universal_halting_decider`, as form 4 (adds `univ` and the diagonal-precomposition premise; calls 4).
6. `succ_moves : Kernel.Diagonal.Moves Eq Nat.succ` (from `succ_ne_self`).
7. `universal_no_total_table`, as form 5 (`univ.mpr` and succAfter; calls `Kernel.Diagonal.gap_unsaid succ_moves`).
8. `universal_diverges_at`, as form 6 (pointwise; through `succ_moves`).
9. Walls `gate_needed` (constant family `fun e _ _ => some e`) and `succAfter_needed` (`fun _ _ _ => some 0`).

Module `Becoming.SchemeFamily` (core):

10. `mk`, `readIdx` with `readIdx_mk : readIdx (mk t a b) = (t, a, b)` for `t < 16`, `schemeStep`, `schemeRun`, `scheme : Family`.
11. `scheme_mono : FuelMonotone scheme`.
12. `scheme_universal : Universal scheme (mk selfTag 0 0) word''`.
13. Closure iffs: `computes_zero`, `computes_succ`, `computes_id`, `computes_left`, `computes_right`, `computes_pair`, `computes_comp`, `computes_search`; then `computes_prec` (droppable, and with it the word "schemes").
14. `gate_halts_iff : Halts scheme gate x ↔ x = 0` and `Computes scheme gate x y ↔ x = 0 ∧ y = 0`; the closure premises of targets 3, 5 and 7 discharged.
15. Instances: `scheme_halting_undecided` (target 4 at `scheme`), `scheme_universal_halting_undecided` (target 5), `scheme_universal_diverges` (target 8 at the built `g`), and `scheme_chaitin_limit` (`chaitin_limit_word''` with `scheme_universal`).

Optional lane, Mathlib side (`KolmogorovHalting`):

16. Targets 4 and 8 at `codeRun`, with the gate and succAfter built by `Code.exists_code`, and the universal code from `exists_universal_word''`.

**What the row must say stays unproved:**
- No member of the core family built from the other schemes is shown universal: the universal member is a primitive, and Kleene's normal form is not proved.
- That the core family computes exactly the partial recursive functions is not proved. Neither direction to Mathlib's `Nat.Partrec` is in reach this wave: Mathlib's schemes pair by `Nat.pair`, the core's by `word''`, and the converse needs a primitive recursive evaluator.
- No self-interpreter written in a model without a reflection primitive (Design B): estimated at 2000–3000+ core lines, the converse simulation being the obstacle.
- Rice's theorem and Kleene's recursion theorem are not stated. The recursion theorem is not a case of `fixed_of_complete`, because codes do not say every map.
- Gödel's incompleteness half of the `readings-within-what-they-read` scope item stays open.
- Prefix-free complexity, the halting probability and the least silence threshold remain as before.

**Read for this report:** the brief and the MP6 row file; `Kernel/Diagonal.lean`, `DescriptionComplexity.lean`, `DescriptionPairing.lean`, `KolmogorovCodes.lean` and `KolmogorovPairing.lean` in full; the headers and cited lines of `Diagonal`, `Undecided`, `Unfolding`, `LobFrame`, `LobDerivability`, `ShortDescriptions`, `ReadingSchedule`, `Change` (LPO), `Likeness` (LLPO), `WorldRepresentation`, `CodeAcquisition`, `OpenOntology/Core` and `ReflectiveCaptureAndOpenFuture`; `check_becoming.py`'s lists; the six named records and `readings-within-what-they-read.json`; `03-KNOWING.md` l.290–360; theorem names in Mathlib's `Halting.lean`. No Lean was run.
