# READ-1: PropModels.lean (row OE2, lane oe2-logic)

Read only. I ran nothing. I compared PropModels.lean (536 lines), AxiomsPropModels.log, and register entries P2, P3, P4 and R1 (REGISTER-SIX.md lines 83-110).

Verdict: no defect of the kind "the head claims a theorem the Lean does not contain". The Lean is sound for what it states. The defects are wording, plus two stronger forms within reach.

## Findings (ranked)

### 1. Medium. "closed formula" is not a hypothesis (head line 25; docstring line 302)
- Sentence: "a derivable closed formula has value ⊤ ... under every valuation".
- Lean states: `eval_eq_top_of_derives {φ} (h : Derives [] φ) (v) : eval v φ = ⊤`. There is no closedness premise. The theorem covers formulas with free variables, such as `¬¬(¬Q ∨ ¬¬Q)` with `Q = var 0`, which is the file's own `derives_glivenko_wem_instance`. The word "closed" makes the statement read narrower than it is. It also misdescribes the theorem used by `not_derives_wem`, whose formula `WEM` is closed, and by every sanity theorem.
- Fix: write "a formula derivable from the empty context (free variables allowed) has value ⊤ under every valuation in every complete Heyting algebra".

### 2. Medium. P3 "second half" is stated more narrowly than the register states it (head lines 28, 55-56)
- Sentence: "P3's second half (WEM fails at the root of the fork) is proved for IPC2."
- Register P3 second half: on the fork, with P forced only at w1, `¬P ∨ ¬¬P` fails at w0, "so the separation principle does not give WEM". The conclusion is relative, a separation hypothesis does not entail WEM.
- Lean states: `not_derives_wem : ¬ Derives [] WEM`, via `fork_wem_ne_top : eval v WEM ≠ ⊤` in `LowerSet Fork`. This is plain unprovability of WEM, and the value is not ⊤. It has no separation hypothesis, because IPC2 cannot state one. The theorem does not say "at the root" (no `root ∉ eval ...`), although this follows because a lower set containing root is ⊤ (`fork_top_irreducible`'s `hall`).
- Fix, in the head: "P3, second half: WEM is not derivable in IPC2 (fork model). The register's relative clause, that the separation principle does not give WEM, is not proved, because IPC2 cannot state the separation principle; it stays recorded." If the root statement is wanted, add `theorem fork_root_notMem_wem (v) : Fork.root ∉ eval v WEM := fun h => fork_wem_ne_top v (eq_top_iff.2 fun z _ => (eval v WEM).lower (fork_le_root z) h)`.

### 3. Low. "⊤ < WEM < EM" is not defined and reads as an order of strength (head line 41; docstring line 531)
- Sentence: "so the three principles `⊤ < WEM < EM` are strictly ordered in IPC2".
- Lean states: `Derives [EM] WEM ∧ ¬ Derives [WEM] EM ∧ ¬ Derives [] WEM`. `⊤` is not a principle (it is the empty hypothesis set). `<` is not defined (it is strength, not `Derives`-order). `ipc2_strict_order` does not state `⊤ < WEM` as a derivability fact, only `⊬ WEM`. The trivial `WEM ⊢ ⊤` is not in the theorem.
- Fix: "in strength, no hypothesis < WEM < EM: EM ⊢ WEM, WEM ⊬ EM, ⊬ WEM". Say "strength, not `≤` on formulas".

### 4. Low. Within reach: DNE ⊣⊢ EM in IPC2 is not stated, so the "ladder" is incomplete
- The head and `derives_dne_of_em` give `EM ⊢ DNE` and `WEM ⊬ DNE`. The converse `DNE ⊢ EM` is derivable. Instantiate DNE at `Q ∨ ¬Q` and use `derives_nn_em`. With it, `not_derives_dne_of_wem` follows from `not_derives_em_of_wem`, and the head can say "EM and DNE are interderivable, WEM is strictly below both".
- Statement to add: `theorem derives_em_of_dne : Derives [DNE] EM`. Then `ipc2_strict_order` could also record `Derives [DNE] EM ∧ Derives [EM] DNE`.

### 5. Low. "EM does not [have value ⊤]" is only inside a proof (head line 39)
- Sentence (c): "where WEM has value ⊤ (`linear_eval_wem`) and EM does not."
- Lean states: `linear_eval_wem` is a named theorem. "EM ≠ ⊤" is not a named theorem. It occurs only as the contradiction inside `not_derives_em_of_wem_linear` (the `h2` chain, `m = ⊤`).
- Fix: either add `theorem linear_eval_em_ne_top {m : β} (h0 : m ≠ ⊥) (h1 : m ≠ ⊤) (v) : eval v EM ≠ ⊤`, or reword to "and the proof shows EM does not".

### 6. Low. Axioms are not mentioned in the head, although the log shows non-trivial ones
- AxiomsPropModels.log: the definitions (`PForm`, `Derives`, `eval`, `ctxVal`, `eval_WEM/EM/DNE`) have no axioms. The five `derives_*` sanity theorems depend on `[propext]` (from `simp` on list membership). `eval_rename`, `eval_subst`, `ctxVal_map_rename` depend on `[propext, Quot.sound]`. `soundness` and everything after it depend on `[propext, Classical.choice, Quot.sound]` (Mathlib `iInf`, `Frame`, `Opens`, ℝ).
- The head says nothing wrong: it speaks of Lean's axiom-free reasoning, not of this file. But the project's rule is that a head says what is proved with its premises, and a reader who wants the 0-axiom `Init`-only layer should be told this file is in the Mathlib periphery.
- Fix: add one line to the head: "Axioms (AxiomsPropModels.log): definitions none; derivation sanity theorems `propext`; soundness and countermodels `propext, Classical.choice, Quot.sound`. This is Mathlib periphery, not the 0-axiom kernel."

### 7. Low. Docstring and label wording
- Line 152: "(Glivenko)". `derives_glivenko_wem_instance` is one instance obtained from `derives_nn_em`, not Glivenko's theorem. Fix: "(an instance of `⊢ ¬¬(φ ∨ ¬φ)`, the case behind Glivenko)".
- Line 410: "Neither is EM (it gives WEM)." is ambiguous. Fix: "EM is not derivable in IPC2: it would give WEM (`derives_wem_of_em`), which is not derivable." `not_derives_em` is also not listed in the head (it is in item 3(a) only by implication).
- Lines 31-32: "which has two disjoint non-⊥ elements, ¬u ∨ ¬¬u ≠ ⊤" does not say that u is one of the two. Lean: `wem_instance_ne_top` has `u, w` with `u ⊓ w = ⊥`, and the conclusion is about `u`. Fix: "for u one of the two".
- Lines 58-60: "with `propext`, decided equality of `Prop` gives EM" is a fact used without proof or a "(argued)" mark. It is correct (P = True ∨ P ≠ True, with propext P = True ↔ P). Fix: add "(argued here, not in Lean)". The register says the same.

## Checks that came out right
- Every name cited in the head exists in the file: `PForm.rename/subst/inst`, `Derives`, the five `derives_*`, `eval_rename`, `eval_subst`, `soundness`, `eval_eq_top_of_derives`, `not_derives_wem`, `fork_wem_ne_top`, `wem_instance_ne_top`, `opens_real_*`, `not_derives_nn_wem`, `not_derives_em_of_wem(_linear)`, `linear_eval_wem`, `not_derives_dne_of_wem`, `ipc2_strict_order`. No name from outside the file or Mathlib is cited.
- The syntax is sound. `lift`, `up` and `rename` are correct de Bruijn constructions. `allI` lifts the context by `rename Nat.succ`. `allE` takes any `ψ` and uses `subst (inst ψ)`, whose `n+1 ↦ var n` shifts down correctly.
- Soundness is genuine. `soundness` matches the head: `Derives Γ φ → ∀ v, ctxVal v Γ ≤ eval v φ`. `eval_subst` is the full parallel substitution lemma, proved with `eval_rename` and `ctxVal_map_rename`. All of it is used, so the file is not vacuous.
- Brief item 1 is met. Negation is `imp φ falsum`. `derives_nn_em` holds for every φ and Γ, and the quantifier-free WEM instance is derivable, so the head's remark on why the quantifier matters in (b) is correct.
- (a) is met and is not vacuous: Fork is three-point, `fork_top_irreducible` is proved, `forkL` and `forkR` are nonempty and disjoint, and the model is non-trivial (`fork_wem_ne_top` for every valuation). The head's reading of lower sets of `Fork` as the up-sets of the fork `w0 < w1, w2` with `w0 = root` is right: `left ≤ root`, `right ≤ root`.
- (b) is met as the head says. `opens_real_wem_instance_notMem` is the pointwise claim "x ∉ ¬U ∪ ¬¬U for U = (x, ∞)". `opens_real_eval_wem` gives value ⊥ for every valuation. `opens_real_eval_nn_wem` gives ¬¬⊥ = ⊥, and `bot_ne_top` closes it. The quantifier is `⨅` over all opens, as the brief says.
- (c) and (d) are met. `linear_eval_wem` gives value ⊤ in any complete linear order, and the hypotheses `m ≠ ⊥, m ≠ ⊤` are met by `Fin 3` (`fin3_one_ne_bot/top`). `not_derives_em_of_wem` and `not_derives_dne_of_wem` hold. `derives_wem_of_em` and `derives_dne_of_em` are real derivations.
- The head's central caution is true and complete. The results are about IPC2 only; they are the propositional part of P2, P3 (second half) and R1, and not a statement that Lean has no term. The register's own recorded forms (P2 with `propext`/`funext` on sheaves over ℝ, P3's first half, P4, R1's decided equality of every type) are all correctly kept as "stays recorded". "Not reached" is honest and precise, and the register's note (a propositional computation "without soundness shows nothing") is now answered by a Lean soundness theorem, which the head says.
- The model in (b) matches the register's sheaf-on-ℝ model at the propositional level, because Ω is the opens of ℝ and `∀` over Prop is the infimum over Ω.
- The Axioms log shows what the head implies: no axioms on definitions; only the standard `propext, Classical.choice, Quot.sound` on proofs. No `sorry` or extra axiom appears.
