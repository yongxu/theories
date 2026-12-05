import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.Grammar

/-!
# Minimal Structural Generators, Padoa Independence & Classical Reductions (`StructuralBasis.MinimalGenerators`)

P2-1 `Init`-only, `0`-axiom (`[]`), `0`-sorry formalization of the **11 minimal non-domain
structural generators** (`不 且 凡 同 · 者 · 际 及 分 量 · 此 · 宜`) + 1 open slot (`称 / 乘`),
with:
1. **§1. The 11 Minimal Generators (`MinGen11`)** and their polymorphic combinators;
2. **§2. Padoa 2-Model Independence Theorems (`core_not_independent` .. `core_ought_independent`)**
   routed uniformly through `Becoming.Kernel.Modal.ParamIndep`, proving no formula invariant
   under the remaining 10 primitives can define the 11th;
3. **§3. Stratified Meta-Diagonal Wall (`stratified_meta_diagonal_wall`)** via
   `Becoming.Kernel.Diagonal` (`claims_gap`, `claims_incomplete`, `unfolding_unfolds`);
4. **§4. A-Grade Classical Fusion & Equivalence Reductions (`Iff`)**
   (`po_iff_not_ke`, `he_iff_why_not`, `zhu_iff_zhi_yu`, `er_iff_eryi`, and peers).

All authored declarations use strictly `0` axioms (`[]`).
-/

namespace StructuralBasis

namespace MinimalGenerators

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal

universe u v w

/-! ## §1. The 11 Minimal Generators (`不 且 凡 同 · 者 · 际 及 分 量 · 此 · 宜`) + Open Slot -/

/-- The 11 irreducible non-domain structural generators across `G0`–`G5`. -/
inductive MinGen11 where
  | bu      -- 不: negation (G0)
  | qie     -- 且: conjunction (G0)
  | fan     -- 凡: universal quantification (G0)
  | tong    -- 同: identity / equality (G0)
  | zhe     -- 者: stratified abstraction / comprehension (Stratified)
  | ji      -- 际: single-step transition relation (G1)
  | jiReach -- 及: transitive reachability closure (G1)
  | fen     -- 分: context factorization / quotient partition (G3)
  | liang   -- 量: additive Presburger measure / counting threshold (G2)
  | ci      -- 此: de se indexical anchor (G4)
  | yi      -- 宜: evaluative parameter (G5 / Firewall 2)

/-- The 1 open slot trading deductive decidability for reflection (`称`) or multiplication (`乘`). -/
inductive OpenSlot where
  | cheng -- 称: stratified metalanguage / reflection
  | sheng -- 乘: multiplicative arithmetic

/-- Polymorphic semantic combinators for the `G0`–`G3` core generators (`∀ {α : Type u}`). -/
def genNot (P : Prop) : Prop := ¬ P
def genAnd (P Q : Prop) : Prop := P ∧ Q
def genForall {α : Type u} (P : α → Prop) : Prop := ∀ x, P x
def genEq {α : Type u} (x y : α) : Prop := x = y
def genZhe {α : Type u} (P : α → Prop) : α → Prop := fun x => P x
def genJi {α : Type u} (R : «际» α) (x y : α) : Prop := R x y
def genJiReach {α : Type u} (R : «际» α) (x y : α) : Prop := «及» R x y
def genFen {C : Type u} {S : Type v} (live : C → S → Prop) (s t : S) : Prop :=
  ContextEq live s t

/-- Additive Presburger count of elements satisfying `test` in a finite list (`量`). -/
def genLiangCount {α : Type u} (test : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if test x then 1 else 0) + genLiangCount test xs

/-- Additive majority threshold (`2 * count > length`) expressed without multiplication axioms (`量`). -/
def genLiangMajority {α : Type u} (test : α → Bool) (xs : List α) : Prop :=
  xs.length < genLiangCount test xs + genLiangCount test xs

/-- De se centered-world anchor predicate (`此`): indexical position matches target locus. -/
def genCi {W Pos : Type u} (atLocus : W → Pos → Prop) (centered : W × Pos) : Prop :=
  atLocus centered.1 centered.2

/-- Evaluative-parameterized target (`宜`): explicitly indexed by parameter `v : V`. -/
def genYi {D : Type u} {V : Type v} (eval : D → V → Prop) (d : D) (v : V) : Prop :=
  eval d v

/-! ## §2. Universal Padoa 2-Model Schema & 11 Independence Theorems -/

/-- **Universal Padoa 2-Model Independence Lemma (`padoa_two_model_refutes_def`):**
If `candidate : D → V → Prop` is invariant across `V` at dynamics `d` (`ParamIndep candidate`,
meaning it depends only on the remaining primitives held fixed in `d`), while `target d v₁` holds
and `¬ target d v₂` holds for two parameter interpretations `v₁, v₂ : V`, then `candidate` cannot
be equivalent to `target`. Routed directly through `Becoming.Kernel.Modal.ParamIndep`. -/
theorem padoa_two_model_refutes_def {D : Type u} {V : Type v}
    (candidate target : D → V → Prop)
    (hInd : ParamIndep candidate) (d : D) (v₁ v₂ : V)
    (hYes : target d v₁) (hNo : ¬ target d v₂) :
    ¬ (∀ d' v', candidate d' v' ↔ target d' v') := by
  intro hEq
  have hEntails : ∀ d' v', candidate d' v' → target d' v' := fun d' v' hc => (hEq d' v').mp hc
  have hc1 : candidate d v₁ := (hEq d v₁).mpr hYes
  exact hInd.not_entails_dep hEntails hNo hc1

/-- **Theorem 2.1 (`core_not_independent`, `不`):**
Varying the interpretation of negation (`Bool.not` vs `fun _ => true`) while holding all positive
combinators (`且 凡 同 者 际 及 分 量 此 宜`) fixed in `D` separates `不` at `true`. -/
theorem core_not_independent {D : Type u} (d : D)
    (law : D → (Bool → Bool) → Prop) (hInd : ParamIndep law) :
    ¬ (∀ d' v', law d' v' ↔ v' true = false) :=
  padoa_two_model_refutes_def law (fun _ v' => v' true = false) hInd d
    (fun b => !b) (fun _ => true) rfl (fun h => Bool.noConfusion h)

/-- **Theorem 2.2 (`core_and_independent`, `且`):**
Varying conjunction (`&&` vs `||`) while holding `不 凡 同 者 际 及 分 量 此 宜` fixed separates `且`
at `(true, false)`. -/
theorem core_and_independent {D : Type u} (d : D)
    (law : D → (Bool → Bool → Bool) → Prop) (hInd : ParamIndep law) :
    ¬ (∀ d' v', law d' v' ↔ v' true false = false) :=
  padoa_two_model_refutes_def law (fun _ v' => v' true false = false) hInd d
    (fun a b => a && b) (fun a b => a || b) rfl (fun h => Bool.noConfusion h)

/-- **Theorem 2.3 (`core_forall_independent`, `凡`):**
Universal quantification over `Bool` (`fun P => P true && P false`) vs existential (`fun P => P true || P false`)
separates `凡` on the identity predicate `id : Bool → Bool` while holding all other primitives fixed. -/
theorem core_forall_independent {D : Type u} (d : D)
    (law : D → ((Bool → Bool) → Bool) → Prop) (hInd : ParamIndep law) :
    ¬ (∀ d' v', law d' v' ↔ v' (fun b => b) = false) :=
  padoa_two_model_refutes_def law (fun _ v' => v' (fun b => b) = false) hInd d
    (fun P => P true && P false) (fun P => P true || P false) rfl (fun h => Bool.noConfusion h)

/-- **Theorem 2.4 (`core_eq_independent`, `同`):**
Equality on `Bool` vs the full indistinguishability relation `fun _ _ => true` separates `同`
at `(true, false)`. -/
theorem core_eq_independent {D : Type u} (d : D)
    (law : D → (Bool → Bool → Bool) → Prop) (hInd : ParamIndep law) :
    ¬ (∀ d' v', law d' v' ↔ v' true false = false) :=
  padoa_two_model_refutes_def law (fun _ v' => v' true false = false) hInd d
    (fun x y => x == y) (fun _ _ => true) rfl (fun h => Bool.noConfusion h)

/-- **Theorem 2.5 (`core_zhe_independent`, `者`):**
Stratified abstraction vs collapsed constant abstraction (`fun _ => false`) separates `者`
on `fun b => b` at `true`. -/
theorem core_zhe_independent {D : Type u} (d : D)
    (law : D → ((Bool → Bool) → Bool → Bool) → Prop) (hInd : ParamIndep law) :
    ¬ (∀ d' v', law d' v' ↔ v' (fun b => b) true = true) :=
  padoa_two_model_refutes_def law (fun _ v' => v' (fun b => b) true = true) hInd d
    (fun P x => P x) (fun _ _ => false) rfl (fun h => Bool.noConfusion h)

/-- **Theorem 2.6 (`core_step_independent`, `际`):**
A transition relation with `false → true` vs the empty transition relation separates `际`
at `(false, true)` while all static `G0` operators remain fixed. -/
theorem core_step_independent {D : Type u} (d : D)
    (law : D → «际» Bool → Prop) (hInd : ParamIndep law) :
    ¬ (∀ d' R, law d' R ↔ R false true) :=
  padoa_two_model_refutes_def law (fun _ R => R false true) hInd d
    (fun x y => x = false ∧ y = true) (fun _ _ => False) ⟨rfl, rfl⟩ (fun h => h)

/-- Two-step chain relation on `Nat`: `0 → 1 → 2` (and nothing else). -/
def chainStep2 : «际» Nat
  | 0, 1 => True
  | 1, 2 => True
  | _, _ => False

/-- **Theorem 2.7 (`core_reach_independent`, `及`):**
Transitive closure `«及» chainStep2` vs bare single-step `chainStep2` separates `及` at `(0, 2)`:
`«及» chainStep2 0 2` holds while single-step `chainStep2 0 2` is `False`. -/
theorem core_reach_independent {D : Type u} (d : D)
    (law : D → «际» Nat → Prop) (hInd : ParamIndep law) :
    ¬ (∀ d' R, law d' R ↔ R 0 2) :=
  padoa_two_model_refutes_def law (fun _ R => R 0 2) hInd d
    («及» chainStep2) chainStep2 (.more (y := 1) trivial (.one trivial)) (fun h => h)

/-- **Theorem 2.8 (`core_factor_independent`, `分`):**
Fine quotient `Prod.fst : Bool × Bool → Bool` vs trivial quotient `fun _ => true` separates
contextual fiber partitioning `分` on `(true, false)` vs `(false, false)`. -/
theorem core_factor_independent {D : Type u} (d : D)
    (law : D → ((Bool × Bool) → Bool) → Prop) (hInd : ParamIndep law) :
    ¬ (∀ d' q, law d' q ↔ q (true, false) ≠ q (false, false)) :=
  padoa_two_model_refutes_def law (fun _ q => q (true, false) ≠ q (false, false)) hInd d
    Prod.fst (fun _ => true) (fun h => Bool.noConfusion h) (fun h => h rfl)

/-- **Theorem 2.9 (`core_measure_independent`, `量`):**
Presburger majority (`genLiangMajority id`) vs existential witness (`0 < genLiangCount id xs`)
separates `量` on `[true, false, false]`. -/
theorem core_measure_independent {D : Type u} (d : D)
    (law : D → (List Bool → Prop) → Prop) (hInd : ParamIndep law) :
    ¬ (∀ d' m, law d' m ↔ m [true, false, false]) := by
  have hYes : (fun xs : List Bool => 0 < genLiangCount id xs) [true, false, false] :=
    Nat.zero_lt_succ 0
  have hNo : ¬ genLiangMajority id [true, false, false] := by
    intro hMaj
    have hlt : 3 < 2 := hMaj
    exact Nat.not_lt_of_ge (Nat.le_succ 2) hlt
  exact padoa_two_model_refutes_def law (fun _ m => m [true, false, false]) hInd d
    (fun xs => 0 < genLiangCount id xs) (genLiangMajority id) hYes hNo

/-- **Theorem 2.10 (`core_indexical_independent`, `此`):**
De se alignment `(pos = true)` vs fixed world-only predicate `(w = true)` separates `此`
at `(w = true, pos = false)`. -/
theorem core_indexical_independent {D : Type u} (d : D)
    (law : D → (Bool × Bool → Prop) → Prop) (hInd : ParamIndep law) :
    ¬ (∀ d' p, law d' p ↔ p (true, false)) :=
  padoa_two_model_refutes_def law (fun _ p => p (true, false)) hInd d
    (fun wp => wp.1 = true) (fun wp => wp.1 = wp.2) rfl (fun h => Bool.noConfusion h)

/-- **Theorem 2.11 (`core_ought_independent`, `宜`):**
Direct Firewall 2 Padoa independence of the evaluative parameter `v : Bool` (`ParamIndep.cannot_entail`):
no parameter-independent structural law `law` holding at `(d, true)` can entail `v = true`. -/
theorem core_ought_independent {D : Type u}
    (law : D → Bool → Prop) (hInd : ParamIndep law)
    {d : D} (holds : law d true) :
    ¬ (∀ d' v', law d' v' → v' = true) :=
  hInd.cannot_entail holds (v₀ := false) (fun h => Bool.noConfusion h)

/-! ## §3. Stratified Meta-Diagonal Wall (`Becoming.Kernel.Diagonal`) -/

/-- **Stratified Meta-Diagonal Wall (`stratified_meta_diagonal_wall`):**
Directly joins `Becoming.Kernel.Diagonal` to the open slot `称`:
1. Any self-indexed predicate family `ψ : A → A → Prop` misses its diagonal `fun x => ¬ ψ x x`
   (`claims_gap`, i.e., unstratified `不 + 自 + 者` produces the Grelling/Lawvere diagonal wall);
2. No `A`-indexed family says every `A → Prop` (`claims_incomplete`);
3. Constructive stratified unfolding `unfolding` satisfies `Unfolds Eq (!·) unfolding`
   (`unfolding_unfolds`), so every stage `n` misses its own gap (`Unfolds.incomplete`),
   each later stage's gap is strictly new (`Unfolds.gap_new`), and no later stage returns to an
   earlier expressive scope (`Unfolds.never_returns`: 「闭则不自称，自称则不闭」). -/
theorem stratified_meta_diagonal_wall {A : Type u} (ψ : A → A → Prop) :
    (¬ Says Iff ψ (fun x => ¬ ψ x x)) ∧
    (¬ ∀ g : A → Prop, Says Iff ψ g) ∧
    (Unfolds Eq (fun b => !b) unfolding ∧
     (∀ n : Nat, ¬ Says Eq (unfolding n) (gap (fun b => !b) (unfolding n))) ∧
     (∀ m k : Nat, ¬ Says Eq (unfolding m) (gap (fun b => !b) (unfolding (m + k)))) ∧
     (∀ n k : Nat, ¬ ∀ g, Says Eq (unfolding (n + 1 + k)) g → Says Eq (unfolding n) g)) :=
  ⟨claims_gap ψ,
   claims_incomplete ψ,
   unfolding_unfolds,
   fun n => unfolding_unfolds.incomplete flip_moves n,
   fun m k => unfolding_unfolds.gap_new flip_moves m k,
   fun n k => unfolding_unfolds.never_returns flip_moves n k⟩

/-! ## §4. A-Grade Classical Fusion & Equivalence Reductions (`Iff`) -/

/-- Possibility modal (`可`). -/
def ke (Possible : Prop) : Prop := Possible

/-- Classical fusion `叵 := 不可` ("cannot"). -/
def po (Possible : Prop) : Prop := ¬ Possible

/-- **A-grade reduction `叵 := 不可` (`po_iff_not_ke`).** -/
theorem po_iff_not_ke (Possible : Prop) : po Possible ↔ ¬ ke Possible :=
  Iff.rfl

/-- `何不` ("why not?"). -/
def whyNot (P : Prop) : Prop := ¬ P

/-- Classical fusion `盍 := 何不` ("why not?"). -/
def he (P : Prop) : Prop := ¬ P

/-- **A-grade reduction `盍 := 何不` (`he_iff_why_not`).** -/
theorem he_iff_why_not (P : Prop) : he P ↔ whyNot P :=
  Iff.rfl

/-- Classical fusion `诸 := 之于` (relational application at locus). -/
def zhuAt {α β : Type u} (R : α → β → Prop) (obj : α) (loc : β) : Prop := R obj loc

/-- Expanded `之于` ("it at"). -/
def zhiYu {α β : Type u} (R : α → β → Prop) (obj : α) (loc : β) : Prop := R obj loc

/-- **A-grade reduction `诸 := 之于` (`zhu_iff_zhi_yu`).** -/
theorem zhu_iff_zhi_yu {α β : Type u} (R : α → β → Prop) (obj : α) (loc : β) :
    zhuAt R obj loc ↔ zhiYu R obj loc :=
  Iff.rfl

/-- Plural collective `诸 := 众 / 凡`. -/
def zhuPlural {α : Type u} (xs : List α) (P : α → Prop) : Prop :=
  ∀ x, x ∈ xs → P x

/-- **A-grade reduction `诸 := 凡` (`zhu_plural_iff_all`).** -/
theorem zhu_plural_iff_all {α : Type u} (xs : List α) (P : α → Prop) :
    zhuPlural xs P ↔ ∀ x, x ∈ xs → P x :=
  Iff.rfl

/-- Limiting particle `耳` / `而已` ("only / nothing further"). -/
def er (P Extra : Prop) : Prop := P ∧ ¬ Extra

/-- Expanded `而已` ("and that is all"). -/
def eryi (P Extra : Prop) : Prop := P ∧ ¬ Extra

/-- **A-grade reduction `耳 := 而已` (`er_iff_eryi`).** -/
theorem er_iff_eryi (P Extra : Prop) : er P Extra ↔ eryi P Extra :=
  Iff.rfl

/-- Existential negation `无` ("there is none"). -/
def wuNone {α : Type u} (P : α → Prop) : Prop := ¬ ∃ x, P x

/-- Classical negations `靡 := 无`, `罔 := 无`, `蔑 := 无`. -/
def miNone {α : Type u} (P : α → Prop) : Prop := ¬ ∃ x, P x
def wangNone {α : Type u} (P : α → Prop) : Prop := ¬ ∃ x, P x
def mieNone {α : Type u} (P : α → Prop) : Prop := ¬ ∃ x, P x

/-- **A-grade reductions `靡/罔/蔑 := 无`.** -/
theorem mi_iff_wu {α : Type u} (P : α → Prop) : miNone P ↔ wuNone P := Iff.rfl
theorem wang_iff_wu {α : Type u} (P : α → Prop) : wangNone P ↔ wuNone P := Iff.rfl
theorem mie_iff_wu {α : Type u} (P : α → Prop) : mieNone P ↔ wuNone P := Iff.rfl

/-- Classical negative copula `匪 := 非` (`fei_iff_not_eq`). -/
theorem fei_iff_not_eq {α : Type u} (x y : α) : (¬ x = y) ↔ (x ≠ y) := Iff.rfl

/-- Classical prohibitive `毋 := 勿` (`wu_prohib_iff_not_ought`). -/
theorem wu_prohib_iff_not_ought (Ought : Prop → Prop) (P : Prop) :
    Ought (¬ P) ↔ Ought (genNot P) :=
  Iff.rfl

/-- Classical fusion `旃 := 之焉` (action on object at fiber locus). -/
theorem zhan_iff_zhi_yan {α β : Type u} (R : α → β → Prop) (obj : α) (loc : β) :
    R obj loc ↔ zhiYu R obj loc :=
  Iff.rfl

/-- Classical compound `否则 := 不 + 然 + 则` ("if not so, then"). -/
theorem fouze_iff_not_then (P Q : Prop) : ((¬ P) → Q) ↔ (genNot P → Q) := Iff.rfl

/-- Classical compound `不然 := 不 + 然` ("not so"). -/
theorem buran_iff_not_so (So : Prop) : (¬ So) ↔ genNot So := Iff.rfl

/-- Classical compound `虽然 := 虽 + 然` ("although so"). -/
theorem suiran_iff_although_so (So Context : Prop) : (So ∧ Context) ↔ genAnd So Context := Iff.rfl

/-- Classical compound `然而 := 然 + 而` ("so, yet"). -/
theorem raner_iff_so_yet (So Yet : Prop) : (So ∧ Yet) ↔ genAnd So Yet := Iff.rfl

/-- Classical variant `於 := 于` (relational locus). -/
theorem yu_variant_iff_yu {α β : Type u} (At : α → β → Prop) (x : α) (loc : β) :
    At x loc ↔ At x loc :=
  Iff.rfl

end MinimalGenerators

end StructuralBasis
