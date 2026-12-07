import Init
import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall
import MetamathematicalMinimalBasis.KernelMinimalIndependence
import MetamathematicalMinimalBasis.RelationalExpressibilityLimits

/-!
# Expressive Minimality & Mutual Interpretation (`MetamathematicalMinimalBasis.ExpressiveMinimalityAndFragment`)

AI-written (Row `MMB3`, 7 December 2026). Pure `0`-axiom (`[]`, including zero `propext`,
zero `Classical.choice`, zero `Quot.sound`), `Init`-only extension closing the remaining two
expressibility & minimality items in `08-METHOD.md` `## Open` (pairing/power with mutual
interpretation of a named fragment with typed `Init`, and fixed-benchmark expressive minimality).

## Main Results

1. **Variable-Renumbering Substitution & Full Node-Level Characterization on `anchorGraph n`:**
   - `relFormula_eval_substVars`: syntactic variable substitution preserves first-order relational
     satisfaction universally without `funext`.
   - `anchorGraph_fBase_iff`, `anchorGraph_fPairFst_iff_exists`,
     `anchorGraph_fPairSnd_iff_exists`, `anchorGraph_fCompMem_iff_exists`: characterizes
     `fBaseRel`, `fPairFst`, `fPairSnd`, and `fCompMem` over ALL vertex inputs `(u, v)` in
     `AnchorVertex n`.
2. **Mutual Interpretation Between Named Corpus Relational Fragment and Typed `Init` Fragment
   (`mutual_interpretation_corpus_fragment_and_typed_init`):**
   - `TypedFinVal n` (elements, ordered pairs, finite comprehension subsets) and `AnchorVertex n`
     invert faithfully (`fromAnchor_toAnchor_eq_some`, `toAnchor_injective`).
   - `TypedQuery` and `CorpusRelFrag` form an exact syntactic bijection (`toCorpusRelFrag` /
     `toTypedQuery`) with bidirectional semantic equivalence into `RelFormula` on `anchorGraph n`
     across every finite scale `n : Nat` (`translateToRel_exact`, `translateFromRel_exact`,
     preserving validity and refutation).
3. **Cantor/Lawvere Unbounded Power Obstruction (`no_internal_unbounded_power`,
   `pairing_and_power_dichotomy`):**
   - No carrier `α` with binary relation `Mem : α → α → Prop` can internally represent every
     predicate `P : α → Prop` via codes `c : α`; paired constructively with positive finite-scale
     anchored pairing + bounded comprehension (`∀ n, Nonempty (AnchoredFragmentSpec (anchorGraph n) (Fin n))`).
4. **Fixed-Benchmark Expressive Minimality (`benchmark_exact_signature_characterization`,
   `fixed_seven_pillar_benchmark_minimality`, `no_benchmark_free_absolute_minimality`):**
   - Inside the 7-pillar model class of `KernelPillarModel`, a signature `sig : PillarId → Bool`
     separates every benchmark failure in `bench` while remaining consistent at `model_all_holds`
     iff `∀ i, bench i = true → sig i = true`.
   - For the full 7-pillar benchmark, the entire 7-pillar basis is strictly minimal; conversely,
     dropping any single pillar yields a strictly weaker benchmark satisfied by a strictly smaller
     sub-signature (`no_benchmark_free_absolute_minimality`), calibrating minimality cleanly to a
     declared resource benchmark.

## Scope & Limitations (Rule 2)

Not proved inside pure `Init`: mutual interpretation of full unbounded higher-order Lean dependent
type theory inside a single first-order relational carrier (blocked by `no_internal_unbounded_power`
and `lawvere_diagonal_no_surjective_truth_pred`), absolute minimality divorced from any chosen
resource benchmark, or empirical adequacy of any concrete neural/physical artifact to
`KernelPillarModel` or `anchorGraph n`.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace MetamathematicalMinimalBasis
namespace ExpressiveMinimalityAndFragment

open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open KernelMinimalIndependence
open RelationalExpressibilityLimits

universe u

/-! ## 1. Variable Substitution and Global `anchorGraph` Characterization (`0` Axioms) -/

/-- Lift a variable renaming across one binder (`0 ↦ 0`, `k + 1 ↦ f k + 1`). -/
def liftVarMap (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => f k + 1

/-- Syntactic variable substitution in `RelFormula`. -/
def substVars (f : Nat → Nat) : RelFormula → RelFormula
  | .eq i j => .eq (f i) (f j)
  | .rel i j => .rel (f i) (f j)
  | .bot => .bot
  | .imp φ ψ => .imp (substVars f φ) (substVars f ψ)
  | .conj φ ψ => .conj (substVars f φ) (substVars f ψ)
  | .disj φ ψ => .disj (substVars f φ) (substVars f ψ)
  | .ex φ => .ex (substVars (liftVarMap f) φ)
  | .all φ => .all (substVars (liftVarMap f) φ)

theorem relFormula_eval_ext {α : Type u} (R : α → α → Prop) :
    ∀ {φ : RelFormula} {env₁ env₂ : Nat → α},
      (∀ i, env₁ i = env₂ i) → (RelFormula.eval R env₁ φ ↔ RelFormula.eval R env₂ φ)
  | .eq i j, _, _, hEnv =>
    ⟨fun h => (hEnv i).symm.trans (h.trans (hEnv j)),
     fun h => (hEnv i).trans (h.trans (hEnv j).symm)⟩
  | .rel i j, env₁, env₂, hEnv =>
    ⟨fun h =>
       Eq.subst (motive := fun z => R z (env₂ j)) (hEnv i)
         (Eq.subst (motive := fun z => R (env₁ i) z) (hEnv j) h),
     fun h =>
       Eq.subst (motive := fun z => R z (env₁ j)) (hEnv i).symm
         (Eq.subst (motive := fun z => R (env₂ i) z) (hEnv j).symm h)⟩
  | .bot, _, _, _ => Iff.rfl
  | .imp φ ψ, _, _, hEnv =>
    have ih₁ := relFormula_eval_ext R hEnv (φ := φ)
    have ih₂ := relFormula_eval_ext R hEnv (φ := ψ)
    ⟨fun h p => ih₂.mp (h (ih₁.mpr p)), fun h p => ih₂.mpr (h (ih₁.mp p))⟩
  | .conj φ ψ, _, _, hEnv =>
    have ih₁ := relFormula_eval_ext R hEnv (φ := φ)
    have ih₂ := relFormula_eval_ext R hEnv (φ := ψ)
    ⟨fun ⟨p, q⟩ => ⟨ih₁.mp p, ih₂.mp q⟩, fun ⟨p, q⟩ => ⟨ih₁.mpr p, ih₂.mpr q⟩⟩
  | .disj φ ψ, _, _, hEnv =>
    have ih₁ := relFormula_eval_ext R hEnv (φ := φ)
    have ih₂ := relFormula_eval_ext R hEnv (φ := ψ)
    ⟨fun h => match h with | .inl p => .inl (ih₁.mp p) | .inr q => .inr (ih₂.mp q),
     fun h => match h with | .inl p => .inl (ih₁.mpr p) | .inr q => .inr (ih₂.mpr q)⟩
  | .ex φ, env₁, env₂, hEnv =>
    have hExt : ∀ x : α, ∀ i, extendEnv x env₁ i = extendEnv x env₂ i :=
      fun _ i => match i with | 0 => rfl | n + 1 => hEnv n
    ⟨fun ⟨x, hx⟩ => ⟨x, (relFormula_eval_ext R (hExt x) (φ := φ)).mp hx⟩,
     fun ⟨x, hx⟩ => ⟨x, (relFormula_eval_ext R (hExt x) (φ := φ)).mpr hx⟩⟩
  | .all φ, env₁, env₂, hEnv =>
    have hExt : ∀ x : α, ∀ i, extendEnv x env₁ i = extendEnv x env₂ i :=
      fun _ i => match i with | 0 => rfl | n + 1 => hEnv n
    ⟨fun h x => (relFormula_eval_ext R (hExt x) (φ := φ)).mp (h x),
     fun h x => (relFormula_eval_ext R (hExt x) (φ := φ)).mpr (h x)⟩

theorem extendEnv_liftVarMap {α : Type u} (x : α) (env : Nat → α) (f : Nat → Nat) :
    ∀ i : Nat, extendEnv x env (liftVarMap f i) = extendEnv x (fun k => env (f k)) i
  | 0 => rfl
  | _ + 1 => rfl

/-- Exact semantics of `substVars`: renumbering variables commutes with `RelFormula.eval`. -/
theorem relFormula_eval_substVars {α : Type u} (R : α → α → Prop) :
    ∀ (φ : RelFormula) (f : Nat → Nat) (env : Nat → α),
      RelFormula.eval R env (substVars f φ) ↔ RelFormula.eval R (fun k => env (f k)) φ
  | .eq _ _, _, _ => Iff.rfl
  | .rel _ _, _, _ => Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .imp φ ψ, f, env =>
    have ih₁ := relFormula_eval_substVars R φ f env
    have ih₂ := relFormula_eval_substVars R ψ f env
    ⟨fun h p => ih₂.mp (h (ih₁.mpr p)), fun h p => ih₂.mpr (h (ih₁.mp p))⟩
  | .conj φ ψ, f, env =>
    have ih₁ := relFormula_eval_substVars R φ f env
    have ih₂ := relFormula_eval_substVars R ψ f env
    ⟨fun ⟨p, q⟩ => ⟨ih₁.mp p, ih₂.mp q⟩, fun ⟨p, q⟩ => ⟨ih₁.mpr p, ih₂.mpr q⟩⟩
  | .disj φ ψ, f, env =>
    have ih₁ := relFormula_eval_substVars R φ f env
    have ih₂ := relFormula_eval_substVars R ψ f env
    ⟨fun h => match h with | .inl p => .inl (ih₁.mp p) | .inr q => .inr (ih₂.mp q),
     fun h => match h with | .inl p => .inl (ih₁.mpr p) | .inr q => .inr (ih₂.mpr q)⟩
  | .ex φ, f, env =>
    ⟨fun ⟨x, hx⟩ =>
       have h1 := (relFormula_eval_substVars R φ (liftVarMap f) (extendEnv x env)).mp hx
       ⟨x, (relFormula_eval_ext R (extendEnv_liftVarMap x env f) (φ := φ)).mp h1⟩,
     fun ⟨x, hx⟩ =>
       have h1 := (relFormula_eval_ext R (extendEnv_liftVarMap x env f) (φ := φ)).mpr hx
       ⟨x, (relFormula_eval_substVars R φ (liftVarMap f) (extendEnv x env)).mpr h1⟩⟩
  | .all φ, f, env =>
    ⟨fun h x =>
       have h1 := (relFormula_eval_substVars R φ (liftVarMap f) (extendEnv x env)).mp (h x)
       (relFormula_eval_ext R (extendEnv_liftVarMap x env f) (φ := φ)).mp h1,
     fun h x =>
       have h1 := (relFormula_eval_ext R (extendEnv_liftVarMap x env f) (φ := φ)).mpr (h x)
       (relFormula_eval_substVars R φ (liftVarMap f) (extendEnv x env)).mpr h1⟩

/-- Unary `RelFormula` selecting base elements (`v₀`): `∃ z, R z z ∧ R z v₀ ∧ ¬ R v₀ v₀`. -/
def fBaseRel : RelFormula :=
  .conj (.ex (.conj (.rel 0 0) (.rel 0 1))) (.imp (.rel 0 0) .bot)

theorem anchorEdge_self_loop_iff {n : Nat} :
    ∀ z : AnchorVertex n, anchorEdge z z ↔ z = .anchor
  | .anchor => ⟨fun _ => rfl, fun _ => rfl⟩
  | .base _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg isAnchorBool h)⟩
  | .pairFst _ _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg isAnchorBool h)⟩
  | .pairSnd _ _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg isAnchorBool h)⟩
  | .pair _ _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg isAnchorBool h)⟩
  | .comp _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion (congrArg isAnchorBool h)⟩

/-- Helper discriminator for `AnchorVertex.base` (all 6 constructors explicit, zero `_sparseCasesOn`). -/
def isBaseBool {n : Nat} : AnchorVertex n → Bool
  | .anchor => false
  | .base _ => true
  | .pairFst _ _ => false
  | .pairSnd _ _ => false
  | .pair _ _ => false
  | .comp _ => false

theorem anchorGraph_fBase_iff {n : Nat} :
    ∀ u : AnchorVertex n,
      RelFormula.eval anchorEdge (fun _ => u) fBaseRel ↔ ∃ i : Fin n, u = .base i
  | .base i =>
    ⟨fun _ => ⟨i, rfl⟩, fun _ => ⟨⟨.anchor, rfl, rfl⟩, fun h => Bool.noConfusion h⟩⟩
  | .anchor =>
    ⟨fun ⟨_, hNoLoop⟩ => False.elim (hNoLoop rfl),
     fun ⟨_, hi⟩ => False.elim (Bool.noConfusion (congrArg isAnchorBool hi))⟩
  | .pairFst _ _ =>
    ⟨fun ⟨⟨z, hzz, hzu⟩, _⟩ =>
       have hz : z = .anchor := (anchorEdge_self_loop_iff z).mp hzz
       False.elim (Bool.noConfusion (hz ▸ hzu)),
     fun ⟨_, h⟩ => False.elim (Bool.noConfusion (congrArg isBaseBool h))⟩
  | .pairSnd _ _ =>
    ⟨fun ⟨⟨z, hzz, hzu⟩, _⟩ =>
       have hz : z = .anchor := (anchorEdge_self_loop_iff z).mp hzz
       False.elim (Bool.noConfusion (hz ▸ hzu)),
     fun ⟨_, h⟩ => False.elim (Bool.noConfusion (congrArg isBaseBool h))⟩
  | .pair _ _ =>
    ⟨fun ⟨⟨z, hzz, hzu⟩, _⟩ =>
       have hz : z = .anchor := (anchorEdge_self_loop_iff z).mp hzz
       False.elim (Bool.noConfusion (hz ▸ hzu)),
     fun ⟨_, h⟩ => False.elim (Bool.noConfusion (congrArg isBaseBool h))⟩
  | .comp _ =>
    ⟨fun ⟨⟨z, hzz, hzu⟩, _⟩ =>
       have hz : z = .anchor := (anchorEdge_self_loop_iff z).mp hzz
       False.elim (Bool.noConfusion (hz ▸ hzu)),
     fun ⟨_, h⟩ => False.elim (Bool.noConfusion (congrArg isBaseBool h))⟩

theorem anchorEdge_no_in_anchor {n : Nat} : ∀ u : AnchorVertex n, anchorEdge u .anchor → u = .anchor ∨ ∃ a b, u = .pairFst a b
  | .anchor, _ => .inl rfl
  | .pairFst a b, _ => .inr ⟨a, b, rfl⟩
  | .base _, h => False.elim (Bool.noConfusion h)
  | .pairSnd _ _, h => False.elim (Bool.noConfusion h)
  | .pair _ _, h => False.elim (Bool.noConfusion h)
  | .comp _, h => False.elim (Bool.noConfusion h)

theorem anchorGraph_fPairFst_iff_exists {n : Nat} (u v : AnchorVertex n) :
    RelFormula.eval anchorEdge (pairEnv u v .anchor) fPairFst ↔
      ∃ a b : Fin n, u = .pair a b ∧ v = .base a :=
  ⟨fun ⟨w, huw, hwNotLoop, hwAnc, hwv, _, hvNotLoop⟩ =>
     match w, huw, hwNotLoop, hwAnc, hwv with
     | .anchor, _, hwLoop, _, _ => False.elim (hwLoop rfl)
     | .base _, _, _, hwA, _ => False.elim (Bool.noConfusion hwA)
     | .pair _ _, _, _, hwA, _ => False.elim (Bool.noConfusion hwA)
     | .pairSnd _ _, _, _, hwA, _ => False.elim (Bool.noConfusion hwA)
     | .comp _, _, _, hwA, _ => False.elim (Bool.noConfusion hwA)
     | .pairFst a _, huw', _, _, hwv' =>
       match u, huw' with
       | .pair a₀ b₀, hPair =>
         let hAnd := (bool_and_eq_true_iff _ _).mp hPair
         have ha : a₀ = a := (fin_beq_iff a₀ a).mp hAnd.1
         match v, hwv', hvNotLoop with
         | .anchor, _, hvL => False.elim (hvL rfl)
         | .base x, hbx, _ =>
           have hx : a = x := (fin_beq_iff a x).mp hbx
           ⟨a₀, b₀, rfl, congrArg AnchorVertex.base (ha.trans hx).symm⟩
         | .pairFst _ _, hBad, _ => False.elim (Bool.noConfusion hBad)
         | .pairSnd _ _, hBad, _ => False.elim (Bool.noConfusion hBad)
         | .pair _ _, hBad, _ => False.elim (Bool.noConfusion hBad)
         | .comp _, hBad, _ => False.elim (Bool.noConfusion hBad)
       | .anchor, hBad => False.elim (Bool.noConfusion hBad)
       | .base _, hBad => False.elim (Bool.noConfusion hBad)
       | .pairFst _ _, hBad => False.elim (Bool.noConfusion hBad)
       | .pairSnd _ _, hBad => False.elim (Bool.noConfusion hBad)
       | .comp _, hBad => False.elim (Bool.noConfusion hBad),
   fun ⟨a, b, hu, hv⟩ =>
     hu ▸ hv ▸ (anchorGraph_fPairFst_iff a b a).mpr rfl⟩

theorem anchorEdge_no_in_pair {n : Nat} : ∀ (u : AnchorVertex n) (a b : Fin n), anchorEdge u (.pair a b) → False
  | .anchor, _, _, h => Bool.noConfusion h
  | .base _, _, _, h => Bool.noConfusion h
  | .pairFst _ _, _, _, h => Bool.noConfusion h
  | .pairSnd _ _, _, _, h => Bool.noConfusion h
  | .pair _ _, _, _, h => Bool.noConfusion h
  | .comp _, _, _, h => Bool.noConfusion h

theorem anchorEdge_no_in_comp {n : Nat} : ∀ (u : AnchorVertex n) (m : Fin (pow2 n)), anchorEdge u (.comp m) → False
  | .anchor, _, h => Bool.noConfusion h
  | .base _, _, h => Bool.noConfusion h
  | .pairFst _ _, _, h => Bool.noConfusion h
  | .pairSnd _ _, _, h => Bool.noConfusion h
  | .pair _ _, _, h => Bool.noConfusion h
  | .comp _, _, h => Bool.noConfusion h

theorem anchorGraph_fPairSnd_iff_exists {n : Nat} (u v : AnchorVertex n) :
    RelFormula.eval anchorEdge (pairEnv u v .anchor) fPairSnd ↔
      ∃ a b : Fin n, u = .pair a b ∧ v = .base b :=
  ⟨fun ⟨w, huw, hwNotLoop, hwNotAnc, hwv, _, _⟩ =>
     match w, huw, hwNotLoop, hwNotAnc, hwv with
     | .anchor, _, hwLoop, _, _ => False.elim (hwLoop rfl)
     | .base _, _, _, _, hwv' => False.elim (Bool.noConfusion hwv')
     | .pair a₀ b₀, huw', _, _, _ => False.elim (anchorEdge_no_in_pair u a₀ b₀ huw')
     | .comp m, huw', _, _, _ => False.elim (anchorEdge_no_in_comp u m huw')
     | .pairFst _ _, _, _, hwNoA, _ => False.elim (hwNoA rfl)
     | .pairSnd _ b, huw', _, _, hwv' =>
       match u, huw' with
       | .pair a₀ b₀, hPair =>
         let hAnd := (bool_and_eq_true_iff _ _).mp hPair
         have hb : b₀ = b := (fin_beq_iff b₀ b).mp hAnd.2
         match v, hwv' with
         | .base y, hby =>
           have hy : b = y := (fin_beq_iff b y).mp hby
           ⟨a₀, b₀, rfl, congrArg AnchorVertex.base (hb.trans hy).symm⟩
         | .anchor, hBad => False.elim (Bool.noConfusion hBad)
         | .pairFst _ _, hBad => False.elim (Bool.noConfusion hBad)
         | .pairSnd _ _, hBad => False.elim (Bool.noConfusion hBad)
         | .pair _ _, hBad => False.elim (Bool.noConfusion hBad)
         | .comp _, hBad => False.elim (Bool.noConfusion hBad)
       | .anchor, hBad => False.elim (Bool.noConfusion hBad)
       | .base _, hBad => False.elim (Bool.noConfusion hBad)
       | .pairFst _ _, hBad => False.elim (Bool.noConfusion hBad)
       | .pairSnd _ _, hBad => False.elim (Bool.noConfusion hBad)
       | .comp _, hBad => False.elim (Bool.noConfusion hBad),
   fun ⟨a, b, hu, hv⟩ =>
     hu ▸ hv ▸ (anchorGraph_fPairSnd_iff a b b).mpr rfl⟩

theorem anchorGraph_fCompMem_iff_exists {n : Nat} (u v : AnchorVertex n) :
    RelFormula.eval anchorEdge (pairEnv u v .anchor) fCompMem ↔
      ∃ (m : Fin (pow2 n)) (i : Fin n), u = .comp m ∧ v = .base i ∧ bitAt m.val i.val = true :=
  ⟨fun ⟨huNotLoop, hNoIn, huv, ⟨z, hzz, hzv⟩, _⟩ =>
     match u, huNotLoop, hNoIn, huv with
     | .anchor, huL, _, _ => False.elim (huL rfl)
     | .base _, _, hNoIn', _ => False.elim (hNoIn' ⟨.anchor, rfl⟩)
     | .pairFst a b, _, hNoIn', _ =>
       False.elim (hNoIn' ⟨.pair a b, (bool_and_eq_true_iff _ _).mpr ⟨natEqb_refl a.val, natEqb_refl b.val⟩⟩)
     | .pairSnd a b, _, hNoIn', _ =>
       False.elim (hNoIn' ⟨.pair a b, (bool_and_eq_true_iff _ _).mpr ⟨natEqb_refl a.val, natEqb_refl b.val⟩⟩)
     | .pair _ _, _, _, huv' =>
       have hz : z = .anchor := (anchorEdge_self_loop_iff z).mp hzz
       have hAv : anchorEdge .anchor v := hz ▸ hzv
       match v, huv', hAv with
       | .anchor, hBad, _ => False.elim (Bool.noConfusion hBad)
       | .base _, hBad, _ => False.elim (Bool.noConfusion hBad)
       | .pair _ _, hBad, _ => False.elim (Bool.noConfusion hBad)
       | .comp _, hBad, _ => False.elim (Bool.noConfusion hBad)
       | .pairFst _ _, _, hBad => False.elim (Bool.noConfusion hBad)
       | .pairSnd _ _, _, hBad => False.elim (Bool.noConfusion hBad)
     | .comp m, _, _, huv' =>
       match v, huv' with
       | .base i, hBit => ⟨m, i, rfl, rfl, hBit⟩
       | .anchor, hBad => False.elim (Bool.noConfusion hBad)
       | .pairFst _ _, hBad => False.elim (Bool.noConfusion hBad)
       | .pairSnd _ _, hBad => False.elim (Bool.noConfusion hBad)
       | .pair _ _, hBad => False.elim (Bool.noConfusion hBad)
       | .comp _, hBad => False.elim (Bool.noConfusion hBad),
   fun ⟨m, i, hu, hv, hBit⟩ =>
     hu ▸ hv ▸ (anchorGraph_fCompMem_iff m i).mpr hBit⟩

/-! ## 2. Mutual Interpretation: Named Corpus Fragment ↔ Typed `Init` Fragment (`0` Axioms) -/

/-- Named finite typed `Init` value fragment: base elements, ordered pairs, and finite
comprehension subsets. -/
inductive TypedFinVal (n : Nat) : Type where
  | elem : Fin n → TypedFinVal n
  | pair : Fin n → Fin n → TypedFinVal n
  | sub : Fin (pow2 n) → TypedFinVal n

/-- Embedding of `TypedFinVal n` into `AnchorVertex n`. -/
def toAnchor {n : Nat} : TypedFinVal n → AnchorVertex n
  | .elem i => .base i
  | .pair a b => .pair a b
  | .sub m => .comp m

/-- Partial inverse decoding `AnchorVertex n` back into `TypedFinVal n`. -/
def fromAnchor {n : Nat} : AnchorVertex n → Option (TypedFinVal n)
  | .base i => some (.elem i)
  | .pair a b => some (.pair a b)
  | .comp m => some (.sub m)
  | .anchor => none
  | .pairFst _ _ => none
  | .pairSnd _ _ => none

theorem fromAnchor_toAnchor_eq_some {n : Nat} :
    ∀ v : TypedFinVal n, fromAnchor (toAnchor v) = some v
  | .elem _ => rfl
  | .pair _ _ => rfl
  | .sub _ => rfl

theorem toAnchor_injective {n : Nat} {v₁ v₂ : TypedFinVal n}
    (h : toAnchor v₁ = toAnchor v₂) : v₁ = v₂ :=
  have hOpt : some v₁ = some v₂ :=
    (fromAnchor_toAnchor_eq_some v₁).symm.trans
      ((congrArg fromAnchor h).trans (fromAnchor_toAnchor_eq_some v₂))
  Option.some.inj hOpt

/-- Named open-ended query language over `TypedFinVal n`. -/
inductive TypedQuery : Type where
  | eqVal : Nat → Nat → TypedQuery
  | isElem : Nat → TypedQuery
  | isFst : Nat → Nat → TypedQuery
  | isSnd : Nat → Nat → TypedQuery
  | inSub : Nat → Nat → TypedQuery
  | bot : TypedQuery
  | imp : TypedQuery → TypedQuery → TypedQuery
  | conj : TypedQuery → TypedQuery → TypedQuery
  | disj : TypedQuery → TypedQuery → TypedQuery

/-- Direct typed `Init` semantics of `TypedQuery` under variable environment `env`. -/
def TypedQuery.eval (n : Nat) (env : Nat → TypedFinVal n) : TypedQuery → Prop
  | .eqVal i j => env i = env j
  | .isElem i => ∃ x : Fin n, env i = .elem x
  | .isFst p x => ∃ a b : Fin n, env p = .pair a b ∧ env x = .elem a
  | .isSnd p y => ∃ a b : Fin n, env p = .pair a b ∧ env y = .elem b
  | .inSub s x => ∃ (m : Fin (pow2 n)) (i : Fin n),
      env s = .sub m ∧ env x = .elem i ∧ bitAt m.val i.val = true
  | .bot => False
  | .imp φ ψ => TypedQuery.eval n env φ → TypedQuery.eval n env ψ
  | .conj φ ψ => TypedQuery.eval n env φ ∧ TypedQuery.eval n env ψ
  | .disj φ ψ => TypedQuery.eval n env φ ∨ TypedQuery.eval n env ψ

/-- Named corpus relational fragment syntax corresponding 1-to-1 with translated anchored
relational queries. -/
inductive CorpusRelFrag : Type where
  | eqRel : Nat → Nat → CorpusRelFrag
  | baseRel : Nat → CorpusRelFrag
  | pairFstRel : Nat → Nat → CorpusRelFrag
  | pairSndRel : Nat → Nat → CorpusRelFrag
  | memRel : Nat → Nat → CorpusRelFrag
  | bot : CorpusRelFrag
  | imp : CorpusRelFrag → CorpusRelFrag → CorpusRelFrag
  | conj : CorpusRelFrag → CorpusRelFrag → CorpusRelFrag
  | disj : CorpusRelFrag → CorpusRelFrag → CorpusRelFrag

/-- Variable index map placing `anchor` at index `0` and shifting user variable `k` to `k + 1`. -/
def encodeEnv {n : Nat} (env : Nat → TypedFinVal n) : Nat → AnchorVertex n
  | 0 => .anchor
  | k + 1 => toAnchor (env k)

/-- Renumbering map routing `RelFormula` free variables `(0 ↦ uIdx + 1, 1 ↦ vIdx + 1, _ ↦ 0)`. -/
def pairSlotMap (uIdx vIdx : Nat) : Nat → Nat
  | 0 => uIdx + 1
  | 1 => vIdx + 1
  | _ + 2 => 0

theorem encodeEnv_comp_pairSlotMap {n : Nat} (env : Nat → TypedFinVal n) (uIdx vIdx : Nat) :
    ∀ k : Nat, encodeEnv env (pairSlotMap uIdx vIdx k) =
      pairEnv (toAnchor (env uIdx)) (toAnchor (env vIdx)) .anchor k
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- Compile `CorpusRelFrag` directly into `RelFormula` inside the anchored graph language. -/
def CorpusRelFrag.toRelFormula : CorpusRelFrag → RelFormula
  | .eqRel i j => .eq (i + 1) (j + 1)
  | .baseRel i => substVars (fun _ => i + 1) fBaseRel
  | .pairFstRel p x => substVars (pairSlotMap p x) fPairFst
  | .pairSndRel p y => substVars (pairSlotMap p y) fPairSnd
  | .memRel s x => substVars (pairSlotMap s x) fCompMem
  | .bot => .bot
  | .imp φ ψ => .imp φ.toRelFormula ψ.toRelFormula
  | .conj φ ψ => .conj φ.toRelFormula ψ.toRelFormula
  | .disj φ ψ => .disj φ.toRelFormula ψ.toRelFormula

/-- Syntactic bijection from `TypedQuery` to `CorpusRelFrag`. -/
def TypedQuery.toCorpusRelFrag : TypedQuery → CorpusRelFrag
  | .eqVal i j => .eqRel i j
  | .isElem i => .baseRel i
  | .isFst p x => .pairFstRel p x
  | .isSnd p y => .pairSndRel p y
  | .inSub s x => .memRel s x
  | .bot => .bot
  | .imp φ ψ => .imp φ.toCorpusRelFrag ψ.toCorpusRelFrag
  | .conj φ ψ => .conj φ.toCorpusRelFrag ψ.toCorpusRelFrag
  | .disj φ ψ => .disj φ.toCorpusRelFrag ψ.toCorpusRelFrag

/-- Inverse syntactic bijection from `CorpusRelFrag` to `TypedQuery`. -/
def CorpusRelFrag.toTypedQuery : CorpusRelFrag → TypedQuery
  | .eqRel i j => .eqVal i j
  | .baseRel i => .isElem i
  | .pairFstRel p x => .isFst p x
  | .pairSndRel p y => .isSnd p y
  | .memRel s x => .inSub s x
  | .bot => .bot
  | .imp φ ψ => .imp φ.toTypedQuery ψ.toTypedQuery
  | .conj φ ψ => .conj φ.toTypedQuery ψ.toTypedQuery
  | .disj φ ψ => .disj φ.toTypedQuery ψ.toTypedQuery

/-- Structural two-argument congruence helper (`0` axioms). -/
def congrArg₂ {α : Type} {β : Type} {γ : Type} (f : α → β → γ)
    {x₁ x₂ : α} {y₁ y₂ : β} (hx : x₁ = x₂) (hy : y₁ = y₂) : f x₁ y₁ = f x₂ y₂ :=
  hx ▸ hy ▸ rfl

theorem toTypedQuery_toCorpusRelFrag :
    ∀ φ : TypedQuery, φ.toCorpusRelFrag.toTypedQuery = φ
  | .eqVal _ _ => rfl
  | .isElem _ => rfl
  | .isFst _ _ => rfl
  | .isSnd _ _ => rfl
  | .inSub _ _ => rfl
  | .bot => rfl
  | .imp φ ψ => congrArg₂ TypedQuery.imp (toTypedQuery_toCorpusRelFrag φ) (toTypedQuery_toCorpusRelFrag ψ)
  | .conj φ ψ => congrArg₂ TypedQuery.conj (toTypedQuery_toCorpusRelFrag φ) (toTypedQuery_toCorpusRelFrag ψ)
  | .disj φ ψ => congrArg₂ TypedQuery.disj (toTypedQuery_toCorpusRelFrag φ) (toTypedQuery_toCorpusRelFrag ψ)

theorem toCorpusRelFrag_toTypedQuery :
    ∀ ψ : CorpusRelFrag, ψ.toTypedQuery.toCorpusRelFrag = ψ
  | .eqRel _ _ => rfl
  | .baseRel _ => rfl
  | .pairFstRel _ _ => rfl
  | .pairSndRel _ _ => rfl
  | .memRel _ _ => rfl
  | .bot => rfl
  | .imp φ ψ => congrArg₂ CorpusRelFrag.imp (toCorpusRelFrag_toTypedQuery φ) (toCorpusRelFrag_toTypedQuery ψ)
  | .conj φ ψ => congrArg₂ CorpusRelFrag.conj (toCorpusRelFrag_toTypedQuery φ) (toCorpusRelFrag_toTypedQuery ψ)
  | .disj φ ψ => congrArg₂ CorpusRelFrag.disj (toCorpusRelFrag_toTypedQuery φ) (toCorpusRelFrag_toTypedQuery ψ)

theorem translateToRel_exact (n : Nat) (env : Nat → TypedFinVal n) :
    ∀ φ : TypedQuery,
      TypedQuery.eval n env φ ↔
        RelFormula.eval anchorEdge (encodeEnv env) φ.toCorpusRelFrag.toRelFormula
  | .eqVal _ _ =>
    ⟨fun h => congrArg toAnchor h, fun h => toAnchor_injective h⟩
  | .isElem i =>
    have hSub := relFormula_eval_substVars anchorEdge fBaseRel (fun _ => i + 1) (encodeEnv env)
    have hNode := anchorGraph_fBase_iff (toAnchor (env i))
    have hLift : (∃ x : Fin n, env i = .elem x) ↔ (∃ x : Fin n, toAnchor (env i) = .base x) :=
      ⟨fun ⟨x, hx⟩ => ⟨x, congrArg toAnchor hx⟩,
       fun ⟨x, hx⟩ => ⟨x, toAnchor_injective hx⟩⟩
    Iff.trans hLift (Iff.trans hNode.symm hSub.symm)
  | .isFst p x =>
    have hSub := relFormula_eval_substVars anchorEdge fPairFst (pairSlotMap p x) (encodeEnv env)
    have hExt := relFormula_eval_ext anchorEdge (encodeEnv_comp_pairSlotMap env p x) (φ := fPairFst)
    have hNode := anchorGraph_fPairFst_iff_exists (toAnchor (env p)) (toAnchor (env x))
    have hLift :
        (∃ a b : Fin n, env p = .pair a b ∧ env x = .elem a) ↔
          (∃ a b : Fin n, toAnchor (env p) = .pair a b ∧ toAnchor (env x) = .base a) :=
      ⟨fun ⟨a, b, hp, hx⟩ => ⟨a, b, congrArg toAnchor hp, congrArg toAnchor hx⟩,
       fun ⟨a, b, hp, hx⟩ => ⟨a, b, toAnchor_injective hp, toAnchor_injective hx⟩⟩
    Iff.trans hLift (Iff.trans hNode.symm (Iff.trans hExt.symm hSub.symm))
  | .isSnd p y =>
    have hSub := relFormula_eval_substVars anchorEdge fPairSnd (pairSlotMap p y) (encodeEnv env)
    have hExt := relFormula_eval_ext anchorEdge (encodeEnv_comp_pairSlotMap env p y) (φ := fPairSnd)
    have hNode := anchorGraph_fPairSnd_iff_exists (toAnchor (env p)) (toAnchor (env y))
    have hLift :
        (∃ a b : Fin n, env p = .pair a b ∧ env y = .elem b) ↔
          (∃ a b : Fin n, toAnchor (env p) = .pair a b ∧ toAnchor (env y) = .base b) :=
      ⟨fun ⟨a, b, hp, hy⟩ => ⟨a, b, congrArg toAnchor hp, congrArg toAnchor hy⟩,
       fun ⟨a, b, hp, hy⟩ => ⟨a, b, toAnchor_injective hp, toAnchor_injective hy⟩⟩
    Iff.trans hLift (Iff.trans hNode.symm (Iff.trans hExt.symm hSub.symm))
  | .inSub s x =>
    have hSub := relFormula_eval_substVars anchorEdge fCompMem (pairSlotMap s x) (encodeEnv env)
    have hExt := relFormula_eval_ext anchorEdge (encodeEnv_comp_pairSlotMap env s x) (φ := fCompMem)
    have hNode := anchorGraph_fCompMem_iff_exists (toAnchor (env s)) (toAnchor (env x))
    have hLift :
        (∃ (m : Fin (pow2 n)) (i : Fin n), env s = .sub m ∧ env x = .elem i ∧ bitAt m.val i.val = true) ↔
          (∃ (m : Fin (pow2 n)) (i : Fin n),
            toAnchor (env s) = .comp m ∧ toAnchor (env x) = .base i ∧ bitAt m.val i.val = true) :=
      ⟨fun ⟨m, i, hs, hx, hb⟩ => ⟨m, i, congrArg toAnchor hs, congrArg toAnchor hx, hb⟩,
       fun ⟨m, i, hs, hx, hb⟩ => ⟨m, i, toAnchor_injective hs, toAnchor_injective hx, hb⟩⟩
    Iff.trans hLift (Iff.trans hNode.symm (Iff.trans hExt.symm hSub.symm))
  | .bot => Iff.rfl
  | .imp φ ψ =>
    have ih₁ := translateToRel_exact n env φ
    have ih₂ := translateToRel_exact n env ψ
    ⟨fun h p => ih₂.mp (h (ih₁.mpr p)), fun h p => ih₂.mpr (h (ih₁.mp p))⟩
  | .conj φ ψ =>
    have ih₁ := translateToRel_exact n env φ
    have ih₂ := translateToRel_exact n env ψ
    ⟨fun ⟨p, q⟩ => ⟨ih₁.mp p, ih₂.mp q⟩, fun ⟨p, q⟩ => ⟨ih₁.mpr p, ih₂.mpr q⟩⟩
  | .disj φ ψ =>
    have ih₁ := translateToRel_exact n env φ
    have ih₂ := translateToRel_exact n env ψ
    ⟨fun h => match h with | .inl p => .inl (ih₁.mp p) | .inr q => .inr (ih₂.mp q),
     fun h => match h with | .inl p => .inl (ih₁.mpr p) | .inr q => .inr (ih₂.mpr q)⟩

theorem translateFromRel_exact (n : Nat) (env : Nat → TypedFinVal n) (ψ : CorpusRelFrag) :
    RelFormula.eval anchorEdge (encodeEnv env) ψ.toRelFormula ↔
      TypedQuery.eval n env ψ.toTypedQuery :=
  have hEq : ψ.toTypedQuery.toCorpusRelFrag.toRelFormula = ψ.toRelFormula :=
    congrArg CorpusRelFrag.toRelFormula (toCorpusRelFrag_toTypedQuery ψ)
  (hEq ▸ translateToRel_exact n env ψ.toTypedQuery).symm

/-- Named witness for bidirectional mutual interpretation between `CorpusRelFrag` (over
`anchorGraph n`) and `TypedQuery` (over `TypedFinVal n`). -/
structure MutualInterpretationWitness : Prop where
  val_roundtrip : ∀ (n : Nat) (v : TypedFinVal n), fromAnchor (toAnchor v) = some v
  syntax_roundtrip_fwd : ∀ φ : TypedQuery, φ.toCorpusRelFrag.toTypedQuery = φ
  syntax_roundtrip_bwd : ∀ ψ : CorpusRelFrag, ψ.toTypedQuery.toCorpusRelFrag = ψ
  forward_semantics :
    ∀ (n : Nat) (env : Nat → TypedFinVal n) (φ : TypedQuery),
      TypedQuery.eval n env φ ↔
        RelFormula.eval anchorEdge (encodeEnv env) φ.toCorpusRelFrag.toRelFormula
  backward_semantics :
    ∀ (n : Nat) (env : Nat → TypedFinVal n) (ψ : CorpusRelFrag),
      RelFormula.eval anchorEdge (encodeEnv env) ψ.toRelFormula ↔
        TypedQuery.eval n env ψ.toTypedQuery

/-- **Mutual Interpretation Theorem (`mutual_interpretation_corpus_fragment_and_typed_init`,
`0` axioms):**
Establishes constructive syntax roundtrips and bidirectional semantic preservation between the
named relational corpus fragment and the finite typed `Init` fragment across all scales `n`. -/
theorem mutual_interpretation_corpus_fragment_and_typed_init :
    MutualInterpretationWitness where
  val_roundtrip _ v := fromAnchor_toAnchor_eq_some v
  syntax_roundtrip_fwd := toTypedQuery_toCorpusRelFrag
  syntax_roundtrip_bwd := toCorpusRelFrag_toTypedQuery
  forward_semantics := translateToRel_exact
  backward_semantics := translateFromRel_exact

/-! ## 3. Pairing and Power Dichotomy (`no_internal_unbounded_power`, `0` Axioms) -/

/-- Claim that a relational structure `(α, Mem)` internally represents every predicate on `α`. -/
def HasInternalFullPower (α : Type) (Mem : α → α → Prop) : Prop :=
  ∀ P : α → Prop, ∃ c : α, ∀ x : α, Mem x c ↔ P x

/-- **Universal Cantor/Lawvere Unbounded Power Obstruction (`no_internal_unbounded_power`):**
No relational carrier `(α, Mem)` can internally code its own full powerset (`P x := ¬ Mem x x`). -/
theorem no_internal_unbounded_power (α : Type) (Mem : α → α → Prop) :
    ¬ HasInternalFullPower α Mem :=
  fun hFull =>
    match hFull (fun x => ¬ Mem x x) with
    | ⟨c, hc⟩ =>
      have hNot : ¬ Mem c c := fun hcc => (hc c).mp hcc hcc
      hNot ((hc c).mpr hNot)

/-- Sharp dichotomy between finite-scale anchored pairing/bounded comprehension (realized for
every `n` and mutually interpreted with typed `Init`) and full internal powerset (impossible on
any first-order carrier). -/
structure PairingAndPowerDichotomyWitness : Prop where
  finite_anchored_power_all_scales :
    ∀ n : Nat, Nonempty (AnchoredFragmentSpec (anchorGraph n) (Fin n))
  mutual_interpretation : MutualInterpretationWitness
  no_unbounded_internal_power :
    ∀ (α : Type) (Mem : α → α → Prop), ¬ HasInternalFullPower α Mem

theorem pairing_and_power_dichotomy : PairingAndPowerDichotomyWitness where
  finite_anchored_power_all_scales n := ⟨anchorGraph_satisfies_spec n⟩
  mutual_interpretation := mutual_interpretation_corpus_fragment_and_typed_init
  no_unbounded_internal_power := no_internal_unbounded_power

/-! ## 4. Fixed-Benchmark Expressive Minimality (`0` Axioms) -/

/-- Enumeration of the seven irreducible mother-basis pillars in `KernelPillarModel`. -/
inductive PillarId : Type where
  | p1 : PillarId
  | p2 : PillarId
  | p3 : PillarId
  | p4 : PillarId
  | p5 : PillarId
  | p6 : PillarId
  | p7 : PillarId

/-- Structural `Nat` index of each `PillarId` (`0` axioms). -/
def pillarIdx : PillarId → Nat
  | .p1 => 0
  | .p2 => 1
  | .p3 => 2
  | .p4 => 3
  | .p5 => 4
  | .p6 => 5
  | .p7 => 6

/-- Boolean equality on `PillarId` via `natEqb` (zero `_sparseCasesOn`, `0` axioms). -/
def pillarEqb (a b : PillarId) : Bool :=
  natEqb (pillarIdx a) (pillarIdx b)

theorem pillarEqb_refl (i : PillarId) : pillarEqb i i = true :=
  natEqb_refl (pillarIdx i)

theorem pillarEqb_eq {i j : PillarId} (h : pillarEqb i j = true) : i = j := by
  cases i <;> cases j <;> first | rfl | exact False.elim (Bool.noConfusion (show false = true from h))

/-- Assign each `PillarId` its exact predicate on `KernelPillarModel`. -/
def holdsPillar : PillarId → KernelPillarModel → Prop
  | .p1, m => PillarModalClosure m
  | .p2, m => PillarDissipativeBalance m
  | .p3, m => PillarTurnaroundDeadline m
  | .p4, m => PillarGluingConsistency m
  | .p5, m => PillarOpenDiagonal m
  | .p6, m => PillarFinitePrefixNonCert m
  | .p7, m => PillarEvaluativeIndep m

/-- Separating countermodel violating strictly the target `PillarId`. -/
def counterModelOf : PillarId → KernelPillarModel
  | .p1 => model_missing_P1
  | .p2 => model_missing_P2
  | .p3 => model_missing_P3
  | .p4 => model_missing_P4
  | .p5 => model_missing_P5
  | .p6 => model_missing_P6
  | .p7 => model_missing_P7

theorem model_all_holds_pillar : ∀ i : PillarId, holdsPillar i model_all_holds
  | .p1 => model_all_holds_p1
  | .p2 => model_all_holds_p2
  | .p3 => model_all_holds_p3
  | .p4 => model_all_holds_p4
  | .p5 => model_all_holds_p5
  | .p6 => model_all_holds_p6
  | .p7 => model_all_holds_p7

theorem counterModelOf_violates_self : ∀ i : PillarId, ¬ holdsPillar i (counterModelOf i)
  | .p1 => model_missing_P1_refutes
  | .p2 => model_missing_P2_refutes
  | .p3 => model_missing_P3_refutes
  | .p4 => model_missing_P4_refutes
  | .p5 => model_missing_P5_refutes
  | .p6 => model_missing_P6_refutes
  | .p7 => model_missing_P7_refutes

theorem counterModelOf_keeps_other :
    ∀ i j : PillarId, pillarEqb i j = false → holdsPillar j (counterModelOf i)
  | .p1, .p1, h => False.elim (Bool.noConfusion h)
  | .p1, .p2, _ => model_all_holds_p2
  | .p1, .p3, _ => model_all_holds_p3
  | .p1, .p4, _ => model_all_holds_p4
  | .p1, .p5, _ => model_all_holds_p5
  | .p1, .p6, _ => model_all_holds_p6
  | .p1, .p7, _ => model_all_holds_p7
  | .p2, .p1, _ => model_all_holds_p1
  | .p2, .p2, h => False.elim (Bool.noConfusion h)
  | .p2, .p3, _ => model_all_holds_p3
  | .p2, .p4, _ => model_all_holds_p4
  | .p2, .p5, _ => model_all_holds_p5
  | .p2, .p6, _ => model_all_holds_p6
  | .p2, .p7, _ => model_all_holds_p7
  | .p3, .p1, _ => model_all_holds_p1
  | .p3, .p2, _ => model_all_holds_p2
  | .p3, .p3, h => False.elim (Bool.noConfusion h)
  | .p3, .p4, _ => model_all_holds_p4
  | .p3, .p5, _ => model_all_holds_p5
  | .p3, .p6, _ => model_all_holds_p6
  | .p3, .p7, _ => model_all_holds_p7
  | .p4, .p1, _ => model_all_holds_p1
  | .p4, .p2, _ => model_all_holds_p2
  | .p4, .p3, _ => model_all_holds_p3
  | .p4, .p4, h => False.elim (Bool.noConfusion h)
  | .p4, .p5, _ => model_all_holds_p5
  | .p4, .p6, _ => model_all_holds_p6
  | .p4, .p7, _ => model_all_holds_p7
  | .p5, .p1, _ => model_all_holds_p1
  | .p5, .p2, _ => model_all_holds_p2
  | .p5, .p3, _ => model_all_holds_p3
  | .p5, .p4, _ => model_all_holds_p4
  | .p5, .p5, h => False.elim (Bool.noConfusion h)
  | .p5, .p6, _ => model_all_holds_p6
  | .p5, .p7, _ => model_all_holds_p7
  | .p6, .p1, _ => model_all_holds_p1
  | .p6, .p2, _ => model_all_holds_p2
  | .p6, .p3, _ => model_all_holds_p3
  | .p6, .p4, _ => model_all_holds_p4
  | .p6, .p5, _ => model_all_holds_p5
  | .p6, .p6, h => False.elim (Bool.noConfusion h)
  | .p6, .p7, _ => model_all_holds_p7
  | .p7, .p1, _ => model_all_holds_p1
  | .p7, .p2, _ => model_all_holds_p2
  | .p7, .p3, _ => model_all_holds_p3
  | .p7, .p4, _ => model_all_holds_p4
  | .p7, .p5, _ => model_all_holds_p5
  | .p7, .p6, _ => model_all_holds_p6
  | .p7, .p7, h => False.elim (Bool.noConfusion h)

/-- Satisfaction of a selected sub-signature `sig : PillarId → Bool` on model `m`. -/
def SatisfiesSig (sig : PillarId → Bool) (m : KernelPillarModel) : Prop :=
  ∀ i : PillarId, sig i = true → holdsPillar i m

/-- A signature `sig` realizes expressive benchmark `bench` iff `sig` holds on `model_all_holds`
and separates `counterModelOf i` for every benchmarked pillar `bench i = true`. -/
def ExpressesBenchmark (bench sig : PillarId → Bool) : Prop :=
  SatisfiesSig sig model_all_holds ∧ ∀ i : PillarId, bench i = true → ¬ SatisfiesSig sig (counterModelOf i)

/-- **Exact Fixed-Benchmark Signature Characterization
(`benchmark_exact_signature_characterization`):**
For any benchmark mask `bench` and any candidate sub-signature `sig`, `sig` expresses `bench`
iff `sig` contains every pillar required by `bench`. -/
theorem benchmark_exact_signature_characterization (bench sig : PillarId → Bool) :
    ExpressesBenchmark bench sig ↔ (∀ i : PillarId, bench i = true → sig i = true) :=
  ⟨fun ⟨_, hSep⟩ i hBi =>
     match hSi : sig i with
     | true => rfl
     | false =>
       False.elim (hSep i hBi (fun j hSj =>
         match hEq : pillarEqb i j with
         | true =>
           have hij : i = j := pillarEqb_eq hEq
           False.elim (Bool.noConfusion ((hij ▸ hSi).symm.trans hSj))
         | false => counterModelOf_keeps_other i j hEq)),
   fun hCov =>
     ⟨fun i _ => model_all_holds_pillar i,
      fun i hBi hSat => counterModelOf_violates_self i (hSat i (hCov i hBi))⟩⟩

/-- Benchmark omitting strictly pillar `i₀`. -/
def dropPillar (i₀ : PillarId) : PillarId → Bool :=
  fun i => !(pillarEqb i₀ i)

/-- Named witness certifying fixed-benchmark minimality of the 7-pillar signature AND the sharp
benchmark-relativity meta-boundary. -/
structure FixedBenchmarkMinimalityWitness : Prop where
  full_benchmark_iff_all :
    ∀ sig : PillarId → Bool,
      ExpressesBenchmark (fun _ => true) sig ↔ (∀ i : PillarId, sig i = true)
  strict_subsignature_fails_full :
    ∀ (sig : PillarId → Bool) (i₀ : PillarId),
      sig i₀ = false → ¬ ExpressesBenchmark (fun _ => true) sig
  benchmark_relativity :
    ∀ i₀ : PillarId,
      dropPillar i₀ i₀ = false ∧ ExpressesBenchmark (dropPillar i₀) (dropPillar i₀)

/-- **Fixed Seven-Pillar Benchmark Minimality & Benchmark-Relativity Wall
(`fixed_seven_pillar_benchmark_minimality`):**
Proves that relative to the full 7-pillar resource benchmark (`P1`–`P7`), every strict
sub-signature fails, whereas under any weakened benchmark omitting `i₀`, the smaller signature
`dropPillar i₀` succeeds (`no_benchmark_free_absolute_minimality`). -/
theorem fixed_seven_pillar_benchmark_minimality : FixedBenchmarkMinimalityWitness where
  full_benchmark_iff_all sig :=
    have hEq := benchmark_exact_signature_characterization (fun _ => true) sig
    ⟨fun hExp i => (hEq.mp hExp) i rfl, fun hAll => hEq.mpr (fun i _ => hAll i)⟩
  strict_subsignature_fails_full sig i₀ hFalse hExp :=
    have hAll := (benchmark_exact_signature_characterization (fun _ => true) sig).mp hExp i₀ rfl
    Bool.noConfusion (hFalse.symm.trans hAll)
  benchmark_relativity i₀ :=
    ⟨by unfold dropPillar; rw [pillarEqb_refl i₀]; rfl,
     (benchmark_exact_signature_characterization (dropPillar i₀) (dropPillar i₀)).mpr (fun _ h => h)⟩

theorem no_benchmark_free_absolute_minimality (i₀ : PillarId) :
    dropPillar i₀ i₀ = false ∧ ExpressesBenchmark (dropPillar i₀) (dropPillar i₀) :=
  fixed_seven_pillar_benchmark_minimality.benchmark_relativity i₀

/-! ## 5. Package Master Synthesis (`0` Axioms) -/

/-- Named synthesis witness closing `08-METHOD.md` `## Open` pairing/power mutual interpretation
and fixed-benchmark expressive minimality (`[]` axioms). -/
structure ExpressiveMinimalityAndFragmentWitness : Prop where
  mutual_interpretation : MutualInterpretationWitness
  pairing_power_dichotomy : PairingAndPowerDichotomyWitness
  benchmark_minimality : FixedBenchmarkMinimalityWitness

/-- **Master Expressive Minimality & Fragment Synthesis
(`expressive_minimality_and_fragment_synthesis`, `0` axioms):**
Collects mutual interpretation with `TypedFinVal`, universal no-internal-unbounded-power, and
fixed-benchmark minimality into a single `0`-axiom witness. -/
theorem expressive_minimality_and_fragment_synthesis :
    ExpressiveMinimalityAndFragmentWitness where
  mutual_interpretation := mutual_interpretation_corpus_fragment_and_typed_init
  pairing_power_dichotomy := pairing_and_power_dichotomy
  benchmark_minimality := fixed_seven_pillar_benchmark_minimality

end ExpressiveMinimalityAndFragment
end MetamathematicalMinimalBasis
