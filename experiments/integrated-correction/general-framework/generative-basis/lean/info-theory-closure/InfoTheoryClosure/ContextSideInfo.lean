import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.EvaluativeIndependence

/-!
# Context-Assisted Side-Information Decoding & Polymorphic Factorization (`InfoTheoryClosure.ContextSideInfo`)

5 December 2026 (Row `FPC1`). Pure `0`-axiom (`Init` + `Becoming.Kernel.{Modal,FiniteCounting}` +
`Becoming.EvaluativeIndependence`, `0` Mathlib, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `sorry`, `0` warnings) deterministic relational kernel for context-assisted side-information coding:

1. **Context-Confusability Graph & Fiber Independence:**
   - `ContextConfusable compat m₁ m₂ := ∃ c, compat m₁ c ∧ compat m₂ c`
   - `FiberIndep compat q := ∀ m₁ m₂, q m₁ = q m₂ → ContextConfusable compat m₁ m₂ → m₁ = m₂`
2. **Deterministic `0`-Axiom Iff Theorems & Exact Duality with `Becoming.Kernel.Modal.exactSummary_iff_fibers`:**
   - `sideInfoDecodableRel_iff_fiberIndep`: lossless relational context-assisted decoding exists iff
     each symbol fiber is an independent set in the context-confusability graph (`0` axioms).
   - `sideInfoDecodableFn_iff_fiberIndep_on`: on any listed finite domain `ms : List M` with
     decidable symbol equality and compatibility, lossless functional decoding `D (q m) c = m`
     exists iff `FiberIndepOn ms compat q` (`0` axioms).
   - `exactSummary_on_compatState_iff_fiberIndep`: exact duality joining `FiberIndep` to
     `Becoming.Kernel.Modal.ExactSummary` on compatible `(msg, ctx)` pairs.
3. **Confusable-Clique Impossibility Wall:**
   - `confusable_clique_alphabet_lower_bound` & `clique_too_small_refutes_decoder`: any duplicate-free
     confusable clique `xs` forces `xs.length ≤ alph.length` via `FiniteCounting.no_injective_into_shorter_list`.
4. **Polymorphic Operator × Context Product Factorization (`O(1)` vs `O(k)`, aligned with `FPC4`):**
   - `ContextFiberFamily`: context-indexed fibered operator semantics `act : (c : Ctx) → Op → Dom c → Cod c`
     matching `FPC4`'s `IndexedContext` / `FiberOperator` interface.
   - `polymorphic_operator_factorization_saving` & `single_polymorphic_op_one_vs_k`: factoring
     `(Ctx × Op)` through `Op` with side-info `Ctx` compresses `k * m` monomorphic symbols down to `m`
     (`1` vs `k` for a single polymorphic operator), while `same_context_polysemy_cannot_collapse` proves
     sharp necessity (distinct operators sharing one context cannot be merged).
5. **Firewall 2 Evaluative Independence (`Becoming.Kernel.Modal.ParamIndep`):**
   - `sideInfo_compression_not_entails_value`: optimal lossless side-information coding never entails
     an external evaluative target admitting a counter-parameter.
-/

set_option genInjectivity false

namespace InfoTheoryClosure.ContextSideInfo

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting

universe u v w x

/-! ## 1. Context-Confusability Graph & Symbol-Fiber Independence -/

/-- Two messages `m₁, m₂` are context-confusable when some context `c` is compatible with both. -/
def ContextConfusable {M : Type u} {C : Type v} (compat : M → C → Prop) (m₁ m₂ : M) : Prop :=
  ∃ c : C, compat m₁ c ∧ compat m₂ c

theorem contextConfusable_symm {M : Type u} {C : Type v} {compat : M → C → Prop}
    {m₁ m₂ : M} (h : ContextConfusable compat m₁ m₂) : ContextConfusable compat m₂ m₁ :=
  match h with
  | ⟨c, h₁, h₂⟩ => ⟨c, h₂, h₁⟩

theorem contextConfusable_refl_of_compat {M : Type u} {C : Type v} {compat : M → C → Prop}
    {m : M} {c : C} (h : compat m c) : ContextConfusable compat m m :=
  ⟨c, h, h⟩

/-- Every symbol fiber `{m | q m = s}` is an independent set in `ContextConfusable compat`:
no two distinct messages sharing both a symbol and a compatible context exist. -/
def FiberIndep {M : Type u} {C : Type v} {Sym : Type w}
    (compat : M → C → Prop) (q : M → Sym) : Prop :=
  ∀ m₁ m₂, q m₁ = q m₂ → ContextConfusable compat m₁ m₂ → m₁ = m₂

/-- Restricted symbol-fiber independence on a listed message domain `ms : List M`. -/
def FiberIndepOn {M : Type u} {C : Type v} {Sym : Type w}
    (ms : List M) (compat : M → C → Prop) (q : M → Sym) : Prop :=
  ∀ m₁, m₁ ∈ ms → ∀ m₂, m₂ ∈ ms → q m₁ = q m₂ → ContextConfusable compat m₁ m₂ → m₁ = m₂

theorem fiberIndepOn_of_fiberIndep {M : Type u} {C : Type v} {Sym : Type w}
    {ms : List M} {compat : M → C → Prop} {q : M → Sym}
    (h : FiberIndep compat q) : FiberIndepOn ms compat q :=
  fun m₁ _ m₂ _ hq hConf => h m₁ m₂ hq hConf

/-! ## 2. Deterministic `0`-Axiom Iff Theorems & Duality with `exactSummary_iff_fibers` -/

/-- Relational lossless context-assisted decodability: a decoder relation `D s c m'` identifies
the exact message `m` from its transmitted symbol `q m` and side-information context `c`. -/
def SideInfoDecodableRel {M : Type u} {C : Type v} {Sym : Type w}
    (compat : M → C → Prop) (q : M → Sym) : Prop :=
  ∃ D : Sym → C → M → Prop, ∀ m c, compat m c → ∀ m', D (q m) c m' ↔ m' = m

/-- Canonical relational decoder: `m'` matches symbol `s` and is compatible with context `c`. -/
def canonicalSideInfoRel {M : Type u} {C : Type v} {Sym : Type w}
    (compat : M → C → Prop) (q : M → Sym) (s : Sym) (c : C) (m' : M) : Prop :=
  q m' = s ∧ compat m' c

/-- **Unconditional `0`-Axiom Context-Assisted Decoding Iff (`sideInfoDecodableRel_iff_fiberIndep`):**
Lossless relational context-assisted decoding exists iff each symbol fiber of `q` is an independent
set in `ContextConfusable compat` (`0` axioms, zero decidability). -/
theorem sideInfoDecodableRel_iff_fiberIndep {M : Type u} {C : Type v} {Sym : Type w}
    (compat : M → C → Prop) (q : M → Sym) :
    SideInfoDecodableRel compat q ↔ FiberIndep compat q := by
  constructor
  · intro ⟨D, hD⟩ m₁ m₂ hq ⟨c, h₁, h₂⟩
    exact merged_reads_alike
      (reads := fun (pred : M → Prop) (m : M) => ∀ m', pred m' ↔ m' = m)
      (same := fun a b => a = b)
      (fun _ a b ha hb => (hb a).mp ((ha a).mpr rfl))
      (judge := fun s => D s c)
      hq (hD m₁ c h₁) (hD m₂ c h₂)
  · intro hInd
    refine ⟨canonicalSideInfoRel compat q, fun m c hmc m' => ?_⟩
    constructor
    · intro ⟨hq', hm'c⟩
      exact hInd m' m hq' ⟨c, hm'c, hmc⟩
    · intro hEq
      exact ⟨congrArg q hEq, hEq ▸ hmc⟩

/-- Unconditional necessity for functional decoders `D : Sym → C → M`: exact decoding `D (q m) c = m`
forces `FiberIndep compat q` (with zero finiteness or decidability hypotheses). -/
theorem sideInfoDecodableFn_implies_fiberIndep {M : Type u} {C : Type v} {Sym : Type w}
    (compat : M → C → Prop) (q : M → Sym)
    (hDec : ∃ D : Sym → C → M, ∀ m c, compat m c → D (q m) c = m) :
    FiberIndep compat q := by
  obtain ⟨D, hD⟩ := hDec
  intro m₁ m₂ hq ⟨c, h₁, h₂⟩
  exact merged_reads_alike
    (reads := fun w a => w = a)
    (same := fun a b => a = b)
    (fun _ _ _ ha hb => ha.symm.trans hb)
    (judge := fun s => D s c)
    hq (hD m₁ c h₁) (hD m₂ c h₂)

/-- Constructive `0`-axiom functional decoder on a listed domain `ms : List M` with decidable symbol
equality `eqSym` and decidable context compatibility `compatB`. -/
def sideInfoFindDecoder {M : Type u} {C : Type v} {Sym : Type w}
    (ms : List M) (q : M → Sym) (eqSym : Sym → Sym → Bool) (compatB : M → C → Bool)
    (fallback : M) (s : Sym) (c : C) : M :=
  match ms.find? (fun m => eqSym (q m) s && compatB m c) with
  | some m => m
  | none => fallback

/-- **Constructive `0`-Axiom Functional Decoding Iff (`sideInfoDecodableFn_iff_fiberIndep_on`):**
On any listed message domain `ms : List M` with decidable symbol equality and compatibility (and any
fallback `m₀ : M`), a total functional decoder `D : Sym → C → M` satisfying `D (q m) c = m` on all
compatible `(m ∈ ms, c)` exists iff `FiberIndepOn ms compat q`. -/
theorem sideInfoDecodableFn_iff_fiberIndep_on {M : Type u} {C : Type v} {Sym : Type w}
    (ms : List M) (compat : M → C → Prop) (q : M → Sym)
    (eqSym : Sym → Sym → Bool) (hEqSym : ∀ s₁ s₂, eqSym s₁ s₂ = true ↔ s₁ = s₂)
    (compatB : M → C → Bool) (hCompatB : ∀ m c, compatB m c = true ↔ compat m c)
    (m₀ : M) :
    (∃ D : Sym → C → M, ∀ m, m ∈ ms → ∀ c, compat m c → D (q m) c = m) ↔
      FiberIndepOn ms compat q := by
  constructor
  · intro ⟨D, hD⟩ m₁ hm₁ m₂ hm₂ hq ⟨c, h₁, h₂⟩
    exact merged_reads_alike
      (reads := fun w a => w = a)
      (same := fun a b => a = b)
      (fun _ _ _ ha hb => ha.symm.trans hb)
      (judge := fun s => D s c)
      hq (hD m₁ hm₁ c h₁) (hD m₂ hm₂ c h₂)
  · intro hInd
    refine ⟨sideInfoFindDecoder ms q eqSym compatB m₀, fun m hm c hmc => ?_⟩
    unfold sideInfoFindDecoder
    cases hFind : ms.find? (fun m' => eqSym (q m') (q m) && compatB m' c) with
    | some m' =>
      have hm'Mem : m' ∈ ms := ListTests.mem_of_find_some hFind
      have hPred : (eqSym (q m') (q m) && compatB m' c) = true :=
        ListTests.find_some (p := fun m' => eqSym (q m') (q m) && compatB m' c) hFind
      have hBoth := ListTests.and_true_iff.mp hPred
      have hqEq : q m' = q m := (hEqSym (q m') (q m)).mp hBoth.1
      have hm'c : compat m' c := (hCompatB m' c).mp hBoth.2
      exact hInd m' hm'Mem m hm hqEq ⟨c, hm'c, hmc⟩
    | none =>
      have hNone := ListTests.find_none_iff.mp hFind m hm
      have hTrue : (eqSym (q m) (q m) && compatB m c) = true :=
        ListTests.and_true_iff.mpr ⟨(hEqSym (q m) (q m)).mpr rfl, (hCompatB m c).mpr hmc⟩
      exact Bool.noConfusion (hTrue.symm.trans hNone)

/-- Compatible message-context pair witness (the fibered state space for `ExactSummary` duality). -/
structure CompatState {M : Type u} {C : Type v} (compat : M → C → Prop) where
  msg : M
  ctx : C
  ok : compat msg ctx

/-- **Exact Duality with `Becoming.Kernel.Modal.exactSummary_iff_fibers`:**
`q : M → Sym` has independent symbol fibers in `ContextConfusable compat` iff the paired summary
`(q st.msg, st.ctx)` is an `ExactSummary` of message identity on `CompatState compat`. -/
theorem exactSummary_on_compatState_iff_fiberIndep {M : Type u} {C : Type v} {Sym : Type w}
    (compat : M → C → Prop) (q : M → Sym) :
    ExactSummary (fun (target : M) (st : CompatState compat) => st.msg = target)
      (fun st => (q st.msg, st.ctx)) ↔ FiberIndep compat q :=
  (exactSummary_iff_fibers (fun (target : M) (st : CompatState compat) => st.msg = target)
      (fun st => (q st.msg, st.ctx))).trans
    ⟨fun hFib m₁ m₂ hq ⟨c, h₁, h₂⟩ =>
       have hPair : (q m₁, c) = (q m₂, c) := congrArg (fun s => (s, c)) hq
       have hCtx := hFib ⟨m₁, c, h₁⟩ ⟨m₂, c, h₂⟩ hPair m₁
       (hCtx.mp rfl).symm,
     fun hInd st₁ st₂ hPair _ =>
       have hq : q st₁.msg = q st₂.msg := congrArg Prod.fst hPair
       have hc : st₁.ctx = st₂.ctx := congrArg Prod.snd hPair
       have hOk₂ : compat st₂.msg st₁.ctx := hc ▸ st₂.ok
       have hMsg : st₁.msg = st₂.msg := hInd st₁.msg st₂.msg hq ⟨st₁.ctx, st₁.ok, hOk₂⟩
       ⟨fun h => hMsg.symm.trans h, fun h => hMsg.trans h⟩⟩

/-! ## 3. Confusable-Clique Impossibility Wall (`0` Axioms) -/

/-- **Confusable-Clique Alphabet Lower Bound (`confusable_clique_alphabet_lower_bound`):**
If `xs : List M` is duplicate-free and pairwise context-confusable, any `FiberIndepOn xs compat q`
mapping `xs` into `alph : List Sym` must satisfy `xs.length ≤ alph.length`. -/
theorem confusable_clique_alphabet_lower_bound {M : Type u} {C : Type v} {Sym : Type w}
    (compat : M → C → Prop) (q : M → Sym) (xs : List M) (alph : List Sym)
    (hDist : Distinct xs)
    (hClique : ∀ m₁, m₁ ∈ xs → ∀ m₂, m₂ ∈ xs → ContextConfusable compat m₁ m₂)
    (hCover : ∀ m, m ∈ xs → q m ∈ alph)
    (hInd : FiberIndepOn xs compat q) :
    xs.length ≤ alph.length := by
  cases Nat.lt_or_ge alph.length xs.length with
  | inl hShort =>
    exact False.elim (no_injective_into_shorter_list hDist q hCover
      (fun m₁ m₂ hm₁ hm₂ hq => hInd m₁ hm₁ m₂ hm₂ hq (hClique m₁ hm₁ m₂ hm₂)) hShort)
  | inr hGe => exact hGe

/-- Shared-context specialization: `k` distinct messages all compatible with a single context `c₀`
require at least `k` distinct symbols for lossless context-assisted decoding. -/
theorem shared_context_alphabet_lower_bound {M : Type u} {C : Type v} {Sym : Type w}
    (compat : M → C → Prop) (q : M → Sym) (xs : List M) (alph : List Sym) (c₀ : C)
    (hDist : Distinct xs)
    (hShared : ∀ m, m ∈ xs → compat m c₀)
    (hCover : ∀ m, m ∈ xs → q m ∈ alph)
    (hInd : FiberIndepOn xs compat q) :
    xs.length ≤ alph.length :=
  confusable_clique_alphabet_lower_bound compat q xs alph hDist
    (fun m₁ hm₁ m₂ hm₂ => ⟨c₀, hShared m₁ hm₁, hShared m₂ hm₂⟩) hCover hInd

/-- Sharp impossibility wall: if `alph.length < xs.length` on a shared-context clique `xs`,
no functional decoder `D : Sym → C → M` can decode `xs` losslessly. -/
theorem clique_too_small_refutes_decoder {M : Type u} {C : Type v} {Sym : Type w}
    (compat : M → C → Prop) (q : M → Sym) (xs : List M) (alph : List Sym) (c₀ : C)
    (hDist : Distinct xs)
    (hShared : ∀ m, m ∈ xs → compat m c₀)
    (hCover : ∀ m, m ∈ xs → q m ∈ alph)
    (hSmall : alph.length < xs.length) :
    ¬ ∃ D : Sym → C → M, ∀ m, m ∈ xs → ∀ c, compat m c → D (q m) c = m := by
  intro ⟨D, hD⟩
  have hInd : FiberIndepOn xs compat q := fun m₁ hm₁ m₂ hm₂ hq ⟨c, h₁, h₂⟩ =>
    (hD m₁ hm₁ c h₁).symm.trans ((congrArg (fun s => D s c) hq).trans (hD m₂ hm₂ c h₂))
  exact Nat.not_lt_of_ge (shared_context_alphabet_lower_bound compat q xs alph c₀ hDist hShared hCover hInd) hSmall

/-! ## 4. Polymorphic Operator × Context Product Factorization (`O(1)` vs `O(k)`) -/

/-- Context-indexed fibered operator family (aligned with `FPC4`'s `IndexedContext` / `FiberOperator`
fibration): one polymorphic operator `op : Op` acts on each context fiber `c : Ctx` via
`act c op : Dom c → Cod c`. -/
structure ContextFiberFamily (Ctx : Type u) (Op : Type v) (Dom : Ctx → Type w) (Cod : Ctx → Type x) where
  act : (c : Ctx) → Op → Dom c → Cod c

/-- Compatibility relation for context-indexed operator invocations `(c, op)` observed in context `c'`. -/
def polyCompat {Ctx : Type u} {Op : Type v} (p : Ctx × Op) (c' : Ctx) : Prop :=
  p.1 = c'

/-- Polymorphic context-factored encoder: transmits only the operator symbol `op`, leaving context `c`
to side information. -/
def polyEncode {Ctx : Type u} {Op : Type v} (p : Ctx × Op) : Op :=
  p.2

/-- Polymorphic context-assisted decoder: recombines operator symbol `op` with side-info context `c`. -/
def polyDecode {Ctx : Type u} {Op : Type v} (op : Op) (c : Ctx) : Ctx × Op :=
  (c, op)

theorem polyEncode_fiberIndep {Ctx : Type u} {Op : Type v} :
    FiberIndep (polyCompat (Ctx := Ctx) (Op := Op)) polyEncode := by
  intro p₁ p₂ hOp ⟨c, h₁, h₂⟩
  cases p₁ with
  | mk c₁ op₁ =>
    cases p₂ with
    | mk c₂ op₂ =>
      have hc : c₁ = c₂ := h₁.trans h₂.symm
      have hOp' : op₁ = op₂ := hOp
      exact hc ▸ hOp' ▸ rfl

theorem polyDecode_exact {Ctx : Type u} {Op : Type v} (p : Ctx × Op) (c : Ctx)
    (hc : polyCompat p c) : polyDecode (polyEncode p) c = p := by
  cases p with
  | mk c₀ op =>
    unfold polyCompat at hc
    unfold polyDecode polyEncode
    exact hc ▸ rfl

/-- Fiberwise semantic fidelity: decoding `polyEncode (c, op)` in context `c` evaluates identically
to `fam.act c op` on every `d : Dom c`. -/
theorem polyDecode_preserves_fiberAct {Ctx : Type u} {Op : Type v}
    {Dom : Ctx → Type w} {Cod : Ctx → Type x}
    (fam : ContextFiberFamily Ctx Op Dom Cod) (c : Ctx) (op : Op) (d : Dom c) :
    fam.act (polyDecode (polyEncode (c, op)) c).1 (polyDecode (polyEncode (c, op)) c).2 d =
      fam.act c op d :=
  rfl

/-- Cartesian product list of contexts and operators (`0`-axiom helper). -/
def prodList {Ctx : Type u} {Op : Type v} : List Ctx → List Op → List (Ctx × Op)
  | [], _ => []
  | c :: cs, ops => ops.map (fun op => (c, op)) ++ prodList cs ops

theorem length_append_nat {α : Type u} : ∀ (l₁ l₂ : List α), (l₁ ++ l₂).length = l₁.length + l₂.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: rest, l₂ =>
    (congrArg Nat.succ (length_append_nat rest l₂)).trans (Nat.succ_add rest.length l₂.length).symm

theorem length_map_poly {α : Type u} {β : Type v} (f : α → β) :
    ∀ (l : List α), (l.map f).length = l.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (length_map_poly f rest)

theorem prodList_length {Ctx : Type u} {Op : Type v} :
    ∀ (ctxs : List Ctx) (ops : List Op), (prodList ctxs ops).length = ctxs.length * ops.length
  | [], ops => (Nat.zero_mul ops.length).symm
  | _ :: cs, ops => by
    unfold prodList
    rw [length_append_nat, length_map_poly, prodList_length cs ops, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem mem_prodList_iff {Ctx : Type u} {Op : Type v} {p : Ctx × Op} :
    ∀ {ctxs : List Ctx} {ops : List Op}, p ∈ prodList ctxs ops ↔ p.1 ∈ ctxs ∧ p.2 ∈ ops
  | [], _ => ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | c :: cs, ops => by
    unfold prodList
    refine (ListTests.mem_append_iff).trans ?_
    constructor
    · intro h
      cases h with
      | inl hMap =>
        obtain ⟨op, hOp, hEq⟩ := ListTests.mem_map_iff.mp hMap
        cases hEq
        exact ⟨.head cs, hOp⟩
      | inr hTail =>
        obtain ⟨hc, hOp⟩ := mem_prodList_iff.mp hTail
        exact ⟨.tail c hc, hOp⟩
    · intro ⟨hc, hOp⟩
      cases ListTests.mem_cons_iff.mp hc with
      | inl hEq =>
        exact Or.inl (ListTests.mem_map_iff.mpr ⟨p.2, hOp, hEq ▸ rfl⟩)
      | inr hTail =>
        exact Or.inr (mem_prodList_iff.mpr ⟨hTail, hOp⟩)

theorem distinct_map_pair {Ctx : Type u} {Op : Type v} (c : Ctx) :
    ∀ {ops : List Op}, Distinct ops → Distinct (ops.map (fun op => (c, op)))
  | [], _ => trivial
  | op :: _, ⟨hFresh, hDistRest⟩ =>
    ⟨fun hMem =>
       match ListTests.mem_map_iff.mp hMem with
       | ⟨op', hOp', hEq⟩ =>
         have hEqOp : op' = op := congrArg Prod.snd hEq
         hFresh (hEqOp ▸ hOp'),
     distinct_map_pair c hDistRest⟩

theorem prodList_distinct {Ctx : Type u} {Op : Type v} :
    ∀ {ctxs : List Ctx} {ops : List Op}, Distinct ctxs → Distinct ops → Distinct (prodList ctxs ops)
  | [], _, _, _ => trivial
  | c :: cs, ops, ⟨hFreshC, hDistCs⟩, hDistOps => by
    unfold prodList
    refine distinct_append (distinct_map_pair c hDistOps) (prodList_distinct hDistCs hDistOps) ?_
    intro p hMap hTail
    obtain ⟨_, _, hEq⟩ := ListTests.mem_map_iff.mp hMap
    obtain ⟨hInCs, _⟩ := mem_prodList_iff.mp hTail
    have hEqC : c = p.1 := congrArg Prod.fst hEq
    exact hFreshC (hEqC ▸ hInCs)

/-- Any flat monomorphic code injective on `prodList ctxs ops` requires at least `ctxs.length * ops.length`
distinct symbols. -/
theorem monomorphic_product_alphabet_lower_bound {Ctx : Type u} {Op : Type v} {Sym : Type w}
    (ctxs : List Ctx) (ops : List Op) (qMono : Ctx × Op → Sym) (alphMono : List Sym)
    (hDistC : Distinct ctxs) (hDistO : Distinct ops)
    (hCover : ∀ p, p ∈ prodList ctxs ops → qMono p ∈ alphMono)
    (hInj : ∀ p₁ p₂, p₁ ∈ prodList ctxs ops → p₂ ∈ prodList ctxs ops → qMono p₁ = qMono p₂ → p₁ = p₂) :
    ctxs.length * ops.length ≤ alphMono.length := by
  have hLen := prodList_length ctxs ops
  cases Nat.lt_or_ge alphMono.length (prodList ctxs ops).length with
  | inl hShort =>
    exact False.elim (no_injective_into_shorter_list (prodList_distinct hDistC hDistO) qMono hCover hInj hShort)
  | inr hGe => exact hLen ▸ hGe

/-- **Polymorphic Operator × Context Product Factorization Saving (`polymorphic_operator_factorization_saving`):**
Over `k ≥ 2` distinct contexts and `m ≥ 1` distinct operators, factoring `(Ctx × Op)` through the
polymorphic operator symbol `polyEncode` with side-info `Ctx` achieves lossless context-assisted
decoding with alphabet size `m`, strictly smaller than EVERY flat monomorphic alphabet (`≥ k * m`). -/
theorem polymorphic_operator_factorization_saving {Ctx : Type u} {Op : Type v} {Sym : Type w}
    (ctxs : List Ctx) (ops : List Op) (qMono : Ctx × Op → Sym) (alphMono : List Sym)
    (hDistC : Distinct ctxs) (hDistO : Distinct ops)
    (hK : 2 ≤ ctxs.length) (hM : 1 ≤ ops.length)
    (hCover : ∀ p, p ∈ prodList ctxs ops → qMono p ∈ alphMono)
    (hInj : ∀ p₁ p₂, p₁ ∈ prodList ctxs ops → p₂ ∈ prodList ctxs ops → qMono p₁ = qMono p₂ → p₁ = p₂) :
    FiberIndep (polyCompat (Ctx := Ctx) (Op := Op)) polyEncode ∧
    (∀ (p : Ctx × Op) (c : Ctx), polyCompat p c → polyDecode (polyEncode p) c = p) ∧
    (∀ p, p ∈ prodList ctxs ops → polyEncode p ∈ ops) ∧
    ops.length < alphMono.length ∧
    ctxs.length * ops.length ≤ alphMono.length := by
  have hMonoLower : ctxs.length * ops.length ≤ alphMono.length :=
    monomorphic_product_alphabet_lower_bound ctxs ops qMono alphMono hDistC hDistO hCover hInj
  have hTwoMul : 2 * ops.length ≤ ctxs.length * ops.length := Nat.mul_le_mul_right ops.length hK
  have hStrict : ops.length < 2 * ops.length := by
    have hEq : 2 * ops.length = ops.length + ops.length := by
      rw [Nat.succ_mul 1 ops.length, Nat.one_mul]
    rw [hEq]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hM) (Nat.le_refl _)
  refine ⟨polyEncode_fiberIndep, polyDecode_exact, ?_,
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hStrict hTwoMul) hMonoLower, hMonoLower⟩
  intro p hp
  exact (mem_prodList_iff.mp hp).2

/-- **`O(1)` vs `O(k)` Single-Operator Corollary (`single_polymorphic_op_one_vs_k`):**
A single polymorphic operator `op₀` acting across `k ≥ 2` distinct contexts needs `1` symbol (`O(1)`),
whereas any flat monomorphic encoding requires at least `k` symbols (`O(k)`). -/
theorem single_polymorphic_op_one_vs_k {Ctx : Type u} {Op : Type v} {Sym : Type w}
    (ctxs : List Ctx) (op₀ : Op) (qMono : Ctx × Op → Sym) (alphMono : List Sym)
    (hDistC : Distinct ctxs) (hK : 2 ≤ ctxs.length)
    (hCover : ∀ p, p ∈ prodList ctxs [op₀] → qMono p ∈ alphMono)
    (hInj : ∀ p₁ p₂, p₁ ∈ prodList ctxs [op₀] → p₂ ∈ prodList ctxs [op₀] → qMono p₁ = qMono p₂ → p₁ = p₂) :
    ([op₀] : List Op).length = 1 ∧
    1 < ctxs.length ∧
    ctxs.length ≤ alphMono.length := by
  have hSave := polymorphic_operator_factorization_saving ctxs [op₀] qMono alphMono
    hDistC ⟨fun h => (nomatch h), trivial⟩ hK (Nat.le_refl 1) hCover hInj
  have hMul : ctxs.length * ([op₀] : List Op).length = ctxs.length := Nat.mul_one ctxs.length
  exact ⟨rfl, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hK, hMul ▸ hSave.2.2.2.2⟩

/-- **Sharp Same-Context Polysemy Obstruction Wall (`same_context_polysemy_cannot_collapse`):**
Context side information cannot disambiguate two distinct messages/operators `m₁ ≠ m₂` that are
both compatible with the same context `c₀`: merging them (`q m₁ = q m₂`) violates `FiberIndep`
and refutes every lossless decoder `D : Sym → C → M`. -/
theorem same_context_polysemy_cannot_collapse {M : Type u} {C : Type v} {Sym : Type w}
    (compat : M → C → Prop) (q : M → Sym) {m₁ m₂ : M} {c₀ : C}
    (hNe : m₁ ≠ m₂) (h₁ : compat m₁ c₀) (h₂ : compat m₂ c₀) (hMerged : q m₁ = q m₂) :
    ¬ FiberIndep compat q ∧
    ¬ ∃ D : Sym → C → M, ∀ m c, compat m c → D (q m) c = m :=
  ⟨fun hInd => hNe (hInd m₁ m₂ hMerged ⟨c₀, h₁, h₂⟩),
   fun hDec => hNe (sideInfoDecodableFn_implies_fiberIndep compat q hDec m₁ m₂ hMerged ⟨c₀, h₁, h₂⟩)⟩

/-- **Deterministic Post-Processing Cannot Heal Confusable Merge (`postprocess_cannot_heal_confusable_merge`):**
Aligned directly with `FPC4`'s `CatClosure.Fibration.postprocess_cannot_heal_fiberSplit`: if `q`
merges two distinct context-confusable messages `m₁ ≠ m₂`, no deterministic post-processing
`g : Sym → Sym'` can restore `FiberIndep` or lossless context-assisted decoding. -/
theorem postprocess_cannot_heal_confusable_merge {M : Type u} {C : Type v} {Sym : Type w} {Sym' : Type x}
    (compat : M → C → Prop) (q : M → Sym) (g : Sym → Sym') {m₁ m₂ : M}
    (hNe : m₁ ≠ m₂) (hConf : ContextConfusable compat m₁ m₂) (hMerged : q m₁ = q m₂) :
    ¬ FiberIndep compat (fun m => g (q m)) ∧
    ¬ ∃ D : Sym' → C → M, ∀ m c, compat m c → D (g (q m)) c = m :=
  ⟨fun hInd => hNe (hInd m₁ m₂ (congrArg g hMerged) hConf),
   fun hDec => hNe (sideInfoDecodableFn_implies_fiberIndep compat (fun m => g (q m)) hDec
     m₁ m₂ (congrArg g hMerged) hConf)⟩

/-! ## 5. Firewall 2 Evaluative Independence (`ParamIndep` / `not_entails`) -/

/-- Symbol-fiber independence of `q` is independent of any external evaluative parameter `v : V`. -/
theorem sideInfo_coding_paramIndep {M : Type u} {C : Type v} {Sym : Type w} {V : Type x}
    (compat : M → C → Prop) :
    ParamIndep (fun (q : M → Sym) (_ : V) => FiberIndep compat q) :=
  paramIndep_of_dynamics (FiberIndep compat)

/-- **Firewall 2 (`sideInfo_compression_not_entails_value`):**
Achieving lossless context-assisted coding (`FiberIndep compat q`) never entails an external
evaluative target `Target : V → Prop` whenever a counter-parameter `v₀` with `¬ Target v₀` exists. -/
theorem sideInfo_compression_not_entails_value {M : Type u} {C : Type v} {Sym : Type w} {V : Type x}
    (compat : M → C → Prop) {q₀ : M → Sym} (hInd : FiberIndep compat q₀)
    {Target : V → Prop} {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ (q : M → Sym) (v : V), FiberIndep compat q → Target v) :=
  (sideInfo_coding_paramIndep compat).cannot_entail (d := q₀) (v := v₀) hInd hFails

end InfoTheoryClosure.ContextSideInfo
