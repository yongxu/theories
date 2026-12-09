import Init

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# `SeedMachineSoundness` — Standalone `0`-Axiom `Init`-Only `S₀` Seed Machine, `CursorLin`, & Meta-Theorems M1–M5

Standalone `Init`-only, strictly `0`-axiom (`[]`) operational and structural soundness companion for
the `04c-first-principles` (`14`-atom `S₀` + Four-Wall `理 · 验 · 愿 · 闻`) seed engine in `wen/`
(`wen/crates/daoli-seed`, `wen/crates/daoli-seed-wasm`).

Self-contained with zero dependency on external packages, establishing:
1. **Minimal `0`-Axiom `Init` Prelude (`境 · 衡 · 迭 · 格`, `量/器`, `施`, `名`):**
   `View`, `FiberPreimage`, `Closed`, `FiberSplit`, `LueV`, `QueV`, `OrderedScale`,
   `DissipativeVessel`, `ModularSystem`, `ModularWriteIsolated`, `Stratum`, `ModeBase`
   (`理 [li] · 验 [yan] · 愿 [yuan] · 闻 [wen]`), `StrictQuote`, `StaticXiang`, `DynamicXiang`,
   `CarrierBijection`, and `labelSwapPreservesTruth`.
2. **`YunFiber` (`蕴`) & `EmergentZi` (`子`):**
   `YunPreimage := FiberPreimage`, `ClosedYun := LueV` (`↔ StaticXiang`), `SplitYun := QueV`
   (`splitYun_refutes_closedYun`), endogenous macro-`子` individuation `EmergentZi` (`finiteEmergentZi`),
   and non-vacuous counter-witnesses (`const_fails_emergentZi`, `finite_const_fails_emergentZi`,
   `passive_confounded_fails_write_isolation`).
3. **`14`-Atom `S₀` + Four-Wall (`理 · 验 · 愿 · 闻`) Typed AST & `ContextState`:**
   `ScaleOp`, `TermExpr`, `FormulaExpr`, `SeedExpr`, `WenExpr`, `DefEnv`, `ContextState`,
   and total deterministic evaluator `evalSeed : SeedExpr → ContextState → ContextState`.
4. **`CursorLin` (`临₁` / `临₂`):**
   Bounded focus/ambiguity monad (`B_max = 4` with absorbing `ambiguityOverflow`),
   `scopedAssume` taint hygiene (`cursor_scoped_assume_hygiene`), `scopedLens` (`以`) vs
   `persistentShift` (`移境`), `causalStep` (`退`), `pureQuery` (`乎`), and `cursor_overflow_absorbing`.
5. **Five Non-Vacuous Meta-Theorems (M1, M2a, M3, M4, M5):**
   - `meta1_evalSeed_preserves_wf`: preserves `ModeWellFormed`, `DefEnvWF`, and ambiguity bound `≤ 4`;
   - `meta2a_evalSeed_internal_dpi`: structural induction on `SeedExpr` proving internal coarsening
     (`RefinesView`) and persistence of `SplitYun` / `QueV`;
   - `meta3_four_pillar_soundness`: `P1–P4` soundness and mutual exclusion (`ContextVerdictTop` vs `ContextVerdictBot`);
   - `meta4_evalSeed_firewalls_and_relabel`: `验 ⊭`, `独 ⊭`, and bijective relabeling equivariance
     (`evalSeed_relabel_equivariant`);
   - `meta5_bootstrapping_conservativity`: bounded-rank `unfoldS1` equivalence, `S2` guard isolation,
     and `Seal (Embed_n n t) = t`.
-/

namespace SeedMachineSoundness

universe u v w z

-- ============================================================================
-- Section 0: Minimal `0`-Axiom `Init` Prelude
-- ============================================================================

/-! ### 0.1 `Nat` / `Bool` / `List` Structural Helpers (`0` axioms) -/

private theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

private theorem nat_beq_eq : ∀ {a b : Nat}, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_beq_eq (a := a) (b := b) h)

private theorem nat_beq_false_of_ne : ∀ {a b : Nat}, a ≠ b → Nat.beq a b = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => nat_beq_false_of_ne (a := a) (b := b) (fun hab => h (congrArg Nat.succ hab))

private def natBlt (a b : Nat) : Bool :=
  Nat.ble (a + 1) b

private theorem natBlt_eq_true_of_lt : ∀ {a b : Nat}, a < b → natBlt a b = true
  | 0, 0, h => nomatch h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => natBlt_eq_true_of_lt (a := a) (b := b) (Nat.lt_of_succ_lt_succ (n := a) (m := b) h)

private theorem natBle_eq_false_of_gt : ∀ {a b : Nat}, b < a → Nat.ble a b = false
  | 0, _, h => nomatch h
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natBle_eq_false_of_gt (a := a) (b := b) (Nat.lt_of_succ_lt_succ (n := b) (m := a) h)

private def natMax (a b : Nat) : Nat :=
  cond (Nat.ble a b) b a

private theorem natMax_lt {a b c : Nat} (ha : a < c) (hb : b < c) : natMax a b < c := by
  unfold natMax
  cases Nat.ble a b with
  | false => exact ha
  | true => exact hb

private theorem list_any_cons {α : Type u} (p : α → Bool) (x : α) (xs : List α) :
    (x :: xs).any p = (p x || xs.any p) := rfl

private theorem list_all_cons {α : Type u} (p : α → Bool) (x : α) (xs : List α) :
    (x :: xs).all p = (p x && xs.all p) := rfl

private theorem mem_append_left_0 {α : Type u} {a : α} {xs ys : List α}
    (h : a ∈ xs) : a ∈ xs ++ ys := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem mem_append_right_0 {α : Type u} {a : α} {xs ys : List α}
    (h : a ∈ ys) : a ∈ xs ++ ys := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .tail _ ih

private theorem list_find_cons_0 {α : Type u} (p : α → Bool) (x : α) (xs : List α) :
    (x :: xs).find? p = (match p x with | true => some x | false => xs.find? p) := rfl

private theorem list_length_map_0 {α β : Type u} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (list_length_map_0 f xs)

private theorem list_find_map_eq {α : Type u} (p : α → Bool) (f : α → α)
    (hPres : ∀ x, p (f x) = p x) :
    ∀ xs : List α, (xs.map f).find? p = (xs.find? p).map f
  | [] => rfl
  | x :: xs => by
    dsimp only [List.map, list_find_cons_0]
    rw [hPres x]
    cases p x with
    | false => exact list_find_map_eq p f hPres xs
    | true => rfl

/-! ### 0.2 `境` & `衡`: `View`, `FiberPreimage`, `Closed`, `FiberSplit`, `LueV`, `QueV` -/

/-- Relational forward closure (`Closed R P`). -/
def Closed {U : Type u} (R : U → U → Prop) (P : U → Prop) : Prop :=
  ∀ x, P x → ∀ y, R x y → P y

/-- Constructive fiber split of predicate `P` across projection `q : S → Q`. -/
def FiberSplit {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) : Prop :=
  ∃ x y : S, q x = q y ∧ P x ∧ ¬ P y

/-- Horizon projection window `v : Inner → Outer` (`境`). -/
structure View (Inner : Type u) (Outer : Type v) where
  proj : Inner → Outer

/-- Indistinguishability relation induced on `Inner` by window `v`. -/
def ViewAgree {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (x y : Inner) : Prop :=
  v.proj x = v.proj y

/-- Preimage fiber `v⁻¹(b)` over outer reading `b` (`蕴`). -/
def FiberPreimage {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (b : Outer) :
    Inner → Prop :=
  fun e => v.proj e = b

/-- Propositional pullback `v*` along `v`. -/
def pullback {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (Q : Outer → Prop) :
    Inner → Prop :=
  fun e => Q (v.proj e)

/-- Horizon refinement `v₁ ≤ v₀`: `v₁` distinguishes at least everything `v₀` distinguishes. -/
structure RefinesView {Inner : Type u} {Outer₁ : Type v} {Outer₀ : Type w}
    (v₁ : View Inner Outer₁) (v₀ : View Inner Outer₀) where
  factor : Outer₁ → Outer₀
  comm : ∀ e : Inner, factor (v₁.proj e) = v₀.proj e

/-- Left adjoint `Σ_v`: existential image along `v`. -/
def SigmaV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  ∃ e : Inner, v.proj e = b ∧ A e

/-- Right adjoint `Π_v`: universal fiber truth along `v`. -/
def PiV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  ∀ e : Inner, v.proj e = b → A e

/-- Non-empty fiber guard preventing vacuous `PiV`. -/
def ViewInhabited {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (b : Outer) : Prop :=
  SigmaV v (fun _ => True) b

/-- Tri-state epistemic status (`定 | 略 | 缺`). -/
inductive EpistemicStatus where
  | ding
  | lue
  | que

/-- Grounded fiber truth (`定`). -/
def DingV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  ViewInhabited v b ∧ PiV v A b

/-- Grounded fiber refutation (`⊥`). -/
def FalseV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  ViewInhabited v b ∧ ¬ SigmaV v A b

/-- Constructive fiber split at outer coordinate `b` (`缺`). -/
def QueV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  SigmaV v A b ∧ SigmaV v (fun e => ¬ A e) b

/-- Fiber-closed safe omission within horizon `v` (`略(境)`). -/
def LueV {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (A : Inner → Prop) : Prop :=
  Closed (ViewAgree v) A

theorem lueV_not_queV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hL : LueV v A) :
    ¬ QueV v A b :=
  fun hQ =>
    match hQ.1, hQ.2 with
    | ⟨x, hx, hAx⟩, ⟨y, hy, hNotAy⟩ =>
      hNotAy (hL x hAx y (hx.trans hy.symm))

theorem queV_refutes_sound_cert {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hQ : QueV v A b)
    (C : Outer → Prop) (hSound : ∀ e : Inner, pullback v C e → A e) : ¬ C b := by
  let ⟨_, ⟨e₂, he₂, hna₂⟩⟩ := hQ
  intro hCb
  exact hna₂ (hSound e₂ (Eq.subst (motive := C) he₂.symm hCb))

theorem queV_refutes_exact_cert {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hQ : QueV v A b)
    (C : Outer → Prop) :
    ¬ ((∀ e : Inner, pullback v C e → A e) ∧ (∀ e : Inner, A e → pullback v C e)) := by
  intro ⟨hSound, hComp⟩
  let ⟨⟨e₁, he₁, ha₁⟩, _⟩ := hQ
  have hCb : C b := Eq.subst (motive := C) he₁ (hComp e₁ ha₁)
  exact queV_refutes_sound_cert hQ C hSound hCb

/-! ### 0.3 `象`, `名` (`CarrierBijection`, `labelSwapPreservesTruth`), & Two Non-Entailment Walls -/

/-- Static `象`: predicate constancy across every `蕴` fiber of `v`. -/
abbrev StaticXiang {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) : Prop :=
  LueV v A

/-- Dynamic `象`: equivariant macroscopic quotient operator `(view, reduced)` commuting with `microNext`. -/
structure DynamicXiang (S : Type u) (Q : Type v) (Act : Type w) where
  view : View S Q
  microNext : S → Act → S
  reduced : Q → Act → Q
  equivariant : ∀ s a, view.proj (microNext s a) = reduced (view.proj s) a

/-- Bijective carrier/label equivalence (`CarrierBijection`). -/
structure CarrierBijection (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  leftInv : ∀ a, invFun (toFun a) = a
  rightInv : ∀ b, toFun (invFun b) = b

abbrev LabelBijection (Label : Type u) (Label' : Type v) :=
  CarrierBijection Label Label'

/-- External surface labeling over `Inner`. -/
structure PublicLabel (Inner : Type u) (Label : Type v) where
  view : View Inner Label

def ExactName {Inner : Type u} {Name : Type v} (nm : View Inner Name)
    (A : Inner → Prop) : Prop :=
  LueV nm A

def PublicLabel.relabel {Inner : Type u} {Label : Type v} {Label' : Type w}
    (pl : PublicLabel Inner Label) (bij : CarrierBijection Label Label') :
    PublicLabel Inner Label' where
  view := ⟨fun e => bij.toFun (pl.view.proj e)⟩

theorem labelSwapPreservesViewAgree {Inner : Type u} {Label : Type v} {Label' : Type w}
    (pl : PublicLabel Inner Label) (bij : CarrierBijection Label Label') (x y : Inner) :
    ViewAgree (pl.relabel bij).view x y ↔ ViewAgree pl.view x y :=
  ⟨fun h => (bij.leftInv _).symm.trans ((congrArg bij.invFun h).trans (bij.leftInv _)),
   fun h => congrArg bij.toFun h⟩

/-- **`labelSwapPreservesTruth` (`0` axioms):**
Swapping external public labels via any `CarrierBijection` preserves `DingV`, `FalseV`, `QueV`,
and `ExactName` (`LueV`) identically — truth resides in inner relational coherence, never in spellings. -/
theorem labelSwapPreservesTruth {Inner : Type u} {Label : Type v} {Label' : Type w}
    (pl : PublicLabel Inner Label) (bij : CarrierBijection Label Label')
    (A : Inner → Prop) (l : Label) :
    (DingV (pl.relabel bij).view A (bij.toFun l) ↔ DingV pl.view A l) ∧
    (FalseV (pl.relabel bij).view A (bij.toFun l) ↔ FalseV pl.view A l) ∧
    (QueV (pl.relabel bij).view A (bij.toFun l) ↔ QueV pl.view A l) ∧
    (ExactName (pl.relabel bij).view A ↔ ExactName pl.view A) := by
  have eqIff : ∀ e : Inner, bij.toFun (pl.view.proj e) = bij.toFun l ↔ pl.view.proj e = l :=
    fun _ =>
      ⟨fun h => (bij.leftInv _).symm.trans ((congrArg bij.invFun h).trans (bij.leftInv _)),
       fun h => congrArg bij.toFun h⟩
  have inhIff : ViewInhabited (pl.relabel bij).view (bij.toFun l) ↔ ViewInhabited pl.view l :=
    ⟨fun ⟨e, he, ht⟩ => ⟨e, (eqIff e).mp he, ht⟩,
     fun ⟨e, he, ht⟩ => ⟨e, (eqIff e).mpr he, ht⟩⟩
  have sigIff : ∀ P : Inner → Prop,
      SigmaV (pl.relabel bij).view P (bij.toFun l) ↔ SigmaV pl.view P l :=
    fun _ =>
      ⟨fun ⟨e, he, hp⟩ => ⟨e, (eqIff e).mp he, hp⟩,
       fun ⟨e, he, hp⟩ => ⟨e, (eqIff e).mpr he, hp⟩⟩
  have piIff : PiV (pl.relabel bij).view A (bij.toFun l) ↔ PiV pl.view A l :=
    ⟨fun h e he => h e ((eqIff e).mpr he),
     fun h e he => h e ((eqIff e).mp he)⟩
  exact ⟨⟨fun ⟨hI, hP⟩ => ⟨inhIff.mp hI, piIff.mp hP⟩,
          fun ⟨hI, hP⟩ => ⟨inhIff.mpr hI, piIff.mpr hP⟩⟩,
         ⟨fun ⟨hI, hNS⟩ => ⟨inhIff.mp hI, fun hS => hNS ((sigIff A).mpr hS)⟩,
          fun ⟨hI, hNS⟩ => ⟨inhIff.mpr hI, fun hS => hNS ((sigIff A).mp hS)⟩⟩,
         ⟨fun ⟨h1, h2⟩ => ⟨(sigIff A).mp h1, (sigIff (fun e => ¬ A e)).mp h2⟩,
          fun ⟨h1, h2⟩ => ⟨(sigIff A).mpr h1, (sigIff (fun e => ¬ A e)).mpr h2⟩⟩,
         ⟨fun hL x hx y hAg => hL x hx y ((labelSwapPreservesViewAgree pl bij x y).mpr hAg),
          fun hL x hx y hAg => hL x hx y ((labelSwapPreservesViewAgree pl bij x y).mp hAg)⟩⟩

/-- Finite-prefix horizon `prefixView T` extracting the length-`T` prefix of an infinite trace. -/
def prefixView (T : Nat) {S : Type u} : View (Nat → S) (Fin T → S) where
  proj tr i := tr i.val

/-- Wall 1 (`验 ⊭`): any prefix split blocks sound-and-complete eternal certification. -/
theorem wall1_prefix_split_refutes_eternal_cert {S : Type u} (T : Nat)
    {Eternal : (Nat → S) → Prop} {q₀ : Fin T → S}
    (hQ : QueV (prefixView T) Eternal q₀)
    (C : (Fin T → S) → Prop) :
    ((∀ tr, pullback (prefixView T) C tr → Eternal tr) → ¬ C q₀) ∧
    ¬ ((∀ tr, pullback (prefixView T) C tr → Eternal tr) ∧
       (∀ tr, Eternal tr → pullback (prefixView T) C tr)) :=
  ⟨queV_refutes_sound_cert hQ C, queV_refutes_exact_cert hQ C⟩

/-- Parameter independence (`独 ⊭`): `law` depends only on dynamics `D`, invariant across `V`. -/
def ParamIndep {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  ∀ d v v', law d v → law d v'

theorem ParamIndep.cannot_entail {D : Type u} {V : Type v} {law : D → V → Prop}
    (hInd : ParamIndep law) {Target : V → Prop} {d : D} {v v₀ : V}
    (hHolds : law d v) (hFails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  fun hEnt => hFails (hEnt d v₀ (hInd d v v₀ hHolds))

/-! ### 0.4 `量` & `器`: `OrderedScale`, `DissipativeVessel`, & `GfpViable` -/

/-- Preordered additive scale (`量`, `0` axioms). -/
structure OrderedScale (V : Type u) where
  zero : V
  add : V → V → V
  le : V → V → Prop
  leRefl : ∀ a, le a a
  leTrans : ∀ {a b c : V}, le a b → le b c → le a c
  zeroAdd : ∀ a, add zero a = a
  addZero : ∀ a, add a zero = a
  addLeAdd : ∀ {a b c d : V}, le a b → le c d → le (add a c) (add b d)

def natOrderedScale : OrderedScale Nat where
  zero := 0
  add := Nat.add
  le := Nat.le
  leRefl := Nat.le_refl
  leTrans := @Nat.le_trans
  zeroAdd := Nat.zero_add
  addZero := Nat.add_zero
  addLeAdd := @Nat.add_le_add

/-- Discrete-time open dissipative vessel over `OrderedScale V` (`器`, paired-additive balance). -/
structure DissipativeVessel (V : Type u) (M : OrderedScale V)
    (X : Type v) (U : Type w) (Y : Type z) where
  step : X → U → X → Prop
  out : X → U → Y
  storage : X → V
  inRate : U → Y → V
  outRate : U → Y → V
  dissipative : ∀ x u x', step x u x' →
    M.le (M.add (storage x') (outRate u (out x u))) (M.add (storage x) (inRate u (out x u)))

abbrev DiscreteDissipative (V : Type u) (M : OrderedScale V)
    (X : Type v) (U : Type w) (Y : Type z) :=
  DissipativeVessel V M X U Y

def DissipativeVessel.allowedStepRel {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DissipativeVessel V M X U Y) (Allowed : X → U → Prop) : X → X → Prop :=
  fun x x' => ∃ u : U, Allowed x u ∧ D.step x u x'

/-- Greatest fixed point coinductive viability (`存` / `Gfp`). -/
def GfpViable {S : Type u} (R : S → S → Prop) (guard : S → Prop) (s : S) : Prop :=
  ∃ I : S → Prop, I s ∧ (∀ x, I x → guard x) ∧ Closed R I

/-! ### 0.5 `施`: `ModularSystem`, `ModularWriteIsolated`, `ModularSurgicalQuotient`, & Countermodels -/

/-- Modular mechanism system supporting surgical override `override sys i m'` (`施`). -/
structure ModularSystem (S : Type u) (Idx : Type v) (Val : Idx → Type w) (Mech : Type z) where
  channel : (i : Idx) → S → Val i
  mech : Idx → Mech
  stepOf : (Idx → Mech) → S → S
  override : (Idx → Mech) → Idx → Mech → (Idx → Mech)
  override_eq : ∀ sys i m', override sys i m' i = m'
  override_ne : ∀ sys i m' j, j ≠ i → override sys i m' j = sys j

def doStep {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (i : Idx) (m' : Mech) (s : S) : S :=
  M.stepOf (M.override sys i m') s

def passiveStep {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (s : S) : S :=
  M.stepOf sys s

/-- Explicit causal-scope surgical write-isolation (`ModularWriteIsolated`). -/
def ModularWriteIsolated {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop) : Prop :=
  (∀ i, CausalScope i i) ∧
  ∀ i m' j s, I i m' → ¬ CausalScope i j →
    M.channel j (doStep M sys i m' s) = M.channel j (passiveStep M sys s)

/-- Passive fiber functionality along projection `q`. -/
def PassiveClosed {S : Type u} {Q : Type v} (q : S → Q) (step : S → S) : Prop :=
  ∀ s s', q s = q s' → q (step s) = q (step s')

/-- Modular surgical quotient combining an intervened macro operator `reducedDo` with write-isolation. -/
def ModularSurgicalQuotient {S : Type u} {Q : Type v} {Idx : Type w}
    {Val : Idx → Type w} {Mech : Type z}
    (q : S → Q) (M : ModularSystem S Idx Val Mech)
    (sys : Idx → Mech) (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop) : Prop :=
  (∃ reducedDo : Q → Idx → Mech → Q,
    ∀ i m', I i m' → ∀ s, q (doStep M sys i m' s) = reducedDo (q s) i m') ∧
  ModularWriteIsolated M sys CausalScope I

/-- Three-channel causal fork `C₀ → (C₁, C₂)` demonstrating passive closure without surgical quotient. -/
inductive ForkChan where
  | c0
  | c1
  | c2

/-- Confounded fork model on `Bool × Bool × Bool`: `c0` drives both `c1` and `c2` passively,
while `c1` has zero causal effect on `c0` or `c2`. -/
def ConfoundedForkModel :
    ModularSystem (Bool × Bool × Bool) ForkChan (fun _ => Bool) ((Bool × Bool × Bool) → Bool) where
  channel c s := match c with
    | .c0 => s.1
    | .c1 => s.2.1
    | .c2 => s.2.2
  mech c s := match c with
    | .c0 => s.1
    | .c1 => s.1
    | .c2 => s.1
  stepOf sys s := (sys .c0 s, sys .c1 s, sys .c2 s)
  override sys i m' j :=
    match i with
    | .c0 => match j with | .c0 => m' | .c1 => sys .c1 | .c2 => sys .c2
    | .c1 => match j with | .c0 => sys .c0 | .c1 => m' | .c2 => sys .c2
    | .c2 => match j with | .c0 => sys .c0 | .c1 => sys .c1 | .c2 => m'
  override_eq _ i _ := by cases i <;> rfl
  override_ne _ i _ j hne := by
    cases i <;> cases j
    · exact absurd rfl hne
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hne
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hne

def forkAgreeWindow (s : Bool × Bool × Bool) : Bool :=
  Bool.casesOn s.2.1 (Bool.casesOn s.2.2 true false) s.2.2

def forkScope (i j : ForkChan) : Prop := i = j

def forkForceC1 (i : ForkChan) (m' : (Bool × Bool × Bool) → Bool) : Prop :=
  i = .c1 ∧ ∀ s, m' s = true

/-- Sibling-corrupting modular system on `Bool × Bool` where overriding channel `false`
mutates non-downstream sibling channel `true`. -/
def SiblingCorruptSystem :
    ModularSystem (Bool × Bool) Bool (fun _ => Bool) (Bool → Bool) where
  channel b s := Bool.casesOn b s.1 s.2
  mech _ b := b
  stepOf sys s := (sys false s.1, Bool.casesOn (sys false s.1) s.2 (!s.2))
  override sys i m' j := Bool.casesOn i
    (Bool.casesOn j m' (sys true))
    (Bool.casesOn j (sys false) m')
  override_eq _ i _ := by cases i <;> rfl
  override_ne _ i _ j hne := by
    cases i <;> cases j
    · exact absurd rfl hne
    · rfl
    · rfl
    · exact absurd rfl hne

/-! ### 0.6 `格`, Four-Pillar `理` (`P1–P4`), & Clean `S1` Sealing (`Seal ∘ Embed_n = id`) -/

/-- Four-Wall kernel taint stratum (`S1 = 理`, `S2 = 验`, `S3 = 愿`, `U = 闻`). -/
inductive Stratum where
  | S1
  | S2
  | S3
  | U

structure TaintEffect where
  stratum : Stratum
  offers : List Nat
  effVars : List Nat

def TaintEffect.cleanS1 : TaintEffect := ⟨.S1, [], []⟩
def TaintEffect.readingU : TaintEffect := ⟨.U, [], []⟩

/-- Four-Wall mode algebra (`04c`: `理 [li n] · 验 [yan] · 愿 [yuan] · 闻 [wen]`). -/
inductive ModeBase where
  | li (n : Nat)
  | yan
  | yuan
  | wen

def ModeBase.toStratum : ModeBase → Stratum
  | .li _ => .S1
  | .yan => .S2
  | .yuan => .S3
  | .wen => .U

structure ModeEffect where
  base : ModeBase
  taint : TaintEffect
  stratumSync : taint.stratum = base.toStratum

def ModeEffect.cleanLi (n : Nat) : ModeEffect :=
  ⟨.li n, TaintEffect.cleanS1, rfl⟩

def ModeEffect.ofYan (offers effVars : List Nat) : ModeEffect :=
  ⟨.yan, ⟨.S2, offers, effVars⟩, rfl⟩

def ModeEffect.ofYuan (offers effVars : List Nat) : ModeEffect :=
  ⟨.yuan, ⟨.S3, offers, effVars⟩, rfl⟩

def ModeEffect.ofWen : ModeEffect :=
  ⟨.wen, TaintEffect.readingU, rfl⟩

/-- Offer-conservativity & Four-Wall mode well-formedness (`ModeWellFormed`). -/
def ModeWellFormed (m : ModeEffect) : Prop :=
  match m.base with
  | .wen => m.taint.offers = [] ∧ m.taint.effVars = []
  | .li _ => m.taint.offers = []
  | .yan => m.taint.offers = []
  | .yuan => m.taint.effVars = [] → m.taint.offers ≠ []

/-- Strict Wall-4 reflection ascent (`称[v → n]`, `v < n`). -/
def StrictQuote (v n : Nat) : Prop :=
  v < n

/-- Multi-patch horizon atlas (`合` / `P3`). -/
structure HorizonAtlas (Patch : Type u) (Claim : Type v) (Val : Type w) where
  covers : Patch → Claim → Prop
  admissible : Patch → (Claim → Val) → Prop

def GlobalSection {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∃ global : Claim → Val, ∀ k : Patch, A.admissible k global

def P1Coherent {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (A : Inner → Prop) : Prop :=
  StaticXiang v A

def P1Obstructed {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (A : Inner → Prop) : Prop :=
  ∃ b : Outer, QueV v A b

def P2Coherent {S : Type u} (Step : S → S → Prop) (guard : S → Prop) (s : S) : Prop :=
  GfpViable Step guard s

def P2Obstructed {S : Type u} (Step : S → S → Prop) (guard : S → Prop) (s : S) : Prop :=
  ¬ GfpViable Step guard s

def P3Coherent {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  GlobalSection A

def P3Obstructed {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ¬ GlobalSection A

def P4Coherent (v n : Nat) : Prop :=
  StrictQuote v n

def P4Obstructed (v n : Nat) : Prop :=
  ¬ StrictQuote v n

structure SystemReasonSpec (Inner : Type u) (Outer : Type v) (S : Type u)
    (Patch : Type u) (Claim : Type v) (Val : Type w) where
  window : View Inner Outer
  pred : Inner → Prop
  stepRel : S → S → Prop
  guard : S → Prop
  initState : S
  atlas : HorizonAtlas Patch Claim Val
  quoteLevel : Nat
  targetLevel : Nat

def IsSystemReasonable {Inner : Type u} {Outer : Type v} {S : Type u}
    {Patch : Type u} {Claim : Type v} {Val : Type w}
    (spec : SystemReasonSpec Inner Outer S Patch Claim Val) : Prop :=
  P1Coherent spec.window spec.pred ∧
  P2Coherent spec.stepRel spec.guard spec.initState ∧
  P3Coherent spec.atlas ∧
  P4Coherent spec.quoteLevel spec.targetLevel

def IsSystemUnreasonable {Inner : Type u} {Outer : Type v} {S : Type u}
    {Patch : Type u} {Claim : Type v} {Val : Type w}
    (spec : SystemReasonSpec Inner Outer S Patch Claim Val) : Prop :=
  P1Obstructed spec.window spec.pred ∨
  P2Obstructed spec.stepRel spec.guard spec.initState ∨
  P3Obstructed spec.atlas ∨
  P4Obstructed spec.quoteLevel spec.targetLevel

theorem systemReasonable_not_unreasonable {Inner : Type u} {Outer : Type v} {S : Type u}
    {Patch : Type u} {Claim : Type v} {Val : Type w}
    (spec : SystemReasonSpec Inner Outer S Patch Claim Val)
    (hOk : IsSystemReasonable spec) :
    ¬ IsSystemUnreasonable spec := by
  intro hBad
  match hOk with
  | ⟨h1, h2, h3, h4⟩ =>
    match hBad with
    | .inl ⟨_, hQ⟩ => exact lueV_not_queV h1 hQ
    | .inr (.inl hBad2) => exact hBad2 h2
    | .inr (.inr (.inl hBad3)) => exact hBad3 h3
    | .inr (.inr (.inr hBad4)) => exact hBad4 h4

/-- Clean `S1` taint discipline (`DCERT\x01` sealing target). -/
def IsCleanS1Taint (t : TaintEffect) : Prop :=
  t.stratum = .S1 ∧ t.offers = [] ∧ t.effVars = []

/-- Core `Daoli-μCIC` term skeleton carrying taint annotations for `CleanS1Term` sealing. -/
inductive CoreUCICTerm where
  | sort (lvl : Nat)
  | var (idx : Nat)
  | const (cid : Nat) (effs : List TaintEffect)
  | pi (domEff latentEff : TaintEffect) (dom cod : CoreUCICTerm)
  | lam (domEff captureEff : TaintEffect) (dom body : CoreUCICTerm)
  | app (fn arg : CoreUCICTerm)

def IsCleanS1UCICTerm : CoreUCICTerm → Prop
  | .sort _ => True
  | .var _ => True
  | .const _ effs => ∀ e, e ∈ effs → IsCleanS1Taint e
  | .pi de le dom cod =>
    IsCleanS1Taint de ∧ IsCleanS1Taint le ∧ IsCleanS1UCICTerm dom ∧ IsCleanS1UCICTerm cod
  | .lam de ce dom body =>
    IsCleanS1Taint de ∧ IsCleanS1Taint ce ∧ IsCleanS1UCICTerm dom ∧ IsCleanS1UCICTerm body
  | .app fn arg => IsCleanS1UCICTerm fn ∧ IsCleanS1UCICTerm arg

/-- Proof-carrying clean `S1` kernel term (`CleanS1Term`). -/
structure CleanS1Term where
  term : CoreUCICTerm
  clean : IsCleanS1UCICTerm term

/-- Ambient Wall-4 stratum-`n` grounded core carrier (`Core[li n, 定]`). -/
structure CoreTerm (n : Nat) where
  body : CoreUCICTerm
  clean : IsCleanS1UCICTerm body
  status : EpistemicStatus
  isDing : status = .ding

def Embed_n (n : Nat) (t : CleanS1Term) : CoreTerm n where
  body := t.term
  clean := t.clean
  status := .ding
  isDing := rfl

def Seal {n : Nat} (c : CoreTerm n) : CleanS1Term where
  term := c.body
  clean := c.clean

theorem seal_embed_id (n : Nat) (t : CleanS1Term) :
    Seal (Embed_n n t) = t := by
  cases t with
  | mk _ _ => rfl

-- ============================================================================
-- Section 1: `YunFiber` (`蕴`) — Preimage, Closure, and Split Unification
-- ============================================================================

/-- The `蕴` preimage over outer reading `b`, unified with `FiberPreimage`. -/
def YunPreimage {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (b : Outer) :
    Inner → Prop :=
  FiberPreimage v b

/-- Closed `蕴` (`LueV` / `略(境)`): predicate `A` is invariant along every `YunPreimage`. -/
def ClosedYun {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (A : Inner → Prop) :
    Prop :=
  LueV v A

/-- Split `蕴` (`QueV` / `缺`): constructive split witness inside one `YunPreimage v b`. -/
def SplitYun {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (A : Inner → Prop)
    (b : Outer) : Prop :=
  QueV v A b

theorem yun_eq_fiberPreimage {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (b : Outer) :
    YunPreimage v b = FiberPreimage v b :=
  rfl

theorem closedYun_iff_staticXiang {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) :
    ClosedYun v A ↔ StaticXiang v A :=
  Iff.rfl

theorem splitYun_refutes_closedYun {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer}
    (hSplit : SplitYun v A b) : ¬ ClosedYun v A :=
  fun hClosed => lueV_not_queV hClosed hSplit

-- ============================================================================
-- Section 2: `EmergentZi` (`子`) — Endogenous Individuation & Counter-Witnesses
-- ============================================================================

/-- Endogenous individuation of an emergent macro-`子` combining:
1. Nontrivial multi-state witness (`b₁ ≠ b₂` with inhabited `蕴` fibers);
2. `DynamicXiang` quotient closure;
3. Surgical write-isolation interface (`ModularSurgicalQuotient`);
4. `OrderedScale` dissipative vessel (`DissipativeVessel`) with strictly positive headroom above baseline. -/
structure EmergentZi (S : Type u) (Q : Type v) (Act : Type w)
    (Idx : Type z) (Val : Idx → Type z) (Mech : Type z) (ScaleVal : Type u) where
  dx : DynamicXiang S Q Act
  b₁ : Q
  b₂ : Q
  nontrivialMacro : b₁ ≠ b₂
  witness₁ : ViewInhabited dx.view b₁
  witness₂ : ViewInhabited dx.view b₂
  modSys : ModularSystem S Idx Val Mech
  sys : Idx → Mech
  causalScope : Idx → Idx → Prop
  interventions : Idx → Mech → Prop
  surgicalQuot : ModularSurgicalQuotient dx.view.proj modSys sys causalScope interventions
  scale : OrderedScale ScaleVal
  vessel : DissipativeVessel ScaleVal scale S Act Unit
  baseline : ScaleVal
  headroom : ScaleVal
  headroomPos : scale.le scale.zero headroom ∧ headroom ≠ scale.zero
  viableGuard : S → Prop
  viableWithHeadroom : ∀ s, viableGuard s →
    scale.le (scale.add baseline headroom) (vessel.storage s)
  viableClosed : Closed (vessel.allowedStepRel (fun _ _ => True)) viableGuard

/-- Concrete modular system on `Bool × Bool` with write-isolated channel `true`. -/
def ziModSystem : ModularSystem (Bool × Bool) Bool (fun _ => Bool) (Bool → Bool) where
  channel i s := Bool.casesOn i s.1 s.2
  mech _ b := b
  stepOf sys s := (sys false s.1, sys true s.2)
  override sys i m' j := Bool.casesOn i
    (Bool.casesOn j m' (sys true))
    (Bool.casesOn j (sys false) m')
  override_eq _ i _ := by cases i <;> rfl
  override_ne _ i _ j hne := by
    cases i <;> cases j
    · exact absurd rfl hne
    · rfl
    · rfl
    · exact absurd rfl hne

/-- Concrete dissipative vessel over `natOrderedScale` maintaining storage `3` (`baseline 1 + headroom 2`). -/
def ziVessel : DissipativeVessel Nat natOrderedScale (Bool × Bool) Unit Unit where
  step s _ s' := s'.1 = s.1 ∧ s'.2 = !s.2
  out _ _ := ()
  storage _ := 3
  inRate _ _ := 1
  outRate _ _ := 1
  dissipative _ _ _ _ := Nat.le_refl 4

/-- Concrete positive `EmergentZi` witness over `Bool × Bool → Bool`. -/
def finiteEmergentZi :
    EmergentZi (Bool × Bool) Bool Unit Bool (fun _ => Bool) (Bool → Bool) Nat where
  dx :=
    { view := ⟨Prod.fst⟩
      microNext := fun s _ => (s.1, !s.2)
      reduced := fun q _ => q
      equivariant := fun _ _ => rfl }
  b₁ := true
  b₂ := false
  nontrivialMacro := Bool.noConfusion
  witness₁ := ⟨(true, false), rfl, trivial⟩
  witness₂ := ⟨(false, false), rfl, trivial⟩
  modSys := ziModSystem
  sys := ziModSystem.mech
  causalScope := fun i j => i = j
  interventions := fun i _ => i = true
  surgicalQuot :=
    ⟨⟨fun q _ _ => q, fun i _ hi s => by
      subst hi
      rfl⟩,
     ⟨fun _ => rfl, fun i _ j _ hi hNotScope => by
      subst hi
      cases j
      · rfl
      · exact False.elim (hNotScope rfl)⟩⟩
  scale := natOrderedScale
  vessel := ziVessel
  baseline := 1
  headroom := 2
  headroomPos := ⟨Nat.zero_le 2, Nat.noConfusion⟩
  viableGuard := fun s => 3 ≤ ziVessel.storage s
  viableWithHeadroom := fun _ h => h
  viableClosed := fun _ _ _ _ => Nat.le_refl 3

/-- Any degenerate constant view fails `EmergentZi` because `b₁ ≠ b₂` cannot both be inhabited. -/
theorem const_fails_emergentZi {S : Type u} {Q : Type v} {Act : Type w}
    {Idx : Type z} {Val : Idx → Type z} {Mech : Type z} {ScaleVal : Type u}
    (q₀ : Q)
    (ez : EmergentZi S Q Act Idx Val Mech ScaleVal)
    (hConst : ∀ s : S, ez.dx.view.proj s = q₀) : False := by
  obtain ⟨s₁, hs₁, _⟩ := ez.witness₁
  obtain ⟨s₂, hs₂, _⟩ := ez.witness₂
  have h1 : q₀ = ez.b₁ := (hConst s₁).symm.trans hs₁
  have h2 : q₀ = ez.b₂ := (hConst s₂).symm.trans hs₂
  exact ez.nontrivialMacro (h1.symm.trans h2)

/-- Explicit finite witness that constant projection `fun _ : Bool × Bool => true` cannot host `EmergentZi`. -/
theorem finite_const_fails_emergentZi :
    ¬ ∃ ez : EmergentZi (Bool × Bool) Bool Unit Bool (fun _ => Bool) (Bool → Bool) Nat,
      ez.dx.view.proj = (fun _ => true) := by
  intro ⟨ez, hProj⟩
  exact const_fails_emergentZi true ez (fun s => congrFun hProj s)

/-- Both `SiblingCorruptSystem` (sibling channel corruption) and `ConfoundedForkModel`
(passive closure without surgical quotient) fail the `EmergentZi` surgical write-isolation interface. -/
theorem passive_confounded_fails_write_isolation :
    (¬ ModularWriteIsolated SiblingCorruptSystem SiblingCorruptSystem.mech
      (fun i j => i = j) (fun i m' => i = false ∧ m' = fun _ => true)) ∧
    (PassiveClosed forkAgreeWindow (passiveStep ConfoundedForkModel ConfoundedForkModel.mech) ∧
     ¬ ModularSurgicalQuotient forkAgreeWindow ConfoundedForkModel ConfoundedForkModel.mech
       forkScope forkForceC1) := by
  have hNotSibIso : ¬ ModularWriteIsolated SiblingCorruptSystem SiblingCorruptSystem.mech
      (fun i j => i = j) (fun i m' => i = false ∧ m' = fun _ => true) := by
    intro ⟨_, hIso⟩
    have hEq := hIso false (fun _ => true) true (false, false) ⟨rfl, rfl⟩
      (fun h => Bool.noConfusion h)
    exact Bool.noConfusion hEq
  have hPass : PassiveClosed forkAgreeWindow
      (passiveStep ConfoundedForkModel ConfoundedForkModel.mech) := by
    intro s s' _
    rcases s with ⟨z, _, _⟩
    rcases s' with ⟨z', _, _⟩
    cases z <;> cases z' <;> rfl
  have hNoQuot : ¬ ModularSurgicalQuotient forkAgreeWindow ConfoundedForkModel
      ConfoundedForkModel.mech forkScope forkForceC1 := by
    intro ⟨⟨_, hComm⟩, _⟩
    have hEq := (hComm .c1 (fun _ => true) ⟨rfl, fun _ => rfl⟩ (true, true, true)).trans
      ((hComm .c1 (fun _ => true) ⟨rfl, fun _ => rfl⟩ (false, false, false)).symm)
    exact Bool.noConfusion hEq
  exact ⟨hNotSibIso, hPass, hNoQuot⟩

-- ============================================================================
-- Section 3: `04c` `14`-Atom `S₀` + Four-Wall Typed AST & Canonical `ContextState`
-- ============================================================================

abbrev CarrierId := Nat
abbrev MorphId := Nat
abbrev HorizonId := Nat
abbrev ChannelId := Nat
abbrev SymId := Nat
abbrev AtlasId := Nat
abbrev OfferId := Nat
abbrev StepClock := Nat

inductive ScaleKind where
  | nat
  | rat
  | real

/-- Value-level operators of `量` (`zero`, `add`, `unitOne`). -/
inductive ScaleOp where
  | zero
  | add
  | unitOne

inductive FixPol where
  | lfp
  | gfp

/-- Typed term AST over `04c` `S₀` (`化`, `合`, `量`, surgical channels `施`, `凡` transposition). -/
inductive TermExpr where
  | var (idx : Nat)
  | morphApp (m : MorphId) (arg : TermExpr)
  | pair (t₁ t₂ : TermExpr)
  | fst (t : TermExpr)
  | snd (t : TermExpr)
  | scaleTerm (op : ScaleOp) (args : List TermExpr)
  | chanRead (ch : ChannelId) (s : TermExpr)
  | doStepT (ch : ChannelId) (mech s : TermExpr)
  | abs (argC : CarrierId) (body : TermExpr)
  | app (fn arg : TermExpr)

/-- Typed first-order formula AST over `S₀` (`同`, `量.不逾`, `非`, `合`, `或`, `凡`, `有`,
`动`, `迭`, and strict `v < n` stratified `称`). -/
inductive FormulaExpr where
  | eq (c : CarrierId) (t₁ t₂ : TermExpr)
  | scaleLe (t₁ t₂ : TermExpr)
  | not (φ : FormulaExpr)
  | and (φ ψ : FormulaExpr)
  | or (φ ψ : FormulaExpr)
  | pi (dom : CarrierId) (guard body : FormulaExpr)
  | sigma (dom : CarrierId) (body : FormulaExpr)
  | stepRel (c : CarrierId) (t₁ t₂ : TermExpr)
  | fix (pol : FixPol) (c : CarrierId) (stepF : FormulaExpr) (t : TermExpr)
  | quote (v n : Nat) (hLt : v < n) (inner : FormulaExpr)

/-- 1. Domain carrier entry (`域`, optionally carrying a group symmetry action `群作于域`). -/
structure CarrierEntry where
  id : CarrierId
  hasGroupAction : Bool
  cardBound : Option Nat
  freeCarrier : Bool

/-- 2. Morphism entry (`化`). -/
structure MorphEntry where
  id : MorphId
  dom : CarrierId
  cod : CarrierId
  isEquivariant : Bool
  composedOf : Option (MorphId × MorphId)

/-- 3. Active horizon frame (`境`): tracks refinement / coarsening morphisms and `S2` closure. -/
structure HorizonFrame where
  id : HorizonId
  inner : CarrierId
  outer : CarrierId
  projMorph : MorphId
  coarsenMorph : Option MorphId
  refinesParent : Option (HorizonId × MorphId)
  isEmpiricalS2 : Bool
  scopeClosed : Bool

/-- 4. Multi-patch atlas entry (`合` / `P3`). -/
structure AtlasLedger where
  id : AtlasId
  patchCarrier : CarrierId
  claimCarrier : CarrierId
  valCarrier : CarrierId
  gluingStatus : Option Bool

/-- 5. Focus telescope (`临` focus frame). -/
structure FocusStack where
  telescope : List CarrierId
  named : List (SymId × CarrierId)
  assumeDepth : Nat

/-- 6. Five-state + retirement fiber verdict (`衡` L2a + L2b `退`). -/
inductive FiberVerdict where
  | emptyV
  | dingV
  | falseV
  | queV (witnessPos witnessNeg : Nat)
  | lueV (scope : HorizonId)
  | retiredV (fromT toT : StepClock) (rootPred : Nat)

structure FiberJudgment where
  horizon : HorizonId
  predId : Nat
  coord : Nat
  verdict : FiberVerdict
  stratum : ModeBase

inductive DebtKind where
  | queSplit
  | horizonShift
  | unmappedYet
  | ambiguousParse
  | unmappedRun

structure DebtSlot where
  debtId : Nat
  horizon : HorizonId
  kind : DebtKind

/-- 7. Causal and surgical intervention ledger (`动` + `施`). -/
structure CausalEdge where
  fromT : StepClock
  toT : StepClock
  carrier : CarrierId
  isSurgical : Bool
  targetChan : Option ChannelId
  writeIsolatedChecked : Bool

structure RetiredStepRecord where
  fromT : StepClock
  toT : StepClock
  carrier : CarrierId
  retiredRoot : Nat

structure CausalLedger where
  clock : StepClock
  channels : List (ChannelId × CarrierId)
  causalScope : List (ChannelId × ChannelId)
  history : List CausalEdge
  retiredChain : List RetiredStepRecord

/-- 8. Ordered additive scale & dissipative vessel ledger (`量` + `器`). -/
structure VesselEntry where
  carrier : CarrierId
  storageMorph : MorphId
  drainMorph : MorphId
  supplyMorph : MorphId

structure ScaleLedger where
  scaleKind : ScaleKind
  scaleCarrier : CarrierId
  vessels : List VesselEntry

/-- 11–12. Transient parser buffers (`forkStack`, `ambiguityBag`). -/
structure ForkSnapshot where
  hasSeenZe : Bool
  anteId : Nat

structure AmbiguityBranch where
  branchId : Nat
  labelSym : SymId

/-- Typed executable `S₀` command AST (`SeedExpr`). -/
inductive SeedExpr where
  | declCarrier (e : CarrierEntry)
  | declMorph (m : MorphEntry)
  | enterHorizon (h : HorizonFrame) (isShift : Bool)
  | joinHorizon (h₁ h₂ : HorizonId)
  | assertF (φ : FormulaExpr)
  | stepClock (c : CarrierId) (r : FormulaExpr)
  | doSurgical (c : CarrierId) (ch : ChannelId) (mech : TermExpr)
  | bindScale (kind : ScaleKind) (c : CarrierId)
  | declareYuan (offerId : OfferId) (φ : FormulaExpr)
  | defineSym (sym : SymId) (isS2 : Bool) (body : SeedExpr)
  | seq (e₁ e₂ : SeedExpr)

/-- Surface `WenExpr` allowing symbolic references `ref sym` into `DefEnv` (for M5). -/
inductive WenExpr where
  | prim (e : SeedExpr)
  | ref (sym : SymId)
  | seq (e₁ e₂ : WenExpr)

/-- 10. Well-founded acyclic definition environment (`S1 structDef` vs `S2 calibratedDef`). -/
inductive DefEntry where
  | structDef
      (sym : SymId)
      (rank : Nat)
      (stratum : Nat)
      (body : WenExpr)
      (deps : List SymId)
  | calibratedDef
      (sym : SymId)
      (scope : HorizonId)
      (guardPredId : Nat)
      (body : WenExpr)
      (provenanceTag : Nat)
      (closed : Bool)

structure DefEnv where
  entries : List DefEntry

/-- Unified 10+2 canonical `ContextState`. -/
structure ContextState where
  carriers : List CarrierEntry
  morphisms : List MorphEntry
  horizonStack : List HorizonFrame
  atlases : List AtlasLedger
  focusStack : FocusStack
  fiberLedger : List FiberJudgment
  debts : List DebtSlot
  causalLedger : CausalLedger
  scaleLedger : Option ScaleLedger
  modeEffect : ModeEffect
  readingLogWen : List Nat
  defEnv : DefEnv
  forkStack : List ForkSnapshot
  ambiguityBag : List AmbiguityBranch

-- ============================================================================
-- Section 4: Helpers, `DefEnvWF`, `ContextStateWF`, and Executable `evalSeed`
-- ============================================================================

def hasCarrierId (cs : List CarrierEntry) (cid : CarrierId) : Bool :=
  cs.any (fun e => Nat.beq e.id cid)

def hasMorphId (ms : List MorphEntry) (mid : MorphId) : Bool :=
  ms.any (fun m => Nat.beq m.id mid)

def lookupHorizon (hs : List HorizonFrame) (hid : HorizonId) : Option HorizonFrame :=
  hs.find? (fun h => Nat.beq h.id hid)

def DefEntry.symOf : DefEntry → SymId
  | .structDef s _ _ _ _ => s
  | .calibratedDef s _ _ _ _ _ => s

def DefEntry.matchSym (sym : SymId) (d : DefEntry) : Bool :=
  Nat.beq d.symOf sym

def lookupDef (env : DefEnv) (sym : SymId) : Option DefEntry :=
  env.entries.find? (DefEntry.matchSym sym)

def DefEntry.isStruct : DefEntry → Bool
  | .structDef _ _ _ _ _ => true
  | .calibratedDef _ _ _ _ _ _ => false

def DefEntry.isClosedS2 : DefEntry → Bool
  | .structDef _ _ _ _ _ => false
  | .calibratedDef _ _ _ _ _ cl => cl

def DefEnv.closeShiftedS2 (env : DefEnv) (oldTopId : HorizonId) : DefEnv where
  entries := env.entries.map fun d =>
    match d with
    | .structDef s r st b ds => .structDef s r st b ds
    | .calibratedDef s sc g b tag cl =>
      cond (Nat.beq sc oldTopId)
        (.calibratedDef s sc g b tag false)
        (.calibratedDef s sc g b tag cl)

def closeHorizonFrames (hs : List HorizonFrame) : List HorizonFrame :=
  hs.map fun h => { h with scopeClosed := false }

def retireActiveJudgments (tFrom tTo : StepClock) (rootId : Nat)
    (js : List FiberJudgment) : List FiberJudgment :=
  js.map fun j =>
    match j.verdict with
    | .emptyV => j
    | .dingV => { j with verdict := .retiredV tFrom tTo rootId }
    | .falseV => j
    | .queV _ _ => j
    | .lueV _ => { j with verdict := .retiredV tFrom tTo rootId }
    | .retiredV _ _ _ => j

def checkWriteIsolated (scope : List (ChannelId × ChannelId)) (chans : List (ChannelId × CarrierId))
    (target : ChannelId) : Bool :=
  chans.all fun p =>
    (Nat.beq p.1 target) || scope.any (fun q => Nat.beq q.1 target && Nat.beq q.2 p.1)

/-- Collects all `SymId` references inside a `WenExpr`. -/
def wenExprRefs : WenExpr → List SymId
  | .prim _ => []
  | .ref s => [s]
  | .seq e₁ e₂ => wenExprRefs e₁ ++ wenExprRefs e₂

/-- Maximum rank bound `(rank + 1)` over all `structDef` references in a `WenExpr`. -/
def exprMaxRank (env : DefEnv) : WenExpr → Nat
  | .prim _ => 0
  | .ref s =>
    match lookupDef env s with
    | none => 0
    | some (.structDef _ r _ _ _) => r + 1
    | some (.calibratedDef _ _ _ _ _ _) => 0
  | .seq e₁ e₂ => natMax (exprMaxRank env e₁) (exprMaxRank env e₂)

def wenExprSize : WenExpr → Nat
  | .prim _ => 1
  | .ref _ => 1
  | .seq e₁ e₂ => wenExprSize e₁ + wenExprSize e₂ + 1

/-- Syntactic purity check: a `SeedExpr` contains no `declareYuan` (`S3`) and no `S2` definitions/horizons. -/
def SeedExpr.isCleanS1 : SeedExpr → Prop
  | .declCarrier _ => True
  | .declMorph _ => True
  | .enterHorizon h _ => h.isEmpiricalS2 = false
  | .joinHorizon _ _ => True
  | .assertF _ => True
  | .stepClock _ _ => True
  | .doSurgical _ _ _ => True
  | .bindScale _ _ => True
  | .declareYuan _ _ => False
  | .defineSym _ isS2 body => isS2 = false ∧ body.isCleanS1
  | .seq e₁ e₂ => e₁.isCleanS1 ∧ e₂.isCleanS1

/-- Syntactic purity check on `WenExpr` against `DefEnv`. -/
def WenExpr.isLocalCleanS1 : WenExpr → Prop
  | .prim e => e.isCleanS1
  | .ref _ => True
  | .seq e₁ e₂ => e₁.isLocalCleanS1 ∧ e₂.isLocalCleanS1

/-- Every `S1` `structDef` has unique `sym`, strict rank ordering `r' < r`, and clean `S1` body. -/
def DefEnvWF (env : DefEnv) : Prop :=
  (∀ d ∈ env.entries, lookupDef env d.symOf = some d) ∧
  (∀ s r st body deps, lookupDef env s = some (.structDef s r st body deps) →
    body.isLocalCleanS1 ∧
    (∀ d ∈ wenExprRefs body, ∃ r' st' b' ds',
      lookupDef env d = some (.structDef d r' st' b' ds') ∧ r' < r))

/-- Computes the next fresh `S1` rank inside a `DefEnv`. -/
def DefEnv.nextRank (env : DefEnv) : Nat :=
  env.entries.foldl (fun acc d =>
    match d with
    | .structDef _ r _ _ _ => natMax acc (r + 1)
    | .calibratedDef _ _ _ _ _ _ => acc) 0

/-- Mode transition helpers honoring the Four-Wall lattice (`理 · 验 · 愿 · 闻`). -/
def enterS2Mode (m : ModeEffect) : ModeEffect :=
  match m.base with
  | .li _ => .ofYan [] m.taint.effVars
  | .yan => m
  | .yuan => m
  | .wen => m

def quoteMode (v n : Nat) (m : ModeEffect) : ModeEffect :=
  match m.base with
  | .li k => cond (Nat.beq k v) (.cleanLi n) m
  | .yan => m
  | .yuan => m
  | .wen => m

/-- Extract top `StrictQuote v n` updates from a `FormulaExpr` when `v < n`. -/
def applyFormulaMode (m : ModeEffect) : FormulaExpr → ModeEffect
  | .eq _ _ _ => m
  | .scaleLe _ _ => m
  | .not φ => applyFormulaMode m φ
  | .and φ ψ => applyFormulaMode (applyFormulaMode m φ) ψ
  | .or φ ψ => applyFormulaMode (applyFormulaMode m φ) ψ
  | .pi _ g b => applyFormulaMode (applyFormulaMode m g) b
  | .sigma _ b => applyFormulaMode m b
  | .stepRel _ _ _ => m
  | .fix _ _ s _ => applyFormulaMode m s
  | .quote v n _ inner => applyFormulaMode (quoteMode v n m) inner

/-- Executable deterministic `SeedExpr` evaluator (`evalSeed : SeedExpr → ContextState → ContextState`). -/
def evalSeed : SeedExpr → ContextState → ContextState
  | .declCarrier e, C =>
    cond (hasCarrierId C.carriers e.id) C { C with carriers := e :: C.carriers }
  | .declMorph m, C =>
    cond (hasMorphId C.morphisms m.id) C { C with morphisms := m :: C.morphisms }
  | .enterHorizon h isShift, C =>
    let newMode := cond h.isEmpiricalS2 (enterS2Mode C.modeEffect) C.modeEffect
    cond isShift
      (match C.horizonStack with
       | [] => { C with horizonStack := [h], modeEffect := newMode }
       | topH :: rest =>
         { C with
           horizonStack := h :: closeHorizonFrames rest
           defEnv := C.defEnv.closeShiftedS2 topH.id
           debts := { debtId := C.debts.length, horizon := topH.id, kind := .horizonShift } :: C.debts
           modeEffect := newMode })
      { C with horizonStack := h :: C.horizonStack, modeEffect := newMode }
  | .joinHorizon h₁ h₂, C =>
    match lookupHorizon C.horizonStack h₁ with
    | none => C
    | some f₁ =>
      match lookupHorizon C.horizonStack h₂ with
      | none => C
      | some f₂ =>
        let joined : HorizonFrame :=
          { id := f₁.id
            inner := f₁.inner
            outer := f₁.outer
            projMorph := f₁.projMorph
            coarsenMorph := none
            refinesParent := some (f₁.id, f₂.projMorph)
            isEmpiricalS2 := f₁.isEmpiricalS2 || f₂.isEmpiricalS2
            scopeClosed := f₁.scopeClosed && f₂.scopeClosed }
        { C with horizonStack := joined :: C.horizonStack }
  | .assertF φ, C =>
    { C with modeEffect := applyFormulaMode C.modeEffect φ }
  | .stepClock c _, C =>
    let t0 := C.causalLedger.clock
    let t1 := t0 + 1
    let edge : CausalEdge :=
      { fromT := t0, toT := t1, carrier := c, isSurgical := false,
        targetChan := none, writeIsolatedChecked := false }
    let retRec : RetiredStepRecord :=
      { fromT := t0, toT := t1, carrier := c, retiredRoot := c }
    { C with
      causalLedger :=
        { C.causalLedger with
          clock := t1
          history := edge :: C.causalLedger.history
          retiredChain := retRec :: C.causalLedger.retiredChain }
      fiberLedger := retireActiveJudgments t0 t1 c C.fiberLedger }
  | .doSurgical c ch _, C =>
    let t0 := C.causalLedger.clock
    let t1 := t0 + 1
    let isoOk := checkWriteIsolated C.causalLedger.causalScope C.causalLedger.channels ch
    let edge : CausalEdge :=
      { fromT := t0, toT := t1, carrier := c, isSurgical := true,
        targetChan := some ch, writeIsolatedChecked := isoOk }
    { C with
      causalLedger :=
        { C.causalLedger with
          clock := t1
          history := edge :: C.causalLedger.history } }
  | .bindScale kind c, C =>
    { C with scaleLedger := some { scaleKind := kind, scaleCarrier := c, vessels := [] } }
  | .declareYuan offerId _, C =>
    let newOffers := offerId :: C.modeEffect.taint.offers
    { C with modeEffect := .ofYuan newOffers C.modeEffect.taint.effVars }
  | .defineSym sym isS2 body, C =>
    cond isS2
      (match C.horizonStack with
       | [] => C
       | topH :: _ =>
         let entry := DefEntry.calibratedDef sym topH.id 0 (.prim body) 0 true
         { C with
           defEnv := { entries := entry :: C.defEnv.entries }
           modeEffect := enterS2Mode C.modeEffect })
      (let r := C.defEnv.nextRank
       let entry := DefEntry.structDef sym r 0 (.prim body) []
       { C with defEnv := { entries := entry :: C.defEnv.entries } })
  | .seq e₁ e₂, C =>
    evalSeed e₂ (evalSeed e₁ C)

-- ============================================================================
-- Section 5: Well-Formedness Invariant & Meta-Theorem M1 (`meta1_evalSeed_preserves_wf`)
-- ============================================================================

/-- Well-formedness of `ContextState`:
1. `ModeWellFormed C.modeEffect` (offer conservativity & `wen`/`li`/`yan` invariants);
2. `DefEnvWF C.defEnv` (acyclic strict-rank `S1` DAG & `S1` hygiene);
3. Bounded ambiguity bag (`C.ambiguityBag.length ≤ 4`). -/
structure ContextStateWF (C : ContextState) : Prop where
  modeWF : ModeWellFormed C.modeEffect
  defEnvWF : DefEnvWF C.defEnv
  ambiguityBounded : C.ambiguityBag.length ≤ 4

/-- Local admissibility precondition for `SeedExpr` over `C`. -/
def SeedExprAdmissible : SeedExpr → ContextState → Prop
  | .declCarrier _, _ => True
  | .declMorph _, _ => True
  | .enterHorizon _ _, _ => True
  | .joinHorizon _ _, _ => True
  | .assertF _, _ => True
  | .stepClock _ _, _ => True
  | .doSurgical _ _ _, _ => True
  | .bindScale _ _, _ => True
  | .declareYuan _ _, _ => True
  | .defineSym sym false body, C =>
    lookupDef C.defEnv sym = none ∧
    body.isCleanS1 ∧
    (∀ d ∈ C.defEnv.entries, d.symOf ≠ sym)
  | .defineSym sym true _, C =>
    lookupDef C.defEnv sym = none ∧
    (∀ d ∈ C.defEnv.entries, d.symOf ≠ sym)
  | .seq e₁ e₂, C =>
    SeedExprAdmissible e₁ C ∧ SeedExprAdmissible e₂ (evalSeed e₁ C)

private theorem enterS2Mode_preserves_wf (m : ModeEffect) (hWf : ModeWellFormed m) :
    ModeWellFormed (enterS2Mode m) := by
  cases m with
  | mk b t hSync =>
    cases b with
    | li _ => exact rfl
    | yan => exact hWf
    | yuan => exact hWf
    | wen => exact hWf

private theorem quoteMode_preserves_wf (v n : Nat) (m : ModeEffect) (hWf : ModeWellFormed m) :
    ModeWellFormed (quoteMode v n m) := by
  cases m with
  | mk b t hSync =>
    cases b with
    | li k =>
      change ModeWellFormed (cond (Nat.beq k v) (.cleanLi n) ⟨.li k, t, hSync⟩)
      cases Nat.beq k v
      · exact hWf
      · exact rfl
    | yan => exact hWf
    | yuan => exact hWf
    | wen => exact hWf

private theorem applyFormulaMode_preserves_wf (m : ModeEffect) (hWf : ModeWellFormed m) :
    ∀ φ : FormulaExpr, ModeWellFormed (applyFormulaMode m φ)
  | .eq _ _ _ => hWf
  | .scaleLe _ _ => hWf
  | .not φ => applyFormulaMode_preserves_wf m hWf φ
  | .and φ ψ => applyFormulaMode_preserves_wf _ (applyFormulaMode_preserves_wf m hWf φ) ψ
  | .or φ ψ => applyFormulaMode_preserves_wf _ (applyFormulaMode_preserves_wf m hWf φ) ψ
  | .pi _ g b => applyFormulaMode_preserves_wf _ (applyFormulaMode_preserves_wf m hWf g) b
  | .sigma _ b => applyFormulaMode_preserves_wf m hWf b
  | .stepRel _ _ _ => hWf
  | .fix _ _ s _ => applyFormulaMode_preserves_wf m hWf s
  | .quote v n _ inner =>
    applyFormulaMode_preserves_wf _ (quoteMode_preserves_wf v n m hWf) inner

private theorem mem_map_elim {α β : Type u} {f : α → β} {y : β} :
    ∀ {xs : List α}, y ∈ xs.map f → ∃ x ∈ xs, f x = y
  | [], h => nomatch h
  | x :: _, h => by
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨x₀, hx₀, hEq⟩ := mem_map_elim ht
      exact ⟨x₀, .tail _ hx₀, hEq⟩

private theorem defEnvWF_closeShiftedS2 (env : DefEnv) (hWF : DefEnvWF env) (oldTopId : HorizonId) :
    DefEnvWF (env.closeShiftedS2 oldTopId) := by
  let f : DefEntry → DefEntry := fun d =>
    match d with
    | .structDef s r st b ds => .structDef s r st b ds
    | .calibratedDef s sc g b tag cl =>
      cond (Nat.beq sc oldTopId)
        (.calibratedDef s sc g b tag false)
        (.calibratedDef s sc g b tag cl)
  have hSym : ∀ d, (f d).symOf = d.symOf := by
    intro d
    cases d with
    | structDef _ _ _ _ _ => rfl
    | calibratedDef _ sc _ _ _ _ =>
      dsimp only [f]
      cases Nat.beq sc oldTopId <;> rfl
  have hMatch : ∀ sym d, DefEntry.matchSym sym (f d) = DefEntry.matchSym sym d := by
    intro sym d
    unfold DefEntry.matchSym
    rw [hSym d]
  have hLookup : ∀ sym, lookupDef (env.closeShiftedS2 oldTopId) sym = (lookupDef env sym).map f := by
    intro sym
    exact list_find_map_eq (DefEntry.matchSym sym) f (hMatch sym) env.entries
  constructor
  · intro d hd
    unfold DefEnv.closeShiftedS2 at hd
    obtain ⟨d₀, hd₀, rfl⟩ := mem_map_elim hd
    rw [hLookup (f d₀).symOf, hSym d₀, hWF.1 d₀ hd₀]
    rfl
  · intro s r st body deps hFind
    rw [hLookup s] at hFind
    cases hOrig : lookupDef env s with
    | none =>
      rw [hOrig] at hFind
      cases hFind
    | some d₀ =>
      rw [hOrig] at hFind
      cases d₀ with
      | calibratedDef _ sc _ _ _ _ =>
        dsimp only [Option.map, f] at hFind
        cases hEq : Nat.beq sc oldTopId with
        | false =>
          rw [hEq] at hFind
          cases hFind
        | true =>
          rw [hEq] at hFind
          cases hFind
      | structDef s₀ r₀ st₀ b₀ ds₀ =>
        change Option.some (DefEntry.structDef s₀ r₀ st₀ b₀ ds₀) =
          some (DefEntry.structDef s r st body deps) at hFind
        cases hFind
        have hBody := hWF.2 s r st body deps hOrig
        refine ⟨hBody.1, ?_⟩
        intro d hd
        obtain ⟨r', st', b', ds', hDep, hLt⟩ := hBody.2 d hd
        refine ⟨r', st', b', ds', ?_, hLt⟩
        rw [hLookup d, hDep]
        rfl

private theorem mem_of_find_some {α : Type u} {p : α → Bool} :
    ∀ {xs : List α} {a : α}, xs.find? p = some a → a ∈ xs
  | [], _, h => nomatch h
  | x :: _, _, h => by
    rw [list_find_cons_0] at h
    cases hpx : p x with
    | true =>
      rw [hpx] at h
      cases h
      exact .head _
    | false =>
      rw [hpx] at h
      exact .tail _ (mem_of_find_some h)

private theorem defEnvWF_cons_structDef (env : DefEnv) (hWF : DefEnvWF env)
    (sym r st : Nat) (body : WenExpr) (deps : List SymId)
    (hNoDup : ∀ d ∈ env.entries, d.symOf ≠ sym)
    (hClean : body.isLocalCleanS1)
    (hDeps : ∀ d ∈ wenExprRefs body, ∃ r' st' b' ds',
      lookupDef env d = some (.structDef d r' st' b' ds') ∧ r' < r) :
    DefEnvWF { entries := .structDef sym r st body deps :: env.entries } := by
  let newE : DefEntry := .structDef sym r st body deps
  have hLookupEq : ∀ x, x ≠ sym →
      lookupDef { entries := newE :: env.entries } x = lookupDef env x := by
    intro x hx
    unfold lookupDef
    rw [list_find_cons_0]
    dsimp only [DefEntry.matchSym, DefEntry.symOf, newE]
    rw [nat_beq_false_of_ne (fun h => hx h.symm)]
  have hLookupSelf : lookupDef { entries := newE :: env.entries } sym = some newE := by
    unfold lookupDef
    rw [list_find_cons_0]
    dsimp only [DefEntry.matchSym, DefEntry.symOf, newE]
    rw [nat_beq_refl]
  constructor
  · intro d hd
    cases hd with
    | head => exact hLookupSelf
    | tail _ hMem =>
      have hNe : d.symOf ≠ sym := hNoDup d hMem
      rw [hLookupEq d.symOf hNe]
      exact hWF.1 d hMem
  · intro s r₀ st₀ body₀ deps₀ hFind
    cases hDec : Nat.beq s sym with
    | true =>
      have hs : s = sym := nat_beq_eq hDec
      rw [hs] at hFind
      rw [hLookupSelf] at hFind
      dsimp only [newE] at hFind
      injection hFind with hEq
      cases hEq
      refine ⟨hClean, ?_⟩
      intro d hd
      obtain ⟨r', st', b', ds', hDep, hLt⟩ := hDeps d hd
      have hNe : d ≠ sym := by
        intro hEq2
        rw [hEq2] at hDep
        have hMem : DefEntry.structDef sym r' st' b' ds' ∈ env.entries :=
          mem_of_find_some hDep
        exact hNoDup _ hMem rfl
      refine ⟨r', st', b', ds', ?_, hLt⟩
      rw [hLookupEq d hNe]
      exact hDep
    | false =>
      have hs : s ≠ sym := fun hEq =>
        Bool.noConfusion ((nat_beq_refl sym).symm.trans (hEq ▸ hDec))
      rw [hLookupEq s hs] at hFind
      have hBody := hWF.2 s r₀ st₀ body₀ deps₀ hFind
      refine ⟨hBody.1, ?_⟩
      intro d hd
      obtain ⟨r', st', b', ds', hDep, hLt⟩ := hBody.2 d hd
      have hNe : d ≠ sym := by
        intro hEq2
        rw [hEq2] at hDep
        have hMem : DefEntry.structDef sym r' st' b' ds' ∈ env.entries :=
          mem_of_find_some hDep
        exact hNoDup _ hMem rfl
      refine ⟨r', st', b', ds', ?_, hLt⟩
      rw [hLookupEq d hNe]
      exact hDep

private theorem defEnvWF_cons_calibratedDef (env : DefEnv) (hWF : DefEnvWF env)
    (sym scope guardId : Nat) (body : WenExpr) (tag : Nat) (cl : Bool)
    (hNoDup : ∀ d ∈ env.entries, d.symOf ≠ sym) :
    DefEnvWF { entries := .calibratedDef sym scope guardId body tag cl :: env.entries } := by
  let newE : DefEntry := .calibratedDef sym scope guardId body tag cl
  have hLookupEq : ∀ x, x ≠ sym →
      lookupDef { entries := newE :: env.entries } x = lookupDef env x := by
    intro x hx
    unfold lookupDef
    rw [list_find_cons_0]
    dsimp only [DefEntry.matchSym, DefEntry.symOf, newE]
    rw [nat_beq_false_of_ne (fun h => hx h.symm)]
  have hLookupSelf : lookupDef { entries := newE :: env.entries } sym = some newE := by
    unfold lookupDef
    rw [list_find_cons_0]
    dsimp only [DefEntry.matchSym, DefEntry.symOf, newE]
    rw [nat_beq_refl]
  constructor
  · intro d hd
    cases hd with
    | head => exact hLookupSelf
    | tail _ hMem =>
      have hNe : d.symOf ≠ sym := hNoDup d hMem
      rw [hLookupEq d.symOf hNe]
      exact hWF.1 d hMem
  · intro s r₀ st₀ body₀ deps₀ hFind
    cases hDec : Nat.beq s sym with
    | true =>
      have hs : s = sym := nat_beq_eq hDec
      rw [hs] at hFind
      rw [hLookupSelf] at hFind
      dsimp only [newE] at hFind
      cases hFind
    | false =>
      have hs : s ≠ sym := fun hEq =>
        Bool.noConfusion ((nat_beq_refl sym).symm.trans (hEq ▸ hDec))
      rw [hLookupEq s hs] at hFind
      have hBody := hWF.2 s r₀ st₀ body₀ deps₀ hFind
      refine ⟨hBody.1, ?_⟩
      intro d hd
      obtain ⟨r', st', b', ds', hDep, hLt⟩ := hBody.2 d hd
      have hNe : d ≠ sym := by
        intro hEq2
        rw [hEq2] at hDep
        have hMem : DefEntry.structDef sym r' st' b' ds' ∈ env.entries :=
          mem_of_find_some hDep
        exact hNoDup _ hMem rfl
      refine ⟨r', st', b', ds', ?_, hLt⟩
      rw [hLookupEq d hNe]
      exact hDep

/-- **Meta-Theorem M1 (`meta1_evalSeed_preserves_wf`, `0` axioms):**
Every admissible `SeedExpr` preserves `ContextStateWF` (`ModeWellFormed`, `DefEnvWF`, and
`ambiguityBag` bound) under `evalSeed`. -/
theorem meta1_evalSeed_preserves_wf (e : SeedExpr) (C : ContextState)
    (hWF : ContextStateWF C) (hAdm : SeedExprAdmissible e C) :
    ContextStateWF (evalSeed e C) := by
  induction e generalizing C with
  | declCarrier e =>
    dsimp only [evalSeed]
    cases hasCarrierId C.carriers e.id
    · exact ⟨hWF.modeWF, hWF.defEnvWF, hWF.ambiguityBounded⟩
    · exact hWF
  | declMorph m =>
    dsimp only [evalSeed]
    cases hasMorphId C.morphisms m.id
    · exact ⟨hWF.modeWF, hWF.defEnvWF, hWF.ambiguityBounded⟩
    · exact hWF
  | enterHorizon h isShift =>
    have hMode : ModeWellFormed (cond h.isEmpiricalS2 (enterS2Mode C.modeEffect) C.modeEffect) := by
      cases h.isEmpiricalS2
      · exact hWF.modeWF
      · exact enterS2Mode_preserves_wf C.modeEffect hWF.modeWF
    cases isShift with
    | false =>
      exact ⟨hMode, hWF.defEnvWF, hWF.ambiguityBounded⟩
    | true =>
      cases hs : C.horizonStack with
      | nil =>
        dsimp only [evalSeed]
        rw [hs]
        exact ⟨hMode, hWF.defEnvWF, hWF.ambiguityBounded⟩
      | cons topH _ =>
        dsimp only [evalSeed]
        rw [hs]
        exact ⟨hMode, defEnvWF_closeShiftedS2 C.defEnv hWF.defEnvWF topH.id, hWF.ambiguityBounded⟩
  | joinHorizon h₁ h₂ =>
    dsimp only [evalSeed]
    cases lookupHorizon C.horizonStack h₁ with
    | none => exact hWF
    | some _ =>
      cases lookupHorizon C.horizonStack h₂ with
      | none => exact hWF
      | some _ => exact ⟨hWF.modeWF, hWF.defEnvWF, hWF.ambiguityBounded⟩
  | assertF φ =>
    exact ⟨applyFormulaMode_preserves_wf C.modeEffect hWF.modeWF φ, hWF.defEnvWF, hWF.ambiguityBounded⟩
  | stepClock _ _ =>
    exact ⟨hWF.modeWF, hWF.defEnvWF, hWF.ambiguityBounded⟩
  | doSurgical _ _ _ =>
    exact ⟨hWF.modeWF, hWF.defEnvWF, hWF.ambiguityBounded⟩
  | bindScale _ _ =>
    exact ⟨hWF.modeWF, hWF.defEnvWF, hWF.ambiguityBounded⟩
  | declareYuan _ _ =>
    refine ⟨?_, hWF.defEnvWF, hWF.ambiguityBounded⟩
    intro _ hNe
    exact nomatch hNe
  | defineSym sym isS2 body =>
    cases isS2 with
    | false =>
      obtain ⟨_, hClean, hNoDup⟩ := hAdm
      dsimp only [evalSeed]
      refine ⟨hWF.modeWF, ?_, hWF.ambiguityBounded⟩
      exact defEnvWF_cons_structDef C.defEnv hWF.defEnvWF sym C.defEnv.nextRank 0
        (.prim body) [] hNoDup hClean (fun _ hMem => nomatch hMem)
    | true =>
      obtain ⟨_, hNoDup⟩ := hAdm
      dsimp only [evalSeed]
      cases hs : C.horizonStack with
      | nil => exact hWF
      | cons topH _ =>
        refine ⟨enterS2Mode_preserves_wf C.modeEffect hWF.modeWF, ?_, hWF.ambiguityBounded⟩
        exact defEnvWF_cons_calibratedDef C.defEnv hWF.defEnvWF sym topH.id 0
          (.prim body) 0 true hNoDup
  | seq e₁ e₂ ih₁ ih₂ =>
    exact ih₂ (evalSeed e₁ C) (ih₁ C hWF hAdm.1) hAdm.2

-- ============================================================================
-- Section 6: Meta-Theorem M2a (`meta2a_evalSeed_internal_dpi`)
-- ============================================================================

/-- Horizon interpreter mapping `HorizonFrame` stacks into concrete `View Inner Outer` windows. -/
structure HorizonInterpreter (Inner : Type u) (Outer : Type v) where
  baseView : View Inner Outer
  morphFun : MorphId → Outer → Outer

/-- Evaluates a `HorizonFrame` stack bottom-up to obtain the active observation window. -/
def HorizonInterpreter.evalStack {Inner : Type u} {Outer : Type v}
    (H : HorizonInterpreter Inner Outer) : List HorizonFrame → View Inner Outer
  | [] => H.baseView
  | f :: rest =>
    match f.coarsenMorph with
    | some m => ⟨fun x => H.morphFun m ((H.evalStack rest).proj x)⟩
    | none => H.evalStack rest

/-- Semantic context interpretation at state `C`, projecting `C.horizonStack` to `activeView`. -/
structure ContextInterp (Inner : Type u) (Outer : Type v) (_C : ContextState) where
  interp : HorizonInterpreter Inner Outer

def ContextInterp.activeView {Inner : Type u} {Outer : Type v} {C : ContextState}
    (I : ContextInterp Inner Outer C) : View Inner Outer :=
  I.interp.evalStack C.horizonStack

/-- Compatibility across `evalSeed e C`: pre- and post-states share the same `HorizonInterpreter`
(WITHOUT assuming `RefinesView`). -/
def InterpCompat {Inner : Type u} {Outer : Type v} (e : SeedExpr) (C : ContextState)
    (I₀ : ContextInterp Inner Outer C) (I₁ : ContextInterp Inner Outer (evalSeed e C)) : Prop :=
  I₀.interp = I₁.interp

/-- Internal non-refining `SeedExpr` discipline: forbids `joinHorizon`, `doSurgical`, `S2` frames/defs,
horizon shifts, and uncoarsened new horizon introductions. -/
def IsInternalNonRefining : SeedExpr → Prop
  | .declCarrier _ => True
  | .declMorph _ => True
  | .enterHorizon h isShift =>
    isShift = false ∧ h.isEmpiricalS2 = false ∧ h.coarsenMorph.isSome = true
  | .joinHorizon _ _ => False
  | .assertF _ => True
  | .stepClock _ _ => True
  | .doSurgical _ _ _ => False
  | .bindScale _ _ => True
  | .declareYuan _ _ => True
  | .defineSym _ isS2 body => isS2 = false ∧ IsInternalNonRefining body
  | .seq e₁ e₂ => IsInternalNonRefining e₁ ∧ IsInternalNonRefining e₂

def refinesView_refl {Inner : Type u} {Outer : Type v} (v : View Inner Outer) :
    RefinesView v v where
  factor := id
  comm _ := rfl

def refinesView_trans {Inner : Type u} {Outer₀ : Type v} {Outer₁ : Type w} {Outer₂ : Type z}
    {v₀ : View Inner Outer₀} {v₁ : View Inner Outer₁} {v₂ : View Inner Outer₂}
    (r₀₁ : RefinesView v₀ v₁) (r₁₂ : RefinesView v₁ v₂) :
    RefinesView v₀ v₂ where
  factor o := r₁₂.factor (r₀₁.factor o)
  comm e := (congrArg r₁₂.factor (r₀₁.comm e)).trans (r₁₂.comm e)

/-- Core inductive construction: every internal non-refining `SeedExpr` induces a genuine `RefinesView`
coarsening from the pre-state active window to the post-state active window. -/
def evalSeed_internal_refinesView {Inner : Type u} {Outer : Type v}
    (H : HorizonInterpreter Inner Outer) (e : SeedExpr) (C : ContextState)
    (hInt : IsInternalNonRefining e) :
    RefinesView (H.evalStack C.horizonStack) (H.evalStack (evalSeed e C).horizonStack) :=
  match e with
  | .declCarrier e => by
    dsimp only [evalSeed]
    cases hasCarrierId C.carriers e.id
    · exact refinesView_refl _
    · exact refinesView_refl _
  | .declMorph m => by
    dsimp only [evalSeed]
    cases hasMorphId C.morphisms m.id
    · exact refinesView_refl _
    · exact refinesView_refl _
  | .enterHorizon h isShift => by
    obtain ⟨hNoShift, _, hCoarse⟩ := hInt
    subst hNoShift
    dsimp only [evalSeed, cond, HorizonInterpreter.evalStack]
    cases hm : h.coarsenMorph with
    | none =>
      rw [hm] at hCoarse
      exact False.elim (Bool.noConfusion hCoarse)
    | some m =>
      exact ⟨H.morphFun m, fun _ => rfl⟩
  | .joinHorizon _ _ => False.elim hInt
  | .assertF _ => refinesView_refl _
  | .stepClock _ _ => refinesView_refl _
  | .doSurgical _ _ _ => False.elim hInt
  | .bindScale _ _ => refinesView_refl _
  | .declareYuan _ _ => refinesView_refl _
  | .defineSym _ isS2 _ => by
    obtain ⟨hNotS2, _⟩ := hInt
    subst hNotS2
    exact refinesView_refl _
  | .seq e₁ e₂ =>
    refinesView_trans
      (evalSeed_internal_refinesView H e₁ C hInt.1)
      (evalSeed_internal_refinesView H e₂ (evalSeed e₁ C) hInt.2)

/-- Coarsening preserves any existing `QueV` / `SplitYun` fiber split. -/
theorem refinesView_carries_queV {Inner : Type u} {Outer₀ : Type v} {Outer₁ : Type w}
    {v₀ : View Inner Outer₀} {v₁ : View Inner Outer₁} (r : RefinesView v₀ v₁)
    {A : Inner → Prop} {b₀ : Outer₀} (hQ : QueV v₀ A b₀) :
    QueV v₁ A (r.factor b₀) := by
  obtain ⟨⟨e₁, he₁, ha₁⟩, ⟨e₂, he₂, hna₂⟩⟩ := hQ
  exact ⟨⟨e₁, (r.comm e₁).symm.trans (congrArg r.factor he₁), ha₁⟩,
         ⟨e₂, (r.comm e₂).symm.trans (congrArg r.factor he₂), hna₂⟩⟩

/-- **Meta-Theorem M2a (`meta2a_evalSeed_internal_dpi`, `0` axioms):**
Proved by genuine structural induction on `e : SeedExpr`:
1. `IsInternalNonRefining e` forces `r : RefinesView I₀.activeView I₁.activeView`;
2. Any pre-existing `SplitYun` at `b₀` remains split at `r.factor b₀` (never resolved internally);
3. Any `SplitYun` in `I₁.activeView` refutes every sound-and-complete outer certificate. -/
theorem meta2a_evalSeed_internal_dpi
    {Inner Outer₀ : Type u} (e : SeedExpr) (C : ContextState)
    (_hWF : ContextStateWF C) (hInt : IsInternalNonRefining e)
    (I₀ : ContextInterp Inner Outer₀ C) (I₁ : ContextInterp Inner Outer₀ (evalSeed e C))
    (hCompat : InterpCompat e C I₀ I₁) :
    ∃ r : RefinesView I₀.activeView I₁.activeView,
      (∀ (A : Inner → Prop) (b₀ : Outer₀),
        SplitYun I₀.activeView A b₀ → SplitYun I₁.activeView A (r.factor b₀)) ∧
      (∀ (A : Inner → Prop) (b₁ : Outer₀),
        SplitYun I₁.activeView A b₁ →
        ∀ cert : Outer₀ → Prop,
          ¬ ((∀ x, pullback I₁.activeView cert x → A x) ∧
             (∀ x, A x → pullback I₁.activeView cert x))) := by
  let r₀ : RefinesView (I₀.interp.evalStack C.horizonStack)
      (I₀.interp.evalStack (evalSeed e C).horizonStack) :=
    evalSeed_internal_refinesView I₀.interp e C hInt
  have hEqCompat : I₀.interp = I₁.interp := hCompat
  let r : RefinesView I₀.activeView I₁.activeView := by
    change RefinesView (I₀.interp.evalStack C.horizonStack)
      (I₁.interp.evalStack (evalSeed e C).horizonStack)
    rw [← hEqCompat]
    exact r₀
  exact ⟨r, fun _ _ hQ => refinesView_carries_queV r hQ,
    fun _ _ hQ cert => queV_refutes_exact_cert hQ cert⟩

-- ============================================================================
-- Section 7: Meta-Theorem M3 (`meta3_four_pillar_soundness`, `0` axioms)
-- ============================================================================

/-- Four-pillar `P1–P4` semantic interpretation anchored to `ContextState`. -/
structure ReasonInterp (Inner Outer S Patch Claim Val : Type u) (C : ContextState) where
  window : View Inner Outer
  pred : Inner → Prop
  stepRel : S → S → Prop
  guard : S → Prop
  initState : S
  atlas : HorizonAtlas Patch Claim Val
  quoteLevel : Nat
  targetLevel : Nat
  activeHorizonId : HorizonId
  predId : Nat
  atlasId : AtlasId
  p1FromLedger :
    (∃ j ∈ C.fiberLedger, j.horizon = activeHorizonId ∧ j.predId = predId ∧
      (j.verdict = .dingV ∨ j.verdict = .lueV activeHorizonId)) → P1Coherent window pred
  p1SplitFromLedger :
    (∃ j ∈ C.fiberLedger, ∃ w₁ w₂, j.horizon = activeHorizonId ∧ j.predId = predId ∧
      j.verdict = .queV w₁ w₂) → P1Obstructed window pred
  p3FromAtlas :
    (∃ a ∈ C.atlases, a.id = atlasId ∧ a.gluingStatus = some true) → P3Coherent atlas
  p3ObstructedFromAtlas :
    (∃ a ∈ C.atlases, a.id = atlasId ∧ a.gluingStatus = some false) → P3Obstructed atlas

def ReasonInterp.toReasonSpec {Inner Outer S Patch Claim Val : Type u} {C : ContextState}
    (R : ReasonInterp Inner Outer S Patch Claim Val C) :
    SystemReasonSpec Inner Outer S Patch Claim Val where
  window := R.window
  pred := R.pred
  stepRel := R.stepRel
  guard := R.guard
  initState := R.initState
  atlas := R.atlas
  quoteLevel := R.quoteLevel
  targetLevel := R.targetLevel

/-- Top verdict (`贯 ⊤`): zero open debts, ledger-backed `P1` and `P3`, plus `P2` viability and `P4` strict quote. -/
def ContextVerdictTop {Inner Outer S Patch Claim Val : Type u}
    (C : ContextState) (R : ReasonInterp Inner Outer S Patch Claim Val C) : Prop :=
  C.debts = [] ∧
  (∃ j ∈ C.fiberLedger, j.horizon = R.activeHorizonId ∧ j.predId = R.predId ∧
    (j.verdict = .dingV ∨ j.verdict = .lueV R.activeHorizonId)) ∧
  P2Coherent R.stepRel R.guard R.initState ∧
  (∃ a ∈ C.atlases, a.id = R.atlasId ∧ a.gluingStatus = some true) ∧
  StrictQuote R.quoteLevel R.targetLevel

/-- Bottom verdict (`阻 ⊥`): at least one of `P1` split, `P2` failure, `P3` atlas obstruction, or `P4` collapse. -/
def ContextVerdictBot {Inner Outer S Patch Claim Val : Type u}
    (C : ContextState) (R : ReasonInterp Inner Outer S Patch Claim Val C) : Prop :=
  (∃ j ∈ C.fiberLedger, ∃ w₁ w₂, j.horizon = R.activeHorizonId ∧ j.predId = R.predId ∧
    j.verdict = .queV w₁ w₂) ∨
  P2Obstructed R.stepRel R.guard R.initState ∨
  (∃ a ∈ C.atlases, a.id = R.atlasId ∧ a.gluingStatus = some false) ∨
  P4Obstructed R.quoteLevel R.targetLevel

/-- **Meta-Theorem M3 (`meta3_four_pillar_soundness`, `0` axioms):**
Soundness and mutual exclusion of `ContextVerdictTop` vs `ContextVerdictBot`, directly bridged
to `IsSystemReasonable` / `IsSystemUnreasonable`. -/
theorem meta3_four_pillar_soundness {Inner Outer S Patch Claim Val : Type u}
    (C : ContextState) (R : ReasonInterp Inner Outer S Patch Claim Val C) :
    (ContextVerdictTop C R → IsSystemReasonable R.toReasonSpec) ∧
    (ContextVerdictBot C R → IsSystemUnreasonable R.toReasonSpec) ∧
    ¬ (ContextVerdictTop C R ∧ ContextVerdictBot C R) := by
  have hTop : ContextVerdictTop C R → IsSystemReasonable R.toReasonSpec := by
    intro ⟨_, hP1, hP2, hP3, hP4⟩
    exact ⟨R.p1FromLedger hP1, hP2, R.p3FromAtlas hP3, hP4⟩
  have hBot : ContextVerdictBot C R → IsSystemUnreasonable R.toReasonSpec := by
    intro hB
    rcases hB with h1 | h2 | h3 | h4
    · exact .inl (R.p1SplitFromLedger h1)
    · exact .inr (.inl h2)
    · exact .inr (.inr (.inl (R.p3ObstructedFromAtlas h3)))
    · exact .inr (.inr (.inr h4))
  have hExcl : ¬ (ContextVerdictTop C R ∧ ContextVerdictBot C R) := by
    intro ⟨hT, hB⟩
    exact systemReasonable_not_unreasonable R.toReasonSpec (hTop hT) (hBot hB)
  exact ⟨hTop, hBot, hExcl⟩

-- ============================================================================
-- Section 8: Meta-Theorem M4 (`meta4_evalSeed_firewalls_and_relabel`, `0` axioms)
-- ============================================================================

def FormulaExpr.hasNoQuote : FormulaExpr → Prop
  | .eq _ _ _ => True
  | .scaleLe _ _ => True
  | .not _ => True
  | .and _ _ => True
  | .or _ _ => True
  | .pi _ _ _ => True
  | .sigma _ _ => True
  | .stepRel _ _ _ => True
  | .fix _ _ _ _ => True
  | .quote _ _ _ _ => False

/-- `OnlyPrefixS2 e`: `e` uses empirical prefix/observation strata (no `declareYuan`, no `quote`). -/
def OnlyPrefixS2 : SeedExpr → Prop
  | .declCarrier _ => True
  | .declMorph _ => True
  | .enterHorizon _ _ => True
  | .joinHorizon _ _ => True
  | .assertF φ => φ.hasNoQuote
  | .stepClock _ _ => True
  | .doSurgical _ _ _ => True
  | .bindScale _ _ => True
  | .declareYuan _ _ => False
  | .defineSym _ _ body => OnlyPrefixS2 body
  | .seq e₁ e₂ => OnlyPrefixS2 e₁ ∧ OnlyPrefixS2 e₂

/-- `NoStanceOp e`: `e` contains zero normative `declareYuan` (`愿` / `S3`) atoms. -/
def NoStanceOp : SeedExpr → Prop
  | .declCarrier _ => True
  | .declMorph _ => True
  | .enterHorizon _ _ => True
  | .joinHorizon _ _ => True
  | .assertF _ => True
  | .stepClock _ _ => True
  | .doSurgical _ _ _ => True
  | .bindScale _ _ => True
  | .declareYuan _ _ => False
  | .defineSym _ _ body => NoStanceOp body
  | .seq e₁ e₂ => NoStanceOp e₁ ∧ NoStanceOp e₂

/-- Finite-prefix horizon blocks every sound-and-complete eternal certificate (`验 ⊭`). -/
def PrefixSplitBlocksEternal (_C : ContextState) (_e : SeedExpr) : Prop :=
  ∀ {S : Type} (T : Nat) (Eternal : (Nat → S) → Prop) (q₀ : Fin T → S),
    QueV (prefixView T) Eternal q₀ →
    ∀ cert : (Fin T → S) → Prop,
      ((∀ tr, pullback (prefixView T) cert tr → Eternal tr) → ¬ cert q₀) ∧
      ¬ ((∀ tr, pullback (prefixView T) cert tr → Eternal tr) ∧
         (∀ tr, Eternal tr → pullback (prefixView T) cert tr))

/-- Any normative predicate `Target : Val → Prop` failed at some `v₀` cannot be entailed
by any dynamics-only invariant over `evalSeed e C` (`独 ⊭`). -/
def EvalParamIndepOnVal (e : SeedExpr) (C : ContextState) : Prop :=
  ∀ {Val : Type} (law : ContextState → Val → Prop),
    ParamIndep law →
    ∀ {Target : Val → Prop} {v v₀ : Val},
      law (evalSeed e C) v → ¬ Target v₀ → ¬ (∀ C' v', law C' v' → Target v')

private theorem enterS2Mode_not_li (m : ModeEffect) (hm : ∀ n, m.base ≠ .li n) :
    ∀ n, (enterS2Mode m).base ≠ .li n := by
  intro _
  cases m with
  | mk b _ _ =>
    cases b with
    | li k => exact False.elim (hm k rfl)
    | yan => exact ModeBase.noConfusion
    | yuan => exact ModeBase.noConfusion
    | wen => exact ModeBase.noConfusion

private theorem quoteMode_not_li (v k : Nat) (m : ModeEffect) (hm : ∀ n, m.base ≠ .li n) :
    ∀ n, (quoteMode v k m).base ≠ .li n := by
  intro _
  cases m with
  | mk b _ _ =>
    cases b with
    | li j => exact False.elim (hm j rfl)
    | yan => exact ModeBase.noConfusion
    | yuan => exact ModeBase.noConfusion
    | wen => exact ModeBase.noConfusion

private theorem applyFormulaMode_not_li (m : ModeEffect) (hm : ∀ n, m.base ≠ .li n) :
    ∀ (φ : FormulaExpr) (n : Nat), (applyFormulaMode m φ).base ≠ .li n
  | .eq _ _ _, n => hm n
  | .scaleLe _ _, n => hm n
  | .not φ, n => applyFormulaMode_not_li m hm φ n
  | .and φ ψ, n => applyFormulaMode_not_li _ (applyFormulaMode_not_li m hm φ) ψ n
  | .or φ ψ, n => applyFormulaMode_not_li _ (applyFormulaMode_not_li m hm φ) ψ n
  | .pi _ g b, n => applyFormulaMode_not_li _ (applyFormulaMode_not_li m hm g) b n
  | .sigma _ b, n => applyFormulaMode_not_li m hm b n
  | .stepRel _ _ _, n => hm n
  | .fix _ _ s _, n => applyFormulaMode_not_li m hm s n
  | .quote v k _ inner, n =>
    applyFormulaMode_not_li _ (quoteMode_not_li v k m hm) inner n

private theorem evalSeed_never_yan_to_li (e : SeedExpr) (C : ContextState)
    (hNonLi : ∀ n, C.modeEffect.base ≠ .li n) :
    ∀ n, (evalSeed e C).modeEffect.base ≠ .li n := by
  induction e generalizing C with
  | declCarrier e =>
    intro n
    dsimp only [evalSeed]
    cases hasCarrierId C.carriers e.id <;> exact hNonLi n
  | declMorph m =>
    intro n
    dsimp only [evalSeed]
    cases hasMorphId C.morphisms m.id <;> exact hNonLi n
  | enterHorizon h isShift =>
    intro n
    have hNew : ∀ k, (cond h.isEmpiricalS2 (enterS2Mode C.modeEffect) C.modeEffect).base ≠ .li k := by
      cases h.isEmpiricalS2
      · exact hNonLi
      · exact enterS2Mode_not_li C.modeEffect hNonLi
    cases isShift
    · exact hNew n
    · cases hs : C.horizonStack
      · dsimp only [evalSeed]; rw [hs]; exact hNew n
      · dsimp only [evalSeed]; rw [hs]; exact hNew n
  | joinHorizon h₁ h₂ =>
    intro n
    dsimp only [evalSeed]
    cases lookupHorizon C.horizonStack h₁
    · exact hNonLi n
    · cases lookupHorizon C.horizonStack h₂ <;> exact hNonLi n
  | assertF φ =>
    intro n
    exact applyFormulaMode_not_li C.modeEffect hNonLi φ n
  | stepClock _ _ => exact hNonLi
  | doSurgical _ _ _ => exact hNonLi
  | bindScale _ _ => exact hNonLi
  | declareYuan _ _ => exact fun _ hEq => ModeBase.noConfusion hEq
  | defineSym _ isS2 _ =>
    intro n
    cases isS2
    · exact hNonLi n
    · cases hs : C.horizonStack
      · dsimp only [evalSeed]; rw [hs]; exact hNonLi n
      · dsimp only [evalSeed]; rw [hs]; exact enterS2Mode_not_li C.modeEffect hNonLi n
  | seq e₁ e₂ ih₁ ih₂ =>
    exact ih₂ (evalSeed e₁ C) (ih₁ C hNonLi)

private theorem enterS2Mode_not_yuan (m : ModeEffect) (hm : m.base ≠ .yuan) :
    (enterS2Mode m).base ≠ .yuan := by
  cases m with
  | mk b _ _ =>
    cases b with
    | li _ => exact ModeBase.noConfusion
    | yan => exact ModeBase.noConfusion
    | yuan => exact False.elim (hm rfl)
    | wen => exact ModeBase.noConfusion

private theorem quoteMode_not_yuan (v k : Nat) (m : ModeEffect) (hm : m.base ≠ .yuan) :
    (quoteMode v k m).base ≠ .yuan := by
  cases m with
  | mk b t hSync =>
    cases b with
    | li j =>
      change (cond (Nat.beq j v) (ModeEffect.cleanLi k) ⟨.li j, t, hSync⟩).base ≠ .yuan
      cases Nat.beq j v <;> exact ModeBase.noConfusion
    | yan => exact ModeBase.noConfusion
    | yuan => exact False.elim (hm rfl)
    | wen => exact ModeBase.noConfusion

private theorem applyFormulaMode_not_yuan (m : ModeEffect) (hm : m.base ≠ .yuan) :
    ∀ φ : FormulaExpr, (applyFormulaMode m φ).base ≠ .yuan
  | .eq _ _ _ => hm
  | .scaleLe _ _ => hm
  | .not φ => applyFormulaMode_not_yuan m hm φ
  | .and φ ψ => applyFormulaMode_not_yuan _ (applyFormulaMode_not_yuan m hm φ) ψ
  | .or φ ψ => applyFormulaMode_not_yuan _ (applyFormulaMode_not_yuan m hm φ) ψ
  | .pi _ g b => applyFormulaMode_not_yuan _ (applyFormulaMode_not_yuan m hm g) b
  | .sigma _ b => applyFormulaMode_not_yuan m hm b
  | .stepRel _ _ _ => hm
  | .fix _ _ s _ => applyFormulaMode_not_yuan m hm s
  | .quote v k _ inner =>
    applyFormulaMode_not_yuan _ (quoteMode_not_yuan v k m hm) inner

private theorem evalSeed_noStance_not_yuan (e : SeedExpr) (C : ContextState)
    (hNo : NoStanceOp e) (hNotYuan : C.modeEffect.base ≠ .yuan) :
    (evalSeed e C).modeEffect.base ≠ .yuan := by
  induction e generalizing C with
  | declCarrier e =>
    dsimp only [evalSeed]
    cases hasCarrierId C.carriers e.id <;> exact hNotYuan
  | declMorph m =>
    dsimp only [evalSeed]
    cases hasMorphId C.morphisms m.id <;> exact hNotYuan
  | enterHorizon h isShift =>
    have hNew : (cond h.isEmpiricalS2 (enterS2Mode C.modeEffect) C.modeEffect).base ≠ .yuan := by
      cases h.isEmpiricalS2
      · exact hNotYuan
      · exact enterS2Mode_not_yuan C.modeEffect hNotYuan
    cases isShift
    · exact hNew
    · cases hs : C.horizonStack
      · dsimp only [evalSeed]; rw [hs]; exact hNew
      · dsimp only [evalSeed]; rw [hs]; exact hNew
  | joinHorizon h₁ h₂ =>
    dsimp only [evalSeed]
    cases lookupHorizon C.horizonStack h₁
    · exact hNotYuan
    · cases lookupHorizon C.horizonStack h₂ <;> exact hNotYuan
  | assertF φ => exact applyFormulaMode_not_yuan C.modeEffect hNotYuan φ
  | stepClock _ _ => exact hNotYuan
  | doSurgical _ _ _ => exact hNotYuan
  | bindScale _ _ => exact hNotYuan
  | declareYuan _ _ => exact False.elim hNo
  | defineSym _ isS2 _ =>
    cases isS2
    · exact hNotYuan
    · cases hs : C.horizonStack
      · dsimp only [evalSeed]; rw [hs]; exact hNotYuan
      · dsimp only [evalSeed]; rw [hs]; exact enterS2Mode_not_yuan C.modeEffect hNotYuan
  | seq e₁ e₂ ih₁ ih₂ =>
    exact ih₂ (evalSeed e₁ C) hNo.2 (ih₁ C hNo.1 hNotYuan)

/-! ### Zero-Word-Ban Bijective Relabeling Equivariance (`relabelExpr` / `relabelState`) -/

mutual
def relabelTerm (bij : CarrierBijection Nat Nat) : TermExpr → TermExpr
  | .var i => .var i
  | .morphApp m arg => .morphApp (bij.toFun m) (relabelTerm bij arg)
  | .pair t₁ t₂ => .pair (relabelTerm bij t₁) (relabelTerm bij t₂)
  | .fst t => .fst (relabelTerm bij t)
  | .snd t => .snd (relabelTerm bij t)
  | .scaleTerm op args => .scaleTerm op (relabelTermList bij args)
  | .chanRead ch s => .chanRead (bij.toFun ch) (relabelTerm bij s)
  | .doStepT ch mech s => .doStepT (bij.toFun ch) (relabelTerm bij mech) (relabelTerm bij s)
  | .abs argC body => .abs (bij.toFun argC) (relabelTerm bij body)
  | .app fn arg => .app (relabelTerm bij fn) (relabelTerm bij arg)

def relabelTermList (bij : CarrierBijection Nat Nat) : List TermExpr → List TermExpr
  | [] => []
  | t :: ts => relabelTerm bij t :: relabelTermList bij ts
end

def relabelFormula (bij : CarrierBijection Nat Nat) : FormulaExpr → FormulaExpr
  | .eq c t₁ t₂ => .eq (bij.toFun c) (relabelTerm bij t₁) (relabelTerm bij t₂)
  | .scaleLe t₁ t₂ => .scaleLe (relabelTerm bij t₁) (relabelTerm bij t₂)
  | .not φ => .not (relabelFormula bij φ)
  | .and φ ψ => .and (relabelFormula bij φ) (relabelFormula bij ψ)
  | .or φ ψ => .or (relabelFormula bij φ) (relabelFormula bij ψ)
  | .pi dom g b => .pi (bij.toFun dom) (relabelFormula bij g) (relabelFormula bij b)
  | .sigma dom b => .sigma (bij.toFun dom) (relabelFormula bij b)
  | .stepRel c t₁ t₂ => .stepRel (bij.toFun c) (relabelTerm bij t₁) (relabelTerm bij t₂)
  | .fix pol c s t => .fix pol (bij.toFun c) (relabelFormula bij s) (relabelTerm bij t)
  | .quote v n hLt inner => .quote v n hLt (relabelFormula bij inner)

def relabelCarrierEntry (bij : CarrierBijection Nat Nat) (e : CarrierEntry) : CarrierEntry :=
  { e with id := bij.toFun e.id }

def relabelMorphEntry (bij : CarrierBijection Nat Nat) (m : MorphEntry) : MorphEntry :=
  { m with
    id := bij.toFun m.id
    dom := bij.toFun m.dom
    cod := bij.toFun m.cod
    composedOf := m.composedOf.map (fun (a, b) => (bij.toFun a, bij.toFun b)) }

def relabelHorizonFrame (bij : CarrierBijection Nat Nat) (h : HorizonFrame) : HorizonFrame :=
  { h with
    id := bij.toFun h.id
    inner := bij.toFun h.inner
    outer := bij.toFun h.outer
    projMorph := bij.toFun h.projMorph
    coarsenMorph := h.coarsenMorph.map bij.toFun
    refinesParent := h.refinesParent.map (fun (a, b) => (bij.toFun a, bij.toFun b)) }

def relabelExpr (bij : CarrierBijection Nat Nat) : SeedExpr → SeedExpr
  | .declCarrier e => .declCarrier (relabelCarrierEntry bij e)
  | .declMorph m => .declMorph (relabelMorphEntry bij m)
  | .enterHorizon h isShift => .enterHorizon (relabelHorizonFrame bij h) isShift
  | .joinHorizon h₁ h₂ => .joinHorizon (bij.toFun h₁) (bij.toFun h₂)
  | .assertF φ => .assertF (relabelFormula bij φ)
  | .stepClock c r => .stepClock (bij.toFun c) (relabelFormula bij r)
  | .doSurgical c ch mech => .doSurgical (bij.toFun c) (bij.toFun ch) (relabelTerm bij mech)
  | .bindScale kind c => .bindScale kind (bij.toFun c)
  | .declareYuan offerId φ => .declareYuan offerId (relabelFormula bij φ)
  | .defineSym sym isS2 body => .defineSym (bij.toFun sym) isS2 (relabelExpr bij body)
  | .seq e₁ e₂ => .seq (relabelExpr bij e₁) (relabelExpr bij e₂)

def relabelWenExpr (bij : CarrierBijection Nat Nat) : WenExpr → WenExpr
  | .prim e => .prim (relabelExpr bij e)
  | .ref s => .ref (bij.toFun s)
  | .seq e₁ e₂ => .seq (relabelWenExpr bij e₁) (relabelWenExpr bij e₂)

def relabelDefEntry (bij : CarrierBijection Nat Nat) : DefEntry → DefEntry
  | .structDef s r st b ds =>
    .structDef (bij.toFun s) r st (relabelWenExpr bij b) (ds.map bij.toFun)
  | .calibratedDef s sc g b tag cl =>
    .calibratedDef (bij.toFun s) (bij.toFun sc) g (relabelWenExpr bij b) tag cl

def relabelDefEnv (bij : CarrierBijection Nat Nat) (env : DefEnv) : DefEnv :=
  { entries := env.entries.map (relabelDefEntry bij) }

def relabelFiberVerdict (bij : CarrierBijection Nat Nat) : FiberVerdict → FiberVerdict
  | .emptyV => .emptyV
  | .dingV => .dingV
  | .falseV => .falseV
  | .queV p q => .queV p q
  | .lueV sc => .lueV (bij.toFun sc)
  | .retiredV ft tt rp => .retiredV ft tt (bij.toFun rp)

def relabelJudgment (bij : CarrierBijection Nat Nat) (j : FiberJudgment) : FiberJudgment :=
  { j with
    horizon := bij.toFun j.horizon
    verdict := relabelFiberVerdict bij j.verdict }

def relabelDebt (bij : CarrierBijection Nat Nat) (d : DebtSlot) : DebtSlot :=
  { d with horizon := bij.toFun d.horizon }

def relabelCausalEdge (bij : CarrierBijection Nat Nat) (e : CausalEdge) : CausalEdge :=
  { e with
    carrier := bij.toFun e.carrier
    targetChan := e.targetChan.map bij.toFun }

def relabelRetiredRec (bij : CarrierBijection Nat Nat) (r : RetiredStepRecord) : RetiredStepRecord :=
  { r with
    carrier := bij.toFun r.carrier
    retiredRoot := bij.toFun r.retiredRoot }

def relabelCausalLedger (bij : CarrierBijection Nat Nat) (cl : CausalLedger) : CausalLedger :=
  { cl with
    channels := cl.channels.map (fun (ch, c) => (bij.toFun ch, bij.toFun c))
    causalScope := cl.causalScope.map (fun (a, b) => (bij.toFun a, bij.toFun b))
    history := cl.history.map (relabelCausalEdge bij)
    retiredChain := cl.retiredChain.map (relabelRetiredRec bij) }

def relabelVesselEntry (bij : CarrierBijection Nat Nat) (v : VesselEntry) : VesselEntry :=
  { carrier := bij.toFun v.carrier
    storageMorph := bij.toFun v.storageMorph
    drainMorph := bij.toFun v.drainMorph
    supplyMorph := bij.toFun v.supplyMorph }

def relabelScaleLedger (bij : CarrierBijection Nat Nat) (sl : ScaleLedger) : ScaleLedger :=
  { sl with
    scaleCarrier := bij.toFun sl.scaleCarrier
    vessels := sl.vessels.map (relabelVesselEntry bij) }

def relabelState (bij : CarrierBijection Nat Nat) (C : ContextState) : ContextState :=
  { C with
    carriers := C.carriers.map (relabelCarrierEntry bij)
    morphisms := C.morphisms.map (relabelMorphEntry bij)
    horizonStack := C.horizonStack.map (relabelHorizonFrame bij)
    atlases := C.atlases.map fun a =>
      { a with
        id := bij.toFun a.id
        patchCarrier := bij.toFun a.patchCarrier
        claimCarrier := bij.toFun a.claimCarrier
        valCarrier := bij.toFun a.valCarrier }
    focusStack :=
      { C.focusStack with
        telescope := C.focusStack.telescope.map bij.toFun
        named := C.focusStack.named.map (fun (s, c) => (bij.toFun s, bij.toFun c)) }
    fiberLedger := C.fiberLedger.map (relabelJudgment bij)
    debts := C.debts.map (relabelDebt bij)
    causalLedger := relabelCausalLedger bij C.causalLedger
    scaleLedger := C.scaleLedger.map (relabelScaleLedger bij)
    defEnv := relabelDefEnv bij C.defEnv
    ambiguityBag := C.ambiguityBag.map (fun b => { b with labelSym := bij.toFun b.labelSym }) }

private theorem bij_beq_iff (bij : CarrierBijection Nat Nat) (x y : Nat) :
    Nat.beq (bij.toFun x) (bij.toFun y) = Nat.beq x y := by
  cases h : Nat.beq x y with
  | true =>
    have hEq : x = y := nat_beq_eq h
    rw [hEq, nat_beq_refl]
  | false =>
    apply nat_beq_false_of_ne
    intro hBij
    have hEq : x = y :=
      (bij.leftInv x).symm.trans ((congrArg bij.invFun hBij).trans (bij.leftInv y))
    rw [hEq, nat_beq_refl] at h
    exact Bool.noConfusion h

private theorem relabel_hasCarrierId (bij : CarrierBijection Nat Nat)
    (cs : List CarrierEntry) (cid : CarrierId) :
    hasCarrierId (cs.map (relabelCarrierEntry bij)) (bij.toFun cid) = hasCarrierId cs cid := by
  unfold hasCarrierId
  induction cs with
  | nil => rfl
  | cons x _ ih =>
    dsimp only [List.map, list_any_cons, relabelCarrierEntry]
    rw [bij_beq_iff]
    exact congrArg (fun b => Nat.beq x.id cid || b) ih

private theorem relabel_hasMorphId (bij : CarrierBijection Nat Nat)
    (ms : List MorphEntry) (mid : MorphId) :
    hasMorphId (ms.map (relabelMorphEntry bij)) (bij.toFun mid) = hasMorphId ms mid := by
  unfold hasMorphId
  induction ms with
  | nil => rfl
  | cons x _ ih =>
    dsimp only [List.map, list_any_cons, relabelMorphEntry]
    rw [bij_beq_iff]
    exact congrArg (fun b => Nat.beq x.id mid || b) ih

private theorem relabel_lookupHorizon (bij : CarrierBijection Nat Nat)
    (hs : List HorizonFrame) (hid : HorizonId) :
    lookupHorizon (hs.map (relabelHorizonFrame bij)) (bij.toFun hid) =
      (lookupHorizon hs hid).map (relabelHorizonFrame bij) := by
  unfold lookupHorizon
  induction hs with
  | nil => rfl
  | cons x _ ih =>
    dsimp only [List.map, list_find_cons_0, relabelHorizonFrame]
    rw [bij_beq_iff]
    cases Nat.beq x.id hid
    · exact ih
    · rfl

private theorem relabel_scope_any (bij : CarrierBijection Nat Nat)
    (scope : List (ChannelId × ChannelId)) (ch j : ChannelId) :
    (scope.map (fun q => (bij.toFun q.1, bij.toFun q.2))).any
      (fun q => Nat.beq q.1 (bij.toFun ch) && Nat.beq q.2 (bij.toFun j)) =
    scope.any (fun q => Nat.beq q.1 ch && Nat.beq q.2 j) := by
  induction scope with
  | nil => rfl
  | cons q _ ihs =>
    dsimp only [List.map, list_any_cons]
    rw [bij_beq_iff, bij_beq_iff]
    exact congrArg (fun b => (Nat.beq q.1 ch && Nat.beq q.2 j) || b) ihs

private theorem relabel_checkWriteIsolated (bij : CarrierBijection Nat Nat)
    (scope : List (ChannelId × ChannelId)) (chans : List (ChannelId × CarrierId))
    (ch : ChannelId) :
    checkWriteIsolated (scope.map (fun q => (bij.toFun q.1, bij.toFun q.2)))
      (chans.map (fun p => (bij.toFun p.1, bij.toFun p.2))) (bij.toFun ch) =
    checkWriteIsolated scope chans ch := by
  unfold checkWriteIsolated
  induction chans with
  | nil => rfl
  | cons p _ ih =>
    dsimp only [List.map, list_all_cons]
    rw [bij_beq_iff, relabel_scope_any]
    exact congrArg (fun b =>
      (Nat.beq p.1 ch || scope.any (fun q => Nat.beq q.1 ch && Nat.beq q.2 p.1)) && b) ih

private theorem relabel_applyFormulaMode (bij : CarrierBijection Nat Nat) (m : ModeEffect) :
    ∀ φ : FormulaExpr, applyFormulaMode m (relabelFormula bij φ) = applyFormulaMode m φ
  | .eq _ _ _ => rfl
  | .scaleLe _ _ => rfl
  | .not φ => relabel_applyFormulaMode bij m φ
  | .and φ ψ => by
    dsimp only [relabelFormula, applyFormulaMode]
    rw [relabel_applyFormulaMode bij m φ, relabel_applyFormulaMode bij _ ψ]
  | .or φ ψ => by
    dsimp only [relabelFormula, applyFormulaMode]
    rw [relabel_applyFormulaMode bij m φ, relabel_applyFormulaMode bij _ ψ]
  | .pi _ g b => by
    dsimp only [relabelFormula, applyFormulaMode]
    rw [relabel_applyFormulaMode bij m g, relabel_applyFormulaMode bij _ b]
  | .sigma _ b => relabel_applyFormulaMode bij m b
  | .stepRel _ _ _ => rfl
  | .fix _ _ s _ => relabel_applyFormulaMode bij m s
  | .quote v n _ inner => relabel_applyFormulaMode bij (quoteMode v n m) inner

private theorem relabel_closeHorizonFrames (bij : CarrierBijection Nat Nat)
    (hs : List HorizonFrame) :
    closeHorizonFrames (hs.map (relabelHorizonFrame bij)) =
      (closeHorizonFrames hs).map (relabelHorizonFrame bij) := by
  induction hs with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [closeHorizonFrames, List.map]
    exact congrArg (List.cons _) ih

private theorem relabel_closeShiftedS2 (bij : CarrierBijection Nat Nat) (env : DefEnv)
    (topId : HorizonId) :
    (relabelDefEnv bij env).closeShiftedS2 (bij.toFun topId) =
      relabelDefEnv bij (env.closeShiftedS2 topId) := by
  unfold relabelDefEnv DefEnv.closeShiftedS2
  apply congrArg DefEnv.mk
  induction env.entries with
  | nil => rfl
  | cons d _ ih =>
    dsimp only [List.map]
    cases d with
    | structDef _ _ _ _ _ => exact congrArg (List.cons _) ih
    | calibratedDef _ sc _ _ _ _ =>
      dsimp only [relabelDefEntry]
      rw [bij_beq_iff]
      cases Nat.beq sc topId <;> exact congrArg (List.cons _) ih

private theorem relabel_retireActiveJudgments (bij : CarrierBijection Nat Nat)
    (t0 t1 : StepClock) (c : CarrierId) (js : List FiberJudgment) :
    retireActiveJudgments t0 t1 (bij.toFun c) (js.map (relabelJudgment bij)) =
      (retireActiveJudgments t0 t1 c js).map (relabelJudgment bij) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (match (relabelJudgment bij j).verdict with
      | .emptyV => relabelJudgment bij j
      | .dingV => { relabelJudgment bij j with verdict := .retiredV t0 t1 (bij.toFun c) }
      | .falseV => relabelJudgment bij j
      | .queV _ _ => relabelJudgment bij j
      | .lueV _ => { relabelJudgment bij j with verdict := .retiredV t0 t1 (bij.toFun c) }
      | .retiredV _ _ _ => relabelJudgment bij j) ::
      retireActiveJudgments t0 t1 (bij.toFun c) (js.map (relabelJudgment bij)) =
      relabelJudgment bij (match j.verdict with
      | .emptyV => j
      | .dingV => { j with verdict := .retiredV t0 t1 c }
      | .falseV => j
      | .queV _ _ => j
      | .lueV _ => { j with verdict := .retiredV t0 t1 c }
      | .retiredV _ _ _ => j) ::
      (retireActiveJudgments t0 t1 c js).map (relabelJudgment bij)
    rw [ih]
    cases hv : j.verdict with
    | emptyV => dsimp only [relabelJudgment, relabelFiberVerdict]; rw [hv]
    | dingV => dsimp only [relabelJudgment, relabelFiberVerdict]; rw [hv]
    | falseV => dsimp only [relabelJudgment, relabelFiberVerdict]; rw [hv]
    | queV _ _ => dsimp only [relabelJudgment, relabelFiberVerdict]; rw [hv]
    | lueV _ => dsimp only [relabelJudgment, relabelFiberVerdict]; rw [hv]
    | retiredV _ _ _ => dsimp only [relabelJudgment, relabelFiberVerdict]; rw [hv]

private theorem relabel_nextRank (bij : CarrierBijection Nat Nat) (env : DefEnv) :
    (relabelDefEnv bij env).nextRank = env.nextRank := by
  unfold DefEnv.nextRank relabelDefEnv
  have hGen : ∀ (acc : Nat) (es : List DefEntry),
      (es.map (relabelDefEntry bij)).foldl (fun a d =>
        match d with
        | .structDef _ r _ _ _ => natMax a (r + 1)
        | .calibratedDef _ _ _ _ _ _ => a) acc =
      es.foldl (fun a d =>
        match d with
        | .structDef _ r _ _ _ => natMax a (r + 1)
        | .calibratedDef _ _ _ _ _ _ => a) acc := by
    intro acc es
    induction es generalizing acc with
    | nil => rfl
    | cons d _ ih =>
      cases d with
      | structDef _ r _ _ _ =>
        dsimp only [List.map, List.foldl, relabelDefEntry]
        exact ih (natMax acc (r + 1))
      | calibratedDef _ _ _ _ _ _ =>
        dsimp only [List.map, List.foldl, relabelDefEntry]
        exact ih acc
  exact hGen 0 env.entries

/-- Relabeling commutes strictly with `evalSeed` for every `SeedExpr` and every `CarrierBijection`. -/
theorem evalSeed_relabel_equivariant (bij : CarrierBijection Nat Nat) (e : SeedExpr)
    (C : ContextState) :
    evalSeed (relabelExpr bij e) (relabelState bij C) = relabelState bij (evalSeed e C) := by
  induction e generalizing C with
  | declCarrier e =>
    dsimp only [relabelExpr, evalSeed, relabelState, relabelCarrierEntry]
    rw [relabel_hasCarrierId]
    cases hasCarrierId C.carriers e.id <;> rfl
  | declMorph m =>
    dsimp only [relabelExpr, evalSeed, relabelState, relabelMorphEntry]
    rw [relabel_hasMorphId]
    cases hasMorphId C.morphisms m.id <;> rfl
  | enterHorizon h isShift =>
    dsimp only [relabelExpr]
    cases isShift with
    | false => rfl
    | true =>
      dsimp only [evalSeed, cond]
      cases hs : C.horizonStack with
      | nil =>
        dsimp only [relabelState, relabelHorizonFrame, List.map]
        rw [hs]
        rfl
      | cons _ _ =>
        dsimp only [relabelState]
        rw [hs]
        dsimp only [List.map, relabelHorizonFrame]
        rw [relabel_closeHorizonFrames, relabel_closeShiftedS2, list_length_map_0]
        rfl
  | joinHorizon h₁ h₂ =>
    dsimp only [relabelExpr, evalSeed, relabelState]
    rw [relabel_lookupHorizon, relabel_lookupHorizon]
    cases lookupHorizon C.horizonStack h₁ with
    | none => rfl
    | some _ =>
      cases lookupHorizon C.horizonStack h₂ with
      | none => rfl
      | some _ => rfl
  | assertF φ =>
    dsimp only [relabelExpr, evalSeed, relabelState]
    rw [relabel_applyFormulaMode]
  | stepClock _ _ =>
    dsimp only [relabelExpr, evalSeed, relabelState, relabelCausalLedger, relabelCausalEdge,
      relabelRetiredRec, List.map]
    rw [relabel_retireActiveJudgments]
    rfl
  | doSurgical _ _ _ =>
    dsimp only [relabelExpr, evalSeed, relabelState, relabelCausalLedger, relabelCausalEdge, List.map]
    rw [relabel_checkWriteIsolated]
    rfl
  | bindScale _ _ =>
    rfl
  | declareYuan _ _ =>
    rfl
  | defineSym _ isS2 _ =>
    dsimp only [relabelExpr]
    cases isS2 with
    | false =>
      dsimp only [evalSeed, cond, relabelState]
      rw [relabel_nextRank]
      rfl
    | true =>
      dsimp only [evalSeed, cond]
      cases hs : C.horizonStack with
      | nil =>
        dsimp only [relabelState]
        rw [hs]
        rfl
      | cons _ _ =>
        dsimp only [relabelState, relabelHorizonFrame, List.map]
        rw [hs]
        rfl
  | seq e₁ e₂ ih₁ ih₂ =>
    dsimp only [relabelExpr, evalSeed]
    rw [ih₁ C, ih₂ (evalSeed e₁ C)]

/-- **Meta-Theorem M4 (`meta4_evalSeed_firewalls_and_relabel`, `0` axioms):**
1. **`验 ⊭`:** Empirical `.yan` mode never self-promotes to `.li n` under `evalSeed`, and finite
   prefix splits block every eternal certificate (`wall1_prefix_split_refutes_eternal_cert`);
2. **`独 ⊭`:** Any `NoStanceOp` expression starting outside `.yuan` never enters `.yuan`, and
   satisfies `ParamIndep` on `Val` (`ParamIndep.cannot_entail`);
3. **Zero-Word-Ban Equivariance:** Any surface label bijection `bij` commutes strictly with
   `evalSeed` (`evalSeed (relabelExpr bij e) (relabelState bij C) = relabelState bij (evalSeed e C)`). -/
theorem meta4_evalSeed_firewalls_and_relabel (e : SeedExpr) (C : ContextState)
    (_hWF : ContextStateWF C) :
    (OnlyPrefixS2 e → C.modeEffect.base = .yan →
      (∀ n, (evalSeed e C).modeEffect.base ≠ .li n) ∧ PrefixSplitBlocksEternal C e) ∧
    (NoStanceOp e → C.modeEffect.base ≠ .yuan →
      (evalSeed e C).modeEffect.base ≠ .yuan ∧ EvalParamIndepOnVal e C) ∧
    (∀ bij : CarrierBijection Nat Nat,
      evalSeed (relabelExpr bij e) (relabelState bij C) = relabelState bij (evalSeed e C)) := by
  refine ⟨?_, ?_, fun bij => evalSeed_relabel_equivariant bij e C⟩
  · intro _ hYan
    refine ⟨evalSeed_never_yan_to_li e C
        (fun _ hEq => by rw [hYan] at hEq; exact ModeBase.noConfusion hEq),
      fun T _ _ hQ cert => wall1_prefix_split_refutes_eternal_cert T hQ cert⟩
  · intro hNo hNotYuan
    refine ⟨evalSeed_noStance_not_yuan e C hNo hNotYuan,
      fun {_} _ hInd {_ _ _} hHolds hFails => ParamIndep.cannot_entail hInd hHolds hFails⟩

-- ============================================================================
-- Section 9: Meta-Theorem M5 (`meta5_bootstrapping_conservativity`, `0` axioms)
-- ============================================================================

/-- Result of acyclic `S1` unfolding (`unfoldS1`). -/
inductive UnfoldResult where
  | ok (expr : SeedExpr)
  | s2Guarded (sym : SymId) (scope : HorizonId)
  | unbound (sym : SymId)
  | cycleError (sym : SymId)

private def unfoldS1Level (stepRef : DefEnv → SymId → UnfoldResult)
    (env : DefEnv) (e : WenExpr) : UnfoldResult :=
  match e with
  | .prim s => .ok s
  | .ref sym => stepRef env sym
  | .seq e₁ e₂ =>
    match unfoldS1Level stepRef env e₁ with
    | .ok s₁ =>
      match unfoldS1Level stepRef env e₂ with
      | .ok s₂ => .ok (.seq s₁ s₂)
      | .s2Guarded s sc => .s2Guarded s sc
      | .unbound s => .unbound s
      | .cycleError s => .cycleError s
    | .s2Guarded s sc => .s2Guarded s sc
    | .unbound s => .unbound s
    | .cycleError s => .cycleError s

private def unfoldRef0 (env : DefEnv) (sym : SymId) : UnfoldResult :=
  match lookupDef env sym with
  | none => .unbound sym
  | some d =>
    match d with
    | .calibratedDef s scope _ _ _ _ => .s2Guarded s scope
    | .structDef s _ _ _ _ => .cycleError s

private def unfoldRefSucc (rec : DefEnv → WenExpr → UnfoldResult)
    (env : DefEnv) (sym : SymId) : UnfoldResult :=
  match lookupDef env sym with
  | none => .unbound sym
  | some d =>
    match d with
    | .calibratedDef s scope _ _ _ _ => .s2Guarded s scope
    | .structDef s _ _ body _ =>
      match natBlt (exprMaxRank env body) (exprMaxRank env (.ref sym)) with
      | true => rec env body
      | false => .cycleError s

private def unfoldS1Aux : Nat → DefEnv → WenExpr → UnfoldResult
  | 0 => unfoldS1Level unfoldRef0
  | r + 1 => unfoldS1Level (unfoldRefSucc (unfoldS1Aux r))

/-- Bounded-rank executable `S1` unfolder (`0` axioms). -/
def unfoldS1 (env : DefEnv) (e : WenExpr) : UnfoldResult :=
  unfoldS1Aux (exprMaxRank env e) env e

/-- Result of well-founded `WenExpr` evaluation (`evalWen`). -/
inductive WenEvalResult where
  | ok (state : ContextState)
  | s2Guarded (sym : SymId) (scope : HorizonId)
  | unbound (sym : SymId)
  | cycleError (sym : SymId)

private def evalWenLevel (stepRef : DefEnv → SymId → ContextState → WenEvalResult)
    (env : DefEnv) (e : WenExpr) (C : ContextState) : WenEvalResult :=
  match e with
  | .prim s => .ok (evalSeed s C)
  | .ref sym => stepRef env sym C
  | .seq e₁ e₂ =>
    match evalWenLevel stepRef env e₁ C with
    | .ok C₁ => evalWenLevel stepRef env e₂ C₁
    | .s2Guarded s sc => .s2Guarded s sc
    | .unbound s => .unbound s
    | .cycleError s => .cycleError s

private def evalRef0 (env : DefEnv) (sym : SymId) (_C : ContextState) : WenEvalResult :=
  match lookupDef env sym with
  | none => .unbound sym
  | some d =>
    match d with
    | .calibratedDef s scope _ _ _ _ => .s2Guarded s scope
    | .structDef s _ _ _ _ => .cycleError s

private def evalRefSucc (rec : DefEnv → WenExpr → ContextState → WenEvalResult)
    (env : DefEnv) (sym : SymId) (C : ContextState) : WenEvalResult :=
  match lookupDef env sym with
  | none => .unbound sym
  | some d =>
    match d with
    | .calibratedDef s scope _ _ _ _ => .s2Guarded s scope
    | .structDef s _ _ body _ =>
      match natBlt (exprMaxRank env body) (exprMaxRank env (.ref sym)) with
      | true => rec env body C
      | false => .cycleError s

private def evalWenAux : Nat → DefEnv → WenExpr → ContextState → WenEvalResult
  | 0 => evalWenLevel evalRef0
  | r + 1 => evalWenLevel (evalRefSucc (evalWenAux r))

/-- Bounded-rank executable evaluator for surface `WenExpr` against `DefEnv` (`0` axioms). -/
def evalWen (env : DefEnv) (e : WenExpr) (C : ContextState) : WenEvalResult :=
  evalWenAux (exprMaxRank env e) env e C

private def isCleanS1ExprLevel (stepRef : DefEnv → SymId → Prop)
    (env : DefEnv) (e : WenExpr) : Prop :=
  match e with
  | .prim s => s.isCleanS1
  | .ref sym => stepRef env sym
  | .seq e₁ e₂ => isCleanS1ExprLevel stepRef env e₁ ∧ isCleanS1ExprLevel stepRef env e₂

private def cleanRef0 (_env : DefEnv) (_sym : SymId) : Prop := False

private def cleanRefSucc (rec : DefEnv → WenExpr → Prop)
    (env : DefEnv) (sym : SymId) : Prop :=
  match lookupDef env sym with
  | none => False
  | some d =>
    match d with
    | .calibratedDef _ _ _ _ _ _ => False
    | .structDef _ _ _ body _ =>
      match natBlt (exprMaxRank env body) (exprMaxRank env (.ref sym)) with
      | true => rec env body
      | false => False

private def isCleanS1ExprAux : Nat → DefEnv → WenExpr → Prop
  | 0 => isCleanS1ExprLevel cleanRef0
  | r + 1 => isCleanS1ExprLevel (cleanRefSucc (isCleanS1ExprAux r))

/-- Clean `S1` surface expression: every reachable reference in `env` resolves to an `S1` `structDef`. -/
def IsCleanS1Expr (env : DefEnv) (e : WenExpr) : Prop :=
  isCleanS1ExprAux (exprMaxRank env e) env e

private def dependsOnCalibratedS2Level
    (stepU : DefEnv → SymId → UnfoldResult)
    (stepC : DefEnv → SymId → Prop)
    (stepS2 : DefEnv → SymId → Prop)
    (env : DefEnv) (e : WenExpr) : Prop :=
  match e with
  | .prim _ => False
  | .ref sym => stepS2 env sym
  | .seq e₁ e₂ =>
    (dependsOnCalibratedS2Level stepU stepC stepS2 env e₁ ∧
      (∃ s, unfoldS1Level stepU env e₂ = .ok s ∨
        ∃ sym sc, unfoldS1Level stepU env e₂ = .s2Guarded sym sc)) ∨
    (isCleanS1ExprLevel stepC env e₁ ∧ dependsOnCalibratedS2Level stepU stepC stepS2 env e₂)

private def s2Ref0 (env : DefEnv) (sym : SymId) : Prop :=
  match lookupDef env sym with
  | none => False
  | some d =>
    match d with
    | .calibratedDef _ _ _ _ _ _ => True
    | .structDef _ _ _ _ _ => False

private def s2RefSucc (rec : DefEnv → WenExpr → Prop)
    (env : DefEnv) (sym : SymId) : Prop :=
  match lookupDef env sym with
  | none => False
  | some d =>
    match d with
    | .calibratedDef _ _ _ _ _ _ => True
    | .structDef _ _ _ body _ =>
      match natBlt (exprMaxRank env body) (exprMaxRank env (.ref sym)) with
      | true => rec env body
      | false => False

private def dependsOnCalibratedS2Aux : Nat → DefEnv → WenExpr → Prop
  | 0 => dependsOnCalibratedS2Level unfoldRef0 cleanRef0 s2Ref0
  | r + 1 => dependsOnCalibratedS2Level (unfoldRefSucc (unfoldS1Aux r))
      (cleanRefSucc (isCleanS1ExprAux r)) (s2RefSucc (dependsOnCalibratedS2Aux r))

/-- Expression directly or transitively depends on an empirical `S2 calibratedDef` guard (`0` axioms). -/
def DependsOnCalibratedS2 (env : DefEnv) (e : WenExpr) : Prop :=
  dependsOnCalibratedS2Aux (exprMaxRank env e) env e

private theorem exprMaxRank_lt_of_bound (env : DefEnv) (r : Nat) (e : WenExpr)
    (hRefs : ∀ d ∈ wenExprRefs e, ∃ r' st' b' ds',
      lookupDef env d = some (.structDef d r' st' b' ds') ∧ r' < r) :
    exprMaxRank env e < r + 1 := by
  induction e with
  | prim _ => exact Nat.zero_lt_succ r
  | ref sym =>
    obtain ⟨_, _, _, _, hFind, hLt⟩ := hRefs sym (List.Mem.head _)
    dsimp only [exprMaxRank]
    rw [hFind]
    exact Nat.succ_lt_succ hLt
  | seq _ _ ih₁ ih₂ =>
    have h1 := ih₁ (fun d hd => hRefs d (mem_append_left_0 hd))
    have h2 := ih₂ (fun d hd => hRefs d (mem_append_right_0 hd))
    exact natMax_lt h1 h2

/-- `DefEnvWF env` ensures every `structDef` lookup satisfies strict rank descent. -/
theorem defEnvWF_rank_decreases (env : DefEnv) (hWF : DefEnvWF env)
    {sym r st : Nat} {body : WenExpr} {deps : List SymId}
    (hFind : lookupDef env sym = some (.structDef sym r st body deps)) :
    exprMaxRank env body < exprMaxRank env (.ref sym) ∧
    natBlt (exprMaxRank env body) (exprMaxRank env (.ref sym)) = true := by
  have hBound := (hWF.2 sym r st body deps hFind).2
  have hLt := exprMaxRank_lt_of_bound env r body hBound
  have hGoal : exprMaxRank env body < exprMaxRank env (.ref sym) := by
    dsimp only [exprMaxRank]
    rw [hFind]
    exact hLt
  exact ⟨hGoal, natBlt_eq_true_of_lt hGoal⟩

private theorem cleanS1Level_unfold_eval
    (stepU : DefEnv → SymId → UnfoldResult)
    (stepE : DefEnv → SymId → ContextState → WenEvalResult)
    (stepC : DefEnv → SymId → Prop)
    (hRef : ∀ env sym C, stepC env sym →
      ∃ s : SeedExpr, stepU env sym = .ok s ∧ stepE env sym C = .ok (evalSeed s C))
    (env : DefEnv) (e : WenExpr) (C : ContextState)
    (hClean : isCleanS1ExprLevel stepC env e) :
    ∃ s : SeedExpr,
      unfoldS1Level stepU env e = .ok s ∧
      evalWenLevel stepE env e C = .ok (evalSeed s C) := by
  induction e generalizing C with
  | prim s => exact ⟨s, rfl, rfl⟩
  | ref sym => exact hRef env sym C hClean
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hU₁, hE₁⟩ := ih₁ C hClean.1
    obtain ⟨s₂, hU₂, hE₂⟩ := ih₂ (evalSeed s₁ C) hClean.2
    refine ⟨.seq s₁ s₂, ?_, ?_⟩
    · dsimp only [unfoldS1Level]; rw [hU₁, hU₂]
    · dsimp only [evalWenLevel]; rw [hE₁]; exact hE₂

private theorem cleanS1Expr_unfold_and_eval_r :
    ∀ (r : Nat) (env : DefEnv) (e : WenExpr) (C : ContextState),
      isCleanS1ExprAux r env e →
      ∃ s : SeedExpr, unfoldS1Aux r env e = .ok s ∧ evalWenAux r env e C = .ok (evalSeed s C)
  | 0, env, e, C, hClean =>
    cleanS1Level_unfold_eval unfoldRef0 evalRef0 cleanRef0
      (fun _ _ _ h => False.elim h) env e C hClean
  | r + 1, env, e, C, hClean =>
    cleanS1Level_unfold_eval (unfoldRefSucc (unfoldS1Aux r))
      (evalRefSucc (evalWenAux r)) (cleanRefSucc (isCleanS1ExprAux r))
      (fun env' sym' C' hRef => by
        dsimp only [cleanRefSucc] at hRef
        cases hLk : lookupDef env' sym' with
        | none => rw [hLk] at hRef; exact False.elim hRef
        | some d =>
          rw [hLk] at hRef; dsimp only at hRef
          cases d with
          | calibratedDef _ _ _ _ _ _ => exact False.elim hRef
          | structDef _ _ _ body _ =>
            dsimp only at hRef
            cases hDec : natBlt (exprMaxRank env' body) (exprMaxRank env' (.ref sym')) with
            | false => rw [hDec] at hRef; exact False.elim hRef
            | true =>
              rw [hDec] at hRef; dsimp only at hRef
              obtain ⟨sOut, hU, hE⟩ := cleanS1Expr_unfold_and_eval_r r env' body C' hRef
              refine ⟨sOut, ?_, ?_⟩
              · dsimp only [unfoldRefSucc]; rw [hLk]; dsimp only; rw [hDec]; exact hU
              · dsimp only [evalRefSucc]; rw [hLk]; dsimp only; rw [hDec]; exact hE)
      env e C hClean

private theorem cleanS1Expr_unfold_and_eval (env : DefEnv) (e : WenExpr) (C : ContextState)
    (hClean : IsCleanS1Expr env e) :
    ∃ s : SeedExpr, unfoldS1 env e = .ok s ∧ evalWen env e C = .ok (evalSeed s C) :=
  cleanS1Expr_unfold_and_eval_r (exprMaxRank env e) env e C hClean

private def defaultContextState : ContextState :=
  { carriers := [], morphisms := [], horizonStack := [], atlases := [],
    focusStack := { telescope := [], named := [], assumeDepth := 0 },
    fiberLedger := [], debts := [],
    causalLedger := { clock := 0, channels := [], causalScope := [], history := [], retiredChain := [] },
    scaleLedger := none, modeEffect := .cleanLi 0, readingLogWen := [],
    defEnv := { entries := [] }, forkStack := [], ambiguityBag := [] }

private theorem dependsS2Level_unfold
    (stepU : DefEnv → SymId → UnfoldResult)
    (stepE : DefEnv → SymId → ContextState → WenEvalResult)
    (stepC : DefEnv → SymId → Prop)
    (stepS2 : DefEnv → SymId → Prop)
    (hRefC : ∀ env sym C, stepC env sym →
      ∃ s : SeedExpr, stepU env sym = .ok s ∧ stepE env sym C = .ok (evalSeed s C))
    (hRefS2 : ∀ env sym, stepS2 env sym →
      ∃ sym' scope', stepU env sym = .s2Guarded sym' scope')
    (env : DefEnv) (e : WenExpr)
    (hS2 : dependsOnCalibratedS2Level stepU stepC stepS2 env e) :
    ∃ sym scope, unfoldS1Level stepU env e = .s2Guarded sym scope := by
  induction e with
  | prim _ => exact False.elim hS2
  | ref sym => exact hRefS2 env sym hS2
  | seq e₁ _ ih₁ ih₂ =>
    cases hS2 with
    | inl hL =>
      obtain ⟨sym, sc, hU₁⟩ := ih₁ hL.1
      refine ⟨sym, sc, ?_⟩
      dsimp only [unfoldS1Level]; rw [hU₁]
    | inr hR =>
      obtain ⟨_, hU₁, _⟩ :=
        cleanS1Level_unfold_eval stepU stepE stepC hRefC env e₁ defaultContextState hR.1
      obtain ⟨sym₂, sc₂, hU₂⟩ := ih₂ hR.2
      refine ⟨sym₂, sc₂, ?_⟩
      dsimp only [unfoldS1Level]; rw [hU₁, hU₂]

private theorem calibratedS2_unfold_guarded_r :
    ∀ (r : Nat) (env : DefEnv) (e : WenExpr),
      dependsOnCalibratedS2Aux r env e →
      ∃ sym scope, unfoldS1Aux r env e = .s2Guarded sym scope
  | 0, env, e, hS2 =>
    dependsS2Level_unfold unfoldRef0 evalRef0 cleanRef0 s2Ref0
      (fun _ _ _ h => False.elim h)
      (fun env' sym' hRef => by
        dsimp only [s2Ref0] at hRef
        cases hLk : lookupDef env' sym' with
        | none => rw [hLk] at hRef; exact False.elim hRef
        | some d =>
          rw [hLk] at hRef; dsimp only at hRef
          cases d with
          | calibratedDef s sc _ _ _ _ =>
            refine ⟨s, sc, ?_⟩
            dsimp only [unfoldRef0]; rw [hLk]
          | structDef _ _ _ _ _ => exact False.elim hRef)
      env e hS2
  | r + 1, env, e, hS2 =>
    dependsS2Level_unfold (unfoldRefSucc (unfoldS1Aux r))
      (evalRefSucc (evalWenAux r)) (cleanRefSucc (isCleanS1ExprAux r))
      (s2RefSucc (dependsOnCalibratedS2Aux r))
      (fun env' sym' C' hRef => by
        dsimp only [cleanRefSucc] at hRef
        cases hLk : lookupDef env' sym' with
        | none => rw [hLk] at hRef; exact False.elim hRef
        | some d =>
          rw [hLk] at hRef; dsimp only at hRef
          cases d with
          | calibratedDef _ _ _ _ _ _ => exact False.elim hRef
          | structDef _ _ _ body _ =>
            dsimp only at hRef
            cases hDec : natBlt (exprMaxRank env' body) (exprMaxRank env' (.ref sym')) with
            | false => rw [hDec] at hRef; exact False.elim hRef
            | true =>
              rw [hDec] at hRef; dsimp only at hRef
              obtain ⟨sOut, hU, hE⟩ := cleanS1Expr_unfold_and_eval_r r env' body C' hRef
              refine ⟨sOut, ?_, ?_⟩
              · dsimp only [unfoldRefSucc]; rw [hLk]; dsimp only; rw [hDec]; exact hU
              · dsimp only [evalRefSucc]; rw [hLk]; dsimp only; rw [hDec]; exact hE)
      (fun env' sym' hRef => by
        dsimp only [s2RefSucc] at hRef
        cases hLk : lookupDef env' sym' with
        | none => rw [hLk] at hRef; exact False.elim hRef
        | some d =>
          rw [hLk] at hRef; dsimp only at hRef
          cases d with
          | calibratedDef s sc _ _ _ _ =>
            refine ⟨s, sc, ?_⟩
            dsimp only [unfoldRefSucc]; rw [hLk]
          | structDef _ _ _ body _ =>
            dsimp only at hRef
            cases hDec : natBlt (exprMaxRank env' body) (exprMaxRank env' (.ref sym')) with
            | false => rw [hDec] at hRef; exact False.elim hRef
            | true =>
              rw [hDec] at hRef; dsimp only at hRef
              obtain ⟨sOut, scOut, hUnf⟩ := calibratedS2_unfold_guarded_r r env' body hRef
              refine ⟨sOut, scOut, ?_⟩
              dsimp only [unfoldRefSucc]; rw [hLk]; dsimp only; rw [hDec]; exact hUnf)
      env e hS2

private theorem calibratedS2_unfold_guarded (env : DefEnv) (e : WenExpr)
    (hS2 : DependsOnCalibratedS2 env e) :
    ∃ sym scope, unfoldS1 env e = .s2Guarded sym scope :=
  calibratedS2_unfold_guarded_r (exprMaxRank env e) env e hS2

/-- **Meta-Theorem M5 (`meta5_bootstrapping_conservativity`, `0` axioms):**
1. Clean `S1` expressions unfold via bounded-rank structural recursion to a pure `SeedExpr` `s`
   with identical semantics (`evalWen env e C = .ok (evalSeed s C)`);
2. Any expression depending on an `S2 calibratedDef` yields `.s2Guarded sym scope` and never
   leaks into clean `S1`;
3. `Seal (Embed_n n t) = t`. -/
theorem meta5_bootstrapping_conservativity (env : DefEnv) (_hWF : DefEnvWF env)
    (e : WenExpr) (C : ContextState) :
    (IsCleanS1Expr env e →
      ∃ s : SeedExpr, unfoldS1 env e = .ok s ∧ evalWen env e C = .ok (evalSeed s C)) ∧
    (DependsOnCalibratedS2 env e →
      ∃ sym scope, unfoldS1 env e = .s2Guarded sym scope) ∧
    (∀ (n : Nat) (t : CleanS1Term), Seal (Embed_n n t) = t) :=
  ⟨cleanS1Expr_unfold_and_eval env e C,
   calibratedS2_unfold_guarded env e,
   fun n t => seal_embed_id n t⟩

-- ============================================================================
-- Section 10: `CursorLin` (`临₁` / `临₂`) — Bounded Focus, `ScopedAssume`, `ScopedLens`, & `PureQuery`
-- ============================================================================

/-- Result of `CursorLin` (`临₁` bounded ambiguity monad with absorbing `ambiguityOverflow`). -/
inductive CursorResult (α : Type u) where
  | ok (val : α) (state : ContextState)
  | ambiguityOverflow (estimatedBranches : Nat) (state : ContextState)

/-- Bounded focus/ambiguity monad (`临₁`, max branch width `4`). -/
def CursorLin (α : Type u) : Type u :=
  ContextState → CursorResult α

def CursorLin.pure {α : Type u} (a : α) : CursorLin α :=
  fun C =>
    cond (Nat.ble C.ambiguityBag.length 4)
      (.ok a C)
      (.ambiguityOverflow C.ambiguityBag.length C)

def CursorLin.bind {α : Type u} {β : Type v} (m : CursorLin α) (f : α → CursorLin β) :
    CursorLin β :=
  fun C =>
    cond (Nat.ble C.ambiguityBag.length 4)
      (match m C with
       | .ok a C' =>
         cond (Nat.ble C'.ambiguityBag.length 4)
           (f a C')
           (.ambiguityOverflow C'.ambiguityBag.length C')
       | .ambiguityOverflow k C' => .ambiguityOverflow k C')
      (.ambiguityOverflow C.ambiguityBag.length C)

/-- Cursor command language (`临₁` / `临₂` / `以` / `移境` / `退` / `乎`). -/
inductive CursorCmd where
  | liftSeed (e : SeedExpr)
  | pushAmbiguity (branches : List AmbiguityBranch)
  | scopedAssume (assump : FormulaExpr) (body : CursorCmd)
  | scopedLens (frame : HorizonFrame) (body : CursorCmd)
  | persistentShift (frame : HorizonFrame)
  | causalStep (c : CarrierId) (rel : FormulaExpr)
  | pureQuery (q : FormulaExpr)
  | seq (c₁ c₂ : CursorCmd)

/-- Read-only formula check (`乎`): inspects `C` without mutating any register. -/
def evalPureQuery (C : ContextState) : FormulaExpr → Bool
  | .eq _ _ _ => !C.carriers.isEmpty
  | .scaleLe _ _ => C.scaleLedger.isSome
  | .not φ => !evalPureQuery C φ
  | .and φ ψ => evalPureQuery C φ && evalPureQuery C ψ
  | .or φ ψ => evalPureQuery C φ || evalPureQuery C ψ
  | .pi _ _ b => evalPureQuery C b
  | .sigma _ b => evalPureQuery C b
  | .stepRel _ _ _ => natBlt 0 C.causalLedger.clock
  | .fix _ _ s _ => evalPureQuery C s
  | .quote _ _ _ inner => evalPureQuery C inner

/-- Execute a `CursorCmd` inside `CursorLin Bool`. -/
def evalCursor : CursorCmd → ContextState → CursorResult Bool
  | .liftSeed e, C =>
    cond (Nat.ble C.ambiguityBag.length 4)
      (.ok true (evalSeed e C))
      (.ambiguityOverflow C.ambiguityBag.length C)
  | .pushAmbiguity bs, C =>
    let bag' := C.ambiguityBag ++ bs
    cond (Nat.ble bag'.length 4)
      (.ok true { C with ambiguityBag := bag' })
      (.ambiguityOverflow bag'.length { C with ambiguityBag := bag' })
  | .scopedAssume _ body, C =>
    cond (Nat.ble C.ambiguityBag.length 4)
      (let C_assumed : ContextState :=
         { C with focusStack := { C.focusStack with assumeDepth := C.focusStack.assumeDepth + 1 } }
       match evalCursor body C_assumed with
       | .ok b C' =>
         cond (Nat.ble C'.ambiguityBag.length 4)
           (.ok b { C' with
             horizonStack := C.horizonStack
             focusStack := C.focusStack
             fiberLedger := C.fiberLedger
             modeEffect := C.modeEffect
             defEnv := C.defEnv })
           (.ambiguityOverflow C'.ambiguityBag.length C')
       | .ambiguityOverflow k C' => .ambiguityOverflow k C')
      (.ambiguityOverflow C.ambiguityBag.length C)
  | .scopedLens frame body, C =>
    cond (Nat.ble C.ambiguityBag.length 4)
      (let C_lens : ContextState := { C with horizonStack := frame :: C.horizonStack }
       match evalCursor body C_lens with
       | .ok b C' =>
         cond (Nat.ble C'.ambiguityBag.length 4)
           (.ok b { C' with horizonStack := C.horizonStack })
           (.ambiguityOverflow C'.ambiguityBag.length C')
       | .ambiguityOverflow k C' => .ambiguityOverflow k C')
      (.ambiguityOverflow C.ambiguityBag.length C)
  | .persistentShift frame, C =>
    cond (Nat.ble C.ambiguityBag.length 4)
      (.ok true (evalSeed (.enterHorizon frame true) C))
      (.ambiguityOverflow C.ambiguityBag.length C)
  | .causalStep c rel, C =>
    cond (Nat.ble C.ambiguityBag.length 4)
      (.ok true (evalSeed (.stepClock c rel) C))
      (.ambiguityOverflow C.ambiguityBag.length C)
  | .pureQuery q, C =>
    cond (Nat.ble C.ambiguityBag.length 4)
      (.ok (evalPureQuery C q) C)
      (.ambiguityOverflow C.ambiguityBag.length C)
  | .seq c₁ c₂, C =>
    CursorLin.bind (fun S => evalCursor c₁ S) (fun _ S => evalCursor c₂ S) C

/-- **`cursor_scoped_assume_hygiene` (`0` axioms):**
Whenever `evalCursor (.scopedAssume assump body) C` succeeds with `.ok b C_out`, zero taint,
horizon, focus assumption, fiber judgment, or definition from `body` leaks out into
`modeEffect`, `defEnv`, `horizonStack`, `focusStack`, or `fiberLedger`. -/
theorem cursor_scoped_assume_hygiene (assump : FormulaExpr) (body : CursorCmd) (C : ContextState)
    {b : Bool} {C_out : ContextState}
    (hOk : evalCursor (.scopedAssume assump body) C = .ok b C_out) :
    C_out.modeEffect = C.modeEffect ∧
    C_out.defEnv = C.defEnv ∧
    C_out.horizonStack = C.horizonStack ∧
    C_out.focusStack = C.focusStack ∧
    C_out.fiberLedger = C.fiberLedger := by
  dsimp only [evalCursor] at hOk
  cases hle : Nat.ble C.ambiguityBag.length 4 with
  | false =>
    rw [hle] at hOk
    cases hOk
  | true =>
    rw [hle] at hOk
    dsimp only [cond] at hOk
    cases hBody : evalCursor body
        { C with focusStack := { C.focusStack with assumeDepth := C.focusStack.assumeDepth + 1 } } with
    | ambiguityOverflow _ _ =>
      rw [hBody] at hOk
      cases hOk
    | ok b' C' =>
      rw [hBody] at hOk
      dsimp only at hOk
      cases hle' : Nat.ble C'.ambiguityBag.length 4 with
      | false =>
        rw [hle'] at hOk
        cases hOk
      | true =>
        rw [hle'] at hOk
        cases hOk
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **`cursor_overflow_absorbing` (`0` axioms):**
1. Once `4 < C.ambiguityBag.length`, `CursorLin.bind m f C` immediately returns
   `.ambiguityOverflow` without executing `f`;
2. Whenever `m C = .ambiguityOverflow k C'`, `CursorLin.bind m f C` is `.ambiguityOverflow`
   (strictly absorbing across sequential composition). -/
theorem cursor_overflow_absorbing {α : Type u} {β : Type v}
    (m : CursorLin α) (f : α → CursorLin β) (C : ContextState) :
    (4 < C.ambiguityBag.length →
      CursorLin.bind m f C = .ambiguityOverflow C.ambiguityBag.length C) ∧
    (∀ k C', m C = .ambiguityOverflow k C' →
      ∃ k' C'', CursorLin.bind m f C = .ambiguityOverflow k' C'') := by
  constructor
  · intro hGt
    unfold CursorLin.bind
    rw [natBle_eq_false_of_gt hGt]
    rfl
  · intro k C' hm
    unfold CursorLin.bind
    cases Nat.ble C.ambiguityBag.length 4 with
    | false => exact ⟨C.ambiguityBag.length, C, rfl⟩
    | true =>
      dsimp only [cond]
      rw [hm]
      exact ⟨k, C', rfl⟩

end SeedMachineSoundness
