import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import DaoliUCIC.TaintLattice

set_option genInjectivity false

/-!
# WenLi.Laws — Four Intrinsic Laws of Text and Coherence (`境 · 衡 · 迭 · 格`) (`0` axioms, `Init`-only)

Constructs the purified `WenLi` foundation strictly from the Four Intrinsic Laws:
1. **`境` (Horizon / Projection, Pullback, Proof-Relevant StrictDescent & Gluing):**
   `View (Inner) (Outer)` (`里 → 表`), `ViewAgree`, `pullback` (`Sort 0`), `pullbackTy` (`Type w`),
   `StrictDescent` + `descentTransport` (zero-axiom, zero-`funext` via `Eq.rec`), `RefinesView`,
   `joinView`, and `GluedView` (`合`, P3).
2. **`衡` (Adjoint Clamp `Σ_v ⊣ v* ⊣ Π_v`, 3-Layer Epistemic Status, L2b `StepRetired + Footprint`,
   Contravariant-Sound `DebtTel` + `ProbeSubst`, and Walls 1–2 as `View` Splits):**
   - L1 `EpistemicStatus {ding, lue, que}` (`定 | 略 | 缺`, bijective with `WFB1.TriState`);
   - L2a static fiber adjudication: `DingV` (`定`), `LueV` (`略(境)`), `QueV` (`缺/盲`),
     `EmptyV` (over-constrained `⊥`), `FalseV` (refuted `⊥`);
   - L2b dynamic ledger `退`: `StepRetired` + `Footprint` cascade retirement without `⊥`;
   - Contravariant-sound `DebtTel` + `ProbeSubst` (`debt_probe_sound_under_neg`);
   - Wall 1 (`验 ⊭`) on `prefixView` and Wall 2 (`独 ⊭`) on `forgetValView`.
3. **`迭` (Dual Fixed Points `Lfp` / `StepReach`, `GfpViable`, and `step_overwrite_consistent`):**
   `StepReach` (`Lfp` / `及`), `GfpViable` (`Gfp` / `存`), `gfpViable_iff_all_reachable_safe`,
   `StepCarries`, and `step_overwrite_consistent`.
4. **`格` (Stratified Modes wrapping `DaoliUCIC.TaintEffect`, `StrictQuote`, Lawvere Diagonal `破格`/`出格`):**
   - `ModeBase := li (n : Nat) | yan | yuan | du`;
   - `ModeEffect` wrapping `DaoliUCIC.TaintEffect` directly (zero duplicated taint algebra);
   - `ModeHom` + `ModeEffectHom` (reusing `DaoliUCIC.TaintEffect.leTaint`);
   - `StrictQuote v n := v < n` and Lawvere diagonal `破格` / `出格`.
-/

namespace WenLi

open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

universe u v w z

/-! ## Law 1 (`境`): Horizon View, Pullback, Proof-Relevant StrictDescent & Gluing -/

/-- A horizon view `v : Inner → Outer` projecting inner unfolding (`里`) to outer surface (`表`). -/
structure View (Inner : Type u) (Outer : Type v) where
  proj : Inner → Outer

/-- Surface indistinguishability induced on `Inner` by `v : View Inner Outer`. -/
def ViewAgree {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (x y : Inner) : Prop :=
  v.proj x = v.proj y

theorem viewAgree_refl {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (x : Inner) :
    ViewAgree v x x :=
  rfl

theorem viewAgree_symm {Inner : Type u} {Outer : Type v} (v : View Inner Outer) {x y : Inner}
    (h : ViewAgree v x y) : ViewAgree v y x :=
  h.symm

theorem viewAgree_trans {Inner : Type u} {Outer : Type v} (v : View Inner Outer) {x y z : Inner}
    (h₁ : ViewAgree v x y) (h₂ : ViewAgree v y z) : ViewAgree v x z :=
  h₁.trans h₂

/-- Pullback `v*` on propositions (`Sort 0`). -/
def pullback {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (Q : Outer → Prop) :
    Inner → Prop :=
  fun e => Q (v.proj e)

/-- Pullback `v*` on proof-relevant families (`Type w`). -/
def pullbackTy {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (A : Outer → Type w) :
    Inner → Type w :=
  fun e => A (v.proj e)

/-- Proof-relevant `略` at `Type w`: strict descent `A e = baseFam (v.proj e)` (`0` `funext`, `0` axioms). -/
structure StrictDescent {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Type w) where
  baseFam : Outer → Type w
  eqAt : ∀ e, A e = baseFam (v.proj e)

/-- Zero-axiom, zero-`funext` transport along `v.proj x = v.proj y` via `Eq.rec`. -/
def descentTransport {Inner : Type u} {Outer : Type v} {v : View Inner Outer}
    {A : Inner → Type w} (sd : StrictDescent v A) {x y : Inner}
    (h : v.proj x = v.proj y) (ax : A x) : A y :=
  have b1 : sd.baseFam (v.proj x) := Eq.rec (motive := fun T _ => T) ax (sd.eqAt x)
  have b2 : sd.baseFam (v.proj y) := Eq.rec (motive := fun b _ => sd.baseFam b) b1 h
  Eq.rec (motive := fun T _ => T) b2 (sd.eqAt y).symm

/-- Direct `Eq.rec` transport on a strictly pulled-back family `pullbackTy v A`. -/
def pullbackTyTransport {Inner : Type u} {Outer : Type v} {v : View Inner Outer}
    {A : Outer → Type w} {x y : Inner} (h : v.proj x = v.proj y) (a : pullbackTy v A x) :
    pullbackTy v A y :=
  Eq.rec (motive := fun b _ => A b) a h

theorem pullbackTyTransport_rfl {Inner : Type u} {Outer : Type v} {v : View Inner Outer}
    {A : Outer → Type w} {x : Inner} (a : pullbackTy v A x) :
    pullbackTyTransport (v := v) (A := A) (rfl : v.proj x = v.proj x) a = a :=
  rfl

/-- Canonical `StrictDescent` witness for any `pullbackTy v A`. -/
def strictDescentOfPullback {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Outer → Type w) : StrictDescent v (pullbackTy v A) where
  baseFam := A
  eqAt _ := rfl

theorem descentTransport_pullback_rfl {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Outer → Type w) {x : Inner} (a : pullbackTy v A x) :
    descentTransport (strictDescentOfPullback v A) (rfl : v.proj x = v.proj x) a = a :=
  rfl

/-- Horizon refinement `v₁ ≤ v₀`: `v₁` distinguishes at least everything `v₀` distinguishes. -/
structure RefinesView {Inner : Type u} {Outer₁ : Type v} {Outer₀ : Type w}
    (v₁ : View Inner Outer₁) (v₀ : View Inner Outer₀) where
  factor : Outer₁ → Outer₀
  comm : ∀ e : Inner, factor (v₁.proj e) = v₀.proj e

theorem refinesView_preserves_viewAgree {Inner : Type u} {Outer₁ : Type v} {Outer₀ : Type w}
    {v₁ : View Inner Outer₁} {v₀ : View Inner Outer₀}
    (r : RefinesView v₁ v₀) {x y : Inner} (hEq : ViewAgree v₁ x y) : ViewAgree v₀ x y :=
  (r.comm x).symm.trans ((congrArg r.factor hEq).trans (r.comm y))

/-- Product view joining two horizons `v₁ : Inner → Outer₁` and `v₂ : Inner → Outer₂`. -/
def joinView {Inner : Type u} {Outer₁ : Type v} {Outer₂ : Type w}
    (v₁ : View Inner Outer₁) (v₂ : View Inner Outer₂) : View Inner (Outer₁ × Outer₂) where
  proj e := (v₁.proj e, v₂.proj e)

def joinView_refines_left {Inner : Type u} {Outer₁ : Type v} {Outer₂ : Type w}
    (v₁ : View Inner Outer₁) (v₂ : View Inner Outer₂) :
    RefinesView (joinView v₁ v₂) v₁ where
  factor := Prod.fst
  comm _ := rfl

def joinView_refines_right {Inner : Type u} {Outer₁ : Type v} {Outer₂ : Type w}
    (v₁ : View Inner Outer₁) (v₂ : View Inner Outer₂) :
    RefinesView (joinView v₁ v₂) v₂ where
  factor := Prod.snd
  comm _ := rfl

/-- Pullback gluing (`合`, P3): two horizons joined over a shared boundary projection `Outer`. -/
structure GluedView {Inner₁ : Type u} {Inner₂ : Type v} {Outer : Type w}
    (v₁ : View Inner₁ Outer) (v₂ : View Inner₂ Outer) where
  left : Inner₁
  right : Inner₂
  glued : v₁.proj left = v₂.proj right

/-! ## Law 2 (`衡`): Adjoint Clamp `Σ_v ⊣ v* ⊣ Π_v`, 3-Layer Status & Contravariant `DebtTel` -/

/-- Left adjoint `Σ_v`: some inner state in fiber `v⁻¹(b)` satisfies `A`. -/
def SigmaV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  ∃ e : Inner, v.proj e = b ∧ A e

/-- Right adjoint `Π_v`: every inner state in fiber `v⁻¹(b)` satisfies `A`. -/
def PiV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  ∀ e : Inner, v.proj e = b → A e

/-- Left adjunction `Σ_v ⊣ v*`: `(∀ b, Σ_v A b → Q b) ↔ (∀ e, A e → v* Q e)`. -/
theorem sigmaV_adj_pullback {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (Q : Outer → Prop) :
    (∀ b : Outer, SigmaV v A b → Q b) ↔ (∀ e : Inner, A e → pullback v Q e) :=
  ⟨fun h e ha => h (v.proj e) ⟨e, rfl, ha⟩,
   fun h _ ⟨e, he, ha⟩ => he ▸ (h e ha : Q (v.proj e))⟩

/-- Right adjunction `v* ⊣ Π_v`: `(∀ e, v* Q e → A e) ↔ (∀ b, Q b → Π_v A b)`. -/
theorem pullback_adj_piV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (Q : Outer → Prop) (A : Inner → Prop) :
    (∀ e : Inner, pullback v Q e → A e) ↔ (∀ b : Outer, Q b → PiV v A b) :=
  ⟨fun h _ hq e he => h e (by unfold pullback; rw [he]; exact hq),
   fun h e hq => h (v.proj e) hq e rfl⟩

/-- **L1 (`EpistemicStatus`):** first-class tri-state epistemic status (`定 | 略 | 缺`),
bijective with `DaoliGrammar.FiniteBasisRefinement.TriState` (proved in `WenLi.Pillars`). -/
inductive EpistemicStatus where
  | ding
  | lue
  | que

/-- Non-empty fiber guard preventing vacuous `PiV` on over-constrained empty fibers. -/
def ViewInhabited {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (b : Outer) : Prop :=
  SigmaV v (fun _ => True) b

/-- **L2a (`EmptyV` — Over-Constrained `⊥`):** fiber over `b` is uninhabited. -/
def EmptyV {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (b : Outer) : Prop :=
  ¬ ViewInhabited v b

theorem emptyV_makes_vacuous_piV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {b : Outer} (hEmpty : EmptyV v b) (A : Inner → Prop) :
    PiV v A b :=
  fun e he => False.elim (hEmpty ⟨e, he, trivial⟩)

/-- **L2a (`DingV` — `定` / Grounded Truth, `表里如一`):** fiber over `b` is inhabited AND `PiV v A b`. -/
def DingV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  ViewInhabited v b ∧ PiV v A b

/-- **L2a (`FalseV` — Refuted `⊥`):** fiber over `b` is inhabited AND no state in it satisfies `A`. -/
def FalseV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  ViewInhabited v b ∧ ¬ SigmaV v A b

/-- **L2a (`QueV` — `缺`/`盲`, `表里不一`):** constructive fiber split `Σ_v A b ∧ Σ_v (¬ A) b`. -/
def QueV {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  SigmaV v A b ∧ SigmaV v (fun e => ¬ A e) b

/-- **L2a (`LueV` — `略(境)`):** `A` is closed under `ViewAgree v` (safe omission within `v`). -/
def LueV {Inner : Type u} {Outer : Type v} (v : View Inner Outer) (A : Inner → Prop) : Prop :=
  Closed (ViewAgree v) A

theorem dingV_not_emptyV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hD : DingV v A b) :
    ¬ EmptyV v b :=
  fun hE => hE hD.1

theorem falseV_not_emptyV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hF : FalseV v A b) :
    ¬ EmptyV v b :=
  fun hE => hE hF.1

theorem dingV_implies_sigmaV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hD : DingV v A b) :
    SigmaV v A b :=
  match hD.1 with
  | ⟨e, he, _⟩ => ⟨e, he, hD.2 e he⟩

theorem dingV_not_falseV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hD : DingV v A b) :
    ¬ FalseV v A b :=
  fun hF => hF.2 (dingV_implies_sigmaV hD)

theorem queV_implies_not_piV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hQ : QueV v A b) :
    SigmaV v A b ∧ ¬ PiV v A b :=
  ⟨hQ.1, fun hPi =>
    let ⟨e₂, he₂, hna₂⟩ := hQ.2
    hna₂ (hPi e₂ he₂)⟩

theorem dingV_not_queV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hD : DingV v A b) :
    ¬ QueV v A b :=
  fun hQ => (queV_implies_not_piV hQ).2 hD.2

theorem falseV_not_queV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hF : FalseV v A b) :
    ¬ QueV v A b :=
  fun hQ => hF.2 hQ.1

theorem lueV_not_queV {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hL : LueV v A) :
    ¬ QueV v A b :=
  fun hQ =>
    match hQ.1, hQ.2 with
    | ⟨x, hx, hAx⟩, ⟨y, hy, hNotAy⟩ =>
      hNotAy (hL x hAx y (hx.trans hy.symm))

theorem dingV_noErasure {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) (b : Outer) (hD : DingV v A b) :
    PiV v A b ∧ ¬ QueV v A b :=
  ⟨hD.2, dingV_not_queV hD⟩

theorem queV_iff_split {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) (b : Outer) :
    QueV v A b ↔ ∃ e₁ e₂ : Inner, v.proj e₁ = b ∧ v.proj e₂ = b ∧ A e₁ ∧ ¬ A e₂ :=
  ⟨fun ⟨⟨e₁, he₁, ha₁⟩, ⟨e₂, he₂, hna₂⟩⟩ => ⟨e₁, e₂, he₁, he₂, ha₁, hna₂⟩,
   fun ⟨e₁, e₂, he₁, he₂, ha₁, hna₂⟩ => ⟨⟨e₁, he₁, ha₁⟩, ⟨e₂, he₂, hna₂⟩⟩⟩

theorem lueV_iff_sigma_implies_pi {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) :
    LueV v A ↔ ∀ b : Outer, SigmaV v A b → PiV v A b :=
  ⟨fun h _ ⟨e₁, he₁, ha₁⟩ e₂ he₂ => h e₁ ha₁ e₂ (he₁.trans he₂.symm),
   fun h e₁ ha₁ e₂ hEq => h (v.proj e₁) ⟨e₁, rfl, ha₁⟩ e₂ hEq.symm⟩

theorem lueV_iff_closed {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) :
    LueV v A ↔ Closed (ViewAgree v) A :=
  Iff.rfl

theorem lueV_iff_exact_factor {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) :
    LueV v A ↔ ∃ Q : Outer → Prop, ∀ e : Inner, A e ↔ pullback v Q e := by
  constructor
  · intro hL
    refine ⟨SigmaV v A, fun e => ?_⟩
    exact ⟨fun ha => ⟨e, rfl, ha⟩, fun ⟨e₁, he₁, ha₁⟩ => hL e₁ ha₁ e he₁⟩
  · intro ⟨Q, hEq⟩ e₁ ha₁ e₂ hAg
    have hq₁ : Q (v.proj e₁) := (hEq e₁).mp ha₁
    have hq₂ : Q (v.proj e₂) := hAg ▸ hq₁
    exact (hEq e₂).mpr hq₂

theorem queV_refutes_sound_cert {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hQ : QueV v A b)
    (C : Outer → Prop) (hSound : ∀ e : Inner, pullback v C e → A e) : ¬ C b := by
  let ⟨_, ⟨e₂, he₂, hna₂⟩⟩ := hQ
  intro hCb
  exact hna₂ (hSound e₂ (by unfold pullback; rw [he₂]; exact hCb))

theorem queV_refutes_exact_cert {Inner : Type u} {Outer : Type v}
    {v : View Inner Outer} {A : Inner → Prop} {b : Outer} (hQ : QueV v A b)
    (C : Outer → Prop) :
    ¬ ((∀ e : Inner, pullback v C e → A e) ∧ (∀ e : Inner, A e → pullback v C e)) := by
  intro ⟨hSound, hComp⟩
  let ⟨⟨e₁, he₁, ha₁⟩, _⟩ := hQ
  have hCb : C b := he₁ ▸ (hComp e₁ ha₁ : C (v.proj e₁))
  exact queV_refutes_sound_cert hQ C hSound hCb

theorem refinesView_preserves_lueV {Inner : Type u} {Outer₁ : Type v} {Outer₀ : Type w}
    {v₁ : View Inner Outer₁} {v₀ : View Inner Outer₀}
    (r : RefinesView v₁ v₀) {A : Inner → Prop} (hL : LueV v₀ A) : LueV v₁ A :=
  fun x hx y hEq => hL x hx y (refinesView_preserves_viewAgree r hEq)

theorem refinesView_preserves_dingV {Inner : Type u} {Outer₁ : Type v} {Outer₀ : Type w}
    {v₁ : View Inner Outer₁} {v₀ : View Inner Outer₀}
    (r : RefinesView v₁ v₀) {A : Inner → Prop} {b₁ : Outer₁} {b₀ : Outer₀}
    (hMap : r.factor b₁ = b₀) (hInh : ViewInhabited v₁ b₁) (hD : DingV v₀ A b₀) :
    DingV v₁ A b₁ :=
  ⟨hInh, fun e he => hD.2 e ((r.comm e).symm.trans ((congrArg r.factor he).trans hMap))⟩

theorem refinesView_noErasure_inherited {Inner : Type u} {Outer₁ : Type v} {Outer₀ : Type w}
    {v₁ : View Inner Outer₁} {v₀ : View Inner Outer₀}
    (r : RefinesView v₁ v₀) {A : Inner → Prop} {b₁ : Outer₁} {b₀ : Outer₀}
    (hMap : r.factor b₁ = b₀) (hInh : ViewInhabited v₁ b₁) (hD : DingV v₀ A b₀) :
    PiV v₁ A b₁ ∧ ¬ QueV v₁ A b₁ :=
  dingV_noErasure v₁ A b₁ (refinesView_preserves_dingV r hMap hInh hD)

theorem refinesView_preserves_falseV {Inner : Type u} {Outer₁ : Type v} {Outer₀ : Type w}
    {v₁ : View Inner Outer₁} {v₀ : View Inner Outer₀}
    (r : RefinesView v₁ v₀) {A : Inner → Prop} {b₁ : Outer₁} {b₀ : Outer₀}
    (hMap : r.factor b₁ = b₀) (hInh : ViewInhabited v₁ b₁) (hF : FalseV v₀ A b₀) :
    FalseV v₁ A b₁ :=
  ⟨hInh, fun ⟨e, he, ha⟩ =>
    hF.2 ⟨e, (r.comm e).symm.trans ((congrArg r.factor he).trans hMap), ha⟩⟩

theorem shift_reopens_que {Inner : Type u} {Outer' : Type v}
    {v' : View Inner Outer'} {A : Inner → Prop} {b' : Outer'}
    (hSplit : ∃ e₁ e₂ : Inner, v'.proj e₁ = b' ∧ v'.proj e₂ = b' ∧ A e₁ ∧ ¬ A e₂) :
    ¬ LueV v' A ∧ QueV v' A b' := by
  have hQ : QueV v' A b' := (queV_iff_split v' A b').mpr hSplit
  exact ⟨fun hL => lueV_not_queV hL hQ, hQ⟩

/-- Soundness predicate tying an L1 `EpistemicStatus` to fiber `(v, A, b)`. -/
def SoundStatus {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : EpistemicStatus → Prop
  | .ding => DingV v A b
  | .lue => LueV v A
  | .que => True

theorem tri_status_no_binary_collapse (encode : EpistemicStatus → Bool) :
    encode .ding = false ∨
    encode .que = false ∨
    encode .lue = true ∨
    encode .ding = encode .que := by
  cases hd : encode .ding with
  | false => exact .inl rfl
  | true =>
    cases hq : encode .que with
    | false => exact .inr (.inl rfl)
    | true => exact .inr (.inr (.inr rfl))

theorem tri_status_soundness_separation {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) (b : Outer)
    (hQ : QueV v A b) (encode : EpistemicStatus → Bool) :
    ¬ SoundStatus v A b .lue ∧
    ¬ SoundStatus v A b .ding ∧
    SoundStatus v A b .que ∧
    (encode .ding = false ∨ encode .que = false ∨ encode .lue = true ∨ encode .ding = encode .que) := by
  have hNotLue : ¬ SoundStatus v A b .lue := fun hL => lueV_not_queV hL hQ
  have hNotDing : ¬ SoundStatus v A b .ding := fun hD => dingV_not_queV hD hQ
  exact ⟨hNotLue, hNotDing, trivial, tri_status_no_binary_collapse encode⟩

/-! ### L2b (`退`): Dynamic Step Retirement & Footprint Cascade -/

/-- **L2b (`StepRetired` — `退`):** witnesses that predicate `P` held at `s₁`, transitioned via
`Step s₁ s₂`, and is retired (`¬ P s₂`) at `s₂` without producing a static contradiction `⊥`. -/
structure StepRetired {State : Type u} (Step : State → State → Prop)
    (P : State → Prop) (s₁ s₂ : State) : Prop where
  wasTrue : P s₁
  step : Step s₁ s₂
  retired : ¬ P s₂

/-- **L2b (`Footprint`):** tracks downstream predicates depending on a base witness `BaseP` so
retiring `BaseP` across `Step` cascades cleanly to every dependent claim `Dep`. -/
structure Footprint (State : Type u) (BaseP : State → Prop) where
  dep : State → Prop
  dependsOn : ∀ s : State, dep s → BaseP s

/-- Retiring `BaseP` across `Step` automatically retires every `Footprint`-dependent claim
whose soundness required `BaseP`. -/
theorem footprint_cascade_retire {State : Type u} {Step : State → State → Prop}
    {BaseP : State → Prop} {s₁ s₂ : State}
    (ret : StepRetired Step BaseP s₁ s₂) (fp : Footprint State BaseP)
    (hDep₁ : fp.dep s₁) :
    StepRetired Step fp.dep s₁ s₂ :=
  ⟨hDep₁, ret.step, fun hDep₂ => ret.retired (fp.dependsOn s₂ hDep₂)⟩

/-- A `StepRetired` witness refutes static step-closure (`Closed Step P`). -/
theorem stepRetired_refutes_closed {State : Type u} {Step : State → State → Prop}
    {P : State → Prop} {s₁ s₂ : State} (ret : StepRetired Step P s₁ s₂) :
    ¬ Closed Step P :=
  fun hCl => ret.retired (hCl s₁ ret.wasTrue s₂ ret.step)

/-! ### Dependent Debt Telescope (`缺`) & Contravariance-Sound `ProbeSubst` (`探`) -/

/-- Dependent contextual debt telescope (`缺`) over state context `Ctx : Type u`. -/
inductive DebtTel : Type u → Type (u + 1) where
  | nil {Ctx : Type u} : DebtTel Ctx
  | cons {Ctx : Type u} (A : Ctx → Type u) (rest : DebtTel (Sigma A)) : DebtTel Ctx

/-- Concrete witness inhabitant for a dependent debt telescope `D` at context `c : Ctx`. -/
def DebtWitness : {Ctx : Type u} → DebtTel Ctx → Ctx → Type u
  | _, .nil, _ => PUnit
  | _, .cons A rest, c => Σ a : A c, DebtWitness rest ⟨c, a⟩

/-- Depth of a dependent `DebtTel` telescope. -/
def debtTelDepth : {Ctx : Type u} → DebtTel Ctx → Nat
  | _, .nil => 0
  | _, .cons _ rest => debtTelDepth rest + 1

theorem debtTelDepth_cons {Ctx : Type u} (A : Ctx → Type u) (rest : DebtTel (Sigma A)) :
    debtTelDepth (.cons A rest) = debtTelDepth rest + 1 :=
  rfl

/-- Well-typed probe substitution (`探`) discharging `(Ctx, D)` from refined context `(Ctx', D')`. -/
structure ProbeSubst {Ctx' Ctx : Type u} (D' : DebtTel Ctx') (D : DebtTel Ctx) where
  mapCtx : Ctx' → Ctx
  mapWitness : ∀ c' : Ctx', DebtWitness D' c' → DebtWitness D (mapCtx c')

/-- **Contravariance-Sound `探` Discharge Theorem (`debt_probe_sound_under_neg`, `0` axioms):**
Whenever a judgment holds over an open debt telescope `D` — including contravariant
negated targets `P c w → ¬ Q c w` — applying a well-typed `ProbeSubst` preserves soundness. -/
theorem debt_probe_sound_under_neg {Ctx' Ctx : Type u}
    {D' : DebtTel Ctx'} {D : DebtTel Ctx}
    (θ : ProbeSubst D' D)
    {P Q : (c : Ctx) → DebtWitness D c → Prop}
    (hJudgment : ∀ (c : Ctx) (w : DebtWitness D c), P c w → ¬ Q c w) :
    ∀ (c' : Ctx') (w' : DebtWitness D' c'),
      P (θ.mapCtx c') (θ.mapWitness c' w') → ¬ Q (θ.mapCtx c') (θ.mapWitness c' w') :=
  fun c' w' hp => hJudgment (θ.mapCtx c') (θ.mapWitness c' w') hp

/-- **Bridging `QueV` + `DebtTel` + `ProbeSubst` (`0` axioms):**
When a coarse view `v₀` splits fiber `b₀` (`QueV v₀ A b₀`), `b₀` is neither `DingV` nor `LueV`;
discharging the open debt telescope `D` via a well-typed `ProbeSubst` `θ` along a refinement
`r : RefinesView v₁ v₀` resolves the fiber to a grounded `DingV v₁ A b₁` (with `¬ QueV v₁ A b₁`). -/
theorem queV_debt_probe_discharges
    {Inner : Type u} {Outer : Type v} {Outer₁ : Type w} {Ctx' : Type v}
    {v₀ : View Inner Outer} {v₁ : View Inner Outer₁} (r : RefinesView v₁ v₀)
    {A : Inner → Prop} {b₀ : Outer}
    {D : DebtTel Outer} {D' : DebtTel Ctx'}
    (hQ : QueV v₀ A b₀)
    (θ : ProbeSubst D' D) (c' : Ctx') (w' : DebtWitness D' c') (hMap : θ.mapCtx c' = b₀)
    (hDischarge : ∀ (b : Outer), DebtWitness D b →
      ∃ b₁ : Outer₁, r.factor b₁ = b ∧ DingV v₁ A b₁) :
    (¬ DingV v₀ A b₀ ∧ ¬ LueV v₀ A) ∧
    ∃ b₁ : Outer₁, r.factor b₁ = b₀ ∧ DingV v₁ A b₁ ∧ ¬ QueV v₁ A b₁ := by
  have w₀ : DebtWitness D b₀ :=
    Eq.rec (motive := fun b _ => DebtWitness D b) (θ.mapWitness c' w') hMap
  match hDischarge b₀ w₀ with
  | ⟨b₁, hFac, hDing⟩ =>
    exact ⟨⟨fun hD => dingV_not_queV hD hQ, fun hL => lueV_not_queV hL hQ⟩,
           ⟨b₁, hFac, hDing, dingV_not_queV hDing⟩⟩

/-! ### Walls 1–2 Unified as `View` Projections under `衡` -/

/-- Finite-prefix horizon `prefixView T` extracting the length-`T` prefix of an infinite trace. -/
def prefixView (T : Nat) {S : Type u} : View (Nat → S) (Fin T → S) where
  proj tr i := tr i.val

/-- **Wall 1 (`验 ⊭`) as a Pure `QueV` Corollary (`0` axioms).** -/
theorem wall1_prefix_split_refutes_eternal_cert {S : Type u} (T : Nat)
    {Eternal : (Nat → S) → Prop} {q₀ : Fin T → S}
    (hQ : QueV (prefixView T) Eternal q₀)
    (C : (Fin T → S) → Prop) :
    ((∀ tr, pullback (prefixView T) C tr → Eternal tr) → ¬ C q₀) ∧
    ¬ ((∀ tr, pullback (prefixView T) C tr → Eternal tr) ∧
       (∀ tr, Eternal tr → pullback (prefixView T) C tr)) :=
  ⟨queV_refutes_sound_cert hQ C, queV_refutes_exact_cert hQ C⟩

/-- Parameter-forgetting horizon `forgetValView : D × V → D` (Wall 2 `独 ⊭`). -/
def forgetValView {D : Type u} {V : Type v} : View (D × V) D where
  proj := Prod.fst

/-- **Wall 2 Characterization (`0` axioms):** `LueV forgetValView` ↔ `ParamIndep`. -/
theorem wall2_forgetVal_iff_paramIndep {D : Type u} {V : Type v} (law : D → V → Prop) :
    LueV (forgetValView : View (D × V) D) (fun p => law p.1 p.2) ↔ ParamIndep law := by
  constructor
  · intro hL d v v' hdv
    exact hL (d, v) hdv (d, v') rfl
  · intro hInd p hp q hEq
    cases p with
    | mk d₁ v₁ =>
      cases q with
      | mk d₂ v₂ =>
        change d₁ = d₂ at hEq
        subst hEq
        exact hInd d₁ v₁ v₂ hp

/-- **Wall 2 (`独 ⊭`) as a Pure `QueV` Corollary (`0` axioms).** -/
theorem wall2_forgetVal_split_refutes_normative_entailment {D : Type u} {V : Type v}
    {Target : (D × V) → Prop} {d : D}
    (hQ : QueV (forgetValView : View (D × V) D) Target d)
    (LawD : D → Prop) :
    ((∀ p : D × V, pullback (forgetValView : View (D × V) D) LawD p → Target p) → ¬ LawD d) ∧
    ¬ ((∀ p : D × V, pullback (forgetValView : View (D × V) D) LawD p → Target p) ∧
       (∀ p : D × V, Target p → pullback (forgetValView : View (D × V) D) LawD p)) :=
  ⟨queV_refutes_sound_cert hQ LawD, queV_refutes_exact_cert hQ LawD⟩

/-! ## Law 3 (`迭`): Dual Fixed Points (`Lfp` / `StepReach`, `GfpViable`) & `step_overwrite_consistent` -/

/-- Least fixed point reachability (`及` / `Lfp`) along step relation `R : S → S → Prop`. -/
inductive StepReach {S : Type u} (R : S → S → Prop) : S → S → Prop where
  | refl (s : S) : StepReach R s s
  | step {a b c : S} : R a b → StepReach R b c → StepReach R a c

/-- Alias exposing `StepReach` as `Lfp`. -/
abbrev Lfp {S : Type u} (R : S → S → Prop) : S → S → Prop :=
  StepReach R

theorem stepReach_trans {S : Type u} {R : S → S → Prop} {a b c : S}
    (h₁ : StepReach R a b) (h₂ : StepReach R b c) : StepReach R a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hab _ ih => exact .step hab (ih h₂)

/-- Impredicative `Prop`-level greatest fixed point viability (`存` / `Gfp`), zero axioms. -/
def GfpViable {S : Type u} (R : S → S → Prop) (guard : S → Prop) (s : S) : Prop :=
  ∃ I : S → Prop, I s ∧ (∀ x, I x → guard x) ∧ Closed R I

/-- **`gfpViable_iff_all_reachable_safe` (`0` axioms):**
`s` is coinductively viable for `guard` under `R` iff every `StepReach R`-reachable state satisfies `guard`. -/
theorem gfpViable_iff_all_reachable_safe {S : Type u} (R : S → S → Prop)
    (guard : S → Prop) (s : S) :
    GfpViable R guard s ↔ ∀ t : S, StepReach R s t → guard t := by
  constructor
  · intro ⟨I, hIs, hSub, hCl⟩ t hReach
    have hIt : I t := by
      induction hReach with
      | refl _ => exact hIs
      | step hab _ ih => exact ih (hCl _ ‹_› _ hab)
    exact hSub t hIt
  · intro hAll
    refine ⟨fun x => ∀ t, StepReach R x t → guard t, hAll, ?_, ?_⟩
    · intro x hx
      exact hx x (.refl x)
    · intro x hx y hxy t hyt
      exact hx t (.step hxy hyt)

/-- Cross-step invariant carry along `R`. -/
def StepCarries {S : Type u} (R : S → S → Prop) (P : S → Prop) : Prop :=
  Closed R P

/-- **`step_overwrite_consistent` (`退` Step Retirement Without `⊥`, `0` axioms):**
Across a dynamic transition `迁_步`, an initially satisfied predicate `P` can retire (`StepRetired`)
at the successor state without producing any logical contradiction `⊥`. -/
theorem step_overwrite_consistent :
    ∃ (S : Type) (R : S → S → Prop) (P : S → Prop) (s₁ s₂ : S),
      StepRetired R P s₁ s₂ :=
  ⟨Bool, fun a b => a = false ∧ b = true, fun b => b = false, false, true,
   ⟨rfl, ⟨rfl, rfl⟩, Bool.noConfusion⟩⟩

/-! ## Law 4 (`格`): Stratified Modes Wrapping `DaoliUCIC.TaintEffect`, `StrictQuote` & Lawvere Diagonal -/

/-- Unified base mode of the Four-Wall mode–taint algebra (strictly orthogonal to universe `Sort ℓ`):
- `li n` (`理 S1` at Wall-4 reflection stratum `n`)
- `yan` (`验 S2` finite empirical stratum)
- `yuan` (`愿 S3` normative stance `∅_dyn`)
- `du` (`读 U` strictly isolated reading/gloss layer) -/
inductive ModeBase where
  | li (n : Nat)
  | yan
  | yuan
  | du

def ModeBase.toUCICStratum : ModeBase → DaoliUCIC.Stratum
  | .li _ => .S1
  | .yan => .S2
  | .yuan => .S3
  | .du => .U

def ModeBase.ofUCICStratum (n : Nat) : DaoliUCIC.Stratum → ModeBase
  | .S1 => .li n
  | .S2 => .yan
  | .S3 => .yuan
  | .U => .du

theorem modeBase_to_of_ucicStratum (n : Nat) (s : DaoliUCIC.Stratum) :
    (ModeBase.ofUCICStratum n s).toUCICStratum = s := by
  cases s <;> rfl

/-- Complete Mode–Taint carrier wrapping `DaoliUCIC.TaintEffect` directly (zero duplicated taint lattice). -/
structure ModeEffect where
  base : ModeBase
  taint : DaoliUCIC.TaintEffect
  stratumSync : taint.stratum = base.toUCICStratum

def ModeEffect.cleanLi (n : Nat) : ModeEffect where
  base := .li n
  taint := DaoliUCIC.TaintEffect.cleanS1
  stratumSync := rfl

def ModeEffect.ofYan (offers effVars : List Nat) : ModeEffect where
  base := .yan
  taint := ⟨.S2, offers, effVars⟩
  stratumSync := rfl

def ModeEffect.ofYuan (offers effVars : List Nat) : ModeEffect where
  base := .yuan
  taint := ⟨.S3, offers, effVars⟩
  stratumSync := rfl

def ModeEffect.ofDu : ModeEffect where
  base := .du
  taint := DaoliUCIC.TaintEffect.readingU
  stratumSync := rfl

/-- Mode well-formedness & **Offer Conservativity**:
- `du` forbids offers and effect variables;
- `li n` and `yan` carry zero concrete normative offers;
- closed `yuan` (`effVars = []`) MUST carry a non-empty concrete `offer(o)` witness. -/
def ModeWellFormed (m : ModeEffect) : Prop :=
  match m.base with
  | .du => m.taint.offers = [] ∧ m.taint.effVars = []
  | .li _ => m.taint.offers = []
  | .yan => m.taint.offers = []
  | .yuan => m.taint.effVars = [] → m.taint.offers ≠ []

theorem offer_conservativity_closed_yuan (m : ModeEffect) (hWf : ModeWellFormed m)
    (hBase : m.base = .yuan) (hClosed : m.taint.effVars = []) :
    ∃ o os, m.taint.offers = o :: os := by
  cases m with
  | mk b t hSync =>
    cases b with
    | li _ | yan | du => exact False.elim (ModeBase.noConfusion hBase)
    | yuan =>
      have hNe : t.offers ≠ [] := hWf hClosed
      cases ho : t.offers with
      | nil => exact False.elim (hNe ho)
      | cons o os => exact ⟨o, os, rfl⟩

/-- Entailment morphisms `ModeHom` oriented `inner ↪ outer`:
- `li n₁ → li n₂` when `n₁ ≤ n₂`;
- `li n → yan` (formal theorems feed finite empirical monitors);
- `yan`, `yuan`, `du` are reflexive; NO `yan → li`, NO `li/yan → yuan`, NO `du ↔ non-du`. -/
inductive ModeHom : ModeBase → ModeBase → Prop where
  | li_le {n₁ n₂ : Nat} : n₁ ≤ n₂ → ModeHom (.li n₁) (.li n₂)
  | li_to_yan (n : Nat) : ModeHom (.li n) .yan
  | yan_refl : ModeHom .yan .yan
  | yuan_refl : ModeHom .yuan .yuan
  | du_refl : ModeHom .du .du

theorem modeHom_refl : ∀ m : ModeBase, ModeHom m m
  | .li n => .li_le (Nat.le_refl n)
  | .yan => .yan_refl
  | .yuan => .yuan_refl
  | .du => .du_refl

theorem modeHom_trans {a b c : ModeBase} (hab : ModeHom a b) (hbc : ModeHom b c) :
    ModeHom a c := by
  cases hab with
  | li_le h₁₂ =>
    cases hbc with
    | li_le h₂₃ => exact .li_le (Nat.le_trans h₁₂ h₂₃)
    | li_to_yan _ => exact .li_to_yan _
  | li_to_yan n =>
    cases hbc with
    | yan_refl => exact .li_to_yan n
  | yan_refl => exact hbc
  | yuan_refl => exact hbc
  | du_refl => exact hbc

theorem no_yan_to_li (n : Nat) : ¬ ModeHom .yan (.li n) := fun h => by cases h
theorem no_li_to_yuan (n : Nat) : ¬ ModeHom (.li n) .yuan := fun h => by cases h
theorem no_yan_to_yuan : ¬ ModeHom .yan .yuan := fun h => by cases h
theorem no_yuan_to_li (n : Nat) : ¬ ModeHom .yuan (.li n) := fun h => by cases h

theorem du_isolated_out {m : ModeBase} (h : ModeHom .du m) : m = .du := by
  cases h; rfl

theorem du_isolated_in {m : ModeBase} (h : ModeHom m .du) : m = .du := by
  cases h; rfl

/-- Morphism over full `ModeEffect` directly reusing `DaoliUCIC.TaintEffect.leTaint`. -/
def ModeEffectHom (m₁ m₂ : ModeEffect) : Prop :=
  ModeHom m₁.base m₂.base ∧ m₁.taint.leTaint m₂.taint = true

theorem modeEffectHom_refl (m : ModeEffect) : ModeEffectHom m m :=
  ⟨modeHom_refl m.base, DaoliUCIC.TaintEffect.leTaint_refl m.taint⟩

theorem modeEffectHom_trans {m₁ m₂ m₃ : ModeEffect}
    (h₁₂ : ModeEffectHom m₁ m₂) (h₂₃ : ModeEffectHom m₂ m₃) : ModeEffectHom m₁ m₃ :=
  ⟨modeHom_trans h₁₂.1 h₂₃.1, DaoliUCIC.TaintEffect.leTaint_trans h₁₂.2 h₂₃.2⟩

theorem modeEffectHom_blocks_s1_to_s3 {n : Nat} {m₁ m₂ : ModeEffect}
    (h₁ : m₁.base = .li n) (h₂ : m₂.base = .yuan) : ¬ ModeEffectHom m₁ m₂ := by
  intro hHom
  have hb := hHom.1
  rw [h₁, h₂] at hb
  exact no_li_to_yuan n hb

theorem modeEffectHom_du_isolated {m₁ m₂ : ModeEffect} (h : ModeEffectHom m₁ m₂) :
    m₁.taint.stratum = .U ↔ m₂.taint.stratum = .U :=
  DaoliUCIC.TaintEffect.leTaint_u_isolated h.2

/-- Strict Wall-4 quoting relation `称[v → n]` (`v < n`), orthogonal to `Sort ℓ`. -/
def StrictQuote (v n : Nat) : Prop :=
  v < n

theorem strictQuote_irrefl (n : Nat) : ¬ StrictQuote n n :=
  Nat.lt_irrefl n

theorem strictQuote_blocks_upward_or_same {v n : Nat} (hle : n ≤ v) : ¬ StrictQuote v n :=
  Nat.not_lt_of_ge hle

/-- **Wall-4 Lawvere Diagonal (`破格` — Breaking Same-Stratum Closure, `0` axioms):**
Every moving transformation `f` produces a diagonal gap `gap f ψ` unsaid by `ψ`, and no
same-stratum predicate family `φ : A → A → Prop` can say its own diagonal `fun x => ¬ φ x x`. -/
theorem ge_diagonal_po_ge {A : Type u} {B : Type v}
    {same : B → B → Prop} {f : B → B} (moves : Moves same f) (ψ : A → A → B) :
    ¬ Says same ψ (gap f ψ) ∧ ∀ φ : A → A → Prop, ¬ Says Iff φ (fun x => ¬ φ x x) :=
  ⟨gap_unsaid moves ψ, claims_gap⟩

/-- **Wall-4 Stratum Ascent (`出格`):** strictly quoting stratum `v` inside stratum `n` (`v < n`)
yields a valid upward `ModeHom (.li v) (.li n)` while forbidding equality `v = n`. -/
theorem ge_chu_ge_stratum_lift {v n : Nat} (hQ : StrictQuote v n) :
    ModeHom (.li v) (.li n) ∧ v ≠ n :=
  ⟨.li_le (Nat.le_of_lt hQ), fun hEq => Nat.lt_irrefl v (hEq ▸ hQ)⟩

end WenLi
