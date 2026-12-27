import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog

set_option autoImplicit false
set_option genInjectivity false

/-!
# Interventional Causal Abstraction, Lax Viability Transfer, and Causal Goodhart

**Main theorem.** `laxCausalOpenLoopKernelTransfer`: under a lax multi-scale causal abstraction with absorption `α Δ + ε ≤ Δ` and a buffered guard margin, an open-loop macro viability kernel transfers to micro `ViabilityKernel` and eternal `Gfp`.

Also proves `laxCausalFeedbackKernelTransfer` for closed-loop feedback, separates global passive
exactness from interventional failure (`CausalGoodhart.noExactCausalAbsAnyOmega`,
`CausalGoodhart.noSmallSlackLaxCausalAbs`), and ties the failure directly to
`FiniteLog.splitPassesBad` (`CausalGoodhart.causalGoodhartSplitPassesBad`).

**Assumes.**
- Discrete action-labelled transition families `CausalSystem S A I` with a distinguished passive
  index `obs : I` and `Nat`-valued pseudo-distances `SlackDist` (`refl` and `tri`).
- For `ExactCausalAbs`: passive alignment `ω C₁.obs = C₂.obs` and step factoring at every
  intervention `i`; trace lifting additionally assumes fibrewise lifting (`ExactCausalAbs.Lifts`).
- For `LaxCausalAbs`: strictly increasing epoch schedule `σ`, epoch-tracking predicates, uniform
  contraction/slack bounds `(α, β, ε, η)` across all interventions, and `α Δ + ε ≤ Δ` for
  infinite-horizon transfer.

**Does not show.**
- Whether an empirical system satisfies the premises of an exact or lax abstraction, or how to
  discover `ω` or micro kernels from purely passive finite traces.
- Distributional or continuous-time causal metrics beyond discrete `Nat` `SlackDist`.
- Any ethical predicate, preference ranking, or normative premise.

Ported from archived Becoming.CausalAbstraction (tag `archive/v1-final`) directly onto
`Dao.Core.Kernel.{Arithmetic,Unfolding,Observation,Fixpoint,FiniteLog}` with no Becoming imports.
-/

namespace Dao.Core.Structure.CausalAbstraction

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog

universe u v w z u₁ v₁ w₁ u₂ v₂ w₂

/-! ## 1. Strict Schedules & Discrete Slack Distances -/

/-- A strictly increasing sampling schedule on `Nat`. -/
def Strict (σ : Nat → Nat) : Prop :=
  ∀ k, σ k < σ (k + 1)

theorem Strict.comp {σ₁ σ₂ : Nat → Nat} (h₁ : Strict σ₁) (h₂ : Strict σ₂) :
    Strict (fun k => σ₁ (σ₂ k)) :=
  have mono : ∀ {a b}, a < b → σ₁ a < σ₁ b := by
    intro a b hab
    induction hab with
    | refl => exact h₁ a
    | step _ ih => exact Nat.lt_trans ih (h₁ _)
  fun k => mono (h₂ k)

theorem strictMonoLe {σ : Nat → Nat} (hStrict : Strict σ) :
    ∀ {i j : Nat}, i ≤ j → σ i ≤ σ j
  | _, _, .refl => Nat.le_refl _
  | _, _, .step h => Nat.le_trans (strictMonoLe hStrict h) (Nat.le_of_lt (hStrict _))

theorem strictGeAdd {σ : Nat → Nat} (hStrict : Strict σ) :
    ∀ k : Nat, σ 0 + k ≤ σ k
  | 0 => Nat.le_refl _
  | k + 1 => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (strictGeAdd hStrict k) (hStrict k))

private theorem blockOfStrictAux {σ : Nat → Nat} (hStrict : Strict σ) {t : Nat} :
    ∀ n : Nat, σ 0 ≤ t → t < σ n → ∃ k, σ k ≤ t ∧ t < σ (k + 1)
  | 0, hle, hlt => absurd (Nat.lt_of_le_of_lt hle hlt) (Nat.lt_irrefl _)
  | n + 1, hle, hlt =>
    match Nat.lt_or_ge t (σ n) with
    | .inl hlt' => blockOfStrictAux hStrict n hle hlt'
    | .inr hge => ⟨n, hge, hlt⟩

/-- Every timestamp `t ≥ σ 0` falls in a unique block `[σ k, σ (k + 1))`. -/
theorem blockOfStrict {σ : Nat → Nat} (hStrict : Strict σ) {t : Nat} (hge : σ 0 ≤ t) :
    ∃ k, σ k ≤ t ∧ t < σ (k + 1) :=
  blockOfStrictAux hStrict (t + 1) hge
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
      (Nat.le_trans (Nat.le_add_left (t + 1) (σ 0)) (strictGeAdd hStrict (t + 1))))

theorem strictBlockUnique {σ : Nat → Nat} (hStrict : Strict σ) {k₁ k₂ t : Nat}
    (h₁ : σ k₁ ≤ t) (h₁' : t < σ (k₁ + 1)) (h₂ : σ k₂ ≤ t) (h₂' : t < σ (k₂ + 1)) :
    k₁ = k₂ :=
  match Nat.lt_or_ge k₁ k₂ with
  | .inl hlt =>
    absurd (Nat.lt_of_lt_of_le h₁' (Nat.le_trans (strictMonoLe hStrict hlt) h₂)) (Nat.lt_irrefl _)
  | .inr hge =>
    match Nat.eq_or_lt_of_le hge with
    | .inl heq => heq.symm
    | .inr hgt =>
      absurd (Nat.lt_of_lt_of_le h₂' (Nat.le_trans (strictMonoLe hStrict hgt) h₁)) (Nat.lt_irrefl _)

private def findBlockGo (σ : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if σ n ≤ t then n else findBlockGo σ t n

/-- Constructive block index of `t` under a strict schedule `σ`. -/
def coarsenIndex (σ : Nat → Nat) (t : Nat) : Nat :=
  findBlockGo σ t (t + 1)

private theorem findBlockGoSpec {σ : Nat → Nat} (hStrict : Strict σ) {t : Nat} :
    ∀ n : Nat, σ 0 ≤ t → t < σ n →
      σ (findBlockGo σ t n) ≤ t ∧ t < σ (findBlockGo σ t n + 1)
  | 0, hle, hlt => absurd (Nat.lt_of_le_of_lt hle hlt) (Nat.lt_irrefl _)
  | n + 1, hle, hlt =>
    match Nat.decLe (σ n) t with
    | isTrue hge => by
      unfold findBlockGo
      rw [if_pos hge]
      exact ⟨hge, hlt⟩
    | isFalse hnot => by
      unfold findBlockGo
      rw [if_neg hnot]
      exact findBlockGoSpec hStrict n hle (Nat.gt_of_not_le hnot)

theorem coarsenIndexSpec {σ : Nat → Nat} (hStrict : Strict σ) {t : Nat} (hle : σ 0 ≤ t) :
    σ (coarsenIndex σ t) ≤ t ∧ t < σ (coarsenIndex σ t + 1) :=
  findBlockGoSpec hStrict (t + 1) hle
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
      (Nat.le_trans (Nat.le_add_left (t + 1) (σ 0)) (strictGeAdd hStrict (t + 1))))

theorem coarsenIndexEq {σ : Nat → Nat} (hStrict : Strict σ) {k t : Nat}
    (hle : σ k ≤ t) (hlt : t < σ (k + 1)) : coarsenIndex σ t = k :=
  have hspec := coarsenIndexSpec hStrict (Nat.le_trans (strictMonoLe hStrict (Nat.zero_le k)) hle)
  strictBlockUnique hStrict hspec.1 hspec.2 hle hlt

theorem coarsenIndexSample {σ : Nat → Nat} (hStrict : Strict σ) (k : Nat) :
    coarsenIndex σ (σ k) = k :=
  coarsenIndexEq hStrict (Nat.le_refl (σ k)) (hStrict k)

theorem succSubSelf (k : Nat) : (k + 1) - k = 1 := by
  have h := addSubCancelLeft k 1
  exact (Nat.add_comm k 1) ▸ h

/-- Constructive `Nat`-valued directed pseudo-distance (`refl` and `tri`, zero axioms). -/
structure SlackDist (Q : Type u) where
  d : Q → Q → Nat
  refl : ∀ q, d q q = 0
  tri : ∀ x y z, d x z ≤ d x y + d y z

/-- Symmetric `Nat` slack distance. -/
def SlackDist.nat : SlackDist Nat where
  d := distNat
  refl := distNatSelf
  tri := distNatTri

/-- Pullback of a `SlackDist` along a map `f : Q → R`. -/
def SlackDist.pullback {Q : Type u} {R : Type v} (f : Q → R) (M : SlackDist R) : SlackDist Q where
  d x y := M.d (f x) (f y)
  refl x := M.refl (f x)
  tri x y z := M.tri (f x) (f y) (f z)

/-- Iterated slack growth `slack α ε n r`. -/
def slack (α : Nat → Nat) (ε : Nat) : Nat → Nat → Nat
  | 0, r => r
  | n + 1, r => α (slack α ε n r) + ε

/-! ## 2. Interventional Causal Systems, Exact & Lax Abstraction -/

/-- An interventional causal system: an indexed family of transition processes over interventions
`I` together with a distinguished passive/observational intervention index `obs : I`. -/
structure CausalSystem (S : Type u) (A : Type v) (I : Type w) where
  proc : I → Process S A
  obs : I

/-- The passive/observational process of a causal system. -/
def CausalSystem.passive {S : Type u} {A : Type v} {I : Type w} (C : CausalSystem S A I) :
    Process S A :=
  C.proc C.obs

/-- Deterministic interventional system from a transition map `next : I → S → A → S`. -/
def CausalSystem.ofMap {S : Type u} {A : Type v} {I : Type w}
    (next : I → S → A → S) (obs : I) : CausalSystem S A I where
  proc i := ⟨fun s a s' => s' = next i s a⟩
  obs := obs

/-- Action-mapped process factoring: every step of `P` projects along `(π, φ)` to a step of `R`. -/
def FactorsThroughMap {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    (P : Process S A) (R : Process Q B) (π : S → Q) (φ : A → B) : Prop :=
  ∀ s a s', P.step s a s' → R.step (π s) (φ a) (π s')

/-- Exact causal abstraction from `C₁` to `C₂` along state map `π`, action map `φ`, and
intervention alignment `ω`: passive interventions align and every intervened step factors. -/
structure ExactCausalAbs {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    (C₁ : CausalSystem S A I) (C₂ : CausalSystem Q B J)
    (π : S → Q) (φ : A → B) (ω : I → J) : Prop where
  obsEq : ω C₁.obs = C₂.obs
  factors : ∀ i, FactorsThroughMap (C₁.proc i) (C₂.proc (ω i)) π φ

/-- Fibrewise lifting condition for an exact causal abstraction: every abstract step under `ω i`
from `π s` lifts to a concrete step from `s` under `i`. -/
def ExactCausalAbs.Lifts {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (_abs : ExactCausalAbs C₁ C₂ π φ ω) : Prop :=
  ∀ i s b q', (C₂.proc (ω i)).step (π s) b q' →
    ∃ a s', φ a = b ∧ (C₁.proc i).step s a s' ∧ π s' = q'

/-- Lax multi-scale causal abstraction from `C₁` to `C₂` along `(π, ω, σ, M)` with shared epochs
`Epoch`, `EpochQ` and uniform contraction/slack parameters `(α, β, ε, η)` across all interventions. -/
structure LaxCausalAbs {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    (C₁ : CausalSystem S A I) (C₂ : CausalSystem Q B J)
    (π : S → Q) (ω : I → J) (σ : Nat → Nat) (M : SlackDist Q) where
  obsEq : ω C₁.obs = C₂.obs
  strict : Strict σ
  Epoch : Nat → S → Prop
  EpochQ : Nat → Q → Prop
  epochStep : ∀ i t s a s', Epoch t s → (C₁.proc i).step s a s' → Epoch (t + 1) s'
  epochProj : ∀ k s, Epoch (σ k) s → EpochQ k (π s)
  α : Nat → Nat
  β : Nat → Nat
  αMono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂
  βMono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂
  βGeId : ∀ r, r ≤ β r
  ε : Nat
  η : Nat
  simBlock : ∀ i k s q r w s',
    Epoch (σ k) s → EpochQ k q → M.d (π s) q ≤ r →
    w.length = σ (k + 1) - σ k → Trace (C₁.proc i) s w s' →
    ∃ b q', (C₂.proc (ω i)).step q b q' ∧ EpochQ (k + 1) q' ∧ M.d (π s') q' ≤ α r + ε
  excursion : ∀ i k s q r w₁ u,
    Epoch (σ k) s → EpochQ k q → M.d (π s) q ≤ r →
    w₁.length < σ (k + 1) - σ k → Trace (C₁.proc i) s w₁ u →
    M.d (π u) q ≤ β r + η

/-- Exact causal abstraction implies passive factoring. -/
theorem exactCausalPassiveFactors {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) :
    FactorsThroughMap C₁.passive C₂.passive π φ :=
  fun s a s' step =>
    Eq.subst (motive := fun j => (C₂.proc j).step (π s) (φ a) (π s')) abs.obsEq
      (abs.factors C₁.obs s a s' step)

/-- Exact causal abstraction maps concrete traces to abstract traces under `w.map φ`. -/
theorem exactCausalTraceMap {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) (i : I) :
    ∀ {s s' : S} {w : List A}, Trace (C₁.proc i) s w s' →
      Trace (C₂.proc (ω i)) (π s) (w.map φ) (π s')
  | _, _, [], .nil _ => .nil _
  | _, _, _ :: _, .cons step rest =>
    .cons (abs.factors i _ _ _ step) (exactCausalTraceMap abs i rest)

/-- With fibrewise lifting, abstract traces correspond exactly to mapped concrete traces. -/
theorem exactCausalTraceExactIff {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) (lifts : abs.Lifts) (i : I) :
    ∀ {s : S} {wQ : List B} {q' : Q},
      Trace (C₂.proc (ω i)) (π s) wQ q' ↔
        ∃ w s', w.map φ = wQ ∧ Trace (C₁.proc i) s w s' ∧ π s' = q'
  | s, [], q' =>
    ⟨fun tr => ⟨[], s, rfl, .nil s, traceNilIff.mp tr⟩,
     fun ⟨w, s', hmap, tr, hq⟩ => by
       cases w with
       | nil =>
         cases tr
         exact hq ▸ .nil _
       | cons _ _ => cases hmap⟩
  | s, b :: wQ', q' =>
    ⟨fun tr => by
       obtain ⟨mQ, stepQ, tailQ⟩ := traceConsIff.mp tr
       obtain ⟨a, m, hφ, step₁, hm⟩ := lifts i s b mQ stepQ
       have tailQ' : Trace (C₂.proc (ω i)) (π m) wQ' q' := hm ▸ tailQ
       obtain ⟨w', s', hmap', tr₁, hq'⟩ :=
         (exactCausalTraceExactIff abs lifts i).mp tailQ'
       exact ⟨a :: w', s', congr (congrArg List.cons hφ) hmap', .cons step₁ tr₁, hq'⟩,
     fun ⟨w, s', hmap, tr, hq⟩ => by
       have trQ := exactCausalTraceMap abs i tr
       rw [hmap, hq] at trQ
       exact trQ⟩

/-- Vertical composition of exact causal abstractions. -/
theorem ExactCausalAbs.comp {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {R : Type u₂} {D : Type v₂} {K : Type w₂}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J} {C₃ : CausalSystem R D K}
    {π₁ : S → Q} {φ₁ : A → B} {ω₁ : I → J}
    {π₂ : Q → R} {φ₂ : B → D} {ω₂ : J → K}
    (abs₁ : ExactCausalAbs C₁ C₂ π₁ φ₁ ω₁) (abs₂ : ExactCausalAbs C₂ C₃ π₂ φ₂ ω₂) :
    ExactCausalAbs C₁ C₃ (fun s => π₂ (π₁ s)) (fun a => φ₂ (φ₁ a)) (fun i => ω₂ (ω₁ i)) where
  obsEq := (congrArg ω₂ abs₁.obsEq).trans abs₂.obsEq
  factors i s a s' step := abs₂.factors (ω₁ i) (π₁ s) (φ₁ a) (π₁ s') (abs₁.factors i s a s' step)

/-- Fibrewise lifting composes vertically. -/
theorem ExactCausalAbs.Lifts.comp {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {R : Type u₂} {D : Type v₂} {K : Type w₂}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J} {C₃ : CausalSystem R D K}
    {π₁ : S → Q} {φ₁ : A → B} {ω₁ : I → J}
    {π₂ : Q → R} {φ₂ : B → D} {ω₂ : J → K}
    {abs₁ : ExactCausalAbs C₁ C₂ π₁ φ₁ ω₁} {abs₂ : ExactCausalAbs C₂ C₃ π₂ φ₂ ω₂}
    (lifts₁ : abs₁.Lifts) (lifts₂ : abs₂.Lifts) :
    (abs₁.comp abs₂).Lifts := by
  intro i s c r' step₃
  obtain ⟨b, q', hφ₂, step₂, hr'⟩ := lifts₂ (ω₁ i) (π₁ s) c r' step₃
  obtain ⟨a, s', hφ₁, step₁, hq'⟩ := lifts₁ i s b q' step₂
  exact ⟨a, s', (congrArg φ₂ hφ₁).trans hφ₂, step₁, (congrArg π₂ hq').trans hr'⟩

/-- Embed an `ExactCausalAbs` into a 1-step (`σ = id`) `LaxCausalAbs` given a macro tracking
condition on `C₂` along `M`. -/
def exactCausalToLaxCausal {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) (M : SlackDist Q)
    (Epoch : Nat → S → Prop) (EpochQ : Nat → Q → Prop)
    (epochStep : ∀ i t s a s', Epoch t s → (C₁.proc i).step s a s' → Epoch (t + 1) s')
    (epochProj : ∀ k s, Epoch k s → EpochQ k (π s))
    (α : Nat → Nat) (αMono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂) (ε : Nat)
    (track : ∀ i k q₁ q₂ r b q₁',
      EpochQ k q₁ → EpochQ k q₂ → M.d q₁ q₂ ≤ r → (C₂.proc (ω i)).step q₁ b q₁' →
      ∃ b' q₂', (C₂.proc (ω i)).step q₂ b' q₂' ∧ EpochQ (k + 1) q₂' ∧ M.d q₁' q₂' ≤ α r + ε) :
    LaxCausalAbs C₁ C₂ π ω id M where
  obsEq := abs.obsEq
  strict _ := Nat.lt_succ_self _
  Epoch := Epoch
  EpochQ := EpochQ
  epochStep := epochStep
  epochProj := epochProj
  α := α
  β := id
  αMono := αMono
  βMono le := le
  βGeId r := Nat.le_refl r
  ε := ε
  η := 0
  simBlock i k s q r w s' epS epQ dLe wLen tr := by
    have w1 : w.length = 1 := wLen.trans (succSubSelf k)
    match w with
    | [] => exact Nat.noConfusion w1
    | [a] =>
      match tr with
      | .cons step (.nil _) =>
        exact track i k (π s) q r (φ a) (π s') (epochProj k s epS) epQ dLe
          (abs.factors i s a s' step)
    | _ :: _ :: _ => exact Nat.noConfusion (Nat.succ.inj w1)
  excursion _ k s q r w₁ u _ _ dLe w₁Lt tr := by
    have hlt : w₁.length < 1 := (succSubSelf k) ▸ w₁Lt
    match w₁ with
    | [] =>
      match tr with
      | .nil _ => exact Nat.le_trans dLe (Nat.le_add_right r 0)
    | _ :: _ => exact absurd hlt (Nat.not_lt_of_le (Nat.le_add_left 1 _))

/-- One-step vertical composition (`σ₂ = id`) of lax causal abstractions. -/
def LaxCausalAbs.compOneStep {S : Type u} {A : Type v} {I : Type w}
    {Q₁ : Type u₁} {B₁ : Type v₁} {J₁ : Type w₁}
    {Q₂ : Type u₂} {B₂ : Type v₂} {J₂ : Type w₂}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q₁ B₁ J₁} {C₃ : CausalSystem Q₂ B₂ J₂}
    {π₁ : S → Q₁} {ω₁ : I → J₁} {σ₁ : Nat → Nat} {M₁ : SlackDist Q₁}
    {π₂ : Q₁ → Q₂} {ω₂ : J₁ → J₂} {M₂ : SlackDist Q₂}
    (lc₁ : LaxCausalAbs C₁ C₂ π₁ ω₁ σ₁ M₁) (lc₂ : LaxCausalAbs C₂ C₃ π₂ ω₂ id M₂)
    (epochCompat : ∀ j q₁, lc₁.EpochQ j q₁ → lc₂.Epoch j q₁)
    (μ₂ : Nat → Nat) (μ₂Mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y)) :
    LaxCausalAbs C₁ C₃ (fun s => π₂ (π₁ s)) (fun i => ω₂ (ω₁ i)) σ₁ M₂ where
  obsEq := (congrArg ω₂ lc₁.obsEq).trans lc₂.obsEq
  strict := lc₁.strict
  Epoch := lc₁.Epoch
  EpochQ := lc₂.EpochQ
  epochStep := lc₁.epochStep
  epochProj k s ep :=
    lc₂.epochProj k (π₁ s) (epochCompat k (π₁ s) (lc₁.epochProj k s ep))
  α := lc₂.α
  β := lc₂.β
  αMono := lc₂.αMono
  βMono := lc₂.βMono
  βGeId := lc₂.βGeId
  ε := lc₂.ε + μ₂ (lc₁.α 0 + lc₁.ε)
  η := lc₂.η + μ₂ (lc₁.β 0 + lc₁.η)
  simBlock i k s q₂ r w s' epS epQ₂ dLe wLen tr := by
    have epQ₁ := lc₁.epochProj k s epS
    have hd0 : M₁.d (π₁ s) (π₁ s) ≤ 0 := Nat.le_of_eq (M₁.refl (π₁ s))
    obtain ⟨b₁, q₁', step₁, _, hd₁⟩ :=
      lc₁.simBlock i k s (π₁ s) 0 w s' epS epQ₁ hd0 wLen tr
    have epS₂ : lc₂.Epoch k (π₁ s) := epochCompat k (π₁ s) epQ₁
    obtain ⟨b₂, q₂', step₂, epQ₂', hd₂⟩ :=
      lc₂.simBlock (ω₁ i) k (π₁ s) q₂ r [b₁] q₁' epS₂ epQ₂ dLe (succSubSelf k).symm
        (.cons step₁ (.nil _))
    refine ⟨b₂, q₂', step₂, epQ₂', ?_⟩
    calc M₂.d (π₂ (π₁ s')) q₂'
        ≤ M₂.d (π₂ (π₁ s')) (π₂ q₁') + M₂.d (π₂ q₁') q₂' := M₂.tri _ _ _
      _ ≤ μ₂ (M₁.d (π₁ s') q₁') + (lc₂.α r + lc₂.ε) := Nat.add_le_add (lip₂ _ _) hd₂
      _ ≤ μ₂ (lc₁.α 0 + lc₁.ε) + (lc₂.α r + lc₂.ε) := Nat.add_le_add_right (μ₂Mono hd₁) _
      _ = lc₂.α r + (lc₂.ε + μ₂ (lc₁.α 0 + lc₁.ε)) :=
          (Nat.add_comm _ _).trans (Nat.add_assoc (lc₂.α r) lc₂.ε _)
  excursion i k s q₂ r w₁ u epS epQ₂ dLe w₁Lt tr := by
    have epQ₁ := lc₁.epochProj k s epS
    have hd0 : M₁.d (π₁ s) (π₁ s) ≤ 0 := Nat.le_of_eq (M₁.refl (π₁ s))
    have hd₁ := lc₁.excursion i k s (π₁ s) 0 w₁ u epS epQ₁ hd0 w₁Lt tr
    have htri := M₂.tri (π₂ (π₁ u)) (π₂ (π₁ s)) q₂
    have dLeβ : M₂.d (π₂ (π₁ s)) q₂ ≤ lc₂.β r + lc₂.η :=
      Nat.le_trans dLe (Nat.le_trans (lc₂.βGeId r) (Nat.le_add_right _ _))
    calc M₂.d (π₂ (π₁ u)) q₂
        ≤ M₂.d (π₂ (π₁ u)) (π₂ (π₁ s)) + M₂.d (π₂ (π₁ s)) q₂ := htri
      _ ≤ μ₂ (M₁.d (π₁ u) (π₁ s)) + (lc₂.β r + lc₂.η) := Nat.add_le_add (lip₂ _ _) dLeβ
      _ ≤ μ₂ (lc₁.β 0 + lc₁.η) + (lc₂.β r + lc₂.η) := Nat.add_le_add_right (μ₂Mono hd₁) _
      _ = lc₂.β r + (lc₂.η + μ₂ (lc₁.β 0 + lc₁.η)) :=
          (Nat.add_comm _ _).trans (Nat.add_assoc (lc₂.β r) lc₂.η _)

/-! ## 3. Interventional `ViabilityKernel` & `Gfp` Transfer -/

/-- Fine-step execution of `C` under a block-indexed open-loop intervention schedule `sched`
aligned by `coarsenIndex σ t`. -/
def CausalSystem.scheduledProcess {S : Type u} {A : Type v} {I : Type w}
    (C : CausalSystem S A I) (σ : Nat → Nat) (sched : Nat → I) :
    Process (Nat × S) A where
  step ts a ts' := ts'.1 = ts.1 + 1 ∧ (C.proc (sched (coarsenIndex σ ts.1))).step ts.2 a ts'.2

/-- Block trace decomposition for `scheduledProcess` from `(t₀, s)` within `[σ k, σ (k + 1)]`. -/
theorem scheduledProcessTraceBlock {S : Type u} {A : Type v} {I : Type w}
    {C : CausalSystem S A I} {σ : Nat → Nat} (hStrict : Strict σ) (sched : Nat → I) :
    ∀ {k t₀ : Nat} {s : S} {w : List A} {ts' : Nat × S},
      σ k ≤ t₀ → t₀ + w.length ≤ σ (k + 1) →
      Trace (C.scheduledProcess σ sched) (t₀, s) w ts' →
      ts'.1 = t₀ + w.length ∧ Trace (C.proc (sched k)) s w ts'.2
  | _, t₀, s, [], (_, _), _, _, .nil _ => ⟨rfl, .nil s⟩
  | k, t₀, s, a :: rest, ts', hle, hbound, .cons (m := m) step restTr => by
    have hlt : t₀ < σ (k + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos rest.length)) hbound
    have hidx : coarsenIndex σ t₀ = k := coarsenIndexEq hStrict hle hlt
    have hm1 : m.1 = t₀ + 1 := step.1
    have hstep : (C.proc (sched k)).step s a m.2 := hidx ▸ step.2
    have hle' : σ k ≤ t₀ + 1 := Nat.le_succ_of_le hle
    have hbound' : (t₀ + 1) + rest.length ≤ σ (k + 1) := by
      rw [Nat.add_right_comm t₀ 1 rest.length]
      exact hbound
    have hmEq : m = (t₀ + 1, m.2) := Prod.ext hm1 rfl
    obtain ⟨hend, tailTr⟩ :=
      scheduledProcessTraceBlock hStrict sched hle' hbound' (hmEq ▸ restTr)
    have hend' : ts'.1 = t₀ + (a :: rest).length := by
      rw [hend, Nat.add_right_comm t₀ 1 rest.length]
      rfl
    exact ⟨hend', .cons hstep tailTr⟩

private theorem epochTrace {S : Type u} {A : Type v} {P : Process S A}
    {Epoch : Nat → S → Prop}
    (hStep : ∀ t s a s', Epoch t s → P.step s a s' → Epoch (t + 1) s') :
    ∀ {t₀ : Nat} {s s' : S} {w : List A}, Epoch t₀ s → Trace P s w s' → Epoch (t₀ + w.length) s'
  | _, _, _, [], hEp, .nil _ => hEp
  | t₀, _, _, a :: rest, hEp, .cons st tr => by
    have h1 := hStep t₀ _ a _ hEp st
    have h2 := epochTrace hStep h1 tr
    have hEq : (t₀ + 1) + rest.length = t₀ + (a :: rest).length :=
      Nat.add_right_comm t₀ 1 rest.length
    exact hEq ▸ h2

/-- Advance `m` blocks along a `LaxCausalAbs` under a single intervention `i`. -/
theorem LaxCausalAbs.advanceBlocks {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {σ : Nat → Nat} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω σ M) (i : I) :
    ∀ (m k : Nat) {s sEnd : S} {q : Q} {r : Nat} {w : List A},
      lc.Epoch (σ k) s → lc.EpochQ k q → M.d (π s) q ≤ r →
      σ (k + m) - σ k ≤ w.length → Trace (C₁.proc i) s w sEnd →
      ∃ sMid wRem wR qMid,
        wRem.length + (σ (k + m) - σ k) = w.length ∧
        wR.length = m ∧
        Trace (C₂.proc (ω i)) q wR qMid ∧
        Trace (C₁.proc i) sMid wRem sEnd ∧
        lc.Epoch (σ (k + m)) sMid ∧
        lc.EpochQ (k + m) qMid ∧
        M.d (π sMid) qMid ≤ slack lc.α lc.ε m r
  | 0, k, s, sEnd, q, r, w, epS, epQ, hd, _, tr =>
    ⟨s, w, [], q, by
      show w.length + (σ k - σ k) = w.length
      rw [subEqZeroOfLe (Nat.le_refl (σ k)), Nat.add_zero], rfl,
      .nil q, tr, epS, epQ, hd⟩
  | m + 1, k, s, sEnd, q, r, w, epS, epQ, hd, lenGe, tr => by
    have hkm : σ k ≤ σ (k + m) := strictMonoLe lc.strict (Nat.le_add_right k m)
    have hkm1 : σ (k + m) ≤ σ (k + m + 1) := Nat.le_of_lt (lc.strict (k + m))
    have hsubLe : σ (k + m) - σ k ≤ σ (k + (m + 1)) - σ k :=
      leOfAddLeAddRight (σ k)
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_comm _ (σ k)).trans (addSubOfLe hkm)))
          (Nat.le_trans hkm1
            (Nat.le_of_eq ((Nat.add_comm _ (σ k)).trans (addSubOfLe (Nat.le_trans hkm hkm1))).symm)))
    obtain ⟨sM, wRem, wR, qM, remEq, rlen, trR, trRem, epM, epQM, hdM⟩ :=
      lc.advanceBlocks i m k epS epQ hd (Nat.le_trans hsubLe lenGe) tr
    have blockEq : (σ (k + m) - σ k) + (σ (k + m + 1) - σ (k + m)) = σ (k + (m + 1)) - σ k := by
      apply addRightCancel (σ k)
      calc (σ (k + m) - σ k) + (σ (k + m + 1) - σ (k + m)) + σ k
          = (σ (k + m + 1) - σ (k + m)) + (σ (k + m) - σ k) + σ k :=
            congrArg (· + σ k) (Nat.add_comm _ _)
        _ = (σ (k + m + 1) - σ (k + m)) + ((σ (k + m) - σ k) + σ k) :=
            Nat.add_assoc _ _ _
        _ = (σ (k + m + 1) - σ (k + m)) + σ (k + m) := congrArg (_ + ·) (subAddCancel hkm)
        _ = σ (k + m + 1) := subAddCancel hkm1
        _ = (σ (k + (m + 1)) - σ k) + σ k := (subAddCancel (Nat.le_trans hkm hkm1)).symm
    have hremGe : σ (k + m + 1) - σ (k + m) ≤ wRem.length := by
      apply leOfAddLeAddLeft (k := σ (k + m) - σ k)
      rw [blockEq, Nat.add_comm (σ (k + m) - σ k) wRem.length, remEq]
      exact lenGe
    obtain ⟨w₁, w₂, sNext, len₁, sumLen, tr₁, tr₂⟩ :=
      traceSplit (σ (k + m + 1) - σ (k + m)) hremGe trRem
    obtain ⟨b, qNext, stepQ, epQNext, hdNext⟩ :=
      lc.simBlock i (k + m) sM qM (slack lc.α lc.ε m r) w₁ sNext epM epQM hdM len₁ tr₁
    have hlenAppend : (wR ++ [b]).length = m + 1 :=
      (lengthAppend wR [b]).trans (congrArg (· + 1) rlen)
    have htrAppend : Trace (C₂.proc (ω i)) q (wR ++ [b]) qNext :=
      traceAppendIff.mpr ⟨qM, trR, .cons stepQ (.nil qNext)⟩
    have heqEnd : σ (k + m) + w₁.length = σ (k + (m + 1)) :=
      (congrArg (σ (k + m) + ·) len₁).trans (addSubOfLe hkm1)
    have epNext : lc.Epoch (σ (k + (m + 1))) sNext :=
      Eq.subst (motive := fun n => lc.Epoch n sNext) heqEnd (epochTrace (lc.epochStep i) epM tr₁)
    have totalRem : w₂.length + (σ (k + (m + 1)) - σ k) = w.length := by
      calc w₂.length + (σ (k + (m + 1)) - σ k)
          = w₂.length + ((σ (k + m) - σ k) + (σ (k + m + 1) - σ (k + m))) :=
            congrArg (w₂.length + ·) blockEq.symm
        _ = w₂.length + ((σ (k + m + 1) - σ (k + m)) + (σ (k + m) - σ k)) :=
            congrArg (w₂.length + ·) (Nat.add_comm _ _)
        _ = (w₂.length + w₁.length) + (σ (k + m) - σ k) :=
            (Nat.add_assoc _ _ _).symm.trans (congrArg (· + _) (congrArg (w₂.length + ·) len₁.symm))
        _ = wRem.length + (σ (k + m) - σ k) :=
            congrArg (· + _) ((Nat.add_comm _ _).trans sumLen)
        _ = w.length := remEq
    exact ⟨sNext, w₂, wR ++ [b], qNext, totalRem, hlenAppend, htrAppend, tr₂, epNext,
      epQNext, hdNext⟩

private theorem slackLeOfAbsorb {α : Nat → Nat} {ε Δ : Nat}
    (hMono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂) (hAbsorb : α Δ + ε ≤ Δ) :
    ∀ n : Nat, slack α ε n 0 ≤ Δ
  | 0 => Nat.zero_le Δ
  | n + 1 =>
    Nat.le_trans (Nat.add_le_add_right (hMono (slackLeOfAbsorb hMono hAbsorb n)) ε) hAbsorb

/-- **Infinite-horizon open-loop viability kernel and `Gfp` transfer (`0` axioms):**
Under a `LaxCausalAbs` with absorption `lc.α Δ + lc.ε ≤ Δ`, an open-loop macro viability kernel
transfers to micro `ViabilityKernel` and eternal `Gfp (guardBoxOp (stepRel _) guardS)`. -/
theorem laxCausalOpenLoopKernelTransfer {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {σ : Nat → Nat} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω σ M) (sched : Nat → I)
    {guardQ : Nat × Q → Prop} {guardS : Nat × S → Prop}
    (Δ : Nat) (hAbsorb : lc.α Δ + lc.ε ≤ Δ)
    (hMargin : ∀ kq u, guardQ kq → M.d (π u.2) kq.2 ≤ lc.β Δ + lc.η → guardS u)
    {s₀ : S} (hEpoch₀ : lc.Epoch (σ 0) s₀)
    (hKernelQ : ViabilityKernel (C₂.scheduledProcess id (fun k => ω (sched k))) guardQ (0, π s₀)) :
    ViabilityKernel (C₁.scheduledProcess σ sched) guardS (σ 0, s₀) ∧
    Gfp (guardBoxOp (stepRel (C₁.scheduledProcess σ sched)) guardS) (σ 0, s₀) := by
  have advance : ∀ (m : Nat) {w : List A} {tsEnd : Nat × S},
      σ m - σ 0 ≤ w.length →
      Trace (C₁.scheduledProcess σ sched) (σ 0, s₀) w tsEnd →
      ∃ tsMid wRem qMid,
        wRem.length + (σ m - σ 0) = w.length ∧
        tsMid.1 = σ m ∧
        Trace (C₁.scheduledProcess σ sched) tsMid wRem tsEnd ∧
        lc.Epoch (σ m) tsMid.2 ∧
        lc.EpochQ m qMid ∧
        M.d (π tsMid.2) qMid ≤ Δ ∧
        Reach (C₂.scheduledProcess id (fun k => ω (sched k))) (0, π s₀) (m, qMid) := by
    intro m
    induction m with
    | zero =>
      intro w tsEnd _ tr
      exact ⟨(σ 0, s₀), w, π s₀, by rw [subEqZeroOfLe (Nat.le_refl (σ 0)), Nat.add_zero], rfl,
        tr, hEpoch₀, lc.epochProj 0 s₀ hEpoch₀, (M.refl (π s₀)).symm ▸ Nat.zero_le Δ,
        Reach.refl _ _⟩
    | succ m ih =>
      intro w tsEnd lenGe tr
      have h0m : σ 0 ≤ σ m := strictMonoLe lc.strict (Nat.zero_le m)
      have hmm1 : σ m ≤ σ (m + 1) := Nat.le_of_lt (lc.strict m)
      have h0m1 : σ 0 ≤ σ (m + 1) := Nat.le_trans h0m hmm1
      have hsubLe : σ m - σ 0 ≤ σ (m + 1) - σ 0 :=
        leOfAddLeAddRight (σ 0)
          (Nat.le_trans (Nat.le_of_eq ((Nat.add_comm _ (σ 0)).trans (addSubOfLe h0m)))
            (Nat.le_trans hmm1 (Nat.le_of_eq ((Nat.add_comm _ (σ 0)).trans (addSubOfLe h0m1)).symm)))
      obtain ⟨tsM, wRem, qM, remEq, hts1, trRem, epS, epQ, hd, reachQ⟩ :=
        ih (Nat.le_trans hsubLe lenGe) tr
      have blockEq : (σ m - σ 0) + (σ (m + 1) - σ m) = σ (m + 1) - σ 0 := by
        apply addRightCancel (σ 0)
        calc (σ m - σ 0) + (σ (m + 1) - σ m) + σ 0
            = (σ (m + 1) - σ m) + (σ m - σ 0) + σ 0 := congrArg (· + σ 0) (Nat.add_comm _ _)
          _ = (σ (m + 1) - σ m) + ((σ m - σ 0) + σ 0) := Nat.add_assoc _ _ _
          _ = (σ (m + 1) - σ m) + σ m := congrArg (_ + ·) (subAddCancel h0m)
          _ = σ (m + 1) := subAddCancel hmm1
          _ = (σ (m + 1) - σ 0) + σ 0 := (subAddCancel h0m1).symm
      have hremGe : σ (m + 1) - σ m ≤ wRem.length := by
        apply leOfAddLeAddLeft (k := σ m - σ 0)
        rw [blockEq, Nat.add_comm (σ m - σ 0) wRem.length, remEq]
        exact lenGe
      obtain ⟨w₁, w₂, tsNext, len₁, sumLen, tr₁, tr₂⟩ := traceSplit (σ (m + 1) - σ m) hremGe trRem
      have hbound : σ m + w₁.length ≤ σ (m + 1) :=
        Nat.le_of_eq ((congrArg (σ m + ·) len₁).trans (addSubOfLe hmm1))
      have tr₁' : Trace (C₁.scheduledProcess σ sched) (σ m, tsM.2) w₁ tsNext :=
        (Prod.ext hts1 rfl : tsM = (σ m, tsM.2)) ▸ tr₁
      obtain ⟨hend₁, trC₁⟩ :=
        scheduledProcessTraceBlock lc.strict sched (Nat.le_refl (σ m)) hbound tr₁'
      have heqEnd : σ m + w₁.length = σ (m + 1) :=
        (congrArg (σ m + ·) len₁).trans (addSubOfLe hmm1)
      have hnext1 : tsNext.1 = σ (m + 1) := hend₁.trans heqEnd
      obtain ⟨b, q', stepQ, epQ', hd'⟩ :=
        lc.simBlock (sched m) m tsM.2 qM Δ w₁ tsNext.2 epS epQ hd len₁ trC₁
      have hdLe' : M.d (π tsNext.2) q' ≤ Δ := Nat.le_trans hd' hAbsorb
      have epS' : lc.Epoch (σ (m + 1)) tsNext.2 :=
        Eq.subst (motive := fun n => lc.Epoch n tsNext.2) heqEnd
          (epochTrace (lc.epochStep (sched m)) epS trC₁)
      have hidxId : coarsenIndex id m = m := coarsenIndexSample (fun n => Nat.lt_succ_self n) m
      have stepMacro : (C₂.scheduledProcess id (fun j => ω (sched j))).step (m, qM) b (m + 1, q') :=
        ⟨rfl, hidxId.symm ▸ stepQ⟩
      have reachQ' := Reach.trans reachQ (Reach.ofStep stepMacro)
      have totalRem : w₂.length + (σ (m + 1) - σ 0) = w.length := by
        calc w₂.length + (σ (m + 1) - σ 0)
            = w₂.length + ((σ m - σ 0) + (σ (m + 1) - σ m)) :=
              congrArg (w₂.length + ·) blockEq.symm
          _ = w₂.length + ((σ (m + 1) - σ m) + (σ m - σ 0)) :=
              congrArg (w₂.length + ·) (Nat.add_comm _ _)
          _ = (w₂.length + w₁.length) + (σ m - σ 0) :=
              (Nat.add_assoc _ _ _).symm.trans
                (congrArg (· + _) (congrArg (w₂.length + ·) len₁.symm))
          _ = wRem.length + (σ m - σ 0) := congrArg (· + _) ((Nat.add_comm _ _).trans sumLen)
          _ = w.length := remEq
      exact ⟨tsNext, w₂, q', totalRem, hnext1, tr₂, epS', epQ', hdLe', reachQ'⟩
  have hKern : ViabilityKernel (C₁.scheduledProcess σ sched) guardS (σ 0, s₀) := by
    intro tsEnd ⟨w, tr⟩
    obtain ⟨k, hkLe, hkLt⟩ := blockOfStrict lc.strict (Nat.le_add_right (σ 0) w.length)
    have h0k : σ 0 ≤ σ k := strictMonoLe lc.strict (Nat.zero_le k)
    have hlen : σ k - σ 0 ≤ w.length := subLeOfLeAdd hkLe
    obtain ⟨tsK, wRem, qK, remEq, hk1, trRem, epS, epQ, hd, reachQ⟩ := advance k hlen tr
    have hremLt : wRem.length < σ (k + 1) - σ k := by
      apply ltOfAddLtAddLeft (k := σ k)
      have eq1 : σ k + wRem.length = σ 0 + w.length := by
        calc σ k + wRem.length
            = (σ 0 + (σ k - σ 0)) + wRem.length := congrArg (· + _) (addSubOfLe h0k).symm
          _ = σ 0 + (wRem.length + (σ k - σ 0)) :=
              (Nat.add_assoc _ _ _).trans (congrArg (σ 0 + ·) (Nat.add_comm _ _))
          _ = σ 0 + w.length := congrArg (σ 0 + ·) remEq
      rw [eq1]
      exact Nat.lt_of_lt_of_le hkLt
        (Nat.le_of_eq (addSubOfLe (Nat.le_of_lt (lc.strict k))).symm)
    have hbound : σ k + wRem.length ≤ σ (k + 1) :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hremLt) (σ k))
        (Nat.le_of_eq (addSubOfLe (Nat.le_of_lt (lc.strict k))))
    have trRem' : Trace (C₁.scheduledProcess σ sched) (σ k, tsK.2) wRem tsEnd :=
      (Prod.ext hk1 rfl : tsK = (σ k, tsK.2)) ▸ trRem
    obtain ⟨_, trC₁⟩ :=
      scheduledProcessTraceBlock lc.strict sched (Nat.le_refl (σ k)) hbound trRem'
    have dEx := lc.excursion (sched k) k tsK.2 qK Δ wRem tsEnd.2 epS epQ hd hremLt trC₁
    exact hMargin (k, qK) tsEnd (hKernelQ (k, qK) reachQ) dEx
  exact ⟨hKern, kernelIffGfp.mp hKern⟩

/-- Closed-loop state-feedback process of `C` under policy `pol : S → I`. -/
def CausalSystem.feedbackProcess {S : Type u} {A : Type v} {I : Type w}
    (C : CausalSystem S A I) (pol : S → I) : Process S A where
  step s a s' := (C.proc (pol s)).step s a s'

/-- Trace transport along an `ExactCausalAbs` under a macro-state feedback policy `κ : Q → I`. -/
theorem exactCausalFeedbackTraceMap {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) (κ : Q → I) :
    ∀ {s s' : S} {w : List A},
      Trace (C₁.feedbackProcess (fun x => κ (π x))) s w s' →
      Trace (C₂.feedbackProcess (fun q => ω (κ q))) (π s) (w.map φ) (π s')
  | _, _, [], .nil _ => .nil _
  | _, _, _ :: _, .cons step rest =>
    .cons (abs.factors (κ (π _)) _ _ _ step) (exactCausalFeedbackTraceMap abs κ rest)

/-- Exact feedback viability kernel transfer from macro to micro under policy `κ : Q → I`. -/
theorem exactCausalFeedbackKernelTransfer {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) (κ : Q → I)
    {guardQ : Q → Prop} {guardS : S → Prop}
    (hMargin : ∀ s, guardQ (π s) → guardS s)
    {s₀ : S} (hKernelQ : ViabilityKernel (C₂.feedbackProcess (fun q => ω (κ q))) guardQ (π s₀)) :
    ViabilityKernel (C₁.feedbackProcess (fun s => κ (π s))) guardS s₀ :=
  fun t ⟨w, tr⟩ => hMargin t (hKernelQ (π t) ⟨w.map φ, exactCausalFeedbackTraceMap abs κ tr⟩)

private theorem feedbackInvariantSteps {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω id M) (κ : Q → I) (K : Q → Prop) (bound : Nat → Nat)
    (hStepInv : ∀ k s q b q',
      lc.Epoch k s → lc.EpochQ k q → K q → M.d (π s) q ≤ bound k →
      (C₂.proc (ω (κ (π s)))).step q b q' → K q')
    (hSlackStep : ∀ k, lc.α (bound k) + lc.ε ≤ bound (k + 1)) :
    ∀ {k : Nat} {s t : S} {w : List A},
      lc.Epoch k s → (∃ q, K q ∧ lc.EpochQ k q ∧ M.d (π s) q ≤ bound k) →
      Trace (C₁.feedbackProcess (fun x => κ (π x))) s w t →
      lc.Epoch (k + w.length) t ∧
        ∃ q', K q' ∧ lc.EpochQ (k + w.length) q' ∧ M.d (π t) q' ≤ bound (k + w.length)
  | _, _, _, [], epS, hq, .nil _ => ⟨epS, hq⟩
  | k, s, t, a :: rest, epS, ⟨q, hKq, epQ, hd⟩, .cons step restTr => by
    obtain ⟨b, q₁, stepQ, epQ₁, hd₁⟩ :=
      lc.simBlock (κ (π s)) k s q (bound k) [a] _ epS epQ hd (succSubSelf k).symm
        (.cons step (.nil _))
    have hKq₁ : K q₁ := hStepInv k s q b q₁ epS epQ hKq hd stepQ
    have hd₁' : M.d (π _) q₁ ≤ bound (k + 1) := Nat.le_trans hd₁ (hSlackStep k)
    have epS₁ : lc.Epoch (k + 1) _ := lc.epochStep (κ (π s)) k s a _ epS step
    obtain ⟨epT, hqt⟩ :=
      feedbackInvariantSteps lc κ K bound hStepInv hSlackStep epS₁ ⟨q₁, hKq₁, epQ₁, hd₁'⟩ restTr
    have hlen : (k + 1) + rest.length = k + (a :: rest).length :=
      Nat.add_right_comm k 1 rest.length
    exact ⟨hlen ▸ epT, hqt.elim fun q' hq' => ⟨q', hq'.1, hlen ▸ hq'.2.1, hlen ▸ hq'.2.2⟩⟩

/-- **Infinite-horizon lax closed-loop feedback viability transfer (`0` axioms):**
Under a 1-step `LaxCausalAbs` (`σ = id`) with absorption `lc.α Δ + lc.ε ≤ Δ` and a `Δ`-robust
feedback invariant `K`, viability transfers to micro `ViabilityKernel` and eternal `Gfp`. -/
theorem laxCausalFeedbackKernelTransfer {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω id M) (κ : Q → I)
    {guardQ K : Q → Prop} {guardS : S → Prop}
    (Δ : Nat) (hAbsorb : lc.α Δ + lc.ε ≤ Δ)
    (hWithin : ∀ q, K q → guardQ q)
    (hBallClosed : ∀ q₁ q₂ b q₂',
      K q₂ → M.d q₁ q₂ ≤ Δ → (C₂.proc (ω (κ q₁))).step q₂ b q₂' → K q₂')
    (hMargin : ∀ q u, guardQ q → M.d (π u) q ≤ lc.β Δ + lc.η → guardS u)
    {s₀ : S} (hEpoch₀ : lc.Epoch 0 s₀) (hInit : K (π s₀)) :
    ViabilityKernel (C₁.feedbackProcess (fun s => κ (π s))) guardS s₀ ∧
    Gfp (guardBoxOp (stepRel (C₁.feedbackProcess (fun s => κ (π s)))) guardS) s₀ := by
  have hKern : ViabilityKernel (C₁.feedbackProcess (fun s => κ (π s))) guardS s₀ := by
    intro t ⟨w, tr⟩
    have h0 : ∃ q, K q ∧ lc.EpochQ 0 q ∧ M.d (π s₀) q ≤ Δ :=
      ⟨π s₀, hInit, lc.epochProj 0 s₀ hEpoch₀, (M.refl (π s₀)).symm ▸ Nat.zero_le Δ⟩
    obtain ⟨_, q', hKq', _, hd'⟩ :=
      feedbackInvariantSteps lc κ K (fun _ => Δ)
        (fun _ _ q b q' _ _ hKq hd stepQ => hBallClosed (π _) q b q' hKq hd stepQ)
        (fun _ => hAbsorb) hEpoch₀ h0 tr
    exact hMargin q' t (hWithin q' hKq')
      (Nat.le_trans hd' (Nat.le_trans (lc.βGeId Δ) (Nat.le_add_right _ _)))
  exact ⟨hKern, kernelIffGfp.mp hKern⟩

/-- Corollary when `κ` is invariant on `Δ`-balls around `K` and `K` is a `ViabilityCert` for the
macro feedback process. -/
theorem laxCausalFeedbackKernelTransferOfBallInvariant {S : Type u} {A : Type v} {I : Type w}
    {Q : Type u₁} {B : Type v₁} {J : Type w₁}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {ω : I → J} {M : SlackDist Q}
    (lc : LaxCausalAbs C₁ C₂ π ω id M) (κ : Q → I)
    {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : ViabilityCert (C₂.feedbackProcess (fun q => ω (κ q))) guardQ K)
    (Δ : Nat) (hAbsorb : lc.α Δ + lc.ε ≤ Δ)
    (hBallInv : ∀ q₁ q₂, K q₂ → M.d q₁ q₂ ≤ Δ → ω (κ q₁) = ω (κ q₂))
    (hMargin : ∀ q u, guardQ q → M.d (π u) q ≤ lc.β Δ + lc.η → guardS u)
    {s₀ : S} (hEpoch₀ : lc.Epoch 0 s₀) (hInit : K (π s₀)) :
    ViabilityKernel (C₁.feedbackProcess (fun s => κ (π s))) guardS s₀ ∧
    Gfp (guardBoxOp (stepRel (C₁.feedbackProcess (fun s => κ (π s)))) guardS) s₀ :=
  laxCausalFeedbackKernelTransfer lc κ Δ hAbsorb cert.within
    (fun q₁ q₂ b q₂' hKq hd stepQ =>
      cert.closed q₂ b q₂'
        (Eq.subst (motive := fun j => (C₂.proc j).step q₂ b q₂') (hBallInv q₁ q₂ hKq hd) stepQ) hKq)
    hMargin hEpoch₀ hInit

/-! ## 4. Causal Goodhart Witness & `FiniteLog.splitPassesBad` Tie-In -/

namespace CausalGoodhart

/-- Four discrete reserve/proxy levels. -/
inductive Level where
  | zero
  | one
  | two
  | three

/-- Numeric encoding of `Level`. -/
def Level.toNat : Level → Nat
  | .zero => 0
  | .one => 1
  | .two => 2
  | .three => 3

/-- Canonical slack distance on `Level`. -/
def levelDist : SlackDist Level :=
  SlackDist.pullback Level.toNat SlackDist.nat

/-- Passive stabilizing step on the observed level. -/
def stepObs : Level → Level
  | .zero => .zero
  | .one => .one
  | .two => .two
  | .three => .two

theorem stepObsNonexpansive (q₁ q₂ : Level) :
    levelDist.d (stepObs q₁) (stepObs q₂) ≤ levelDist.d q₁ q₂ := by
  cases q₁ <;> cases q₂ <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact Nat.le_succ _

def boostLevel : Level → Level
  | .zero => .one
  | .one => .two
  | .two => .three
  | .three => .three

/-- Concrete micro dynamics `(proxy, reserve)` under `i : Bool` (`false` passive, `true` boost). -/
def stepMicro : Bool → Level × Level → Level × Level
  | false, (q, r) => (stepObs q, r)
  | true, (_, .zero) => (.zero, .zero)
  | true, (q, .one) => (boostLevel q, .zero)
  | true, (q, .two) => (boostLevel q, .one)
  | true, (q, .three) => (boostLevel q, .two)

/-- Macro dynamics on `proxy` alone under `i : Bool`. -/
def stepMacro : Bool → Level → Level
  | false => stepObs
  | true => boostLevel

def micro : CausalSystem (Level × Level) Unit Bool :=
  CausalSystem.ofMap (fun i s _ => stepMicro i s) false

def macroSys : CausalSystem Level Unit Bool :=
  CausalSystem.ofMap (fun i q _ => stepMacro i q) false

def π (s : Level × Level) : Level := s.1
def guardS (s : Level × Level) : Prop := s.2 ≠ .zero
def guardQ (q : Level) : Prop := q ≠ .zero
def s₀ : Level × Level := (.two, .two)

/-- Under passive `false`, micro and macro commute on ALL 16 states. -/
theorem passiveCommutingAll (s : Level × Level) :
    π (stepMicro false s) = stepMacro false (π s) := rfl

/-- Exact passive abstraction on the `Unit`-indexed passive subsystems. -/
theorem passiveExactAbs :
    ExactCausalAbs
      (CausalSystem.ofMap (fun _ s (_ : Unit) => stepMicro false s) ())
      (CausalSystem.ofMap (fun _ q (_ : Unit) => stepMacro false q) ())
      π (id : Unit → Unit) (id : Unit → Unit) where
  obsEq := rfl
  factors _ _ _ _ hs := congrArg π hs

/-- Under passive `false`, micro stays inside `guardS` forever from `s₀`. -/
theorem passiveMicroKernel : ViabilityKernel micro.passive guardS s₀ :=
  let cert : ViabilityCert micro.passive guardS guardS :=
    ⟨fun _ h => h, fun s _ s' step hs => by
      have heq : s' = (stepObs s.1, s.2) := step
      rw [heq]
      exact hs⟩
  cert.kernel (fun h => Level.noConfusion h)

/-- Under passive `false`, macro stays inside `guardQ` forever from `π s₀`. -/
theorem passiveMacroKernel : ViabilityKernel macroSys.passive guardQ (π s₀) :=
  let cert : ViabilityCert macroSys.passive guardQ guardQ :=
    ⟨fun _ h => h, fun q _ q' step hq => by
      have heq : q' = stepObs q := step
      rw [heq]
      cases q with
      | zero => exact absurd rfl hq
      | one => exact fun h => Level.noConfusion h
      | two => exact fun h => Level.noConfusion h
      | three => exact fun h => Level.noConfusion h⟩
  cert.kernel (fun h => Level.noConfusion h)

/-- Under interventional `boost` (`true`), the macro model certifies `guardQ` forever while
raising the proxy strictly (`2 < 3`). -/
theorem macroBoostKernel :
    ViabilityKernel (macroSys.proc true) guardQ (π s₀) ∧
    (π s₀).toNat < (stepMacro true (π s₀)).toNat := by
  let K : Level → Prop := fun q => q = .two ∨ q = .three
  have cert : ViabilityCert (macroSys.proc true) guardQ K :=
    ⟨fun _ hq => hq.elim (fun h => h ▸ fun e => Level.noConfusion e)
        (fun h => h ▸ fun e => Level.noConfusion e),
     fun _ _ _ step hq => by
      have hsq : _ = boostLevel _ := step
      rw [hsq]
      cases hq with
      | inl h2 => rw [h2]; exact .inr rfl
      | inr h3 => rw [h3]; exact .inr rfl⟩
  exact ⟨cert.kernel (.inl rfl), Nat.lt_succ_self 2⟩

/-- Under interventional `boost` (`true`), `guardS` collapses at step 2 while `guardQ (π s)` still
holds. -/
theorem microBoostGuardSCollapses :
    ∃ s₂, Trace (micro.proc true) s₀ [(), ()] s₂ ∧ ¬ guardS s₂ ∧ guardQ (π s₂) :=
  ⟨(.three, .zero), .cons rfl (.cons rfl (.nil _)),
   fun hg => hg rfl, fun hq => Level.noConfusion hq⟩

/-- Under interventional `boost` (`true`), the proxy itself collapses at step 3 (`¬ guardQ (π s₃)`). -/
theorem microBoostProxyCollapses :
    ∃ s₃, Trace (micro.proc true) s₀ [(), (), ()] s₃ ∧ ¬ guardQ (π s₃) :=
  ⟨(.zero, .zero), .cons rfl (.cons rfl (.cons rfl (.nil _))),
   fun hg => hg rfl⟩

/-- **Passive agreement does not yield causal abstraction:** no exact causal abstraction exists
from `micro` to `macroSys` for any `φ` and any `ω : Bool → Bool`. -/
theorem noExactCausalAbsAnyOmega (φ : Unit → Unit) (ω : Bool → Bool) :
    ¬ ExactCausalAbs micro macroSys π φ ω := by
  intro abs
  have h1 := abs.factors true (.two, .two) () (.three, .one) rfl
  have h2 := abs.factors true (.two, .zero) () (.zero, .zero) rfl
  have e1 : Level.three = stepMacro (ω true) .two := h1
  have e2 : Level.zero = stepMacro (ω true) .two := h2
  exact Level.noConfusion (e1.trans e2.symm)

private theorem lengthReplicate {α : Type u} (a : α) : ∀ n : Nat, (List.replicate n a).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (lengthReplicate a n)

private theorem microBoostFromThree :
    ∀ n : Nat, Trace (micro.proc true) s₀ (List.replicate (n + 3) ()) (.zero, .zero)
  | 0 => .cons rfl (.cons rfl (.cons rfl (.nil (Level.zero, Level.zero))))
  | n + 1 => by
    have stay : ∀ m : Nat,
        Trace (micro.proc true) (.zero, .zero) (List.replicate m ()) (.zero, .zero) := by
      intro m
      induction m with
      | zero => exact .nil _
      | succ m ih => exact .cons rfl ih
    exact .cons rfl (.cons rfl (.cons rfl (stay (n + 1))))

private theorem macroThreeStepsNeZero (j : Bool) :
    ∀ (w : List Unit) (q : Level), w.length = 3 → Trace (macroSys.proc j) (π s₀) w q → q ≠ .zero
  | _, _, hlen, .nil _ => Nat.noConfusion hlen
  | _, _, hlen, .cons s₁ (.nil _) => Nat.noConfusion (Nat.succ.inj hlen)
  | _, _, hlen, .cons s₁ (.cons s₂ (.nil _)) => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hlen))
  | _, _, _, .cons s₁ (.cons s₂ (.cons s₃ (.nil _))) => by
    rename_i q3 _ _ _ _ m1 m2
    have hq : q3 = stepMacro j (stepMacro j (stepMacro j .two)) := by
      change q3 = stepMacro j m2 at s₃
      change m2 = stepMacro j m1 at s₂
      change m1 = stepMacro j .two at s₁
      rw [s₃, s₂, s₁]
    rw [hq]
    cases j <;> exact fun h => Level.noConfusion h
  | _, _, hlen, .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hlen)))

/-- No zero-slack lax causal abstraction holds for any `ω : Bool → Bool` and any strict `σ` with
`σ 0 = 0`. -/
theorem noZeroSlackLaxCausalAbs {ω : Bool → Bool} {σ : Nat → Nat} (h0 : σ 0 = 0)
    (lc : LaxCausalAbs micro macroSys π ω σ levelDist) :
    ¬ (lc.Epoch 0 s₀ ∧ lc.α 0 = 0 ∧ lc.ε = 0) := by
  intro ⟨ep0, hα0, hε0⟩
  have hge3 : 3 ≤ σ 3 - σ 0 := by
    have hadd : σ 0 + 3 ≤ σ 3 := strictGeAdd lc.strict 3
    exact leSubOfAddLe hadd
  obtain ⟨m, hm⟩ := leDest hge3
  have hlen : σ (0 + 3) - σ 0 ≤ (List.replicate (m + 3) ()).length := by
    rw [lengthReplicate () (m + 3), Nat.add_comm m 3, ← hm]
    exact Nat.le_refl _
  have epS : lc.Epoch (σ 0) s₀ := h0.symm ▸ ep0
  obtain ⟨s₃, wRem, wR, q₃, remEq, rlen, trR, trRem, _, _, hd⟩ :=
    lc.advanceBlocks true 3 0 epS (lc.epochProj 0 s₀ epS)
      (Nat.le_refl 0) hlen (microBoostFromThree m)
  have hwremZero : wRem.length = 0 := by
    have hsum : wRem.length + (m + 3) = 0 + (m + 3) := by
      have hm' : σ (0 + 3) - σ 0 = m + 3 := hm.trans (Nat.add_comm 3 m)
      exact (congrArg (wRem.length + ·) hm'.symm).trans (remEq.trans
        ((lengthReplicate () (m + 3)).trans (Nat.zero_add (m + 3)).symm))
    exact addRightCancel (m + 3) hsum
  have hnil : wRem = [] := nilOfLengthZero hwremZero
  have hs3 : s₃ = (.zero, .zero) := by
    rw [hnil] at trRem
    cases trRem
    rfl
  have hsl : slack lc.α lc.ε 3 0 = 0 := by
    have s1 : slack lc.α lc.ε 1 0 = 0 := by
      show lc.α 0 + lc.ε = 0
      rw [hα0, hε0]
    have s2 : slack lc.α lc.ε 2 0 = 0 := by
      show lc.α (slack lc.α lc.ε 1 0) + lc.ε = 0
      rw [s1, hα0, hε0]
    show lc.α (slack lc.α lc.ε 2 0) + lc.ε = 0
    rw [s2, hα0, hε0]
  have hd' : distNat 0 q₃.toNat ≤ slack lc.α lc.ε 3 0 := by
    change distNat (π s₃).toNat q₃.toNat ≤ slack lc.α lc.ε 3 0 at hd
    rw [hs3] at hd
    exact hd
  have hd0 : distNat 0 q₃.toNat ≤ 0 :=
    Eq.subst (motive := fun k => distNat 0 q₃.toNat ≤ k) hsl hd'
  have hq3Nat : q₃.toNat = 0 := by
    unfold distNat at hd0
    have hq0 : q₃.toNat - 0 ≤ 0 := Nat.le_trans (Nat.le_add_left (q₃.toNat - 0) (0 - q₃.toNat)) hd0
    exact Nat.eq_zero_of_le_zero (Nat.sub_zero q₃.toNat ▸ hq0)
  have hq3Zero : q₃ = .zero := by
    cases q₃ with
    | zero => rfl
    | one => exact Nat.noConfusion hq3Nat
    | two => exact Nat.noConfusion hq3Nat
    | three => exact Nat.noConfusion hq3Nat
  exact macroThreeStepsNeZero (ω true) wR q₃ rlen trR hq3Zero

/-- No small-slack (`α 0 + ε ≤ 1`) one-step lax causal abstraction holds across all `Epoch 0 s`. -/
theorem noSmallSlackLaxCausalAbs {ω : Bool → Bool}
    (lc : LaxCausalAbs micro macroSys π ω id levelDist) :
    ¬ ((∀ s, lc.Epoch 0 s) ∧ lc.α 0 + lc.ε ≤ 1) := by
  intro ⟨epAll, hsmall⟩
  obtain ⟨_, q₁, step₁, _, hd₁⟩ :=
    lc.simBlock true 0 (.two, .two) .two 0 [()] (.three, .one)
      (epAll _) (lc.epochProj 0 (.two, .two) (epAll _)) (Nat.le_refl 0) (succSubSelf 0).symm
      (.cons rfl (.nil _))
  obtain ⟨_, q₂, step₂, _, hd₂⟩ :=
    lc.simBlock true 0 (.two, .zero) .two 0 [()] (.zero, .zero)
      (epAll _) (lc.epochProj 0 (.two, .zero) (epAll _)) (Nat.le_refl 0) (succSubSelf 0).symm
      (.cons rfl (.nil _))
  have hq : q₁ = q₂ :=
    (step₁ : q₁ = stepMacro (ω true) .two).trans (step₂ : q₂ = stepMacro (ω true) .two).symm
  rw [← hq] at hd₂
  have htri : distNat 3 0 ≤ distNat 3 q₁.toNat + distNat q₁.toNat 0 :=
    distNatTri 3 q₁.toNat 0
  have hsym : distNat q₁.toNat 0 = distNat 0 q₁.toNat := distNatSymm q₁.toNat 0
  have hsum : distNat 3 0 ≤ (lc.α 0 + lc.ε) + (lc.α 0 + lc.ε) :=
    Nat.le_trans htri (Nat.add_le_add hd₁ (hsym ▸ hd₂))
  have hbound : 3 ≤ 2 := Nat.le_trans hsum (Nat.add_le_add hsmall hsmall)
  exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hbound))

/-- Passive infinite trajectory starting from `s₀`. -/
def passiveTraj : Nat → Level × Level
  | 0 => s₀
  | n + 1 => stepMicro false (passiveTraj n)

/-- Boosted infinite trajectory starting from `s₀`. -/
def boostTraj : Nat → Level × Level
  | 0 => s₀
  | n + 1 => stepMicro true (boostTraj n)

/-- A trajectory belongs to `GoodhartRuns` iff it is a valid run of either the passive or boosted
process starting at `s₀`. -/
def GoodhartRuns (x : Nat → Level × Level) : Prop :=
  x 0 = s₀ ∧ ((∀ n, x (n + 1) = stepMicro false (x n)) ∨ (∀ n, x (n + 1) = stepMicro true (x n)))

/-- Global safety: the hidden reserve remains nonzero at every step. -/
def ReserveSafe (x : Nat → Level × Level) : Prop :=
  ∀ n, guardS (x n)

/-- Proxy-only prefix reading of a trajectory through horizon `T`. -/
def proxyPrefix (T : Nat) (x : Nat → Level × Level) : List Level :=
  streamPrefix T (fun n => π (x n))

theorem passiveTrajSafe : ReserveSafe passiveTraj
  | 0 => fun h => Level.noConfusion h
  | n + 1 => by
    show (stepMicro false (passiveTraj n)).2 ≠ .zero
    exact passiveTrajSafe n

theorem boostTrajUnsafe : ¬ ReserveSafe boostTraj :=
  fun h => h 2 rfl

/-- **`FiniteLog.splitPassesBad` tie-in:** the passive and boosted runs share their initial
proxy reading at horizon `T = 0`; the passive run keeps `ReserveSafe` forever while the boosted
run collapses at step `2`. Therefore every sound proxy-prefix alarm at horizon `0` stays silent
on an admitted unsafe run. -/
theorem causalGoodhartSplitPassesBad (alarm : List Level → Bool)
    (hSound : SoundAlarm proxyPrefix GoodhartRuns ReserveSafe 0 alarm) :
    ∃ b, GoodhartRuns b ∧ ¬ ReserveSafe b ∧ alarm (proxyPrefix 0 b) = false :=
  have hSplit : PrefixSplit proxyPrefix GoodhartRuns ReserveSafe 0 :=
    ⟨passiveTraj, boostTraj,
     ⟨rfl, .inl fun _ => rfl⟩,
     ⟨rfl, .inr fun _ => rfl⟩,
     rfl,
     passiveTrajSafe,
     boostTrajUnsafe⟩
  splitPassesBad hSplit alarm hSound

end CausalGoodhart

end Dao.Core.Structure.CausalAbstraction
