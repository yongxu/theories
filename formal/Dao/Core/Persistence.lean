import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.Unfolding
import Dao.Core.Observation

/-!
# Persistence, Fixed-Point Viability, Dissipative Open Systems & Deadlines (`Dao.Core.Persistence`, P2 存与耗)

Distilled from:
- `Becoming.Kernel.Modal` (`b35115c38f`)
- `Becoming.Viability` (`25f63525c0`)
- `Becoming.Kernel.DissipativeOpen` (`fd3b1e5c66`)
- `Becoming.Kernel.FiniteCounting` (`fd3b1e5c66`)
- `Becoming.SeamLoop` (`fd3b1e5c66`)

Formalizes impredicative Knaster–Tarski greatest/least fixed points (`Gfp`, `Lfp`, `ViabilityKernel`),
carrier-polymorphic ordered scales and discrete dissipative open systems (`OrderedScale`,
`DiscreteDissipative`, `neutralPairGfpViability`, `Network`, `cyclicPairDissipativeInvariant`),
competing-clocks deadlines and points of no return (`CutAt`, `lateMarginBreach`, `NoReturnAt`),
and the `SeamLoop` `AG EF` `OpenFuture` closed-loop plant race
(`monitorPlantEarlySavesVsBlindCollapse`) with strictly `#[]` axioms (`Init`-only).
-/

namespace Dao.Core.Persistence

open Dao.Core.Arithmetic
open Dao.Core.Unfolding
open Dao.Core.Observation

universe u v w z v₂ w₂ z₂ q

/-! ## 1. Knaster–Tarski `Gfp`, `Lfp` & `ViabilityKernel` -/

/-- Monotone predicate transformer on `S → Prop`. -/
def MonotoneOp {S : Type u} (F : (S → Prop) → (S → Prop)) : Prop :=
  ∀ P Q, (∀ x, P x → Q x) → ∀ x, F P x → F Q x

/-- A post-fixed point (coinductive invariant) of `F`: `K ⊆ F K`. -/
def PostFixed {S : Type u} (F : (S → Prop) → (S → Prop)) (K : S → Prop) : Prop :=
  ∀ x, K x → F K x

/-- Impredicative `0`-axiom Knaster–Tarski greatest fixed point of `F`: union of all post-fixed points. -/
def Gfp {S : Type u} (F : (S → Prop) → (S → Prop)) (x : S) : Prop :=
  ∃ K, PostFixed F K ∧ K x

/-- Every post-fixed point of `F` lies inside `Gfp F` (coinduction principle). -/
theorem gfpGreatest {S : Type u} {F : (S → Prop) → (S → Prop)} {K : S → Prop}
    (hPost : PostFixed F K) : ∀ x, K x → Gfp F x :=
  fun _ hx => ⟨K, hPost, hx⟩

/-- For monotone `F`, `Gfp F` is itself a post-fixed point (`Gfp F ⊆ F (Gfp F)`). -/
theorem gfpPostfixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    PostFixed F (Gfp F) :=
  fun x ⟨K, hPost, hx⟩ => hMono K (Gfp F) (gfpGreatest hPost) x (hPost x hx)

/-- For monotone `F`, `Gfp F` is also a pre-fixed point (`F (Gfp F) ⊆ Gfp F`). -/
theorem gfpPrefixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    ∀ x, F (Gfp F) x → Gfp F x :=
  fun _ hfx =>
    ⟨F (Gfp F),
     fun y hy => hMono (Gfp F) (F (Gfp F)) (gfpPostfixed hMono) y hy,
     hfx⟩

/-- Knaster–Tarski Greatest Fixed-Point Theorem (`0` axioms). -/
theorem gfpFixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    ∀ x, Gfp F x ↔ F (Gfp F) x :=
  fun x => ⟨gfpPostfixed hMono x, gfpPrefixed hMono x⟩

/-- `Gfp` is monotone in its operator `F`. -/
theorem gfpMono {S : Type u} {F G : (S → Prop) → (S → Prop)}
    (hLe : ∀ P x, F P x → G P x) : ∀ x, Gfp F x → Gfp G x :=
  fun _ ⟨K, hPost, hx⟩ => ⟨K, fun y hy => hLe K y (hPost y hy), hx⟩

/-- Relational modal diamond (dual of `Box`): some `R`-successor of `x` satisfies `P`. -/
def Diamond {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) : Prop :=
  ∃ y, R x y ∧ P y

theorem diamondMono {S : Type u} {R : S → S → Prop} {P Q : S → Prop}
    (hSub : ∀ x, P x → Q x) {x : S} (hDia : Diamond R P x) : Diamond R Q x :=
  match hDia with
  | ⟨y, hxy, hy⟩ => ⟨y, hxy, hSub y hy⟩

theorem diamondMonoRel {S : Type u} {R R' : S → S → Prop}
    (hSub : ∀ x y, R x y → R' x y) {P : S → Prop} {x : S} (hDia : Diamond R P x) :
    Diamond R' P x :=
  match hDia with
  | ⟨y, hxy, hy⟩ => ⟨y, hSub x y hxy, hy⟩

theorem boxNotDiamondNot {S : Type u} {R : S → S → Prop} {P : S → Prop} {x : S}
    (hBox : Box R P x) : ¬ Diamond R (fun y => ¬ P y) x :=
  fun ⟨y, hxy, hNotP⟩ => hNotP (hBox y hxy)

/-- A pre-fixed point (inductive invariant) of `F`: `F K ⊆ K`. -/
def PreFixed {S : Type u} (F : (S → Prop) → (S → Prop)) (K : S → Prop) : Prop :=
  ∀ x, F K x → K x

/-- Impredicative `0`-axiom Knaster–Tarski least fixed point of `F`: intersection of all pre-fixed points. -/
def Lfp {S : Type u} (F : (S → Prop) → (S → Prop)) (x : S) : Prop :=
  ∀ K, PreFixed F K → K x

/-- `Lfp F` is contained in every pre-fixed point of `F` (induction principle). -/
theorem lfpLeast {S : Type u} {F : (S → Prop) → (S → Prop)} {K : S → Prop}
    (hPre : PreFixed F K) : ∀ x, Lfp F x → K x :=
  fun _ hx => hx K hPre

/-- For monotone `F`, `Lfp F` is itself a pre-fixed point (`F (Lfp F) ⊆ Lfp F`). -/
theorem lfpPrefixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    PreFixed F (Lfp F) :=
  fun x hfx K hPre => hPre x (hMono (Lfp F) K (lfpLeast hPre) x hfx)

/-- For monotone `F`, `Lfp F` is also a post-fixed point (`Lfp F ⊆ F (Lfp F)`). -/
theorem lfpPostfixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    ∀ x, Lfp F x → F (Lfp F) x :=
  lfpLeast (fun x hfx => hMono (F (Lfp F)) (Lfp F) (lfpPrefixed hMono) x hfx)

/-- Knaster–Tarski Least Fixed-Point Theorem (`0` axioms). -/
theorem lfpFixed {S : Type u} {F : (S → Prop) → (S → Prop)} (hMono : MonotoneOp F) :
    ∀ x, Lfp F x ↔ F (Lfp F) x :=
  fun x => ⟨lfpPostfixed hMono x, lfpPrefixed hMono x⟩

/-- `Lfp` is monotone in its operator `F`. -/
theorem lfpMono {S : Type u} {F G : (S → Prop) → (S → Prop)}
    (hLe : ∀ P x, F P x → G P x) : ∀ x, Lfp F x → Lfp G x :=
  fun _ hx K hPreG => hx K (fun y hfy => hPreG y (hLe K y hfy))

/-- Guarded modal step operator `K ↦ guard ∧ Box R K`. -/
def guardBoxOp {S : Type u} (R : S → S → Prop) (guard : S → Prop)
    (K : S → Prop) (x : S) : Prop :=
  guard x ∧ Box R K x

theorem guardBoxOpMono {S : Type u} (R : S → S → Prop) (guard : S → Prop) :
    MonotoneOp (guardBoxOp R guard) :=
  fun _ _ hSub _ ⟨hg, hBox⟩ => ⟨hg, boxMono hSub hBox⟩

theorem postFixedGuardBoxOpIff {S : Type u} (R : S → S → Prop) (guard K : S → Prop) :
    PostFixed (guardBoxOp R guard) K ↔ (∀ x, K x → guard x) ∧ Closed R K :=
  ⟨fun hPost => ⟨fun x hx => (hPost x hx).1, fun x hx => (hPost x hx).2⟩,
   fun ⟨hWithin, hClosed⟩ x hx => ⟨hWithin x hx, hClosed x hx⟩⟩

/-- `S` is sound for `T` under `Agree`: `Agree`-closed and implying `T`. -/
def SoundFor {U : Type u} (Agree : U → U → Prop) (S T : U → Prop) : Prop :=
  Closed Agree S ∧ ∀ u, S u → T u

theorem soundForIffPostFixed {U : Type u} {Agree : U → U → Prop} {S T : U → Prop} :
    SoundFor Agree S T ↔ PostFixed (guardBoxOp Agree T) S :=
  ⟨fun ⟨closed, within⟩ => (postFixedGuardBoxOpIff Agree T S).mpr ⟨within, closed⟩,
   fun post => match (postFixedGuardBoxOpIff Agree T S).mp post with
     | ⟨within, closed⟩ => ⟨closed, within⟩⟩

def BestSound {U : Type u} (Agree : U → U → Prop) (T : U → Prop) : U → Prop :=
  Gfp (guardBoxOp Agree T)

theorem SoundFor.withinBest {U : Type u} {Agree : U → U → Prop} {S T : U → Prop}
    (sound : SoundFor Agree S T) : ∀ u, S u → BestSound Agree T u :=
  gfpGreatest (soundForIffPostFixed.mp sound)

theorem bestSoundFor {U : Type u} (Agree : U → U → Prop) (T : U → Prop) :
    SoundFor Agree (BestSound Agree T) T :=
  soundForIffPostFixed.mpr (gfpPostfixed (guardBoxOpMono Agree T))

theorem SoundFor.refusesBlurred {U : Type u} {Agree : U → U → Prop} {S T : U → Prop}
    (sound : SoundFor Agree S T) {u₁ u₂ : U} (agree : Agree u₁ u₂) (no : ¬ T u₂) : ¬ S u₁ :=
  sound.1.notEntails sound.2 agree no

theorem postFixedTracePreserved {S : Type u} {A : Type v}
    {P : Process S A} {guard K : S → Prop}
    (hPost : PostFixed (guardBoxOp (stepRel P) guard) K) :
    ∀ {s t : S} {as : List A}, Trace P s as t → K s → K t
  | _, _, [], .nil _, hs => hs
  | _, _, _ :: _, .cons hStep rest, hs =>
    postFixedTracePreserved hPost rest ((hPost _ hs).2 _ ⟨_, hStep⟩)

/-- Instantiating `Gfp` at `guardBoxOp (stepRel P) guard` recovers the process invariance kernel. -/
theorem gfpStepViability {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (s : S) :
    Gfp (guardBoxOp (stepRel P) guard) s ↔
      ∀ t, (∃ as, Trace P s as t) → guard t :=
  ⟨fun ⟨_, hPost, hs⟩ t ⟨_, hTr⟩ => (hPost t (postFixedTracePreserved hPost hTr hs)).1,
   fun hReach =>
     ⟨fun u => ∀ t, (∃ as, Trace P u as t) → guard t,
      fun u hu => ⟨hu u ⟨[], .nil u⟩, fun _ ⟨a, hStep⟩ t ⟨as, hTr⟩ => hu t ⟨a :: as, .cons hStep hTr⟩⟩,
      hReach⟩⟩

/-- Certificate characterization of `gfpStepViability`. -/
theorem gfpStepViabilityIffCert {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (s : S) :
    Gfp (guardBoxOp (stepRel P) guard) s ↔
      ∃ K : S → Prop, K s ∧ (∀ x, K x → guard x) ∧ (∀ x a y, P.step x a y → K x → K y) :=
  ⟨fun ⟨K, hPost, hs⟩ =>
     ⟨K, hs, ((postFixedGuardBoxOpIff (stepRel P) guard K).mp hPost).1,
      closedIffProcessInvariant.mp ((postFixedGuardBoxOpIff (stepRel P) guard K).mp hPost).2⟩,
   fun ⟨K, hs, hWithin, hInv⟩ =>
     ⟨K, (postFixedGuardBoxOpIff (stepRel P) guard K).mpr
           ⟨hWithin, closedIffProcessInvariant.mpr hInv⟩, hs⟩⟩

/-- Constructive modal fixed-point duality: `Lfp (Box R)` cannot overlap `Gfp (Diamond R)`. -/
theorem lfpBoxNotGfpDiamond {S : Type u} {R : S → S → Prop} {x : S}
    (hLfp : Lfp (Box R) x) : ¬ Gfp (Diamond R) x :=
  hLfp (fun u => ¬ Gfp (Diamond R) u) fun u hBox hGfp =>
    match gfpPostfixed (F := Diamond R) (fun _ _ hSub _ => diamondMono hSub) u hGfp with
    | ⟨v, huv, hGfpV⟩ => hBox v huv hGfpV

/-- Guarded modal fixed-point duality: `AF Q` cannot eternally avoid `Q` (`EG ¬ Q`). -/
theorem lfpForceNotGfpAvoid {S : Type u} {R : S → S → Prop} {Q : S → Prop} {x : S}
    (hForce : Lfp (fun K u => Q u ∨ Box R K u) x) :
    ¬ Gfp (fun K u => ¬ Q u ∧ Diamond R K u) x :=
  hForce (fun u => ¬ Gfp (fun K y => ¬ Q y ∧ Diamond R K y) u) fun u hStep hGfp =>
    match gfpPostfixed (F := fun K y => ¬ Q y ∧ Diamond R K y)
        (fun _ _ hSub _ h => ⟨h.1, diamondMono hSub h.2⟩) u hGfp with
    | ⟨hNotQ, ⟨v, huv, hGfpV⟩⟩ =>
      match hStep with
      | .inl hQ => hNotQ hQ
      | .inr hBox => hBox v huv hGfpV

/-- Relational closure of `Q`: `y` lies in every `Q`-closed predicate holding `x`. -/
def relClosure {S : Type u} (Q : S → S → Prop) (x y : S) : Prop :=
  ∀ P : S → Prop, Closed Q P → P x → P y

/-- Sequential composition of two relations `R₁` and `R₂`. -/
def seqRel {S : Type u} (R₁ R₂ : S → S → Prop) (x z : S) : Prop :=
  ∃ y, R₁ x y ∧ R₂ y z

theorem relClosureRefl {S : Type u} (Q : S → S → Prop) (x : S) : relClosure Q x x :=
  fun _ _ hx => hx

theorem relClosureStep {S : Type u} {Q : S → S → Prop} {x y : S} (h : Q x y) :
    relClosure Q x y :=
  fun _ hClosed hx => hClosed x hx y h

theorem relClosureTrans {S : Type u} {Q : S → S → Prop} {x y z : S}
    (h₁ : relClosure Q x y) (h₂ : relClosure Q y z) : relClosure Q x z :=
  fun P hClosed hx => h₂ P hClosed (h₁ P hClosed hx)

theorem notNotRelClosureOfLe {S : Type u} {Q : S → S → Prop} {g : Nat → S} {N : Nat}
    (hStill : ∀ t, N ≤ t → ¬¬ Q (g t) (g (t + 1))) :
    ∀ {t : Nat}, N ≤ t → ¬¬ relClosure Q (g N) (g t)
  | _, .refl => fun hNo => hNo (relClosureRefl Q (g N))
  | _, .step hLe => fun hNo =>
    notNotRelClosureOfLe hStill hLe fun hClos =>
      hStill _ hLe fun hStep =>
        hNo (relClosureTrans hClos (relClosureStep hStep))

/-- Global non-recurrence from `Lfp (Box R)` (`0` axioms). -/
theorem lfpBoxNonrecurrent {S : Type u} {R : S → S → Prop} {g : Nat → S} {T : Nat}
    (hLfp : Lfp (Box R) (g T)) :
    ¬ ∀ N, T ≤ N → ¬¬ ∃ t, N ≤ t ∧ R (g N) (g (t + 1)) :=
  fun hRec =>
    (hLfp (fun x => ∀ T', g T' = x →
        (∀ N, T' ≤ N → ¬¬ ∃ t, N ≤ t ∧ R (g N) (g (t + 1))) → False)
      fun _ hBox T' hx hRec' =>
        hRec' T' (Nat.le_refl T') fun ⟨t, hLe, hR⟩ =>
          hBox (g (t + 1)) (Eq.subst (motive := fun z => R z (g (t + 1))) hx hR)
            (t + 1) rfl fun N hN =>
              hRec' N (Nat.le_trans hLe (Nat.le_of_succ_le hN)))
      T rfl hRec

/-- Non-recurrence along `Q`-steps with `F`-events (`0` axioms). -/
theorem lfpBoxClosureNonrecurrent {S : Type u} {Q F : S → S → Prop} {g : Nat → S} {T : Nat}
    (hStill : ∀ t, T ≤ t → ¬¬ Q (g t) (g (t + 1)))
    (hLfp : Lfp (Box (seqRel (relClosure Q) F)) (g T)) :
    ¬ ∀ N, T ≤ N → ¬¬ ∃ t, N ≤ t ∧ F (g t) (g (t + 1)) :=
  fun hRec =>
    lfpBoxNonrecurrent hLfp fun N hTN hNo =>
      hRec N hTN fun ⟨t, hNt, hFall⟩ =>
        notNotRelClosureOfLe (fun u hu => hStill u (Nat.le_trans hTN hu)) hNt fun hClos =>
          hNo ⟨t, hNt, g t, hClos, hFall⟩

/-- The invariance kernel of a guard: configurations from which no reachable path leaves `guard`. -/
def ViabilityKernel {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (s : S) : Prop :=
  ∀ t, Reach P s t → guard t

/-- A viability certificate for `guard`: configurations inside `guard` preserved by every step of `P`. -/
structure ViabilityCert {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (K : S → Prop) : Prop where
  within : ∀ s, K s → guard s
  closed : Invariant P K

theorem kernelIffGfp {S : Type u} {A : Type v}
    {P : Process S A} {guard : S → Prop} {s : S} :
    ViabilityKernel P guard s ↔ Gfp (guardBoxOp (stepRel P) guard) s :=
  (gfpStepViability P guard s).symm

theorem kernelIffCert {S : Type u} {A : Type v}
    {P : Process S A} {guard : S → Prop} {s : S} :
    ViabilityKernel P guard s ↔ ∃ K : S → Prop, K s ∧ ViabilityCert P guard K :=
  (kernelIffGfp.trans (gfpStepViabilityIffCert P guard s)).trans
    ⟨fun ⟨K, hs, hWithin, hInv⟩ => ⟨K, hs, ⟨hWithin, hInv⟩⟩,
     fun ⟨K, hs, cert⟩ => ⟨K, hs, cert.within, cert.closed⟩⟩

theorem ViabilityCert.kernel {S : Type u} {A : Type v}
    {P : Process S A} {guard K : S → Prop} (cert : ViabilityCert P guard K)
    {s : S} (held : K s) : ViabilityKernel P guard s :=
  kernelIffCert.mpr ⟨K, held, cert⟩

theorem kernelCert {S : Type u} {A : Type v} (P : Process S A) (guard : S → Prop) :
    ViabilityCert P guard (ViabilityKernel P guard) :=
  ⟨fun s kept => kept s (Reach.refl P s),
   fun _ _ _ step kept t reach => kept t (Reach.trans (Reach.ofStep step) reach)⟩

/-- Process reachability (`Unfolding.Reach`) coincides with relational closure of
`Unfolding.stepRel` (`Persistence.relClosure`, `0` axioms). -/
theorem reachIffRelClosureStep {S : Type u} {A : Type v} (P : Process S A) (s t : S) :
    Reach P s t ↔ relClosure (stepRel P) s t :=
  ⟨fun hReach _ hCl hs => (closedIffProcessInvariant.mp hCl).reach hReach hs,
   fun hClos => hClos (Reach P s)
     (fun _ hPath _ ⟨_, hStep⟩ => Reach.trans hPath (Reach.ofStep hStep))
     (Reach.refl P s)⟩

theorem kernelLargest {S : Type u} {A : Type v} (P : Process S A) (guard : S → Prop) :
    ViabilityCert P guard (ViabilityKernel P guard) ∧
      ∀ K : S → Prop, ViabilityCert P guard K → ∀ s, K s → ViabilityKernel P guard s :=
  ⟨kernelCert P guard, fun _ cert _ held => cert.kernel held⟩

theorem kernelStepIff {S : Type u} {A : Type v}
    {P : Process S A} {guard : S → Prop} {s : S} :
    ViabilityKernel P guard s ↔ guard s ∧ ∀ a t, P.step s a t → ViabilityKernel P guard t :=
  kernelIffGfp.trans
    ((gfpFixed (guardBoxOpMono (stepRel P) guard) s).trans
      ⟨fun ⟨inside, next⟩ => ⟨inside, fun a t step => kernelIffGfp.mpr (next t ⟨a, step⟩)⟩,
       fun ⟨inside, next⟩ => ⟨inside, fun t ⟨a, step⟩ => kernelIffGfp.mp (next a t step)⟩⟩)

theorem ViabilityKernel.mono {S : Type u} {A : Type v}
    {P : Process S A} {guard guard' : S → Prop} (wider : ∀ s, guard s → guard' s)
    {s : S} (kept : ViabilityKernel P guard s) : ViabilityKernel P guard' s :=
  fun t reach => wider t (kept t reach)

theorem ViabilityKernel.run {S : Type u} {A : Type v}
    {P : Process S A} {guard : S → Prop} (r : Run P)
    (kept : ViabilityKernel P guard (r.state 0)) (n : Nat) : guard (r.state n) :=
  kept _ (Nat.zero_add n ▸ r.reach 0 n)

/-- On a two-state `Bool` process (`false` loops, `true` steps to `false`), `Gfp` of the guarded
box operator for `b = true` rejects `true`, while `Gfp` for `b = false` accepts `false`.
Transplanted from retired `Dao.Alignment.BasisPullbacks.gfpGeneratorWitness`. -/
theorem gfpRejectsStepOutState :
    let P : Process Bool Unit := ⟨fun s _ t => t = false ∧ (s = false ∨ s = true)⟩
    ¬ Gfp (guardBoxOp (stepRel P) (fun b => b = true)) true ∧
    Gfp (guardBoxOp (stepRel P) (fun b => b = false)) false :=
  ⟨fun h =>
     have hSnd := bestSoundFor (stepRel ⟨fun s _ t => t = false ∧ (s = false ∨ s = true)⟩)
       (fun b => b = true)
     Bool.noConfusion (hSnd.2 false (hSnd.1 true h false ⟨(), rfl, Or.inr rfl⟩)),
   ⟨fun b => b = false,
    fun _ hx => ⟨hx, fun _ ⟨_, hEq, _⟩ => hEq⟩,
    rfl⟩⟩

/-- Constructive 2-step `Lfp` witness on `Nat` (`t < s`) at `1`, yielding both
`¬ Gfp (Diamond (· > ·)) 1` and global non-recurrence (`#[]`, zero classical LEM).
Transplanted from retired `Dao.Alignment.BasisPullbacks.lfpGeneratorWitness`. -/
theorem natLtLfpNonrecurrentWitness :
    let ltRel : Nat → Nat → Prop := fun s t => t < s
    Lfp (Box ltRel) 1 ∧ ¬ Gfp (Diamond ltRel) 1 ∧
    ¬ ∀ N, 1 ≤ N → ¬¬ ∃ t, N ≤ t ∧ ltRel N (t + 1) :=
  let ltRel : Nat → Nat → Prop := fun s t => t < s
  have hMono : MonotoneOp (Box ltRel) :=
    fun _ _ hSub _ hBox y hy => hSub y (hBox y hy)
  have hZero : Lfp (Box ltRel) 0 :=
    lfpPrefixed hMono 0 fun y hy => absurd hy (Nat.not_lt_zero y)
  have hOne : Lfp (Box ltRel) 1 :=
    lfpPrefixed hMono 1 fun y hy => by
      have hy0 : y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)
      exact hy0 ▸ hZero
  ⟨hOne, lfpBoxNotGfpDiamond hOne, lfpBoxNonrecurrent (g := id) hOne⟩

/-! ## 2. Ordered Scales & Discrete Dissipative Open Systems -/

/-- Preordered additive scale (`0` axioms). -/
structure OrderedScale (V : Type u) where
  zero : V
  add : V → V → V
  le : V → V → Prop
  leRefl : ∀ a, le a a
  leTrans : ∀ {a b c : V}, le a b → le b c → le a c
  zeroAdd : ∀ a, add zero a = a
  addZero : ∀ a, add a zero = a
  addLeAdd : ∀ {a b c d : V}, le a b → le c d → le (add a c) (add b d)

/-- Canonical `Nat` ordered additive scale (`0` axioms). -/
def natOrderedScale : OrderedScale Nat where
  zero := 0
  add := Nat.add
  le := Nat.le
  leRefl := Nat.le_refl
  leTrans := @Nat.le_trans
  zeroAdd := Nat.zero_add
  addZero := Nat.add_zero
  addLeAdd := @Nat.add_le_add

/-- Right order-cancellation on an `OrderedScale`. -/
def RightCancellative {V : Type u} (M : OrderedScale V) : Prop :=
  ∀ {a b c : V}, M.le (M.add a c) (M.add b c) → M.le a b

theorem natOrderedScaleRightCancellative : RightCancellative natOrderedScale :=
  fun {_ _ c} h => leOfAddLeAddRight c h

/-- Four-term interchange of the scale's addition. -/
def Interchange {V : Type u} (M : OrderedScale V) : Prop :=
  ∀ a b c d : V, M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d)

theorem natOrderedScaleInterchange : Interchange natOrderedScale :=
  Nat.add_add_add_comm

theorem OrderedScale.leOfEq {V : Type u} (M : OrderedScale V) {a b : V} (h : a = b) : M.le a b :=
  Eq.subst (motive := fun x => M.le a x) h (M.leRefl a)

theorem OrderedScale.addAssocOfInterchange {V : Type u} (M : OrderedScale V)
    (hI : Interchange M) (a b c : V) : M.add (M.add a b) c = M.add a (M.add b c) :=
  (congrArg (M.add (M.add a b)) (M.zeroAdd c).symm).trans
    ((hI a b M.zero c).trans (congrArg (fun t => M.add t (M.add b c)) (M.addZero a)))

theorem OrderedScale.addLeftCommOfInterchange {V : Type u} (M : OrderedScale V)
    (hI : Interchange M) (a b c : V) : M.add a (M.add b c) = M.add b (M.add a c) :=
  (congrArg (fun t => M.add t (M.add b c)) (M.zeroAdd a).symm).trans
    ((hI M.zero a b c).trans (congrArg (fun t => M.add t (M.add a c)) (M.zeroAdd b)))

theorem OrderedScale.addCommOfInterchange {V : Type u} (M : OrderedScale V)
    (hI : Interchange M) (a b : V) : M.add a b = M.add b a :=
  have h1 : M.add a b = M.add (M.add M.zero a) (M.add b M.zero) :=
    (congrArg (fun t => M.add t b) (M.zeroAdd a).symm).trans
      (congrArg (M.add (M.add M.zero a)) (M.addZero b).symm)
  have h2 : M.add (M.add M.zero b) (M.add a M.zero) = M.add b a :=
    (congrArg (fun t => M.add t (M.add a M.zero)) (M.zeroAdd b)).trans
      (congrArg (M.add b) (M.addZero a))
  h1.trans ((hI M.zero a b M.zero).trans h2)

theorem OrderedScale.interchangeOfCommAssoc {V : Type u} (M : OrderedScale V)
    (hComm : ∀ a b : V, M.add a b = M.add b a)
    (hAssoc : ∀ a b c : V, M.add (M.add a b) c = M.add a (M.add b c)) :
    Interchange M :=
  fun a b c d =>
    (hAssoc a b (M.add c d)).trans
      ((congrArg (M.add a)
        ((hAssoc b c d).symm.trans
          ((congrArg (fun t => M.add t d) (hComm b c)).trans (hAssoc c b d)))).trans
        (hAssoc a c (M.add b d)).symm)

/-- Eckmann–Hilton Equivalence (`0` axioms): on any unital `OrderedScale`, four-term interchange
holds iff addition is commutative and associative. -/
theorem OrderedScale.interchangeIffCommAssoc {V : Type u} (M : OrderedScale V) :
    Interchange M ↔
      (∀ a b : V, M.add a b = M.add b a) ∧
      (∀ a b c : V, M.add (M.add a b) c = M.add a (M.add b c)) :=
  ⟨fun hI => ⟨M.addCommOfInterchange hI, M.addAssocOfInterchange hI⟩,
   fun ⟨hComm, hAssoc⟩ => M.interchangeOfCommAssoc hComm hAssoc⟩

/-- `Nat` with equality as its order: exact balance is the paired inequality over `natEqScale`. -/
def natEqScale : OrderedScale Nat where
  zero := 0
  add := Nat.add
  le := Eq
  leRefl := fun _ => rfl
  leTrans := fun h₁ h₂ => h₁.trans h₂
  zeroAdd := Nat.zero_add
  addZero := Nat.add_zero
  addLeAdd := fun h₁ h₂ => addCongr h₁ h₂

theorem natEqScaleInterchange : Interchange natEqScale :=
  natOrderedScaleInterchange

/-- `n` copies of `a` added under `M.add`. -/
def OrderedScale.times {V : Type u} (M : OrderedScale V) : Nat → V → V
  | 0, _ => M.zero
  | n + 1, a => M.add (M.times n a) a

theorem orderedScaleTimesLfp {V : Type u} (M : OrderedScale V)
    (hZeroLe : ∀ x, M.le M.zero x) {ε : V} :
    ∀ (m : Nat) (a : V), ¬ M.le (M.times m ε) a →
      Lfp (Box (seqRel (relClosure (fun x y => M.le y x)) (fun x y => M.le (M.add y ε) x))) a
  | 0, a, hWithin => absurd (hZeroLe a) hWithin
  | m + 1, a, hWithin => fun K hPre =>
    hPre a fun y ⟨_, hBelow, hFall⟩ =>
      orderedScaleTimesLfp M hZeroLe m y (fun hLe =>
        hWithin (M.leTrans (M.addLeAdd hLe (M.leRefl ε))
          (M.leTrans hFall
            (hBelow (fun w => M.le w a) (fun _ hIn _ hStep => M.leTrans hStep hIn) (M.leRefl a)))))
        K hPre

/-- The pool of `f` over a list of nodes using `M.zero` and `M.add`. -/
def OrderedScale.sum {V : Type u} (M : OrderedScale V) {ι : Type q} : List ι → (ι → V) → V
  | [], _ => M.zero
  | j :: l, f => M.add (f j) (OrderedScale.sum M l f)

theorem OrderedScale.sumLe {V : Type u} (M : OrderedScale V) {ι : Type q} (a b : ι → V) :
    ∀ l : List ι, (∀ j, j ∈ l → M.le (a j) (b j)) → M.le (M.sum l a) (M.sum l b)
  | [], _ => M.leRefl M.zero
  | j :: l, h => M.addLeAdd (h j (.head l)) (M.sumLe a b l fun k mem => h k (.tail j mem))

theorem OrderedScale.sumAdd {V : Type u} (M : OrderedScale V) (hI : Interchange M) {ι : Type q}
    (a b : ι → V) :
    ∀ l : List ι, M.sum l (fun j => M.add (a j) (b j)) = M.add (M.sum l a) (M.sum l b)
  | [] => (M.zeroAdd M.zero).symm
  | j :: l => (congrArg (M.add (M.add (a j) (b j))) (M.sumAdd hI a b l)).trans
      (hI (a j) (b j) (M.sum l a) (M.sum l b))

theorem OrderedScale.sumPairedLe {V : Type u} (M : OrderedScale V) (hI : Interchange M)
    {ι : Type q} (a b c d : ι → V) (l : List ι)
    (h : ∀ j, j ∈ l → M.le (M.add (a j) (b j)) (M.add (c j) (d j))) :
    M.le (M.add (M.sum l a) (M.sum l b)) (M.add (M.sum l c) (M.sum l d)) :=
  M.leTrans (M.leOfEq (M.sumAdd hI a b l).symm)
    (M.leTrans (M.sumLe (fun j => M.add (a j) (b j)) (fun j => M.add (c j) (d j)) l h)
      (M.leOfEq (M.sumAdd hI c d l)))

theorem OrderedScale.sumEqTotal (M : OrderedScale Nat) (hz : M.zero = 0)
    (ha : ∀ a b : Nat, M.add a b = a + b) {α : Type} (q : α → Nat) :
    ∀ l : List α, M.sum l q = total l q
  | [] => hz
  | j :: l => (ha (q j) (M.sum l q)).trans (congrArg (q j + ·) (M.sumEqTotal hz ha q l))

theorem OrderedScale.sumMap {V : Type u} (M : OrderedScale V) {ι : Type q} (σ : ι → ι)
    (f : ι → V) : ∀ l : List ι, M.sum (l.map σ) f = M.sum l (fun j => f (σ j))
  | [] => rfl
  | j :: l => congrArg (M.add (f (σ j))) (M.sumMap σ f l)

theorem OrderedScale.sumPerm {V : Type u} (M : OrderedScale V) (hI : Interchange M) {ι : Type q}
    (f : ι → V) : ∀ {l₁ l₂ : List ι}, l₁.Perm l₂ → M.sum l₁ f = M.sum l₂ f
  | _, _, .nil => rfl
  | _, _, .cons x h => congrArg (M.add (f x)) (M.sumPerm hI f h)
  | _, _, .swap x y l => M.addLeftCommOfInterchange hI (f y) (f x) (M.sum l f)
  | _, _, .trans h₁ h₂ => (M.sumPerm hI f h₁).trans (M.sumPerm hI f h₂)

/-- Discrete-time relational dissipative open system over `OrderedScale V` in paired-additive form. -/
structure DiscreteDissipative (V : Type u) (M : OrderedScale V)
    (X : Type v) (U : Type w) (Y : Type z) where
  step : X → U → X → Prop
  out : X → U → Y
  storage : X → V
  inRate : U → Y → V
  outRate : U → Y → V
  dissipative : ∀ x u x', step x u x' →
    M.le (M.add (storage x') (outRate u (out x u))) (M.add (storage x) (inRate u (out x u)))

/-- Monotone additive rescaling weight on an `OrderedScale`. -/
structure Weight {V : Type u} (M : OrderedScale V) where
  map : V → V
  mono : ∀ {a b : V}, M.le a b → M.le (map a) (map b)
  mapAdd : ∀ a b : V, map (M.add a b) = M.add (map a) (map b)

def DiscreteDissipative.weighted {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (φ : Weight M) : DiscreteDissipative V M X U Y where
  step := D.step
  out := D.out
  storage := fun x => φ.map (D.storage x)
  inRate := fun u y => φ.map (D.inRate u y)
  outRate := fun u y => φ.map (D.outRate u y)
  dissipative := fun x u x' h =>
    M.leTrans (M.leOfEq (φ.mapAdd _ _).symm)
      (M.leTrans (φ.mono (D.dissipative x u x' h)) (M.leOfEq (φ.mapAdd _ _)))

def natWeight (w : Nat) : Weight natOrderedScale where
  map := fun a => w * a
  mono := fun h => Nat.mul_le_mul_left w h
  mapAdd := fun a b => mulAddNat w a b

def DiscreteDissipative.ofDet {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (next : X → U → X) (out : X → U → Y)
    (storage : X → V) (inRate outRate : U → Y → V)
    (hDiss : ∀ x u, M.le (M.add (storage (next x u)) (outRate u (out x u)))
      (M.add (storage x) (inRate u (out x u)))) :
    DiscreteDissipative V M X U Y where
  step := fun x u x' => x' = next x u
  out := out
  storage := storage
  inRate := inRate
  outRate := outRate
  dissipative := fun x u x' hStep => by
    subst hStep
    exact hDiss x u

def DiscreteDissipative.toProcess {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (Allowed : X → U → Prop) : Process X U :=
  ⟨fun x u x' => Allowed x u ∧ D.step x u x'⟩

def DiscreteDissipative.allowedStepRel {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (Allowed : X → U → Prop) : X → X → Prop :=
  stepRel (D.toProcess Allowed)

def DiscreteDissipative.sublevel {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (R : V) (x : X) : Prop :=
  M.le (D.storage x) R

theorem DiscreteDissipative.storageStepLe {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop}
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u)))
    {x x' : X} {u : U} (hStep : (D.toProcess Allowed).step x u x') :
    M.le (D.storage x') (D.storage x) :=
  hCancel (M.leTrans (D.dissipative x u x' hStep.2)
    (M.addLeAdd (M.leRefl (D.storage x)) (hNeutral x u hStep.1)))

theorem DiscreteDissipative.storageTraceLe {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop}
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) :
    ∀ {x x' : X} {us : List U},
      Trace (D.toProcess Allowed) x us x' → M.le (D.storage x') (D.storage x)
  | _, _, [], .nil _ => M.leRefl _
  | _, _, _ :: _, .cons hStep rest =>
    M.leTrans (D.storageTraceLe hCancel hNeutral rest)
      (D.storageStepLe hCancel hNeutral hStep)

/-- Pooled trace inequality along any trace of `D` (requires `Interchange`, no cancellation). -/
theorem DiscreteDissipative.tracePairedLe {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : Interchange M) {P : Process X U} (s d : U → V)
    (hStep : ∀ x u x', P.step x u x' → D.step x u x')
    (hs : ∀ x u x', P.step x u x' → M.le (s u) (D.outRate u (D.out x u)))
    (hd : ∀ x u x', P.step x u x' → M.le (D.inRate u (D.out x u)) (d u)) :
    ∀ {x x' : X} {us : List U}, Trace P x us x' →
      M.le (M.add (D.storage x') (M.sum us s)) (M.add (D.storage x) (M.sum us d))
  | _, _, [], .nil _ => M.leRefl _
  | x, x', u :: us, @Trace.cons _ _ _ _ m _ _ _ st rest =>
    have e1 : M.le (M.add (D.storage m) (s u)) (M.add (D.storage x) (d u)) :=
      M.leTrans (M.addLeAdd (M.leRefl _) (hs x u m st))
        (M.leTrans (D.dissipative x u m (hStep x u m st))
          (M.addLeAdd (M.leRefl _) (hd x u m st)))
    have ih := D.tracePairedLe hI s d hStep hs hd rest
    M.leTrans (M.leOfEq (M.addLeftCommOfInterchange hI (D.storage x') (s u) (M.sum us s)))
      (M.leTrans (M.addLeAdd (M.leRefl (s u)) ih)
        (M.leTrans
          (M.leOfEq ((M.addLeftCommOfInterchange hI (s u) (D.storage m) (M.sum us d)).trans
            (M.addAssocOfInterchange hI (D.storage m) (s u) (M.sum us d)).symm))
          (M.leTrans (M.addLeAdd e1 (M.leRefl (M.sum us d)))
            (M.leOfEq (M.addAssocOfInterchange hI (D.storage x) (d u) (M.sum us d))))))

/-- Neutral-pair sublevel closure (`0` axioms). -/
theorem neutralPairInvariant {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop} (R : V)
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))) :
    Closed (D.allowedStepRel Allowed) (D.sublevel R) :=
  fun _ hx _ ⟨_, hStep⟩ => M.leTrans (D.storageStepLe hCancel hNeutral hStep) hx

theorem neutralPairPostFixed {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop}
    {guard : X → Prop} (R : V)
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u)))
    (hSound : ∀ x, D.sublevel R x → guard x) :
    PostFixed (guardBoxOp (D.allowedStepRel Allowed) guard) (D.sublevel R) :=
  (postFixedGuardBoxOpIff (D.allowedStepRel Allowed) guard (D.sublevel R)).mpr
    ⟨hSound, neutralPairInvariant D R hCancel hNeutral⟩

/-- **Neutral-Pair `Gfp` Viability Certificate (P2 construction, `0` axioms):**
under paired neutrality and right cancellation, any state in `{x | M.le (D.storage x) R}` lies
in `Gfp` and keeps `guard` along every finite trace of `D.toProcess Allowed`. -/
@[pillar P2 construction]
theorem neutralPairGfpViability {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) {Allowed : X → U → Prop}
    {guard : X → Prop} (R : V)
    (hCancel : RightCancellative M)
    (hNeutral : ∀ x u, Allowed x u → M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u)))
    (hSound : ∀ x, D.sublevel R x → guard x)
    {x : X} (hx : D.sublevel R x) :
    Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) x ∧
    (∀ x', (∃ us, Trace (D.toProcess Allowed) x us x') → guard x') :=
  have hGfp : Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) x :=
    gfpGreatest (neutralPairPostFixed D R hCancel hNeutral hSound) x hx
  ⟨hGfp, (gfpStepViability (D.toProcess Allowed) guard x).mp hGfp⟩

theorem natNeutralPairInvariant {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat natOrderedScale X U Y) {Allowed : X → U → Prop} (R : Nat)
    (hNeutral : ∀ x u, Allowed x u → D.inRate u (D.out x u) ≤ D.outRate u (D.out x u)) :
    Closed (D.allowedStepRel Allowed) (D.sublevel R) :=
  neutralPairInvariant D R natOrderedScaleRightCancellative hNeutral

/-- A joint step relation in which each listed node keeps its own paired inequality. -/
structure Network (V : Type u) (M : OrderedScale V) (ι : Type q) (X : Type v) (U : Type w) where
  nodes : List ι
  step : X → U → X → Prop
  storage : ι → X → V
  inRate : ι → X → U → V
  outRate : ι → X → U → V
  dissipative : ∀ j, j ∈ nodes → ∀ x u x', step x u x' →
    M.le (M.add (storage j x') (outRate j x u)) (M.add (storage j x) (inRate j x u))

theorem Network.pooledLe {V : Type u} {M : OrderedScale V} {ι : Type q} {X : Type v} {U : Type w}
    (N : Network V M ι X U) (hI : Interchange M) {x x' : X} {u : U} (h : N.step x u x') :
    M.le (M.add (M.sum N.nodes (fun j => N.storage j x')) (M.sum N.nodes (fun j => N.outRate j x u)))
      (M.add (M.sum N.nodes (fun j => N.storage j x)) (M.sum N.nodes (fun j => N.inRate j x u))) :=
  M.sumPairedLe hI (fun j => N.storage j x') (fun j => N.outRate j x u)
    (fun j => N.storage j x) (fun j => N.inRate j x u) N.nodes
    (fun j mem => N.dissipative j mem x u x' h)

def Network.pooled {V : Type u} {M : OrderedScale V} {ι : Type q} {X : Type v} {U : Type w}
    (N : Network V M ι X U) (hI : Interchange M) : DiscreteDissipative V M X U X where
  step := N.step
  out := fun x _ => x
  storage := fun x => M.sum N.nodes (fun j => N.storage j x)
  inRate := fun u x => M.sum N.nodes (fun j => N.inRate j x u)
  outRate := fun u x => M.sum N.nodes (fun j => N.outRate j x u)
  dissipative := fun _ _ _ h => N.pooledLe hI h

def Network.ofFamily {V : Type u} {M : OrderedScale V} {ι : Type q}
    {X : ι → Type v} {U : ι → Type w} {Y : ι → Type z}
    (nodes : List ι) (comp : ∀ j, DiscreteDissipative V M (X j) (U j) (Y j))
    (weight : ι → Weight M) :
    Network V M ι (∀ j, X j) (∀ j, U j) where
  nodes := nodes
  step := fun x u x' => ∀ j, (comp j).step (x j) (u j) (x' j)
  storage := fun j x => (weight j).map ((comp j).storage (x j))
  inRate := fun j x u => (weight j).map ((comp j).inRate (u j) ((comp j).out (x j) (u j)))
  outRate := fun j x u => (weight j).map ((comp j).outRate (u j) ((comp j).out (x j) (u j)))
  dissipative := fun j _ x u x' h =>
    ((comp j).weighted (weight j)).dissipative (x j) (u j) (x' j) (h j)

theorem Network.neutralOfLinks {V : Type u} {M : OrderedScale V} {ι : Type q} {X : Type v}
    {U : Type w} (N : Network V M ι X U) (hI : Interchange M) (σ : ι → ι)
    (hσ : (N.nodes.map σ).Perm N.nodes) {Allowed : X → U → Prop}
    (hLink : ∀ x u, Allowed x u → ∀ j, j ∈ N.nodes → M.le (N.inRate j x u) (N.outRate (σ j) x u)) :
    ∀ x u, Allowed x u →
      M.le (M.sum N.nodes (fun j => N.inRate j x u)) (M.sum N.nodes (fun j => N.outRate j x u)) :=
  fun x u hA =>
    M.leTrans
      (M.sumLe (fun j => N.inRate j x u) (fun j => N.outRate (σ j) x u) N.nodes (hLink x u hA))
      (M.leOfEq ((M.sumMap σ (fun j => N.outRate j x u) N.nodes).symm.trans
        (M.sumPerm hI (fun j => N.outRate j x u) hσ)))

theorem coupledScalePairLe {V : Type u} {M : OrderedScale V} (hI : Interchange M)
    {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z} {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁) (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    {p p' : X₁ × X₂} {u : U₁ × U₂} (h : D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2) :
    M.le (M.add (M.add (D₁.storage p'.1) (D₂.storage p'.2))
          (M.add (D₁.outRate u.1 (D₁.out p.1 u.1)) (D₂.outRate u.2 (D₂.out p.2 u.2))))
      (M.add (M.add (D₁.storage p.1) (D₂.storage p.2))
        (M.add (D₁.inRate u.1 (D₁.out p.1 u.1)) (D₂.inRate u.2 (D₂.out p.2 u.2)))) :=
  M.leTrans (M.leOfEq (hI _ _ _ _))
    (M.leTrans (M.addLeAdd (D₁.dissipative p.1 u.1 p'.1 h.1) (D₂.dissipative p.2 u.2 p'.2 h.2))
      (M.leOfEq (hI _ _ _ _)))

def coupledScalePair {V : Type u} {M : OrderedScale V} (hI : Interchange M)
    {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z} {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁) (D₂ : DiscreteDissipative V M X₂ U₂ Y₂) :
    DiscreteDissipative V M (X₁ × X₂) (U₁ × U₂) (Y₁ × Y₂) where
  step p u p' := D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2
  out p u := (D₁.out p.1 u.1, D₂.out p.2 u.2)
  storage p := M.add (D₁.storage p.1) (D₂.storage p.2)
  inRate u y := M.add (D₁.inRate u.1 y.1) (D₂.inRate u.2 y.2)
  outRate u y := M.add (D₁.outRate u.1 y.1) (D₂.outRate u.2 y.2)
  dissipative _ _ _ hStep := coupledScalePairLe hI D₁ D₂ hStep

theorem cyclicScalePairDissipativeInvariant {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
    {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z} {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁) (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : V)
    (hCyclicNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      M.le (M.add (D₁.inRate u₁ (D₁.out x₁ u₁)) (D₂.inRate u₂ (D₂.out x₂ u₂)))
        (M.add (D₁.outRate u₁ (D₁.out x₁ u₁)) (D₂.outRate u₂ (D₂.out x₂ u₂)))) :
    Closed ((coupledScalePair hI D₁ D₂).allowedStepRel Allowed)
      (fun p => M.le (M.add (D₁.storage p.1) (D₂.storage p.2)) R) ∧
    (∀ x₁ x₂, M.le (M.add (D₁.storage x₁) (D₂.storage x₂)) R →
      Gfp (guardBoxOp ((coupledScalePair hI D₁ D₂).allowedStepRel Allowed)
            (fun p => M.le (M.add (D₁.storage p.1) (D₂.storage p.2)) R)) (x₁, x₂)) ∧
    (∀ x₁ x₂ x₁' x₂' us, M.le (M.add (D₁.storage x₁) (D₂.storage x₂)) R →
      Trace ((coupledScalePair hI D₁ D₂).toProcess Allowed) (x₁, x₂) us (x₁', x₂') →
      M.le (M.add (D₁.storage x₁') (D₂.storage x₂')) R) :=
  have hNeu : ∀ p u, Allowed p u →
      M.le ((coupledScalePair hI D₁ D₂).inRate u ((coupledScalePair hI D₁ D₂).out p u))
        ((coupledScalePair hI D₁ D₂).outRate u ((coupledScalePair hI D₁ D₂).out p u)) :=
    fun p u hAllow => hCyclicNeutral p.1 p.2 u.1 u.2 hAllow
  ⟨neutralPairInvariant (coupledScalePair hI D₁ D₂) R hCancel hNeu,
   fun x₁ x₂ hSub =>
     (neutralPairGfpViability (coupledScalePair hI D₁ D₂) R hCancel
       hNeu (fun _ h => h) (x := (x₁, x₂)) hSub).1,
   fun x₁ x₂ x₁' x₂' us hSub hTr =>
     (neutralPairGfpViability (coupledScalePair hI D₁ D₂) R hCancel
       hNeu (fun _ h => h) (x := (x₁, x₂)) hSub).2 (x₁', x₂') ⟨us, hTr⟩⟩

def coupledPair {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z} {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂) :
    DiscreteDissipative Nat natOrderedScale (X₁ × X₂) (U₁ × U₂) (Y₁ × Y₂) :=
  coupledScalePair natOrderedScaleInterchange D₁ D₂

theorem cyclicPairDissipativeInvariant {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat)
    (hCyclicNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      D₁.inRate u₁ (D₁.out x₁ u₁) + D₂.inRate u₂ (D₂.out x₂ u₂) ≤
      D₁.outRate u₁ (D₁.out x₁ u₁) + D₂.outRate u₂ (D₂.out x₂ u₂)) :
    Closed ((coupledPair D₁ D₂).allowedStepRel Allowed) (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R) ∧
    (∀ x₁ x₂, D₁.storage x₁ + D₂.storage x₂ ≤ R →
      Gfp (guardBoxOp ((coupledPair D₁ D₂).allowedStepRel Allowed)
            (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R)) (x₁, x₂)) ∧
    (∀ x₁ x₂ x₁' x₂' us, D₁.storage x₁ + D₂.storage x₂ ≤ R →
      Trace ((coupledPair D₁ D₂).toProcess Allowed) (x₁, x₂) us (x₁', x₂') →
      D₁.storage x₁' + D₂.storage x₂' ≤ R) :=
  cyclicScalePairDissipativeInvariant natOrderedScaleInterchange
    natOrderedScaleRightCancellative D₁ D₂ Allowed R hCyclicNeutral

def weightedCoupledScalePair {V : Type u} {M : OrderedScale V} (hI : Interchange M)
    {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (φ₁ φ₂ : Weight M)
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative V M X₂ U₂ Y₂) :
    DiscreteDissipative V M (X₁ × X₂) (U₁ × U₂) (Y₁ × Y₂) :=
  coupledScalePair hI (D₁.weighted φ₁) (D₂.weighted φ₂)

def weightedCoupledPair {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (w₁ w₂ : Nat)
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂) :
    DiscreteDissipative Nat natOrderedScale (X₁ × X₂) (U₁ × U₂) (Y₁ × Y₂) :=
  weightedCoupledScalePair natOrderedScaleInterchange (natWeight w₁) (natWeight w₂) D₁ D₂

theorem weightedCyclicPairDissipativeInvariant {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (w₁ w₂ : Nat)
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : Nat)
    (hCyclicNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      w₁ * D₁.inRate u₁ (D₁.out x₁ u₁) + w₂ * D₂.inRate u₂ (D₂.out x₂ u₂) ≤
      w₁ * D₁.outRate u₁ (D₁.out x₁ u₁) + w₂ * D₂.outRate u₂ (D₂.out x₂ u₂)) :
    Closed ((weightedCoupledPair w₁ w₂ D₁ D₂).allowedStepRel Allowed)
      (fun p => w₁ * D₁.storage p.1 + w₂ * D₂.storage p.2 ≤ R) :=
  (cyclicPairDissipativeInvariant (D₁.weighted (natWeight w₁)) (D₂.weighted (natWeight w₂))
    Allowed R hCyclicNeutral).1

def pairNetwork {V : Type u} {M : OrderedScale V}
    {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z} {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁) (D₂ : DiscreteDissipative V M X₂ U₂ Y₂) :
    Network V M Bool (X₁ × X₂) (U₁ × U₂) where
  nodes := [false, true]
  step := fun p u p' => D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2
  storage := fun b p => match b with
    | false => D₁.storage p.1
    | true => D₂.storage p.2
  inRate := fun b p u => match b with
    | false => D₁.inRate u.1 (D₁.out p.1 u.1)
    | true => D₂.inRate u.2 (D₂.out p.2 u.2)
  outRate := fun b p u => match b with
    | false => D₁.outRate u.1 (D₁.out p.1 u.1)
    | true => D₂.outRate u.2 (D₂.out p.2 u.2)
  dissipative := fun b _ => match b with
    | false => fun p u p' h => D₁.dissipative p.1 u.1 p'.1 h.1
    | true => fun p u p' h => D₂.dissipative p.2 u.2 p'.2 h.2

theorem coupledPairLe {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative Nat natOrderedScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Nat natOrderedScale X₂ U₂ Y₂)
    {p p' : X₁ × X₂} {u : U₁ × U₂} (h : D₁.step p.1 u.1 p'.1 ∧ D₂.step p.2 u.2 p'.2) :
    D₁.storage p'.1 + D₂.storage p'.2 +
        (D₁.outRate u.1 (D₁.out p.1 u.1) + D₂.outRate u.2 (D₂.out p.2 u.2)) ≤
      D₁.storage p.1 + D₂.storage p.2 +
        (D₁.inRate u.1 (D₁.out p.1 u.1) + D₂.inRate u.2 (D₂.out p.2 u.2)) :=
  (pairNetwork D₁ D₂).pooledLe natOrderedScaleInterchange (x := p) (x' := p') (u := u) h

theorem DiscreteDissipative.stretchPairedLe {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y)
    (x : Nat → X) (u : Nat → U)
    (hRun : ∀ t, D.step (x t) (u t) (x (t + 1))) :
    ∀ (n S : Nat),
      M.le (M.add (D.storage (x (S + n)))
            (M.sum (steps S n) (fun t => D.outRate (u t) (D.out (x t) (u t)))))
        (M.add (D.storage (x S))
          (M.sum (steps S n) (fun t => D.inRate (u t) (D.out (x t) (u t)))))
  | 0, S => M.leOfEq ((M.addZero (D.storage (x (S + 0)))).trans (M.addZero (D.storage (x S))).symm)
  | n + 1, S =>
    have hIdx : S + (n + 1) = (S + 1) + n :=
      (Nat.add_succ S n).trans (Nat.succ_add S n).symm
    have hStep := D.dissipative (x S) (u S) (x (S + 1)) (hRun S)
    have ih := D.stretchPairedLe hI x u hRun n (S + 1)
    have ih' : M.le (M.add (D.storage (x (S + (n + 1))))
            (M.sum (steps (S + 1) n) (fun t => D.outRate (u t) (D.out (x t) (u t)))))
        (M.add (D.storage (x (S + 1)))
          (M.sum (steps (S + 1) n) (fun t => D.inRate (u t) (D.out (x t) (u t))))) :=
      Eq.subst (motive := fun k =>
        M.le (M.add (D.storage (x k))
              (M.sum (steps (S + 1) n) (fun t => D.outRate (u t) (D.out (x t) (u t)))))
          (M.add (D.storage (x (S + 1)))
            (M.sum (steps (S + 1) n) (fun t => D.inRate (u t) (D.out (x t) (u t)))))) hIdx.symm ih
    M.leTrans
      (M.leOfEq (M.addLeftCommOfInterchange hI _ _ _))
      (M.leTrans
        (M.addLeAdd (M.leRefl _) ih')
        (M.leTrans
          (M.leOfEq ((M.addLeftCommOfInterchange hI _ _ _).trans
            (M.addAssocOfInterchange hI _ _ _).symm))
          (M.leTrans
            (M.addLeAdd hStep (M.leRefl _))
            (M.leOfEq (M.addAssocOfInterchange hI _ _ _)))))

theorem natStretchBalance {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat natOrderedScale X U Y)
    (x : Nat → X) (u : Nat → U)
    (hRun : ∀ t, D.step (x t) (u t) (x (t + 1))) (S n : Nat) :
    D.storage (x (S + n)) + total (steps S n) (fun t => D.outRate (u t) (D.out (x t) (u t))) ≤
      D.storage (x S) + total (steps S n) (fun t => D.inRate (u t) (D.out (x t) (u t))) :=
  have hSumOut := natOrderedScale.sumEqTotal rfl (fun _ _ => rfl)
    (fun t => D.outRate (u t) (D.out (x t) (u t))) (steps S n)
  have hSumIn := natOrderedScale.sumEqTotal rfl (fun _ _ => rfl)
    (fun t => D.inRate (u t) (D.out (x t) (u t))) (steps S n)
  Nat.le_trans
    (Nat.le_of_eq (congrArg (D.storage (x (S + n)) + ·) hSumOut.symm))
    (Nat.le_trans (D.stretchPairedLe natOrderedScaleInterchange x u hRun n S)
      (Nat.le_of_eq (congrArg (D.storage (x S) + ·) hSumIn)))

/-- A non-cancellative `OrderedScale` on `Bool` (`add := or`, `le := fun a b => a = false ∨ b = true`).
Transplanted from retired `Dao.Alignment.BasisPullbacks.boolOrScale`. -/
def boolOrScale : OrderedScale Bool where
  zero := false
  add := Bool.or
  le := fun a b => a = false ∨ b = true
  leRefl := fun b => match b with | false => Or.inl rfl | true => Or.inr rfl
  leTrans := fun {a b c} h1 h2 => match a, b, c, h1, h2 with
    | false, _, _, _, _ => Or.inl rfl
    | _, _, true, _, _ => Or.inr rfl
    | true, false, false, Or.inl h, _ => Bool.noConfusion h
    | true, true, false, _, Or.inl h => Bool.noConfusion h
  zeroAdd := fun b => match b with | false => rfl | true => rfl
  addZero := fun b => match b with | false => rfl | true => rfl
  addLeAdd := fun {a b c d} h1 h2 =>
    match a, b, c, d, h1, h2 with
    | false, _, false, _, _, _ => Or.inl rfl
    | _, true, _, false, _, _ => Or.inr rfl
    | _, true, _, true, _, _ => Or.inr rfl
    | _, false, _, true, _, _ => Or.inr rfl
    | true, false, _, _, Or.inl h, _ => Bool.noConfusion h
    | _, _, true, false, _, Or.inl h => Bool.noConfusion h

/-- Separates right-cancellative `natOrderedScale` from non-cancellative `boolOrScale`
(`true ∨ true ≤ false ∨ true` yet `¬ (true ≤ false)`).
Transplanted from retired `Dao.Alignment.BasisPullbacks.orderedScaleGeneratorWitness`. -/
theorem boolOrScaleNotRightCancellative :
    RightCancellative natOrderedScale ∧ ¬ RightCancellative boolOrScale :=
  ⟨natOrderedScaleRightCancellative,
   fun hCanc =>
     have hLe : boolOrScale.le (boolOrScale.add true true) (boolOrScale.add false true) :=
       Or.inr rfl
     match (show boolOrScale.le true false from hCanc (a := true) (b := false) (c := true) hLe) with
     | Or.inl h => Bool.noConfusion h
     | Or.inr h => Bool.noConfusion h⟩

/-! ## 3. Deadlines & Point of No Return -/

/-- Two level histories agree at every step up to `t`. -/
def AgreeUpTo {C : Type v} (l l' : Nat → C → Nat) (t : Nat) : Prop :=
  ∀ s, s ≤ t → ∀ c, l s c = l' s c

/-- A first failing step, where each step is decided. -/
theorem firstOfDecided {P Q : Nat → Prop} (decided : ∀ t, P t ∨ Q t) :
    ∀ n, (∀ t, t ≤ n → P t) ∨ ∃ m, m ≤ n ∧ Q m ∧ ∀ t, t < m → P t
  | 0 => match decided 0 with
    | .inl holds => .inl fun t le => match t, le with
      | 0, _ => holds
      | _ + 1, le => absurd le (Nat.not_succ_le_zero _)
    | .inr fails => .inr ⟨0, Nat.le_refl 0, fails, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  | n + 1 => match firstOfDecided decided n with
    | .inr ⟨m, le, fails, before⟩ => .inr ⟨m, Nat.le_succ_of_le le, fails, before⟩
    | .inl all => match decided (n + 1) with
      | .inl holds => .inl fun t le => match Nat.lt_or_eq_of_le le with
        | .inl lt => all t (Nat.le_of_lt_succ lt)
        | .inr same => Eq.subst (motive := P) same.symm holds
      | .inr fails => .inr ⟨n + 1, Nat.le_refl _, fails,
          fun t lt => all t (Nat.le_of_lt_succ lt)⟩

def AntitoneNat (Rec : Nat → Prop) : Prop :=
  ∀ ⦃m n : Nat⦄, m ≤ n → Rec n → Rec m

def MonotoneNat (f : Nat → Nat) : Prop :=
  ∀ ⦃m n : Nat⦄, m ≤ n → f m ≤ f n

/-- The first step `N` at which an antitone recoverability predicate `Rec` fails. -/
def CutAt (Rec : Nat → Prop) (N : Nat) : Prop :=
  ¬ Rec N ∧ ∀ n, n < N → Rec n

theorem CutAt.iffLt {Rec : Nat → Prop} (hAnti : AntitoneNat Rec) {N : Nat}
    (cut : CutAt Rec N) {n : Nat} : Rec n ↔ n < N :=
  ⟨fun rec => match Nat.lt_or_ge n N with
     | .inl lt => lt
     | .inr ge => absurd (hAnti ge rec) cut.1,
   cut.2 n⟩

theorem CutAt.unique {Rec : Nat → Prop} {N N' : Nat}
    (cut : CutAt Rec N) (cut' : CutAt Rec N') : N = N' :=
  match Nat.lt_or_ge N N' with
  | .inl lt => absurd (cut'.2 N lt) cut.1
  | .inr ge => match Nat.lt_or_eq_of_le ge with
    | .inl lt => absurd (cut.2 N' lt) cut'.1
    | .inr same => same.symm

theorem cutAtOfPast {Rec : Nat → Prop} (decided : ∀ n, Rec n ∨ ¬ Rec n)
    {n : Nat} (past : ¬ Rec n) : ∃ N, N ≤ n ∧ CutAt Rec N :=
  match firstOfDecided decided n with
  | .inl all => absurd (all n (Nat.le_refl n)) past
  | .inr ⟨m, le, fails, before⟩ => ⟨m, le, fails, before⟩

theorem CutAt.turnInTimeIff {Rec : Nat → Prop} (hAnti : AntitoneNat Rec) {N : Nat}
    (cut : CutAt Rec N) (t δ : Nat) : Rec (t + δ) ↔ t + δ < N :=
  cut.iffLt hAnti

theorem CutAt.lateTurnFails {Rec : Nat → Prop} (hAnti : AntitoneNat Rec) {N : Nat}
    (cut : CutAt Rec N) {t δ : Nat} (hLate : N ≤ t + δ) : ¬ Rec (t + δ) :=
  fun rec => Nat.not_lt_of_ge hLate ((cut.iffLt hAnti).mp rec)

theorem reserveMarginViableIff {floor reserve d : Nat}
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve) :
    floor ≤ reserve - d ↔ d ≤ reserve - floor :=
  (positiveFloor hPosFloor).trans
    ⟨leSubOfAddLe, addLeOfLeSub hInit⟩

/-- **Late-Margin Breach (P2 obstruction, `0` axioms):**
when `0 < floor ≤ reserve` and total drain exceeds headroom (`reserve - floor < d`), the
post-drain reserve drops strictly below `floor`. -/
@[pillar P2 obstruction]
theorem lateMarginBreach {floor reserve d : Nat}
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve) (hTooLate : reserve - floor < d) :
    reserve - d < floor :=
  match Nat.lt_or_ge (reserve - d) floor with
  | .inl hLt => hLt
  | .inr hGe =>
    False.elim (Nat.not_lt_of_ge ((reserveMarginViableIff hPosFloor hInit).mp hGe) hTooLate)

theorem monotoneDrainAntitone {drain : Nat → Nat} (hMono : MonotoneNat drain) (headroom : Nat) :
    AntitoneNat (fun t => drain t ≤ headroom) :=
  fun _ _ hLe hHold => Nat.le_trans (hMono hLe) hHold

theorem monotoneReserveAntitone {floor reserve : Nat} {drain : Nat → Nat}
    (hPosFloor : 0 < floor) (hInit : floor ≤ reserve) (hMono : MonotoneNat drain) :
    AntitoneNat (fun t => floor ≤ reserve - drain t) :=
  fun _ _ hLe hHold =>
    (reserveMarginViableIff hPosFloor hInit).mpr
      (Nat.le_trans (hMono hLe) ((reserveMarginViableIff hPosFloor hInit).mp hHold))

/-- Recoverable at step `N`: some feasible course agreeing with `l` through `N` satisfies `keeps`. -/
def Recoverable {C : Type v} (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) : Prop :=
  ∃ l', feasible l' ∧ AgreeUpTo l' l N ∧ keeps l'

/-- The point of no return of a course: the first step at which it is not recoverable. -/
def NoReturnAt {C : Type v} (feasible keeps : (Nat → C → Nat) → Prop) (l : Nat → C → Nat) (N : Nat) : Prop :=
  CutAt (Recoverable feasible keeps l) N

theorem Recoverable.earlier {C : Type v} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N : Nat} (rec : Recoverable feasible keeps l N) {n : Nat} (le : n ≤ N) :
    Recoverable feasible keeps l n :=
  match rec with
  | ⟨l', fe, agree, keep⟩ => ⟨l', fe, fun s le' => agree s (Nat.le_trans le' le), keep⟩

theorem NoReturnAt.recoverableIff {C : Type v} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N : Nat} (point : NoReturnAt feasible keeps l N) {n : Nat} :
    Recoverable feasible keeps l n ↔ n < N :=
  CutAt.iffLt (fun _ _ le rec => rec.earlier le) point

theorem NoReturnAt.unique {C : Type v} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N N' : Nat} (point : NoReturnAt feasible keeps l N)
    (point' : NoReturnAt feasible keeps l N') : N = N' :=
  CutAt.unique point point'

theorem NoReturnAt.parts {C : Type v} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} {N : Nat} (point : NoReturnAt feasible keeps l (N + 1)) :
    (∃ l', feasible l' ∧ AgreeUpTo l' l N ∧ keeps l') ∧
      ∀ l', feasible l' → AgreeUpTo l' l (N + 1) → ¬ keeps l' :=
  ⟨point.2 N (Nat.lt_succ_self N), fun l' fe agree keep => point.1 ⟨l', fe, agree, keep⟩⟩

theorem noReturnAtOfPast {C : Type v} {feasible keeps : (Nat → C → Nat) → Prop}
    {l : Nat → C → Nat} (decided : ∀ n, Recoverable feasible keeps l n ∨
      ¬ Recoverable feasible keeps l n) {n : Nat} (past : ¬ Recoverable feasible keeps l n) :
    ∃ N, N ≤ n ∧ NoReturnAt feasible keeps l N :=
  cutAtOfPast decided past

/-! ## 4. `SeamLoop` `AG EF` `OpenFuture` Race -/

/-- `AG EF` open-future property: every state `t` reachable from `s` stays `Safe` and can reach
some `u` satisfying `Recover`. -/
def OpenFuture {S : Type u} {A : Type v} (P : Process S A) (Safe Recover : S → Prop) (s : S) : Prop :=
  ∀ t, Reach P s t → Safe t ∧ ∃ u, Reach P t u ∧ Recover u

theorem OpenFuture.toViabilityKernel {S : Type u} {A : Type v}
    {P : Process S A} {Safe Recover : S → Prop} {s : S}
    (hOpen : OpenFuture P Safe Recover s) : ViabilityKernel P Safe s :=
  fun t hReach => (hOpen t hReach).1

/-- Three-valued finite-horizon monitor verdict (passing stays `.u`, never `.t`). -/
inductive MonitorVerdict where
  | t
  | f
  | u
  deriving BEq, DecidableEq

/-- Observed prefix `0..T` (`T + 1` steps) of an observation stream. -/
def tracePrefix {Obs : Type} (obsTr : Nat → Obs) (T : Nat) : List Obs :=
  (steps 0 (T + 1)).map obsTr

/-- Observation-projected stream `t ↦ obs (tr t)`. -/
def upStreamOf {S Obs : Type} (obs : S → Obs) (tr : Nat → S) : Nat → Obs :=
  fun t => obs (tr t)

theorem listMapCongrOn {α β : Type} {f g : α → β} :
    ∀ {l : List α}, (∀ x, x ∈ l → f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, al =>
    show f a :: l.map f = g a :: l.map g from
      congr (congrArg List.cons (al a (.head l))) (listMapCongrOn fun x m => al x (.tail a m))

theorem tracePrefixEqOfAgree {Obs : Type} {f g : Nat → Obs} {T : Nat}
    (agree : ∀ t, t ≤ T → f t = g t) : tracePrefix f T = tracePrefix g T := by
  unfold tracePrefix
  have hall : ∀ t, t ∈ steps 0 (T + 1) → f t = g t := by
    intro t mem
    have hb := betweenOfMemSteps mem
    have hlt : t < T + 1 := Nat.lt_of_lt_of_le hb.2 (Nat.le_of_eq (Nat.zero_add (T + 1)))
    exact agree t (Nat.le_of_lt_succ hlt)
  exact listMapCongrOn hall

theorem stepsAppendLast : ∀ s n : Nat, steps s (n + 1) = steps s n ++ [s + n]
  | s, 0 => by show [s] = [] ++ [s + 0]; rw [Nat.add_zero]; rfl
  | s, n + 1 => by
    show s :: steps (s + 1) (n + 1) = (s :: steps (s + 1) n) ++ [s + (n + 1)]
    rw [stepsAppendLast (s + 1) n]
    have hEq : s + 1 + n = s + (n + 1) := (Nat.add_right_comm s 1 n).trans (Nat.add_assoc s n 1)
    rw [hEq]; rfl

theorem listMapAppend {α β : Type} (f : α → β) :
    ∀ xs ys : List α, (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (_ :: ·) (listMapAppend f xs ys)

theorem tracePrefixSucc {Obs : Type} (f : Nat → Obs) (t : Nat) :
    tracePrefix f (t + 1) = tracePrefix f t ++ [f (t + 1)] := by
  unfold tracePrefix
  rw [stepsAppendLast 0 (t + 1), listMapAppend, Nat.zero_add]
  rfl

/-- Decidable finite-horizon premise monitor (`refutes = true` signals refutation). -/
structure PremiseMonitor (Obs : Type) where
  refutes : List Obs → Bool

/-- Soundness: a monitor never fires on any prefix of a trace satisfying `Premise`. -/
def MonitorSound {S Obs : Type} (Premise : (Nat → S) → Prop) (obs : S → Obs)
    (m : PremiseMonitor Obs) : Prop :=
  ∀ (tr : Nat → S) (T : Nat), Premise tr → m.refutes (tracePrefix (upStreamOf obs tr) T) = false

/-- Early refutation: `m` fires at some step `T` where the system has not yet collapsed. -/
def RefutesBeforeCollapse {S Obs : Type} (Collapsed : S → Prop) (obs : S → Obs)
    (m : PremiseMonitor Obs) (tr : Nat → S) : Prop :=
  ∃ T : Nat, m.refutes (tracePrefix (upStreamOf obs tr) T) = true ∧ ¬ Collapsed (tr T)

def monitorVerdict {Obs : Type} (m : PremiseMonitor Obs) (pref : List Obs) : MonitorVerdict :=
  cond (m.refutes pref) .f .u

theorem monitorVerdictNeverTrue {Obs : Type} (m : PremiseMonitor Obs) (pref : List Obs) :
    monitorVerdict m pref ≠ .t := by
  unfold monitorVerdict
  cases m.refutes pref with
  | true => exact fun h => MonitorVerdict.noConfusion h
  | false => exact fun h => MonitorVerdict.noConfusion h

theorem monitorVerdictSoundRefuted {S Obs : Type} {Premise : (Nat → S) → Prop} {obs : S → Obs}
    {m : PremiseMonitor Obs} (hsound : MonitorSound Premise obs m) {tr : Nat → S} {T : Nat}
    (hf : monitorVerdict m (tracePrefix (upStreamOf obs tr) T) = .f) : ¬ Premise tr := by
  intro hp
  have hfalse : m.refutes (tracePrefix (upStreamOf obs tr) T) = false := hsound tr T hp
  unfold monitorVerdict at hf
  rw [hfalse] at hf
  exact MonitorVerdict.noConfusion hf

theorem noGreenLightFromAgreement {S Obs : Type}
    (Premise : (Nat → S) → Prop) (obs : S → Obs) (T : Nat)
    (tr₁ tr₂ : Nat → S) (hGood : Premise tr₁)
    (hAgree : ∀ t, t ≤ T → obs (tr₁ t) = obs (tr₂ t))
    (m : PremiseMonitor Obs) (hSound : MonitorSound Premise obs m) :
    ∀ t, t ≤ T →
      let pref := tracePrefix (upStreamOf obs tr₂) t
      m.refutes pref = false ∧ monitorVerdict m pref = .u ∧ monitorVerdict m pref ≠ .t := by
  intro t ht
  have hPref : tracePrefix (upStreamOf obs tr₂) t = tracePrefix (upStreamOf obs tr₁) t :=
    tracePrefixEqOfAgree fun k hk => (hAgree k (Nat.le_trans hk ht)).symm
  have hFalse : m.refutes (tracePrefix (upStreamOf obs tr₂) t) = false := by
    rw [hPref]
    exact hSound tr₁ t hGood
  have hVerd : monitorVerdict m (tracePrefix (upStreamOf obs tr₂) t) = .u := by
    unfold monitorVerdict
    rw [hFalse]
    rfl
  exact ⟨hFalse, hVerd, monitorVerdictNeverTrue m _⟩

/-- Bounded linear reserve depletion predicate: monotone non-increasing, step drop `≤ drainMax`. -/
def BoundedLinearReserve (drainMax : Nat) (tr : Nat → Nat) : Prop :=
  ∀ t, tr (t + 1) ≤ tr t ∧ tr t - tr (t + 1) ≤ drainMax

/-- 1-step violation detector over reserve traces: fires if any adjacent drop exceeds `drainMax`. -/
def hasStepDropAbove (drainMax : Nat) : List Nat → Bool
  | [] => false
  | _ :: [] => false
  | a :: b :: rest => Nat.blt drainMax (a - b) || hasStepDropAbove drainMax (b :: rest)

def stepViolationMonitor (drainMax : Nat) : PremiseMonitor Nat :=
  ⟨hasStepDropAbove drainMax⟩

theorem hasStepDropAboveFalseOfBounded (drainMax : Nat) (tr : Nat → Nat)
    (hb : BoundedLinearReserve drainMax tr) :
    ∀ S len : Nat, hasStepDropAbove drainMax ((steps S len).map tr) = false
  | _, 0 => rfl
  | _, 1 => rfl
  | S, k + 2 => by
    have hunfold : hasStepDropAbove drainMax ((steps S (k + 2)).map tr) =
        (Nat.blt drainMax (tr S - tr (S + 1)) ||
          hasStepDropAbove drainMax ((steps (S + 1) (k + 1)).map tr)) := rfl
    rw [hunfold]
    have hdrop : Nat.blt drainMax (tr S - tr (S + 1)) = false :=
      natBltFalseIff.mpr (hb S).2
    have hrest := hasStepDropAboveFalseOfBounded drainMax tr hb (S + 1) (k + 1)
    rw [hdrop, hrest]
    rfl

theorem stepViolationMonitorSound (drainMax : Nat) :
    MonitorSound (BoundedLinearReserve drainMax) id (stepViolationMonitor drainMax) :=
  fun tr T hb => hasStepDropAboveFalseOfBounded drainMax tr hb 0 (T + 1)

theorem hasStepDropAboveTrueOfDrop (drainMax : Nat) (tr : Nat → Nat) :
    ∀ S n t : Nat, S ≤ t → t ≤ S + n → drainMax < tr t - tr (t + 1) →
      hasStepDropAbove drainMax ((steps S (n + 2)).map tr) = true
  | S, 0, t, hS, hEnd, hlt => by
    have heq : t = S := Nat.le_antisymm hEnd hS
    subst heq
    have hunfold : hasStepDropAbove drainMax ((steps t 2).map tr) =
        (Nat.blt drainMax (tr t - tr (t + 1)) || false) := rfl
    rw [hunfold, natBltTrueIff.mpr hlt]
    rfl
  | S, n + 1, t, hS, hEnd, hlt => by
    have hunfold : hasStepDropAbove drainMax ((steps S (n + 1 + 2)).map tr) =
        (Nat.blt drainMax (tr S - tr (S + 1)) ||
          hasStepDropAbove drainMax ((steps (S + 1) (n + 2)).map tr)) := rfl
    rw [hunfold]
    match Nat.eq_or_lt_of_le hS with
    | .inl same =>
      subst same
      rw [natBltTrueIff.mpr hlt]
      rfl
    | .inr gt =>
      have hEnd' : t ≤ (S + 1) + n :=
        Nat.le_trans hEnd (Nat.le_of_eq (Nat.add_right_comm S n 1))
      have ih := hasStepDropAboveTrueOfDrop drainMax tr (S + 1) n t gt hEnd' hlt
      rw [ih]
      cases Nat.blt drainMax (tr S - tr (S + 1)) <;> rfl

/-- Closed-loop plant dynamics: reserve readout, draining step, switchover transition, safe step. -/
structure MonitorControlledPlant (S : Type) where
  res : S → Nat
  drainStep : Nat → S → S
  switchStep : S → S
  safeStep : S → S

/-- Unswitched raw draining orbit of `P` starting from `s₀`. -/
def rawDrainOrbit {S : Type} (P : MonitorControlledPlant S) (s₀ : S) : Nat → S
  | 0 => s₀
  | t + 1 => P.drainStep t (rawDrainOrbit P s₀ t)

/-- Closed-loop state `(actualPlantState, switchedFlag, observedHistory)`. -/
abbrev LoopState (S Obs : Type) := S × Bool × List Obs

/-- Single closed-loop step driven by a `PremiseMonitor Obs`. -/
def monitorLoopStep {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (t : Nat) (ls : LoopState S Obs) : LoopState S Obs :=
  if ls.2.1 then
    let s' := P.safeStep ls.1
    (s', true, ls.2.2 ++ [obs s'])
  else if m.refutes ls.2.2 then
    let s' := P.switchStep ls.1
    (s', true, ls.2.2 ++ [obs s'])
  else
    let s' := P.drainStep t ls.1
    (s', false, ls.2.2 ++ [obs s'])

/-- Actual closed-loop monitor-controlled orbit of `P` under `(obs, m)` from `s₀`. -/
def monitorControlledOrbit {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (s₀ : S) : Nat → LoopState S Obs
  | 0 => (s₀, false, [obs s₀])
  | t + 1 => monitorLoopStep P obs m t (monitorControlledOrbit P obs m s₀ t)

theorem monitorControlledOrbitBeforeRefute {S Obs : Type} (P : MonitorControlledPlant S)
    (obs : S → Obs) (m : PremiseMonitor Obs) (s₀ : S) :
    ∀ t : Nat,
      (∀ k, k < t → m.refutes (tracePrefix (upStreamOf obs (rawDrainOrbit P s₀)) k) = false) →
      monitorControlledOrbit P obs m s₀ t =
        (rawDrainOrbit P s₀ t, false, tracePrefix (upStreamOf obs (rawDrainOrbit P s₀)) t)
  | 0, _ => rfl
  | t + 1, hPrior => by
    have ih := monitorControlledOrbitBeforeRefute P obs m s₀ t
      (fun k hk => hPrior k (Nat.lt_succ_of_lt hk))
    have hFalse := hPrior t (Nat.lt_succ_self t)
    show monitorLoopStep P obs m t (monitorControlledOrbit P obs m s₀ t) = _
    rw [ih]
    unfold monitorLoopStep
    dsimp only
    rw [hFalse, tracePrefixSucc]
    rfl

theorem monitorControlledOrbitPostSafe {S Obs : Type} (P : MonitorControlledPlant S)
    (obs : S → Obs) (m : PremiseMonitor Obs) (s₀ : S) (floor t₀ : Nat)
    (hSafePres : ∀ s, floor ≤ P.res s → floor ≤ P.res (P.safeStep s))
    (hSw : (monitorControlledOrbit P obs m s₀ t₀).2.1 = true)
    (hFloor : floor ≤ P.res (monitorControlledOrbit P obs m s₀ t₀).1) :
    ∀ d : Nat,
      (monitorControlledOrbit P obs m s₀ (t₀ + d)).2.1 = true ∧
      floor ≤ P.res (monitorControlledOrbit P obs m s₀ (t₀ + d)).1
  | 0 => ⟨hSw, hFloor⟩
  | d + 1 => by
    obtain ⟨hSwD, hFlD⟩ := monitorControlledOrbitPostSafe P obs m s₀ floor t₀ hSafePres hSw hFloor d
    show (monitorLoopStep P obs m (t₀ + d) (monitorControlledOrbit P obs m s₀ (t₀ + d))).2.1 = true ∧
      floor ≤ P.res (monitorLoopStep P obs m (t₀ + d) (monitorControlledOrbit P obs m s₀ (t₀ + d))).1
    unfold monitorLoopStep
    rw [hSwD]
    exact ⟨rfl, hSafePres _ hFlD⟩

/-- Autonomous deterministic step process over `(t, ls) : Nat × LoopState S Obs`. -/
def monitorLoopProcess {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) : Process (Nat × LoopState S Obs) Unit :=
  detProcess (fun st => (st.1 + 1, monitorLoopStep P obs m st.1 st.2))

def monitorLoopProcessRun {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (s₀ : S) : Run (monitorLoopProcess P obs m) where
  state t := (t, monitorControlledOrbit P obs m s₀ t)
  act _ := ()
  step _ := rfl

theorem traceMonitorLoopProcessEq {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (s₀ : S) :
    ∀ {w : List Unit} {n : Nat} {u : Nat × LoopState S Obs},
      Trace (monitorLoopProcess P obs m) (n, monitorControlledOrbit P obs m s₀ n) w u →
      u = (n + w.length, monitorControlledOrbit P obs m s₀ (n + w.length))
  | [], n, _, hTr => (traceNilIff.mp hTr).symm
  | _ :: ws, n, u, hTr => by
    obtain ⟨mid, hStep, rest⟩ := traceConsIff.mp hTr
    have hNext : mid = (n + 1, monitorControlledOrbit P obs m s₀ (n + 1)) := hStep
    have rest' : Trace (monitorLoopProcess P obs m)
        (n + 1, monitorControlledOrbit P obs m s₀ (n + 1)) ws u :=
      hNext ▸ rest
    have ih := traceMonitorLoopProcessEq P obs m s₀ rest'
    have hIdx : n + 1 + ws.length = n + (ws.length + 1) :=
      (Nat.add_assoc n 1 ws.length).trans (congrArg (n + ·) (Nat.add_comm 1 ws.length))
    exact hIdx ▸ ih

theorem reachMonitorLoopProcess {S Obs : Type} (P : MonitorControlledPlant S) (obs : S → Obs)
    (m : PremiseMonitor Obs) (s₀ : S) (n : Nat) :
    ∀ d : Nat, Reach (monitorLoopProcess P obs m)
      (n, monitorControlledOrbit P obs m s₀ n)
      (n + d, monitorControlledOrbit P obs m s₀ (n + d)) :=
  fun d => (monitorLoopProcessRun P obs m s₀).reach n d

/-- **Closed-Loop `SeamLoop` `AG EF` `OpenFuture` Race (`monitorPlantEarlySavesVsBlindCollapse`):**
Given a `MonitorControlledPlant P` whose unswitched `rawDrainOrbit` hits its `CutAt` deadline at
`tDead` (`res = 0`):
1. An early sound monitor firing at `tRef < tDead` switches the closed-loop orbit before `tDead`,
   entering both `ViabilityKernel` and `AG EF` `OpenFuture` for `floor ≤ res` and recovery into
   the switched safe regime for all time `t : Nat`.
2. Any sound `obs₂`-only monitor matching an honest run `trHon` through `tDead` stays `.u`, fails
   to switch before collapse (`switched = false`, `res = 0` at `tDead`), and fails `ViabilityKernel`
   when `0 < floor`. -/
theorem monitorPlantEarlySavesVsBlindCollapse
    {S Obs₁ Obs₂ : Type} (P : MonitorControlledPlant S) (s₀ : S)
    (tRef tDead floor : Nat) (hFloorPos : 0 < floor) (hBefore : tRef < tDead)
    (hCut : CutAt (fun t => floor ≤ P.res (rawDrainOrbit P s₀ t)) tDead)
    (hSafePres : ∀ s, floor ≤ P.res s → floor ≤ P.res (P.safeStep s))
    (hRawDead : P.res (rawDrainOrbit P s₀ tDead) = 0)
    -- Channel 1: timely sound refutation
    (Premise₁ : (Nat → S) → Prop) (obs₁ : S → Obs₁)
    (m₁ : PremiseMonitor Obs₁) (hSound₁ : MonitorSound Premise₁ obs₁ m₁)
    (hPrior : ∀ k, k < tRef → m₁.refutes (tracePrefix (upStreamOf obs₁ (rawDrainOrbit P s₀)) k) = false)
    (hFire : m₁.refutes (tracePrefix (upStreamOf obs₁ (rawDrainOrbit P s₀)) tRef) = true)
    (hSwitchHeadroom : floor ≤ P.res (P.switchStep (rawDrainOrbit P s₀ tRef)))
    -- Channel 2: blind / gamed facade channel
    (Premise₂ : (Nat → S) → Prop) (obs₂ : S → Obs₂) (trHon : Nat → S)
    (hHon : Premise₂ trHon)
    (hAgree : ∀ t, t ≤ tDead → obs₂ (trHon t) = obs₂ (rawDrainOrbit P s₀ t)) :
    let initSt₁ := (0, monitorControlledOrbit P obs₁ m₁ s₀ 0)
    let Safe : Nat × LoopState S Obs₁ → Prop := fun st => floor ≤ P.res st.2.1
    let Recover : Nat × LoopState S Obs₁ → Prop := fun st => st.2.2.1 = true ∧ floor ≤ P.res st.2.1
    (¬ Premise₁ (rawDrainOrbit P s₀) ∧
      (monitorControlledOrbit P obs₁ m₁ s₀ (tRef + 1)).2.1 = true ∧
      (monitorControlledOrbit P obs₁ m₁ s₀ tDead).2.1 = true ∧
      (∀ t : Nat, floor ≤ P.res (monitorControlledOrbit P obs₁ m₁ s₀ t).1) ∧
      ViabilityKernel (monitorLoopProcess P obs₁ m₁) Safe initSt₁ ∧
      OpenFuture (monitorLoopProcess P obs₁ m₁) Safe Recover initSt₁) ∧
    (∀ m₂ : PremiseMonitor Obs₂, MonitorSound Premise₂ obs₂ m₂ →
      (∀ t, t ≤ tDead → monitorVerdict m₂ (tracePrefix (upStreamOf obs₂ (rawDrainOrbit P s₀)) t) = .u) ∧
      (monitorControlledOrbit P obs₂ m₂ s₀ tDead).2.1 = false ∧
      P.res (monitorControlledOrbit P obs₂ m₂ s₀ tDead).1 = 0 ∧
      ¬ ViabilityKernel (monitorLoopProcess P obs₂ m₂)
          (fun st => floor ≤ P.res st.2.1) (0, monitorControlledOrbit P obs₂ m₂ s₀ 0)) := by
  intro initSt₁ Safe Recover
  have hPreFloor : ∀ t, t ≤ tRef → floor ≤ P.res (rawDrainOrbit P s₀ t) :=
    fun t ht => hCut.2 t (Nat.lt_of_le_of_lt ht hBefore)
  have hNotPrem : ¬ Premise₁ (rawDrainOrbit P s₀) :=
    monitorVerdictSoundRefuted hSound₁ (by unfold monitorVerdict; rw [hFire]; rfl)
  have hAtRef := monitorControlledOrbitBeforeRefute P obs₁ m₁ s₀ tRef hPrior
  have hSwitchedAt :
      (monitorControlledOrbit P obs₁ m₁ s₀ (tRef + 1)).2.1 = true ∧
      floor ≤ P.res (monitorControlledOrbit P obs₁ m₁ s₀ (tRef + 1)).1 := by
    show (monitorLoopStep P obs₁ m₁ tRef (monitorControlledOrbit P obs₁ m₁ s₀ tRef)).2.1 = true ∧
      floor ≤ P.res (monitorLoopStep P obs₁ m₁ tRef (monitorControlledOrbit P obs₁ m₁ s₀ tRef)).1
    rw [hAtRef]; unfold monitorLoopStep; dsimp only; rw [hFire]
    exact ⟨rfl, hSwitchHeadroom⟩
  have hPostAll := monitorControlledOrbitPostSafe P obs₁ m₁ s₀ floor (tRef + 1)
    hSafePres hSwitchedAt.1 hSwitchedAt.2
  have hDeadSw : (monitorControlledOrbit P obs₁ m₁ s₀ tDead).2.1 = true := by
    obtain ⟨d, hd⟩ := leDest hBefore
    rw [hd]; exact (hPostAll d).1
  have hAllFloor : ∀ t : Nat, floor ≤ P.res (monitorControlledOrbit P obs₁ m₁ s₀ t).1 := by
    intro t
    cases Nat.le_or_ge t tRef with
    | inl hle =>
      have hBef := monitorControlledOrbitBeforeRefute P obs₁ m₁ s₀ t
        (fun k hk => hPrior k (Nat.lt_of_lt_of_le hk hle))
      rw [hBef]; exact hPreFloor t hle
    | inr hgt =>
      cases Nat.eq_or_lt_of_le hgt with
      | inl heq => rw [← heq, hAtRef]; exact hPreFloor tRef (Nat.le_refl tRef)
      | inr hstrict =>
        obtain ⟨d, hd⟩ := leDest hstrict
        rw [hd]; exact (hPostAll d).2
  have hOpen : OpenFuture (monitorLoopProcess P obs₁ m₁) Safe Recover initSt₁ := by
    intro st ⟨w, hTr⟩
    have hEq := traceMonitorLoopProcessEq P obs₁ m₁ s₀ (n := 0) hTr
    have hZero : 0 + w.length = w.length := Nat.zero_add w.length
    have hStEq : st = (w.length, monitorControlledOrbit P obs₁ m₁ s₀ w.length) :=
      hEq.trans (congrArg (fun k => (k, monitorControlledOrbit P obs₁ m₁ s₀ k)) hZero)
    subst hStEq
    refine ⟨hAllFloor w.length, ?_⟩
    cases Nat.le_or_ge w.length (tRef + 1) with
    | inl hLe =>
      obtain ⟨d, hd⟩ := leDest hLe
      have hReach := reachMonitorLoopProcess P obs₁ m₁ s₀ w.length d
      rw [← hd] at hReach
      exact ⟨(tRef + 1, monitorControlledOrbit P obs₁ m₁ s₀ (tRef + 1)), hReach, hSwitchedAt⟩
    | inr hGe =>
      obtain ⟨d, hd⟩ := leDest hGe
      have hRec : Recover (w.length, monitorControlledOrbit P obs₁ m₁ s₀ w.length) := by
        rw [hd]; exact hPostAll d
      exact ⟨(w.length, monitorControlledOrbit P obs₁ m₁ s₀ w.length),
        Reach.refl (monitorLoopProcess P obs₁ m₁) _, hRec⟩
  refine ⟨⟨hNotPrem, hSwitchedAt.1, hDeadSw, hAllFloor, hOpen.toViabilityKernel, hOpen⟩,
    fun m₂ hSound₂ => ?_⟩
  have hNoGreen := noGreenLightFromAgreement Premise₂ obs₂ tDead trHon
    (rawDrainOrbit P s₀) hHon hAgree m₂ hSound₂
  have hBlindDead := monitorControlledOrbitBeforeRefute P obs₂ m₂ s₀ tDead
    (fun k hk => (hNoGreen k (Nat.le_of_lt hk)).1)
  have hNotViab : ¬ ViabilityKernel (monitorLoopProcess P obs₂ m₂)
      (fun st => floor ≤ P.res st.2.1) (0, monitorControlledOrbit P obs₂ m₂ s₀ 0) := by
    intro hViab
    have hReach := reachMonitorLoopProcess P obs₂ m₂ s₀ 0 tDead
    rw [Nat.zero_add] at hReach
    have hFloorDead := hViab (tDead, monitorControlledOrbit P obs₂ m₂ s₀ tDead) hReach
    rw [hBlindDead, hRawDead] at hFloorDead
    exact Nat.not_lt_of_ge hFloorDead hFloorPos
  refine ⟨fun t ht => (hNoGreen t ht).2.1, ?_, ?_, hNotViab⟩
  · rw [hBlindDead]
  · rw [hBlindDead]; exact hRawDead

end Dao.Core.Persistence
