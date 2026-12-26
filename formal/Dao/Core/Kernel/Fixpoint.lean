prelude
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation

set_option genInjectivity false

/-!
# Impredicative Fixed Points & Viability Kernels

**Main theorem.** `kernelIffGfp`: `ViabilityKernel` coincides with the greatest fixed point `Gfp` of `guardBoxOp`.

**Proved inside this model:** Knaster-Tarski greatest/least fixed points (`Gfp`, `Lfp`), guarded box operator, `BestSound`, `ViabilityKernel`, `lfpBoxNonrecurrent`, and transplanted witnesses `gfpRejectsStepOutState` and `natLtLfpNonrecurrentWitness`.

**External assumptions & scope:** Carrier-polymorphic predicates over `Process`; no metric/real structure or normative claims. Built over `prelude` + `Init.Data.List.Basic`.
-/

namespace Dao.Core.Kernel.Fixpoint

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation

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
  Exists fun K => PostFixed F K ∧ K x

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
  Exists fun y => R x y ∧ P y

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
      ∀ t, (Exists fun as => Trace P s as t) → guard t :=
  ⟨fun ⟨_, hPost, hs⟩ t ⟨_, hTr⟩ => (hPost t (postFixedTracePreserved hPost hTr hs)).1,
   fun hReach =>
     ⟨fun u => ∀ t, (Exists fun as => Trace P u as t) → guard t,
      fun u hu => ⟨hu u ⟨[], .nil u⟩, fun _ ⟨a, hStep⟩ t ⟨as, hTr⟩ => hu t ⟨a :: as, .cons hStep hTr⟩⟩,
      hReach⟩⟩

/-- Certificate characterization of `gfpStepViability`. -/
theorem gfpStepViabilityIffCert {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (s : S) :
    Gfp (guardBoxOp (stepRel P) guard) s ↔
      Exists fun K : S → Prop => K s ∧ (∀ x, K x → guard x) ∧ (∀ x a y, P.step x a y → K x → K y) :=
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
  Exists fun y => R₁ x y ∧ R₂ y z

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
    ¬ ∀ N, T ≤ N → ¬¬ Exists fun t => N ≤ t ∧ R (g N) (g (t + 1)) :=
  fun hRec =>
    (hLfp (fun x => ∀ T', g T' = x →
        (∀ N, T' ≤ N → ¬¬ Exists fun t => N ≤ t ∧ R (g N) (g (t + 1))) → False)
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
    ¬ ∀ N, T ≤ N → ¬¬ Exists fun t => N ≤ t ∧ F (g t) (g (t + 1)) :=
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
    ViabilityKernel P guard s ↔ Exists fun K : S → Prop => K s ∧ ViabilityCert P guard K :=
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
`Unfolding.stepRel` (`Fixpoint.relClosure`, `0` axioms). -/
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
    ¬ ∀ N, 1 ≤ N → ¬¬ Exists fun t => N ≤ t ∧ ltRel N (t + 1) :=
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

end Dao.Core.Kernel.Fixpoint
