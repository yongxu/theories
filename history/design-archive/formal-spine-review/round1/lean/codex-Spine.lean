import Dao.Core.Persistence
import Dao.Core.Boundaries
import Dao.Core.ScaleUnit

namespace SpineRoundTwo
open Dao.Core.Arithmetic Dao.Core.Observation Dao.Core.Unfolding
open Dao.Core.Persistence Dao.Core.Boundaries
universe u v w

theorem m4 {X : Type u} {S : Type v}
    (q : X → S) (T : X → X → Prop) (R : S → S → Prop) :
    (∀ p : S → Prop, Closed R p → Closed T (p ∘ q)) ↔
      ∀ x y, T x y → relClosure R (q x) (q y) :=
  ⟨fun h x y e p hp hx => h p hp x hx y e,
   fun h p hp x hx y e => h x y e p hp hx⟩

theorem closureStepIffReach {S : Type u} {A : Type v}
    (P : Process S A) (s t : S) : relClosure (stepRel P) s t ↔ Reach P s t :=
  ⟨fun h => h (Reach P s)
      (fun _ path _ ⟨_, edge⟩ => Reach.trans path (Reach.ofStep edge)) (Reach.refl P s),
   fun path _ hc hs => (closedIffProcessInvariant.mp hc).reach path hs⟩

theorem m5 {X : Type u} {Z : Type v} {A : Type w}
    (P : Process X A) (Q : Process Z A) (q : X → Z)
    (h : ∀ s a z, Q.step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z)
    (G : Z → Prop) (s : X) :
    ViabilityKernel P (G ∘ q) s ↔ ViabilityKernel Q G (q s) := by
  have tr := (localExactIffTraceExact (P := P) (Q := Q) (q := q)).mp h
  constructor
  · intro safe z ⟨as, path⟩
    obtain ⟨t, lifted, eq⟩ := (tr s as z).mp path
    exact Eq.subst (motive := G) eq (safe t ⟨as, lifted⟩)
  · intro safe t ⟨as, path⟩
    exact safe (q t) ⟨as, (tr s as (q t)).mpr ⟨t, path, rfl⟩⟩

theorem m5Gfp {X : Type u} {Z : Type v} {A : Type w}
    (P : Process X A) (Q : Process Z A) (q : X → Z)
    (h : ∀ s a z, Q.step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z)
    (G : Z → Prop) (s : X) :
    Gfp (guardBoxOp (stepRel P) (G ∘ q)) s ↔
      Gfp (guardBoxOp (stepRel Q) G) (q s) :=
  kernelIffGfp.symm.trans ((m5 P Q q h G s).trans kernelIffGfp)

def late {A : Type} (a b : A) (T n : Nat) : A := if n ≤ T then a else b

theorem m3 {A : Type} (a b : A) (ab : a ≠ b)
    (D : (Nat → A) → Prop) (good : D (fun _ => a))
    (extend : ∀ T, D (late a b T)) (T : Nat) (alarm : List A → Bool)
    (sound : ∀ x, D x → (∀ n, x n = x 0) → alarm (tracePrefix x T) = false) :
    ∃ x, D x ∧ (∀ n, n ≤ T → x n = a) ∧ x (T + 1) = b ∧
      (¬ ∀ n, x n = x 0) ∧ alarm (tracePrefix x T) = false := by
  let x := late a b T
  have pre : ∀ n, n ≤ T → x n = a := fun _ hn => itePos' hn
  have next : x (T + 1) = b := iteNeg' (Nat.not_succ_le_self T)
  have eq := tracePrefixEqOfAgree (f := fun _ => a) (g := x)
    (T := T) (fun n hn => (pre n hn).symm)
  exact ⟨x, extend T, pre, next,
    fun h => ab ((pre 0 (Nat.zero_le T)).symm.trans ((h (T + 1)).symm.trans next)),
    (congrArg alarm eq).symm.trans (sound (fun _ => a) good (fun _ => rfl))⟩

theorem m3Split {Tr : Type u} {Obs : Type v}
    (D Safe : Tr → Prop) (prefixOf : Nat → Tr → Obs)
    (split : ∀ T, ∃ g b, D g ∧ D b ∧ prefixOf T g = prefixOf T b ∧ Safe g ∧ ¬ Safe b)
    (T : Nat) (alarm : Obs → Bool)
    (sound : ∀ x, D x → Safe x → alarm (prefixOf T x) = false) :
    ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false := by
  obtain ⟨g, b, dg, db, eq, sg, sb⟩ := split T
  exact ⟨b, db, sb, soundPrefixMonitorPassesBad prefixOf T
    (TailProp := fun x => D x ∧ Safe x) eq ⟨dg, sg⟩ alarm (fun x hx => sound x hx.1 hx.2)⟩

#print axioms m4
#print axioms closureStepIffReach
#print axioms m5
#print axioms m5Gfp
#print axioms m3
#print axioms m3Split
open Dao.Core.ScaleUnit

def observedProcess {X : Type u} {Z : Type v} {A : Type w}
    (P : Process X A) (q : X → Z) : Process Z A where
  step z a z' := ∃ s t, q s = z ∧ P.step s a t ∧ q t = z'

theorem exactObservedIff {X : Type u} {Z : Type v} {A : Type w}
    (P : Process X A) (q : X → Z) :
    (∀ s a z, (observedProcess P q).step (q s) a z ↔
      ∃ t, P.step s a t ∧ q t = z) ↔
    (∀ s s', q s = q s' → ∀ a z,
      (∃ t, P.step s a t ∧ q t = z) ↔
      (∃ t, P.step s' a t ∧ q t = z)) := by
  constructor
  · intro h s s' eq a z
    exact (h s a z).symm.trans ((Iff.of_eq (congrArg
      (fun k => (observedProcess P q).step k a z) eq)).trans (h s' a z))
  · intro h s a z
    constructor
    · rintro ⟨r, t, eq, edge, val⟩
      exact (h r s eq a z).mp ⟨t, edge, val⟩
    · rintro ⟨t, edge, val⟩
      exact ⟨s, t, rfl, edge, val⟩

def gatedWeb : CoupledZiWeb Bool Bool Bool (Bool × Bool) Bool Bool Nat Bool Unit Unit Bool Nat :=
  { stageOneWeb with
    allowed := fun s _ => s.2 = true
    siteStepConsistent := fun i hi s a _ glue =>
      stageOneWeb.siteStepConsistent i hi s a True.intro glue }

theorem gatedSeparate :
    gatedWeb.macroHorizon (false,true) = gatedWeb.macroHorizon (false,false) ∧
    Enabled gatedWeb.toMacroZi.toProcess (false,true) false ∧
    ¬ Enabled gatedWeb.toMacroZi.toProcess (false,false) false := by
  exact ⟨rfl, ⟨_, rfl, ⟨fun _ => true, fun _ => True.intro⟩, rfl⟩,
    fun ⟨_, edge⟩ => Bool.noConfusion edge.1⟩

theorem gatedStillComposes :
    ZiMacroCoherent gatedWeb.toMacroZi gatedWeb.jointNext gatedWeb.toMacroZi.guard ∧
    gatedWeb.toMacroZi.ViableBasin (false,true) := by
  have composed := ziComposeEmergesMacroZi gatedWeb
    (fun b => (b,false)) (fun _ => rfl)
    (fun _ _ eq a => congrArg (fun b => cond a (!b) b) eq)
    (fun _ hs _ _ => hs) (fun _ _ _ => Nat.le_refl 2)
    ⟨fun _ => true, fun _ => True.intro⟩ Nat.zero_lt_one
    (s₀ := (false,true)) (Nat.le_refl 2)
  exact composed.2.2

#print axioms exactObservedIff
#print axioms gatedSeparate
#print axioms gatedStillComposes
end SpineRoundTwo

namespace SpineRoundTwo
open Dao.Core.ScaleUnit Dao.Core.Persistence Dao.Core.Unfolding
universe i1 i2 i3 i4 i5 i6 i7

theorem webBasinDescends
    {I Patch : Type i1} {MicroS MicroOut : Type i2}
    {S Claim : Type i3} {Z : Type i4} {A AtlasVal : Type i5}
    {Chan ChanVal : Type i6} {V : Type i7}
    (W : CoupledZiWeb I MicroS MicroOut S Z A Chan ChanVal Patch Claim AtlasVal V)
    (hNext : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a,
      W.macroHorizon (W.jointNext x a) = W.macroHorizon (W.jointNext y a))
    (hAllow : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a,
      W.allowed x a ↔ W.allowed y a)
    (G : Z → Prop) (hG : ∀ x, W.toMacroZi.guard x ↔ G (W.macroHorizon x)) (s : S) :
    W.toMacroZi.ViableBasin s ↔
      ViabilityKernel (observedProcess W.toMacroZi.toProcess W.macroHorizon)
        G (W.macroHorizon s) := by
  let P := W.toMacroZi.toProcess
  let q := W.macroHorizon
  have move : ∀ x y, q x = q y → ∀ a z,
      (∃ t, P.step x a t ∧ q t = z) → ∃ t, P.step y a t ∧ q t = z := by
    intro x y eq a z ⟨t, edge, htz⟩
    obtain ⟨hx, glue, ht⟩ := edge
    exact ⟨W.jointNext y a, ⟨(hAllow x y eq a).mp hx, glue, rfl⟩,
      (hNext x y eq a).symm.trans ((congrArg q ht).symm.trans htz)⟩
  have exactness := (exactObservedIff P q).mpr
    (fun x y eq a z => ⟨move x y eq a z, move y x eq.symm a z⟩)
  have k0 : W.toMacroZi.ViableBasin s ↔ ViabilityKernel P W.toMacroZi.guard s :=
    kernelIffGfp.symm
  have k : ViabilityKernel P W.toMacroZi.guard s ↔ ViabilityKernel P (G ∘ q) s :=
    ⟨fun h t hr => (hG t).mp (h t hr), fun h t hr => (hG t).mpr (h t hr)⟩
  exact k0.trans (k.trans (m5 P (observedProcess P q) q exactness G s))

#print axioms webBasinDescends
end SpineRoundTwo
