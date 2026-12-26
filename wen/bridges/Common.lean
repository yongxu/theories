import WenBridges.Export.NativeCorpus
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.JointKernel
import Dao.Core.Kernel.Openness
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Structure.HorizonAtlas
import Lean

/-!
# Shared parts of the Wen ↔ Dao bridges

Two halves, kept apart:

* **Logic**: zero-axiom theorems. The congruences for Lean's own connectives and the parametrised
  bridges shared by every cone (`negBridge`, `binBridge`, `existsBridge`, `gfpBridge`), then the
  *data bridges*, one namespace per exported cone (`C1ObsP1`, `TotalRefutes`, `LawvereGap`,
  `GfpUnfold`, `GfpFold`, `CoverMobius`): for every connective or definition of the Wen export
  that occurs in a bridged statement, a theorem that it is equivalent to Lean's / Dao's own, proved
  from constructors and recursors. No `propext`, `funext`, `Classical`, `simp`.
* **Guard** (`WenBridges.Guard.*`): meta code run by each bridge file's `#eval`. It reads the
  environment, proves nothing, and fails the compilation when a bridge does not hold up (see
  `WenBridges.Guard.run`; grade (c) bridges are checked by `WenBridges.Guard.runC`).

The Wen side is the referee's export `WenBridges.Export.NativeCorpus` (`wen/bridges/export/`). The
referee writes the cone of every exported theorem into its own namespace
`WenCone.<theorem>.DaoliKernelV2Export`, named by the theorem's English name, with its own copies of
`False`, `Not`, `And`, …; a data bridge is therefore per namespace. The law 闭蕴破证
`agree_refutes_closed_cert` (unit `C2-HORIZON`) has its cone in `WenCone.agree_refutes_closed_cert`.
-/

namespace WenBridges

universe u v

/-! ## Congruences for Lean's connectives (zero-axiom) -/

theorem iffRefl (a : Prop) : a ↔ a := ⟨fun h => h, fun h => h⟩

theorem iffTrans {a b c : Prop} (h₁ : a ↔ b) (h₂ : b ↔ c) : a ↔ c :=
  ⟨fun h => h₂.mp (h₁.mp h), fun h => h₁.mpr (h₂.mpr h)⟩

theorem impCongr {a a' b b' : Prop} (ha : a ↔ a') (hb : b ↔ b') : (a → b) ↔ (a' → b') :=
  ⟨fun f x => hb.mp (f (ha.mpr x)), fun f x => hb.mpr (f (ha.mp x))⟩

theorem forallCongr {α : Sort u} {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    (∀ x, p x) ↔ (∀ x, q x) :=
  ⟨fun f x => (h x).mp (f x), fun f x => (h x).mpr (f x)⟩

theorem andCongr {a a' b b' : Prop} (ha : a ↔ a') (hb : b ↔ b') : (a ∧ b) ↔ (a' ∧ b') :=
  ⟨fun h => ⟨ha.mp h.1, hb.mp h.2⟩, fun h => ⟨ha.mpr h.1, hb.mpr h.2⟩⟩

theorem notCongr {a a' : Prop} (h : a ↔ a') : ¬ a ↔ ¬ a' :=
  ⟨fun f x => f (h.mpr x), fun f x => f (h.mp x)⟩

theorem orCongr {a a' b b' : Prop} (ha : a ↔ a') (hb : b ↔ b') : (a ∨ b) ↔ (a' ∨ b') :=
  ⟨fun h => Or.rec (motive := fun _ => a' ∨ b') (fun x => Or.inl (ha.mp x)) (fun y => Or.inr (hb.mp y)) h,
   fun h => Or.rec (motive := fun _ => a ∨ b) (fun x => Or.inl (ha.mpr x)) (fun y => Or.inr (hb.mpr y)) h⟩

theorem existsCongr {α : Sort u} {p q : α → Prop} (h : ∀ x, p x ↔ q x) : (∃ x, p x) ↔ (∃ x, q x) :=
  ⟨fun e => Exists.rec (motive := fun _ => ∃ x, q x) (fun x hx => ⟨x, (h x).mp hx⟩) e,
   fun e => Exists.rec (motive := fun _ => ∃ x, p x) (fun x hx => ⟨x, (h x).mpr hx⟩) e⟩

/-! ## Parametrised bridges (shared by every cone)

Each exported cone has its own copies of `False`, `Not`, `And`, `Or`, `Exists`, …, so the per-cone
data bridges below only do the recursor plumbing of that cone's inductives (`falseIff`, `andIff`,
`orIff`, `existsIff`, `eqIff`); everything built on top of them (negation, definitions that unfold
to these connectives) is one parametrised lemma here, instantiated per cone. -/

/-- A cone's `Not p` unfolds to `p → F` for the cone's own `False` `F`. -/
theorem negBridge {F : Prop} (hF : F ↔ False) {p p' : Prop} (h : p ↔ p') : (p → F) ↔ ¬ p' :=
  ⟨fun f x => hF.mp (f (h.mpr x)), fun f x => hF.mpr (f (h.mp x))⟩

/-- A cone's binary connective `C`, given `C a b ↔ L a b`, under congruence. -/
theorem binBridge {C L : Prop → Prop → Prop} (hC : ∀ a b, C a b ↔ L a b) {a b c : Prop}
    (h : L a b ↔ c) : C a b ↔ c :=
  iffTrans (hC a b) h

/-- A cone's `Exists`, given `E p ↔ ∃ x, p x` at every `p`, under congruence. -/
theorem existsBridge {α : Sort u} {E : (α → Prop) → Prop} (hE : ∀ p, E p ↔ ∃ x, p x)
    {p q : α → Prop} (h : ∀ x, p x ↔ q x) : E p ↔ ∃ x, q x :=
  iffTrans (hE p) (existsCongr h)

/-- The Knaster–Tarski `Gfp` of a cone (`∃ K, PostFixed F K ∧ K x`, written with the cone's own
`Exists` and `And`) is `Dao.Core.Kernel.Fixpoint.Gfp`. The cone's `PostFixed` is unfolded by the caller
(its body is `Dao.Core.Kernel.Fixpoint.PostFixed`'s, `∀ x, K x → F K x`). -/
theorem gfpBridge {S : Type u} (F : (S → Prop) → S → Prop) {A : Prop → Prop → Prop}
    {E : ((S → Prop) → Prop) → Prop} (hA : ∀ a b, A a b ↔ (a ∧ b)) (hE : ∀ p, E p ↔ ∃ K, p K)
    (x : S) :
    E (fun K => A (∀ y, K y → F K y) (K x)) ↔ Dao.Core.Kernel.Fixpoint.Gfp F x :=
  existsBridge hE (fun K => hA (∀ y, K y → F K y) (K x))

/-- Pointwise inclusion both ways between a cone's `Gfp` and Dao's, as the monotonicity premise
consumes it. -/
theorem gfpSub {S : Type u} {G H : S → Prop} (h : ∀ x, G x ↔ H x) : ∀ x, G x → H x :=
  fun x hx => (h x).mp hx

/-! ## Data bridges for the cone of 闭蕴破证, unit C2-HORIZON (`WenCone.agree_refutes_closed_cert`) -/

namespace C1ObsP1

/-- Wen `False` (an inductive with no constructor) is Lean's `False`. -/
theorem falseIff : WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.False) h⟩

/-- Wen `Not p` (`p → Wen False`) is Lean's `¬ p`. -/
theorem notIff (p : Prop) : WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h x => falseIff.mp (h x), fun h x => falseIff.mpr (h x)⟩

/-- Wen `And` (its own two-field inductive) is Lean's `And`. -/
theorem andIff (a b : Prop) : WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b)
      (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And a b)
      (fun x y => WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And.intro a b x y) h⟩

/-- Wen 框 `Box` is `Dao.Core.Kernel.Observation.Box`. -/
theorem boxIff {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) :
    WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Box S R P x ↔ Dao.Core.Kernel.Observation.Box R P x :=
  ⟨fun h y hxy => h y hxy, fun h y hxy => h y hxy⟩

/-- Wen 闭 `Closed` is `Dao.Core.Kernel.Observation.Closed`. -/
theorem closedIff {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Closed S R P ↔ Dao.Core.Kernel.Observation.Closed R P :=
  ⟨fun h x hx => (boxIff R P x).mp (h x hx), fun h x hx => (boxIff R P x).mpr (h x hx)⟩

/-- Congruence form of `notIff`. -/
theorem notBridge {p p' : Prop} (h : p ↔ p') : WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Not p ↔ ¬ p' :=
  iffTrans (notIff p) (notCongr h)

/-- Congruence form of `andIff`. -/
theorem andBridge {a a' b b' : Prop} (ha : a ↔ a') (hb : b ↔ b') :
    WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And a b ↔ (a' ∧ b') :=
  iffTrans (andIff a b) (andCongr ha hb)

/-- The data bridges of this cone, as recorded in the ledger: (Wen name, Lean/Dao name, theorem). -/
def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.False, ``False, ``falseIff),
  (``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And, ``And, ``andIff),
  (``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Box, ``Dao.Core.Kernel.Observation.Box, ``boxIff),
  (``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Closed, ``Dao.Core.Kernel.Observation.Closed, ``closedIff)]

/-- Congruence helpers used by the entry-wise equivalences (also axiom-checked). -/
def helpers : List Lean.Name := [``notBridge, ``andBridge]

end C1ObsP1

/-! ## Data bridges for the cone of 全序破交 (`WenCone.total_refutes_crossed_relations`) -/

namespace TotalRefutes

theorem falseIff : WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.False) h⟩

theorem notIff (p : Prop) : WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Not p ↔ ¬ p :=
  negBridge falseIff (iffRefl p)

theorem orIff (a b : Prop) :
    WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Or a b ↔ (a ∨ b) :=
  ⟨fun h => WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Or.rec (motive := fun _ => a ∨ b)
      (fun x => Or.inl x) (fun y => Or.inr y) h,
   fun h => Or.rec (motive := fun _ => WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Or a b)
      (fun x => WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Or.inl a b x)
      (fun y => WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Or.inr a b y) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.False, ``False, ``falseIff),
  (``WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Or, ``Or, ``orIff)]

end TotalRefutes

/-! ## Data bridges for the cone of 展隙 (`WenCone.lawvere_gap_unsaid`) -/

namespace LawvereGap

theorem falseIff : WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.False) h⟩

theorem notIff (p : Prop) : WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.Not p ↔ ¬ p :=
  negBridge falseIff (iffRefl p)

theorem existsIff {α : Sort u} (p : α → Prop) :
    WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
      (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.Exists α p)
      (fun x hx => WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.Exists.intro α p x hx) h⟩

/-- Wen 展隙算 `diag_gap` is `Dao.Core.Kernel.Openness.gap` (the same body, `f (ψ x x)`). -/
theorem diagGapEq {A : Type u} {B : Type v} (f : B → B) (ψ : A → A → B) (x : A) :
    WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.diag_gap A B f ψ x = Dao.Core.Kernel.Openness.gap f ψ x :=
  Eq.refl (f (ψ x x))

/-- Rewriting the right argument of a relation along an equation (`Eq.rec`, no `propext`). -/
theorem relRightCongr {B : Sort u} (same : B → B → Prop) (a : B) {b b' : B} (h : b = b') :
    same a b ↔ same a b' :=
  Eq.rec (motive := fun y _ => same a b ↔ same a y) (iffRefl (same a b)) h

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.False, ``False, ``falseIff),
  (``WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.diag_gap, ``Dao.Core.Kernel.Openness.gap, ``diagGapEq)]

end LawvereGap

/-! ## Data bridges for the cones of 大极展 and 大极敛 (`WenCone.gfp_unfold`, `WenCone.gfp_fold`) -/

namespace GfpUnfold

theorem andIff (a b : Prop) : WenCone.gfp_unfold.DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => WenCone.gfp_unfold.DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b)
      (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => WenCone.gfp_unfold.DaoliKernelV2Export.And a b)
      (fun x y => WenCone.gfp_unfold.DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) :
    WenCone.gfp_unfold.DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => WenCone.gfp_unfold.DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
      (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => WenCone.gfp_unfold.DaoliKernelV2Export.Exists α p)
      (fun x hx => WenCone.gfp_unfold.DaoliKernelV2Export.Exists.intro α p x hx) h⟩

/-- Wen 单调算子 `MonotoneOp` is `Dao.Core.Kernel.Fixpoint.MonotoneOp` (the same body). -/
theorem monoIff {S : Type u} (F : (S → Prop) → S → Prop) :
    WenCone.gfp_unfold.DaoliKernelV2Export.MonotoneOp S F ↔ Dao.Core.Kernel.Fixpoint.MonotoneOp F :=
  iffRefl (∀ P Q : S → Prop, (∀ x, P x → Q x) → ∀ x, F P x → F Q x)

/-- Wen 大极 `Gfp` is `Dao.Core.Kernel.Fixpoint.Gfp`. -/
theorem gfpIff {S : Type u} (F : (S → Prop) → S → Prop) (x : S) :
    WenCone.gfp_unfold.DaoliKernelV2Export.Gfp S F x ↔ Dao.Core.Kernel.Fixpoint.Gfp F x :=
  gfpBridge F andIff (existsIff (α := S → Prop)) x

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``WenCone.gfp_unfold.DaoliKernelV2Export.And, ``And, ``andIff),
  (``WenCone.gfp_unfold.DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``WenCone.gfp_unfold.DaoliKernelV2Export.MonotoneOp, ``Dao.Core.Kernel.Fixpoint.MonotoneOp, ``monoIff),
  (``WenCone.gfp_unfold.DaoliKernelV2Export.Gfp, ``Dao.Core.Kernel.Fixpoint.Gfp, ``gfpIff)]

end GfpUnfold

namespace GfpFold

theorem andIff (a b : Prop) : WenCone.gfp_fold.DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => WenCone.gfp_fold.DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b)
      (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => WenCone.gfp_fold.DaoliKernelV2Export.And a b)
      (fun x y => WenCone.gfp_fold.DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) :
    WenCone.gfp_fold.DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => WenCone.gfp_fold.DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
      (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => WenCone.gfp_fold.DaoliKernelV2Export.Exists α p)
      (fun x hx => WenCone.gfp_fold.DaoliKernelV2Export.Exists.intro α p x hx) h⟩

theorem monoIff {S : Type u} (F : (S → Prop) → S → Prop) :
    WenCone.gfp_fold.DaoliKernelV2Export.MonotoneOp S F ↔ Dao.Core.Kernel.Fixpoint.MonotoneOp F :=
  iffRefl (∀ P Q : S → Prop, (∀ x, P x → Q x) → ∀ x, F P x → F Q x)

theorem gfpIff {S : Type u} (F : (S → Prop) → S → Prop) (x : S) :
    WenCone.gfp_fold.DaoliKernelV2Export.Gfp S F x ↔ Dao.Core.Kernel.Fixpoint.Gfp F x :=
  gfpBridge F andIff (existsIff (α := S → Prop)) x

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``WenCone.gfp_fold.DaoliKernelV2Export.And, ``And, ``andIff),
  (``WenCone.gfp_fold.DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``WenCone.gfp_fold.DaoliKernelV2Export.MonotoneOp, ``Dao.Core.Kernel.Fixpoint.MonotoneOp, ``monoIff),
  (``WenCone.gfp_fold.DaoliKernelV2Export.Gfp, ``Dao.Core.Kernel.Fixpoint.Gfp, ``gfpIff)]

end GfpFold

/-! ## Data bridges for the cone of 环戾拒全局 (`WenCone.cover_mobius_holonomy_refutes_global`) -/

namespace CoverMobius

theorem falseIff : WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.False) h⟩

theorem notIff (p : Prop) : WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Not p ↔ ¬ p :=
  negBridge falseIff (iffRefl p)

theorem existsIff {α : Sort u} (p : α → Prop) :
    WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
      (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Exists α p)
      (fun x hx => WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Exists.intro α p x hx) h⟩

/-- Wen 同 `Eq` is Lean's `Eq`. -/
theorem eqIff {α : Sort u} (a b : α) :
    WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Eq.rec (motive := fun y _ => a = y)
      (Eq.refl a) h,
   fun h => Eq.rec (motive := fun y _ => WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Eq α a y)
      (WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Eq.refl α a) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.False, ``False, ``falseIff),
  (``WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``WenCone.cover_mobius_holonomy_refutes_global.DaoliKernelV2Export.Eq, ``Eq, ``eqIff)]

end CoverMobius

/-- The parametrised lemmas and congruences, axiom- and reach-checked with every bridge that uses
them. -/
def sharedHelpers : List Lean.Name :=
  [``iffRefl, ``iffTrans, ``impCongr, ``forallCongr, ``andCongr, ``notCongr, ``orCongr, ``existsCongr,
   ``negBridge, ``binBridge, ``existsBridge, ``gfpBridge, ``gfpSub]

/-! ## Reading an unlabelled Wen path as a Dao process trace

Each exported cone owns its path inductive. Its three constructor/induction laws suffice for
the same translation into a labelled process whenever a Wen edge admits exactly the endpoints
of a Dao step. The label is retained in the constructed Dao trace. -/

namespace PathReading

universe w

open Dao.Core.Kernel.Unfolding

structure Rules {S : Type u} (edge path : S → S → Prop) : Prop where
  nil : ∀ x, path x x
  snoc : ∀ {x y z}, path x y → edge y z → path x z
  carry : ∀ {x y}, path x y → ∀ (K : S → Prop), K x →
    (∀ a b, K a → edge a b → K b) → K y

def oneAction {S : Type u} (R : S → S → Prop) : Process S Unit :=
  ⟨fun x _ y => R x y⟩

theorem oneStep {S : Type u} (R : S → S → Prop) (s t : S) :
    R s t ↔ ∃ a, (oneAction R).step s a t :=
  ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

private theorem appendEdge {S : Type u} {A : Type v} {P : Process S A}
    {s m t : S} {as : List A} (p : Trace P s as m) {a : A} (h : P.step m a t) :
    Reach P s t := by
  induction p with
  | nil => exact ⟨[a], .cons h (.nil _)⟩
  | cons e _ ih =>
    obtain ⟨word, tail⟩ := ih h
    exact ⟨_ :: word, .cons e tail⟩

theorem reachIff {S : Type u} {A : Type v} {P : Process S A}
    {edge path : S → S → Prop} (rules : Rules edge path)
    (step : ∀ x y, edge x y ↔ ∃ a, P.step x a y) (s t : S) :
    path s t ↔ Reach P s t := by
  constructor
  · intro h
    apply rules.carry h (Reach P s) ⟨[], .nil s⟩
    intro x y prior e
    obtain ⟨as, tr⟩ := prior
    obtain ⟨a, ha⟩ := (step x y).mp e
    exact appendEdge tr ha
  · rintro ⟨as, h⟩
    suffices k : ∀ start, path start s → path start t from k s (rules.nil s)
    induction h with
    | nil => exact fun _ hs => hs
    | cons e _ ih => exact fun start hs => ih start (rules.snoc hs ((step _ _).mpr ⟨_, e⟩))

/-- A step or a jump has a labelled witness: `some a` for a process step and `none` for
equality of the readings. -/
theorem jumpStep {S : Type u} {A : Type v} {O : Type w} (P : Process S A) (q : S → O) (x y : S) :
    ((∃ a, P.step x a y) ∨ q x = q y) ↔ ∃ a, (Dao.Core.Kernel.JointKernel.withJumps P q).step x a y :=
  ⟨fun h => Or.rec (motive := fun _ => ∃ a, (Dao.Core.Kernel.JointKernel.withJumps P q).step x a y)
      (fun ⟨a, edge⟩ => ⟨some a, edge⟩) (fun same => ⟨none, same⟩) h,
   fun ⟨a, h⟩ => Option.rec
      (motive := fun a => (Dao.Core.Kernel.JointKernel.withJumps P q).step x a y →
        (∃ a, P.step x a y) ∨ q x = q y)
      Or.inr (fun a edge => Or.inl ⟨a, edge⟩) a h⟩

theorem kernelIff {S : Type u} {A : Type v} {P : Process S A} {path : S → S → Prop}
    (reach : ∀ x y, path x y ↔ Reach P x y) {G H : S → Prop} (guard : ∀ x, G x ↔ H x)
    (s : S) : (∀ t, path s t → G t) ↔ Dao.Core.Kernel.Fixpoint.ViabilityKernel P H s :=
  ⟨fun h t p => (guard t).mp (h t ((reach s t).mpr p)),
   fun h t p => (guard t).mpr (h t ((reach s t).mp p))⟩

end PathReading

/-! ## Pointwise transport of allocations

The image of an eligibility predicate retains the original allocation and a pointwise witness.
The translated order compares all related representatives.
These definitions also apply to the converse relation. -/

namespace AllocationReading

def imagePred {X : Type u} {Y : Type v} (rel : X → Y → Prop) (p : X → Prop) (y : Y) : Prop :=
  ∃ x, p x ∧ rel x y

def imageOrder {X : Type u} {Y : Type v} (rel : X → Y → Prop) (r : X → X → Prop) (a b : Y) : Prop :=
  ∀ i j, rel i a → rel j b → r i j

theorem mapEq {α : Sort u} {β : Sort v} (f : α → β) {x y : α} (h : x = y) : f x = f y :=
  Eq.rec (motive := fun z _ => f x = f z) rfl h

theorem reverseEq {α : Sort u} {x y : α} (h : x = y) : y = x :=
  Eq.rec (motive := fun z _ => z = x) rfl h

theorem joinEq {α : Sort u} {x y z : α} (h : x = y) (k : y = z) : x = z :=
  Eq.rec (motive := fun z _ => x = z) h k

theorem succAdd (a b : Nat) : a.succ + b = (a + b).succ :=
  Nat.rec (motive := fun b => a.succ + b = (a + b).succ) rfl (fun _ h => mapEq Nat.succ h) b

theorem leOffset (a b : Nat) : (∃ k, a + k = b) ↔ a ≤ b := by
  constructor
  · rintro ⟨k, hk⟩
    exact Eq.rec (motive := fun z _ => a ≤ z)
      (Nat.rec (motive := fun k => a ≤ a + k) Nat.le.refl (fun _ h => Nat.le.step h) k) hk
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | step _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k.succ, mapEq Nat.succ hk⟩

end AllocationReading

/-! ## Guard (meta; reads the environment, proves nothing) -/

namespace Guard

open Lean Meta

/-- One entry of a law's telescope, or its conclusion, on both sides. The indices are binder
positions (the conclusion's index is the number of binders); the guard checks each of them against
the real telescopes, and each Dao name against the Dao theorem's binder name. -/
structure Entry where
  /-- `carrier`, `premise` or `conclusion`. -/
  sort : String
  wenIndex : Nat
  wenName : String
  daoIndex : Nat
  daoName : String
  /-- For premises and the conclusion: the restated predicates and their entry-wise equivalence
  (all three required). Carriers leave them anonymous. -/
  wenEntry : Lean.Name := .anonymous
  daoEntry : Lean.Name := .anonymous
  equiv : Lean.Name := .anonymous

/-- One side's view of an entry. -/
structure SideEntry where
  sort : String
  index : Nat
  name : String
  entry : Lean.Name

/-- Grade (c): one side's entry. `entry` is the restated predicate (premises and conclusion).
`glue`, Dao side only: for a carrier, the substitution `σ` (a definition taking every Wen binder,
whose body is the Dao carrier as a term over them); for a premise, the theorem deriving its instance
from the Wen premises; for the conclusion, the theorem deriving the Wen conclusion from the Dao
conclusion instance (and the Wen premises). -/
structure CSide where
  sort : String
  index : Nat
  name : String
  entry : Lean.Name := .anonymous
  glue : Lean.Name := .anonymous

def CSide.side (e : CSide) : SideEntry := ⟨e.sort, e.index, e.name, e.entry⟩

structure Spec where
  id : String
  wenZh : String
  wenEn : String
  wenUnit : String
  wenFile : String
  wenCoreFile : String
  wenThm : Lean.Name
  daoThm : Lean.Name
  daoFile : String
  /-- The `And` of the Wen side, its intro and projections, for reading conclusion leaves. -/
  wenAnd : Lean.Name
  wenAndIntro : Lean.Name
  wenAndLeft : Lean.Name
  wenAndRight : Lean.Name
  wenStatement : Lean.Name
  daoStatement : Lean.Name
  wenStatementIsExport : Lean.Name
  daoStatementIsDao : Lean.Name
  entries : List Entry
  dataBridges : List (Lean.Name × Lean.Name × Lean.Name)
  helpers : List Lean.Name
  /-- Point 5: the Dao statement from the Wen theorem, and the Wen statement from the Dao theorem. -/
  daoFromWen : Lean.Name
  wenFromDao : Lean.Name
  /-- Grade of correspondence (README, "Grades of correspondence"): `b`, entry-wise equivalent
  sentence (`entries`, both transports); `c`, the Wen law is an instance or a weakening of the Dao
  theorem (`wenSide`, `daoSide` with their glue; one transport, `wenFromDao`). -/
  grade : String := "b"
  /-- Grade (c): `instance` or `weakening` (what the Wen law is, relative to the Dao theorem). -/
  relation : String := "equivalent sentence"
  /-- Grade (c): what was specialised or weakened, in words (recorded in the ledger). -/
  specialised : String := ""
  wenSide : List CSide := []
  daoSide : List CSide := []

def Entry.side (e : Entry) (wen : Bool) : SideEntry :=
  if wen then ⟨e.sort, e.wenIndex, e.wenName, e.wenEntry⟩
  else ⟨e.sort, e.daoIndex, e.daoName, e.daoEntry⟩

def sideName (wen : Bool) : String := if wen then "Wen" else "Dao"

/-- Every constant reachable from `start` through types and values (transitively). -/
partial def reach (env : Environment) (start : Lean.Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Lean.Name := #[start]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        if !seen.contains d then todo := todo.push d
  return seen

/-- The theorems an entry-wise equivalence, data bridge or helper may reach: those of the bridge
file being compiled, those of `WenBridges.Common`, and structure projections (`Iff.mp`, …). Any
other theorem (the bridged theorems, their copies in other export namespaces, Dao lemmas) is
refused. -/
def allowedTheorem (env : Environment) (c : Lean.Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some idx => env.header.moduleNames[idx.toNat]! == `WenBridges.Common || env.isProjectionFn c

/-- Binder names and binder infos erased, metadata dropped: the comparison used for statements. -/
partial def canon : Expr → Expr
  | .forallE _ d b _ => .forallE `x (canon d) (canon b) .default
  | .lam _ d b _ => .lam `x (canon d) (canon b) .default
  | .app f a => .app (canon f) (canon a)
  | .mdata _ e => canon e
  | .letE _ t v b nd => .letE `x (canon t) (canon v) (canon b) nd
  | .proj s i e => .proj s i (canon e)
  | e => e

def isPremise (e : Expr) : MetaM Bool := do isProp (← inferType e)

/-- Reduce `left A B (intro A B x y) rest…` to `x rest…` (and `right` to `y rest…`) for each
`(left, right, intro)` given, and `Expr.proj` of Lean's `And.intro`. -/
def reduceProj (projs : List (Lean.Name × Lean.Name × Lean.Name)) (e : Expr) : Expr := Id.run do
  let f := e.getAppFn
  let args := e.getAppArgs
  for (l, r, intro) in projs do
    if (f.isConstOf l || f.isConstOf r) && args.size ≥ 3 && args[2]!.isAppOfArity intro 4 then
      let pick := if f.isConstOf l then args[2]!.getArg! 2 else args[2]!.getArg! 3
      return mkAppN pick (args.extract 3 args.size)
  match e with
  | .proj ``And i s => if s.isAppOfArity ``And.intro 4 then s.getArg! (2 + i) else e
  | _ => e

/-- Copied in spirit from `history/design-archive/formal-spine-review/tools/extract_laws.lean` (`norm`):
inline `let`, drop metadata, inline the declaration's own auxiliary constants (`self.match_1` …),
beta-reduce, and reduce the side's `And` projections of an explicit intro. -/
def norm (self : Lean.Name) (projs : List (Lean.Name × Lean.Name × Lean.Name)) (e : Expr) :
    MetaM Expr := do
  let env ← getEnv
  let e ← Core.transform e
    (pre := fun e => do
      match e with
      | .letE _ _ v b _ => return .visit (b.instantiate1 v)
      | .mdata _ b => return .visit b
      | .const c ls =>
        if c != self && self.isPrefixOf c then
          match env.find? c with
          | some ci =>
            match ci.value? (allowOpaque := true) with
            | some v => return .visit (v.instantiateLevelParams ci.levelParams ls)
            | none => return .continue
          | none => return .continue
        else return .continue
      | _ => return .continue)
  let e ← Core.betaReduce e
  let e ← Core.transform e (post := fun e => return .done (reduceProj projs e))
  Core.betaReduce e

/-- Conclusion leaves along an `and`/`and.intro` tree (the extractor's `leaves`, with the `And`
of the side as a parameter). -/
partial def leaves (andN introN : Lean.Name) (ty pf : Expr) (path : String) :
    Array (String × Expr × Expr) :=
  if ty.isAppOfArity andN 2 && pf.isAppOfArity introN 4 then
    leaves andN introN (ty.getArg! 0) (pf.getArg! 2) (path ++ "1") ++
      leaves andN introN (ty.getArg! 1) (pf.getArg! 3) (path ++ "2")
  else if ty.isAppOfArity ``Iff 2 && pf.isAppOfArity ``Iff.intro 4 then
    -- as the spine extractor: the two directions of a Lean `Iff` are two leaves, `→` and `←`
    let a := ty.getArg! 0
    let b := ty.getArg! 1
    leaves andN introN (mkForall `h .default a b) (pf.getArg! 2) (path ++ "→") ++
      leaves andN introN (mkForall `h .default b a) (pf.getArg! 3) (path ++ "←")
  else #[(if path == "" then "·" else path, ty, pf)]

/-- Premise-usage reading of a theorem: (premise indices unused in the proof,
per conclusion leaf the premise indices it uses). -/
def reading (thm andN introN : Lean.Name) (projs : List (Lean.Name × Lean.Name × Lean.Name)) :
    MetaM (Array Nat × Array (String × Array Nat)) := do
  let some ci := (← getEnv).find? thm | throwError "bridge guard: {thm} not found"
  let some value := ci.value? (allowOpaque := true) | throwError "bridge guard: {thm} has no value"
  forallTelescope ci.type fun xs concl => do
    let body ← norm thm projs (mkAppN value xs).headBeta
    let mut unused := #[]
    let mut prems := #[]
    for i in [0:xs.size] do
      if ← isPremise xs[i]! then
        prems := prems.push i
        if !body.containsFVar xs[i]!.fvarId! then unused := unused.push i
    let mut out := #[]
    for (path, _, pf) in leaves andN introN concl body "" do
      out := out.push (path, prems.filter fun i => pf.containsFVar xs[i]!.fvarId!)
    return (unused, out)

def jstr (s : String) : Json := .str s
def jname (n : Lean.Name) : Json := .str n.toString

/-- Positions among `xs` of the arguments of `e`; each must be a variable of the telescope. -/
def argPositions (what : String) (xs : Array Expr) (e : Expr) : MetaM (Array Nat) := do
  let mut out := #[]
  for a in e.getAppArgs do
    match xs.findIdx? (· == a) with
    | some k => out := out.push k
    | none => throwError "bridge guard: {what}: argument {a} is not a variable of the telescope"
  return out

/-- Check a restated statement against the theorem it restates, and one side's entries against the
real telescope. The statement's value, with the bridge file's own entry predicates unfolded, must
be the theorem's type up to binder names and binder infos (no other unfolding, no coercion). Then,
binder by binder: exactly one entry has this side's index there; its sort agrees with the binder
(`premise` iff Prop-sorted); its name is the binder name in `names`; a premise's type is its
recorded entry predicate applied to variables of the telescope. The conclusion entry has index =
number of binders and the conclusion is its predicate so applied. Returns, for each premise and
the conclusion, its index and the binder positions of its arguments. -/
def checkStatement (wen : Bool) (stmt thm : Lean.Name) (entries : List SideEntry)
    (names : List Lean.Name) (ownPrefix : Lean.Name) : MetaM (List (Nat × Array Nat)) := do
  let env ← getEnv
  let side := sideName wen
  let some sci := env.find? stmt | throwError "bridge guard: {stmt} not found"
  let some tci := env.find? thm | throwError "bridge guard: {thm} not found"
  let some sv := sci.value? | throwError "bridge guard: {stmt} is not a definition"
  unless sci.levelParams.length == tci.levelParams.length do
    throwError "bridge guard: {stmt} and {thm} have different universe arity"
  let tty := tci.type.instantiateLevelParams tci.levelParams (sci.levelParams.map Level.param)
  let expanded ← deltaExpand sv (fun c => ownPrefix.isPrefixOf c)
  unless canon expanded == canon tty do
    throwError "bridge guard: the restated {stmt} is not the type of {thm}{indentExpr expanded}\nvs{indentExpr tty}"
  for e in entries do
    unless e.sort == "carrier" || e.sort == "premise" || e.sort == "conclusion" do
      throwError "bridge guard: unknown entry sort {e.sort}"
    if e.sort != "carrier" && (e.entry.isAnonymous || (env.find? e.entry).isNone) then
      throwError "bridge guard: {side} {e.sort} {e.name} has no restated entry predicate"
  forallTelescope sv fun xs concl => do
    let n := xs.size
    unless entries.length == n + 1 do
      throwError "bridge guard: {side}: {entries.length} entries for {n} binders and a conclusion"
    let mut out := []
    for i in [0:n] do
      let es := entries.filter (·.index == i)
      let some e := es.head? | throwError "bridge guard: {side} binder #{i} has no entry"
      unless es.length == 1 do throwError "bridge guard: {side} binder #{i} has {es.length} entries"
      let prem ← isPremise xs[i]!
      unless (e.sort == "premise") == prem && e.sort != "conclusion" do
        throwError "bridge guard: {side} entry {e.name} at #{i} is recorded as {e.sort}, the binder is {if prem then "a premise" else "a carrier"}"
      unless names[i]?.map (·.toString) == some e.name do
        throwError "bridge guard: {side} entry #{i} is named {e.name}, the binder is {names[i]?}"
      if prem then
        let ty ← inferType xs[i]!
        unless ty.getAppFn.isConstOf e.entry do
          throwError "bridge guard: {side} premise #{i} of {stmt} is not the recorded entry {e.entry}"
        out := out ++ [(i, ← argPositions s!"{side} premise #{i}" xs ty)]
    let some ce := entries.find? (·.sort == "conclusion")
      | throwError "bridge guard: {side}: no conclusion entry"
    unless ce.index == n do
      throwError "bridge guard: {side} conclusion index is {ce.index}, the telescope has {n} binders"
    unless concl.getAppFn.isConstOf ce.entry do
      throwError "bridge guard: conclusion of {stmt} is not the recorded entry {ce.entry}"
    out := out ++ [(n, ← argPositions s!"{side} conclusion" xs concl)]
    return out

/-- Point 4, mechanically: the type of `e.equiv` is `∀ carriers, wenEntry … ↔ daoEntry …` with no
Prop-sorted binder (so it is not stated under the hypotheses); the Wen side's arguments are
distinct binders of the equivalence, in the pattern the Wen statement uses for this entry
(`wenArgs`), and the Dao side's arguments are their image under the recorded correspondence, in
the pattern the Dao statement uses (`daoArgs`). -/
def checkEquiv (e : Entry) (wenArgs daoArgs : Array Nat) (wenToDao : Nat → Option Nat) :
    MetaM Unit := do
  let env ← getEnv
  let some ci := env.find? e.equiv | throwError "bridge guard: {e.equiv} not found"
  unless ci matches .thmInfo _ do throwError "bridge guard: {e.equiv} is not a theorem"
  forallTelescope ci.type fun ys body => do
    for y in ys do
      if ← isPremise y then
        throwError "bridge guard: {e.equiv} has a hypothesis binder; an entry-wise equivalence is stated over the carriers only"
    unless body.isAppOfArity ``Iff 2 do throwError "bridge guard: {e.equiv} is not an Iff"
    let a := body.getArg! 0
    let b := body.getArg! 1
    unless a.getAppFn.isConstOf e.wenEntry do
      throwError "bridge guard: left side of {e.equiv} is not {e.wenEntry}"
    unless b.getAppFn.isConstOf e.daoEntry do
      throwError "bridge guard: right side of {e.equiv} is not {e.daoEntry}"
    let aPos ← argPositions s!"{e.equiv} (Wen side)" ys a
    let bPos ← argPositions s!"{e.equiv} (Dao side)" ys b
    unless aPos.size == wenArgs.size do
      throwError "bridge guard: {e.equiv} applies {e.wenEntry} to {aPos.size} arguments, the Wen statement to {wenArgs.size}"
    -- each binder of the equivalence stands for the Wen binder it is passed as
    let mut toWen : Array (Option Nat) := .replicate ys.size none
    for k in [0:aPos.size] do
      match toWen[aPos[k]!]! with
      | none => toWen := toWen.set! aPos[k]! (some wenArgs[k]!)
      | some w =>
        unless w == wenArgs[k]! do
          throwError "bridge guard: {e.equiv}: its Wen side does not follow the Wen statement's argument pattern"
    let used := toWen.filterMap id
    unless used.size == ys.size && used.toList.eraseDups.length == used.size do
      throwError "bridge guard: {e.equiv}: every binder must be a distinct argument of {e.wenEntry}"
    let mut image := #[]
    for k in bPos do
      let some w := toWen[k]! | throwError "bridge guard: {e.equiv}: unmapped binder"
      let some d := wenToDao w | throwError "bridge guard: Wen binder #{w} has no Dao counterpart"
      image := image.push d
    unless image == daoArgs do
      throwError "bridge guard: {e.equiv}: the Dao side's arguments {image} are not the image of the Wen side's under the entry correspondence ({daoArgs} in the Dao statement)"

/-- Point 5, mechanically: `n` is a theorem whose type is the constant `stmt`, whose closure
reaches every name in `uses` and does not reach `avoid`. -/
def checkTransport (n stmt avoid : Lean.Name) (uses : List Lean.Name) : MetaM Unit := do
  let env ← getEnv
  let some ci := env.find? n | throwError "bridge guard: {n} not found"
  unless ci matches .thmInfo _ do throwError "bridge guard: {n} is not a theorem"
  unless ci.type.isConstOf stmt do throwError "bridge guard: {n} does not state {stmt}"
  let r := reach env n
  for u in uses do
    unless r.contains u do throwError "bridge guard: transport {n} does not use {u}"
  if r.contains avoid then throwError "bridge guard: transport {n} reaches {avoid}"

/-- The vocabulary of the two bridged statements: every constant reachable from the types of the
two theorems (through types and values), together with the constructors of every inductive type
met on the way (and what they reach). A theorem in here is part of what the statements *mean*
(for instance `eq_of_heq` inside the compiled match of `Dao.Core.Structure.HorizonAtlas.HolonomyChain.holonomy`,
which the type of `TwistHolonomy.mk` mentions), not a proof the bridge leans on. -/
partial def vocabulary (env : Environment) (thms : List Lean.Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Lean.Name := #[]
  for t in thms do
    if let some ci := env.find? t then
      for d in ci.type.getUsedConstants do todo := todo.push d
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        if !seen.contains d then todo := todo.push d
      if let .inductInfo ii := ci then
        for k in ii.ctors do
          if !seen.contains k then todo := todo.push k
  return seen

/-- A constant written by the bridge author: declared in the bridge file being compiled or in
`WenBridges.Common`. -/
def bridgeAuthored (env : Environment) (c : Lean.Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some idx => env.header.moduleNames[idx.toNat]! == `WenBridges.Common

/-- (6), shared by both grades: every name in `guarded` reaches neither bridged theorem, nor any
theorem declared outside the bridge file and `WenBridges.Common` (projections excepted), with one
exemption: a theorem of the statements' own vocabulary (`vocabulary`, never the two theorems
themselves) may be reached *through an outside constant* (as `eq_of_heq` through the compiled match
of `HolonomyChain.holonomy`). A bridge-authored constant (`bridgeAuthored`) that mentions an outside
theorem directly is refused whatever the vocabulary: the bridge may not cite it as a lemma. Returns
the vocabulary theorems that were reached, for the record. -/
def checkGuardedReach (guarded : List Lean.Name) (wenThm daoThm : Lean.Name) (what : String) :
    MetaM (Array Lean.Name) := do
  let env ← getEnv
  let vocab := vocabulary env [wenThm, daoThm]
  let mut viaVocab : NameSet := {}
  for n in guarded do
    let r := reach env n
    for bad in [wenThm, daoThm] do
      if r.contains bad then
        throwError "bridge guard: {n} reaches {bad}; {what} must not use either theorem"
    for c in r do
      if bridgeAuthored env c then
        if let some ci := env.find? c then
          for d in ci.getUsedConstantsAsSet do
            if let some (.thmInfo _) := env.find? d then
              unless allowedTheorem env d do
                throwError "bridge guard: {c} (reached from {n}) cites the theorem {d}, declared outside this bridge and WenBridges.Common"
      if let some (.thmInfo _) := env.find? c then
        unless allowedTheorem env c do
          if vocab.contains c then viaVocab := viaVocab.insert c
          else
            throwError "bridge guard: {n} reaches the theorem {c}, declared outside this bridge and WenBridges.Common"
  return viaVocab.toArray.qsort (·.toString < ·.toString)

/-- (6), shared: `collectAxioms` is empty for every name; the JSON lines of the record. -/
def checkAxioms (names : List Lean.Name) : MetaM (Array Json) := do
  let mut axJson := #[]
  for n in names do
    let ax ← collectAxioms n
    unless ax.isEmpty do throwError "bridge guard: {n} depends on axioms {ax}"
    axJson := axJson.push (Json.mkObj [("theorem", jname n), ("axioms", .arr #[])])
  return axJson

/-- Grade (c): instantiate the binders of `ty` with the Wen telescope `xs`, checking binder by
binder that each binder type is the Wen statement's (up to binder names and infos). Returns what is
left after the Wen telescope. -/
def openAgainst (what : String) (ty : Expr) (xs : Array Expr) : MetaM Expr := do
  let mut t := ty
  for x in xs do
    match t.consumeMData with
    | .forallE _ d b _ =>
      let xt ← inferType x
      unless canon d == canon xt do
        throwError "bridge guard: {what}: binder type{indentExpr d}\nis not the Wen statement's{indentExpr xt}"
      t := b.instantiate1 x
    | _ => throwError "bridge guard: {what} has fewer binders than the Wen statement"
  return t

/-- Grade (c), the record of one theorem's premise usage: (unused premise names, per leaf the names
of the premises it uses), names taken from that side's entries. -/
def namedReading (thm andN introN : Lean.Name) (projs : List (Lean.Name × Lean.Name × Lean.Name))
    (side : List CSide) : MetaM (Array String × Array (String × Array String)) := do
  let (unused, lvs) ← reading thm andN introN projs
  let nm (i : Nat) : String := ((side.find? (·.index == i)).map (·.name)).getD s!"#{i}"
  let srt (a : Array Nat) : Array Nat := a.qsort (· < ·)
  return ((srt unused).map nm, lvs.map fun (p, u) => (p, (srt u).map nm))

/-- Grade (c): the Wen premises a glue theorem's proof uses (binders `0 … n-1` of its type are the
Wen telescope), and, per Wen conclusion leaf of the conclusion glue, whether the leaf uses the Dao
conclusion (binder `n`). The leaves are read along the glue's conclusion with the bridge file's
own entry predicates unfolded (`ownPrefix`), so a Wen conclusion `A ∧ B` gives two leaves, not the
one opaque `WenEntry.conclusion …`. -/
def glueReading (glue : Lean.Name) (n : Nat) (s : Spec) (isConclusion : Bool)
    (ownPrefix : Lean.Name) :
    MetaM (Array String × Array (String × Bool × Array String)) := do
  let some ci := (← getEnv).find? glue | throwError "bridge guard: {glue} not found"
  let some v := ci.value? (allowOpaque := true) | throwError "bridge guard: {glue} has no value"
  forallTelescope ci.type fun ys gconcl => do
    let body ← norm glue [(s.wenAndLeft, s.wenAndRight, s.wenAndIntro)] (mkAppN v ys).headBeta
    let nm (i : Nat) : String := ((s.wenSide.find? (·.index == i)).map (·.name)).getD s!"#{i}"
    let usedBy (pf : Expr) : MetaM (Array String) := do
      let mut out := #[]
      for i in [0:min n ys.size] do
        if (← isPremise ys[i]!) && pf.containsFVar ys[i]!.fvarId! then out := out.push (nm i)
      return out
    let all ← usedBy body
    if !isConclusion then return (all, #[])
    unless ys.size == n + 1 do
      throwError "bridge guard: conclusion glue {glue} does not take the Dao conclusion after the Wen telescope"
    let dc := ys[n]!
    let gty ← deltaExpand gconcl (fun c => ownPrefix.isPrefixOf c)
    let mut out := #[]
    for (path, _, pf) in leaves s.wenAnd s.wenAndIntro gty body "" do
      out := out.push (path, pf.containsFVar dc.fvarId!, ← usedBy pf)
    return (all, out)

/-- Grade (c): every mechanical check (README, "Grades of correspondence"), then the record. The Wen
law is an instance or a weakening of the Dao theorem, so the bridge has one transport, the Wen
statement from the Dao theorem:
* both restated statements are the theorems' types and both sides' entries are their telescopes
  (`checkStatement`, as at grade (b));
* the substitution: every Dao carrier has a definition `σ` over the whole Wen telescope (its binder
  types are the Wen statement's), and wherever a glue theorem applies a Dao entry, each argument is
  the `σ` of the Dao binder the Dao statement passes there (compared after unfolding `σ`);
* every Dao premise has a glue theorem `∀ Wen telescope, DaoEntry (σ …)`;
* the conclusion glue is `∀ Wen telescope, DaoConclusion (σ …) → WenConclusion`, and the Wen
  conclusion is the Wen statement's own;
* non-vacuity: in the conclusion glue's proof, every Wen conclusion leaf uses the Dao conclusion;
* the glue, the substitutions, the data bridges and helpers reach neither theorem nor any theorem
  outside this file and `Common`; the transport reaches the Dao theorem and every glue and `σ`, and
  not the Wen theorem; nothing depends on an axiom. -/
def runC (s : Spec) (ownPrefix : Lean.Name) : MetaM Unit := do
  let env ← getEnv
  unless s.entries.isEmpty do
    throwError "bridge guard: grade (c) records its entries per side (wenSide, daoSide), not as pairs"
  unless s.relation == "instance" || s.relation == "weakening" do
    throwError "bridge guard: grade (c) relation must be instance or weakening, not {s.relation}"
  unless s.daoFromWen.isAnonymous do
    throwError "bridge guard: grade (c) has one transport (wenFromDao); daoFromWen must be anonymous"
  if s.specialised.isEmpty then throwError "bridge guard: grade (c) must record what was specialised"
  let some dci := env.find? s.daoThm | throwError "bridge guard: {s.daoThm} not found"
  let some wsci := env.find? s.wenStatement | throwError "bridge guard: {s.wenStatement} not found"
  let some wsv := wsci.value? | throwError "bridge guard: {s.wenStatement} is not a definition"
  let _wenPat ← checkStatement true s.wenStatement s.wenThm (s.wenSide.map (·.side))
    wsv.getForallBinderNames ownPrefix
  let daoPat ← checkStatement false s.daoStatement s.daoThm (s.daoSide.map (·.side))
    dci.type.getForallBinderNames ownPrefix
  for (stmt, thm, n) in [(s.wenStatement, s.wenThm, s.wenStatementIsExport),
                         (s.daoStatement, s.daoThm, s.daoStatementIsDao)] do
    let some ci := env.find? n | throwError "bridge guard: {n} not found"
    unless ci.type.isConstOf stmt do throwError "bridge guard: {n} does not state {stmt}"
    let some v := ci.value? (allowOpaque := true) | throwError "bridge guard: {n} has no value"
    unless v.getAppFn.isConstOf thm && v.getAppNumArgs == 0 do
      throwError "bridge guard: {n} is not the bare constant {thm}"
  for e in s.wenSide do
    unless e.glue.isAnonymous do throwError "bridge guard: Wen entry {e.name} carries glue; glue is Dao-side"
  for e in s.daoSide do
    if e.glue.isAnonymous then throwError "bridge guard: Dao entry {e.name} has no substitution or glue"
  let sigmas := (s.daoSide.filter (·.sort == "carrier")).map (·.glue)
  let premGlue := (s.daoSide.filter (·.sort == "premise")).map (·.glue)
  let some ce := s.daoSide.find? (·.sort == "conclusion") | throwError "bridge guard: no Dao conclusion"
  let lvls := wsci.levelParams.map Level.param
  let isSigma (c : Lean.Name) : Bool := sigmas.contains c
  let mut sigmaJson := #[]
  -- the substitution and the glue types, against the Wen telescope
  let sigmaTerms ← forallTelescope wsv fun xs wConcl => do
    let n := xs.size
    let fetch (c : Lean.Name) (kind : String) : MetaM ConstantInfo := do
      let some ci := (← getEnv).find? c | throwError "bridge guard: {c} not found"
      unless ci.levelParams.length == lvls.length do
        throwError "bridge guard: {kind} {c} has {ci.levelParams.length} universe parameters, the Wen statement {lvls.length}"
      return ci
    let mut terms : Array (Nat × Expr) := #[]
    for e in s.daoSide.filter (·.sort == "carrier") do
      let ci ← fetch e.glue "substitution"
      unless ci matches .defnInfo _ do throwError "bridge guard: substitution {e.glue} is not a definition"
      -- its binders are the Wen telescope (what is left is the Dao carrier's type)
      let _ ← openAgainst s!"substitution {e.glue}" (ci.type.instantiateLevelParams ci.levelParams lvls) xs
      let some cv := ci.value? | throwError "bridge guard: substitution {e.glue} has no value"
      let v := (cv.instantiateLevelParams ci.levelParams lvls).beta xs
      terms := terms.push (e.index, ← deltaExpand v isSigma)
    let checkDaoApp (what : String) (app : Expr) (entry : Lean.Name) (daoArgs : Array Nat) :
        MetaM Unit := do
      unless app.getAppFn.isConstOf entry do
        throwError "bridge guard: {what} does not apply the Dao entry {entry}{indentExpr app}"
      let args := app.getAppArgs
      unless args.size == daoArgs.size do
        throwError "bridge guard: {what} applies {entry} to {args.size} arguments, the Dao statement to {daoArgs.size}"
      for k in [0:args.size] do
        let d := daoArgs[k]!
        let some (_, t) := terms.find? (·.1 == d)
          | throwError "bridge guard: {what}: Dao binder #{d} is not a carrier with a substitution"
        let a ← deltaExpand args[k]! isSigma
        unless canon a == canon t do
          throwError "bridge guard: {what}: argument {k} of {entry} is{indentExpr a}\nnot the substitution of Dao binder #{d}{indentExpr t}"
    for e in s.daoSide.filter (·.sort == "premise") do
      let ci ← fetch e.glue "premise glue"
      unless ci matches .thmInfo _ do throwError "bridge guard: premise glue {e.glue} is not a theorem"
      let rest ← openAgainst s!"premise glue {e.glue}" (ci.type.instantiateLevelParams ci.levelParams lvls) xs
      let some (_, da) := daoPat.find? (·.1 == e.index) | throwError "bridge guard: no Dao pattern for {e.name}"
      checkDaoApp s!"premise glue {e.glue}" rest e.entry da
    let ci ← fetch ce.glue "conclusion glue"
    unless ci matches .thmInfo _ do throwError "bridge guard: conclusion glue {ce.glue} is not a theorem"
    let rest ← openAgainst s!"conclusion glue {ce.glue}" (ci.type.instantiateLevelParams ci.levelParams lvls) xs
    match rest.consumeMData with
    | .forallE _ d b _ =>
      if b.hasLooseBVars then
        throwError "bridge guard: conclusion glue {ce.glue}: its conclusion depends on the Dao conclusion's proof"
      let some (_, da) := daoPat.find? (·.1 == ce.index) | throwError "bridge guard: no Dao conclusion pattern"
      checkDaoApp s!"conclusion glue {ce.glue}" d ce.entry da
      unless canon b == canon wConcl do
        throwError "bridge guard: conclusion glue {ce.glue} does not conclude the Wen statement's conclusion{indentExpr b}\nvs{indentExpr wConcl}"
    | _ => throwError "bridge guard: conclusion glue {ce.glue} does not take the Dao conclusion"
    let _ := n
    let mut out := #[]
    for (i, t) in terms do
      out := out.push (i, toString (← ppExpr t), t.consumeMData.isFVar)
    return out
  for e in s.daoSide.filter (·.sort == "carrier") do
    let term := ((sigmaTerms.find? (·.1 == e.index)).map (·.2.1)).getD ""
    sigmaJson := sigmaJson.push <| Json.mkObj [("dao_binder", jstr e.name), ("dao_index", toJson e.index),
      ("substitution", jname e.glue), ("term", jstr term)]
  -- the relation label, as far as it is mechanical: a weakening substitutes every Dao carrier by
  -- a bare Wen binder; an instance substitutes at least one by a term that is not
  -- (both labels pass every other check alike; whether the Wen conclusion also states less than
  -- the substituted Dao conclusion is not checked, so `instance` reads "instance, possibly weakened")
  let bare := sigmaTerms.filter (·.2.2)
  if s.relation == "weakening" && bare.size != sigmaTerms.size then
    throwError "bridge guard: relation weakening, but the substitution of Dao binder(s) {(sigmaTerms.filter (!·.2.2)).map (·.1)} is not a bare Wen binder (that is an instance)"
  if s.relation == "weakening" && (bare.map (·.2.1)).toList.eraseDups.length != bare.size then
    throwError "bridge guard: relation weakening, but two Dao carriers are substituted by the same Wen binder (that is an instance)"
  if s.relation == "instance" && bare.size == sigmaTerms.size &&
      (bare.map (·.2.1)).toList.eraseDups.length == bare.size then
    throwError "bridge guard: relation instance, but every substitution is a distinct bare Wen binder (that is a weakening)"
  -- both proofs' readings (two telescopes, so no cross-check), the Wen one first: its leaf paths
  -- are the ones the conclusion glue must have
  let (wUnused, wLeaves) ← namedReading s.wenThm s.wenAnd s.wenAndIntro
    [(s.wenAndLeft, s.wenAndRight, s.wenAndIntro)] s.wenSide
  let (dUnused, dLeaves) ← namedReading s.daoThm ``And ``And.intro
    [(``And.left, ``And.right, ``And.intro)] s.daoSide
  -- non-vacuity: every Wen conclusion leaf of the conclusion glue uses the Dao conclusion, and the
  -- glue's leaves are the Wen theorem's own
  let n := wsv.getForallBinderNames.length
  let (_, concLeaves) ← glueReading ce.glue n s true ownPrefix
  let gPaths := concLeaves.map (·.1)
  let wPaths := wLeaves.map (·.1)
  unless gPaths == wPaths do
    throwError "bridge guard: the conclusion glue {ce.glue} has the leaves {gPaths}, the Wen theorem {wPaths}; non-vacuity is read per leaf, so the glue must prove each Wen conclusion leaf separately"
  for (path, usesDao, _) in concLeaves do
    unless usesDao do
      throwError "bridge guard: leaf {path} of the conclusion glue {ce.glue} does not use the Dao conclusion (vacuous)"
  let mut premGlueJson := #[]
  for e in s.daoSide.filter (·.sort == "premise") do
    let (used, _) ← glueReading e.glue n s false ownPrefix
    premGlueJson := premGlueJson.push <| Json.mkObj [("dao_premise", jstr e.name),
      ("glue", jname e.glue), ("wen_premises_used", .arr (used.map jstr))]
  -- reach and transport
  let glue := premGlue ++ [ce.glue]
  let guarded := glue ++ sigmas ++ s.dataBridges.map (·.2.2) ++ s.helpers
  let viaVocab ← checkGuardedReach guarded s.wenThm s.daoThm "the glue"
  checkTransport s.wenFromDao s.wenStatement s.wenThm (s.daoThm :: glue ++ sigmas)
  let axJson ← checkAxioms (guarded ++ [s.wenFromDao, s.wenStatementIsExport, s.daoStatementIsDao])
  let sideJson (side : List CSide) : Json := .arr <| side.toArray.map fun e => Json.mkObj [
    ("sort", jstr e.sort), ("index", toJson e.index), ("name", jstr e.name),
    ("restated_as", if e.entry.isAnonymous then .null else jname e.entry),
    ("glue", if e.glue.isAnonymous then .null else jname e.glue)]
  let rec_ := Json.mkObj [
    ("id", jstr s.id),
    ("wen", Json.mkObj [("name_zh", jstr s.wenZh), ("name_en", jstr s.wenEn), ("unit", jstr s.wenUnit),
                        ("file", jstr s.wenFile), ("wen_core_file", jstr s.wenCoreFile),
                        ("exported_as", jname s.wenThm)]),
    ("dao", Json.mkObj [("name", jname s.daoThm), ("file", jstr s.daoFile)]),
    ("correspondence", Json.mkObj [("grade", jstr "c"), ("relation", jstr s.relation),
      ("relation_checked", jstr (if s.relation == "weakening"
        then "every substitution is a distinct bare Wen binder"
        else "some substitution is not a distinct bare Wen binder; whether the Wen conclusion also states less than the substituted Dao conclusion is not checked: instance, possibly weakened")),
      ("direction", jstr "wen_from_dao"), ("specialised", jstr s.specialised),
      ("substitution", .arr sigmaJson)]),
    ("wen_entries", sideJson s.wenSide),
    ("dao_entries", sideJson s.daoSide),
    ("bridge_theorems", Json.mkObj [
      ("1_data_bridges", .arr (s.dataBridges.toArray.map fun (w, d, t) =>
          Json.mkObj [("wen", jname w), ("lean_or_dao", jname d), ("theorem", jname t)])),
      ("1_helpers", .arr (s.helpers.toArray.map jname)),
      ("2_wen_statement", jname s.wenStatement),
      ("2_wen_statement_is_the_export", jname s.wenStatementIsExport),
      ("3_dao_statement", jname s.daoStatement),
      ("3_dao_statement_is_dao", jname s.daoStatementIsDao),
      ("4_substitution", .arr (sigmas.toArray.map jname)),
      ("4_premise_glue", .arr (premGlue.toArray.map jname)),
      ("4_conclusion_glue", jname ce.glue),
      ("5_transports", Json.mkObj [("dao_from_wen", .null), ("wen_from_dao", jname s.wenFromDao)])]),
    ("guard", Json.mkObj [
      ("statements_match_theorem_types", .bool true),
      ("entries_match_both_telescopes", .bool true),
      ("glue_types_match_substitution_and_entries", .bool true),
      ("conclusion_glue_uses_dao_conclusion_in_every_leaf", .bool true),
      ("transport_states_wen_statement_and_uses_dao_theorem", .bool true),
      ("glue_reaches_no_outside_theorem", .bool true),
      ("outside_theorems_reached_only_through_the_statements_vocabulary", .arr (viaVocab.map jname))]),
    ("axioms", .arr axJson),
    ("usage_cross_check", Json.mkObj [
      ("note", jstr "grade (c): the two telescopes differ, so the readings are recorded side by side, not compared"),
      ("wen_unused_premises", .arr (wUnused.map jstr)),
      ("wen_leaves", .arr (wLeaves.map fun (p, u) => Json.mkObj [("wen_path", jstr p),
          ("wen_premises_used", .arr (u.map jstr))])),
      ("dao_unused_premises", .arr (dUnused.map jstr)),
      ("leaves", .arr (dLeaves.map fun (p, u) => Json.mkObj [("dao_path", jstr p),
          ("dao_premises_used", .arr (u.map jstr))])),
      ("premise_glue", .arr premGlueJson),
      ("conclusion_glue_leaves", .arr (concLeaves.map fun (p, d, u) => Json.mkObj [("wen_path", jstr p),
          ("uses_dao_conclusion", .bool d), ("wen_premises_used", .arr (u.map jstr))])),
      ("agree", .null)])]
  if let some dir ← IO.getEnv "WEN_BRIDGES_REPORT_DIR" then
    IO.FS.writeFile (System.FilePath.mk dir / s!"{s.id}.json") (rec_.pretty ++ "\n")
  IO.println s!"bridge {s.id}: guard passed (grade c, {s.relation})"

/-- Run every mechanical check of a bridge; on success, write its record as JSON to
`$WEN_BRIDGES_REPORT_DIR/<id>.json` when that variable is set. -/
def run (s : Spec) (ownPrefix : Lean.Name) : MetaM Unit := do
  if s.grade == "c" then return ← runC s ownPrefix
  unless s.grade == "b" do throwError "bridge guard: unknown grade {s.grade}"
  unless s.wenSide.isEmpty && s.daoSide.isEmpty do
    throwError "bridge guard: grade (b) records its entries as pairs (entries), not per side"
  let env ← getEnv
  -- (2), (3), (7): the restated statements are the two theorems' types, and the recorded entries
  -- (positions, sorts, names, predicates) are the real telescopes
  let some dci := env.find? s.daoThm | throwError "bridge guard: {s.daoThm} not found"
  let some wsci := env.find? s.wenStatement | throwError "bridge guard: {s.wenStatement} not found"
  let some wsv := wsci.value? | throwError "bridge guard: {s.wenStatement} is not a definition"
  -- the export's binders are `x0, x1, …`: Wen names are checked against the restatement here and
  -- against the Wen source by the verifier
  let wenPat ← checkStatement true s.wenStatement s.wenThm (s.entries.map (·.side true))
    wsv.getForallBinderNames ownPrefix
  let daoPat ← checkStatement false s.daoStatement s.daoThm (s.entries.map (·.side false))
    dci.type.getForallBinderNames ownPrefix
  for (stmt, thm, n) in [(s.wenStatement, s.wenThm, s.wenStatementIsExport),
                         (s.daoStatement, s.daoThm, s.daoStatementIsDao)] do
    let some ci := env.find? n | throwError "bridge guard: {n} not found"
    unless ci.type.isConstOf stmt do throwError "bridge guard: {n} does not state {stmt}"
    let some v := ci.value? (allowOpaque := true) | throwError "bridge guard: {n} has no value"
    unless v.getAppFn.isConstOf thm && v.getAppNumArgs == 0 do
      throwError "bridge guard: {n} is not the bare constant {thm}"
  let wenToDao (i : Nat) : Option Nat := (s.entries.find? (·.wenIndex == i)).map (·.daoIndex)
  -- (4) every premise and the conclusion has an entry-wise equivalence of the right type
  let tied := s.entries.filter (·.sort != "carrier")
  for e in tied do
    if e.equiv.isAnonymous then throwError "bridge guard: entry {e.wenName} has no equivalence"
    let some (_, wa) := wenPat.find? (·.1 == e.wenIndex)
      | throwError "bridge guard: no Wen pattern for {e.wenName}"
    let some (_, da) := daoPat.find? (·.1 == e.daoIndex)
      | throwError "bridge guard: no Dao pattern for {e.daoName}"
    checkEquiv e wa da wenToDao
  let equivs := tied.map (·.equiv)
  -- (6) the entry-wise equivalences, data bridges and helpers reach neither theorem, nor any
  -- theorem declared outside this file and `WenBridges.Common` (projections excepted)
  let guarded := equivs ++ s.dataBridges.map (·.2.2) ++ s.helpers
  let viaVocab ← checkGuardedReach guarded s.wenThm s.daoThm "an entry-wise equivalence"
  -- (5) each transport states its statement, uses the other side's theorem and every
  -- equivalence, and does not use its own side's theorem
  checkTransport s.daoFromWen s.daoStatement s.daoThm (s.wenThm :: equivs)
  checkTransport s.wenFromDao s.wenStatement s.wenThm (s.daoThm :: equivs)
  -- (6) axioms of every bridge theorem
  let axJson ← checkAxioms
    (guarded ++ [s.daoFromWen, s.wenFromDao, s.wenStatementIsExport, s.daoStatementIsDao])
  -- usage cross-check under the entry correspondence. It compares the two proofs, not the two
  -- statements: recorded, never a failure of the bridge.
  let (wUnused, wLeaves) ← reading s.wenThm s.wenAnd s.wenAndIntro
    [(s.wenAndLeft, s.wenAndRight, s.wenAndIntro)]
  let (dUnused, dLeaves) ← reading s.daoThm ``And ``And.intro
    [(``And.left, ``And.right, ``And.intro)]
  let nameD (i : Nat) : String := ((s.entries.find? (·.daoIndex == i)).map (·.daoName)).getD s!"#{i}"
  let mapSet (a : Array Nat) : MetaM (Array Nat) := do
    let mut out := #[]
    for i in a do
      let some d := wenToDao i | throwError "bridge guard: Wen premise #{i} has no entry"
      out := out.push d
    return out.qsort (· < ·)
  let sortA (a : Array Nat) : Array Nat := a.qsort (· < ·)
  let wUnusedD ← mapSet wUnused
  let unusedAgree := wUnusedD == sortA dUnused
  let mut leafJson := #[]
  let mut leavesAgree := true
  for i in [0:max wLeaves.size dLeaves.size] do
    let wl := wLeaves[i]?
    let dl := dLeaves[i]?
    let wu ← match wl with
      | some (_, u) => mapSet u
      | none => pure #[]
    let du := match dl with
      | some (_, u) => sortA u
      | none => #[]
    let same := match wl, dl with
      | some (wp, _), some (dp, _) => wp == dp && wu == du
      | _, _ => false
    leavesAgree := leavesAgree && same
    leafJson := leafJson.push <| Json.mkObj [
      ("wen_path", match wl with | some (p, _) => jstr p | none => .null),
      ("dao_path", match dl with | some (p, _) => jstr p | none => .null),
      ("wen_premises_used_as_dao_names", .arr (wu.map (jstr ∘ nameD))),
      ("dao_premises_used", .arr (du.map (jstr ∘ nameD))),
      ("agree", .bool same)]
  let usageAgree := unusedAgree && leavesAgree
  unless usageAgree do
    IO.println s!"bridge {s.id}: premise usage differs across the two proofs (unused agree: {unusedAgree}, leaves agree: {leavesAgree}); recorded, not a failure"
  -- record
  let entryJson := s.entries.toArray.map fun e => Json.mkObj [
    ("sort", jstr e.sort),
    ("wen", Json.mkObj [("index", toJson e.wenIndex), ("name", jstr e.wenName),
                        ("restated_as", if e.wenEntry.isAnonymous then .null else jname e.wenEntry)]),
    ("dao", Json.mkObj [("index", toJson e.daoIndex), ("name", jstr e.daoName),
                        ("restated_as", if e.daoEntry.isAnonymous then .null else jname e.daoEntry)]),
    ("equivalence", if e.equiv.isAnonymous then .null else jname e.equiv)]
  let rec_ := Json.mkObj [
    ("id", jstr s.id),
    ("wen", Json.mkObj [("name_zh", jstr s.wenZh), ("name_en", jstr s.wenEn), ("unit", jstr s.wenUnit),
                        ("file", jstr s.wenFile), ("wen_core_file", jstr s.wenCoreFile),
                        ("exported_as", jname s.wenThm)]),
    ("dao", Json.mkObj [("name", jname s.daoThm), ("file", jstr s.daoFile)]),
    ("correspondence", Json.mkObj [("grade", jstr "b"), ("relation", jstr "equivalent sentence"),
      ("direction", jstr "both")]),
    ("entries", .arr entryJson),
    ("bridge_theorems", Json.mkObj [
      ("1_data_bridges", .arr (s.dataBridges.toArray.map fun (w, d, t) =>
          Json.mkObj [("wen", jname w), ("lean_or_dao", jname d), ("theorem", jname t)])),
      ("1_helpers", .arr (s.helpers.toArray.map jname)),
      ("2_wen_statement", jname s.wenStatement),
      ("2_wen_statement_is_the_export", jname s.wenStatementIsExport),
      ("3_dao_statement", jname s.daoStatement),
      ("3_dao_statement_is_dao", jname s.daoStatementIsDao),
      ("4_entrywise_equivalences", .arr (equivs.toArray.map jname)),
      ("5_transports", Json.mkObj [("dao_from_wen", jname s.daoFromWen),
                                   ("wen_from_dao", jname s.wenFromDao)])]),
    ("guard", Json.mkObj [
      ("statements_match_theorem_types", .bool true),
      ("entries_match_both_telescopes", .bool true),
      ("equivalence_types_match_entries", .bool true),
      ("transports_state_the_statements_and_use_the_right_theorem", .bool true),
      ("equivalences_reach_no_outside_theorem", .bool true),
      ("outside_theorems_reached_only_through_the_statements_vocabulary", .arr (viaVocab.map jname))]),
    ("axioms", .arr axJson),
    ("usage_cross_check", Json.mkObj [
      ("wen_unused_premises_as_dao_names", .arr (wUnusedD.map (jstr ∘ nameD))),
      ("dao_unused_premises", .arr ((sortA dUnused).map (jstr ∘ nameD))),
      ("leaves", .arr leafJson),
      ("agree", .bool usageAgree)])]
  if let some dir ← IO.getEnv "WEN_BRIDGES_REPORT_DIR" then
    IO.FS.writeFile (System.FilePath.mk dir / s!"{s.id}.json") (rec_.pretty ++ "\n")
  IO.println s!"bridge {s.id}: guard passed"

end Guard

end WenBridges
