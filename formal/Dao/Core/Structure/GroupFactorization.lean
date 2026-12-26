import Dao.Core.Meta
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.Carrier
import Dao.Core.Structure.SurgicalIntervention

set_option genInjectivity false

/-!
# Carrier–Group Factorization (`归 ∘ 契 ∘ 属`), Vertical Chaining & Atom Separations

**Main theorem.** `equivMapImageFactorization`: every equivariant map factors as `Shu ∘ Qi ∘ Gui`
through its kernel coimage and image, with `Gui` realizing `KerRel`, `Qi` a setoid bijection onto
`Img f`, and `Shu` an injective inclusion.
**Main theorem.** `kerClosedIffGuiDescent`: a source predicate descends along `f.onState` if and
only if it is constant on `KerRel f` equivalence classes.

Distilled from the earlier WenLi.GroupFactorization module, reusing
`Dao.Core.Kernel.{Observation, Fixpoint, Boundaries}`, `Dao.Core.Dissipation.OrderedScale` and
`Dao.Core.Structure.{Carrier, SurgicalIntervention}` directly (`Init`-only; no `Quot` or `funext`).

Terminology follows the zero-legacy canon (`04c`): `域` for carrier space $X$, `群` for symmetry
group $G$ (`群作于域`), `蕴` for preimages $p^{-1}(b)$ (`同蕴 / 闭蕴 / 裂蕴`), `不逾` inside `量`
(`OrderedScale`), and the four modes `理 · 验 · 愿 · 闻`.

1. **Carrier–Group Systems and Equivariant Maps (`GroupStruct`, `CarrierGroupSys`, `EquivHom`):**
   Groups acting on domains (`群作于域`), equivariant maps, and vertical composition.
2. **Group Kernel (`onGroupKernelFactorization`):**
   `ker(onGroup)` contains unit, is closed under product, inverse, and conjugation;
   `onGroup a = onGroup b ↔ b⁻¹a ∈ ker`; the coset relation is a congruence; `im(onGroup)` is a
   subgroup.
3. **`归 ∘ 契 ∘ 属` (`equivHomFactorizesGuiQiShu`):**
   Every equivariant map factors as `Shu ∘ Qi ∘ Gui`: `Gui` onto the kernel coimage `Coim f`
   (setoid presentation with equality `KerRel f`), `Qi` a setoid bijection onto `Img f`, `Shu` the
   injective inclusion, all three equivariant (with `imageActPartialClosureWitness` showing `Img f`
   need not be closed under the whole target group). Includes universal property
   (`guiUniversalFactor`, `guiFactorIffKerContained`), `sectionQiDataIso`, and
   `kerClosedIffGuiDescent` (`闭蕴成象`, reusing `Observation.readsOffIffFibers`).
4. **Vertical `上下` Chaining (`verticalGuiChain`, `nestedPreimageDisjointUnion`, `coimLiftThirdIso`,
   `compositeSplitLocalizes`):**
   Nested preimages `(p₂ ∘ p₁)⁻¹(c) = ⊔_{b ∈ p₂⁻¹(c)} p₁⁻¹(b)` (`蕴中复蕴`), third-isomorphism
   lift, upward blindness persistence (`Observation.fiberSplitMapCoarsen`), and split localization
   with lower-scale shielding.
5. **Law Transfer Along `属`, `ModularWriteIsolated` Bridge, and Side-Channel Tear:**
   `writeIsolatedShuTransfersLaw`, `ShuEmbed.comp`,
   `readoutIsolatedComp`, `writeIsolatedIffEquivariant` (deterministic isolation iff readout
   equivariance / `DynamicXiang`), `readoutIsolatedOfModularWriteIsolated` (exact structural bridge
   from `SurgicalIntervention.ModularWriteIsolated` to `ReadoutIsolated` over `Observation.quotRel`),
   `readoutIsolatedOfModularWriteIsolatedPassiveClosed` + `roosterDawnTransferWitness`
   (deterministic passive-closed bridge plugging directly into `writeIsolatedShuTransfersLaw`),
   `ambientSidechannelRefutesNaiveShuTransfer` (`TEAR_AMBIENT_SIDECHANNEL`), and `isolatedAmbientTransfersWitness`.
6. **Constructive Atom Separation Witnesses:**
   `scaleAddNotDeterminedByOrderWitness` (`量` vs `不逾`),
   `passiveDynamicsNotDetermineIntervention` (`动` vs `施`), `quoteStratumSeparationWitness` (`称`
   strict `QuoteSeam.wellStratified` via `QuoteSeam`), and `valueFiberSplitWitness` (`愿`
   `ParamIndep` vs `Observation.FiberSplit` / `agreeRefutesClosedCert`).

Not proved (Rule 2): that any empirical system realizes a given `CarrierGroupSys`,
`ReadoutIsolated`, or `ModularWriteIsolated`.
-/

namespace Dao.Core.Structure.GroupFactorization

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Kernel.Boundaries
open Dao.Core.WenSemantics.SituationOperator
open Dao.Core.Structure.SurgicalIntervention

universe u v w z u' v'

/-! ## 1. Groups, Carrier–Group Systems (`群作于域`), Equivariant Maps -/

/-- A group on carrier `G` (explicit operations and laws). -/
structure GroupStruct (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mulAssoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  oneMul : ∀ a, mul one a = a
  mulOne : ∀ a, mul a one = a
  invMul : ∀ a, mul (inv a) a = one
  mulInv : ∀ a, mul a (inv a) = one

namespace GroupStruct

variable {G : Type u} (M : GroupStruct G)

theorem mulLeftCancel {a b c : G} (h : M.mul a b = M.mul a c) : b = c :=
  calc b = M.mul M.one b := (M.oneMul b).symm
    _ = M.mul (M.mul (M.inv a) a) b := congrArg (fun k => M.mul k b) (M.invMul a).symm
    _ = M.mul (M.inv a) (M.mul a b) := M.mulAssoc _ _ _
    _ = M.mul (M.inv a) (M.mul a c) := congrArg (M.mul (M.inv a)) h
    _ = M.mul (M.mul (M.inv a) a) c := (M.mulAssoc _ _ _).symm
    _ = M.mul M.one c := congrArg (fun k => M.mul k c) (M.invMul a)
    _ = c := M.oneMul c

theorem idemEqOne {a : G} (h : M.mul a a = a) : a = M.one :=
  M.mulLeftCancel (h.trans (M.mulOne a).symm)

theorem invEqOfMulEqOne {a b : G} (h : M.mul a b = M.one) : b = M.inv a :=
  M.mulLeftCancel (h.trans (M.mulInv a).symm)

theorem invOne : M.inv M.one = M.one :=
  (M.invEqOfMulEqOne (M.oneMul M.one)).symm

theorem invMulEqOneIff {a b : G} : M.mul (M.inv b) a = M.one ↔ a = b :=
  ⟨fun h =>
    calc a = M.mul M.one a := (M.oneMul a).symm
      _ = M.mul (M.mul b (M.inv b)) a := congrArg (fun k => M.mul k a) (M.mulInv b).symm
      _ = M.mul b (M.mul (M.inv b) a) := M.mulAssoc _ _ _
      _ = M.mul b M.one := congrArg (M.mul b) h
      _ = b := M.mulOne b,
   fun h => Eq.subst (motive := fun k => M.mul (M.inv b) k = M.one) h.symm (M.invMul b)⟩

end GroupStruct

/-- A domain `X` (`域`) acted on by a group `G` (`群作于域`). -/
structure CarrierGroupSys (G : Type u) (X : Type v) where
  grp : GroupStruct G
  act : G → X → X
  actOne : ∀ s, act grp.one s = s
  actMul : ∀ g h s, act (grp.mul g h) s = act g (act h s)

/-- Equivariant map between carrier–group systems: group map `onGroup` with equivariant `onState`. -/
structure EquivHom {G₁ : Type u} {X₁ : Type v} {G₂ : Type w} {X₂ : Type z}
    (A : CarrierGroupSys G₁ X₁) (B : CarrierGroupSys G₂ X₂) where
  onGroup : G₁ → G₂
  onState : X₁ → X₂
  mapMul : ∀ a b, onGroup (A.grp.mul a b) = B.grp.mul (onGroup a) (onGroup b)
  equivariant : ∀ g s, onState (A.act g s) = B.act (onGroup g) (onState s)

/-- Composite of equivariant maps (vertical `上下` scale chaining). -/
def EquivHom.comp {G₁ : Type u} {X₁ : Type v} {G₂ : Type w} {X₂ : Type z}
    {G₃ : Type u'} {X₃ : Type v'}
    {A : CarrierGroupSys G₁ X₁} {B : CarrierGroupSys G₂ X₂} {C : CarrierGroupSys G₃ X₃}
    (f₂ : EquivHom B C) (f₁ : EquivHom A B) : EquivHom A C where
  onGroup g := f₂.onGroup (f₁.onGroup g)
  onState s := f₂.onState (f₁.onState s)
  mapMul a b := (congrArg f₂.onGroup (f₁.mapMul a b)).trans (f₂.mapMul _ _)
  equivariant g s := (congrArg f₂.onState (f₁.equivariant g s)).trans (f₂.equivariant _ _)

section Kernel

variable {G₁ : Type u} {X₁ : Type v} {G₂ : Type w} {X₂ : Type z}
  {A : CarrierGroupSys G₁ X₁} {B : CarrierGroupSys G₂ X₂}

/-! ## 2. Group Kernel of `onGroup` -/

/-- Kernel of the group part: `onGroup a = 1`. -/
def KerG (f : EquivHom A B) (a : G₁) : Prop :=
  f.onGroup a = B.grp.one

theorem onGroupOne (f : EquivHom A B) : f.onGroup A.grp.one = B.grp.one :=
  B.grp.idemEqOne
    ((f.mapMul A.grp.one A.grp.one).symm.trans (congrArg f.onGroup (A.grp.oneMul A.grp.one)))

theorem onGroupInv (f : EquivHom A B) (a : G₁) :
    f.onGroup (A.grp.inv a) = B.grp.inv (f.onGroup a) :=
  B.grp.invEqOfMulEqOne
    ((f.mapMul a (A.grp.inv a)).symm.trans
      ((congrArg f.onGroup (A.grp.mulInv a)).trans (onGroupOne f)))

/-- **Group kernel factorization (`0`-ax):** `ker(onGroup)` is a normal subgroup, kernel cosets are
the fibers (`蕴`) of `onGroup`, the coset relation is a congruence, and the image is a subgroup. -/
theorem onGroupKernelFactorization (f : EquivHom A B) :
    KerG f A.grp.one ∧
    (∀ a b, KerG f a → KerG f b → KerG f (A.grp.mul a b)) ∧
    (∀ a, KerG f a → KerG f (A.grp.inv a)) ∧
    (∀ a b, KerG f a → KerG f (A.grp.mul (A.grp.mul b a) (A.grp.inv b))) ∧
    (∀ a b, f.onGroup a = f.onGroup b ↔ KerG f (A.grp.mul (A.grp.inv b) a)) ∧
    (∀ a a' b b', f.onGroup a = f.onGroup a' → f.onGroup b = f.onGroup b' →
      f.onGroup (A.grp.mul a b) = f.onGroup (A.grp.mul a' b')) ∧
    (∃ c, f.onGroup c = B.grp.one) ∧
    (∀ h₁ h₂, (∃ a, f.onGroup a = h₁) → (∃ b, f.onGroup b = h₂) →
      ∃ c, f.onGroup c = B.grp.mul h₁ h₂) ∧
    (∀ h, (∃ a, f.onGroup a = h) → ∃ c, f.onGroup c = B.grp.inv h) := by
  refine ⟨onGroupOne f, ?_, ?_, ?_, ?_, ?_, ⟨A.grp.one, onGroupOne f⟩, ?_, ?_⟩
  · intro a b ha hb
    show f.onGroup (A.grp.mul a b) = B.grp.one
    rw [f.mapMul, ha, hb]
    exact B.grp.oneMul _
  · intro a ha
    show f.onGroup (A.grp.inv a) = B.grp.one
    rw [onGroupInv f, ha]
    exact B.grp.invOne
  · intro a b ha
    show f.onGroup (A.grp.mul (A.grp.mul b a) (A.grp.inv b)) = B.grp.one
    rw [f.mapMul, f.mapMul, onGroupInv f, ha, B.grp.mulOne]
    exact B.grp.mulInv _
  · intro a b
    have key : f.onGroup (A.grp.mul (A.grp.inv b) a) =
        B.grp.mul (B.grp.inv (f.onGroup b)) (f.onGroup a) := by
      rw [f.mapMul, onGroupInv f]
    exact ⟨fun h => key.trans (B.grp.invMulEqOneIff.mpr h),
           fun h => B.grp.invMulEqOneIff.mp (key.symm.trans h)⟩
  · intro a a' b b' ha hb
    rw [f.mapMul, f.mapMul, ha, hb]
  · intro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨A.grp.mul a b, ?_⟩
    rw [f.mapMul, ha, hb]
  · intro _ ⟨a, ha⟩
    refine ⟨A.grp.inv a, ?_⟩
    rw [onGroupInv f, ha]

/-! ## 3. `归 ∘ 契 ∘ 属`: Kernel Coimage, Setoid Bijection, Injective Inclusion -/

/-- Kernel congruence of the state map (`同蕴` of `归`): `onState s = onState t`. -/
def KerRel (f : EquivHom A B) (s t : X₁) : Prop :=
  f.onState s = f.onState t

/-- `KerRel` is an equivalence relation invariant under the source action (a `G₁`-congruence). -/
theorem kerRelActCongruence (f : EquivHom A B) :
    (∀ s, KerRel f s s) ∧ (∀ s t, KerRel f s t → KerRel f t s) ∧
    (∀ s t r, KerRel f s t → KerRel f t r → KerRel f s r) ∧
    (∀ g s t, KerRel f s t → KerRel f (A.act g s) (A.act g t)) :=
  ⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h h' => h.trans h',
   fun g s t h =>
     (f.equivariant g s).trans ((congrArg (B.act (f.onGroup g)) h).trans (f.equivariant g t).symm)⟩

/-- Kernel coimage of `f`: domain `X₁` read up to `KerRel f` (setoid presentation, no `Quot`). -/
structure Coim (f : EquivHom A B) where
  rep : X₁

/-- Equality on the coimage: kernel congruence of representatives. -/
def CoimEq (f : EquivHom A B) (c d : Coim f) : Prop :=
  KerRel f c.rep d.rep

/-- Image of the state map: `{y | ∃ s, onState s = y}`. -/
abbrev Img (f : EquivHom A B) : Type z :=
  {y : X₂ // ∃ s, f.onState s = y}

/-- `归`: the kernel quotient map onto the coimage. -/
def Gui (f : EquivHom A B) (s : X₁) : Coim f :=
  ⟨s⟩

/-- `契`: the induced bijection of setoids from the coimage onto the image. -/
def Qi (f : EquivHom A B) (c : Coim f) : Img f :=
  ⟨f.onState c.rep, c.rep, rfl⟩

/-- `属`: the injective inclusion of the image into the target domain. -/
def Shu (f : EquivHom A B) (y : Img f) : X₂ :=
  y.val

/-- Induced source action on the coimage. -/
def coimAct (f : EquivHom A B) (g : G₁) (c : Coim f) : Coim f :=
  ⟨A.act g c.rep⟩

/-- Restricted target action of `im(onGroup)` on the image. -/
def imgAct (f : EquivHom A B) (g : G₁) (y : Img f) : Img f :=
  ⟨B.act (f.onGroup g) y.val,
   Exists.elim y.property fun s hs =>
     ⟨A.act g s, (f.equivariant g s).trans (congrArg (B.act (f.onGroup g)) hs)⟩⟩

/-- **First-isomorphism factorization `属 ∘ 契 ∘ 归` (P1 construction, `0`-ax):**
The composite is `onState` (`rfl`); `归` has the kernel `蕴` fibers; `契` respects and reflects
them and surjects onto `Img f`; `属` is injective; all three maps are equivariant. -/
@[pillar P1 construction]
theorem equivMapImageFactorization (f : EquivHom A B) :
    (∀ s, Shu f (Qi f (Gui f s)) = f.onState s) ∧
    (∀ s t, CoimEq f (Gui f s) (Gui f t) ↔ KerRel f s t) ∧
    (∀ c d : Coim f, CoimEq f c d ↔ Qi f c = Qi f d) ∧
    (∀ y : Img f, ∃ c : Coim f, Qi f c = y) ∧
    (∀ y y' : Img f, Shu f y = Shu f y' → y = y') ∧
    (∀ g s, Gui f (A.act g s) = coimAct f g (Gui f s)) ∧
    (∀ g c, Qi f (coimAct f g c) = imgAct f g (Qi f c)) ∧
    (∀ g y, Shu f (imgAct f g y) = B.act (f.onGroup g) (Shu f y)) :=
  ⟨fun _ => rfl,
   fun _ _ => Iff.rfl,
   fun _ _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩,
   fun y => Exists.elim y.property fun s hs => ⟨⟨s⟩, Subtype.ext hs⟩,
   fun _ _ h => Subtype.ext h,
   fun _ _ => rfl,
   fun g c => Subtype.ext (f.equivariant g c.rep),
   fun _ _ => rfl⟩

/-- [COMPAT ALIAS] Function image factorization (not group `G/KerG ≅ Im`). -/
abbrev equivHomFactorizesGuiQiShu := @equivMapImageFactorization

/-- With an explicit section of the image, `契` has a data-level inverse up to `KerRel`. -/
theorem sectionQiDataIso (f : EquivHom A B) (sec : Img f → X₁)
    (hSec : ∀ y, f.onState (sec y) = y.val) :
    (∀ y, Qi f (Gui f (sec y)) = y) ∧ (∀ c, CoimEq f (Gui f (sec (Qi f c))) c) :=
  ⟨fun y => Subtype.ext (hSec y), fun c => hSec (Qi f c)⟩

/-- **`闭蕴成象` along `归`:** a predicate on `X₁` descends to `X₂` iff it is constant on every
kernel fiber (`Observation.readsOffIffFibers`). -/
theorem kerClosedIffGuiDescent (f : EquivHom A B) (P : X₁ → Prop) :
    (∃ d : X₂ → Prop, ∀ s, P s ↔ d (f.onState s)) ↔ ∀ s t, KerRel f s t → (P s ↔ P t) :=
  readsOffIffFibers f.onState P

/-- Descent along `归` of an equivariant map out of the same source. -/
def guiDescend {G₃ : Type u'} {X₃ : Type v'} {C : CarrierGroupSys G₃ X₃}
    (f : EquivHom A B) (h : EquivHom A C) (c : Coim f) : X₃ :=
  h.onState c.rep

/-- **Universal property of `归` (`0`-ax):** if `KerRel f ⊆ KerRel h`, `h` descends along `归` to
a `CoimEq`-respecting equivariant map, and every `k` with `k ∘ 归 = h` agrees with it. -/
theorem guiUniversalFactor {G₃ : Type u'} {X₃ : Type v'} {C : CarrierGroupSys G₃ X₃}
    (f : EquivHom A B) (h : EquivHom A C) (hKer : ∀ s t, KerRel f s t → KerRel h s t) :
    (∀ s, guiDescend f h (Gui f s) = h.onState s) ∧
    (∀ c d, CoimEq f c d → guiDescend f h c = guiDescend f h d) ∧
    (∀ g c, guiDescend f h (coimAct f g c) = C.act (h.onGroup g) (guiDescend f h c)) ∧
    (∀ k : Coim f → X₃, (∀ s, k (Gui f s) = h.onState s) → ∀ c, k c = guiDescend f h c) :=
  ⟨fun _ => rfl, fun c d hcd => hKer c.rep d.rep hcd, fun g c => h.equivariant g c.rep,
   fun _ hk c => hk c.rep⟩

/-- **`h` factors through `归` on the setoid iff `KerRel f ⊆ KerRel h` (`0`-ax).** -/
theorem guiFactorIffKerContained {G₃ : Type u'} {X₃ : Type v'} {C : CarrierGroupSys G₃ X₃}
    (f : EquivHom A B) (h : EquivHom A C) :
    (∃ k : Coim f → X₃, (∀ c d, CoimEq f c d → k c = k d) ∧ ∀ s, k (Gui f s) = h.onState s) ↔
      ∀ s t, KerRel f s t → KerRel h s t :=
  ⟨fun ⟨_, hResp, hk⟩ s t hst => (hk s).symm.trans ((hResp (Gui f s) (Gui f t) hst).trans (hk t)),
   fun hKer => ⟨guiDescend f h, fun c d hcd => hKer c.rep d.rep hcd, fun _ => rfl⟩⟩

end Kernel

/-- A non-injective map has no left inverse (`非属求逆，必悖`). -/
theorem nonInjectiveNoLeftInverse {S : Type u} {T : Type v} (e : S → T)
    {s₁ s₂ : S} (hSame : e s₁ = e s₂) (hNe : s₁ ≠ s₂) :
    ¬ ∃ r : T → S, ∀ s, r (e s) = s :=
  fun ⟨r, hr⟩ => hNe ((hr s₁).symm.trans ((congrArg r hSame).trans (hr s₂)))

/-! ### Image Closure Is Only Under `im(onGroup)` (Finite Witness) -/

/-- Boolean exclusive-or. -/
def boolXor : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

/-- Trivial group on `Unit`. -/
def unitGroup : GroupStruct Unit where
  mul _ _ := ()
  one := ()
  inv _ := ()
  mulAssoc _ _ _ := rfl
  oneMul _ := rfl
  mulOne _ := rfl
  invMul _ := rfl
  mulInv _ := rfl

/-- `ℤ/2` as `(Bool, boolXor, false)`. -/
def boolXorGroup : GroupStruct Bool where
  mul := boolXor
  one := false
  inv b := b
  mulAssoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  oneMul _ := rfl
  mulOne a := by cases a <;> rfl
  invMul a := by cases a <;> rfl
  mulInv a := by cases a <;> rfl

/-- Trivial system: `Unit` acting on `Unit`. -/
def unitSys : CarrierGroupSys Unit Unit where
  grp := unitGroup
  act _ s := s
  actOne _ := rfl
  actMul _ _ _ := rfl

/-- `ℤ/2` acting on `Bool` by `boolXor`. -/
def boolSys : CarrierGroupSys Bool Bool where
  grp := boolXorGroup
  act := boolXor
  actOne _ := rfl
  actMul g h s := by cases g <;> cases h <;> cases s <;> rfl

/-- Constant equivariant map `() ↦ true` with trivial group part. -/
def constTrueHom : EquivHom unitSys boolSys where
  onGroup _ := false
  onState _ := true
  mapMul _ _ := rfl
  equivariant _ _ := rfl

/-- The image `{true}` is closed under `im(onGroup) = {false}` but not under the target group. -/
theorem imageActPartialClosureWitness :
    (∀ g, constTrueHom.onGroup g = false) ∧
    ∃ y : Img constTrueHom, ¬ ∃ s, constTrueHom.onState s = boolSys.act true y.val :=
  ⟨fun _ => rfl, ⟨⟨true, (), rfl⟩, fun ⟨_, h⟩ => Bool.noConfusion (h : true = false)⟩⟩

/-! ## 4. Vertical `上下` Chaining of `归 ∘ 契 ∘ 属` (`蕴中复蕴`) -/

section Vertical

variable {G₁ : Type u} {X₁ : Type v} {G₂ : Type w} {X₂ : Type z} {G₃ : Type u'} {X₃ : Type v'}
  {A : CarrierGroupSys G₁ X₁} {B : CarrierGroupSys G₂ X₂} {C : CarrierGroupSys G₃ X₃}

/-- **Vertical chaining (`0`-ax):** lower `蕴` lie inside composite `蕴`; composite `蕴` equal
upper `蕴` of lower images; composite `属 ∘ 契 ∘ 归` matches chained composition (`rfl`); lower
blindness persists upward (`Observation.fiberSplitMapCoarsen`). -/
theorem verticalGuiChain (f₂ : EquivHom B C) (f₁ : EquivHom A B) :
    (∀ s t, KerRel f₁ s t → KerRel (f₂.comp f₁) s t) ∧
    (∀ s t, KerRel (f₂.comp f₁) s t ↔ KerRel f₂ (f₁.onState s) (f₁.onState t)) ∧
    (∀ s, Shu (f₂.comp f₁) (Qi (f₂.comp f₁) (Gui (f₂.comp f₁) s)) =
      Shu f₂ (Qi f₂ (Gui f₂ (Shu f₁ (Qi f₁ (Gui f₁ s)))))) ∧
    (∀ P : X₁ → Prop, FiberSplit f₁.onState P → FiberSplit (f₂.comp f₁).onState P) :=
  ⟨fun _ _ h => congrArg f₂.onState h,
   fun _ _ => Iff.rfl,
   fun _ => rfl,
   fun _ hSplit => fiberSplitMapCoarsen (fun _ _ h => congrArg f₂.onState h) hSplit⟩

/-- **Nested preimage disjoint union (`蕴中复蕴`, `0`-ax):** a composite `蕴` over `c` is the
disjoint union of lower `蕴` over `f₂⁻¹(c)`. -/
theorem nestedPreimageDisjointUnion (f₂ : EquivHom B C) (f₁ : EquivHom A B) :
    (∀ s c, (f₂.comp f₁).onState s = c ↔ ∃ b, f₂.onState b = c ∧ f₁.onState s = b) ∧
    (∀ s b b', f₁.onState s = b → f₁.onState s = b' → b = b') :=
  ⟨fun s c => ⟨fun h => ⟨f₁.onState s, h, rfl⟩,
     fun ⟨_, hb, hs⟩ => Eq.subst (motive := fun x => f₂.onState x = c) hs.symm hb⟩,
   fun _ _ _ h h' => h.symm.trans h'⟩

/-- Vertical lift of coimages: the lower kernel quotient maps onto the composite one. -/
def coimLift (f₂ : EquivHom B C) (f₁ : EquivHom A B) (c : Coim f₁) : Coim (f₂.comp f₁) :=
  ⟨c.rep⟩

/-- **Third-isomorphism form of vertical `归` (`0`-ax):** `coimLift` surjects, respects `CoimEq`,
is equivariant, and equates lifted classes iff their lower images are `f₂`-equivalent. -/
theorem coimLiftThirdIso (f₂ : EquivHom B C) (f₁ : EquivHom A B) :
    (∀ d : Coim (f₂.comp f₁), ∃ c, coimLift f₂ f₁ c = d) ∧
    (∀ c d, CoimEq f₁ c d → CoimEq (f₂.comp f₁) (coimLift f₂ f₁ c) (coimLift f₂ f₁ d)) ∧
    (∀ g c, coimLift f₂ f₁ (coimAct f₁ g c) = coimAct (f₂.comp f₁) g (coimLift f₂ f₁ c)) ∧
    (∀ c d, CoimEq (f₂.comp f₁) (coimLift f₂ f₁ c) (coimLift f₂ f₁ d) ↔
      KerRel f₂ (Shu f₁ (Qi f₁ c)) (Shu f₁ (Qi f₁ d))) :=
  ⟨fun d => ⟨⟨d.rep⟩, rfl⟩, fun _ _ h => congrArg f₂.onState h, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- **Split localization across scales (`0`-ax):** every `裂蕴` on a composite scale localizes to
either the lower scale or the upper scale; any lower-closed predicate shields all lower splits. -/
theorem compositeSplitLocalizes [DecidableEq X₂] (f₂ : EquivHom B C) (f₁ : EquivHom A B)
    (P : X₁ → Prop) :
    (FiberSplit (f₂.comp f₁).onState P →
      FiberSplit f₁.onState P ∨
      ∃ s t, f₁.onState s ≠ f₁.onState t ∧ KerRel f₂ (f₁.onState s) (f₁.onState t) ∧
        P s ∧ ¬ P t) ∧
    ((∀ s t, KerRel f₁ s t → (P s ↔ P t)) → FiberSplit (f₂.comp f₁).onState P →
      ∃ s t, f₁.onState s ≠ f₁.onState t ∧ KerRel f₂ (f₁.onState s) (f₁.onState t) ∧
        P s ∧ ¬ P t) := by
  constructor
  · intro ⟨s, t, hEq, hs, ht⟩
    exact match decEq (f₁.onState s) (f₁.onState t) with
      | isTrue h1 => Or.inl ⟨s, t, h1, hs, ht⟩
      | isFalse h1 => Or.inr ⟨s, t, h1, hEq, hs, ht⟩
  · intro hClosed ⟨s, t, hEq, hs, ht⟩
    exact match decEq (f₁.onState s) (f₁.onState t) with
      | isTrue h1 => False.elim (ht ((hClosed s t h1).mp hs))
      | isFalse h1 => ⟨s, t, h1, hEq, hs, ht⟩

end Vertical

/-! ## 5. Law Transfer Along `属`, `ModularWriteIsolated` Bridge & Side-Channel Tear -/

/-- `属` with a readout (`回读`) retraction: embedding `emb`, readout `read`, `read ∘ emb = id`. -/
structure ShuEmbed (S : Type u) (T : Type v) where
  emb : S → T
  read : T → S
  readEmb : ∀ s, read (emb s) = s

theorem ShuEmbed.embInjective {S : Type u} {T : Type v} (E : ShuEmbed S T) {s₁ s₂ : S}
    (h : E.emb s₁ = E.emb s₂) : s₁ = s₂ :=
  (E.readEmb s₁).symm.trans ((congrArg E.read h).trans (E.readEmb s₂))

/-- Write-isolation through the readout: every ambient step projects to a subsystem step. -/
def ReadoutIsolated {S : Type u} {T : Type v} (stepS : S → S → Prop) (stepT : T → T → Prop)
    (read : T → S) : Prop :=
  ∀ t t', stepT t t' → stepS (read t) (read t')

/-- **Law transfer along `属` under write-isolation (P2 construction, `0`-ax):**
Closed subsystem laws pull back along `read` to closed ambient laws, and subsystem `Gfp` viability
transfers to the embedded ambient state. -/
@[pillar P2 construction]
theorem writeIsolatedShuTransfersLaw {S : Type u} {T : Type v} (E : ShuEmbed S T)
    {stepS : S → S → Prop} {stepT : T → T → Prop}
    (hIso : ReadoutIsolated stepS stepT E.read) :
    (∀ P : S → Prop, Closed stepS P → Closed stepT (fun t => P (E.read t))) ∧
    (∀ (guard : S → Prop) (s : S), Gfp (guardBoxOp stepS guard) s →
      Gfp (guardBoxOp stepT (fun t => guard (E.read t))) (E.emb s)) :=
  ⟨fun _ hP t ht t' hStep => hP (E.read t) ht (E.read t') (hIso t t' hStep),
   fun _ s ⟨K, hPost, hK⟩ =>
     ⟨fun t => K (E.read t),
      fun t ht => ⟨(hPost (E.read t) ht).1,
                   fun t' hStep => (hPost (E.read t) ht).2 (E.read t') (hIso t t' hStep)⟩,
      Eq.subst (motive := fun x => K x) (E.readEmb s).symm hK⟩⟩

/-- Vertical composite of readout embeddings `S ↪ T ↪ U`. -/
def ShuEmbed.comp {S : Type u} {T : Type v} {U : Type w} (E₂ : ShuEmbed T U) (E₁ : ShuEmbed S T) :
    ShuEmbed S U where
  emb s := E₂.emb (E₁.emb s)
  read t := E₁.read (E₂.read t)
  readEmb s := (congrArg E₁.read (E₂.readEmb (E₁.emb s))).trans (E₁.readEmb s)

/-- Write-isolation chains vertically across scales. -/
theorem readoutIsolatedComp {S : Type u} {T : Type v} {U : Type w}
    {stepS : S → S → Prop} {stepT : T → T → Prop} {stepU : U → U → Prop}
    (E₂ : ShuEmbed T U) (E₁ : ShuEmbed S T)
    (h₁ : ReadoutIsolated stepS stepT E₁.read) (h₂ : ReadoutIsolated stepT stepU E₂.read) :
    ReadoutIsolated stepS stepU (E₂.comp E₁).read :=
  fun t t' h => h₁ _ _ (h₂ t t' h)

/-- Deterministic `ReadoutIsolated` is equivariance of the readout (`象`: `read ∘ nextT = nextS ∘ read`),
yielding a commuting quotient transition (`Observation.realizedQuotientExistsIff`). -/
theorem writeIsolatedIffEquivariant {S : Type u} {T : Type v}
    (nextS : S → S) (nextT : T → T) (read : T → S) :
    ReadoutIsolated (fun s s' => s' = nextS s) (fun t t' => t' = nextT t) read ↔
      ∀ t, read (nextT t) = nextS (read t) :=
  ⟨fun h t => h t (nextT t) rfl,
   fun h t _ ht => Eq.subst (motive := fun x => read x = nextS (read t)) ht.symm (h t)⟩

/-- **Exact Bridge `ModularWriteIsolated` → `ReadoutIsolated` (`0`-ax):**
Whenever a modular system `M` is `ModularWriteIsolated` for interventions `I` outside channel `j`
(`¬ CausalScope i j`), reading channel `j` across any surgical step `doStep M sys i m'` is
`ReadoutIsolated` relative to the passive quotient transition `Observation.quotRel` on channel `j`. -/
theorem readoutIsolatedOfModularWriteIsolated {S : Type u} {Idx : Type v}
    {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (hIso : ModularWriteIsolated M sys CausalScope I)
    {i : Idx} {m' : Mech} (hi : I i m') {j : Idx} (hNot : ¬ CausalScope i j) :
    ReadoutIsolated
      (quotRel (M.channel j) (fun u v => v = passiveStep M sys u))
      (fun s s' => s' = doStep M sys i m' s)
      (M.channel j) :=
  fun s _ hs' =>
    ⟨s, passiveStep M sys s, rfl, rfl,
      ((congrArg (M.channel j) hs').trans (hIso.2 i m' j s hi hNot)).symm⟩

/-- **Deterministic Passive-Closed Bridge (`0`-ax):**
When non-downstream channel `j` is passively closed under `nextJ`
(`∀ s, M.channel j (passiveStep M sys s) = nextJ (M.channel j s)`), `ModularWriteIsolated` yields
direct deterministic `ReadoutIsolated` for `doStep M sys i m'`, plugging straight into
`writeIsolatedShuTransfersLaw`. -/
theorem readoutIsolatedOfModularWriteIsolatedPassiveClosed {S : Type u} {Idx : Type v}
    {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (hIso : ModularWriteIsolated M sys CausalScope I)
    {i : Idx} {m' : Mech} (hi : I i m') {j : Idx} (hNot : ¬ CausalScope i j)
    (nextJ : Val j → Val j)
    (hPassClosed : ∀ s, M.channel j (passiveStep M sys s) = nextJ (M.channel j s)) :
    ReadoutIsolated
      (fun v v' => v' = nextJ v)
      (fun s s' => s' = doStep M sys i m' s)
      (M.channel j) :=
  fun s _ hs' =>
    ((congrArg (M.channel j) hs').trans (hIso.2 i m' j s hi hNot)).trans (hPassClosed s)

/-- Readout embedding of dawn channel `Z` into `ConfoundedRoosterModel`. -/
def roosterDawnEmbed : ShuEmbed Bool (Bool × Bool × Bool) where
  emb z := (z, z, z)
  read := ConfoundedRoosterModel.channel .Z
  readEmb _ := rfl

/-- **Non-vacuous bridge witness (`0`-ax):** on `ConfoundedRoosterModel`, `ModularWriteIsolated`
for `do(X ← true)` yields deterministic `ReadoutIsolated` on non-downstream channel `Z` (dawn)
and transfers `Closed` and `Gfp` viability via `writeIsolatedShuTransfersLaw`. -/
theorem roosterDawnTransferWitness :
    ReadoutIsolated
      (fun z z' : Bool => z' = z)
      (fun s s' => s' = doStep ConfoundedRoosterModel ConfoundedRoosterModel.mech .X (fun _ => true) s)
      roosterDawnEmbed.read ∧
    Closed
      (fun s s' => s' = doStep ConfoundedRoosterModel ConfoundedRoosterModel.mech .X (fun _ => true) s)
      (fun s => roosterDawnEmbed.read s = true) ∧
    Gfp
      (guardBoxOp
        (fun s s' => s' = doStep ConfoundedRoosterModel ConfoundedRoosterModel.mech .X (fun _ => true) s)
        (fun s => roosterDawnEmbed.read s = true))
      (roosterDawnEmbed.emb true) :=
  have hModIso := passiveClosedNotEntailsSurgicalQuotient.2.1
  have hReadIso := readoutIsolatedOfModularWriteIsolatedPassiveClosed
    ConfoundedRoosterModel ConfoundedRoosterModel.mech roosterScope roosterDoCrow hModIso
    (i := .X) (m' := fun _ => true) ⟨rfl, fun _ => rfl⟩
    (j := .Z) (fun h => roosterChanNeZX h.symm) (fun z => z) (fun _ => rfl)
  have hTrans := writeIsolatedShuTransfersLaw roosterDawnEmbed hReadIso
  ⟨hReadIso,
   hTrans.1 (fun z => z = true) (fun _ hz _ h => h.trans hz),
   hTrans.2 (fun z => z = true) true
     ⟨fun z => z = true, fun _ hz => ⟨hz, fun _ h => h.trans hz⟩, rfl⟩⟩

/-- Subsystem: `Bool` with identity dynamics. -/
def sideStepS (s s' : Bool) : Prop :=
  s' = s

/-- Ambient: `(readout, side bit)`; the side bit toggles and, when set, writes `false` into readout. -/
def sideStepT (t t' : Bool × Bool) : Prop :=
  t'.1 = (t.1 && !t.2) ∧ t'.2 = !t.2

/-- Injective embedding with left inverse: `s ↦ (s, false)`, readout `Prod.fst`. -/
def sideEmbed : ShuEmbed Bool (Bool × Bool) where
  emb s := (s, false)
  read t := t.1
  readEmb _ := rfl

/-- Subsystem guard: readout is `true`. -/
def sideGuard (s : Bool) : Prop :=
  s = true

/-- **`TEAR_AMBIENT_SIDECHANNEL` (P1 obstruction, `0`-ax countermodel):**
`sideEmbed` is injective with a left inverse and `sideGuard` is closed and eternally viable on
`sideStepS`, yet in `sideStepT` the pulled-back law is not closed, viability breaks in two steps,
and `ReadoutIsolated` fails. -/
@[pillar P1 obstruction]
theorem ambientSidechannelRefutesNaiveShuTransfer :
    (∀ s₁ s₂, sideEmbed.emb s₁ = sideEmbed.emb s₂ → s₁ = s₂) ∧
    Closed sideStepS sideGuard ∧
    Gfp (guardBoxOp sideStepS sideGuard) true ∧
    ¬ Closed sideStepT (fun t => sideGuard (sideEmbed.read t)) ∧
    ¬ Gfp (guardBoxOp sideStepT (fun t => sideGuard (sideEmbed.read t))) (sideEmbed.emb true) ∧
    ¬ ReadoutIsolated sideStepS sideStepT sideEmbed.read := by
  refine ⟨fun _ _ h => sideEmbed.embInjective h, fun _ hs _ h => h.trans hs,
    ⟨sideGuard, fun _ hs => ⟨hs, fun _ h => h.trans hs⟩, rfl⟩, ?_, ?_, ?_⟩
  · intro hC
    exact Bool.noConfusion (hC (true, true) rfl (false, false) ⟨rfl, rfl⟩ : false = true)
  · intro ⟨_, hPost, hK⟩
    have h1 := (hPost _ hK).2 (true, true) ⟨rfl, rfl⟩
    have h2 := (hPost _ h1).2 (false, false) ⟨rfl, rfl⟩
    exact Bool.noConfusion ((hPost _ h2).1 : false = true)
  · intro hIso
    exact Bool.noConfusion (hIso (true, true) (false, false) ⟨rfl, rfl⟩ : false = true)

/-- Ambient with the same side bit but no write into the readout. -/
def isolatedStepT (t t' : Bool × Bool) : Prop :=
  t'.1 = t.1 ∧ t'.2 = !t.2

/-- **Same `属`, isolation decides (`0`-ax):** when the side bit stops writing into the readout,
`ReadoutIsolated` holds and both `Closed` and `Gfp` transfer cleanly. -/
theorem isolatedAmbientTransfersWitness :
    ReadoutIsolated sideStepS isolatedStepT sideEmbed.read ∧
    Closed isolatedStepT (fun t => sideGuard (sideEmbed.read t)) ∧
    Gfp (guardBoxOp isolatedStepT (fun t => sideGuard (sideEmbed.read t))) (sideEmbed.emb true) :=
  have hIso : ReadoutIsolated sideStepS isolatedStepT sideEmbed.read := fun _ _ h => h.1
  have hT := writeIsolatedShuTransfersLaw sideEmbed hIso
  ⟨hIso, hT.1 sideGuard (fun _ hs _ h => h.trans hs),
   hT.2 sideGuard true ⟨sideGuard, fun _ hs => ⟨hs, fun _ h => h.trans hs⟩, rfl⟩⟩

/-! ## 6. Constructive Atom Separation Witnesses (`量`, `动/施`, `称`, `愿`) -/

/-- Three-level carrier for scale witnesses. -/
inductive Lv3 where
  | z
  | o
  | t

/-- Total order `z ≤ o ≤ t` (`不逾`) as an explicit Boolean table (zero `propext`). -/
def lv3LeB : Lv3 → Lv3 → Bool
  | .z, .z => true
  | .z, .o => true
  | .z, .t => true
  | .o, .z => false
  | .o, .o => true
  | .o, .t => true
  | .t, .z => false
  | .t, .o => false
  | .t, .t => true

/-- Order on `Lv3` (`不逾`). -/
def lv3Le (a b : Lv3) : Prop :=
  lv3LeB a b = true

/-- Saturating sum (`益`) on `Lv3`. -/
def lv3SatAdd : Lv3 → Lv3 → Lv3
  | .z, .z => .z
  | .z, .o => .o
  | .z, .t => .t
  | .o, .z => .o
  | .o, .o => .t
  | .o, .t => .t
  | .t, .z => .t
  | .t, .o => .t
  | .t, .t => .t

/-- Join (`max`) on `Lv3`. -/
def lv3Max : Lv3 → Lv3 → Lv3
  | .z, .z => .z
  | .z, .o => .o
  | .z, .t => .t
  | .o, .z => .o
  | .o, .o => .o
  | .o, .t => .t
  | .t, .z => .t
  | .t, .o => .t
  | .t, .t => .t

/-- `Lv3` as an `OrderedScale` (`量`) with saturating sum. -/
def lv3SatScale : OrderedScale Lv3 where
  zero := .z
  add := lv3SatAdd
  le := lv3Le
  leRefl a := by cases a <;> rfl
  leTrans := by
    intro a b c h1 h2
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2
  zeroAdd a := by cases a <;> rfl
  addZero a := by cases a <;> rfl
  addLeAdd := by
    intro a b c d h1 h2
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

/-- `Lv3` as an `OrderedScale` with join: same `零` and `不逾`, different `益`. -/
def lv3MaxScale : OrderedScale Lv3 where
  zero := .z
  add := lv3Max
  le := lv3Le
  leRefl a := by cases a <;> rfl
  leTrans := by
    intro a b c h1 h2
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2
  zeroAdd a := by cases a <;> rfl
  addZero a := by cases a <;> rfl
  addLeAdd := by
    intro a b c d h1 h2
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

/-- **`量` is not definable from `不逾` (`0`-ax):** two `OrderedScale`s share `零` and `不逾` yet
give opposite verdicts on the unsupplied balance `储' + 耗 ≤ 储` with positive draw `o`. -/
theorem scaleAddNotDeterminedByOrderWitness :
    lv3SatScale.le = lv3MaxScale.le ∧ lv3SatScale.zero = lv3MaxScale.zero ∧
    ¬ lv3MaxScale.le Lv3.o lv3MaxScale.zero ∧
    lv3MaxScale.le (lv3MaxScale.add Lv3.o Lv3.o) Lv3.o ∧
    ¬ lv3SatScale.le (lv3SatScale.add Lv3.o Lv3.o) Lv3.o :=
  ⟨rfl, rfl, fun h => Bool.noConfusion (h : false = true), rfl,
   fun h => Bool.noConfusion (h : false = true)⟩

/-- Structural update on `(z, x, y)`: `x` by `mX` from `z`, then `y` by `mY` from `z` and new `x`. -/
def mechStep (mX : Bool → Bool) (mY : Bool → Bool → Bool) (s : Bool × Bool × Bool) :
    Bool × Bool × Bool :=
  (s.1, mX s.1, mY s.1 (mX s.1))

/-- `Y` mechanism reading the confounder `z`. -/
def yFromZ (zv _ : Bool) : Bool :=
  zv

/-- `Y` mechanism reading `x`. -/
def yFromX (_ xv : Bool) : Bool :=
  xv

/-- **`动` does not determine `施` (`0`-ax):** two mechanism tables agree on every passive step,
yet surgical `do(x ← true)` diverges. -/
theorem passiveDynamicsNotDetermineIntervention :
    (∀ s, mechStep id yFromZ s = mechStep id yFromX s) ∧
    ∃ s, mechStep (fun _ => true) yFromZ s ≠ mechStep (fun _ => true) yFromX s :=
  ⟨fun _ => rfl,
   ⟨(false, false, false), fun h =>
     Bool.noConfusion (congrArg (fun p => p.2.2) h : false = true)⟩⟩

/-- No Boolean equals its own negation. -/
theorem boolNeNot (b : Bool) : b ≠ !b := by
  intro h
  cases b <;> exact Bool.noConfusion h

/-- **`称` needs strict strata (`0`-ax):** same-stratum quoting fails `QuoteSeam.wellStratified`
(`quoteSeamWellStratifiedIrrefl`); no Boolean reader family says its diagonal; one stratum up, an
extended family says it. -/
theorem quoteStratumSeparationWitness :
    (∀ n, ¬ QuoteSeam.wellStratified { quoteDepth := n, maxQuoteDepth := n, quotedSpan := none }) ∧
    (∀ ψ : Bool → Bool → Bool, ¬ ∃ c, ∀ a, ψ c a = !ψ a a) ∧
    (∀ ψ : Bool → Bool → Bool, ∃ ψUp : Option Bool → Bool → Bool,
      ∃ c, ∀ a, ψUp c a = !ψ a a) ∧
    QuoteSeam.wellStratified { quoteDepth := 0, maxQuoteDepth := 1, quotedSpan := none } :=
  ⟨fun n => quoteSeamWellStratifiedIrrefl n none,
   fun ψ ⟨c, hc⟩ => boolNeNot (ψ c c) (hc c),
   fun ψ => ⟨fun o a => Option.casesOn o (!ψ a a) (fun c => ψ c a), none, fun _ => rfl⟩,
   Nat.lt_succ_self 0⟩

/-- **`愿` lives on a fiber dynamics cannot read (`独 ⊭`, `0`-ax):** a dynamics-only predicate is
`ParamIndep`, the value target creates a `FiberSplit` along `Prod.fst`, the law entails no value
target, and no dynamics-only certificate is both sound and complete (`agreeRefutesClosedCert`). -/
theorem valueFiberSplitWitness :
    ParamIndep (fun (_ : Unit) (_ : Bool) => True) ∧
    FiberSplit (Prod.fst : Unit × Bool → Unit) (fun p => p.2 = true) ∧
    ¬ (∀ (_ : Unit) (v : Bool), True → v = true) ∧
    ¬ ∃ LawD : Unit → Prop,
      (∀ p : Unit × Bool, LawD p.1 → p.2 = true) ∧
      (∀ p : Unit × Bool, p.2 = true → LawD p.1) :=
  ⟨fun _ _ _ h => h,
   ⟨((), true), ((), false), rfl, rfl, fun h => Bool.noConfusion h⟩,
   fun h => Bool.noConfusion (h () false trivial),
   fun ⟨LawD, hS, hC⟩ =>
     (agreeRefutesClosedCert (Agree := fun p q : Unit × Bool => p.1 = q.1)
       (PropU := fun p => p.2 = true) (u₁ := ((), true)) (u₂ := ((), false))
       rfl rfl (fun h => Bool.noConfusion h)
       (fun p => LawD p.1) (fun _ hx _ hEq => Eq.subst (motive := LawD) hEq hx)).2.2
       ⟨hC, hS⟩⟩

end Dao.Core.Structure.GroupFactorization
