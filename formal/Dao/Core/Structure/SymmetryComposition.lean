import Dao.Core.Meta
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Structure.HorizonAtlas

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Symmetry Composition, Coset Geometry & Loop Holonomy

**Main theorem.** `relativeOffsetsEqIffDiagShift`: two length-`(n + 1)` group vectors have the same
relative offsets if and only if one is a diagonal left shift of the other.
**Main theorem.** `nontrivialGroupHolonomyRefutesGlobalGauge`: a walk loop whose composite holonomy
differs from the identity rules out any `GlobalGauge`.

Collects general results on multi-site symmetry blindness, relative-offset cosets
`G^N / Δ(G) ≅ G^{N-1}`, loop holonomy over `HorizonAtlas`, and two repairs of local blindness.
Blindness
and holonomy do not use the coset theorems (no other module does). `Init`-only, domain-free.

1. **Group Laws & `ℤ₂` (`boolXorGroup`):**
   Reuses `GroupFactorization.boolXorGroup` (`mul := boolXor`, `one := false`, `inv := id`) and
   proves `GroupStruct.mulRightCancel`, `GroupStruct.invMulRev`, `GroupStruct.invMulCancelLeft`,
   `GroupStruct.mulInvCancelLeft`, and `GroupStruct.leftMulMovesOfNeOne`
   (`g ≠ grp.one → Moves Eq (fun x => grp.mul g x)`).
2. **Fixed-Length Vectors (`SymVec`) & Tuple Adapters:**
   Inductive length-indexed vector `SymVec (A : Type u) : Nat → Type u` with `map`, `zipWith`,
   `head`, `tail`, `replicate`, structural equality lemmas without `funext`, and 2-site
   (`X × X`) / 3-site (`X × X × X`) convenience adapters.
3. **Local Blindness, and Relative-Offset Cosets Proved Separately (`G^{n+1} / Δ(G) ≅ G^n`):**
   `LocalObsInv`, `singleSystemLocalBlindToG`, `relativeOffsets`,
   `diagActionPreservesRelativeOffsets`, `relativeOffsetsEqIffDiagShift` (exact coset
   characterization with zero `Quot`/`funext`), `relativeOffsetsSurjective`, constructive `2^n`
   enumeration `allBoolVecs` with length, completeness, and pairwise distinctness (`List.Nodup`),
   `productLocalBlindToRelativeSymmetry`, `productLocalAgreeRefutesClosedCert`,
   `pairLocalBlindToRelativeSymmetry`, `pairAgreeRefutesClosedCert`, and 3-site convenience lemmas.
4. **Loop-Holonomy Obstruction ↔ `HorizonAtlas`:**
   `GroupHolonomyNet`, `GlobalGauge`, `NetWalk`, `NetWalk.holonomy`,
   `GroupHolonomyNet.toHorizonAtlas`, `globalGaugeIffGlobalSection`,
   `nontrivialGroupHolonomyRefutesGlobalGauge` (via `HorizonAtlas.twistHolonomyRefutesGlobalSection`),
   and `mobiusAtlasAsBoolXorHolonomyNet` (exact 3-cycle specialization linking `mobiusAtlas` to
   transitions `(false, false, true)`).
5. **Two Repairs of Local Blindness (`localBlindnessTwoRepairs`; other repairs are not excluded):**
   Given `LocalObsInv`, two configurations in the same local orbit splitting `P`, and a readout
   `relReadout` that already determines `P`:
   (a) no product-local `obs`-closed certificate is complete and sound on `SymVec X (n + 1)`;
   (b) Exit A (Quotiented Composition) admits a trivial exact certificate on the diagonal sector;
   (c) Exit B (Shared Reference Coupling) breaks product-local invariance and restores exact
   separation via `Observation.wideningRefinesSeparates`.

**Scope & compiler caveat:**
All theorems hold for arbitrary explicit `GroupStruct` and `CarrierGroupSys` data inside this
formal model; this module makes no empirical claim about physical or deployed systems.
Because Lean 4.30 generates default `Nat`-valued `SizeOf` instances (`genSizeOf`/`genSizeOfSpec`)
for data inductives (`SymVec`, `GroupHolonomyNet`, `NetWalk`), those compiler-synthesized
definitions lie outside the hand-written `Init`-only fragment (the hand-written definitions and
theorems use no `funext`, `Quot`, `Classical`, or `.injEq`).
-/

namespace Dao.Core.Structure.SymmetryComposition

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.GroupFactorization
open Dao.Core.Structure.HorizonAtlas

universe u v w z

/-! ## 1. Concrete `ℤ₂` Reuse & Group Cancellation Lemmas -/

/-- Concrete `ℤ₂` group on `Bool` (`mul := boolXor`, `one := false`, `inv := id`), reusing
`Dao.Core.Structure.GroupFactorization.boolXorGroup`. -/
abbrev boolXorGroup : GroupStruct Bool := GroupFactorization.boolXorGroup

/-- Exact pointwise agreement between `GroupFactorization.boolXor` and standard `Bool.xor`. -/
theorem boolXorEqXor (a b : Bool) : boolXor a b = Bool.xor a b := by
  cases a <;> cases b <;> rfl

/-- Right cancellation in any `GroupStruct`. -/
theorem GroupStruct.mulRightCancel {G : Type u} (grp : GroupStruct G) {a b c : G}
    (h : grp.mul a c = grp.mul b c) : a = b :=
  calc a = grp.mul a grp.one := (grp.mulOne a).symm
    _ = grp.mul a (grp.mul c (grp.inv c)) := congrArg (grp.mul a) (grp.mulInv c).symm
    _ = grp.mul (grp.mul a c) (grp.inv c) := (grp.mulAssoc a c (grp.inv c)).symm
    _ = grp.mul (grp.mul b c) (grp.inv c) := congrArg (fun k => grp.mul k (grp.inv c)) h
    _ = grp.mul b (grp.mul c (grp.inv c)) := grp.mulAssoc b c (grp.inv c)
    _ = grp.mul b grp.one := congrArg (grp.mul b) (grp.mulInv c)
    _ = b := grp.mulOne b

/-- Left inverse cancellation: `a⁻¹ * (a * b) = b`. -/
theorem GroupStruct.invMulCancelLeft {G : Type u} (grp : GroupStruct G) (a b : G) :
    grp.mul (grp.inv a) (grp.mul a b) = b :=
  calc grp.mul (grp.inv a) (grp.mul a b)
      = grp.mul (grp.mul (grp.inv a) a) b := (grp.mulAssoc (grp.inv a) a b).symm
    _ = grp.mul grp.one b := congrArg (fun k => grp.mul k b) (grp.invMul a)
    _ = b := grp.oneMul b

/-- Left cancellation against right inverse: `a * (a⁻¹ * b) = b`. -/
theorem GroupStruct.mulInvCancelLeft {G : Type u} (grp : GroupStruct G) (a b : G) :
    grp.mul a (grp.mul (grp.inv a) b) = b :=
  calc grp.mul a (grp.mul (grp.inv a) b)
      = grp.mul (grp.mul a (grp.inv a)) b := (grp.mulAssoc a (grp.inv a) b).symm
    _ = grp.mul grp.one b := congrArg (fun k => grp.mul k b) (grp.mulInv a)
    _ = b := grp.oneMul b

/-- Anti-homomorphism of group inversion: `(a * b)⁻¹ = b⁻¹ * a⁻¹`. -/
theorem GroupStruct.invMulRev {G : Type u} (grp : GroupStruct G) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) :=
  (grp.invEqOfMulEqOne
    (calc grp.mul (grp.mul a b) (grp.mul (grp.inv b) (grp.inv a))
        = grp.mul a (grp.mul b (grp.mul (grp.inv b) (grp.inv a))) :=
          grp.mulAssoc a b (grp.mul (grp.inv b) (grp.inv a))
      _ = grp.mul a (grp.inv a) := congrArg (grp.mul a) (GroupStruct.mulInvCancelLeft grp b (grp.inv a))
      _ = grp.one := grp.mulInv a)).symm

/-- Left multiplication by any non-identity group element has no fixed point (`Openness.Moves`). -/
theorem GroupStruct.leftMulMovesOfNeOne {G : Type u} (grp : GroupStruct G) {g : G}
    (hg : g ≠ grp.one) : Moves Eq (fun x => grp.mul g x) := by
  intro x hEq
  have h1 : grp.mul grp.one x = grp.mul g x := (grp.oneMul x).trans hEq
  exact hg (GroupStruct.mulRightCancel grp h1).symm

/-! ## 2. Fixed-Length Vector (`SymVec`) & Tuple Convenience APIs -/

/-- Fixed-length inductive vector of length `n` over `A`. -/
inductive SymVec (A : Type u) : Nat → Type u where
  | nil : SymVec A 0
  | cons {n : Nat} : A → SymVec A n → SymVec A (n + 1)

namespace SymVec

/-- First element of a non-empty `SymVec` (strictly `#[]`, computable via `SymVec.casesOn`). -/
def head {A : Type u} {n : Nat} (v : SymVec A (n + 1)) : A :=
  SymVec.casesOn (motive := fun m _ => match m with | 0 => PUnit.{u + 1} | _ + 1 => A)
    v PUnit.unit (fun a _ => a)

/-- Tail of a non-empty `SymVec` (strictly `#[]`, computable via `SymVec.casesOn`). -/
def tail {A : Type u} {n : Nat} (v : SymVec A (n + 1)) : SymVec A n :=
  SymVec.casesOn (motive := fun m _ => match m with | 0 => PUnit.{u + 1} | k + 1 => SymVec A k)
    v PUnit.unit (fun _ as => as)

/-- Elementwise map on `SymVec` (strictly `#[]`, computable via length recursion). -/
def map {A : Type u} {B : Type v} (f : A → B) : {n : Nat} → SymVec A n → SymVec B n
  | 0, _ => .nil
  | _ + 1, v => .cons (f v.head) (map f v.tail)

/-- Elementwise binary combination on two `SymVec`s of equal length (strictly `#[]`). -/
def zipWith {A : Type u} {B : Type v} {C : Type w} (f : A → B → C) :
    {n : Nat} → SymVec A n → SymVec B n → SymVec C n
  | 0, _, _ => .nil
  | _ + 1, as, bs => .cons (f as.head bs.head) (zipWith f as.tail bs.tail)

/-- Constant `SymVec` repeating `a` `n` times. -/
def replicate {A : Type u} (a : A) : (n : Nat) → SymVec A n
  | 0 => .nil
  | n + 1 => .cons a (replicate a n)

/-- Every length-0 `SymVec` equals `SymVec.nil`. -/
theorem nilUnique {A : Type u} (v : SymVec A 0) : v = .nil :=
  SymVec.casesOn
    (motive := fun m w => match m, w with | 0, w => w = .nil | _ + 1, _ => PUnit)
    v rfl (fun _ _ => PUnit.unit)

/-- Reconstruction from `head` and `tail`. -/
theorem consHeadTail {A : Type u} {n : Nat} (v : SymVec A (n + 1)) :
    .cons v.head v.tail = v :=
  SymVec.casesOn
    (motive := fun m w =>
      match m, w with
      | 0, _ => PUnit
      | _ + 1, w => .cons w.head w.tail = w)
    v PUnit.unit (fun _ _ => rfl)

/-- Injectivity of `SymVec.cons` without compiler `.injEq`. -/
theorem consInj {A : Type u} {n : Nat} {a b : A} {as bs : SymVec A n}
    (h : SymVec.cons a as = SymVec.cons b bs) : a = b ∧ as = bs :=
  ⟨congrArg SymVec.head h, congrArg SymVec.tail h⟩

/-- Structural extensionality for non-empty `SymVec`s from `head` and `tail`. -/
theorem eqOfHeadTail {A : Type u} {n : Nat} {v₁ v₂ : SymVec A (n + 1)}
    (hHead : v₁.head = v₂.head) (hTail : v₁.tail = v₂.tail) : v₁ = v₂ :=
  (consHeadTail v₁).symm.trans
    ((congrArg (fun x => SymVec.cons x v₁.tail) hHead).trans
      ((congrArg (SymVec.cons v₂.head) hTail).trans (consHeadTail v₂)))

/-- `map id` is the identity on `SymVec` (no `funext`). -/
theorem mapId {A : Type u} : {n : Nat} → (v : SymVec A n) → map (fun x => x) v = v
  | 0, v => (nilUnique v).symm
  | _ + 1, v => (congrArg (SymVec.cons v.head) (mapId v.tail)).trans (consHeadTail v)

/-- Fusion law for `SymVec.map` (no `funext`). -/
theorem mapComp {A : Type u} {B : Type v} {C : Type w} (g : B → C) (f : A → B) :
    {n : Nat} → (v : SymVec A n) → map g (map f v) = map (fun x => g (f x)) v
  | 0, _ => rfl
  | _ + 1, v => congrArg (SymVec.cons (g (f v.head))) (mapComp g f v.tail)

/-- Pointwise congruence for `SymVec.map` (no `funext`). -/
theorem mapCongr {A : Type u} {B : Type v} {f g : A → B} (h : ∀ x, f x = g x) :
    {n : Nat} → (v : SymVec A n) → map f v = map g v
  | 0, _ => rfl
  | _ + 1, v =>
    (congrArg (fun x => SymVec.cons x (map f v.tail)) (h v.head)).trans
      (congrArg (SymVec.cons (g v.head)) (mapCongr h v.tail))

/-- Mapping over `zipWith` fuses into the combining function (no `funext`). -/
theorem mapZipWith {A : Type u} {B : Type v} {C : Type w} {D : Type z}
    (h : C → D) (f : A → B → C) :
    {n : Nat} → (as : SymVec A n) → (bs : SymVec B n) →
      map h (zipWith f as bs) = zipWith (fun a b => h (f a b)) as bs
  | 0, _, _ => rfl
  | _ + 1, as, bs =>
    congrArg (SymVec.cons (h (f as.head bs.head))) (mapZipWith h f as.tail bs.tail)

/-- `zipWith` respects pointwise equivalence of combining functions (no `funext`). -/
theorem zipWithCongr {A : Type u} {B : Type v} {C : Type w}
    {f g : A → B → C} (h : ∀ a b, f a b = g a b) :
    {n : Nat} → (as : SymVec A n) → (bs : SymVec B n) → zipWith f as bs = zipWith g as bs
  | 0, _, _ => rfl
  | _ + 1, as, bs =>
    (congrArg (fun x => SymVec.cons x (zipWith f as.tail bs.tail)) (h as.head bs.head)).trans
      (congrArg (SymVec.cons (g as.head bs.head)) (zipWithCongr h as.tail bs.tail))

/-- `zipWith` with a constant left-ignoring function reduces to `map` on the right vector. -/
theorem zipWithRight {A : Type u} {B : Type v} {C : Type w} (f : B → C) :
    {n : Nat} → (as : SymVec A n) → (bs : SymVec B n) →
      zipWith (fun _ b => f b) as bs = map f bs
  | 0, _, _ => rfl
  | _ + 1, as, bs =>
    congrArg (SymVec.cons (f bs.head)) (zipWithRight f as.tail bs.tail)

/-- Convert a pair `A × A` into a length-2 `SymVec`. -/
def ofPair {A : Type u} (p : A × A) : SymVec A 2 :=
  .cons p.1 (.cons p.2 .nil)

/-- Convert a length-2 `SymVec` into a pair `A × A`. -/
def toPair {A : Type u} (v : SymVec A 2) : A × A :=
  (v.head, v.tail.head)

theorem toPairOfPair {A : Type u} (p : A × A) : toPair (ofPair p) = p := rfl

theorem ofPairToPair {A : Type u} (v : SymVec A 2) : ofPair (toPair v) = v :=
  eqOfHeadTail rfl (eqOfHeadTail rfl (nilUnique v.tail.tail).symm)

/-- Convert a triple `A × A × A` into a length-3 `SymVec`. -/
def ofTriple {A : Type u} (t : A × A × A) : SymVec A 3 :=
  .cons t.1 (.cons t.2.1 (.cons t.2.2 .nil))

/-- Convert a length-3 `SymVec` into a triple `A × A × A`. -/
def toTriple {A : Type u} (v : SymVec A 3) : A × A × A :=
  (v.head, v.tail.head, v.tail.tail.head)

theorem toTripleOfTriple {A : Type u} (t : A × A × A) : toTriple (ofTriple t) = t := rfl

theorem ofTripleToTriple {A : Type u} (v : SymVec A 3) : ofTriple (toTriple v) = v :=
  eqOfHeadTail rfl (eqOfHeadTail rfl (eqOfHeadTail rfl (nilUnique v.tail.tail.tail).symm))

end SymVec

/-! ## 3. Local Blindness, and Relative-Offset Cosets Proved Separately (`G^{n+1} / Δ(G) ≅ G^n`) -/

/-- Local observation invariance under a carrier–group action `sys`. -/
def LocalObsInv {G : Type u} {X : Type v} {Obs : Type w}
    (sys : CarrierGroupSys G X) (obs : X → Obs) : Prop :=
  ∀ g x, obs (sys.act g x) = obs x

/-- Single-system local blindness: `obs` cannot separate `x` from `sys.act g x`, so via
`Observation.agreeRefutesClosedCert` no `obs`-closed certificate can be both complete and sound
for any predicate separating them. -/
theorem singleSystemLocalBlindToG {G : Type u} {X : Type v} {Obs : Type w}
    (sys : CarrierGroupSys G X) (obs : X → Obs) (hInv : LocalObsInv sys obs)
    (g : G) (x : X) :
    obs (sys.act g x) = obs x ∧
    (∀ (P : X → Prop), P x → ¬ P (sys.act g x) →
      ∀ (cert : X → Prop), Closed (fun a b => obs a = obs b) cert →
        ((∀ u, cert u → P u) → ¬ cert x) ∧
        ((∀ u, P u → cert u) → cert (sys.act g x)) ∧
        ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u))) :=
  ⟨hInv g x, fun _ hYes hNo cert hClosed =>
    agreeRefutesClosedCert (Agree := fun a b => obs a = obs b)
      (u₁ := x) (u₂ := sys.act g x) (hInv g x).symm hYes hNo cert hClosed⟩

/-- Componentwise action of `SymVec G n` on `SymVec X n`. -/
def actVec {G : Type u} {X : Type v} {n : Nat}
    (sys : CarrierGroupSys G X) (gs : SymVec G n) (xs : SymVec X n) : SymVec X n :=
  SymVec.zipWith sys.act gs xs

/-- Product-local observation reading each site independently. -/
def prodObsVec {X : Type u} {Obs : Type v} {n : Nat}
    (obs : X → Obs) (xs : SymVec X n) : SymVec Obs n :=
  SymVec.map obs xs

/-- Diagonal left-shift `Δ(G)` on `SymVec G n`. -/
def diagShift {G : Type u} {n : Nat}
    (grp : GroupStruct G) (h : G) (gs : SymVec G n) : SymVec G n :=
  SymVec.map (grp.mul h) gs

/-- The identity tuple acts trivially under `actVec`. -/
theorem actVecOne {G : Type u} {X : Type v} (sys : CarrierGroupSys G X) :
    {n : Nat} → (xs : SymVec X n) → actVec sys (SymVec.replicate sys.grp.one n) xs = xs
  | 0, xs => (SymVec.nilUnique xs).symm
  | _ + 1, xs =>
    SymVec.eqOfHeadTail (sys.actOne xs.head) (actVecOne sys xs.tail)

/-- Componentwise group action satisfies `(g₁ * g₂) · xs = g₁ · (g₂ · xs)`. -/
theorem actVecMul {G : Type u} {X : Type v} (sys : CarrierGroupSys G X) :
    {n : Nat} → (g₁ g₂ : SymVec G n) → (xs : SymVec X n) →
      actVec sys (SymVec.zipWith sys.grp.mul g₁ g₂) xs = actVec sys g₁ (actVec sys g₂ xs)
  | 0, _, _, _ => rfl
  | _ + 1, g₁, g₂, xs =>
    SymVec.eqOfHeadTail (sys.actMul g₁.head g₂.head xs.head) (actVecMul sys g₁.tail g₂.tail xs.tail)

/-- Relative offsets `(g₀⁻¹ * g₁, ..., g₀⁻¹ * gₙ)` parameterizing the coset space `G^{n+1} / Δ(G)`. -/
def relativeOffsets {G : Type u} {n : Nat} (grp : GroupStruct G)
    (gs : SymVec G (n + 1)) : SymVec G n :=
  SymVec.map (grp.mul (grp.inv gs.head)) gs.tail

/-- Diagonal left action `Δ(G)` leaves `relativeOffsets` identically unchanged. -/
theorem diagActionPreservesRelativeOffsets {G : Type u} {n : Nat}
    (grp : GroupStruct G) (h : G) (gs : SymVec G (n + 1)) :
    relativeOffsets grp (SymVec.map (grp.mul h) gs) = relativeOffsets grp gs := by
  refine (SymVec.mapComp _ _ gs.tail).trans (SymVec.mapCongr (fun x => ?_) gs.tail)
  calc grp.mul (grp.inv (grp.mul h gs.head)) (grp.mul h x)
      = grp.mul (grp.mul (grp.inv gs.head) (grp.inv h)) (grp.mul h x) :=
        congrArg (fun k => grp.mul k (grp.mul h x)) (GroupStruct.invMulRev grp h gs.head)
    _ = grp.mul (grp.inv gs.head) (grp.mul (grp.inv h) (grp.mul h x)) :=
        grp.mulAssoc (grp.inv gs.head) (grp.inv h) (grp.mul h x)
    _ = grp.mul (grp.inv gs.head) x :=
        congrArg (grp.mul (grp.inv gs.head)) (GroupStruct.invMulCancelLeft grp h x)

private theorem tailEqOfRelEq {G : Type u} (grp : GroupStruct G) (a b : G) :
    {n : Nat} → (t₁ t₂ : SymVec G n) →
      SymVec.map (grp.mul (grp.inv a)) t₁ = SymVec.map (grp.mul (grp.inv b)) t₂ →
      t₂ = SymVec.map (grp.mul (grp.mul b (grp.inv a))) t₁
  | 0, _, t₂, _ => SymVec.nilUnique t₂
  | _ + 1, t₁, t₂, hEq =>
    have hHead : grp.mul (grp.inv a) t₁.head = grp.mul (grp.inv b) t₂.head :=
      congrArg SymVec.head hEq
    have hTail : SymVec.map (grp.mul (grp.inv a)) t₁.tail = SymVec.map (grp.mul (grp.inv b)) t₂.tail :=
      congrArg SymVec.tail hEq
    have hY : t₂.head = grp.mul (grp.mul b (grp.inv a)) t₁.head :=
      calc t₂.head = grp.mul b (grp.mul (grp.inv b) t₂.head) :=
            (GroupStruct.mulInvCancelLeft grp b t₂.head).symm
        _ = grp.mul b (grp.mul (grp.inv a) t₁.head) := congrArg (grp.mul b) hHead.symm
        _ = grp.mul (grp.mul b (grp.inv a)) t₁.head := (grp.mulAssoc b (grp.inv a) t₁.head).symm
    SymVec.eqOfHeadTail hY (tailEqOfRelEq grp a b t₁.tail t₂.tail hTail)

/-- **Exact Coset Characterization (`G^{n+1} / Δ(G) ≅ G^n`, `#[]`, zero `Quot`/`funext`):**
two tuples have identical `relativeOffsets` iff one is a diagonal left-shift `Δ(G)` of the other. -/
theorem relativeOffsetsEqIffDiagShift {G : Type u} {n : Nat}
    (grp : GroupStruct G) (g₁ g₂ : SymVec G (n + 1)) :
    relativeOffsets grp g₁ = relativeOffsets grp g₂ ↔
      ∃ h : G, g₂ = SymVec.map (grp.mul h) g₁ := by
  constructor
  · intro hRel
    refine ⟨grp.mul g₂.head (grp.inv g₁.head), ?_⟩
    have hHead : g₂.head = grp.mul (grp.mul g₂.head (grp.inv g₁.head)) g₁.head :=
      calc g₂.head = grp.mul g₂.head grp.one := (grp.mulOne g₂.head).symm
        _ = grp.mul g₂.head (grp.mul (grp.inv g₁.head) g₁.head) :=
          congrArg (grp.mul g₂.head) (grp.invMul g₁.head).symm
        _ = grp.mul (grp.mul g₂.head (grp.inv g₁.head)) g₁.head :=
          (grp.mulAssoc g₂.head (grp.inv g₁.head) g₁.head).symm
    exact SymVec.eqOfHeadTail hHead (tailEqOfRelEq grp g₁.head g₂.head g₁.tail g₂.tail hRel)
  · intro ⟨h, hShift⟩
    exact hShift ▸ (diagActionPreservesRelativeOffsets grp h g₁).symm

/-- Every relative-offset tuple `rel : SymVec G n` is realized by `SymVec.cons grp.one rel`. -/
theorem relativeOffsetsSurjective {G : Type u} {n : Nat}
    (grp : GroupStruct G) (rel : SymVec G n) :
    relativeOffsets grp (SymVec.cons grp.one rel) = rel := by
  show SymVec.map (grp.mul (grp.inv grp.one)) rel = rel
  calc SymVec.map (grp.mul (grp.inv grp.one)) rel
      = SymVec.map (fun x => x) rel :=
        SymVec.mapCongr (fun x => (congrArg (fun k => grp.mul k x) grp.invOne).trans (grp.oneMul x)) rel
    _ = rel := SymVec.mapId rel

private theorem listLengthMap {A : Type u} {B : Type v} (f : A → B) :
    ∀ xs : List A, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (listLengthMap f rest)

private theorem listLengthAppend {A : Type u} :
    ∀ xs ys : List A, (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: rest, ys => (congrArg Nat.succ (listLengthAppend rest ys)).trans (Nat.succ_add rest.length ys.length).symm

private theorem listMemMapOfMem {A : Type u} {B : Type v} (f : A → B) {a : A} :
    ∀ {xs : List A}, a ∈ xs → f a ∈ xs.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (listMemMapOfMem f h)

private theorem listMemMapInv {A : Type u} {B : Type v} (f : A → B) {b : B} :
    ∀ {xs : List A}, b ∈ xs.map f → ∃ a, a ∈ xs ∧ f a = b
  | _ :: _, .head _ => ⟨_, .head _, rfl⟩
  | _ :: _, .tail _ h =>
    match listMemMapInv f h with
    | ⟨a, ha, hfa⟩ => ⟨a, .tail _ ha, hfa⟩

private theorem listMemAppendInv {A : Type u} {a : A} :
    ∀ {xs ys : List A}, a ∈ xs ++ ys → a ∈ xs ∨ a ∈ ys
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | _ :: _, _, .tail _ h =>
    match listMemAppendInv h with
    | Or.inl hL => Or.inl (.tail _ hL)
    | Or.inr hR => Or.inr hR

/-- Constructive enumeration of all `2^n` length-`n` Boolean vectors. -/
def allBoolVecs : (n : Nat) → List (SymVec Bool n)
  | 0 => [.nil]
  | n + 1 => (allBoolVecs n).map (SymVec.cons false) ++ (allBoolVecs n).map (SymVec.cons true)

/-- `allBoolVecs n` has exact length `2 ^ n`. -/
theorem allBoolVecsLength : ∀ n : Nat, (allBoolVecs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 =>
    (listLengthAppend ((allBoolVecs n).map (SymVec.cons false)) ((allBoolVecs n).map (SymVec.cons true))).trans
      ((congrArg (fun k => k + ((allBoolVecs n).map (SymVec.cons true)).length)
          (listLengthMap (SymVec.cons false) (allBoolVecs n))).trans
        ((congrArg (fun k => (allBoolVecs n).length + k)
            (listLengthMap (SymVec.cons true) (allBoolVecs n))).trans
          ((congrArg (fun k => k + k) (allBoolVecsLength n)).trans
            ((Nat.mul_two (2 ^ n)).symm.trans (Nat.pow_succ 2 n).symm))))

/-- Every `v : SymVec Bool n` appears in `allBoolVecs n`. -/
theorem allBoolVecsComplete : ∀ {n : Nat} (v : SymVec Bool n), v ∈ allBoolVecs n
  | 0, v => (SymVec.nilUnique v).symm ▸ List.Mem.head []
  | _ + 1, v =>
    have hStep : SymVec.cons v.head v.tail ∈ allBoolVecs (_ + 1) :=
      match v.head with
      | false =>
        List.mem_append_left _ (listMemMapOfMem (SymVec.cons false) (allBoolVecsComplete v.tail))
      | true =>
        List.mem_append_right _ (listMemMapOfMem (SymVec.cons true) (allBoolVecsComplete v.tail))
    Eq.subst (motive := fun w => w ∈ allBoolVecs (_ + 1)) (SymVec.consHeadTail v) hStep

private theorem listPairwiseMapOfInj {A : Type u} {B : Type v} (f : A → B)
    (hInj : ∀ {a₁ a₂ : A}, f a₁ = f a₂ → a₁ = a₂) {xs : List A}
    (hNodup : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases hNodup with
    | cons hNotIn hRest =>
      refine List.Pairwise.cons ?_ (ih hRest)
      intro b hb hEq
      have ⟨a', ha', hfa'⟩ := listMemMapInv f hb
      exact hNotIn a' ha' (hInj (hEq.trans hfa'.symm))

private theorem listPairwiseAppend {A : Type u} {xs ys : List A}
    (hX : xs.Nodup) (hY : ys.Nodup)
    (hDisj : ∀ a, a ∈ xs → ∀ b, b ∈ ys → a ≠ b) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hY
  | cons x rest ih =>
    cases hX with
    | cons hNotIn hRest =>
      refine List.Pairwise.cons ?_ (ih hRest (fun a ha b hb => hDisj a (List.Mem.tail x ha) b hb))
      intro b hb
      cases listMemAppendInv hb with
      | inl hInRest => exact hNotIn b hInRest
      | inr hInY => exact hDisj x (List.Mem.head rest) b hInY

/-- All entries of `allBoolVecs n` are pairwise distinct (`List.Nodup`). -/
theorem allBoolVecsNodup : ∀ n : Nat, (allBoolVecs n).Nodup
  | 0 => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | n + 1 =>
    have hPrev := allBoolVecsNodup n
    have hFalse : ((allBoolVecs n).map (SymVec.cons false)).Nodup :=
      listPairwiseMapOfInj (SymVec.cons false) (fun h => (SymVec.consInj h).2) hPrev
    have hTrue : ((allBoolVecs n).map (SymVec.cons true)).Nodup :=
      listPairwiseMapOfInj (SymVec.cons true) (fun h => (SymVec.consInj h).2) hPrev
    listPairwiseAppend hFalse hTrue (fun _ ha _ hb hEq =>
      have ⟨_, _, hfa⟩ := listMemMapInv (SymVec.cons false) ha
      have ⟨_, _, htb⟩ := listMemMapInv (SymVec.cons true) hb
      Bool.noConfusion (SymVec.consInj (hfa.trans (hEq.trans htb.symm))).1)

/-- Explicit `2^n = 2^{N-1}` count of distinct relative-offset sectors for `boolXorGroup`. -/
theorem boolXorRelativeOffsetsCount (n : Nat) :
    (allBoolVecs n).length = 2 ^ n ∧
    (allBoolVecs n).Nodup ∧
    (∀ rel : SymVec Bool n,
      rel ∈ allBoolVecs n ∧ relativeOffsets boolXorGroup (SymVec.cons false rel) = rel) :=
  ⟨allBoolVecsLength n, allBoolVecsNodup n,
   fun rel => ⟨allBoolVecsComplete rel, relativeOffsetsSurjective boolXorGroup rel⟩⟩

/-- Every local action `actVec sys g` leaves `prodObsVec obs` identically unchanged. -/
theorem prodObsVecActInv {G : Type u} {X : Type v} {Obs : Type w} {n : Nat}
    (sys : CarrierGroupSys G X) (obs : X → Obs) (hInv : LocalObsInv sys obs)
    (g : SymVec G n) (xs : SymVec X n) :
    prodObsVec obs (actVec sys g xs) = prodObsVec obs xs :=
  calc SymVec.map obs (SymVec.zipWith sys.act g xs)
      = SymVec.zipWith (fun a x => obs (sys.act a x)) g xs := SymVec.mapZipWith obs sys.act g xs
    _ = SymVec.zipWith (fun _ x => obs x) g xs := SymVec.zipWithCongr hInv g xs
    _ = SymVec.map obs xs := SymVec.zipWithRight obs g xs

/-- **Symmetry-Composition Blindness (`productLocalBlindToRelativeSymmetry`, `#[]`):**
for ANY two group-shift tuples `g₁ g₂ : SymVec G (n + 1)` — including distinct relative-offset
sectors of `G^{n+1} / Δ(G)` — and any base configuration `xs`, product-local observations agree
identically. -/
@[pillar P1 obstruction]
theorem productLocalBlindToRelativeSymmetry {G : Type u} {X : Type v} {Obs : Type w} {n : Nat}
    (sys : CarrierGroupSys G X) (obs : X → Obs) (hInv : LocalObsInv sys obs)
    (g₁ g₂ : SymVec G (n + 1)) (xs : SymVec X (n + 1)) :
    prodObsVec obs (actVec sys g₁ xs) = prodObsVec obs (actVec sys g₂ xs) :=
  (prodObsVecActInv sys obs hInv g₁ xs).trans (prodObsVecActInv sys obs hInv g₂ xs).symm

/-- Direct bridge into `Observation.agreeRefutesClosedCert`: no product-local `obs`-closed
certificate can be both complete and sound for any predicate `P` distinguishing two configurations
related by `g₁, g₂` (even across distinct relative-offset sectors). -/
theorem productLocalAgreeRefutesClosedCert {G : Type u} {X : Type v} {Obs : Type w} {n : Nat}
    (sys : CarrierGroupSys G X) (obs : X → Obs) (hInv : LocalObsInv sys obs)
    (g₁ g₂ : SymVec G (n + 1)) (xs : SymVec X (n + 1))
    (P : SymVec X (n + 1) → Prop)
    (hYes : P (actVec sys g₁ xs)) (hNo : ¬ P (actVec sys g₂ xs))
    (cert : SymVec X (n + 1) → Prop)
    (hClosed : Closed (fun a b => prodObsVec obs a = prodObsVec obs b) cert) :
    ((∀ u, cert u → P u) → ¬ cert (actVec sys g₁ xs)) ∧
    ((∀ u, P u → cert u) → cert (actVec sys g₂ xs)) ∧
    ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u)) :=
  agreeRefutesClosedCert
    (Agree := fun a b => prodObsVec obs a = prodObsVec obs b)
    (productLocalBlindToRelativeSymmetry sys obs hInv g₁ g₂ xs)
    hYes hNo cert hClosed

/-- Convenience form when the two shifts lie in explicitly distinct relative-offset sectors. -/
theorem relativeSectorDistinguisherRefutesProductCert {G : Type u} {X : Type v} {Obs : Type w}
    {n : Nat} (sys : CarrierGroupSys G X) (obs : X → Obs) (hInv : LocalObsInv sys obs)
    (g₁ g₂ : SymVec G (n + 1)) (_hDiffRel : relativeOffsets sys.grp g₁ ≠ relativeOffsets sys.grp g₂)
    (xs : SymVec X (n + 1)) (P : SymVec X (n + 1) → Prop)
    (hYes : P (actVec sys g₁ xs)) (hNo : ¬ P (actVec sys g₂ xs))
    (cert : SymVec X (n + 1) → Prop)
    (hClosed : Closed (fun a b => prodObsVec obs a = prodObsVec obs b) cert) :
    ((∀ u, cert u → P u) → ¬ cert (actVec sys g₁ xs)) ∧
    ((∀ u, P u → cert u) → cert (actVec sys g₂ xs)) ∧
    ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u)) :=
  productLocalAgreeRefutesClosedCert sys obs hInv g₁ g₂ xs P hYes hNo cert hClosed

/-- Componentwise 2-site action on `X × X`. -/
def pairAct {G : Type u} {X : Type v} (sys : CarrierGroupSys G X)
    (g : G × G) (p : X × X) : X × X :=
  (sys.act g.1 p.1, sys.act g.2 p.2)

/-- Product-local 2-site observation on `X × X`. -/
def pairObs {X : Type u} {Obs : Type v} (obs : X → Obs) (p : X × X) : Obs × Obs :=
  (obs p.1, obs p.2)

/-- 2-site specialization of `productLocalBlindToRelativeSymmetry` on `X × X`. -/
theorem pairLocalBlindToRelativeSymmetry {G : Type u} {X : Type v} {Obs : Type w}
    (sys : CarrierGroupSys G X) (obs : X → Obs) (hInv : LocalObsInv sys obs)
    (g₁ g₂ : G × G) (p : X × X) :
    pairObs obs (pairAct sys g₁ p) = pairObs obs (pairAct sys g₂ p) :=
  congrArg SymVec.toPair
    (productLocalBlindToRelativeSymmetry sys obs hInv (SymVec.ofPair g₁) (SymVec.ofPair g₂)
      (SymVec.ofPair p))

/-- 2-site certificate refutation via `Observation.agreeRefutesClosedCert`. -/
theorem pairAgreeRefutesClosedCert {G : Type u} {X : Type v} {Obs : Type w}
    (sys : CarrierGroupSys G X) (obs : X → Obs) (hInv : LocalObsInv sys obs)
    (g₁ g₂ : G × G) (p : X × X) (P : X × X → Prop)
    (hYes : P (pairAct sys g₁ p)) (hNo : ¬ P (pairAct sys g₂ p))
    (cert : X × X → Prop) (hClosed : Closed (fun a b => pairObs obs a = pairObs obs b) cert) :
    ((∀ u, cert u → P u) → ¬ cert (pairAct sys g₁ p)) ∧
    ((∀ u, P u → cert u) → cert (pairAct sys g₂ p)) ∧
    ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u)) :=
  agreeRefutesClosedCert
    (Agree := fun a b => pairObs obs a = pairObs obs b)
    (pairLocalBlindToRelativeSymmetry sys obs hInv g₁ g₂ p)
    hYes hNo cert hClosed

/-- Componentwise 3-site action on `X × X × X`. -/
def tripleAct {G : Type u} {X : Type v} (sys : CarrierGroupSys G X)
    (g : G × G × G) (t : X × X × X) : X × X × X :=
  (sys.act g.1 t.1, sys.act g.2.1 t.2.1, sys.act g.2.2 t.2.2)

/-- Product-local 3-site observation on `X × X × X`. -/
def tripleObs {X : Type u} {Obs : Type v} (obs : X → Obs) (t : X × X × X) : Obs × Obs × Obs :=
  (obs t.1, obs t.2.1, obs t.2.2)

/-- 3-site specialization of `productLocalBlindToRelativeSymmetry` on `X × X × X`. -/
theorem tripleLocalBlindToRelativeSymmetry {G : Type u} {X : Type v} {Obs : Type w}
    (sys : CarrierGroupSys G X) (obs : X → Obs) (hInv : LocalObsInv sys obs)
    (g₁ g₂ : G × G × G) (t : X × X × X) :
    tripleObs obs (tripleAct sys g₁ t) = tripleObs obs (tripleAct sys g₂ t) :=
  congrArg SymVec.toTriple
    (productLocalBlindToRelativeSymmetry sys obs hInv (SymVec.ofTriple g₁) (SymVec.ofTriple g₂)
      (SymVec.ofTriple t))

/-! ## 4. General Loop-Holonomy Obstruction ↔ `HorizonAtlas` -/

/-- Directed transition network carrying group-valued edge transitions in `G`. -/
structure GroupHolonomyNet (G : Type u) (V : Type v) (E : Type w) where
  grp : GroupStruct G
  src : E → V
  dst : E → V
  trans : E → G

/-- Global gauge assignment satisfying `g(dst e) = trans(e) * g(src e)` on every edge `e`. -/
def GlobalGauge {G : Type u} {V : Type v} {E : Type w}
    (net : GroupHolonomyNet G V E) : Prop :=
  ∃ g : V → G, ∀ e : E, g (net.dst e) = net.grp.mul (net.trans e) (g (net.src e))

/-- Directed walk along edges of a `GroupHolonomyNet`. -/
inductive NetWalk {G : Type u} {V : Type v} {E : Type w}
    (net : GroupHolonomyNet G V E) : V → V → Type (max v w) where
  | nil (v : V) : NetWalk net v v
  | cons {v₁ v₂ v₃ : V} (edge : E)
      (hSrc : net.src edge = v₁) (hDst : net.dst edge = v₂)
      (rest : NetWalk net v₂ v₃) : NetWalk net v₁ v₃

/-- Group holonomy accumulated along a `NetWalk`, ordered so `g dst = holonomy * g src`. -/
def NetWalk.holonomy {G : Type u} {V : Type v} {E : Type w}
    {net : GroupHolonomyNet G V E} : {v₁ v₂ : V} → NetWalk net v₁ v₂ → G
  | _, _, .nil _ => net.grp.one
  | _, _, .cons edge _ _ rest => net.grp.mul rest.holonomy (net.trans edge)

/-- Any global gauge obeys `g dst = walk.holonomy * g src` along every `NetWalk`. -/
theorem NetWalk.forcesGlobalGauge {G : Type u} {V : Type v} {E : Type w}
    {net : GroupHolonomyNet G V E} {v₁ v₂ : V}
    (walk : NetWalk net v₁ v₂) {g : V → G}
    (hg : ∀ e : E, g (net.dst e) = net.grp.mul (net.trans e) (g (net.src e))) :
    g v₂ = net.grp.mul walk.holonomy (g v₁) := by
  induction walk with
  | nil _ => exact (net.grp.oneMul _).symm
  | cons edge hSrc hDst rest ih =>
    have hEdge : g _ = net.grp.mul (net.trans edge) (g _) :=
      (congrArg g hDst.symm).trans
        ((hg edge).trans (congrArg (net.grp.mul (net.trans edge)) (congrArg g hSrc)))
    exact ih.trans ((congrArg (net.grp.mul rest.holonomy) hEdge).trans
      (net.grp.mulAssoc rest.holonomy (net.trans edge) _).symm)

/-- View a `GroupHolonomyNet` as a `HorizonAtlas` with patches `E`, claims `V`, and values `G`. -/
def GroupHolonomyNet.toHorizonAtlas {G : Type u} {V : Type v} {E : Type w}
    (net : GroupHolonomyNet G V E) : HorizonAtlas E V G where
  covers e v := v = net.src e ∨ v = net.dst e
  admissible e g := g (net.dst e) = net.grp.mul (net.trans e) (g (net.src e))

/-- `GlobalGauge` on `net` coincides exactly with `GlobalSection` on `net.toHorizonAtlas`. -/
theorem globalGaugeIffGlobalSection {G : Type u} {V : Type v} {E : Type w}
    (net : GroupHolonomyNet G V E) :
    GlobalGauge net ↔ GlobalSection net.toHorizonAtlas :=
  Iff.rfl

/-- Convert a `NetWalk` into a `HorizonAtlas.HolonomyChain` on `net.toHorizonAtlas`. -/
def NetWalk.toHolonomyChain {G : Type u} {V : Type v} {E : Type w}
    {net : GroupHolonomyNet G V E} :
    {v₁ v₂ : V} → NetWalk net v₁ v₂ → HolonomyChain net.toHorizonAtlas v₁ v₂
  | _, _, .nil v => .nil v
  | _, _, .cons edge hSrc hDst rest =>
    .cons
      { patch := edge
        covSrc := Or.inl hSrc.symm
        covDst := Or.inr hDst.symm
        step := fun x => net.grp.mul (net.trans edge) x
        preserves := fun g hg =>
          (congrArg g hDst.symm).trans
            (hg.trans (congrArg (net.grp.mul (net.trans edge)) (congrArg g hSrc))) }
      rest.toHolonomyChain

/-- The induced `HolonomyChain.holonomy` equals left multiplication by `walk.holonomy`. -/
theorem NetWalk.toHolonomyChainHolonomy {G : Type u} {V : Type v} {E : Type w}
    {net : GroupHolonomyNet G V E} {v₁ v₂ : V} (walk : NetWalk net v₁ v₂) (x : G) :
    walk.toHolonomyChain.holonomy x = net.grp.mul walk.holonomy x := by
  induction walk generalizing x with
  | nil _ => exact (net.grp.oneMul x).symm
  | cons edge _ _ rest ih =>
    exact (ih (net.grp.mul (net.trans edge) x)).trans
      (net.grp.mulAssoc rest.holonomy (net.trans edge) x).symm

/-- **Group Loop-Holonomy Obstruction (P3 obstruction, `#[]`):**
any closed loop with non-identity holonomy builds a `HorizonAtlas.TwistHolonomy` on
`net.toHorizonAtlas` and invokes `HorizonAtlas.twistHolonomyRefutesGlobalSection` directly to
refute `GlobalGauge net`. -/
@[pillar P3 obstruction, refines twistHolonomyRefutesGlobalSection]
theorem nontrivialGroupHolonomyRefutesGlobalGauge {G : Type u} {V : Type v} {E : Type w}
    (net : GroupHolonomyNet G V E) {v₀ : V} (loop : NetWalk net v₀ v₀)
    (hNe : loop.holonomy ≠ net.grp.one) :
    ¬ GlobalGauge net :=
  have hMoves : Moves Eq loop.toHolonomyChain.holonomy :=
    fun x hEq =>
      GroupStruct.leftMulMovesOfNeOne net.grp hNe x
        (hEq.trans (loop.toHolonomyChainHolonomy x))
  let tw : TwistHolonomy net.toHorizonAtlas :=
    { base := v₀
      loop := loop.toHolonomyChain
      noFixpoint := hMoves }
  fun hGauge => twistHolonomyRefutesGlobalSection tw ((globalGaugeIffGlobalSection net).mp hGauge)

/-- Source map of the 3-cycle Möbius `ℤ₂` holonomy network. -/
def mobiusSrc : TriPatch → TriClaim
  | .p0 => .v0
  | .p1 => .v1
  | .p2 => .v2

/-- Target map of the 3-cycle Möbius `ℤ₂` holonomy network. -/
def mobiusDst : TriPatch → TriClaim
  | .p0 => .v1
  | .p1 => .v2
  | .p2 => .v0

/-- Edge transitions `(false, false, true)` on `(p0, p1, p2)`. -/
def mobiusTrans : TriPatch → Bool
  | .p0 => false
  | .p1 => false
  | .p2 => true

/-- The 3-cycle `GroupHolonomyNet` over `boolXorGroup` with transitions `(false, false, true)`. -/
def mobiusHolonomyNet : GroupHolonomyNet Bool TriClaim TriPatch where
  grp := boolXorGroup
  src := mobiusSrc
  dst := mobiusDst
  trans := mobiusTrans

/-- Closed 3-cycle walk `v0 → v1 → v2 → v0` on `mobiusHolonomyNet`. -/
def mobiusLoop : NetWalk mobiusHolonomyNet .v0 .v0 :=
  .cons .p0 rfl rfl (.cons .p1 rfl rfl (.cons .p2 rfl rfl (.nil TriClaim.v0)))

/-- **Constructive specialization:** `HorizonAtlas.mobiusAtlas` coincides with
`mobiusHolonomyNet.toHorizonAtlas` (transitions `(false, false, true)`, holonomy `true ≠ false`),
refuting both `GlobalGauge` and `GlobalSection` via `nontrivialGroupHolonomyRefutesGlobalGauge`. -/
theorem mobiusAtlasAsBoolXorHolonomyNet :
    (∀ p c, mobiusHolonomyNet.toHorizonAtlas.covers p c ↔ mobiusAtlas.covers p c) ∧
    (∀ p s, mobiusHolonomyNet.toHorizonAtlas.admissible p s ↔ mobiusAtlas.admissible p s) ∧
    (GlobalSection mobiusAtlas ↔ GlobalGauge mobiusHolonomyNet) ∧
    mobiusLoop.holonomy = true ∧
    ¬ GlobalGauge mobiusHolonomyNet ∧
    ¬ GlobalSection mobiusAtlas := by
  have hCov : ∀ p c, mobiusHolonomyNet.toHorizonAtlas.covers p c ↔ mobiusAtlas.covers p c := by
    intro p c; cases p <;> exact Iff.rfl
  have hAdm : ∀ p s, mobiusHolonomyNet.toHorizonAtlas.admissible p s ↔ mobiusAtlas.admissible p s := by
    intro p s
    cases p with
    | p0 => exact ⟨Eq.symm, Eq.symm⟩
    | p1 => exact ⟨Eq.symm, Eq.symm⟩
    | p2 => exact Iff.rfl
  have hGlob : GlobalSection mobiusAtlas ↔ GlobalGauge mobiusHolonomyNet :=
    ⟨fun ⟨g, hg⟩ => ⟨g, fun p => (hAdm p g).mpr (hg p)⟩,
     fun ⟨g, hg⟩ => ⟨g, fun p => (hAdm p g).mp (hg p)⟩⟩
  have hHol : mobiusLoop.holonomy = true := rfl
  have hNoGauge : ¬ GlobalGauge mobiusHolonomyNet :=
    nontrivialGroupHolonomyRefutesGlobalGauge mobiusHolonomyNet mobiusLoop
      (fun h => Bool.noConfusion (hHol.symm.trans h))
  exact ⟨hCov, hAdm, hGlob, hHol, hNoGauge, fun hs => hNoGauge (hGlob.mp hs)⟩

/-! ## 5. Two Repairs of Local Blindness -/

/-- **Two repairs of local blindness (`localBlindnessTwoRepairs`; other repairs are not excluded):**
given `LocalObsInv sys obs`, two configurations `xs₁, xs₂ : SymVec X (n + 1)` in the same local
`G^{n+1}`-orbit splitting a predicate `P` (`P xs₁ ∧ ¬ P xs₂`), and a relative readout `relReadout`
that determines `P`:
(a) no product-local `obs`-closed certificate is both complete and sound for `P` on the full
    product state space;
(b) **Exit A (Quotiented Composition):** restricting admissible states to the reference sector
    `{ xs // relReadout xs = relReadout xs₁ }` makes the trivial constant certificate `fun _ => True`
    exact and `prodObsVec obs`-closed;
(c) **Exit B (Shared Reference Coupling):** adjoining `relReadout` to form
    `jointObs xs := (prodObsVec obs xs, relReadout xs)` breaks product-local invariance under
    asynchronous local actions, admits an exact `jointObs`-closed certificate for `P`, and
    strictly refines `prodObsVec obs` via `Observation.wideningRefinesSeparates`. -/
theorem localBlindnessTwoRepairs {G : Type u} {X : Type v} {Obs : Type w} {R : Type z} {n : Nat}
    (sys : CarrierGroupSys G X) (obs : X → Obs) (hInv : LocalObsInv sys obs)
    (P : SymVec X (n + 1) → Prop)
    (xs₁ xs₂ : SymVec X (n + 1)) (gShift : SymVec G (n + 1))
    (hOrbit : xs₂ = actVec sys gShift xs₁)
    (hYes : P xs₁) (hNo : ¬ P xs₂)
    (relReadout : SymVec X (n + 1) → R)
    (hRelDet : ∀ a b, relReadout a = relReadout b → (P a ↔ P b)) :
    let prodAgree := fun a b : SymVec X (n + 1) => prodObsVec obs a = prodObsVec obs b
    let jointObs := fun a : SymVec X (n + 1) => (prodObsVec obs a, relReadout a)
    let jointAgree := fun a b : SymVec X (n + 1) => jointObs a = jointObs b
    let diagSector := { xs : SymVec X (n + 1) // relReadout xs = relReadout xs₁ }
    (∀ cert : SymVec X (n + 1) → Prop, Closed prodAgree cert →
      ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u))) ∧
    (Closed (fun a b : diagSector => prodObsVec obs a.val = prodObsVec obs b.val)
      (fun _ => True) ∧
     ∀ s : diagSector, True ↔ P s.val) ∧
    (¬ (∀ g xs, jointObs (actVec sys g xs) = jointObs xs) ∧
     (∃ cert : SymVec X (n + 1) → Prop, Closed jointAgree cert ∧ ∀ u, cert u ↔ P u) ∧
     (¬ ∃ cert : SymVec X (n + 1) → Prop, Closed prodAgree cert ∧ ∀ u, cert u ↔ P u) ∧
     ¬ jointAgree xs₁ xs₂) := by
  intro prodAgree jointObs jointAgree diagSector
  have hProdEq : prodAgree xs₁ xs₂ :=
    hOrbit ▸ (prodObsVecActInv sys obs hInv gShift xs₁).symm
  have hRelNe : relReadout xs₁ ≠ relReadout xs₂ :=
    fun hEq => hNo ((hRelDet xs₁ xs₂ hEq).mp hYes)
  have hNoProdCert : ∀ cert : SymVec X (n + 1) → Prop, Closed prodAgree cert →
      ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u)) :=
    fun cert hClosed => (agreeRefutesClosedCert hProdEq hYes hNo cert hClosed).2.2
  have hExitA :
      Closed (fun a b : diagSector => prodObsVec obs a.val = prodObsVec obs b.val)
        (fun _ => True) ∧
      ∀ s : diagSector, True ↔ P s.val :=
    ⟨fun _ _ _ _ => trivial,
     fun s => ⟨fun _ => (hRelDet xs₁ s.val s.property.symm).mp hYes, fun _ => trivial⟩⟩
  have hBreaksInv : ¬ (∀ g xs, jointObs (actVec sys g xs) = jointObs xs) :=
    fun hAll =>
      have hStep : jointObs xs₂ = jointObs xs₁ :=
        (congrArg jointObs hOrbit).trans (hAll gShift xs₁)
      hRelNe (congrArg Prod.snd hStep).symm
  have hWideExact :
      ∃ cert : SymVec X (n + 1) → Prop, Closed jointAgree cert ∧ ∀ u, cert u ↔ P u :=
    have ⟨d, hd⟩ := (readsOffIffFibers jointObs P).mpr
      (fun a b hEq => hRelDet a b (congrArg Prod.snd hEq))
    ⟨fun u => d (jointObs u),
     fun _ hx _ hEq => Eq.subst (motive := d) hEq hx,
     fun u => (hd u).symm⟩
  have hWiden := wideningRefinesSeparates
    (AgreeCoarse := prodAgree) (AgreeWide := jointAgree) (PropU := P)
    (fun _ _ hEq => congrArg Prod.fst hEq) hProdEq hYes hNo hWideExact
  exact ⟨hNoProdCert, hExitA, hBreaksInv, hWideExact, hWiden.2.1, hWiden.2.2.1⟩

/-- Left-multiplication torsor action of `grp` on itself (`G` acting on `G`). -/
def groupSelfSys {G : Type u} (grp : GroupStruct G) : CarrierGroupSys G G where
  grp := grp
  act := grp.mul
  actOne := grp.oneMul
  actMul := grp.mulAssoc

/-- The two repairs of `localBlindnessTwoRepairs` on the group torsor `G^{n+2}`, with the diagonal
predicate `relativeOffsets grp gs = SymVec.replicate grp.one (n + 1)` and any nontrivial element
`g₀ ≠ grp.one`. -/
theorem groupTorsorTwoRepairs {G : Type u} {n : Nat}
    (grp : GroupStruct G) {g₀ : G} (hg₀ : g₀ ≠ grp.one) :
    let sys := groupSelfSys grp
    let obs := fun (_ : G) => ()
    let P := fun gs : SymVec G (n + 2) =>
      relativeOffsets grp gs = SymVec.replicate grp.one (n + 1)
    let gs₁ := SymVec.replicate grp.one (n + 2)
    let gs₂ := SymVec.cons grp.one (SymVec.cons g₀ (SymVec.replicate grp.one n))
    let prodAgree := fun a b : SymVec G (n + 2) => prodObsVec obs a = prodObsVec obs b
    let jointObs := fun a : SymVec G (n + 2) => (prodObsVec obs a, relativeOffsets grp a)
    let jointAgree := fun a b : SymVec G (n + 2) => jointObs a = jointObs b
    let diagSector := { gs : SymVec G (n + 2) // relativeOffsets grp gs = relativeOffsets grp gs₁ }
    (∀ cert : SymVec G (n + 2) → Prop, Closed prodAgree cert →
      ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u))) ∧
    (Closed (fun a b : diagSector => prodObsVec obs a.val = prodObsVec obs b.val)
      (fun _ => True) ∧
     ∀ s : diagSector, True ↔ P s.val) ∧
    (¬ (∀ g xs, jointObs (actVec sys g xs) = jointObs xs) ∧
     (∃ cert : SymVec G (n + 2) → Prop, Closed jointAgree cert ∧ ∀ u, cert u ↔ P u) ∧
     (¬ ∃ cert : SymVec G (n + 2) → Prop, Closed prodAgree cert ∧ ∀ u, cert u ↔ P u) ∧
     ¬ jointAgree gs₁ gs₂) := by
  intro sys obs P gs₁ gs₂
  have hInv : LocalObsInv sys obs := fun _ _ => rfl
  have hYes : P gs₁ := relativeOffsetsSurjective grp (SymVec.replicate grp.one (n + 1))
  have hNo : ¬ P gs₂ := fun hEq =>
    have hSurj : relativeOffsets grp gs₂ = SymVec.cons g₀ (SymVec.replicate grp.one n) :=
      relativeOffsetsSurjective grp (SymVec.cons g₀ (SymVec.replicate grp.one n))
    hg₀ (SymVec.consInj (hSurj.symm.trans hEq)).1
  have hOrbit : gs₂ = actVec sys gs₂ gs₁ := by
    show gs₂ = SymVec.zipWith grp.mul gs₂ (SymVec.replicate grp.one (n + 2))
    have hMulOne : ∀ {m : Nat} (v : SymVec G m),
        SymVec.zipWith grp.mul v (SymVec.replicate grp.one m) = v := by
      intro m v
      induction v with
      | nil => rfl
      | cons a as ih =>
        exact (congrArg (fun k => SymVec.cons k (SymVec.zipWith grp.mul as (SymVec.replicate grp.one _)))
          (grp.mulOne a)).trans (congrArg (SymVec.cons a) ih)
    exact (hMulOne gs₂).symm
  exact localBlindnessTwoRepairs sys obs hInv P gs₁ gs₂ gs₂ hOrbit hYes hNo (relativeOffsets grp)
    (fun _ _ hEq => ⟨fun h => hEq.symm.trans h, fun h => hEq.trans h⟩)

end Dao.Core.Structure.SymmetryComposition
