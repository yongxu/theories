import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint

set_option genInjectivity false

/-!
# Ordered Scales & Discrete Dissipative Open Systems

**Main theorem.** `neutralPairGfpViability`: over a right-cancellative ordered scale, a discrete dissipative system whose allowed inputs never exceed its outputs keeps any guard containing a storage sublevel `R` viable (`Gfp` and all traces).

**Proved inside this model:** Preordered additive scales (`OrderedScale`, `natOrderedScale`, `RightCancellative`, `Interchange`), `DiscreteDissipative`, `neutralPairGfpViability`, `Network`, `cyclicPairDissipativeInvariant`, and transplanted non-cancellative witness `boolOrScale` / `boolOrScaleNotRightCancellative`.

**External assumptions & scope:** Discrete monoid-ordered quantities only; continuous dissipation lives in `Dao.Analysis.Geometry`.
-/

namespace Dao.Core.Dissipation.OrderedScale

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint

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

end Dao.Core.Dissipation.OrderedScale
