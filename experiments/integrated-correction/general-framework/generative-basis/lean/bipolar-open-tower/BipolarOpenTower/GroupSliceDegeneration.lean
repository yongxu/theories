import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.RelSpan
import Becoming.OplaxHistory

/-!
# BipolarOpenTower.GroupSliceDegeneration — Lossless Group Slice Equivalence & Breaking Witnesses (`L1`, `0` axioms)

AI-written (Row BOT1, 7 December 2026). Pure `0`-axiom, `Init`-only module joining
`Becoming.Kernel.DissipativeOpen.DiscreteDissipative` with `Becoming.OplaxHistory`
(`Bij`, `SpanFunctor`, `IsBijective`, `chi`, `chi_bijective_iff_bc_all`).

Formalizes:
1. **`LosslessGroupSlice` & `group_slice_degeneration_iff`:** Characterizes exact
   degeneration of a dissipative open component under a `SpanFunctor` to an invertible
   group slice: micro transition invertibility (`Bij` closed under `refl`/`trans`/`symm`),
   zero-dissipation storage invariance (`storage x' = storage x` and `outRate = inRate`),
   and macro-history Beck–Chevalley bijectivity (`IsBijective (chi F H₁ H₂).map` /
   `∀ E v, IsBijective (bcMap F H₁ H₂ E v)`).
2. **Finite Klein Four-Group Witness (`V4`, `v4_klein_group_slice_witness`):** Constructive
   `Bool × Bool` bitwise `xor` witness with `0`-axiom term-mode involutions and
   commutativity realizing `LosslessGroupSlice`.
3. **Sharp Breaking Witnesses (`unit_dissipation_breaks_group_inverse`,
   `bc_failure_breaks_macro_group_slice`):** A 1-unit irreversible storage drop destroys
   forward injectivity and inverse `Bij`, while non-surjective `chi` (`inhabitedOptionFunctor`)
   breaks macro Beck–Chevalley bijectivity even over lossless `V4` micro-dynamics.

What is not proved and outside this module (`AGENTS.md` Rule 2 limitations): empirical
identification of lossless symmetries or Beck–Chevalley squares in physical or learned
systems, or persistence guarantees when either dissipation or coarse-graining loss enters.
-/

namespace BipolarOpenTower.GroupSlice

open Becoming
open Generative
open Becoming.Kernel.DissipativeOpen
open Becoming.OplaxHistory

/-! ## 1. Finite Trace Bijection Closure & Lossless Group Slice Characterization -/

/-- Composition of constructive `Bij` actions along any finite control word `List U`,
closing under `Bij.refl`, `Bij.trans`, and `Bij.symm`. -/
def wordBij {X U : Type} (stepBij : U → Bij X X) : List U → Bij X X
  | [] => Bij.refl X
  | u :: us => Bij.trans (stepBij u) (wordBij stepBij us)

/-- Empty control word realizes `Bij.refl`. -/
theorem wordBij_nil {X U : Type} (stepBij : U → Bij X X) (x : X) :
    (wordBij stepBij []).toFun x = x :=
  rfl

/-- Concatenation of control words composes via `Bij.trans`. -/
theorem wordBij_append {X U : Type} (stepBij : U → Bij X X) :
    ∀ (us vs : List U) (x : X),
      (wordBij stepBij (us ++ vs)).toFun x =
        ((wordBij stepBij us).trans (wordBij stepBij vs)).toFun x
  | [], _, _ => rfl
  | u :: us, vs, x => wordBij_append stepBij us vs ((stepBij u).toFun x)

/-- Every finite control word admits a two-sided inverse via `Bij.symm`. -/
theorem wordBij_symm_cancel {X U : Type} (stepBij : U → Bij X X) (us : List U) (x : X) :
    ((wordBij stepBij us).trans (wordBij stepBij us).symm).toFun x = x :=
  (wordBij stepBij us).left_inv x

/-- A dissipative open component together with a `SpanFunctor` and composable spans `(H₁, H₂)`
degenerates to a lossless group slice when every transition is realized by a constructive `Bij`,
storage is invariant along steps, flux rates balance, and `chi` is bijective. -/
structure LosslessGroupSlice {V : Type} (M : OrderedScale V) {X U Y A B C : Type}
    (D : DiscreteDissipative V M X U Y) (actStep : U → X → X)
    (F : SpanFunctor) (H₁ : RelSpan A B) (H₂ : RelSpan B C) : Prop where
  step_bij : ∀ u : U, ∃ b : Bij X X, ∀ x, b.toFun x = actStep u x
  storage_invariant : ∀ x u x', D.step x u x' → D.storage x' = D.storage x
  rate_balanced : ∀ x u, D.outRate u (D.out x u) = D.inRate u (D.out x u)
  chi_bijective : IsBijective (chi F H₁ H₂).map

/-- Reversible macro-history closure predicate: invertible micro-steps, forward neutrality
(`inRate ≤ outRate`), reverse storage non-increase (`storage x ≤ storage x'`), and universal
fiberwise Beck–Chevalley bijectivity (`bcMap`). -/
structure MacroGroupClosed {V : Type} (M : OrderedScale V) {X U Y A B C : Type}
    (D : DiscreteDissipative V M X U Y) (actStep : U → X → X)
    (F : SpanFunctor) (H₁ : RelSpan A B) (H₂ : RelSpan B C) : Prop where
  step_bij : ∀ u : U, ∃ b : Bij X X, ∀ x, b.toFun x = actStep u x
  forward_neutral : ∀ x u, M.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u))
  reverse_storage_le : ∀ x u x', D.step x u x' → M.le (D.storage x) (D.storage x')
  bc_all : ∀ (E : F.obj H₁.W → Type) (v : F.obj H₂.W), IsBijective (bcMap F H₁ H₂ E v)

/-- Left cancellation derived from `RightCancellative M` and `Interchange M` via Eckmann–Hilton
commutativity (`OrderedScale.add_comm_of_interchange`). -/
theorem leftCancel_of_rightCancel {V : Type} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
    {a b c : V} (h : M.le (M.add a b) (M.add a c)) : M.le b c := by
  have h1 : M.le (M.add b a) (M.add a c) :=
    Eq.subst (motive := fun t => M.le t (M.add a c)) (M.add_comm_of_interchange hI a b) h
  have h2 : M.le (M.add b a) (M.add c a) :=
    Eq.subst (motive := fun t => M.le (M.add b a) t) (M.add_comm_of_interchange hI a c) h1
  exact hCancel h2

/-- **Main Degeneration Equivalence (`group_slice_degeneration_iff`):**
Over a right-cancellative, antisymmetric interchange scale `M` where `actStep u x` is an admissible
step of `D`, `MacroGroupClosed` holds if and only if `LosslessGroupSlice` holds. -/
theorem group_slice_degeneration_iff {V : Type} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
    (hAnti : ∀ {a b : V}, M.le a b → M.le b a → a = b)
    {X U Y A B C : Type}
    (D : DiscreteDissipative V M X U Y) (actStep : U → X → X)
    (hStepDet : ∀ x u, D.step x u (actStep u x))
    (F : SpanFunctor) (H₁ : RelSpan A B) (H₂ : RelSpan B C) :
    MacroGroupClosed M D actStep F H₁ H₂ ↔ LosslessGroupSlice M D actStep F H₁ H₂ := by
  constructor
  · intro hClosed
    have hStorInv : ∀ x u x', D.step x u x' → D.storage x' = D.storage x := by
      intro x u x' hStep
      have hLe : M.le (D.storage x') (D.storage x) :=
        D.storage_step_le (Allowed := fun _ _ => True) hCancel
          (fun a v _ => hClosed.forward_neutral a v) ⟨trivial, hStep⟩
      exact hAnti hLe (hClosed.reverse_storage_le x u x' hStep)
    have hRateBal : ∀ x u, D.outRate u (D.out x u) = D.inRate u (D.out x u) := by
      intro x u
      have hStep : D.step x u (actStep u x) := hStepDet x u
      have hDiss := D.dissipative x u (actStep u x) hStep
      have hStorEq : D.storage (actStep u x) = D.storage x := hStorInv x u (actStep u x) hStep
      have hDiss' : M.le (M.add (D.storage x) (D.outRate u (D.out x u)))
          (M.add (D.storage x) (D.inRate u (D.out x u))) :=
        Eq.subst (motive := fun s => M.le (M.add s (D.outRate u (D.out x u)))
          (M.add (D.storage x) (D.inRate u (D.out x u)))) hStorEq hDiss
      exact hAnti (leftCancel_of_rightCancel hI hCancel hDiss') (hClosed.forward_neutral x u)
    exact
      { step_bij := hClosed.step_bij
        storage_invariant := hStorInv
        rate_balanced := hRateBal
        chi_bijective := (chi_bijective_iff_bc_all F H₁ H₂).mpr hClosed.bc_all }
  · intro hSlice
    exact
      { step_bij := hSlice.step_bij
        forward_neutral := fun x u => M.le_of_eq (hSlice.rate_balanced x u).symm
        reverse_storage_le := fun x u x' hStep => M.le_of_eq (hSlice.storage_invariant x u x' hStep).symm
        bc_all := (chi_bijective_iff_bc_all F H₁ H₂).mp hSlice.chi_bijective }

/-- Any `LosslessGroupSlice` certifies exact pullback preservation `FImageIsPullback F H₁ H₂`. -/
theorem LosslessGroupSlice.macro_pullback_exact {V : Type} {M : OrderedScale V}
    {X U Y A B C : Type} {D : DiscreteDissipative V M X U Y} {actStep : U → X → X}
    {F : SpanFunctor} {H₁ : RelSpan A B} {H₂ : RelSpan B C}
    (hSlice : LosslessGroupSlice M D actStep F H₁ H₂) :
    FImageIsPullback F H₁ H₂ :=
  (chi_bijective_iff_pullback F H₁ H₂).mp hSlice.chi_bijective

/-! ## 2. Non-Trivial Finite Klein Four-Group (`V4 := Bool × Bool`) Witness -/

/-- Carrier of the finite Klein four-group `V4 := Bool × Bool`. -/
abbrev V4 : Type := Bool × Bool

/-- Bitwise boolean exclusive-or with single-discriminant case analysis (`0` axioms). -/
def bxor (a b : Bool) : Bool :=
  match a with
  | false => b
  | true => !b

/-- Involution law for `bxor` in pure term mode (`0` axioms). -/
theorem bxor_invol (a b : Bool) : bxor a (bxor a b) = b :=
  match a with
  | false => rfl
  | true => match b with
    | false => rfl
    | true => rfl

/-- Commutativity of `bxor` in pure term mode (`0` axioms). -/
theorem bxor_comm (a b : Bool) : bxor a b = bxor b a :=
  match a with
  | false => match b with | false => rfl | true => rfl
  | true => match b with | false => rfl | true => rfl

/-- Associativity of `bxor` in pure term mode (`0` axioms). -/
theorem bxor_assoc (a b c : Bool) : bxor (bxor a b) c = bxor a (bxor b c) :=
  match a with
  | false => rfl
  | true => match b with
    | false => match c with | false => rfl | true => rfl
    | true => match c with | false => rfl | true => rfl

/-- Self-cancellation of `bxor` (`0` axioms). -/
theorem bxor_self (a : Bool) : bxor a a = false :=
  match a with
  | false => rfl
  | true => rfl

/-- Componentwise equality builder on `V4` avoiding `Prod.ext` / `propext`. -/
theorem v4_mk_eq {a₁ a₂ b₁ b₂ : Bool} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    ((a₁, a₂) : V4) = (b₁, b₂) :=
  (congrArg (fun x => (x, a₂)) h₁).trans (congrArg (fun y => (b₁, y)) h₂)

/-- Identity element of `V4`. -/
def v4Id : V4 := (false, false)

/-- Bitwise `xor` group operation on `V4`. -/
def v4Xor (a b : V4) : V4 :=
  (bxor a.1 b.1, bxor a.2 b.2)

/-- Left identity law on `V4`. -/
theorem v4Xor_id_left (a : V4) : v4Xor v4Id a = a :=
  match a with
  | (_, _) => rfl

/-- Term-mode involution law on `V4`. -/
theorem v4Xor_invol (a b : V4) : v4Xor a (v4Xor a b) = b :=
  match b with
  | (b₁, b₂) => v4_mk_eq (bxor_invol a.1 b₁) (bxor_invol a.2 b₂)

/-- Term-mode commutativity on `V4`. -/
theorem v4Xor_comm (a b : V4) : v4Xor a b = v4Xor b a :=
  v4_mk_eq (bxor_comm a.1 b.1) (bxor_comm a.2 b.2)

/-- Term-mode associativity on `V4`. -/
theorem v4Xor_assoc (a b c : V4) : v4Xor (v4Xor a b) c = v4Xor a (v4Xor b c) :=
  v4_mk_eq (bxor_assoc a.1 b.1 c.1) (bxor_assoc a.2 b.2 c.2)

/-- Every element of `V4` has order at most `2`. -/
theorem v4Xor_self (a : V4) : v4Xor a a = v4Id :=
  v4_mk_eq (bxor_self a.1) (bxor_self a.2)

/-- Constructive `Bij` induced by left `v4Xor u` translation on `V4`. -/
def v4Bij (u : V4) : Bij V4 V4 where
  toFun := v4Xor u
  invFun := v4Xor u
  left_inv := v4Xor_invol u
  right_inv := v4Xor_invol u

/-- Lossless `DiscreteDissipative` component realizing the `V4` translation group. -/
def v4Dissipative : DiscreteDissipative Nat natOrderedScale V4 V4 V4 :=
  DiscreteDissipative.ofDet (fun x u => v4Xor u x) (fun x _ => x)
    (fun _ => 1) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => Nat.le_refl 1)

/-- Relational transition span on `V4` recording all `(u, x)` transitions `x ↦ v4Xor u x`. -/
def v4StepSpan : RelSpan V4 V4 where
  W := V4 × V4
  left p := p.2
  right p := v4Xor p.1 p.2

/-- **Klein Four-Group Witness (`v4_klein_group_slice_witness`):**
`v4Dissipative` under `SpanFunctor.id` and `v4StepSpan` realizes both `LosslessGroupSlice` and
`MacroGroupClosed`, with non-trivial `V4` involutive symmetries. -/
theorem v4_klein_group_slice_witness :
    LosslessGroupSlice natOrderedScale v4Dissipative v4Xor SpanFunctor.id v4StepSpan v4StepSpan ∧
    MacroGroupClosed natOrderedScale v4Dissipative v4Xor SpanFunctor.id v4StepSpan v4StepSpan ∧
    (v4Xor (true, false) v4Id ≠ v4Id ∧ v4Xor (false, true) v4Id ≠ (true, false)) := by
  have hChiBij : IsBijective (chi SpanFunctor.id v4StepSpan v4StepSpan).map :=
    ⟨fun _ _ hEq => PullbackElem.ext (congrArg PullbackElem.fst hEq) (congrArg PullbackElem.snd hEq),
     fun p => ⟨⟨p.fst, p.snd, p.mid⟩, PullbackElem.ext rfl rfl⟩⟩
  have hSlice : LosslessGroupSlice natOrderedScale v4Dissipative v4Xor
      SpanFunctor.id v4StepSpan v4StepSpan :=
    { step_bij := fun u => ⟨v4Bij u, fun _ => rfl⟩
      storage_invariant := fun _ _ _ _ => rfl
      rate_balanced := fun _ _ => rfl
      chi_bijective := hChiBij }
  have hClosed : MacroGroupClosed natOrderedScale v4Dissipative v4Xor
      SpanFunctor.id v4StepSpan v4StepSpan :=
    (group_slice_degeneration_iff natOrderedScale_interchange natOrderedScale_rightCancellative
      (fun h₁ h₂ => Nat.le_antisymm h₁ h₂) v4Dissipative v4Xor (fun _ _ => rfl)
      SpanFunctor.id v4StepSpan v4StepSpan).mpr hSlice
  have hNontriv : v4Xor (true, false) v4Id ≠ v4Id ∧ v4Xor (false, true) v4Id ≠ (true, false) :=
    ⟨fun h => Bool.noConfusion (congrArg Prod.fst h),
     fun h => Bool.noConfusion (congrArg Prod.fst h)⟩
  exact ⟨hSlice, hClosed, hNontriv⟩

/-! ## 3. Sharp Breaking Witnesses -/

/-- Forward step dropping natural-number storage by 1 unit (`x ↦ x - 1`). -/
def unitDropNext (_ : Unit) (x : Nat) : Nat :=
  x - 1

/-- Dissipative component with a 1-unit irreversible storage drop. -/
def unitDropDissipative : DiscreteDissipative Nat natOrderedScale Nat Unit Unit :=
  DiscreteDissipative.ofDet (fun x u => unitDropNext u x) (fun _ _ => ())
    (fun x => x) (fun _ _ => 0) (fun _ _ => 0)
    (fun x _ => Nat.sub_le x 1)

/-- **Breaking Witness 1 (`unit_dissipation_breaks_group_inverse`):**
A 1-unit irreversible storage drop (`unitDropDissipative`) loses 1 unit of storage from `x = 1`,
makes the forward map non-injective (`0` and `1` both collapse to `0`), destroys any `Bij`
inverse, and refutes `LosslessGroupSlice` for every `SpanFunctor` and pair of spans. -/
theorem unit_dissipation_breaks_group_inverse :
    (unitDropDissipative.storage (unitDropNext () 1) + 1 = unitDropDissipative.storage 1) ∧
    (¬ Inj (unitDropNext ())) ∧
    (∀ (F : SpanFunctor) {A B C : Type} (H₁ : RelSpan A B) (H₂ : RelSpan B C),
      ¬ LosslessGroupSlice natOrderedScale unitDropDissipative unitDropNext F H₁ H₂) := by
  have hDrop : unitDropDissipative.storage (unitDropNext () 1) + 1 = unitDropDissipative.storage 1 :=
    rfl
  have hNotInj : ¬ Inj (unitDropNext ()) := by
    intro hInj
    have hEq : (0 : Nat) = 1 := hInj 0 1 rfl
    exact Nat.noConfusion hEq
  have hNoSlice : ∀ (F : SpanFunctor) {A B C : Type} (H₁ : RelSpan A B) (H₂ : RelSpan B C),
      ¬ LosslessGroupSlice natOrderedScale unitDropDissipative unitDropNext F H₁ H₂ := by
    intro F A B C H₁ H₂ hSlice
    obtain ⟨b, hb⟩ := hSlice.step_bij ()
    have hBijInj : Inj (unitDropNext ()) := fun x y hxy =>
      (isBijective_of_bij b).1 x y ((hb x).trans (hxy.trans (hb y).symm))
    exact hNotInj hBijInj
  exact ⟨hDrop, hNotInj, hNoSlice⟩

/-- **Breaking Witness 2 (`bc_failure_breaks_macro_group_slice`):**
When the `SpanFunctor` comparison `chi` fails Beck–Chevalley surjectivity
(`OplaxHistory.inhabitedOptionFunctor` over `inhabitedOptionLeftSpan` /
`inhabitedOptionRightSpan`), macro-history bijectivity fails and breaks `LosslessGroupSlice`
even for the lossless, `V4`-invertible micro-dynamics `v4Dissipative` / `v4Xor`. -/
theorem bc_failure_breaks_macro_group_slice :
    ¬ IsBijective (chi inhabitedOptionFunctor inhabitedOptionLeftSpan inhabitedOptionRightSpan).map ∧
    ¬ (∀ (E : inhabitedOptionFunctor.obj inhabitedOptionLeftSpan.W → Type)
          (v : inhabitedOptionFunctor.obj inhabitedOptionRightSpan.W),
        IsBijective (bcMap inhabitedOptionFunctor inhabitedOptionLeftSpan inhabitedOptionRightSpan E v)) ∧
    ¬ LosslessGroupSlice natOrderedScale v4Dissipative v4Xor
        inhabitedOptionFunctor inhabitedOptionLeftSpan inhabitedOptionRightSpan := by
  have hNotBij : ¬ IsBijective
      (chi inhabitedOptionFunctor inhabitedOptionLeftSpan inhabitedOptionRightSpan).map :=
    fun h => inhabitedOptionFunctor_chi_not_surjective h.2
  have hNotBC : ¬ (∀ (E : inhabitedOptionFunctor.obj inhabitedOptionLeftSpan.W → Type)
        (v : inhabitedOptionFunctor.obj inhabitedOptionRightSpan.W),
      IsBijective (bcMap inhabitedOptionFunctor inhabitedOptionLeftSpan inhabitedOptionRightSpan E v)) :=
    fun hBC => hNotBij
      ((chi_bijective_iff_bc_all inhabitedOptionFunctor inhabitedOptionLeftSpan inhabitedOptionRightSpan).mpr hBC)
  have hNoSlice : ¬ LosslessGroupSlice natOrderedScale v4Dissipative v4Xor
      inhabitedOptionFunctor inhabitedOptionLeftSpan inhabitedOptionRightSpan :=
    fun hSlice => hNotBij hSlice.chi_bijective
  exact ⟨hNotBij, hNotBC, hNoSlice⟩

end BipolarOpenTower.GroupSlice
