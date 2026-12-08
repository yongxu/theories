import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.Kernel.FiniteCounting
import TransitionGluingSplit.IrreversibleMonoid

/-!
# TransitionGluingSplit.AntisymmetricProbe — Paired Opposite-Orientation Probes, Coarse Rigidity vs. Local Sensitivity, & Codimension Wall-Avoidance (`反偶破盲 / 维障绕墙`, `L1-discrete`, `0` axioms)

AI-written (Row `TGS1`, 9 December 2026). Pure `0`-axiom, `Init`-only mother structures (`0` axioms, `0` `propext`, `0` `Classical.choice`,
`0` `Quot.sound`, `0` `sorry`, `0` warnings).

Formalizes three coupled geometric-algebraic obstructions:
1. **Paired Opposite-Orientation Probes (`paired_probe_abelian_blind`,
   `paired_probe_commutator_separates`, `s3_mat2_paired_probe_witness`):**
   Over an arbitrary non-commutative involution monoid `G` and any abelian group target `A`,
   every linear/abelian homomorphism `φ : G → A` vanishes identically on paired opposite-orientation
   probes `mul g (inv g)` and antisymmetric commutator loops `commPair g h := (g*h)*(h*g)⁻¹`,
   inducing `Becoming.Kernel.Modal.FiberSplit`. Yet a quadratic/conjugacy-trace invariant
   (`QuadCommInvariant`) strictly separates non-commuting transition gluing `g*h ≠ h*g` from the
   identity. Witnessed concretely on `S₃` (non-trivial parity `sgn : S₃ → Z2` vs. 2D `GL₂(ℤ)`
   squared trace `trSq`).
2. **Global Coarse Rigidity vs. Local Perturbation Sensitivity (`coarse_rigidity_coexists_with_local_sensitivity`,
   `coarse_rigidity_blinds_local_diff`):**
   Reuses `Becoming.Kernel.Enriched.QuasiDist` and `Becoming.Kernel.Modal.Closed`/`FiberSplit` to
   prove that trace-rigid global invariants coexist with strictly positive local perturbation
   differentials, blinding every coarse-only observer.
3. **Combinatorial Codimension Barrier (`codim_one_wall_unavoidable`,
   `avoid_sparse_locus_of_card_lt`, `codim_three_explicit_detour`, `codim_three_box_avoidance`):**
   - Codimension `≤ 1` (`SignedWall`): discrete IVT forces every 1-step path crossing from
     negative to positive to hit the wall (`f (γ t) = 0`).
   - Codimension `≥ 3`: constructive pigeonhole avoidance via
     `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`, plus explicit 1-step grid
     detour in `ℤ × ℤ × ℤ` avoiding the codim-3 origin `(0, 0, 0)` between arbitrary off-locus
     endpoints, plus a `2×2×2` (`8`-perturbation) box avoiding any `7`-step bad locus.

What is not proved (`AGENTS.md` Rule 2): whether empirical gauge/skein-lasagna or learned
representations realize these algebraic/combinatorial structures on physical substrates.
-/

namespace TransitionGluingSplit.AntisymmetricProbe

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched
open Becoming.Kernel.FiniteCounting
open TransitionGluingSplit.IrreversibleMonoid

universe u v w

/-! ## 1. Paired Opposite-Orientation Probes vs. Non-Commutative Separation -/

/-- Monoid equipped with an orientation-reversing involution `inv` (no commutativity assumed). -/
structure InvolutionMonoid where
  G : Type u
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_inv : ∀ x, mul x (inv x) = one
  inv_mul : ∀ x, mul (inv x) x = one

/-- Commutative additive group target modeling abelian / linear homology readouts. -/
structure AbelianTarget where
  A : Type v
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero

/-- Linear / abelian homomorphism from an `InvolutionMonoid` to an `AbelianTarget`. -/
structure LinearHom (G : InvolutionMonoid) (A : AbelianTarget) where
  map : G.G → A.A
  map_one : map G.one = A.zero
  map_mul : ∀ x y, map (G.mul x y) = A.add (map x) (map y)
  map_inv : ∀ x, map (G.inv x) = A.neg (map x)

/-- Paired opposite-orientation commutator loop: compares forward gluing `g * h` against the
inverse of reversed-order gluing `h * g`. -/
def commPair (G : InvolutionMonoid) (g h : G.G) : G.G :=
  G.mul (G.mul g h) (G.inv (G.mul h g))

/-- **Linear/Abelian Blindness (`paired_probe_abelian_blind`):**
Every linear/abelian homomorphism `φ : G → A` vanishes identically on both direct
opposite-orientation pairs `g * inv g` and paired commutator loops `commPair g h`. -/
theorem paired_probe_abelian_blind {G : InvolutionMonoid} {A : AbelianTarget}
    (φ : LinearHom G A) (g h : G.G) :
    φ.map (G.mul g (G.inv g)) = A.zero ∧ φ.map (commPair G g h) = A.zero := by
  have hPair : φ.map (G.mul g (G.inv g)) = A.zero :=
    (congrArg φ.map (G.mul_inv g)).trans φ.map_one
  have hComm : φ.map (commPair G g h) = A.zero := by
    unfold commPair
    calc φ.map (G.mul (G.mul g h) (G.inv (G.mul h g)))
        = A.add (φ.map (G.mul g h)) (φ.map (G.inv (G.mul h g))) := φ.map_mul _ _
      _ = A.add (A.add (φ.map g) (φ.map h)) (A.neg (A.add (φ.map h) (φ.map g))) :=
          congrArg (fun t => A.add t (φ.map (G.inv (G.mul h g)))) (φ.map_mul g h) |>.trans
            (congrArg (A.add (A.add (φ.map g) (φ.map h)))
              ((φ.map_inv (G.mul h g)).trans (congrArg A.neg (φ.map_mul h g))))
      _ = A.add (A.add (φ.map g) (φ.map h)) (A.neg (A.add (φ.map g) (φ.map h))) :=
          congrArg (fun t => A.add (A.add (φ.map g) (φ.map h)) (A.neg t)) (A.add_comm (φ.map h) (φ.map g))
      _ = A.zero := A.add_neg _
  exact ⟨hPair, hComm⟩

/-- Quadratic / conjugacy-trace invariant over a `PosScale V` detecting non-commutativity. -/
structure QuadCommInvariant (G : InvolutionMonoid) (V : Type w) (P : PosScale V) where
  inv : G.G → V
  inv_one : inv G.one = P.scale.zero
  sep_comm : ∀ g h, G.mul g h ≠ G.mul h g → P.Pos (inv (commPair G g h))

/-- **Non-Commutative Commutator Separation (`paired_probe_commutator_separates`):**
Whenever `g * h ≠ h * g` in `G`:
1. `commPair G g h ≠ G.one`;
2. Every `LinearHom φ : G → A` merges `commPair G g h` and `G.one` (`φ.map (commPair G g h) = φ.map G.one`),
   triggering `Becoming.Kernel.Modal.FiberSplit` against `fun x => x = G.one`;
3. Yet any `QuadCommInvariant` strictly separates `commPair G g h` (`Pos`) from `G.one` (`P.scale.zero`). -/
theorem paired_probe_commutator_separates {G : InvolutionMonoid} {A : AbelianTarget}
    {V : Type w} {P : PosScale V}
    (Q : QuadCommInvariant G V P) (φ : LinearHom G A)
    {g h : G.G} (hNonComm : G.mul g h ≠ G.mul h g) :
    commPair G g h ≠ G.one ∧
    φ.map (commPair G g h) = φ.map G.one ∧
    FiberSplit φ.map (fun x => x = G.one) ∧
    P.Pos (Q.inv (commPair G g h)) ∧
    Q.inv (commPair G g h) ≠ Q.inv G.one := by
  have hQuadPos : P.Pos (Q.inv (commPair G g h)) := Q.sep_comm g h hNonComm
  have hNeOne : commPair G g h ≠ G.one := fun hEq =>
    P.not_pos_zero (Eq.subst (motive := P.Pos) Q.inv_one (Eq.subst (motive := fun t => P.Pos (Q.inv t)) hEq hQuadPos))
  have hLinZero : φ.map (commPair G g h) = φ.map G.one :=
    (paired_probe_abelian_blind φ g h).2.trans φ.map_one.symm
  have hSplit : FiberSplit φ.map (fun x => x = G.one) :=
    ⟨G.one, commPair G g h, hLinZero.symm, rfl, hNeOne⟩
  have hQuadNe : Q.inv (commPair G g h) ≠ Q.inv G.one := fun hEq =>
    P.not_pos_zero (Eq.subst (motive := P.Pos) Q.inv_one (Eq.subst (motive := P.Pos) hEq hQuadPos))
  exact ⟨hNeOne, hLinZero, hSplit, hQuadPos, hQuadNe⟩

/-! ### Non-Trivial Finite Witness: `S₃` with Parity `sgn : S₃ → Z2` and 2D `GL₂(ℤ)` Squared Trace -/

/-- Six elements of the symmetric group `S₃`: `e` (id), `r1` ((0 1 2)), `r2` ((0 2 1)),
`s0` ((1 2)), `s1` ((0 2)), `s2` ((0 1)). -/
inductive S3 where
  | e | r1 | r2 | s0 | s1 | s2

def s3Mul : S3 → S3 → S3
  | .e, y => y
  | x, .e => x
  | .r1, .r1 => .r2 | .r1, .r2 => .e | .r1, .s0 => .s2 | .r1, .s1 => .s0 | .r1, .s2 => .s1
  | .r2, .r1 => .e  | .r2, .r2 => .r1 | .r2, .s0 => .s1 | .r2, .s1 => .s2 | .r2, .s2 => .s0
  | .s0, .r1 => .s1 | .s0, .r2 => .s2 | .s0, .s0 => .e  | .s0, .s1 => .r1 | .s0, .s2 => .r2
  | .s1, .r1 => .s2 | .s1, .r2 => .s0 | .s1, .s0 => .r2 | .s1, .s1 => .e  | .s1, .s2 => .r1
  | .s2, .r1 => .s0 | .s2, .r2 => .s1 | .s2, .s0 => .r1 | .s2, .s1 => .r2 | .s2, .s2 => .e

def s3Inv : S3 → S3
  | .e => .e | .r1 => .r2 | .r2 => .r1 | .s0 => .s0 | .s1 => .s1 | .s2 => .s2

theorem s3Mul_assoc : ∀ x y z : S3, s3Mul (s3Mul x y) z = s3Mul x (s3Mul y z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> rfl

theorem s3One_mul (x : S3) : s3Mul .e x = x := rfl
theorem s3Mul_one (x : S3) : s3Mul x .e = x := by cases x <;> rfl
theorem s3Mul_inv (x : S3) : s3Mul x (s3Inv x) = .e := by cases x <;> rfl
theorem s3Inv_mul (x : S3) : s3Mul (s3Inv x) x = .e := by cases x <;> rfl

def s3Monoid : InvolutionMonoid where
  G := S3
  one := .e
  mul := s3Mul
  inv := s3Inv
  mul_assoc := s3Mul_assoc
  one_mul := s3One_mul
  mul_one := s3Mul_one
  mul_inv := s3Mul_inv
  inv_mul := s3Inv_mul

/-- Cyclic 2-element abelian group `ℤ/2ℤ` for the sign homomorphism. -/
def z2Add : Bool → Bool → Bool
  | false, b => b
  | true, false => true
  | true, true => false

def z2Abelian : AbelianTarget where
  A := Bool
  zero := false
  add := z2Add
  neg b := b
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  zero_add _ := rfl
  add_neg x := by cases x <;> rfl

/-- Non-trivial parity homomorphism `sgn : S₃ → ℤ/2ℤ`. -/
def s3Sgn : S3 → Bool
  | .e => false | .r1 => false | .r2 => false
  | .s0 => true | .s1 => true | .s2 => true

def s3SgnHom : LinearHom s3Monoid z2Abelian where
  map := s3Sgn
  map_one := rfl
  map_mul x y := by cases x <;> cases y <;> rfl
  map_inv x := by cases x <;> rfl

/-- 2×2 integer matrix `[[a11, a12], [a21, a22]]`. -/
structure Mat2Int where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

def mat2Mul (m n : Mat2Int) : Mat2Int where
  a11 := m.a11 * n.a11 + m.a12 * n.a21
  a12 := m.a11 * n.a12 + m.a12 * n.a22
  a21 := m.a21 * n.a11 + m.a22 * n.a21
  a22 := m.a21 * n.a12 + m.a22 * n.a22

/-- Squared trace invariant `t(M) = (tr M)²`. -/
def mat2TrSq (m : Mat2Int) : Int :=
  (m.a11 + m.a22) * (m.a11 + m.a22)

/-- Standard 2D irreducible representation `ρ : S₃ → GL₂(ℤ)` sending `r1 ↦ [[0,-1],[1,-1]]`,
`s0 ↦ [[0,1],[1,0]]`. -/
def s3Rep : S3 → Mat2Int
  | .e  => ⟨1, 0, 0, 1⟩
  | .r1 => ⟨0, -1, 1, -1⟩
  | .r2 => ⟨-1, 1, -1, 0⟩
  | .s0 => ⟨0, 1, 1, 0⟩
  | .s1 => ⟨-1, 1, 0, 1⟩
  | .s2 => ⟨1, 0, 1, -1⟩

/-- Squared-trace shift defect `|trSq(I) - trSq(ρ(g))|`: `0` on `e` (where `trSq(I) = 4`),
strictly positive (`3`) on 3-cycles `r1, r2` (where `trSq = 1`), and `4` on reflections (`trSq = 0`). -/
def s3TrSqDefect (g : S3) : Nat :=
  Int.natAbs (4 - mat2TrSq (s3Rep g))

def s3QuadInvariant : QuadCommInvariant s3Monoid Nat natPosScale where
  inv := s3TrSqDefect
  inv_one := rfl
  sep_comm g h hNe := by
    cases g <;> cases h
    all_goals
      first
      | exact absurd rfl hNe
      | exact Nat.zero_lt_succ _

/-- **Non-Trivial Matrix/Group Witness (`s3_mat2_paired_probe_witness`):**
In `S₃` with non-trivial parity `s3SgnHom` and 2D `GL₂(ℤ)` representation `s3Rep`:
1. `commPair s3Monoid .s0 .r1 = .r1 ≠ .e`;
2. `s3SgnHom.map (commPair s3Monoid .s0 .r1) = false = s3SgnHom.map .e` (abelian parity blind!);
3. Yet `trSq(s3Rep .r1) = 1 ≠ 4 = trSq(s3Rep .e)`, giving `s3TrSqDefect (commPair .s0 .r1) = 3 > 0`! -/
theorem s3_mat2_paired_probe_witness :
    commPair s3Monoid .s0 .r1 = .r1 ∧
    commPair s3Monoid .s0 .r1 ≠ .e ∧
    s3SgnHom.map (commPair s3Monoid .s0 .r1) = s3SgnHom.map .e ∧
    mat2TrSq (s3Rep (commPair s3Monoid .s0 .r1)) = 1 ∧
    mat2TrSq (s3Rep .e) = 4 ∧
    0 < s3TrSqDefect (commPair s3Monoid .s0 .r1) := by
  have hNonComm : s3Monoid.mul .s0 .r1 ≠ s3Monoid.mul .r1 .s0 := fun h => nomatch h
  have hMain := paired_probe_commutator_separates s3QuadInvariant s3SgnHom hNonComm
  exact ⟨rfl, hMain.1, hMain.2.1, rfl, rfl, hMain.2.2.2.1⟩

/-! ## 2. Global Coarse Rigidity vs. Local Perturbation Sensitivity -/

/-- Open system carrying a `QuasiDist` local perturbation metric and a coarse invariant `coarseInv`. -/
structure CoarseSensitiveSystem (V : Type w) (P : PosScale V) where
  S : Type u
  Coarse : Type v
  step : S → S → Prop
  coarseInv : S → Coarse
  dist : QuasiDist P.scale S

/-- `coarseInv` is globally rigid under `step` when every step preserves `coarseInv`. -/
def CoarseRigid {V : Type w} {P : PosScale V} (C : CoarseSensitiveSystem V P) : Prop :=
  ∀ s s', C.step s s' → C.coarseInv s = C.coarseInv s'

/-- `C` is locally sensitive when some `step` induces strictly positive `QuasiDist` shift. -/
def LocallySensitive {V : Type w} {P : PosScale V} (C : CoarseSensitiveSystem V P) : Prop :=
  ∃ s s', C.step s s' ∧ P.Pos (C.dist.d s s')

/-- **Coarse Rigidity vs. Local Sensitivity (`coarse_rigidity_coexists_with_local_sensitivity`):**
Whenever `CoarseRigid C` and `LocallySensitive C` coexist:
1. Every `coarseInv`-level set `{ t | C.coarseInv t = c }` is `Becoming.Kernel.Modal.Closed C.step`,
   and `coarseInv` is invariant along every multi-step `Generative.Trace`;
2. Yet there exist `s, s'` with `C.coarseInv s = C.coarseInv s'` and `P.Pos (C.dist.d s s')`,
   inducing `Becoming.Kernel.Modal.FiberSplit C.coarseInv (fun t => P.Pos (C.dist.d s t))` so
   no coarse-only readout can detect local perturbations! -/
theorem coarse_rigidity_coexists_with_local_sensitivity {V : Type w} {P : PosScale V}
    (C : CoarseSensitiveSystem V P)
    (hRigid : CoarseRigid C) (hSens : LocallySensitive C) :
    (∀ c : C.Coarse, Closed C.step (fun t => C.coarseInv t = c)) ∧
    (∀ (s t : C.S) (as : List Unit),
      Trace (⟨fun a _ b => C.step a b⟩ : Process C.S Unit) s as t → C.coarseInv s = C.coarseInv t) ∧
    (∃ s s' : C.S,
      C.coarseInv s = C.coarseInv s' ∧
      P.Pos (C.dist.d s s') ∧
      FiberSplit C.coarseInv (fun t => P.Pos (C.dist.d s t))) := by
  have hClosed : ∀ c : C.Coarse, Closed C.step (fun t => C.coarseInv t = c) :=
    fun c s hs s' hStep => (hRigid s s' hStep).symm.trans hs
  have hTrace : ∀ (s t : C.S) (as : List Unit),
      Trace (⟨fun a _ b => C.step a b⟩ : Process C.S Unit) s as t → C.coarseInv s = C.coarseInv t := by
    intro s t as hTr
    induction hTr with
    | nil _ => rfl
    | cons hStep _ ih => exact (hRigid _ _ hStep).trans ih
  refine ⟨hClosed, hTrace, ?_⟩
  match hSens with
  | ⟨s, s', hStep, hPos⟩ =>
    have hEqCoarse : C.coarseInv s = C.coarseInv s' := hRigid s s' hStep
    have hNotSelf : ¬ P.Pos (C.dist.d s s) := fun hP =>
      P.not_pos_zero (Eq.subst (motive := P.Pos) (C.dist.refl s) hP)
    exact ⟨s, s', hEqCoarse, hPos, ⟨s', s, hEqCoarse.symm, hPos, hNotSelf⟩⟩

/-- Concrete 6-state witness on `S₃ × Nat` (e.g., `S₃` orientation + local parameter `k : Nat`):
flipping local parameter `k → k + 1` leaves the coarse parity `s3Sgn` rigidly invariant while
producing local perturbation differential `1 > 0`. -/
def s3CoarseSensitiveWitness : CoarseSensitiveSystem Nat natPosScale where
  S := S3 × Nat
  Coarse := Bool
  step a b := s3Sgn a.1 = s3Sgn b.1 ∧ (a.2 + 1 = b.2 ∨ a.2 = b.2)
  coarseInv a := s3Sgn a.1
  dist :=
    { d a b := (a.2 - b.2) + (b.2 - a.2)
      refl a := by
        have h := Becoming.sub_eq_zero_of_le (Nat.le_refl a.2)
        exact (congrArg (· + (a.2 - a.2)) h).trans ((Nat.zero_add _).trans h)
      tri a b c := by
        -- Use `Nat` abs-diff triangle inequality via `Nat.le_or_ge`
        match Nat.le_or_ge a.2 b.2, Nat.le_or_ge b.2 c.2, Nat.le_or_ge a.2 c.2 with
        | .inl hab, .inl hbc, .inl hac =>
          have h1 : (a.2 - c.2) + (c.2 - a.2) = c.2 - a.2 :=
            (congrArg (· + (c.2 - a.2)) (sub_eq_zero_of_le hac)).trans (Nat.zero_add _)
          have h2 : (a.2 - b.2) + (b.2 - a.2) = b.2 - a.2 :=
            (congrArg (· + (b.2 - a.2)) (sub_eq_zero_of_le hab)).trans (Nat.zero_add _)
          have h3 : (b.2 - c.2) + (c.2 - b.2) = c.2 - b.2 :=
            (congrArg (· + (c.2 - b.2)) (sub_eq_zero_of_le hbc)).trans (Nat.zero_add _)
          have hSum : c.2 - a.2 = (b.2 - a.2) + (c.2 - b.2) := by
            apply add_right_cancel a.2
            calc (c.2 - a.2) + a.2 = a.2 + (c.2 - a.2) := Nat.add_comm _ _
              _ = c.2 := add_sub_of_le hac
              _ = b.2 + (c.2 - b.2) := (add_sub_of_le hbc).symm
              _ = (a.2 + (b.2 - a.2)) + (c.2 - b.2) := congrArg (· + (c.2 - b.2)) (add_sub_of_le hab).symm
              _ = ((b.2 - a.2) + a.2) + (c.2 - b.2) := congrArg (· + (c.2 - b.2)) (Nat.add_comm _ _)
              _ = ((b.2 - a.2) + (c.2 - b.2)) + a.2 := Nat.add_right_comm _ _ _
          exact Nat.le_of_eq (h1.trans (hSum.trans (congrArg₂Add h2.symm h3.symm)))
        | .inl hab, .inl hbc, .inr hca =>
          have hEq := Nat.le_antisymm (Nat.le_trans hab hbc) hca
          have h1 : (a.2 - c.2) + (c.2 - a.2) = 0 :=
            ((congrArg (· + (c.2 - a.2)) (sub_eq_zero_of_le (Nat.le_of_eq hEq))).trans
              (Nat.zero_add _)).trans (sub_eq_zero_of_le (Nat.le_of_eq hEq.symm))
          exact Nat.le_trans (Nat.le_of_eq h1) (Nat.zero_le _)
        | .inr hba, .inr hcb, .inr hca =>
          have h1 : (a.2 - c.2) + (c.2 - a.2) = a.2 - c.2 :=
            congrArg ((a.2 - c.2) + ·) (sub_eq_zero_of_le hca)
          have h2 : (a.2 - b.2) + (b.2 - a.2) = a.2 - b.2 :=
            congrArg ((a.2 - b.2) + ·) (sub_eq_zero_of_le hba)
          have h3 : (b.2 - c.2) + (c.2 - b.2) = b.2 - c.2 :=
            congrArg ((b.2 - c.2) + ·) (sub_eq_zero_of_le hcb)
          have hSum : a.2 - c.2 = (a.2 - b.2) + (b.2 - c.2) := by
            apply add_right_cancel c.2
            calc (a.2 - c.2) + c.2 = c.2 + (a.2 - c.2) := Nat.add_comm _ _
              _ = a.2 := add_sub_of_le hca
              _ = b.2 + (a.2 - b.2) := (add_sub_of_le hba).symm
              _ = (c.2 + (b.2 - c.2)) + (a.2 - b.2) := congrArg (· + (a.2 - b.2)) (add_sub_of_le hcb).symm
              _ = (c.2 + (a.2 - b.2)) + (b.2 - c.2) := Nat.add_right_comm _ _ _
              _ = ((a.2 - b.2) + c.2) + (b.2 - c.2) := congrArg (· + (b.2 - c.2)) (Nat.add_comm _ _)
              _ = ((a.2 - b.2) + (b.2 - c.2)) + c.2 := Nat.add_right_comm _ _ _
          exact Nat.le_of_eq (h1.trans (hSum.trans (congrArg₂Add h2.symm h3.symm)))
        | .inr hba, .inr hcb, .inl hac =>
          have hEq := Nat.le_antisymm hac (Nat.le_trans hcb hba)
          have h1 : (a.2 - c.2) + (c.2 - a.2) = 0 :=
            ((congrArg (· + (c.2 - a.2)) (sub_eq_zero_of_le (Nat.le_of_eq hEq))).trans
              (Nat.zero_add _)).trans (sub_eq_zero_of_le (Nat.le_of_eq hEq.symm))
          exact Nat.le_trans (Nat.le_of_eq h1) (Nat.zero_le _)
        | .inl hab, .inr hcb, .inl hac =>
          -- `a ≤ b`, `c ≤ b`, `a ≤ c` ⇒ `c - a ≤ b - a`
          have h1 : (a.2 - c.2) + (c.2 - a.2) = c.2 - a.2 :=
            (congrArg (· + (c.2 - a.2)) (sub_eq_zero_of_le hac)).trans (Nat.zero_add _)
          have h2 : (a.2 - b.2) + (b.2 - a.2) = b.2 - a.2 :=
            (congrArg (· + (b.2 - a.2)) (sub_eq_zero_of_le hab)).trans (Nat.zero_add _)
          have hLe : c.2 - a.2 ≤ b.2 - a.2 :=
            le_of_add_le_add_right a.2 (by
              calc (c.2 - a.2) + a.2 = a.2 + (c.2 - a.2) := Nat.add_comm _ _
                _ = c.2 := add_sub_of_le hac
                _ ≤ b.2 := hcb
                _ = a.2 + (b.2 - a.2) := (add_sub_of_le hab).symm
                _ = (b.2 - a.2) + a.2 := Nat.add_comm _ _)
          exact Nat.le_trans (Nat.le_of_eq h1)
            (Nat.le_trans hLe (Nat.le_trans (Nat.le_of_eq h2.symm) (Nat.le_add_right _ _)))
        | .inl hab, .inr hcb, .inr hca =>
          -- `a ≤ b`, `c ≤ b`, `c ≤ a` ⇒ `a - c ≤ b - c`
          have h1 : (a.2 - c.2) + (c.2 - a.2) = a.2 - c.2 :=
            congrArg ((a.2 - c.2) + ·) (sub_eq_zero_of_le hca)
          have h3 : (b.2 - c.2) + (c.2 - b.2) = b.2 - c.2 :=
            congrArg ((b.2 - c.2) + ·) (sub_eq_zero_of_le hcb)
          have hLe : a.2 - c.2 ≤ b.2 - c.2 :=
            le_of_add_le_add_right c.2 (by
              calc (a.2 - c.2) + c.2 = c.2 + (a.2 - c.2) := Nat.add_comm _ _
                _ = a.2 := add_sub_of_le hca
                _ ≤ b.2 := hab
                _ = c.2 + (b.2 - c.2) := (add_sub_of_le hcb).symm
                _ = (b.2 - c.2) + c.2 := Nat.add_comm _ _)
          exact Nat.le_trans (Nat.le_of_eq h1)
            (Nat.le_trans hLe (Nat.le_trans (Nat.le_of_eq h3.symm) (Nat.le_add_left _ _)))
        | .inr hba, .inl hbc, .inl hac =>
          -- `b ≤ a`, `b ≤ c`, `a ≤ c` ⇒ `c - a ≤ c - b`
          have h1 : (a.2 - c.2) + (c.2 - a.2) = c.2 - a.2 :=
            (congrArg (· + (c.2 - a.2)) (sub_eq_zero_of_le hac)).trans (Nat.zero_add _)
          have h3 : (b.2 - c.2) + (c.2 - b.2) = c.2 - b.2 :=
            (congrArg (· + (c.2 - b.2)) (sub_eq_zero_of_le hbc)).trans (Nat.zero_add _)
          have hLe : c.2 - a.2 ≤ c.2 - b.2 :=
            le_of_add_le_add_right a.2 (by
              calc (c.2 - a.2) + a.2 = a.2 + (c.2 - a.2) := Nat.add_comm _ _
                _ = c.2 := add_sub_of_le hac
                _ = b.2 + (c.2 - b.2) := (add_sub_of_le hbc).symm
                _ = (c.2 - b.2) + b.2 := Nat.add_comm _ _
                _ ≤ (c.2 - b.2) + a.2 := Nat.add_le_add_left hba _)
          exact Nat.le_trans (Nat.le_of_eq h1)
            (Nat.le_trans hLe (Nat.le_trans (Nat.le_of_eq h3.symm) (Nat.le_add_left _ _)))
        | .inr hba, .inl hbc, .inr hca =>
          -- `b ≤ a`, `b ≤ c`, `c ≤ a` ⇒ `a - c ≤ a - b`
          have h1 : (a.2 - c.2) + (c.2 - a.2) = a.2 - c.2 :=
            congrArg ((a.2 - c.2) + ·) (sub_eq_zero_of_le hca)
          have h2 : (a.2 - b.2) + (b.2 - a.2) = a.2 - b.2 :=
            congrArg ((a.2 - b.2) + ·) (sub_eq_zero_of_le hba)
          have hLe : a.2 - c.2 ≤ a.2 - b.2 :=
            le_of_add_le_add_right c.2 (by
              calc (a.2 - c.2) + c.2 = c.2 + (a.2 - c.2) := Nat.add_comm _ _
                _ = a.2 := add_sub_of_le hca
                _ = b.2 + (a.2 - b.2) := (add_sub_of_le hba).symm
                _ = (a.2 - b.2) + b.2 := Nat.add_comm _ _
                _ ≤ (a.2 - b.2) + c.2 := Nat.add_le_add_left hbc _)
          exact Nat.le_trans (Nat.le_of_eq h1)
            (Nat.le_trans hLe (Nat.le_trans (Nat.le_of_eq h2.symm) (Nat.le_add_right _ _))) }
where
  congrArg₂Add {x₁ x₂ y₁ y₂ : Nat} (hx : x₁ = x₂) (hy : y₁ = y₂) : x₁ + y₁ = x₂ + y₂ :=
    (congrArg (· + y₁) hx).trans (congrArg (x₂ + ·) hy)

theorem s3_coarse_rigid_local_sensitive_witness :
    FiberSplit s3CoarseSensitiveWitness.coarseInv
      (fun t => 0 < s3CoarseSensitiveWitness.dist.d (S3.r1, 0) t) ∧
    (∀ (s t : S3 × Nat) (as : List Unit),
      Trace (⟨fun a _ b => s3CoarseSensitiveWitness.step a b⟩ : Process (S3 × Nat) Unit) s as t →
      s3Sgn s.1 = s3Sgn t.1) := by
  have hMain := coarse_rigidity_coexists_with_local_sensitivity s3CoarseSensitiveWitness
    (fun _ _ h => h.1)
    ⟨(S3.r1, 0), (S3.r1, 1), ⟨rfl, .inl rfl⟩, Nat.zero_lt_one⟩
  match hMain with
  | ⟨_, hTr, _, _, _, _, hSplit⟩ =>
    -- Also directly witness the split from `(S3.r1, 0)` and `(S3.r1, 1)`
    have _ := hSplit
    exact ⟨⟨(S3.r1, 1), (S3.r1, 0), rfl, Nat.zero_lt_one, Nat.not_lt_zero 0⟩, hTr⟩

/-! ## 3. Combinatorial Codimension Barrier (`codim ≤ 1` vs. `codim ≥ 3`) -/

/-- Abstract codimension-1 signed wall structure (`neg`, `onWall`, `pos`) with no 1-step jump
directly from `neg` to `pos`. -/
structure SignedWall (S : Type u) where
  neg : S → Prop
  onWall : S → Prop
  pos : S → Prop
  trichotomy : ∀ s, neg s ∨ onWall s ∨ pos s
  disjoint_pos_neg : ∀ s, pos s → ¬ neg s
  disjoint_pos_wall : ∀ s, pos s → ¬ onWall s

/-- **Codimension-1 Wall-Crossing Theorem (`codim_one_wall_unavoidable`):**
Every 1-step path `γ : Nat → S` starting on the `neg` side (`W.neg (γ 0)`), ending on the `pos`
side (`W.pos (γ T)`), and obeying the 1-step continuity bound `∀ t, W.neg (γ t) → ¬ W.pos (γ (t + 1))`
MUST hit the codimension-1 wall (`∃ t, t < T ∧ W.onWall (γ t)`). -/
theorem codim_one_wall_unavoidable {S : Type u} (W : SignedWall S) (γ : Nat → S)
    (hNoJump : ∀ t, W.neg (γ t) → ¬ W.pos (γ (t + 1))) :
    ∀ T : Nat, W.neg (γ 0) → W.pos (γ T) → ∃ t, t < T ∧ W.onWall (γ t)
  | 0, hNeg0, hPos0 => False.elim (W.disjoint_pos_neg (γ 0) hPos0 hNeg0)
  | T + 1, hNeg0, hPosSucc =>
    match W.trichotomy (γ T) with
    | .inl hNegT => False.elim (hNoJump T hNegT hPosSucc)
    | .inr (.inl hWallT) => ⟨T, Nat.lt_succ_self T, hWallT⟩
    | .inr (.inr hPosT) =>
      match codim_one_wall_unavoidable W γ hNoJump T hNeg0 hPosT with
      | ⟨t, ht, hWall⟩ => ⟨t, Nat.lt_trans ht (Nat.lt_succ_self T), hWall⟩

/-- Constructive search for a path-step `t ∈ steps` where `Bad t a` holds, or proof that `a`
avoids `Bad` across all of `steps`. -/
def findBadStep {Alt : Type u} (Bad : Nat → Alt → Prop)
    (decBad : ∀ t a, Decidable (Bad t a)) (a : Alt) :
    ∀ steps : List Nat,
      Sum { t : Nat // t ∈ steps ∧ Bad t a } (PLift (∀ t, t ∈ steps → ¬ Bad t a))
  | [] => .inr ⟨fun _ ht => nomatch ht⟩
  | t :: rest =>
    match decBad t a with
    | isTrue hBad => .inl ⟨t, .head rest, hBad⟩
    | isFalse hNo =>
      match findBadStep Bad decBad a rest with
      | .inl ⟨t', ht', hBad'⟩ => .inl ⟨t', .tail t ht', hBad'⟩
      | .inr ⟨hRest⟩ => .inr ⟨fun s hs hBs =>
          match mem_cons_cases hs with
          | .inl hst => hNo (Eq.subst (motive := fun z => Bad z a) hst hBs)
          | .inr hMem => hRest s hMem hBs⟩

/-- Constructive search over `alts : List Alt` for an avoiding perturbation `a ∈ alts`,
or a proof that every `a ∈ alts` has a witness step in `steps`. -/
def findAvoidingAlt {Alt : Type u} (Bad : Nat → Alt → Prop)
    (decBad : ∀ t a, Decidable (Bad t a)) (steps : List Nat) :
    ∀ alts : List Alt,
      Sum { a : Alt // a ∈ alts ∧ ∀ t, t ∈ steps → ¬ Bad t a }
          (PLift (∀ a, a ∈ alts → ∃ t, t ∈ steps ∧ Bad t a))
  | [] => .inr ⟨fun _ ha => nomatch ha⟩
  | a :: rest =>
    match findBadStep Bad decBad a steps with
    | .inr ⟨hAvoid⟩ => .inl ⟨a, .head rest, hAvoid⟩
    | .inl ⟨t, ht, hBad⟩ =>
      match findAvoidingAlt Bad decBad steps rest with
      | .inl ⟨a', ha', hAvoid'⟩ => .inl ⟨a', .tail a ha', hAvoid'⟩
      | .inr ⟨hRest⟩ => .inr ⟨fun x hx =>
          match mem_cons_cases hx with
          | .inl hxa => ⟨t, ht, Eq.subst (motive := fun z => Bad t z) hxa.symm hBad⟩
          | .inr hMem => hRest x hMem⟩

def badStepOf {Alt : Type u} (Bad : Nat → Alt → Prop)
    (decBad : ∀ t a, Decidable (Bad t a)) (steps : List Nat) (a : Alt) : Nat :=
  match findBadStep Bad decBad a steps with
  | .inl ⟨t, _, _⟩ => t
  | .inr _ => 0

theorem badStepOf_spec {Alt : Type u} (Bad : Nat → Alt → Prop)
    (decBad : ∀ t a, Decidable (Bad t a)) (steps : List Nat) (a : Alt)
    (hHit : ∃ t, t ∈ steps ∧ Bad t a) :
    badStepOf Bad decBad steps a ∈ steps ∧ Bad (badStepOf Bad decBad steps a) a := by
  unfold badStepOf
  match hRes : findBadStep Bad decBad a steps with
  | .inl ⟨t, ht, hBt⟩ => exact ⟨ht, hBt⟩
  | .inr ⟨hAv⟩ =>
    match hHit with
    | ⟨t, ht, hBt⟩ => exact False.elim (hAv t ht hBt)

/-- **Abstract Pigeonhole Transversality (`avoid_sparse_locus_of_card_lt`):**
Folded onto `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`: whenever `alts`
is duplicate-free (`Distinct alts`), each step `t ∈ steps` hits at most one perturbation `hit t`,
and `steps.length < alts.length`, there constructively exists `a ∈ alts` avoiding `Bad t a`
for EVERY `t ∈ steps`. -/
theorem avoid_sparse_locus_of_card_lt {Alt : Type}
    {alts : List Alt} {steps : List Nat} (hDist : Distinct alts)
    (Bad : Nat → Alt → Prop) (decBad : ∀ t a, Decidable (Bad t a))
    (hit : Nat → Alt)
    (hSparse : ∀ t a, t ∈ steps → Bad t a → a = hit t)
    (hCard : steps.length < alts.length) :
    ∃ a : Alt, a ∈ alts ∧ ∀ t, t ∈ steps → ¬ Bad t a :=
  match findAvoidingAlt Bad decBad steps alts with
  | .inl ⟨a, ha, hAvoid⟩ => ⟨a, ha, hAvoid⟩
  | .inr ⟨hAllBad⟩ =>
    have hSpec := fun a ha => badStepOf_spec Bad decBad steps a (hAllBad a ha)
    False.elim (no_injective_into_shorter_list hDist (badStepOf Bad decBad steps)
      (fun a ha => (hSpec a ha).1)
      (fun a₁ a₂ ha₁ ha₂ hEq =>
        have hb₁ := hSparse (badStepOf Bad decBad steps a₁) a₁ (hSpec a₁ ha₁).1 (hSpec a₁ ha₁).2
        have hb₂ := hSparse (badStepOf Bad decBad steps a₂) a₂ (hSpec a₂ ha₂).1 (hSpec a₂ ha₂).2
        hb₁.trans ((congrArg hit hEq).trans hb₂.symm))
      hCard)

/-! ### Explicit 1-Step Codimension-3 Detour in `ℤ × ℤ × ℤ` and `2×2×2` Box Avoidance -/

/-- Codimension-3 degenerate locus in `Int × Int × Int`: origin `(0, 0, 0)`. -/
def Locus3 (p : Int × Int × Int) : Prop :=
  p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0

/-- 1-step axis-aligned grid adjacency in `Int × Int × Int`. -/
def GridStep3 (p q : Int × Int × Int) : Prop :=
  ((q.1 = p.1 + 1 ∨ q.1 + 1 = p.1) ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2) ∨
  (q.1 = p.1 ∧ (q.2.1 = p.2.1 + 1 ∨ q.2.1 + 1 = p.2.1) ∧ q.2.2 = p.2.2) ∨
  (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ (q.2.2 = p.2.2 + 1 ∨ q.2.2 + 1 = p.2.2))

/-- Validated 1-step path avoiding `Locus3` everywhere. -/
inductive OffLocusPath3 : Int × Int × Int → Int × Int × Int → Prop where
  | refl (p : Int × Int × Int) : ¬ Locus3 p → OffLocusPath3 p p
  | step {p m q : Int × Int × Int} :
      ¬ Locus3 p → GridStep3 p m → OffLocusPath3 m q → OffLocusPath3 p q

theorem OffLocusPath3.trans {p m q : Int × Int × Int}
    (h₁ : OffLocusPath3 p m) (h₂ : OffLocusPath3 m q) : OffLocusPath3 p q := by
  induction h₁ with
  | refl _ _ => exact h₂
  | step hNot hSt _ ih => exact .step hNot hSt (ih h₂)

/-- Constructive `+1` and `-1` on `Int` without `Int.add` axiom leaks. -/
def intStepUp : Int → Int
  | .ofNat n => .ofNat (n + 1)
  | .negSucc 0 => .ofNat 0
  | .negSucc (n + 1) => .negSucc n

def intStepDown : Int → Int
  | .ofNat 0 => .negSucc 0
  | .ofNat (n + 1) => .ofNat n
  | .negSucc n => .negSucc (n + 1)

theorem intStepUp_eq_add_one : ∀ x : Int, intStepUp x = x + 1
  | .ofNat _ => rfl
  | .negSucc 0 => rfl
  | .negSucc (n + 1) => by
    change Int.negSucc n = Int.subNatNat 1 (n + 2)
    unfold Int.subNatNat
    have hSub : (n + 2) - 1 = n + 1 := Nat.succ_sub_one (n + 1)
    change Int.negSucc n = match (n + 2) - 1 with | 0 => Int.ofNat (1 - (n + 2)) | k + 1 => Int.negSucc k
    rw [hSub]

theorem intStepDown_add_one : ∀ x : Int, intStepDown x + 1 = x
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc n => by
    change Int.subNatNat 1 (n + 2) = Int.negSucc n
    unfold Int.subNatNat
    have hSub : (n + 2) - 1 = n + 1 := Nat.succ_sub_one (n + 1)
    change (match (n + 2) - 1 with | 0 => Int.ofNat (1 - (n + 2)) | k + 1 => Int.negSucc k) = Int.negSucc n
    rw [hSub]

def intIterUp : Nat → Int → Int
  | 0, x => x
  | n + 1, x => intIterUp n (intStepUp x)

def intIterDown : Nat → Int → Int
  | 0, x => x
  | n + 1, x => intIterDown n (intStepDown x)

theorem intIterUp_ofNat : ∀ (d m : Nat), intIterUp d (Int.ofNat m) = Int.ofNat (m + d)
  | 0, _ => rfl
  | d + 1, m => (intIterUp_ofNat d (m + 1)).trans (congrArg Int.ofNat ((Nat.succ_add m d).trans (Nat.add_succ m d).symm))

theorem intIterDown_negSucc : ∀ (d m : Nat), intIterDown d (Int.negSucc m) = Int.negSucc (m + d)
  | 0, _ => rfl
  | d + 1, m => (intIterDown_negSucc d (m + 1)).trans (congrArg Int.negSucc ((Nat.succ_add m d).trans (Nat.add_succ m d).symm))

theorem intIterDown_ofNat_to_zero : ∀ m : Nat, intIterDown m (Int.ofNat m) = Int.ofNat 0
  | 0 => rfl
  | m + 1 => intIterDown_ofNat_to_zero m

theorem intIterDown_ofNat_le : ∀ (d k : Nat), intIterDown d (Int.ofNat (k + d)) = Int.ofNat k
  | 0, _ => rfl
  | d + 1, k =>
    have hEq : k + (d + 1) = (k + d) + 1 := (Nat.add_assoc k d 1).symm
    (congrArg (fun t => intIterDown (d + 1) (Int.ofNat t)) hEq).trans (intIterDown_ofNat_le d k)

theorem intIterDown_add (a b : Nat) (x : Int) :
    intIterDown (a + b) x = intIterDown b (intIterDown a x) := by
  induction a generalizing x with
  | zero => exact congrArg (fun t => intIterDown t x) (Nat.zero_add b)
  | succ a ih =>
    exact (congrArg (fun t => intIterDown t x) (Nat.succ_add a b)).trans (ih (intStepDown x))

theorem intIterUp_add (a b : Nat) (x : Int) :
    intIterUp (a + b) x = intIterUp b (intIterUp a x) := by
  induction a generalizing x with
  | zero => exact congrArg (fun t => intIterUp t x) (Nat.zero_add b)
  | succ a ih =>
    exact (congrArg (fun t => intIterUp t x) (Nat.succ_add a b)).trans (ih (intStepUp x))

theorem intIterUp_negSucc_to_zero : ∀ m : Nat, intIterUp (m + 1) (Int.negSucc m) = Int.ofNat 0
  | 0 => rfl
  | m + 1 => intIterUp_negSucc_to_zero m

theorem intIterUp_negSucc_le : ∀ (d k : Nat), intIterUp d (Int.negSucc (k + d)) = Int.negSucc k
  | 0, _ => rfl
  | d + 1, k =>
    have hEq : k + (d + 1) = (k + d) + 1 := (Nat.add_assoc k d 1).symm
    (congrArg (fun t => intIterUp (d + 1) (Int.negSucc t)) hEq).trans (intIterUp_negSucc_le d k)

/-- Constructive `Int` reachability via `intIterUp` / `intIterDown` (`0` axioms). -/
theorem int_diff_iter (a b : Int) : ∃ n : Nat, b = intIterUp n a ∨ b = intIterDown n a :=
  match a, b with
  | .ofNat m, .ofNat k =>
    match Nat.le_or_ge m k with
    | .inl hmk => ⟨k - m, .inl ((congrArg Int.ofNat (add_sub_of_le hmk).symm).trans (intIterUp_ofNat (k - m) m).symm)⟩
    | .inr hkm =>
      ⟨m - k, .inr ((intIterDown_ofNat_le (m - k) k).symm.trans
        (congrArg (fun t => intIterDown (m - k) (Int.ofNat t)) (add_sub_of_le hkm)))⟩
  | .ofNat m, .negSucc k =>
    ⟨m + (k + 1), .inr (by
      rw [intIterDown_add m (k + 1) (Int.ofNat m), intIterDown_ofNat_to_zero m]
      exact ((intIterDown_negSucc k 0).trans (congrArg Int.negSucc (Nat.zero_add k))).symm)⟩
  | .negSucc m, .ofNat k =>
    ⟨(m + 1) + k, .inl (by
      rw [intIterUp_add (m + 1) k (Int.negSucc m), intIterUp_negSucc_to_zero m]
      exact ((intIterUp_ofNat k 0).trans (congrArg Int.ofNat (Nat.zero_add k))).symm)⟩
  | .negSucc m, .negSucc k =>
    match Nat.le_or_ge m k with
    | .inl hmk => ⟨k - m, .inr ((congrArg Int.negSucc (add_sub_of_le hmk).symm).trans (intIterDown_negSucc (k - m) m).symm)⟩
    | .inr hkm =>
      ⟨m - k, .inl ((intIterUp_negSucc_le (m - k) k).symm.trans
        (congrArg (fun t => intIterUp (m - k) (Int.negSucc t)) (add_sub_of_le hkm)))⟩

/-- Constructive `DecidableEq` on `Int` without `propext`. -/
def decEqInt (a b : Int) : Decidable (a = b) :=
  match a, b with
  | .ofNat m, .ofNat k =>
    match Nat.decEq m k with
    | isTrue h => isTrue (congrArg Int.ofNat h)
    | isFalse h => isFalse (fun heq => h (Int.ofNat.inj heq))
  | .negSucc m, .negSucc k =>
    match Nat.decEq m k with
    | isTrue h => isTrue (congrArg Int.negSucc h)
    | isFalse h => isFalse (fun heq => h (Int.negSucc.inj heq))
  | .ofNat _, .negSucc _ => isFalse (fun h => nomatch h)
  | .negSucc _, .ofNat _ => isFalse (fun h => nomatch h)

/-- Walk first coordinate from `x₀` to `x₁` while `(y, z) ≠ (0, 0)` keeps every vertex off `Locus3`. -/
theorem walkX_off_locus (y z : Int) (hYZ : y ≠ 0 ∨ z ≠ 0) :
    ∀ (n : Nat) (x₀ x₁ : Int), x₁ = intIterUp n x₀ ∨ x₁ = intIterDown n x₀ →
      OffLocusPath3 (x₀, y, z) (x₁, y, z)
  | 0, x₀, _, .inl h =>
    Eq.subst (motive := fun t => OffLocusPath3 (x₀, y, z) (t, y, z)) h.symm
      (.refl (x₀, y, z) fun ⟨_, hy, hz⟩ => match hYZ with | .inl hyn => hyn hy | .inr hzn => hzn hz)
  | 0, x₀, _, .inr h =>
    Eq.subst (motive := fun t => OffLocusPath3 (x₀, y, z) (t, y, z)) h.symm
      (.refl (x₀, y, z) fun ⟨_, hy, hz⟩ => match hYZ with | .inl hyn => hyn hy | .inr hzn => hzn hz)
  | n + 1, x₀, x₁, .inl h =>
    have hNot : ¬ Locus3 (x₀, y, z) := fun ⟨_, hy, hz⟩ =>
      match hYZ with | .inl hyn => hyn hy | .inr hzn => hzn hz
    .step (m := (intStepUp x₀, y, z)) hNot (.inl ⟨.inl (intStepUp_eq_add_one x₀), rfl, rfl⟩)
      (walkX_off_locus y z hYZ n (intStepUp x₀) x₁ (.inl h))
  | n + 1, x₀, x₁, .inr h =>
    have hNot : ¬ Locus3 (x₀, y, z) := fun ⟨_, hy, hz⟩ =>
      match hYZ with | .inl hyn => hyn hy | .inr hzn => hzn hz
    .step (m := (intStepDown x₀, y, z)) hNot (.inl ⟨.inr (intStepDown_add_one x₀), rfl, rfl⟩)
      (walkX_off_locus y z hYZ n (intStepDown x₀) x₁ (.inr h))

/-- Walk second coordinate from `y₀` to `y₁` while `(x, z) ≠ (0, 0)` keeps every vertex off `Locus3`. -/
theorem walkY_off_locus (x z : Int) (hXZ : x ≠ 0 ∨ z ≠ 0) :
    ∀ (n : Nat) (y₀ y₁ : Int), y₁ = intIterUp n y₀ ∨ y₁ = intIterDown n y₀ →
      OffLocusPath3 (x, y₀, z) (x, y₁, z)
  | 0, y₀, _, .inl h =>
    Eq.subst (motive := fun t => OffLocusPath3 (x, y₀, z) (x, t, z)) h.symm
      (.refl (x, y₀, z) fun ⟨hx, _, hz⟩ => match hXZ with | .inl hxn => hxn hx | .inr hzn => hzn hz)
  | 0, y₀, _, .inr h =>
    Eq.subst (motive := fun t => OffLocusPath3 (x, y₀, z) (x, t, z)) h.symm
      (.refl (x, y₀, z) fun ⟨hx, _, hz⟩ => match hXZ with | .inl hxn => hxn hx | .inr hzn => hzn hz)
  | n + 1, y₀, y₁, .inl h =>
    have hNot : ¬ Locus3 (x, y₀, z) := fun ⟨hx, _, hz⟩ =>
      match hXZ with | .inl hxn => hxn hx | .inr hzn => hzn hz
    .step (m := (x, intStepUp y₀, z)) hNot (.inr (.inl ⟨rfl, .inl (intStepUp_eq_add_one y₀), rfl⟩))
      (walkY_off_locus x z hXZ n (intStepUp y₀) y₁ (.inl h))
  | n + 1, y₀, y₁, .inr h =>
    have hNot : ¬ Locus3 (x, y₀, z) := fun ⟨hx, _, hz⟩ =>
      match hXZ with | .inl hxn => hxn hx | .inr hzn => hzn hz
    .step (m := (x, intStepDown y₀, z)) hNot (.inr (.inl ⟨rfl, .inr (intStepDown_add_one y₀), rfl⟩))
      (walkY_off_locus x z hXZ n (intStepDown y₀) y₁ (.inr h))

/-- Walk third coordinate from `z₀` to `z₁` while `(x, y) ≠ (0, 0)` keeps every vertex off `Locus3`. -/
theorem walkZ_off_locus (x y : Int) (hXY : x ≠ 0 ∨ y ≠ 0) :
    ∀ (n : Nat) (z₀ z₁ : Int), z₁ = intIterUp n z₀ ∨ z₁ = intIterDown n z₀ →
      OffLocusPath3 (x, y, z₀) (x, y, z₁)
  | 0, z₀, _, .inl h =>
    Eq.subst (motive := fun t => OffLocusPath3 (x, y, z₀) (x, y, t)) h.symm
      (.refl (x, y, z₀) fun ⟨hx, hy, _⟩ => match hXY with | .inl hxn => hxn hx | .inr hyn => hyn hy)
  | 0, z₀, _, .inr h =>
    Eq.subst (motive := fun t => OffLocusPath3 (x, y, z₀) (x, y, t)) h.symm
      (.refl (x, y, z₀) fun ⟨hx, hy, _⟩ => match hXY with | .inl hxn => hxn hx | .inr hyn => hyn hy)
  | n + 1, z₀, z₁, .inl h =>
    have hNot : ¬ Locus3 (x, y, z₀) := fun ⟨hx, hy, _⟩ =>
      match hXY with | .inl hxn => hxn hx | .inr hyn => hyn hy
    .step (m := (x, y, intStepUp z₀)) hNot (.inr (.inr ⟨rfl, rfl, .inl (intStepUp_eq_add_one z₀)⟩))
      (walkZ_off_locus x y hXY n (intStepUp z₀) z₁ (.inl h))
  | n + 1, z₀, z₁, .inr h =>
    have hNot : ¬ Locus3 (x, y, z₀) := fun ⟨hx, hy, _⟩ =>
      match hXY with | .inl hxn => hxn hx | .inr hyn => hyn hy
    .step (m := (x, y, intStepDown z₀)) hNot (.inr (.inr ⟨rfl, rfl, .inr (intStepDown_add_one z₀)⟩))
      (walkZ_off_locus x y hXY n (intStepDown z₀) z₁ (.inr h))

/-- **Codimension-3 Detour Theorem (`codim_three_explicit_detour`):**
In `Int × Int × Int`, ANY two points `p, q` off the codimension-3 origin `Locus3` can be
connected by a 1-step grid path `OffLocusPath3 p q` that avoids `Locus3` at EVERY step
(unlike `codim = 1`, where `x₀ < 0 < x₁` cannot bypass `x = 0`). -/
theorem codim_three_explicit_detour {p q : Int × Int × Int}
    (hp : ¬ Locus3 p) (hq : ¬ Locus3 q) :
    OffLocusPath3 p q := by
  have hStep1 : ∃ y' z', (y' ≠ 0 ∨ z' ≠ 0) ∧ OffLocusPath3 p (p.1, y', z') :=
    match decEqInt p.2.1 0 with
    | isTrue hy =>
      match decEqInt p.2.2 0 with
      | isTrue hz =>
        have hStepY : GridStep3 p (p.1, 1, 0) :=
          .inr (.inl ⟨rfl, .inl (congrArg (· + 1) hy.symm), hz.symm⟩)
        ⟨1, 0, .inl (fun h => nomatch h),
          .step (m := (p.1, 1, 0)) hp hStepY (.refl _ fun ⟨_, h1, _⟩ => nomatch h1)⟩
      | isFalse hz => ⟨p.2.1, p.2.2, .inr hz, .refl p hp⟩
    | isFalse hy => ⟨p.2.1, p.2.2, .inl hy, .refl p hp⟩
  match hStep1 with
  | ⟨y', z', hYZ, hP1⟩ =>
    match int_diff_iter p.1 q.1 with
    | ⟨nx, hdx⟩ =>
      have hP2 := walkX_off_locus y' z' hYZ nx p.1 q.1 hdx
      have hP3 : OffLocusPath3 (q.1, y', z') q :=
        match decEqInt q.1 0 with
        | isTrue hqx =>
          match decEqInt q.2.2 0 with
          | isTrue hqz =>
            have hqy : q.2.1 ≠ 0 := fun h0 => hq ⟨hqx, h0, hqz⟩
            match decEqInt y' 0 with
            | isTrue hy0 =>
              have hz0 : z' ≠ 0 := match hYZ with | .inl h => False.elim (h hy0) | .inr h => h
              have hNot : ¬ Locus3 (q.1, y', z') := fun ⟨_, _, hzz⟩ => hz0 hzz
              have hStep : GridStep3 (q.1, y', z') (q.1, 1, z') :=
                .inr (.inl ⟨rfl, .inl (congrArg (· + 1) hy0.symm), rfl⟩)
              have hAtY1 : OffLocusPath3 (q.1, y', z') (q.1, 1, z') :=
                .step (m := (q.1, 1, z')) hNot hStep (.refl _ fun ⟨_, h1, _⟩ => nomatch h1)
              match int_diff_iter z' 1, int_diff_iter 1 q.2.1, int_diff_iter 1 q.2.2 with
              | ⟨nz1, hdz1⟩, ⟨ny, hdy⟩, ⟨nz2, hdz2⟩ =>
                hAtY1.trans
                  ((walkZ_off_locus q.1 1 (.inr (fun h => nomatch h)) nz1 z' 1 hdz1).trans
                    ((walkY_off_locus q.1 1 (.inr (fun h => nomatch h)) ny 1 q.2.1 hdy).trans
                      (walkZ_off_locus q.1 q.2.1 (.inr hqy) nz2 1 q.2.2 hdz2)))
            | isFalse hy0 =>
              match int_diff_iter z' 1, int_diff_iter y' q.2.1, int_diff_iter 1 q.2.2 with
              | ⟨nz1, hdz1⟩, ⟨ny, hdy⟩, ⟨nz2, hdz2⟩ =>
                (walkZ_off_locus q.1 y' (.inr hy0) nz1 z' 1 hdz1).trans
                  ((walkY_off_locus q.1 1 (.inr (fun h => nomatch h)) ny y' q.2.1 hdy).trans
                    (walkZ_off_locus q.1 q.2.1 (.inr hqy) nz2 1 q.2.2 hdz2))
          | isFalse hqz =>
            match decEqInt y' 0 with
            | isTrue hy0 =>
              have hz0 : z' ≠ 0 := match hYZ with | .inl h => False.elim (h hy0) | .inr h => h
              have hNot : ¬ Locus3 (q.1, y', z') := fun ⟨_, _, hzz⟩ => hz0 hzz
              have hStep : GridStep3 (q.1, y', z') (q.1, 1, z') :=
                .inr (.inl ⟨rfl, .inl (congrArg (· + 1) hy0.symm), rfl⟩)
              have hAtY1 : OffLocusPath3 (q.1, y', z') (q.1, 1, z') :=
                .step (m := (q.1, 1, z')) hNot hStep (.refl _ fun ⟨_, h1, _⟩ => nomatch h1)
              match int_diff_iter z' q.2.2, int_diff_iter 1 q.2.1 with
              | ⟨nz, hdz⟩, ⟨ny, hdy⟩ =>
                hAtY1.trans
                  ((walkZ_off_locus q.1 1 (.inr (fun h => nomatch h)) nz z' q.2.2 hdz).trans
                    (walkY_off_locus q.1 q.2.2 (.inr hqz) ny 1 q.2.1 hdy))
            | isFalse hy0 =>
              match int_diff_iter z' q.2.2, int_diff_iter y' q.2.1 with
              | ⟨nz, hdz⟩, ⟨ny, hdy⟩ =>
                (walkZ_off_locus q.1 y' (.inr hy0) nz z' q.2.2 hdz).trans
                  (walkY_off_locus q.1 q.2.2 (.inr hqz) ny y' q.2.1 hdy)
        | isFalse hqx =>
          match int_diff_iter y' q.2.1, int_diff_iter z' q.2.2 with
          | ⟨ny, hdy⟩, ⟨nz, hdz⟩ =>
            (walkY_off_locus q.1 z' (.inl hqx) ny y' q.2.1 hdy).trans
              (walkZ_off_locus q.1 q.2.1 (.inl hqx) nz z' q.2.2 hdz)
      exact hP1.trans (hP2.trans hP3)

/-- Constructive `DecidableEq` on `Bool × Bool × Bool` without `propext`. -/
def decEqBoolTriple (a b : Bool × Bool × Bool) : Decidable (a = b) :=
  match a, b with
  | (a1, a2, a3), (b1, b2, b3) =>
    match Bool.decEq a1 b1, Bool.decEq a2 b2, Bool.decEq a3 b3 with
    | isTrue h1, isTrue h2, isTrue h3 =>
      isTrue (congrArg (fun x => (x, a2, a3)) h1 |>.trans
        (congrArg (fun y => (b1, y, a3)) h2 |>.trans (congrArg (fun z => (b1, b2, z)) h3)))
    | isFalse h1, _, _ => isFalse (fun h => h1 (congrArg Prod.fst h))
    | _, isFalse h2, _ => isFalse (fun h => h2 (congrArg (fun p => p.2.1) h))
    | _, _, isFalse h3 => isFalse (fun h => h3 (congrArg (fun p => p.2.2) h))

/-- Concrete `2×2×2` (`8`-element) codimension-3 perturbation box avoiding ANY `7`-step bad locus
`(b₁ t, b₂ t, b₃ t)` via `avoid_sparse_locus_of_card_lt` / `no_injective_into_shorter_list`. -/
def box2x2x2 : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

theorem not_mem_cons_triple {x y : Bool × Bool × Bool} {ys : List (Bool × Bool × Bool)}
    (hNe : x = y → False) (hNot : ¬ x ∈ ys) : ¬ x ∈ y :: ys :=
  fun h => match mem_cons_cases h with
    | .inl hEq => hNe hEq
    | .inr hTl => hNot hTl

theorem codim_three_box_avoidance (bad : Nat → Bool × Bool × Bool)
    (steps : List Nat) (hShort : steps.length < 8) :
    ∃ δ ∈ box2x2x2, ∀ t, t ∈ steps → δ ≠ bad t := by
  have h7 : ¬ (true, true, false) ∈ [(true, true, true)] :=
    not_mem_cons_triple (fun h => nomatch h) (fun h => nomatch h)
  have h6 : ¬ (true, false, true) ∈ [(true, true, false), (true, true, true)] :=
    not_mem_cons_triple (fun h => nomatch h) (not_mem_cons_triple (fun h => nomatch h) (fun h => nomatch h))
  have h5 : ¬ (true, false, false) ∈ [(true, false, true), (true, true, false), (true, true, true)] :=
    not_mem_cons_triple (fun h => nomatch h)
      (not_mem_cons_triple (fun h => nomatch h)
        (not_mem_cons_triple (fun h => nomatch h) (fun h => nomatch h)))
  have h4 : ¬ (false, true, true) ∈ [(true, false, false), (true, false, true), (true, true, false), (true, true, true)] :=
    not_mem_cons_triple (fun h => nomatch h)
      (not_mem_cons_triple (fun h => nomatch h)
        (not_mem_cons_triple (fun h => nomatch h)
          (not_mem_cons_triple (fun h => nomatch h) (fun h => nomatch h))))
  have h3 : ¬ (false, true, false) ∈ [(false, true, true), (true, false, false), (true, false, true), (true, true, false), (true, true, true)] :=
    not_mem_cons_triple (fun h => nomatch h)
      (not_mem_cons_triple (fun h => nomatch h)
        (not_mem_cons_triple (fun h => nomatch h)
          (not_mem_cons_triple (fun h => nomatch h)
            (not_mem_cons_triple (fun h => nomatch h) (fun h => nomatch h)))))
  have h2 : ¬ (false, false, true) ∈ [(false, true, false), (false, true, true), (true, false, false), (true, false, true), (true, true, false), (true, true, true)] :=
    not_mem_cons_triple (fun h => nomatch h)
      (not_mem_cons_triple (fun h => nomatch h)
        (not_mem_cons_triple (fun h => nomatch h)
          (not_mem_cons_triple (fun h => nomatch h)
            (not_mem_cons_triple (fun h => nomatch h)
              (not_mem_cons_triple (fun h => nomatch h) (fun h => nomatch h))))))
  have h1 : ¬ (false, false, false) ∈ [(false, false, true), (false, true, false), (false, true, true), (true, false, false), (true, false, true), (true, true, false), (true, true, true)] :=
    not_mem_cons_triple (fun h => nomatch h)
      (not_mem_cons_triple (fun h => nomatch h)
        (not_mem_cons_triple (fun h => nomatch h)
          (not_mem_cons_triple (fun h => nomatch h)
            (not_mem_cons_triple (fun h => nomatch h)
              (not_mem_cons_triple (fun h => nomatch h)
                (not_mem_cons_triple (fun h => nomatch h) (fun h => nomatch h)))))))
  have h8 : ¬ (true, true, true) ∈ ([] : List (Bool × Bool × Bool)) := fun h => nomatch h
  have hDist : Distinct box2x2x2 :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, trivial⟩
  exact avoid_sparse_locus_of_card_lt hDist (fun t δ => δ = bad t)
    (fun t δ => decEqBoolTriple δ (bad t)) bad (fun _ _ _ h => h) hShort

end TransitionGluingSplit.AntisymmetricProbe
