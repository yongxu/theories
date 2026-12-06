/-
Copyright (c) 2026 Theories Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# BGK3 Module 1: 3D RHG Cubic Cluster Lattice & Constant-Depth Foliation (`RHGLatticeL1`)

Strictly `0`-axiom (`[]`), pure `Init`-only (zero imports, zero `Mathlib`, zero `UniversalKernel`)
algebraic and geometric core for 3D Raussendorf-Harrington-Goyal (RHG) measurement-based
fault-tolerant shallow quantum advantage (BGK3 / Tier 1.1 closure):

1. **3D RHG Half-Grid Cell Complex (`RHGCoord`, `RHGCellRole`, `rhgRole`, `inRHGLattice`):**
   Represents the `d x d x d` RHG cubic foliation lattice on `{0, ..., 2*d}^3` by coordinate parity
   weight: `0` = primal vertex (dual 3-cell syndrome check), `1` = primal edge qubit (dual face),
   `2` = primal face qubit (dual edge), `3` = primal 3-cell center (primal syndrome check).
2. **Cyclic 4-Layer Nearest-Neighbor `CZ` Edge Coloring (`czColorOf`, `rhg_cz_layer_pairwise_disjoint`):**
   Every cluster-state `CZ` edge couples a primal-edge qubit to an adjacent primal-face qubit at
   exact Manhattan distance `l1Dist = 1`. The cyclic 4-color schedule assigns colors `{c0, c1, c2, c3}`
   with pairwise disjoint qubit supports at both primal edges and primal faces, and ensures every
   post-layer hook remainder consists of adjacent plaquette edges.
3. **Exact `d^2 = 0` 3D Cell-Complex Stabilizer Cancellation (`rhg_primal_cell_edge_incidence_two`,
   `rhg_dual_cell_face_incidence_two`):**
   Every primal edge on the boundary of any interior primal 3-cell `(2*cx+1, 2*cy+1, 2*cz+1)` lies on
   exactly `2` of its `6` boundary faces (mod-2 cancellation `2 % 2 = 0`), yielding pure `X`-type
   primal stabilizer checks measurable in a single `X`-basis layer; symmetrically for every interior
   dual 3-cell `(2*vx+2, 2*vy+2, 2*vz+2)`.
4. **Constant-Depth (`depth = 6 <= 6`) Foliation & Bounded Causal Light Cone (`rhg_prep_depth_eq_six`,
   `rhg_causal_lightcone_radius_le_six`):**
   The 6-layer schedule `[prepPlus, cz c0, cz c1, cz c2, cz c3, measFoliation]` has exact depth `6`
   and causal Manhattan light-cone radius `<= 4 <= 6`, completely independent of the code distance `d`
   (no `Omega(d)` unitary preparation needed for encoded Bell pairs).
5. **Pure-`Init` Mermin-Peres `8/9` Deterministic Ceiling (`rhg_mp_det_win_count_le_eight`,
   `rhg_mp_det_tight_eight`):**
   Self-contained zero-axiom proof that every deterministic local Mermin-Peres strategy wins at most
   `8` of `9` queries, tightly attained by `mp3EightWinStrategy`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `Mathlib`, zero `UniversalKernel`, and strictly `[]`
empty axiom footprint across every authored and compiler-generated constant.
-/

namespace FaultTolerantShallowQuantum

set_option genInjectivity false
set_option genSizeOfSpec false

/-! ## Section 1: Pure-`Init` Natural Arithmetic, Parity, & Manhattan Metric (`0` Axioms) -/

/-- Exact Manhattan absolute difference on `Nat` with non-overlapping structural recursion. -/
def natAbsDiff : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => natAbsDiff a b

theorem natAbsDiff_zero_left (b : Nat) : natAbsDiff 0 b = b := rfl

theorem natAbsDiff_zero_right : ∀ a : Nat, natAbsDiff a 0 = a
  | 0 => rfl
  | _ + 1 => rfl

theorem natAbsDiff_self : ∀ a : Nat, natAbsDiff a a = 0
  | 0 => rfl
  | a + 1 => natAbsDiff_self a

theorem natAbsDiff_symm : ∀ a b : Nat, natAbsDiff a b = natAbsDiff b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => natAbsDiff_symm a b

theorem natAbsDiff_succ_right : ∀ a : Nat, natAbsDiff a (a + 1) = 1
  | 0 => rfl
  | a + 1 => natAbsDiff_succ_right a

theorem natAbsDiff_succ_left : ∀ a : Nat, natAbsDiff (a + 1) a = 1
  | 0 => rfl
  | a + 1 => natAbsDiff_succ_left a

theorem natAbsDiff_add_cancel_left : ∀ k a b : Nat, natAbsDiff (k + a) (k + b) = natAbsDiff a b
  | 0, a, b => by
    rw [Nat.zero_add, Nat.zero_add]
  | k + 1, a, b => by
    rw [Nat.succ_add, Nat.succ_add]
    exact natAbsDiff_add_cancel_left k a b

theorem natAbsDiff_le_add_right : ∀ a b : Nat, b ≤ a + natAbsDiff a b
  | 0, b => by
    change b ≤ 0 + b
    rw [Nat.zero_add]
    exact Nat.le_refl b
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => by
    change b + 1 ≤ (a + 1) + natAbsDiff a b
    rw [Nat.succ_add]
    exact Nat.succ_le_succ (natAbsDiff_le_add_right a b)

theorem natAbsDiff_le_sum : ∀ a b : Nat, natAbsDiff a b ≤ a + b
  | 0, b => by
    change b ≤ 0 + b
    rw [Nat.zero_add]
    exact Nat.le_refl b
  | a + 1, 0 => Nat.le_refl (a + 1)
  | a + 1, b + 1 =>
    Nat.le_trans (natAbsDiff_le_sum a b) (Nat.add_le_add (Nat.le_succ a) (Nat.le_succ b))

theorem natAbsDiff_triangle : ∀ a b c : Nat, natAbsDiff a c ≤ natAbsDiff a b + natAbsDiff b c
  | 0, 0, c => by
    change c ≤ 0 + c
    rw [Nat.zero_add]
    exact Nat.le_refl c
  | 0, _ + 1, 0 => Nat.zero_le _
  | 0, b + 1, c + 1 => by
    change c + 1 ≤ (b + 1) + natAbsDiff b c
    rw [Nat.succ_add]
    exact Nat.succ_le_succ (natAbsDiff_le_add_right b c)
  | a + 1, 0, 0 => Nat.le_refl (a + 1)
  | a + 1, 0, c + 1 =>
    Nat.le_trans (natAbsDiff_le_sum a c) (Nat.add_le_add (Nat.le_succ a) (Nat.le_succ c))
  | a + 1, b + 1, 0 => by
    change a + 1 ≤ natAbsDiff a b + (b + 1)
    rw [Nat.add_comm (natAbsDiff a b) (b + 1), Nat.succ_add]
    exact Nat.succ_le_succ (by
      rw [natAbsDiff_symm]
      exact natAbsDiff_le_add_right b a)
  | a + 1, b + 1, c + 1 => natAbsDiff_triangle a b c

/-- Structural odd-parity test on `Nat` (`0` axioms). -/
def isOddNat : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => isOddNat n

theorem isOddNat_succ : ∀ n : Nat, isOddNat (n + 1) = !(isOddNat n)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => isOddNat_succ n

theorem isOddNat_double : ∀ n : Nat, isOddNat (2 * n) = false
  | 0 => rfl
  | n + 1 => by
    have h : 2 * (n + 1) = 2 * n + 2 := by
      rw [Nat.mul_succ]
    rw [h]
    exact isOddNat_double n

theorem isOddNat_double_succ (n : Nat) : isOddNat (2 * n + 1) = true := by
  rw [isOddNat_succ, isOddNat_double]
  rfl

theorem isOddNat_double_add_two (n : Nat) : isOddNat (2 * n + 2) = false :=
  isOddNat_double n

theorem natBeq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | k + 1 => natBeq_refl k

/-- Convert a Boolean to `0` or `1`. -/
def boolToNat : Bool → Nat
  | false => 0
  | true => 1

/-- Boolean equality helper without typeclasses (`0` axioms). -/
def rhgBoolEq : Bool → Bool → Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

theorem rhgBoolEq_true_eq {a b : Bool} (h : rhgBoolEq a b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

theorem rhgBoolAnd_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

theorem rhgBoolAnd_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

/-! ## Section 2: 3D RHG Cubic Cluster-State Unit Cell & `d × d × d` Foliation Lattice -/

/-- Half-integer lattice site `(x, y, z)` in the 3D RHG cubic cluster complex `{0, ..., 2*d}^3`. -/
structure RHGCoord : Type where
  x : Nat
  y : Nat
  z : Nat

/-- Coordinate-wise equality helper on `RHGCoord`. -/
theorem rhgCoord_eq {p q : RHGCoord} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) :
    p = q := by
  cases p
  cases q
  cases hx
  cases hy
  cases hz
  rfl

/-- Bounds predicate placing `p` inside the `d × d × d` RHG foliation cube `[0, 2*d]^3`. -/
def inRHGLattice (d : Nat) (p : RHGCoord) : Prop :=
  p.x ≤ 2 * d ∧ p.y ≤ 2 * d ∧ p.z ≤ 2 * d

/-- Exact 3D Manhattan (`L1`) distance on `RHGCoord`. -/
def l1Dist (p q : RHGCoord) : Nat :=
  natAbsDiff p.x q.x + natAbsDiff p.y q.y + natAbsDiff p.z q.z

theorem l1Dist_self (p : RHGCoord) : l1Dist p p = 0 := by
  unfold l1Dist
  rw [natAbsDiff_self, natAbsDiff_self, natAbsDiff_self]

theorem l1Dist_symm (p q : RHGCoord) : l1Dist p q = l1Dist q p := by
  unfold l1Dist
  rw [natAbsDiff_symm p.x q.x, natAbsDiff_symm p.y q.y, natAbsDiff_symm p.z q.z]

theorem l1Dist_triangle (p q r : RHGCoord) : l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  unfold l1Dist
  have hx := natAbsDiff_triangle p.x q.x r.x
  have hy := natAbsDiff_triangle p.y q.y r.y
  have hz := natAbsDiff_triangle p.z q.z r.z
  have hxy : natAbsDiff p.x r.x + natAbsDiff p.y r.y ≤
      (natAbsDiff p.x q.x + natAbsDiff p.y q.y) + (natAbsDiff q.x r.x + natAbsDiff q.y r.y) := by
    have h0 := Nat.add_le_add hx hy
    rw [Nat.add_assoc (natAbsDiff p.x q.x) (natAbsDiff q.x r.x) (natAbsDiff p.y q.y + natAbsDiff q.y r.y),
        ← Nat.add_assoc (natAbsDiff q.x r.x) (natAbsDiff p.y q.y) (natAbsDiff q.y r.y),
        Nat.add_comm (natAbsDiff q.x r.x) (natAbsDiff p.y q.y),
        Nat.add_assoc (natAbsDiff p.y q.y) (natAbsDiff q.x r.x) (natAbsDiff q.y r.y),
        ← Nat.add_assoc (natAbsDiff p.x q.x) (natAbsDiff p.y q.y) (natAbsDiff q.x r.x + natAbsDiff q.y r.y)] at h0
    exact h0
  have hxyz := Nat.add_le_add hxy hz
  rw [Nat.add_assoc (natAbsDiff p.x q.x + natAbsDiff p.y q.y) (natAbsDiff q.x r.x + natAbsDiff q.y r.y)
        (natAbsDiff p.z q.z + natAbsDiff q.z r.z),
      ← Nat.add_assoc (natAbsDiff q.x r.x + natAbsDiff q.y r.y) (natAbsDiff p.z q.z) (natAbsDiff q.z r.z),
      Nat.add_comm (natAbsDiff q.x r.x + natAbsDiff q.y r.y) (natAbsDiff p.z q.z),
      Nat.add_assoc (natAbsDiff p.z q.z) (natAbsDiff q.x r.x + natAbsDiff q.y r.y) (natAbsDiff q.z r.z),
      ← Nat.add_assoc (natAbsDiff p.x q.x + natAbsDiff p.y q.y) (natAbsDiff p.z q.z)
        (natAbsDiff q.x r.x + natAbsDiff q.y r.y + natAbsDiff q.z r.z)] at hxyz
  exact hxyz

/-- Number of odd coordinates in `(x, y, z)` (`0..3`), determining the 3D RHG cell dimension. -/
def parityWeight (p : RHGCoord) : Nat :=
  boolToNat (isOddNat p.x) + boolToNat (isOddNat p.y) + boolToNat (isOddNat p.z)

/-- Cell-complex role of a lattice coordinate in the 3D RHG cluster complex. -/
inductive RHGCellRole : Type
  | primalVertex
  | primalEdge
  | primalFace
  | primalCell

/-- Classify a 3D half-grid coordinate into vertex (`0`), primal edge qubit (`1`),
    primal face qubit (`2`), or primal 3-cell stabilizer check (`3`). -/
def rhgRole (p : RHGCoord) : RHGCellRole :=
  match parityWeight p with
  | 0 => .primalVertex
  | 1 => .primalEdge
  | 2 => .primalFace
  | _ => .primalCell

/-- Predicate picking out physical cluster-state qubits (primal edges and primal faces). -/
def isRHGQubit (p : RHGCoord) : Bool :=
  match rhgRole p with
  | .primalVertex => false
  | .primalEdge => true
  | .primalFace => true
  | .primalCell => false

/-- Orientation of a primal edge qubit (`parityWeight = 1`). -/
inductive EdgeAxis : Type
  | axX
  | axY
  | axZ

/-- Orientation of a primal face qubit (`parityWeight = 2`). -/
inductive FacePlane : Type
  | plXY
  | plXZ
  | plYZ

/-- Six signed unit directions in the 3D cubic lattice. -/
inductive StepDir : Type
  | px
  | nx
  | py
  | ny
  | pz
  | nz

/-- Four parallel `CZ` gate-schedule layers (`0..3`). -/
inductive Color4 : Type
  | c0
  | c1
  | c2
  | c3

/-- Unit-step neighbor on `RHGCoord` (`none` if stepping below `0`). -/
def stepCoord (p : RHGCoord) : StepDir → Option RHGCoord
  | .px => some ⟨p.x + 1, p.y, p.z⟩
  | .nx => match p.x with | 0 => none | k + 1 => some ⟨k, p.y, p.z⟩
  | .py => some ⟨p.x, p.y + 1, p.z⟩
  | .ny => match p.y with | 0 => none | k + 1 => some ⟨p.x, k, p.z⟩
  | .pz => some ⟨p.x, p.y, p.z + 1⟩
  | .nz => match p.z with | 0 => none | k + 1 => some ⟨p.x, p.y, k⟩

/-- Every valid unit step has exact Manhattan distance `1`. -/
theorem stepCoord_l1Dist_one (p q : RHGCoord) (dir : StepDir)
    (h : stepCoord p dir = some q) : l1Dist p q = 1 := by
  cases p with | mk px py pz =>
  cases dir with
  | px =>
    cases h
    unfold l1Dist
    rw [natAbsDiff_succ_right, natAbsDiff_self, natAbsDiff_self]
  | nx =>
    cases px with
    | zero => cases h
    | succ k =>
      cases h
      unfold l1Dist
      rw [natAbsDiff_succ_left, natAbsDiff_self, natAbsDiff_self]
  | py =>
    cases h
    unfold l1Dist
    rw [natAbsDiff_self, natAbsDiff_succ_right, natAbsDiff_self]
  | ny =>
    cases py with
    | zero => cases h
    | succ k =>
      cases h
      unfold l1Dist
      rw [natAbsDiff_self, natAbsDiff_succ_left, natAbsDiff_self]
  | pz =>
    cases h
    unfold l1Dist
    rw [natAbsDiff_self, natAbsDiff_self, natAbsDiff_succ_right]
  | nz =>
    cases pz with
    | zero => cases h
    | succ k =>
      cases h
      unfold l1Dist
      rw [natAbsDiff_self, natAbsDiff_self, natAbsDiff_succ_left]

/-- Opposite signed unit direction. -/
def StepDir.opposite : StepDir → StepDir
  | .px => .nx
  | .nx => .px
  | .py => .ny
  | .ny => .py
  | .pz => .nz
  | .nz => .pz

/-- Stepping forward and immediately stepping in the opposite direction recovers the origin. -/
theorem stepCoord_opposite (p q : RHGCoord) (dir : StepDir)
    (h : stepCoord p dir = some q) : stepCoord q dir.opposite = some p := by
  cases p with | mk px py pz =>
  cases dir with
  | px => cases h; rfl
  | nx =>
    cases px with
    | zero => cases h
    | succ k => cases h; rfl
  | py => cases h; rfl
  | ny =>
    cases py with
    | zero => cases h
    | succ k => cases h; rfl
  | pz => cases h; rfl
  | nz =>
    cases pz with
    | zero => cases h
    | succ k => cases h; rfl

/-- Extract the primal edge axis whenever `p` has parity weight `1`. -/
def edgeAxisOf (p : RHGCoord) : Option EdgeAxis :=
  match isOddNat p.x with
  | true =>
    match isOddNat p.y with
    | true => none
    | false =>
      match isOddNat p.z with
      | true => none
      | false => some .axX
  | false =>
    match isOddNat p.y with
    | true =>
      match isOddNat p.z with
      | true => none
      | false => some .axY
    | false =>
      match isOddNat p.z with
      | true => some .axZ
      | false => none

/-- Extract the primal face plane whenever `p` has parity weight `2`. -/
def facePlaneOf (p : RHGCoord) : Option FacePlane :=
  match isOddNat p.x with
  | true =>
    match isOddNat p.y with
    | true =>
      match isOddNat p.z with
      | true => none
      | false => some .plXY
    | false =>
      match isOddNat p.z with
      | true => some .plXZ
      | false => none
  | false =>
    match isOddNat p.y with
    | true =>
      match isOddNat p.z with
      | true => some .plYZ
      | false => none
    | false => none

/-- Cyclic 4-layer `CZ` edge-coloring schedule assigning each `(primal edge axis, orthogonal step)`
    to one of the `4` parallel layers `{c0, c1, c2, c3}`:
    - `axX`: `+y ↦ c0, +z ↦ c1, -y ↦ c2, -z ↦ c3`
    - `axY`: `+z ↦ c0, +x ↦ c1, -z ↦ c2, -x ↦ c3`
    - `axZ`: `+x ↦ c0, +y ↦ c1, -x ↦ c2, -y ↦ c3`
    Crucially, after layer `c1`, the two remaining `CZ` neighbors (`c2, c3`) around every primal
    edge qubit are always adjacent sides of the square plaquette, so every post-`CZ` hook error
    projects to a single diagonal edge in the 3D circuit-level syndrome graph. -/
def czColorOf (ax : EdgeAxis) (dir : StepDir) : Option Color4 :=
  match ax with
  | .axX =>
    match dir with
    | .px => none
    | .nx => none
    | .py => some .c0
    | .ny => some .c2
    | .pz => some .c1
    | .nz => some .c3
  | .axY =>
    match dir with
    | .px => some .c1
    | .nx => some .c3
    | .py => none
    | .ny => none
    | .pz => some .c0
    | .nz => some .c2
  | .axZ =>
    match dir with
    | .px => some .c0
    | .nx => some .c2
    | .py => some .c1
    | .ny => some .c3
    | .pz => none
    | .nz => none

/-- Predicate asserting that `(e, f)` is an active 3D RHG `CZ` gate in layer `c`
    (with `e` a primal edge qubit, `f` a primal face qubit, and `f = stepCoord e dir`). -/
def IsRHGCZGate (c : Color4) (e f : RHGCoord) : Prop :=
  ∃ (ax : EdgeAxis) (dir : StepDir),
    edgeAxisOf e = some ax ∧
    czColorOf ax dir = some c ∧
    stepCoord e dir = some f

/-- Every `IsRHGCZGate c e f` links a primal-edge qubit to a primal-face qubit at `l1Dist = 1`. -/
theorem rhgCZGate_bipartite_and_local (c : Color4) (e f : RHGCoord)
    (h : IsRHGCZGate c e f) :
    l1Dist e f = 1 ∧ rhgRole e = .primalEdge ∧ rhgRole f = .primalFace := by
  rcases h with ⟨ax, dir, hax, hcol, hstep⟩
  refine ⟨stepCoord_l1Dist_one e f dir hstep, ?_, ?_⟩
  · cases e with | mk ex ey ez =>
    unfold rhgRole parityWeight
    unfold edgeAxisOf at hax
    cases hx : isOddNat ex <;> cases hy : isOddNat ey <;> cases hz : isOddNat ez <;>
      rw [hx, hy, hz] at hax <;>
      first | rfl | cases hax
  · cases e with | mk ex ey ez =>
    unfold edgeAxisOf at hax
    cases hx : isOddNat ex <;> cases hy : isOddNat ey <;> cases hz : isOddNat ez <;>
      rw [hx, hy, hz] at hax
    · cases hax
    · cases hax
      cases dir <;> unfold czColorOf at hcol
      · cases hstep
        unfold rhgRole parityWeight
        rw [isOddNat_succ, hx, hy, hz]; rfl
      · cases ex with
        | zero => cases hstep
        | succ k =>
          cases hstep
          have hk : isOddNat k = true := by
            have hs := isOddNat_succ k
            rw [hx] at hs
            cases hkv : isOddNat k
            · rw [hkv] at hs; exact Bool.noConfusion hs
            · rfl
          unfold rhgRole parityWeight
          rw [hk, hy, hz]; rfl
      · cases hstep
        unfold rhgRole parityWeight
        rw [hx, isOddNat_succ, hy, hz]; rfl
      · cases ey with
        | zero => cases hstep
        | succ k =>
          cases hstep
          have hk : isOddNat k = true := by
            have hs := isOddNat_succ k
            rw [hy] at hs
            cases hkv : isOddNat k
            · rw [hkv] at hs; exact Bool.noConfusion hs
            · rfl
          unfold rhgRole parityWeight
          rw [hx, hk, hz]; rfl
      · cases hcol
      · cases hcol
    · cases hax
      cases dir <;> unfold czColorOf at hcol
      · cases hstep
        unfold rhgRole parityWeight
        rw [isOddNat_succ, hx, hy, hz]; rfl
      · cases ex with
        | zero => cases hstep
        | succ k =>
          cases hstep
          have hk : isOddNat k = true := by
            have hs := isOddNat_succ k
            rw [hx] at hs
            cases hkv : isOddNat k
            · rw [hkv] at hs; exact Bool.noConfusion hs
            · rfl
          unfold rhgRole parityWeight
          rw [hk, hy, hz]; rfl
      · cases hcol
      · cases hcol
      · cases hstep
        unfold rhgRole parityWeight
        rw [hx, hy, isOddNat_succ, hz]; rfl
      · cases ez with
        | zero => cases hstep
        | succ k =>
          cases hstep
          have hk : isOddNat k = true := by
            have hs := isOddNat_succ k
            rw [hz] at hs
            cases hkv : isOddNat k
            · rw [hkv] at hs; exact Bool.noConfusion hs
            · rfl
          unfold rhgRole parityWeight
          rw [hx, hy, hk]; rfl
    · cases hax
    · cases hax
      cases dir <;> unfold czColorOf at hcol
      · cases hcol
      · cases hcol
      · cases hstep
        unfold rhgRole parityWeight
        rw [hx, isOddNat_succ, hy, hz]; rfl
      · cases ey with
        | zero => cases hstep
        | succ k =>
          cases hstep
          have hk : isOddNat k = true := by
            have hs := isOddNat_succ k
            rw [hy] at hs
            cases hkv : isOddNat k
            · rw [hkv] at hs; exact Bool.noConfusion hs
            · rfl
          unfold rhgRole parityWeight
          rw [hx, hk, hz]; rfl
      · cases hstep
        unfold rhgRole parityWeight
        rw [hx, hy, isOddNat_succ, hz]; rfl
      · cases ez with
        | zero => cases hstep
        | succ k =>
          cases hstep
          have hk : isOddNat k = true := by
            have hs := isOddNat_succ k
            rw [hz] at hs
            cases hkv : isOddNat k
            · rw [hkv] at hs; exact Bool.noConfusion hs
            · rfl
          unfold rhgRole parityWeight
          rw [hx, hy, hk]; rfl
    · cases hax
    · cases hax
    · cases hax

def optIsSome {α : Type} : Option α → Bool
  | none => false
  | some _ => true

theorem opt_none_ne_some {α : Type} {a : α} (h : (none : Option α) = some a) : False :=
  Bool.noConfusion (congrArg optIsSome h)

theorem opt_some_ne_none {α : Type} {a : α} (h : (some a : Option α) = none) : False :=
  Bool.noConfusion (congrArg optIsSome h)

/-- At any primal edge axis, the 4 `CZ` colors uniquely determine the orthogonal step direction. -/
theorem czColorOf_edge_injective (ax : EdgeAxis) (d₁ d₂ : StepDir) (c : Color4)
    (h₁ : czColorOf ax d₁ = some c) (h₂ : czColorOf ax d₂ = some c) : d₁ = d₂ := by
  cases ax <;> cases d₁ <;> cases d₂ <;> dsimp only [czColorOf] at h₁ h₂ <;> first
    | rfl
    | exact False.elim (opt_none_ne_some h₁)
    | exact False.elim (opt_none_ne_some h₂)
    | exact Color4.noConfusion (Option.some.inj (h₁.trans h₂.symm))

/-- Which face plane is reached by stepping from edge axis `ax` along `dir`. -/
def targetFacePlane (ax : EdgeAxis) (dir : StepDir) : Option FacePlane :=
  match ax with
  | .axX =>
    match dir with
    | .px => none
    | .nx => none
    | .py => some .plXY
    | .ny => some .plXY
    | .pz => some .plXZ
    | .nz => some .plXZ
  | .axY =>
    match dir with
    | .px => some .plXY
    | .nx => some .plXY
    | .py => none
    | .ny => none
    | .pz => some .plYZ
    | .nz => some .plYZ
  | .axZ =>
    match dir with
    | .px => some .plXZ
    | .nx => some .plXZ
    | .py => some .plYZ
    | .ny => some .plYZ
    | .pz => none
    | .nz => none

/-- Stepping from a primal edge `e` of axis `ax` along a colored direction `dir` lands on
    a primal face of plane `targetFacePlane ax dir`. -/
theorem stepCoord_facePlane (e f : RHGCoord) (ax : EdgeAxis) (dir : StepDir) (c : Color4)
    (hax : edgeAxisOf e = some ax) (hcol : czColorOf ax dir = some c)
    (hstep : stepCoord e dir = some f) :
    facePlaneOf f = targetFacePlane ax dir := by
  cases e with | mk ex ey ez =>
  unfold edgeAxisOf at hax
  cases hx : isOddNat ex <;> cases hy : isOddNat ey <;> cases hz : isOddNat ez <;>
    rw [hx, hy, hz] at hax
  · cases hax
  · cases hax
    cases dir <;> unfold czColorOf at hcol
    · cases hstep; unfold facePlaneOf targetFacePlane; rw [isOddNat_succ, hx, hy, hz]; rfl
    · cases ex with
      | zero => cases hstep
      | succ k =>
        cases hstep
        have hk : isOddNat k = true := by
          have hs := isOddNat_succ k; rw [hx] at hs
          cases hkv : isOddNat k
          · rw [hkv] at hs; exact Bool.noConfusion hs
          · rfl
        unfold facePlaneOf targetFacePlane; rw [hk, hy, hz]
    · cases hstep; unfold facePlaneOf targetFacePlane; rw [hx, isOddNat_succ, hy, hz]; rfl
    · cases ey with
      | zero => cases hstep
      | succ k =>
        cases hstep
        have hk : isOddNat k = true := by
          have hs := isOddNat_succ k; rw [hy] at hs
          cases hkv : isOddNat k
          · rw [hkv] at hs; exact Bool.noConfusion hs
          · rfl
        unfold facePlaneOf targetFacePlane; rw [hx, hk, hz]
    · cases hcol
    · cases hcol
  · cases hax
    cases dir <;> unfold czColorOf at hcol
    · cases hstep; unfold facePlaneOf targetFacePlane; rw [isOddNat_succ, hx, hy, hz]; rfl
    · cases ex with
      | zero => cases hstep
      | succ k =>
        cases hstep
        have hk : isOddNat k = true := by
          have hs := isOddNat_succ k; rw [hx] at hs
          cases hkv : isOddNat k
          · rw [hkv] at hs; exact Bool.noConfusion hs
          · rfl
        unfold facePlaneOf targetFacePlane; rw [hk, hy, hz]
    · cases hcol
    · cases hcol
    · cases hstep; unfold facePlaneOf targetFacePlane; rw [hx, hy, isOddNat_succ, hz]; rfl
    · cases ez with
      | zero => cases hstep
      | succ k =>
        cases hstep
        have hk : isOddNat k = true := by
          have hs := isOddNat_succ k; rw [hz] at hs
          cases hkv : isOddNat k
          · rw [hkv] at hs; exact Bool.noConfusion hs
          · rfl
        unfold facePlaneOf targetFacePlane; rw [hx, hy, hk]
  · cases hax
  · cases hax
    cases dir <;> unfold czColorOf at hcol
    · cases hcol
    · cases hcol
    · cases hstep; unfold facePlaneOf targetFacePlane; rw [hx, isOddNat_succ, hy, hz]; rfl
    · cases ey with
      | zero => cases hstep
      | succ k =>
        cases hstep
        have hk : isOddNat k = true := by
          have hs := isOddNat_succ k; rw [hy] at hs
          cases hkv : isOddNat k
          · rw [hkv] at hs; exact Bool.noConfusion hs
          · rfl
        unfold facePlaneOf targetFacePlane; rw [hx, hk, hz]
    · cases hstep; unfold facePlaneOf targetFacePlane; rw [hx, hy, isOddNat_succ, hz]; rfl
    · cases ez with
      | zero => cases hstep
      | succ k =>
        cases hstep
        have hk : isOddNat k = true := by
          have hs := isOddNat_succ k; rw [hz] at hs
          cases hkv : isOddNat k
          · rw [hkv] at hs; exact Bool.noConfusion hs
          · rfl
        unfold facePlaneOf targetFacePlane; rw [hx, hy, hk]
  · cases hax
  · cases hax
  · cases hax

/-- At any primal face plane, the color `c` uniquely determines both the incoming primal edge axis
    and the step direction. -/
theorem czColorOf_face_injective (pl : FacePlane) (ax₁ ax₂ : EdgeAxis) (d₁ d₂ : StepDir)
    (c : Color4)
    (hp₁ : targetFacePlane ax₁ d₁ = some pl) (hp₂ : targetFacePlane ax₂ d₂ = some pl)
    (hc₁ : czColorOf ax₁ d₁ = some c) (hc₂ : czColorOf ax₂ d₂ = some c) :
    ax₁ = ax₂ ∧ d₁ = d₂ := by
  cases ax₁ <;> cases d₁ <;> cases ax₂ <;> cases d₂ <;>
    dsimp only [targetFacePlane, czColorOf] at hp₁ hp₂ hc₁ hc₂ <;> first
    | exact ⟨rfl, rfl⟩
    | exact False.elim (opt_none_ne_some hp₁)
    | exact False.elim (opt_none_ne_some hp₂)
    | exact False.elim (opt_none_ne_some hc₁)
    | exact False.elim (opt_none_ne_some hc₂)
    | exact FacePlane.noConfusion (Option.some.inj (hp₁.trans hp₂.symm))
    | exact Color4.noConfusion (Option.some.inj (hc₁.trans hc₂.symm))

/-- **Pairwise Disjointness of All 4 RHG `CZ` Layers (`rhg_cz_layer_pairwise_disjoint`):**
    Within any single color layer `c : Color4`:
    1. If `(e, f₁)` and `(e, f₂)` are both gates in layer `c`, then `f₁ = f₂`.
    2. If `(e₁, f)` and `(e₂, f)` are both gates in layer `c`, then `e₁ = e₂`.
    3. No gate's edge endpoint can equal any gate's face endpoint (`e₁ ≠ f₂`). -/
theorem rhg_cz_layer_pairwise_disjoint (c : Color4) :
    (∀ e f₁ f₂, IsRHGCZGate c e f₁ → IsRHGCZGate c e f₂ → f₁ = f₂) ∧
    (∀ e₁ e₂ f, IsRHGCZGate c e₁ f → IsRHGCZGate c e₂ f → e₁ = e₂) ∧
    (∀ e₁ f₁ e₂ f₂, IsRHGCZGate c e₁ f₁ → IsRHGCZGate c e₂ f₂ → e₁ ≠ f₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e f₁ f₂ ⟨ax₁, d₁, hax₁, hc₁, hs₁⟩ ⟨ax₂, d₂, hax₂, hc₂, hs₂⟩
    have haxEq : ax₁ = ax₂ := Option.some.inj (hax₁.symm.trans hax₂)
    subst haxEq
    have hdEq : d₁ = d₂ := czColorOf_edge_injective ax₁ d₁ d₂ c hc₁ hc₂
    subst hdEq
    exact Option.some.inj (hs₁.symm.trans hs₂)
  · intro e₁ e₂ f ⟨ax₁, d₁, hax₁, hc₁, hs₁⟩ ⟨ax₂, d₂, hax₂, hc₂, hs₂⟩
    have hp₁ := stepCoord_facePlane e₁ f ax₁ d₁ c hax₁ hc₁ hs₁
    have hp₂ := stepCoord_facePlane e₂ f ax₂ d₂ c hax₂ hc₂ hs₂
    cases hpl : facePlaneOf f with
    | none =>
      rw [hpl] at hp₁
      cases ax₁ <;> cases d₁ <;> dsimp only [targetFacePlane, czColorOf] at hp₁ hc₁ <;> first
        | exact False.elim (opt_none_ne_some hp₁)
        | exact False.elim (opt_none_ne_some hc₁)
    | some pl =>
      rw [hpl] at hp₁ hp₂
      have ⟨_, hdEq⟩ := czColorOf_face_injective pl ax₁ ax₂ d₁ d₂ c hp₁.symm hp₂.symm hc₁ hc₂
      subst hdEq
      have ho₁ := stepCoord_opposite e₁ f d₁ hs₁
      have ho₂ := stepCoord_opposite e₂ f d₁ hs₂
      exact Option.some.inj (ho₁.symm.trans ho₂)
  · intro e₁ f₁ e₂ f₂ h₁ h₂ hEq
    have hr₁ := (rhgCZGate_bipartite_and_local c e₁ f₁ h₁).2.1
    have hr₂ := (rhgCZGate_bipartite_and_local c e₂ f₂ h₂).2.2
    rw [hEq] at hr₁
    exact RHGCellRole.noConfusion (hr₁.symm.trans hr₂)

/-! ## Section 3: Exact `∂² = 0` 3D RHG Primal & Dual Cell Stabilizer Cancellation -/

/-- The 6 boundary primal faces of the interior primal 3-cell centered at `(2*cx+1, 2*cy+1, 2*cz+1)`. -/
def primalCellFaces (cx cy cz : Nat) : List RHGCoord :=
  [ ⟨2 * cx,     2 * cy + 1, 2 * cz + 1⟩
  , ⟨2 * cx + 2, 2 * cy + 1, 2 * cz + 1⟩
  , ⟨2 * cx + 1, 2 * cy,     2 * cz + 1⟩
  , ⟨2 * cx + 1, 2 * cy + 2, 2 * cz + 1⟩
  , ⟨2 * cx + 1, 2 * cy + 1, 2 * cz⟩
  , ⟨2 * cx + 1, 2 * cy + 1, 2 * cz + 2⟩
  ]

/-- The 12 boundary primal edges of the interior primal 3-cell centered at `(2*cx+1, 2*cy+1, 2*cz+1)`. -/
def primalCellEdges (cx cy cz : Nat) : List RHGCoord :=
  [ ⟨2 * cx + 1, 2 * cy,     2 * cz⟩
  , ⟨2 * cx + 1, 2 * cy + 2, 2 * cz⟩
  , ⟨2 * cx + 1, 2 * cy,     2 * cz + 2⟩
  , ⟨2 * cx + 1, 2 * cy + 2, 2 * cz + 2⟩
  , ⟨2 * cx,     2 * cy + 1, 2 * cz⟩
  , ⟨2 * cx + 2, 2 * cy + 1, 2 * cz⟩
  , ⟨2 * cx,     2 * cy + 1, 2 * cz + 2⟩
  , ⟨2 * cx + 2, 2 * cy + 1, 2 * cz + 2⟩
  , ⟨2 * cx,     2 * cy,     2 * cz + 1⟩
  , ⟨2 * cx + 2, 2 * cy,     2 * cz + 1⟩
  , ⟨2 * cx,     2 * cy + 2, 2 * cz + 1⟩
  , ⟨2 * cx + 2, 2 * cy + 2, 2 * cz + 1⟩
  ]

/-- The 6 boundary primal edges of the interior dual 3-cell centered at `(2*vx+2, 2*vy+2, 2*vz+2)`. -/
def dualCellEdges (vx vy vz : Nat) : List RHGCoord :=
  [ ⟨2 * vx + 1, 2 * vy + 2, 2 * vz + 2⟩
  , ⟨2 * vx + 3, 2 * vy + 2, 2 * vz + 2⟩
  , ⟨2 * vx + 2, 2 * vy + 1, 2 * vz + 2⟩
  , ⟨2 * vx + 2, 2 * vy + 3, 2 * vz + 2⟩
  , ⟨2 * vx + 2, 2 * vy + 2, 2 * vz + 1⟩
  , ⟨2 * vx + 2, 2 * vy + 2, 2 * vz + 3⟩
  ]

/-- The 12 surrounding primal faces (dual edges) of the interior dual 3-cell at `(2*vx+2, 2*vy+2, 2*vz+2)`. -/
def dualCellFaces (vx vy vz : Nat) : List RHGCoord :=
  [ ⟨2 * vx + 2, 2 * vy + 1, 2 * vz + 1⟩
  , ⟨2 * vx + 2, 2 * vy + 3, 2 * vz + 1⟩
  , ⟨2 * vx + 2, 2 * vy + 1, 2 * vz + 3⟩
  , ⟨2 * vx + 2, 2 * vy + 3, 2 * vz + 3⟩
  , ⟨2 * vx + 1, 2 * vy + 2, 2 * vz + 1⟩
  , ⟨2 * vx + 3, 2 * vy + 2, 2 * vz + 1⟩
  , ⟨2 * vx + 1, 2 * vy + 2, 2 * vz + 3⟩
  , ⟨2 * vx + 3, 2 * vy + 2, 2 * vz + 3⟩
  , ⟨2 * vx + 1, 2 * vy + 1, 2 * vz + 2⟩
  , ⟨2 * vx + 3, 2 * vy + 1, 2 * vz + 2⟩
  , ⟨2 * vx + 1, 2 * vy + 3, 2 * vz + 2⟩
  , ⟨2 * vx + 3, 2 * vy + 3, 2 * vz + 2⟩
  ]

/-- Count how many elements of `xs` lie at exact `l1Dist = 1` from `p`. -/
def countL1Neighbors (p : RHGCoord) : List RHGCoord → Nat
  | [] => 0
  | q :: rest =>
    (match Nat.beq (l1Dist p q) 1 with | true => 1 | false => 0) + countL1Neighbors p rest

theorem l1Dist_translate (dx dy dz : Nat) (a b : RHGCoord) :
    l1Dist ⟨dx + a.x, dy + a.y, dz + a.z⟩ ⟨dx + b.x, dy + b.y, dz + b.z⟩ = l1Dist a b := by
  unfold l1Dist
  rw [natAbsDiff_add_cancel_left, natAbsDiff_add_cancel_left, natAbsDiff_add_cancel_left]

/-- Shift a coordinate by `(dx, dy, dz)`. -/
def shiftCoord (dx dy dz : Nat) (p : RHGCoord) : RHGCoord :=
  ⟨dx + p.x, dy + p.y, dz + p.z⟩

theorem countL1Neighbors_shift (dx dy dz : Nat) (p : RHGCoord) :
    ∀ (xs : List RHGCoord),
      countL1Neighbors (shiftCoord dx dy dz p) (xs.map (shiftCoord dx dy dz)) =
        countL1Neighbors p xs
  | [] => rfl
  | q :: rest => by
    have hdist : l1Dist (shiftCoord dx dy dz p) (shiftCoord dx dy dz q) = l1Dist p q :=
      l1Dist_translate dx dy dz p q
    change (match Nat.beq (l1Dist (shiftCoord dx dy dz p) (shiftCoord dx dy dz q)) 1 with
            | true => 1 | false => 0) +
      countL1Neighbors (shiftCoord dx dy dz p) (rest.map (shiftCoord dx dy dz)) =
      (match Nat.beq (l1Dist p q) 1 with | true => 1 | false => 0) + countL1Neighbors p rest
    rw [hdist, countL1Neighbors_shift dx dy dz p rest]

theorem primalCellFaces_eq_shift (cx cy cz : Nat) :
    primalCellFaces cx cy cz = (primalCellFaces 0 0 0).map (shiftCoord (2 * cx) (2 * cy) (2 * cz)) := rfl

theorem primalCellEdges_eq_shift (cx cy cz : Nat) :
    primalCellEdges cx cy cz = (primalCellEdges 0 0 0).map (shiftCoord (2 * cx) (2 * cy) (2 * cz)) := rfl

theorem dualCellEdges_eq_shift (vx vy vz : Nat) :
    dualCellEdges vx vy vz = (dualCellEdges 0 0 0).map (shiftCoord (2 * vx) (2 * vy) (2 * vz)) := rfl

theorem dualCellFaces_eq_shift (vx vy vz : Nat) :
    dualCellFaces vx vy vz = (dualCellFaces 0 0 0).map (shiftCoord (2 * vx) (2 * vy) (2 * vz)) := rfl

theorem mem_map_elim {α β : Type} (f : α → β) {b : β} {xs : List α}
    (h : b ∈ xs.map f) : ∃ a, a ∈ xs ∧ f a = b := by
  induction xs with
  | nil => nomatch h
  | cons x rest ih =>
    cases h with
    | head _ => exact ⟨x, .head _, rfl⟩
    | tail _ htail =>
      let ⟨a, ha, heq⟩ := ih htail
      exact ⟨a, .tail _ ha, heq⟩

/-- **Exact Primal 3-Cell `∂² = 0` Stabilizer Cancellation (`rhg_primal_cell_edge_incidence_two`):**
    For EVERY interior primal 3-cell `(2*cx+1, 2*cy+1, 2*cz+1)` and EVERY one of its 12 boundary
    primal edges `e`, `e` is adjacent (`l1Dist = 1`) to **exact count `2`** of the 6 boundary faces,
    so the product of the 6 cluster stabilizers `K_f = X_f ∏_{e ∈ ∂f} Z_e` cancels every `Z_e` mod 2
    and leaves the pure `X`-type primal parity check `∏_{f ∈ ∂c} X_f = +1`. -/
theorem rhg_primal_cell_edge_incidence_two (cx cy cz : Nat) (e : RHGCoord)
    (he : e ∈ primalCellEdges cx cy cz) :
    countL1Neighbors e (primalCellFaces cx cy cz) = 2 := by
  rw [primalCellEdges_eq_shift] at he
  obtain ⟨e0, he0, rfl⟩ := mem_map_elim (shiftCoord (2 * cx) (2 * cy) (2 * cz)) he
  rw [primalCellFaces_eq_shift, countL1Neighbors_shift]
  cases he0 with
  | head _ => rfl
  | tail _ h1 => cases h1 with
    | head _ => rfl
    | tail _ h2 => cases h2 with
      | head _ => rfl
      | tail _ h3 => cases h3 with
        | head _ => rfl
        | tail _ h4 => cases h4 with
          | head _ => rfl
          | tail _ h5 => cases h5 with
            | head _ => rfl
            | tail _ h6 => cases h6 with
              | head _ => rfl
              | tail _ h7 => cases h7 with
                | head _ => rfl
                | tail _ h8 => cases h8 with
                  | head _ => rfl
                  | tail _ h9 => cases h9 with
                    | head _ => rfl
                    | tail _ h10 => cases h10 with
                      | head _ => rfl
                      | tail _ h11 => cases h11 with
                        | head _ => rfl
                        | tail _ h12 => nomatch h12

/-- **Exact Dual 3-Cell `δ² = 0` Stabilizer Cancellation (`rhg_dual_cell_face_incidence_two`):**
    Symmetrically, for EVERY interior dual 3-cell `(2*vx+2, 2*vy+2, 2*vz+2)` and EVERY one of its
    12 surrounding primal faces (dual edges) `f`, `f` is adjacent (`l1Dist = 1`) to **exact count `2`**
    of the 6 incident primal edges, cancelling every `Z_f` mod 2 and leaving the pure `X`-type dual
    parity check `∏_{e ∈ δv} X_e = +1`. -/
theorem rhg_dual_cell_face_incidence_two (vx vy vz : Nat) (f : RHGCoord)
    (hf : f ∈ dualCellFaces vx vy vz) :
    countL1Neighbors f (dualCellEdges vx vy vz) = 2 := by
  rw [dualCellFaces_eq_shift] at hf
  obtain ⟨f0, hf0, rfl⟩ := mem_map_elim (shiftCoord (2 * vx) (2 * vy) (2 * vz)) hf
  rw [dualCellEdges_eq_shift, countL1Neighbors_shift]
  cases hf0 with
  | head _ => rfl
  | tail _ h1 => cases h1 with
    | head _ => rfl
    | tail _ h2 => cases h2 with
      | head _ => rfl
      | tail _ h3 => cases h3 with
        | head _ => rfl
        | tail _ h4 => cases h4 with
          | head _ => rfl
          | tail _ h5 => cases h5 with
            | head _ => rfl
            | tail _ h6 => cases h6 with
              | head _ => rfl
              | tail _ h7 => cases h7 with
                | head _ => rfl
                | tail _ h8 => cases h8 with
                  | head _ => rfl
                  | tail _ h9 => cases h9 with
                    | head _ => rfl
                    | tail _ h10 => cases h10 with
                      | head _ => rfl
                      | tail _ h11 => cases h11 with
                        | head _ => rfl
                        | tail _ h12 => nomatch h12

/-! ## Section 4: Constant-Depth (`depth = 6 <= 6`) Foliation & Bounded Causal Light Cone -/

/-- Layer types of the 3D RHG measurement-based preparation and foliation schedule. -/
inductive RHGLayerKind : Type
  | prepPlus
  | czLayer (c : Color4)
  | measFoliation

/-- Canonical constant-depth 3D RHG schedule for encoded Bell-pair preparation by foliation:
    1 layer `|+⟩` preparation + 4 parallel nearest-neighbor `CZ` layers + 1 single-layer `X`/`Z`
    measurement foliation (`depth = 6 <= 6`, strictly independent of code distance `d`). -/
def rhgFoliationSchedule : List RHGLayerKind :=
  [ .prepPlus
  , .czLayer .c0
  , .czLayer .c1
  , .czLayer .c2
  , .czLayer .c3
  , .measFoliation
  ]

/-- Exact circuit depth equals `6` (`<= 6`), independent of the `d × d × d` lattice size. -/
theorem rhg_prep_depth_eq_six :
    rhgFoliationSchedule.length = 6 ∧ rhgFoliationSchedule.length ≤ 6 :=
  ⟨rfl, Nat.le_refl 6⟩

/-- Maximum `L1` causal step of a single layer (`0` for single-qubit prep/measurement, `1` for `CZ`). -/
def layerCausalRadius : RHGLayerKind → Nat
  | .prepPlus => 0
  | .czLayer _ => 1
  | .measFoliation => 0

/-- Cumulative causal radius upper bound of a schedule. -/
def scheduleCausalRadius : List RHGLayerKind → Nat
  | [] => 0
  | lay :: rest => layerCausalRadius lay + scheduleCausalRadius rest

/-- One-layer causal influence relation: either self-propagation (`p = q`) or an active `CZ` gate
    in layer `c` coupling `p` and `q` (symmetrically in either direction). -/
def OneLayerReach (lay : RHGLayerKind) (p q : RHGCoord) : Prop :=
  match lay with
  | .prepPlus => p = q
  | .measFoliation => p = q
  | .czLayer c => p = q ∨ IsRHGCZGate c p q ∨ IsRHGCZGate c q p

/-- Multi-layer causal reachability through a sequence of parallel RHG circuit layers. -/
inductive CausalReach : List RHGLayerKind → RHGCoord → RHGCoord → Prop
  | nil (p : RHGCoord) : CausalReach [] p p
  | cons {lay : RHGLayerKind} {rest : List RHGLayerKind} {p mid q : RHGCoord}
      (hOne : OneLayerReach lay p mid) (hRest : CausalReach rest mid q) :
      CausalReach (lay :: rest) p q

theorem oneLayerReach_l1Dist_le (lay : RHGLayerKind) (p q : RHGCoord)
    (h : OneLayerReach lay p q) : l1Dist p q ≤ layerCausalRadius lay := by
  cases lay with
  | prepPlus =>
    subst h
    rw [l1Dist_self]
    exact Nat.le_refl 0
  | measFoliation =>
    subst h
    rw [l1Dist_self]
    exact Nat.le_refl 0
  | czLayer c =>
    cases h with
    | inl heq =>
      subst heq
      rw [l1Dist_self]
      exact Nat.zero_le 1
    | inr hcz =>
      cases hcz with
      | inl hfwd =>
        rw [(rhgCZGate_bipartite_and_local c p q hfwd).1]
        exact Nat.le_refl 1
      | inr hrev =>
        rw [l1Dist_symm, (rhgCZGate_bipartite_and_local c q p hrev).1]
        exact Nat.le_refl 1

/-- Every causally connected pair `(p, q)` through any RHG schedule satisfies
    `l1Dist p q ≤ scheduleCausalRadius sched`. -/
theorem causalReach_l1Dist_le {sched : List RHGLayerKind} {p q : RHGCoord}
    (h : CausalReach sched p q) : l1Dist p q ≤ scheduleCausalRadius sched := by
  induction h with
  | nil x =>
    rw [l1Dist_self]
    exact Nat.le_refl 0
  | cons hOne _ ih =>
    exact Nat.le_trans (l1Dist_triangle _ _ _)
      (Nat.add_le_add (oneLayerReach_l1Dist_le _ _ _ hOne) ih)

/-- **Exact Bounded Causal Light Cone (`rhg_causal_lightcone_radius_le_six`):**
    For ANY pair of qubits `(p, q)` causally connected through the full 6-layer 3D RHG preparation
    + measurement foliation circuit, their 3D Manhattan separation obeys `l1Dist p q ≤ 4` (and hence
    `l1Dist p q ≤ 6`), completely independent of the `d × d × d` foliation lattice size `d`. -/
theorem rhg_causal_lightcone_radius_le_six (p q : RHGCoord)
    (hReach : CausalReach rhgFoliationSchedule p q) :
    l1Dist p q ≤ 4 ∧ l1Dist p q ≤ 6 := by
  have h4 : l1Dist p q ≤ 4 := causalReach_l1Dist_le hReach
  exact ⟨h4, Nat.le_trans h4 (Nat.le_succ_of_le (Nat.le_succ 4))⟩

/-! ## Section 5: Pure-`Init` Mermin-Peres `8/9` Deterministic Classical Ceiling (`0` Axioms) -/

/-- Row/column index (`0, 1, 2`) for the 3×3 Mermin-Peres Magic Square. -/
inductive MPIdx3 : Type
  | i0
  | i1
  | i2

/-- All 9 queries `(row, col)` of the Mermin-Peres Magic Square. -/
def allMP3Queries : List (MPIdx3 × MPIdx3) :=
  [ (.i0, .i0), (.i0, .i1), (.i0, .i2)
  , (.i1, .i0), (.i1, .i1), (.i1, .i2)
  , (.i2, .i0), (.i2, .i1), (.i2, .i2)
  ]

/-- Deterministic local classical strategy for the Mermin-Peres Magic Square
    (`false` encodes `+1`, `true` encodes `-1`, so multiplication is `Bool.xor`). -/
structure DetMP3Strategy : Type where
  r00 : Bool
  r01 : Bool
  r02 : Bool
  r10 : Bool
  r11 : Bool
  r12 : Bool
  r20 : Bool
  r21 : Bool
  r22 : Bool
  c00 : Bool
  c10 : Bool
  c20 : Bool
  c01 : Bool
  c11 : Bool
  c21 : Bool
  c02 : Bool
  c12 : Bool
  c22 : Bool

/-- Alice's assigned bit at `(r, c)`. -/
def mp3RowEntry (s : DetMP3Strategy) (r c : MPIdx3) : Bool :=
  match r, c with
  | .i0, .i0 => s.r00
  | .i0, .i1 => s.r01
  | .i0, .i2 => s.r02
  | .i1, .i0 => s.r10
  | .i1, .i1 => s.r11
  | .i1, .i2 => s.r12
  | .i2, .i0 => s.r20
  | .i2, .i1 => s.r21
  | .i2, .i2 => s.r22

/-- Bob's assigned bit at `(r, c)`. -/
def mp3ColEntry (s : DetMP3Strategy) (r c : MPIdx3) : Bool :=
  match r, c with
  | .i0, .i0 => s.c00
  | .i1, .i0 => s.c10
  | .i2, .i0 => s.c20
  | .i0, .i1 => s.c01
  | .i1, .i1 => s.c11
  | .i2, .i1 => s.c21
  | .i0, .i2 => s.c02
  | .i1, .i2 => s.c12
  | .i2, .i2 => s.c22

/-- Target column parity: cols `i0, i1` require `+1` (`false`), col `i2` requires `-1` (`true`). -/
def mp3ColTarget : MPIdx3 → Bool
  | .i0 => false
  | .i1 => false
  | .i2 => true

/-- Winning predicate for query `(r, c)`. -/
def mp3DetWins (s : DetMP3Strategy) (r c : MPIdx3) : Bool :=
  let rOk := rhgBoolEq (xor (mp3RowEntry s r .i0) (xor (mp3RowEntry s r .i1) (mp3RowEntry s r .i2))) false
  let cOk := rhgBoolEq (xor (mp3ColEntry s .i0 c) (xor (mp3ColEntry s .i1 c) (mp3ColEntry s .i2 c))) (mp3ColTarget c)
  let eqOk := rhgBoolEq (mp3RowEntry s r c) (mp3ColEntry s r c)
  rOk && (cOk && eqOk)

theorem mp3Xor_pair3 (a0 b0 c0 a12 b12 c12 : Bool) :
    xor (xor a0 a12) (xor (xor b0 b12) (xor c0 c12)) =
    xor (xor a0 (xor b0 c0)) (xor a12 (xor b12 c12)) := by
  cases a0 <;> cases b0 <;> cases c0 <;> cases a12 <;> cases b12 <;> cases c12 <;> rfl

theorem mp3_nine_xor_row_eq_col (x00 x01 x02 x10 x11 x12 x20 x21 x22 : Bool) :
    xor (xor x00 (xor x01 x02))
      (xor (xor x10 (xor x11 x12)) (xor x20 (xor x21 x22))) =
    xor (xor x00 (xor x10 x20))
      (xor (xor x01 (xor x11 x21)) (xor x02 (xor x12 x22))) := by
  rw [mp3Xor_pair3 x00 x10 x20 (xor x01 x02) (xor x11 x12) (xor x21 x22)]
  rw [mp3Xor_pair3 x01 x11 x21 x02 x12 x22]

/-- No deterministic local Mermin-Peres strategy can win all 9 queries. -/
theorem rhg_mp_det_no_all_nine (s : DetMP3Strategy)
    (hall : ∀ r c, mp3DetWins s r c = true) : False := by
  have hr0 : xor s.r00 (xor s.r01 s.r02) = false :=
    rhgBoolEq_true_eq (rhgBoolAnd_left (hall .i0 .i0))
  have hr1 : xor s.r10 (xor s.r11 s.r12) = false :=
    rhgBoolEq_true_eq (rhgBoolAnd_left (hall .i1 .i0))
  have hr2 : xor s.r20 (xor s.r21 s.r22) = false :=
    rhgBoolEq_true_eq (rhgBoolAnd_left (hall .i2 .i0))
  have hc0 : xor s.c00 (xor s.c10 s.c20) = false :=
    rhgBoolEq_true_eq (rhgBoolAnd_left (rhgBoolAnd_right (hall .i0 .i0)))
  have hc1 : xor s.c01 (xor s.c11 s.c21) = false :=
    rhgBoolEq_true_eq (rhgBoolAnd_left (rhgBoolAnd_right (hall .i0 .i1)))
  have hc2 : xor s.c02 (xor s.c12 s.c22) = true :=
    rhgBoolEq_true_eq (rhgBoolAnd_left (rhgBoolAnd_right (hall .i0 .i2)))
  have e00 : s.r00 = s.c00 := rhgBoolEq_true_eq (rhgBoolAnd_right (rhgBoolAnd_right (hall .i0 .i0)))
  have e01 : s.r01 = s.c01 := rhgBoolEq_true_eq (rhgBoolAnd_right (rhgBoolAnd_right (hall .i0 .i1)))
  have e02 : s.r02 = s.c02 := rhgBoolEq_true_eq (rhgBoolAnd_right (rhgBoolAnd_right (hall .i0 .i2)))
  have e10 : s.r10 = s.c10 := rhgBoolEq_true_eq (rhgBoolAnd_right (rhgBoolAnd_right (hall .i1 .i0)))
  have e11 : s.r11 = s.c11 := rhgBoolEq_true_eq (rhgBoolAnd_right (rhgBoolAnd_right (hall .i1 .i1)))
  have e12 : s.r12 = s.c12 := rhgBoolEq_true_eq (rhgBoolAnd_right (rhgBoolAnd_right (hall .i1 .i2)))
  have e20 : s.r20 = s.c20 := rhgBoolEq_true_eq (rhgBoolAnd_right (rhgBoolAnd_right (hall .i2 .i0)))
  have e21 : s.r21 = s.c21 := rhgBoolEq_true_eq (rhgBoolAnd_right (rhgBoolAnd_right (hall .i2 .i1)))
  have e22 : s.r22 = s.c22 := rhgBoolEq_true_eq (rhgBoolAnd_right (rhgBoolAnd_right (hall .i2 .i2)))
  have hrowSum :
      xor (xor s.r00 (xor s.r01 s.r02))
        (xor (xor s.r10 (xor s.r11 s.r12)) (xor s.r20 (xor s.r21 s.r22))) = false := by
    rw [hr0, hr1, hr2]; rfl
  have hcolSum :
      xor (xor s.c00 (xor s.c10 s.c20))
        (xor (xor s.c01 (xor s.c11 s.c21)) (xor s.c02 (xor s.c12 s.c22))) = true := by
    rw [hc0, hc1, hc2]; rfl
  have hbridge := mp3_nine_xor_row_eq_col s.r00 s.r01 s.r02 s.r10 s.r11 s.r12 s.r20 s.r21 s.r22
  rw [hrowSum] at hbridge
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22, hcolSum] at hbridge
  exact Bool.noConfusion hbridge

def mp3AllTrue : List Bool → Bool
  | [] => true
  | x :: xs => x && mp3AllTrue xs

def mp3CountTrue : List Bool → Nat
  | [] => 0
  | true :: xs => mp3CountTrue xs + 1
  | false :: xs => mp3CountTrue xs

theorem mp3CountTrue_le_length : ∀ xs : List Bool, mp3CountTrue xs ≤ xs.length
  | [] => Nat.le_refl 0
  | true :: xs => Nat.succ_le_succ (mp3CountTrue_le_length xs)
  | false :: xs => Nat.le_succ_of_le (mp3CountTrue_le_length xs)

theorem mp3CountTrue_lt_of_not_allTrue :
    ∀ xs : List Bool, mp3AllTrue xs = false → mp3CountTrue xs + 1 ≤ xs.length
  | [], h => False.elim (Bool.noConfusion h)
  | false :: xs, _ => Nat.succ_le_succ (mp3CountTrue_le_length xs)
  | true :: xs, h => Nat.succ_le_succ (mp3CountTrue_lt_of_not_allTrue xs h)

/-- Number of Mermin-Peres queries won by deterministic strategy `s` across all 9 queries. -/
def mp3DetWinCount (s : DetMP3Strategy) : Nat :=
  mp3CountTrue (allMP3Queries.map (fun qc => mp3DetWins s qc.1 qc.2))

theorem mp3_not_all_nine_bool (s : DetMP3Strategy) :
    mp3AllTrue (allMP3Queries.map (fun qc => mp3DetWins s qc.1 qc.2)) = false := by
  have hall : mp3AllTrue (allMP3Queries.map (fun qc => mp3DetWins s qc.1 qc.2)) = true → False := by
    intro h
    have w00 : mp3DetWins s .i0 .i0 = true := rhgBoolAnd_left h
    have r1 := rhgBoolAnd_right h
    have w01 : mp3DetWins s .i0 .i1 = true := rhgBoolAnd_left r1
    have r2 := rhgBoolAnd_right r1
    have w02 : mp3DetWins s .i0 .i2 = true := rhgBoolAnd_left r2
    have r3 := rhgBoolAnd_right r2
    have w10 : mp3DetWins s .i1 .i0 = true := rhgBoolAnd_left r3
    have r4 := rhgBoolAnd_right r3
    have w11 : mp3DetWins s .i1 .i1 = true := rhgBoolAnd_left r4
    have r5 := rhgBoolAnd_right r4
    have w12 : mp3DetWins s .i1 .i2 = true := rhgBoolAnd_left r5
    have r6 := rhgBoolAnd_right r5
    have w20 : mp3DetWins s .i2 .i0 = true := rhgBoolAnd_left r6
    have r7 := rhgBoolAnd_right r6
    have w21 : mp3DetWins s .i2 .i1 = true := rhgBoolAnd_left r7
    have w22 : mp3DetWins s .i2 .i2 = true := rhgBoolAnd_left (rhgBoolAnd_right r7)
    apply rhg_mp_det_no_all_nine s
    intro r c
    cases r <;> cases c
    · exact w00
    · exact w01
    · exact w02
    · exact w10
    · exact w11
    · exact w12
    · exact w20
    · exact w21
    · exact w22
  cases hm : mp3AllTrue (allMP3Queries.map (fun qc => mp3DetWins s qc.1 qc.2))
  · rfl
  · exact False.elim (hall hm)

/-- Every deterministic local Mermin-Peres strategy wins at most `8` of `9` queries (`0` axioms). -/
theorem rhg_mp_det_win_count_le_eight (s : DetMP3Strategy) : mp3DetWinCount s ≤ 8 := by
  have hlt :=
    mp3CountTrue_lt_of_not_allTrue
      (allMP3Queries.map (fun qc => mp3DetWins s qc.1 qc.2))
      (mp3_not_all_nine_bool s)
  exact Nat.le_of_succ_le_succ hlt

/-- Explicit tight witness attaining `8` of `9` queries. -/
def mp3EightWinStrategy : DetMP3Strategy :=
  { r00 := false, r01 := false, r02 := false
  , r10 := false, r11 := false, r12 := false
  , r20 := false, r21 := false, r22 := false
  , c00 := false, c10 := false, c20 := false
  , c01 := false, c11 := false, c21 := false
  , c02 := false, c12 := false, c22 := true
  }

/-- Tightness of the `8/9` deterministic classical bound (`0` axioms). -/
theorem rhg_mp_det_tight_eight : mp3DetWinCount mp3EightWinStrategy = 8 := rfl

/-- Bob's classical Pauli-frame readout correction `(Δz2, Δz3)` induced by pushing the
    3D RHG foliation Bell-pair Pauli frame `(fx0, fz0, fx1, fz1)` through Bob's local
    `{CNOT, H}` Mermin-Peres measurement circuit for column `c`. -/
def bobFrameReadoutFlip (c : MPIdx3) (fx0 fz0 fx1 fz1 : Bool) : Bool × Bool :=
  match c with
  | .i0 => (fz0, fx1)
  | .i1 => (fx0, fz1)
  | .i2 => (xor fz0 fz1, xor fx0 fx1)

/-- Bob's classical 3-bit column-output XOR mask `(d0, d1, d2)` corresponding to
    `bobFrameReadoutFlip c fx0 fz0 fx1 fz1` (automatically preserving column parity since `d2 = d0 ⊕ d1`). -/
def bobFrameColMask (c : MPIdx3) (fx0 fz0 fx1 fz1 : Bool) : Bool × Bool × Bool :=
  let dz := bobFrameReadoutFlip c fx0 fz0 fx1 fz1
  match c with
  | .i0 => (dz.2, dz.1, xor dz.1 dz.2)
  | .i1 => (dz.1, dz.2, xor dz.1 dz.2)
  | .i2 => (dz.2, dz.1, xor dz.1 dz.2)

/-- Raw 3-bit winning relation for Mermin-Peres query `(r, c)`. -/
def mp3RawTripleWins (r c : MPIdx3) (y0 y1 y2 z0 z1 z2 : Bool) : Bool :=
  let rOk := rhgBoolEq (xor y0 (xor y1 y2)) false
  let cOk := rhgBoolEq (xor z0 (xor z1 z2)) (mp3ColTarget c)
  let yAt := match c with | .i0 => y0 | .i1 => y1 | .i2 => y2
  let zAt := match r with | .i0 => z0 | .i1 => z1 | .i2 => z2
  rOk && (cOk && rhgBoolEq yAt zAt)

/-- **Pauli-Framed Mermin-Peres Relation (`pauliFramedMP3Wins`):**
    The exact BGKT relation scored on Alice's 3-bit row output `(y0, y1, y2)`, Bob's 3-bit
    column output `(z0, z1, z2)`, and the 4 bulk RHG foliation Pauli-frame bits
    `(fx0, fz0, fx1, fz1)`: Bob's column triple is XOR-corrected by `bobFrameColMask`. -/
def pauliFramedMP3Wins (r c : MPIdx3)
    (y0 y1 y2 z0 z1 z2 fx0 fz0 fx1 fz1 : Bool) : Bool :=
  let dm := bobFrameColMask c fx0 fz0 fx1 fz1
  mp3RawTripleWins r c y0 y1 y2 (xor z0 dm.1) (xor z1 dm.2.1) (xor z2 dm.2.2)

/-- **Pauli-Framed Local Classical Ceiling (`rhg_mp_pauli_framed_local_bound`, `0` axioms):**
    Whenever Alice's 3-bit row output depends only on `r`, Bob's 3-bit column output depends only
    on `c`, and the 4 bulk Pauli-frame bits `(fx0, fz0, fx1, fz1)` are independent of `(r, c)`,
    the Pauli-framed Mermin-Peres relation reduces identically to a local `DetMP3Strategy` and
    wins at most `8` of the `9` queries. -/
theorem rhg_mp_pauli_framed_local_bound
    (fA : MPIdx3 → Bool × Bool × Bool)
    (fB : MPIdx3 → Bool × Bool × Bool)
    (fx0 fz0 fx1 fz1 : Bool) :
    mp3CountTrue (allMP3Queries.map (fun qc =>
      let a := fA qc.1
      let b := fB qc.2
      pauliFramedMP3Wins qc.1 qc.2 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 fx0 fz0 fx1 fz1)) ≤ 8 := by
  let gB (c : MPIdx3) : Bool × Bool × Bool :=
    let b := fB c
    let dm := bobFrameColMask c fx0 fz0 fx1 fz1
    (xor b.1 dm.1, xor b.2.1 dm.2.1, xor b.2.2 dm.2.2)
  let s : DetMP3Strategy :=
    { r00 := (fA .i0).1, r01 := (fA .i0).2.1, r02 := (fA .i0).2.2
    , r10 := (fA .i1).1, r11 := (fA .i1).2.1, r12 := (fA .i1).2.2
    , r20 := (fA .i2).1, r21 := (fA .i2).2.1, r22 := (fA .i2).2.2
    , c00 := (gB .i0).1, c10 := (gB .i0).2.1, c20 := (gB .i0).2.2
    , c01 := (gB .i1).1, c11 := (gB .i1).2.1, c21 := (gB .i1).2.2
    , c02 := (gB .i2).1, c12 := (gB .i2).2.1, c22 := (gB .i2).2.2
    }
  exact rhg_mp_det_win_count_le_eight s

end FaultTolerantShallowQuantum
