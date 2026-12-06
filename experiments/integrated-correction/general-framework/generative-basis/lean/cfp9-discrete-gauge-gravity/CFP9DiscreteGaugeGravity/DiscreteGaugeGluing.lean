import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall
import Becoming.Gluing

/-!
# Discrete Gauge Gluing, Wilson Loops, Bianchi Identity, and Scale Anchors (`CFP9DiscreteGaugeGravity.DiscreteGaugeGluing`)

AI-written (Wave 1 CFP9a, Layer L2, `Init`-only, `0` axioms `[]`, December 2026).

Formalizes finite discrete lattice gauge-gravity kinematics, holonomy invariance,
combinatorial Bianchi cancellation, Gribov global gauge-fixing obstructions via
`Becoming.ParitySystem`, and bilateral UV+IR scale-anchor necessity via
`Becoming.Kernel.Modal`:

1. **Finite 2D/3D/4D Lattice Complexes (`LatticeDim`, `LatticeComplex`, `boundary_of_boundary_zero`):**
   Explicit vertex, edge, plaquette, and 3-cell lists with mod-2 boundary incidence maps
   `d1`, `d2`, `d3` and constructive proofs that `∂₁(∂₂ c₂) = 0` and `∂₂(∂₃ c₃) = 0`.
2. **Discrete Gauge Groupoid & Holonomy (`GaugeGroup`, `EdgeConn`, `VertexGauge`, `gaugeTransform`, `pathHolonomy`, `wilsonLoop`):**
   `structure`-only gauge group (zero `class`/`instance` declarations), oriented edge
   transport, inductive `LatticePath` groupoid composition/reversal, and Wilson loop
   evaluation at base vertices.
3. **Wilson Loop Invariance (`abelian_wilson_loop_gauge_invariant`, `nonabelian_wilson_loop_conjugacy_invariant`):**
   Exact gauge invariance for abelian `GaugeGroup` connections and exact base-vertex
   conjugacy invariance `grp.conj (g v0) (wilsonLoop ...)` for general non-abelian `GaugeGroup`.
4. **Discrete Bianchi Identity (`discrete_bianchi_identity`, `cube_abelian_bianchi_identity`, `cube_nonabelian_bianchi_identity`):**
   Constructive cancellation of 3-cell boundary plaquette flux directly from `∂₂(∂₃ c) = 0`
   via `Becoming.oddOver_swap`, plus an explicit 3-cube witness (`cubeComplex`) with both
   abelian 6-face product cancellation and non-abelian 6-face whiskered loop cancellation.
5. **Gribov Global Gauge-Fixing Obstruction (`GaugePatchNet`, `HasGlobalGaugeSection`, `gribov_obstruction_forbids_global_section`, `gribov_iff_parity_contradiction`):**
   Direct equivalence to `Becoming.ParitySystem` / `Becoming.NoGlobal`, plus a concrete
   frustrated 3-link `Z₂` cycle witness (`frustratedZ2CycleNet`) where every local patch
   admits a section in context (`Becoming.Unforced`) while no global gauge-fixing section exists.
6. **Bilateral Scale-Anchor Necessity (`unanchored_scale_shift_blinds_observables`, `bilateral_scale_anchor_restores_uniqueness`):**
   One-sided / unanchored UV-only or IR-only scale shifts induce `Becoming.Kernel.Modal.Closed`
   indistinguishability blinding scale-coupled observables (`agree_refutes_closed_cert` and
   `ParamIndep`), while anchoring both UV lattice spacing and IR reference strictly refines
   coarse shift-equivalence and restores unique exact readout (`widening_refines_separates`
   and `exactSummary_iff_fibers`).

## Scope & Limitations (Rule 2 Admission Card)

- **Proved inside this module:** Constructive `0`-axiom algebraic, homological, and
  relational laws over finite lattice complexes, explicit `GaugeGroup` structures, finite
  `Z₂` patch systems, and discrete `ScaleState` models.
- **Not proved and outside this module:** Continuum `SU(N)` Yang–Mills existence or mass
  gap, infinite-volume continuum limits, empirical calibration of lattice spacing or IR
  reference scales on physical substrates, or certification of continuum gauge-fixing safety
  from finite lattice samples (`NEVER_CERTIFIED_BY_FINITE_LOGS`; empirical correspondence
  and normative orientation lie outside dynamical laws).
-/

namespace CFP9DiscreteGaugeGravity

universe u v w

/-! ## 0. Primitive `Bool` Helpers (`0` Axioms) -/

theorem bool_and_comm : ∀ a b : Bool, (a && b) = (b && a)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem bool_and_assoc : ∀ a b c : Bool, ((a && b) && c) = (a && (b && c))
  | false, _, _ => rfl
  | true, _, _ => rfl

theorem bool_false_and : ∀ b : Bool, (false && b) = false :=
  fun _ => rfl

theorem oddOver_and_left {α : Type} (b : Bool) (q : α → Bool) :
    ∀ l : List α, Becoming.oddOver l (fun a => b && q a) = (b && Becoming.oddOver l q)
  | [] => (bool_and_comm b false).symm
  | a :: l =>
    (Becoming.oddOver_congr (fun x _ => bool_and_comm b (q x)) (l := a :: l)).trans
      ((Becoming.oddOver_and q b (a :: l)).trans (bool_and_comm (Becoming.oddOver (a :: l) q) b))

theorem oddOver_bilinear_assoc {α β : Type}
    (xs : List α) (ys : List β) (f : α → Bool) (g : α → β → Bool) (h : β → Bool) :
    Becoming.oddOver ys (fun b => Becoming.oddOver xs (fun a => f a && g a b) && h b) =
      Becoming.oddOver xs (fun a => f a && Becoming.oddOver ys (fun b => g a b && h b)) :=
  (Becoming.oddOver_congr (fun b _ => (Becoming.oddOver_and (fun a => f a && g a b) (h b) xs).symm)
      (l := ys)).trans
    ((Becoming.oddOver_swap (fun (b : β) (a : α) => (f a && g a b) && h b) xs ys).trans
      ((Becoming.oddOver_congr (fun a _ =>
          (Becoming.oddOver_congr (fun b _ => bool_and_assoc (f a) (g a b) (h b)) (l := ys)).trans
            (oddOver_and_left (f a) (fun b => g a b && h b) ys)) (l := xs))))

/-! ## 1. Finite 2D/3D/4D Lattice Complexes & `∂² = 0` -/

/-- Supported finite lattice dimensions (`2D`, `3D`, `4D`). -/
inductive LatticeDim where
  | dim2
  | dim3
  | dim4

/-- Ambient dimension as a natural number (`2`, `3`, or `4`). -/
def LatticeDim.toNat : LatticeDim → Nat
  | .dim2 => 2
  | .dim3 => 3
  | .dim4 => 4

/-- Whether the lattice dimension supports non-trivial 3-cells (`3D` and `4D`). -/
def LatticeDim.has3Cells : LatticeDim → Bool
  | .dim2 => false
  | .dim3 => true
  | .dim4 => true

/-- Finite lattice complex with explicit boundary incidence maps `d1`, `d2`, `d3` over `Z₂`
and constructive `∂₁ ∘ ∂₂ = 0` and `∂₂ ∘ ∂₃ = 0` invariants. -/
structure LatticeComplex (V E P C3 : Type) where
  dim : LatticeDim
  verts : List V
  edges : List E
  plaqs : List P
  cells3 : List C3
  src : E → V
  dst : E → V
  d1 : E → V → Bool
  d2 : P → E → Bool
  d3 : C3 → P → Bool
  d1_d2_zero : ∀ p v, Becoming.oddOver edges (fun e => d2 p e && d1 e v) = false
  d2_d3_zero : ∀ c e, Becoming.oddOver plaqs (fun p => d3 c p && d2 p e) = false

/-- Boundary operator `∂₁` mapping an edge 1-chain to a vertex 0-chain. -/
def boundary1 {V E P C3 : Type} (lc : LatticeComplex V E P C3) (c1 : E → Bool) (v : V) : Bool :=
  Becoming.oddOver lc.edges (fun e => c1 e && lc.d1 e v)

/-- Boundary operator `∂₂` mapping a plaquette 2-chain to an edge 1-chain. -/
def boundary2 {V E P C3 : Type} (lc : LatticeComplex V E P C3) (c2 : P → Bool) (e : E) : Bool :=
  Becoming.oddOver lc.plaqs (fun p => c2 p && lc.d2 p e)

/-- Boundary operator `∂₃` mapping a 3-cell 3-chain to a plaquette 2-chain. -/
def boundary3 {V E P C3 : Type} (lc : LatticeComplex V E P C3) (c3 : C3 → Bool) (p : P) : Bool :=
  Becoming.oddOver lc.cells3 (fun c => c3 c && lc.d3 c p)

/-- **Homological Boundary-of-Boundary Cancellation (`boundary_of_boundary_zero`):**
On any `LatticeComplex`, `∂₁(∂₂ c₂) = 0` for every 2-chain `c₂` and `∂₂(∂₃ c₃) = 0` for
every 3-chain `c₃`. -/
theorem boundary_of_boundary_zero {V E P C3 : Type} (lc : LatticeComplex V E P C3) :
    (∀ c2 v, boundary1 lc (boundary2 lc c2) v = false) ∧
    (∀ c3 e, boundary2 lc (boundary3 lc c3) e = false) :=
  ⟨fun c2 v =>
     (oddOver_bilinear_assoc lc.plaqs lc.edges c2 lc.d2 (fun e => lc.d1 e v)).trans
       (Becoming.oddOver_false (l := lc.plaqs) fun p _ =>
         (congrArg (c2 p && ·) (lc.d1_d2_zero p v)).trans
           ((bool_and_comm (c2 p) false).trans rfl)),
   fun c3 e =>
     (oddOver_bilinear_assoc lc.cells3 lc.plaqs c3 lc.d3 (fun p => lc.d2 p e)).trans
       (Becoming.oddOver_false (l := lc.cells3) fun c _ =>
         (congrArg (c3 c && ·) (lc.d2_d3_zero c e)).trans
           ((bool_and_comm (c3 c) false).trans rfl))⟩

/-! ## 2. Discrete Gauge Group, Groupoid Paths, and Holonomy -/

/-- Explicit `structure`-only discrete/abstract gauge group (zero `class` or `instance`). -/
structure GaugeGroup (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

namespace GaugeGroup

/-- Conjugation action `g * x * g⁻¹`. -/
def conj {G : Type u} (grp : GaugeGroup G) (g x : G) : G :=
  grp.mul (grp.mul g x) (grp.inv g)

/-- Commutativity predicate for abelian gauge groups. -/
def Abelian {G : Type u} (grp : GaugeGroup G) : Prop :=
  ∀ a b, grp.mul a b = grp.mul b a

theorem eq_inv_of_mul_eq_one {G : Type u} (grp : GaugeGroup G) {x y : G}
    (h : grp.mul x y = grp.one) : x = grp.inv y :=
  calc x
      = grp.mul x grp.one := (grp.mul_one x).symm
    _ = grp.mul x (grp.mul y (grp.inv y)) := congrArg (grp.mul x) (grp.mul_inv_cancel y).symm
    _ = grp.mul (grp.mul x y) (grp.inv y) := (grp.mul_assoc x y (grp.inv y)).symm
    _ = grp.mul grp.one (grp.inv y) := congrArg (grp.mul · (grp.inv y)) h
    _ = grp.inv y := grp.one_mul (grp.inv y)

theorem inv_inv {G : Type u} (grp : GaugeGroup G) (a : G) : grp.inv (grp.inv a) = a :=
  (grp.eq_inv_of_mul_eq_one (grp.mul_inv_cancel a)).symm

theorem inv_one {G : Type u} (grp : GaugeGroup G) : grp.inv grp.one = grp.one :=
  (grp.eq_inv_of_mul_eq_one (grp.one_mul grp.one)).symm

theorem inv_mul {G : Type u} (grp : GaugeGroup G) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv b) (grp.inv a) :=
  (grp.eq_inv_of_mul_eq_one
    (calc grp.mul (grp.mul (grp.inv b) (grp.inv a)) (grp.mul a b)
        = grp.mul (grp.inv b) (grp.mul (grp.inv a) (grp.mul a b)) := grp.mul_assoc _ _ _
      _ = grp.mul (grp.inv b) (grp.mul (grp.mul (grp.inv a) a) b) :=
          congrArg (grp.mul (grp.inv b)) (grp.mul_assoc _ _ _).symm
      _ = grp.mul (grp.inv b) (grp.mul grp.one b) :=
          congrArg (fun z => grp.mul (grp.inv b) (grp.mul z b)) (grp.inv_mul_cancel a)
      _ = grp.mul (grp.inv b) b := congrArg (grp.mul (grp.inv b)) (grp.one_mul b)
      _ = grp.one := grp.inv_mul_cancel b)).symm

theorem conj_abelian {G : Type u} (grp : GaugeGroup G) (hAb : grp.Abelian) (g x : G) :
    grp.conj g x = x :=
  calc grp.conj g x
      = grp.mul (grp.mul g x) (grp.inv g) := rfl
    _ = grp.mul (grp.mul x g) (grp.inv g) := congrArg (grp.mul · (grp.inv g)) (hAb g x)
    _ = grp.mul x (grp.mul g (grp.inv g)) := grp.mul_assoc x g (grp.inv g)
    _ = grp.mul x grp.one := congrArg (grp.mul x) (grp.mul_inv_cancel g)
    _ = x := grp.mul_one x

theorem mul_inv_head {G : Type u} (grp : GaugeGroup G) (a b : G) :
    grp.mul a (grp.mul (grp.inv a) b) = b :=
  (grp.mul_assoc a (grp.inv a) b).symm.trans
    ((congrArg (grp.mul · b) (grp.mul_inv_cancel a)).trans (grp.one_mul b))

theorem inv_mul_head {G : Type u} (grp : GaugeGroup G) (a b : G) :
    grp.mul (grp.inv a) (grp.mul a b) = b :=
  (grp.mul_assoc (grp.inv a) a b).symm.trans
    ((congrArg (grp.mul · b) (grp.inv_mul_cancel a)).trans (grp.one_mul b))

end GaugeGroup

/-- Concrete `Z₂` (`Bool`) abelian gauge group under `Becoming.addParity`. -/
def z2GaugeGroup : GaugeGroup Bool where
  one := false
  mul := Becoming.addParity
  inv := fun b => b
  mul_assoc := Becoming.addParity_assoc
  one_mul := fun _ => rfl
  mul_one := Becoming.addParity_false
  inv_mul_cancel := Becoming.addParity_self
  mul_inv_cancel := Becoming.addParity_self

theorem z2GaugeGroup_abelian : z2GaugeGroup.Abelian
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

/-- Edge connection assigning a group element to each oriented lattice edge. -/
def EdgeConn (E : Type u) (G : Type v) : Type (max u v) := E → G

/-- Vertex gauge assignment assigning a local gauge transformation at each vertex. -/
def VertexGauge (V : Type u) (G : Type v) : Type (max u v) := V → G

/-- Traversal direction along an edge. -/
inductive EdgeDir where
  | fwd
  | bwd

def EdgeDir.flip : EdgeDir → EdgeDir
  | .fwd => .bwd
  | .bwd => .fwd

/-- An oriented edge step. -/
structure OrientedEdge (E : Type u) where
  edge : E
  dir : EdgeDir

def OrientedEdge.rev {E : Type u} (oe : OrientedEdge E) : OrientedEdge E :=
  ⟨oe.edge, oe.dir.flip⟩

def stepSrc {V : Type u} {E : Type v} (src dst : E → V) (oe : OrientedEdge E) : V :=
  match oe.dir with
  | .fwd => src oe.edge
  | .bwd => dst oe.edge

def stepDst {V : Type u} {E : Type v} (src dst : E → V) (oe : OrientedEdge E) : V :=
  match oe.dir with
  | .fwd => dst oe.edge
  | .bwd => src oe.edge

theorem stepSrc_rev {V : Type u} {E : Type v} (src dst : E → V) (oe : OrientedEdge E) :
    stepSrc src dst oe.rev = stepDst src dst oe := by
  cases oe with
  | mk _ d => cases d <;> rfl

theorem stepDst_rev {V : Type u} {E : Type v} (src dst : E → V) (oe : OrientedEdge E) :
    stepDst src dst oe.rev = stepSrc src dst oe := by
  cases oe with
  | mk _ d => cases d <;> rfl

/-- Parallel transport along one oriented edge step. -/
def stepTransport {G : Type w} {E : Type v} (grp : GaugeGroup G)
    (U : EdgeConn E G) (oe : OrientedEdge E) : G :=
  match oe.dir with
  | .fwd => U oe.edge
  | .bwd => grp.inv (U oe.edge)

theorem stepTransport_rev {G : Type w} {E : Type v} (grp : GaugeGroup G)
    (U : EdgeConn E G) (oe : OrientedEdge E) :
    stepTransport grp U oe.rev = grp.inv (stepTransport grp U oe) := by
  cases oe with
  | mk e d =>
    cases d with
    | fwd => rfl
    | bwd => exact (grp.inv_inv (U e)).symm

/-- Local gauge transformation of an edge connection: `U'(e) = g(src e) * U(e) * g(dst e)⁻¹`. -/
def gaugeTransform {V : Type u} {E : Type v} {G : Type w}
    (grp : GaugeGroup G) (src dst : E → V)
    (g : VertexGauge V G) (U : EdgeConn E G) : EdgeConn E G :=
  fun e => grp.mul (g (src e)) (grp.mul (U e) (grp.inv (g (dst e))))

theorem stepTransport_gaugeTransform {V : Type u} {E : Type v} {G : Type w}
    (grp : GaugeGroup G) (src dst : E → V)
    (g : VertexGauge V G) (U : EdgeConn E G) (oe : OrientedEdge E) :
    stepTransport grp (gaugeTransform grp src dst g U) oe =
      grp.mul (g (stepSrc src dst oe))
        (grp.mul (stepTransport grp U oe) (grp.inv (g (stepDst src dst oe)))) := by
  cases oe with
  | mk e d =>
    cases d with
    | fwd => rfl
    | bwd =>
      calc grp.inv (grp.mul (g (src e)) (grp.mul (U e) (grp.inv (g (dst e)))))
          = grp.mul (grp.inv (grp.mul (U e) (grp.inv (g (dst e))))) (grp.inv (g (src e))) :=
              grp.inv_mul _ _
        _ = grp.mul (grp.mul (grp.inv (grp.inv (g (dst e)))) (grp.inv (U e)))
              (grp.inv (g (src e))) :=
              congrArg (grp.mul · (grp.inv (g (src e)))) (grp.inv_mul _ _)
        _ = grp.mul (grp.mul (g (dst e)) (grp.inv (U e))) (grp.inv (g (src e))) :=
              congrArg (fun z => grp.mul (grp.mul z (grp.inv (U e))) (grp.inv (g (src e))))
                (grp.inv_inv _)
        _ = grp.mul (g (dst e)) (grp.mul (grp.inv (U e)) (grp.inv (g (src e)))) :=
              grp.mul_assoc _ _ _

/-- Groupoid morphism (lattice path) from vertex `u` to vertex `v`. -/
inductive LatticePath {V : Type u} {E : Type v} (src dst : E → V) : V → V → Type (max u v) where
  | nil (v : V) : LatticePath src dst v v
  | cons {u w z : V} (oe : OrientedEdge E)
      (hSrc : stepSrc src dst oe = u) (hDst : stepDst src dst oe = w)
      (rest : LatticePath src dst w z) : LatticePath src dst u z

/-- Groupoid composition of contiguous lattice paths. -/
def pathAppend {V : Type u} {E : Type v} {src dst : E → V} :
    {u w z : V} → LatticePath src dst u w → LatticePath src dst w z → LatticePath src dst u z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons oe hSrc hDst rest, q => .cons oe hSrc hDst (pathAppend rest q)

/-- Groupoid reversal of a lattice path. -/
def pathRev {V : Type u} {E : Type v} {src dst : E → V} :
    {u v : V} → LatticePath src dst u v → LatticePath src dst v u
  | _, _, .nil v => .nil v
  | u, _, .cons oe hSrc hDst rest =>
    pathAppend (pathRev rest)
      (.cons oe.rev ((stepSrc_rev src dst oe).trans hDst)
        ((stepDst_rev src dst oe).trans hSrc) (.nil u))

/-- Ordered path holonomy under connection `U`. -/
def pathHolonomy {V : Type u} {E : Type v} {G : Type w}
    (grp : GaugeGroup G) (src dst : E → V) (U : EdgeConn E G) :
    {u v : V} → LatticePath src dst u v → G
  | _, _, .nil _ => grp.one
  | _, _, .cons oe _ _ rest => grp.mul (stepTransport grp U oe) (pathHolonomy grp src dst U rest)

theorem pathHolonomy_append {V : Type u} {E : Type v} {G : Type w}
    (grp : GaugeGroup G) (src dst : E → V) (U : EdgeConn E G) :
    ∀ {u w z : V} (p : LatticePath src dst u w) (q : LatticePath src dst w z),
      pathHolonomy grp src dst U (pathAppend p q) =
        grp.mul (pathHolonomy grp src dst U p) (pathHolonomy grp src dst U q)
  | _, _, _, .nil _, q => (grp.one_mul (pathHolonomy grp src dst U q)).symm
  | _, _, _, .cons oe _ _ rest, q =>
    (congrArg (grp.mul (stepTransport grp U oe)) (pathHolonomy_append grp src dst U rest q)).trans
      (grp.mul_assoc _ _ _).symm

theorem pathHolonomy_rev {V : Type u} {E : Type v} {G : Type w}
    (grp : GaugeGroup G) (src dst : E → V) (U : EdgeConn E G) :
    ∀ {u v : V} (p : LatticePath src dst u v),
      pathHolonomy grp src dst U (pathRev p) = grp.inv (pathHolonomy grp src dst U p)
  | _, _, .nil _ => grp.inv_one.symm
  | _, _, .cons oe hSrc hDst rest =>
    calc pathHolonomy grp src dst U (pathRev (.cons oe hSrc hDst rest))
        = grp.mul (pathHolonomy grp src dst U (pathRev rest))
            (grp.mul (stepTransport grp U oe.rev) grp.one) :=
            pathHolonomy_append grp src dst U (pathRev rest) _
      _ = grp.mul (grp.inv (pathHolonomy grp src dst U rest))
            (grp.mul (grp.inv (stepTransport grp U oe)) grp.one) :=
            congr (congrArg grp.mul (pathHolonomy_rev grp src dst U rest))
              (congrArg (grp.mul · grp.one) (stepTransport_rev grp U oe))
      _ = grp.mul (grp.inv (pathHolonomy grp src dst U rest))
            (grp.inv (stepTransport grp U oe)) :=
            congrArg (grp.mul _) (grp.mul_one _)
      _ = grp.inv (grp.mul (stepTransport grp U oe) (pathHolonomy grp src dst U rest)) :=
            (grp.inv_mul _ _).symm

/-- Wilson loop holonomy evaluated on a closed lattice loop based at `v0`. -/
def wilsonLoop {V : Type u} {E : Type v} {G : Type w}
    (grp : GaugeGroup G) (src dst : E → V) (U : EdgeConn E G)
    {v0 : V} (loop : LatticePath src dst v0 v0) : G :=
  pathHolonomy grp src dst U loop

/-! ## 3. Wilson Loop Gauge Invariance (Abelian & Non-Abelian) -/

/-- Under a vertex gauge transformation `g`, open path holonomy transforms covariantly at its
endpoints: `Hol(g · U, p) = g(u) * Hol(U, p) * g(v)⁻¹`. -/
theorem pathHolonomy_gaugeTransform {V : Type u} {E : Type v} {G : Type w}
    (grp : GaugeGroup G) (src dst : E → V)
    (g : VertexGauge V G) (U : EdgeConn E G) :
    ∀ {u v : V} (p : LatticePath src dst u v),
      pathHolonomy grp src dst (gaugeTransform grp src dst g U) p =
        grp.mul (g u) (grp.mul (pathHolonomy grp src dst U p) (grp.inv (g v)))
  | _, _, .nil v =>
    calc grp.one
        = grp.mul (g v) (grp.inv (g v)) := (grp.mul_inv_cancel (g v)).symm
      _ = grp.mul (g v) (grp.mul grp.one (grp.inv (g v))) :=
          congrArg (grp.mul (g v)) (grp.one_mul (grp.inv (g v))).symm
  | u, z, .cons (w := w) oe hSrc hDst rest =>
    have ih := pathHolonomy_gaugeTransform grp src dst g U rest
    have hStep : stepTransport grp (gaugeTransform grp src dst g U) oe =
        grp.mul (g u) (grp.mul (stepTransport grp U oe) (grp.inv (g w))) :=
      Eq.subst (motive := fun x =>
          stepTransport grp (gaugeTransform grp src dst g U) oe =
            grp.mul (g x) (grp.mul (stepTransport grp U oe) (grp.inv (g w))))
        hSrc
        (Eq.subst (motive := fun y =>
            stepTransport grp (gaugeTransform grp src dst g U) oe =
              grp.mul (g (stepSrc src dst oe)) (grp.mul (stepTransport grp U oe) (grp.inv (g y))))
          hDst (stepTransport_gaugeTransform grp src dst g U oe))
    calc grp.mul (stepTransport grp (gaugeTransform grp src dst g U) oe)
            (pathHolonomy grp src dst (gaugeTransform grp src dst g U) rest)
        = grp.mul (grp.mul (g u) (grp.mul (stepTransport grp U oe) (grp.inv (g w))))
            (grp.mul (g w) (grp.mul (pathHolonomy grp src dst U rest) (grp.inv (g z)))) :=
            congr (congrArg grp.mul hStep) ih
      _ = grp.mul (g u) (grp.mul (grp.mul (stepTransport grp U oe) (grp.inv (g w)))
            (grp.mul (g w) (grp.mul (pathHolonomy grp src dst U rest) (grp.inv (g z))))) :=
            grp.mul_assoc _ _ _
      _ = grp.mul (g u) (grp.mul (stepTransport grp U oe) (grp.mul (grp.inv (g w))
            (grp.mul (g w) (grp.mul (pathHolonomy grp src dst U rest) (grp.inv (g z)))))) :=
            congrArg (grp.mul (g u)) (grp.mul_assoc _ _ _)
      _ = grp.mul (g u) (grp.mul (stepTransport grp U oe) (grp.mul (grp.mul (grp.inv (g w)) (g w))
            (grp.mul (pathHolonomy grp src dst U rest) (grp.inv (g z))))) :=
            congrArg (fun x => grp.mul (g u) (grp.mul (stepTransport grp U oe) x))
              (grp.mul_assoc _ _ _).symm
      _ = grp.mul (g u) (grp.mul (stepTransport grp U oe) (grp.mul grp.one
            (grp.mul (pathHolonomy grp src dst U rest) (grp.inv (g z))))) :=
            congrArg (fun x => grp.mul (g u) (grp.mul (stepTransport grp U oe)
              (grp.mul x (grp.mul (pathHolonomy grp src dst U rest) (grp.inv (g z))))))
              (grp.inv_mul_cancel (g w))
      _ = grp.mul (g u) (grp.mul (stepTransport grp U oe)
            (grp.mul (pathHolonomy grp src dst U rest) (grp.inv (g z)))) :=
            congrArg (fun x => grp.mul (g u) (grp.mul (stepTransport grp U oe) x))
              (grp.one_mul _)
      _ = grp.mul (g u) (grp.mul (grp.mul (stepTransport grp U oe)
            (pathHolonomy grp src dst U rest)) (grp.inv (g z))) :=
            congrArg (grp.mul (g u)) (grp.mul_assoc _ _ _).symm

/-- **Non-Abelian Wilson Loop Conjugacy Invariance (`nonabelian_wilson_loop_conjugacy_invariant`):**
For any general (non-abelian) `GaugeGroup`, a Wilson loop based at `v0` transforms solely
by conjugation by `g v0`. -/
theorem nonabelian_wilson_loop_conjugacy_invariant {V : Type u} {E : Type v} {G : Type w}
    (grp : GaugeGroup G) (src dst : E → V) (g : VertexGauge V G) (U : EdgeConn E G)
    {v0 : V} (loop : LatticePath src dst v0 v0) :
    wilsonLoop grp src dst (gaugeTransform grp src dst g U) loop =
      grp.conj (g v0) (wilsonLoop grp src dst U loop) :=
  (pathHolonomy_gaugeTransform grp src dst g U loop).trans (grp.mul_assoc _ _ _).symm

/-- Any conjugation-invariant class observable (e.g. trace) of a non-abelian Wilson loop is
strictly gauge invariant. -/
theorem nonabelian_wilson_class_observable_invariant {V : Type u} {E : Type v}
    {G : Type w} {Obs : Type}
    (grp : GaugeGroup G) (obs : G → Obs) (hClass : ∀ k x, obs (grp.conj k x) = obs x)
    (src dst : E → V) (g : VertexGauge V G) (U : EdgeConn E G)
    {v0 : V} (loop : LatticePath src dst v0 v0) :
    obs (wilsonLoop grp src dst (gaugeTransform grp src dst g U) loop) =
      obs (wilsonLoop grp src dst U loop) :=
  (congrArg obs (nonabelian_wilson_loop_conjugacy_invariant grp src dst g U loop)).trans
    (hClass (g v0) (wilsonLoop grp src dst U loop))

/-- **Abelian Wilson Loop Exact Gauge Invariance (`abelian_wilson_loop_gauge_invariant`):**
For any abelian `GaugeGroup`, a Wilson loop is strictly invariant under all vertex gauge
transformations. -/
theorem abelian_wilson_loop_gauge_invariant {V : Type u} {E : Type v} {G : Type w}
    (grp : GaugeGroup G) (hAb : grp.Abelian) (src dst : E → V)
    (g : VertexGauge V G) (U : EdgeConn E G)
    {v0 : V} (loop : LatticePath src dst v0 v0) :
    wilsonLoop grp src dst (gaugeTransform grp src dst g U) loop =
      wilsonLoop grp src dst U loop :=
  (nonabelian_wilson_loop_conjugacy_invariant grp src dst g U loop).trans
    (grp.conj_abelian hAb (g v0) (wilsonLoop grp src dst U loop))

/-! ## 4. Discrete Bianchi Identity on 3-Cells & Explicit 3-Cube Witness -/

/-- Plaquette flux for a `Z₂` edge connection `A : EdgeConn E Bool`. -/
def plaqFlux {V E P C3 : Type} (lc : LatticeComplex V E P C3)
    (A : EdgeConn E Bool) (p : P) : Bool :=
  Becoming.oddOver lc.edges (fun e => lc.d2 p e && A e)

/-- Total boundary plaquette flux around a 3-cell `c`. -/
def bianchiCellFlux {V E P C3 : Type} (lc : LatticeComplex V E P C3)
    (A : EdgeConn E Bool) (c : C3) : Bool :=
  Becoming.oddOver lc.plaqs (fun p => lc.d3 c p && plaqFlux lc A p)

/-- **General Discrete Bianchi Identity (`discrete_bianchi_identity`):**
On any `LatticeComplex`, the plaquette flux summed over the boundary `∂₃ c` of any 3-cell
cancels identically via `∂₂(∂₃ c) = 0` (`lc.d2_d3_zero`). -/
theorem discrete_bianchi_identity {V E P C3 : Type} (lc : LatticeComplex V E P C3)
    (A : EdgeConn E Bool) (c : C3) :
    bianchiCellFlux lc A c = false :=
  (oddOver_bilinear_assoc lc.plaqs lc.edges (lc.d3 c) lc.d2 A).symm.trans
    (Becoming.oddOver_false (l := lc.edges) fun e _ =>
      (congrArg (· && A e) (lc.d2_d3_zero c e)).trans (bool_false_and (A e)))

/-! ### Explicit 3-Cube Complex (`CubeComplex`) and 6-Face Bianchi Identities -/

inductive CubeVertex where
  | v000 | v100 | v010 | v110 | v001 | v101 | v011 | v111

inductive CubeEdge where
  | ex00 | ex10 | ex01 | ex11
  | ey00 | ey10 | ey01 | ey11
  | ez00 | ez10 | ez01 | ez11

inductive CubePlaq where
  | fx0 | fx1 | fy0 | fy1 | fz0 | fz1

inductive CubeCell where
  | unitCube

def cubeVerts : List CubeVertex :=
  [.v000, .v100, .v010, .v110, .v001, .v101, .v011, .v111]

def cubeEdges : List CubeEdge :=
  [.ex00, .ex10, .ex01, .ex11, .ey00, .ey10, .ey01, .ey11, .ez00, .ez10, .ez01, .ez11]

def cubePlaqs : List CubePlaq :=
  [.fx0, .fx1, .fy0, .fy1, .fz0, .fz1]

def cubeCells : List CubeCell := [.unitCube]

def cubeVertIdx : CubeVertex → Nat
  | .v000 => 0
  | .v100 => 1
  | .v010 => 2
  | .v110 => 3
  | .v001 => 4
  | .v101 => 5
  | .v011 => 6
  | .v111 => 7

def cubeVertEq (a b : CubeVertex) : Bool :=
  Nat.beq (cubeVertIdx a) (cubeVertIdx b)

def cubeSrc : CubeEdge → CubeVertex
  | .ex00 => .v000 | .ex10 => .v010 | .ex01 => .v001 | .ex11 => .v011
  | .ey00 => .v000 | .ey10 => .v100 | .ey01 => .v001 | .ey11 => .v101
  | .ez00 => .v000 | .ez10 => .v100 | .ez01 => .v010 | .ez11 => .v110

def cubeDst : CubeEdge → CubeVertex
  | .ex00 => .v100 | .ex10 => .v110 | .ex01 => .v101 | .ex11 => .v111
  | .ey00 => .v010 | .ey10 => .v110 | .ey01 => .v011 | .ey11 => .v111
  | .ez00 => .v001 | .ez10 => .v101 | .ez01 => .v011 | .ez11 => .v111

def cubeD1 (e : CubeEdge) (v : CubeVertex) : Bool :=
  Becoming.addParity (cubeVertEq v (cubeSrc e)) (cubeVertEq v (cubeDst e))

def cubeD2 : CubePlaq → CubeEdge → Bool
  | .fz0 => fun e => match e with
    | .ex00 => true | .ex10 => true | .ex01 => false | .ex11 => false
    | .ey00 => true | .ey10 => true | .ey01 => false | .ey11 => false
    | .ez00 => false | .ez10 => false | .ez01 => false | .ez11 => false
  | .fz1 => fun e => match e with
    | .ex00 => false | .ex10 => false | .ex01 => true | .ex11 => true
    | .ey00 => false | .ey10 => false | .ey01 => true | .ey11 => true
    | .ez00 => false | .ez10 => false | .ez01 => false | .ez11 => false
  | .fy0 => fun e => match e with
    | .ex00 => true | .ex10 => false | .ex01 => true | .ex11 => false
    | .ey00 => false | .ey10 => false | .ey01 => false | .ey11 => false
    | .ez00 => true | .ez10 => true | .ez01 => false | .ez11 => false
  | .fy1 => fun e => match e with
    | .ex00 => false | .ex10 => true | .ex01 => false | .ex11 => true
    | .ey00 => false | .ey10 => false | .ey01 => false | .ey11 => false
    | .ez00 => false | .ez10 => false | .ez01 => true | .ez11 => true
  | .fx0 => fun e => match e with
    | .ex00 => false | .ex10 => false | .ex01 => false | .ex11 => false
    | .ey00 => true | .ey10 => false | .ey01 => true | .ey11 => false
    | .ez00 => true | .ez10 => false | .ez01 => true | .ez11 => false
  | .fx1 => fun e => match e with
    | .ex00 => false | .ex10 => false | .ex01 => false | .ex11 => false
    | .ey00 => false | .ey10 => true | .ey01 => false | .ey11 => true
    | .ez00 => false | .ez10 => true | .ez01 => false | .ez11 => true

def cubeD3 : CubeCell → CubePlaq → Bool
  | .unitCube, _ => true

theorem cube_d1_d2_zero :
    ∀ p v, Becoming.oddOver cubeEdges (fun e => cubeD2 p e && cubeD1 e v) = false := by
  intro p v
  cases p <;> cases v <;> rfl

theorem cube_d2_d3_zero :
    ∀ c e, Becoming.oddOver cubePlaqs (fun p => cubeD3 c p && cubeD2 p e) = false := by
  intro c e
  cases c <;> cases e <;> rfl

/-- Explicit `3D` unit-cube `LatticeComplex`. -/
def cubeComplex : LatticeComplex CubeVertex CubeEdge CubePlaq CubeCell where
  dim := .dim3
  verts := cubeVerts
  edges := cubeEdges
  plaqs := cubePlaqs
  cells3 := cubeCells
  src := cubeSrc
  dst := cubeDst
  d1 := cubeD1
  d2 := cubeD2
  d3 := cubeD3
  d1_d2_zero := cube_d1_d2_zero
  d2_d3_zero := cube_d2_d3_zero

/-- The same 3-cube complex embedded in a `4D` lattice slice (`LatticeDim.dim4`). -/
def cubeIn4DComplex : LatticeComplex CubeVertex CubeEdge CubePlaq CubeCell where
  dim := .dim4
  verts := cubeVerts
  edges := cubeEdges
  plaqs := cubePlaqs
  cells3 := cubeCells
  src := cubeSrc
  dst := cubeDst
  d1 := cubeD1
  d2 := cubeD2
  d3 := cubeD3
  d1_d2_zero := cube_d1_d2_zero
  d2_d3_zero := cube_d2_d3_zero

/-- The 6 oriented plaquette face loops on `cubeComplex`. -/
def cubeFaceFz0 : LatticePath cubeSrc cubeDst .v000 .v000 :=
  .cons ⟨.ey00, .fwd⟩ rfl rfl (.cons ⟨.ex10, .fwd⟩ rfl rfl
    (.cons ⟨.ey10, .bwd⟩ rfl rfl (.cons ⟨.ex00, .bwd⟩ rfl rfl (.nil CubeVertex.v000))))

def cubeFaceFz1 : LatticePath cubeSrc cubeDst .v001 .v001 :=
  .cons ⟨.ex01, .fwd⟩ rfl rfl (.cons ⟨.ey11, .fwd⟩ rfl rfl
    (.cons ⟨.ex11, .bwd⟩ rfl rfl (.cons ⟨.ey01, .bwd⟩ rfl rfl (.nil CubeVertex.v001))))

def cubeFaceFy0 : LatticePath cubeSrc cubeDst .v000 .v000 :=
  .cons ⟨.ex00, .fwd⟩ rfl rfl (.cons ⟨.ez10, .fwd⟩ rfl rfl
    (.cons ⟨.ex01, .bwd⟩ rfl rfl (.cons ⟨.ez00, .bwd⟩ rfl rfl (.nil CubeVertex.v000))))

def cubeFaceFy1 : LatticePath cubeSrc cubeDst .v010 .v010 :=
  .cons ⟨.ez01, .fwd⟩ rfl rfl (.cons ⟨.ex11, .fwd⟩ rfl rfl
    (.cons ⟨.ez11, .bwd⟩ rfl rfl (.cons ⟨.ex10, .bwd⟩ rfl rfl (.nil CubeVertex.v010))))

def cubeFaceFx0 : LatticePath cubeSrc cubeDst .v000 .v000 :=
  .cons ⟨.ez00, .fwd⟩ rfl rfl (.cons ⟨.ey01, .fwd⟩ rfl rfl
    (.cons ⟨.ez01, .bwd⟩ rfl rfl (.cons ⟨.ey00, .bwd⟩ rfl rfl (.nil CubeVertex.v000))))

def cubeFaceFx1 : LatticePath cubeSrc cubeDst .v100 .v100 :=
  .cons ⟨.ey10, .fwd⟩ rfl rfl (.cons ⟨.ez11, .fwd⟩ rfl rfl
    (.cons ⟨.ey11, .bwd⟩ rfl rfl (.cons ⟨.ez10, .bwd⟩ rfl rfl (.nil CubeVertex.v100))))

/-- Whisker transport attaching a face loop at `v1` to the origin `v000`. -/
def whiskerLoop {V E : Type} (src dst : E → V) {v0 v1 : V}
    (w : LatticePath src dst v0 v1) (f : LatticePath src dst v1 v1) :
    LatticePath src dst v0 v0 :=
  pathAppend w (pathAppend f (pathRev w))

theorem holonomy_whisker {V E : Type} {G : Type u} (grp : GaugeGroup G)
    (src dst : E → V) (U : EdgeConn E G) {v0 v1 : V}
    (w : LatticePath src dst v0 v1) (f : LatticePath src dst v1 v1) :
    wilsonLoop grp src dst U (whiskerLoop src dst w f) =
      grp.conj (pathHolonomy grp src dst U w) (wilsonLoop grp src dst U f) :=
  calc pathHolonomy grp src dst U (pathAppend w (pathAppend f (pathRev w)))
      = grp.mul (pathHolonomy grp src dst U w)
          (pathHolonomy grp src dst U (pathAppend f (pathRev w))) :=
          pathHolonomy_append grp src dst U w _
    _ = grp.mul (pathHolonomy grp src dst U w)
          (grp.mul (pathHolonomy grp src dst U f) (pathHolonomy grp src dst U (pathRev w))) :=
          congrArg (grp.mul _) (pathHolonomy_append grp src dst U f (pathRev w))
    _ = grp.mul (pathHolonomy grp src dst U w)
          (grp.mul (pathHolonomy grp src dst U f) (grp.inv (pathHolonomy grp src dst U w))) :=
          congrArg (fun z => grp.mul (pathHolonomy grp src dst U w)
            (grp.mul (pathHolonomy grp src dst U f) z)) (pathHolonomy_rev grp src dst U w)
    _ = grp.conj (pathHolonomy grp src dst U w) (pathHolonomy grp src dst U f) :=
          (grp.mul_assoc _ _ _).symm

def cubeWhiskeredFz1 : LatticePath cubeSrc cubeDst .v000 .v000 :=
  whiskerLoop cubeSrc cubeDst (.cons ⟨.ez00, .fwd⟩ rfl rfl (.nil CubeVertex.v001)) cubeFaceFz1

def cubeWhiskeredFy1 : LatticePath cubeSrc cubeDst .v000 .v000 :=
  whiskerLoop cubeSrc cubeDst (.cons ⟨.ey00, .fwd⟩ rfl rfl (.nil CubeVertex.v010)) cubeFaceFy1

def cubeWhiskeredFx1 : LatticePath cubeSrc cubeDst .v000 .v000 :=
  whiskerLoop cubeSrc cubeDst (.cons ⟨.ex00, .fwd⟩ rfl rfl (.nil CubeVertex.v100)) cubeFaceFx1

theorem pull_left_2 {G : Type u} (grp : GaugeGroup G) (a b c r : G) :
    grp.mul (grp.mul a (grp.mul b c)) r = grp.mul a (grp.mul b (grp.mul c r)) :=
  (grp.mul_assoc a (grp.mul b c) r).trans (congrArg (grp.mul a) (grp.mul_assoc b c r))

theorem pull_left_3 {G : Type u} (grp : GaugeGroup G) (a b c d r : G) :
    grp.mul (grp.mul a (grp.mul b (grp.mul c d))) r =
      grp.mul a (grp.mul b (grp.mul c (grp.mul d r))) :=
  (grp.mul_assoc a _ r).trans (congrArg (grp.mul a) (pull_left_2 grp b c d r))

theorem pull_left_4 {G : Type u} (grp : GaugeGroup G) (a b c d e r : G) :
    grp.mul (grp.mul a (grp.mul b (grp.mul c (grp.mul d e)))) r =
      grp.mul a (grp.mul b (grp.mul c (grp.mul d (grp.mul e r)))) :=
  (grp.mul_assoc a _ r).trans (congrArg (grp.mul a) (pull_left_3 grp b c d e r))

theorem pull_left_5 {G : Type u} (grp : GaugeGroup G) (a b c d e f r : G) :
    grp.mul (grp.mul a (grp.mul b (grp.mul c (grp.mul d (grp.mul e f))))) r =
      grp.mul a (grp.mul b (grp.mul c (grp.mul d (grp.mul e (grp.mul f r))))) :=
  (grp.mul_assoc a _ r).trans (congrArg (grp.mul a) (pull_left_4 grp b c d e f r))

theorem holonomy_4_eq {G : Type u} (grp : GaugeGroup G) (a b c d : G) :
    grp.mul a (grp.mul b (grp.mul c (grp.mul d grp.one))) =
      grp.mul a (grp.mul b (grp.mul c d)) :=
  congrArg (fun z => grp.mul a (grp.mul b (grp.mul c z))) (grp.mul_one d)

theorem conj_face4_eq {G : Type u} (grp : GaugeGroup G) (w a b c d : G) :
    grp.conj (grp.mul w grp.one) (grp.mul a (grp.mul b (grp.mul c (grp.mul d grp.one)))) =
      grp.mul w (grp.mul a (grp.mul b (grp.mul c (grp.mul d (grp.inv w))))) :=
  calc grp.conj (grp.mul w grp.one) (grp.mul a (grp.mul b (grp.mul c (grp.mul d grp.one))))
      = grp.conj w (grp.mul a (grp.mul b (grp.mul c d))) :=
          congr (congrArg grp.conj (grp.mul_one w)) (holonomy_4_eq grp a b c d)
    _ = grp.mul w (grp.mul (grp.mul a (grp.mul b (grp.mul c d))) (grp.inv w)) :=
          grp.mul_assoc w _ (grp.inv w)
    _ = grp.mul w (grp.mul a (grp.mul b (grp.mul c (grp.mul d (grp.inv w))))) :=
          congrArg (grp.mul w) (pull_left_3 grp a b c d (grp.inv w))

theorem six_face_cube_cancel {G : Type u} (grp : GaugeGroup G)
    (x00 x10 x01 x11 y00 y10 y01 y11 z00 z10 z01 z11 : G) :
    let fy1 := grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv z11)
                 (grp.mul (grp.inv x10) (grp.inv y00)))))
    let fz0 := grp.mul y00 (grp.mul x10 (grp.mul (grp.inv y10) (grp.inv x00)))
    let fx1 := grp.mul x00 (grp.mul y10 (grp.mul z11 (grp.mul (grp.inv y11)
                 (grp.mul (grp.inv z10) (grp.inv x00)))))
    let fy0 := grp.mul x00 (grp.mul z10 (grp.mul (grp.inv x01) (grp.inv z00)))
    let fz1 := grp.mul z00 (grp.mul x01 (grp.mul y11 (grp.mul (grp.inv x11)
                 (grp.mul (grp.inv y01) (grp.inv z00)))))
    let fx0 := grp.mul z00 (grp.mul y01 (grp.mul (grp.inv z01) (grp.inv y00)))
    grp.mul (grp.mul (grp.mul (grp.mul (grp.mul fy1 fz0) fx1) fy0) fz1) fx0 = grp.one := by
  intro fy1 fz0 fx1 fy0 fz1 fx0
  have h1 : grp.mul fz0 fx1 =
      grp.mul y00 (grp.mul x10 (grp.mul z11 (grp.mul (grp.inv y11)
        (grp.mul (grp.inv z10) (grp.inv x00))))) :=
    calc grp.mul fz0 fx1
        = grp.mul y00 (grp.mul x10 (grp.mul (grp.inv y10) (grp.mul (grp.inv x00) fx1))) :=
            pull_left_3 grp y00 x10 (grp.inv y10) (grp.inv x00) fx1
      _ = grp.mul y00 (grp.mul x10 (grp.mul (grp.inv y10)
            (grp.mul y10 (grp.mul z11 (grp.mul (grp.inv y11)
              (grp.mul (grp.inv z10) (grp.inv x00))))))) :=
            congrArg (fun q => grp.mul y00 (grp.mul x10 (grp.mul (grp.inv y10) q)))
              (grp.inv_mul_head x00 _)
      _ = grp.mul y00 (grp.mul x10 (grp.mul z11 (grp.mul (grp.inv y11)
            (grp.mul (grp.inv z10) (grp.inv x00))))) :=
            congrArg (fun q => grp.mul y00 (grp.mul x10 q)) (grp.inv_mul_head y10 _)
  have h2 : grp.mul fy1 (grp.mul fz0 fx1) =
      grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
        (grp.mul (grp.inv z10) (grp.inv x00))))) :=
    calc grp.mul fy1 (grp.mul fz0 fx1)
        = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv z11)
            (grp.mul (grp.inv x10) (grp.mul (grp.inv y00) (grp.mul fz0 fx1)))))) :=
            pull_left_5 grp y00 z01 x11 (grp.inv z11) (grp.inv x10) (grp.inv y00) _
      _ = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv z11)
            (grp.mul (grp.inv x10) (grp.mul x10 (grp.mul z11 (grp.mul (grp.inv y11)
              (grp.mul (grp.inv z10) (grp.inv x00))))))))) :=
            congrArg (fun q => grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv z11)
              (grp.mul (grp.inv x10) q))))) ((congrArg (grp.mul (grp.inv y00)) h1).trans
                (grp.inv_mul_head y00 _))
      _ = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv z11)
            (grp.mul z11 (grp.mul (grp.inv y11) (grp.mul (grp.inv z10) (grp.inv x00))))))) :=
            congrArg (fun q => grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv z11) q))))
              (grp.inv_mul_head x10 _)
      _ = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
            (grp.mul (grp.inv z10) (grp.inv x00))))) :=
            congrArg (fun q => grp.mul y00 (grp.mul z01 (grp.mul x11 q)))
              (grp.inv_mul_head z11 _)
  have h2a : grp.mul (grp.mul fy1 fz0) fx1 =
      grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
        (grp.mul (grp.inv z10) (grp.inv x00))))) :=
    (grp.mul_assoc fy1 fz0 fx1).trans h2
  have h3 : grp.mul (grp.mul (grp.mul fy1 fz0) fx1) fy0 =
      grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
        (grp.mul (grp.inv x01) (grp.inv z00))))) :=
    calc grp.mul (grp.mul (grp.mul fy1 fz0) fx1) fy0
        = grp.mul (grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
            (grp.mul (grp.inv z10) (grp.inv x00)))))) fy0 := congrArg (grp.mul · fy0) h2a
      _ = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
            (grp.mul (grp.inv z10) (grp.mul (grp.inv x00) fy0))))) :=
            pull_left_5 grp y00 z01 x11 (grp.inv y11) (grp.inv z10) (grp.inv x00) fy0
      _ = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
            (grp.mul (grp.inv z10) (grp.mul z10 (grp.mul (grp.inv x01) (grp.inv z00))))))) :=
            congrArg (fun q => grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
              (grp.mul (grp.inv z10) q))))) (grp.inv_mul_head x00 _)
      _ = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
            (grp.mul (grp.inv x01) (grp.inv z00))))) :=
            congrArg (fun q => grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11) q))))
              (grp.inv_mul_head z10 _)
  have h4 : grp.mul (grp.mul (grp.mul (grp.mul fy1 fz0) fx1) fy0) fz1 =
      grp.mul y00 (grp.mul z01 (grp.mul (grp.inv y01) (grp.inv z00))) :=
    calc grp.mul (grp.mul (grp.mul (grp.mul fy1 fz0) fx1) fy0) fz1
        = grp.mul (grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
            (grp.mul (grp.inv x01) (grp.inv z00)))))) fz1 := congrArg (grp.mul · fz1) h3
      _ = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
            (grp.mul (grp.inv x01) (grp.mul (grp.inv z00) fz1))))) :=
            pull_left_5 grp y00 z01 x11 (grp.inv y11) (grp.inv x01) (grp.inv z00) fz1
      _ = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
            (grp.mul (grp.inv x01) (grp.mul x01 (grp.mul y11 (grp.mul (grp.inv x11)
              (grp.mul (grp.inv y01) (grp.inv z00))))))))) :=
            congrArg (fun q => grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
              (grp.mul (grp.inv x01) q))))) (grp.inv_mul_head z00 _)
      _ = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11)
            (grp.mul y11 (grp.mul (grp.inv x11) (grp.mul (grp.inv y01) (grp.inv z00))))))) :=
            congrArg (fun q => grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv y11) q))))
              (grp.inv_mul_head x01 _)
      _ = grp.mul y00 (grp.mul z01 (grp.mul x11 (grp.mul (grp.inv x11)
            (grp.mul (grp.inv y01) (grp.inv z00))))) :=
            congrArg (fun q => grp.mul y00 (grp.mul z01 (grp.mul x11 q)))
              (grp.inv_mul_head y11 _)
      _ = grp.mul y00 (grp.mul z01 (grp.mul (grp.inv y01) (grp.inv z00))) :=
            congrArg (fun q => grp.mul y00 (grp.mul z01 q)) (grp.mul_inv_head x11 _)
  calc grp.mul (grp.mul (grp.mul (grp.mul (grp.mul fy1 fz0) fx1) fy0) fz1) fx0
      = grp.mul (grp.mul y00 (grp.mul z01 (grp.mul (grp.inv y01) (grp.inv z00)))) fx0 :=
          congrArg (grp.mul · fx0) h4
    _ = grp.mul y00 (grp.mul z01 (grp.mul (grp.inv y01) (grp.mul (grp.inv z00) fx0))) :=
          pull_left_3 grp y00 z01 (grp.inv y01) (grp.inv z00) fx0
    _ = grp.mul y00 (grp.mul z01 (grp.mul (grp.inv y01)
          (grp.mul y01 (grp.mul (grp.inv z01) (grp.inv y00))))) :=
          congrArg (fun q => grp.mul y00 (grp.mul z01 (grp.mul (grp.inv y01) q)))
            (grp.inv_mul_head z00 _)
    _ = grp.mul y00 (grp.mul z01 (grp.mul (grp.inv z01) (grp.inv y00))) :=
          congrArg (fun q => grp.mul y00 (grp.mul z01 q)) (grp.inv_mul_head y01 _)
    _ = grp.mul y00 (grp.inv y00) :=
          congrArg (grp.mul y00) (grp.mul_inv_head z01 _)
    _ = grp.one := grp.mul_inv_cancel y00

/-- **Non-Abelian 3-Cube Discrete Bianchi Identity (`cube_nonabelian_bianchi_identity`):**
For ANY (non-abelian) `GaugeGroup` and ANY edge connection `U` on `cubeComplex`, the
product of the six whiskered plaquette Wilson loops around the cube cancels identically
to `grp.one`. -/
theorem cube_nonabelian_bianchi_identity {G : Type u} (grp : GaugeGroup G)
    (U : EdgeConn CubeEdge G) :
    grp.mul (grp.mul (grp.mul (grp.mul (grp.mul
      (wilsonLoop grp cubeSrc cubeDst U cubeWhiskeredFy1)
      (wilsonLoop grp cubeSrc cubeDst U cubeFaceFz0))
      (wilsonLoop grp cubeSrc cubeDst U cubeWhiskeredFx1))
      (wilsonLoop grp cubeSrc cubeDst U cubeFaceFy0))
      (wilsonLoop grp cubeSrc cubeDst U cubeWhiskeredFz1))
      (wilsonLoop grp cubeSrc cubeDst U cubeFaceFx0) = grp.one := by
  have hFy1 : wilsonLoop grp cubeSrc cubeDst U cubeWhiskeredFy1 =
      grp.mul (U .ey00) (grp.mul (U .ez01) (grp.mul (U .ex11) (grp.mul (grp.inv (U .ez11))
        (grp.mul (grp.inv (U .ex10)) (grp.inv (U .ey00)))))) :=
    (holonomy_whisker grp cubeSrc cubeDst U
      (.cons ⟨.ey00, .fwd⟩ rfl rfl (.nil CubeVertex.v010)) cubeFaceFy1).trans
      (conj_face4_eq grp (U .ey00) (U .ez01) (U .ex11) (grp.inv (U .ez11)) (grp.inv (U .ex10)))
  have hFz0 : wilsonLoop grp cubeSrc cubeDst U cubeFaceFz0 =
      grp.mul (U .ey00) (grp.mul (U .ex10) (grp.mul (grp.inv (U .ey10)) (grp.inv (U .ex00)))) :=
    holonomy_4_eq grp (U .ey00) (U .ex10) (grp.inv (U .ey10)) (grp.inv (U .ex00))
  have hFx1 : wilsonLoop grp cubeSrc cubeDst U cubeWhiskeredFx1 =
      grp.mul (U .ex00) (grp.mul (U .ey10) (grp.mul (U .ez11) (grp.mul (grp.inv (U .ey11))
        (grp.mul (grp.inv (U .ez10)) (grp.inv (U .ex00)))))) :=
    (holonomy_whisker grp cubeSrc cubeDst U
      (.cons ⟨.ex00, .fwd⟩ rfl rfl (.nil CubeVertex.v100)) cubeFaceFx1).trans
      (conj_face4_eq grp (U .ex00) (U .ey10) (U .ez11) (grp.inv (U .ey11)) (grp.inv (U .ez10)))
  have hFy0 : wilsonLoop grp cubeSrc cubeDst U cubeFaceFy0 =
      grp.mul (U .ex00) (grp.mul (U .ez10) (grp.mul (grp.inv (U .ex01)) (grp.inv (U .ez00)))) :=
    holonomy_4_eq grp (U .ex00) (U .ez10) (grp.inv (U .ex01)) (grp.inv (U .ez00))
  have hFz1 : wilsonLoop grp cubeSrc cubeDst U cubeWhiskeredFz1 =
      grp.mul (U .ez00) (grp.mul (U .ex01) (grp.mul (U .ey11) (grp.mul (grp.inv (U .ex11))
        (grp.mul (grp.inv (U .ey01)) (grp.inv (U .ez00)))))) :=
    (holonomy_whisker grp cubeSrc cubeDst U
      (.cons ⟨.ez00, .fwd⟩ rfl rfl (.nil CubeVertex.v001)) cubeFaceFz1).trans
      (conj_face4_eq grp (U .ez00) (U .ex01) (U .ey11) (grp.inv (U .ex11)) (grp.inv (U .ey01)))
  have hFx0 : wilsonLoop grp cubeSrc cubeDst U cubeFaceFx0 =
      grp.mul (U .ez00) (grp.mul (U .ey01) (grp.mul (grp.inv (U .ez01)) (grp.inv (U .ey00)))) :=
    holonomy_4_eq grp (U .ez00) (U .ey01) (grp.inv (U .ez01)) (grp.inv (U .ey00))
  have hCube := six_face_cube_cancel grp (U .ex00) (U .ex10) (U .ex01) (U .ex11)
    (U .ey00) (U .ey10) (U .ey01) (U .ey11) (U .ez00) (U .ez10) (U .ez01) (U .ez11)
  rw [hFy1, hFz0, hFx1, hFy0, hFz1, hFx0]
  exact hCube

/-- **Abelian 3-Cube Discrete Bianchi Identity (`cube_abelian_bianchi_identity`):**
For any abelian `GaugeGroup`, the whiskers drop out and the product of the six unwhiskered
cube face Wilson loops cancels identically to `grp.one`. -/
theorem cube_abelian_bianchi_identity {G : Type u} (grp : GaugeGroup G)
    (hAb : grp.Abelian) (U : EdgeConn CubeEdge G) :
    grp.mul (grp.mul (grp.mul (grp.mul (grp.mul
      (wilsonLoop grp cubeSrc cubeDst U cubeFaceFy1)
      (wilsonLoop grp cubeSrc cubeDst U cubeFaceFz0))
      (wilsonLoop grp cubeSrc cubeDst U cubeFaceFx1))
      (wilsonLoop grp cubeSrc cubeDst U cubeFaceFy0))
      (wilsonLoop grp cubeSrc cubeDst U cubeFaceFz1))
      (wilsonLoop grp cubeSrc cubeDst U cubeFaceFx0) = grp.one := by
  have hFy1 : wilsonLoop grp cubeSrc cubeDst U cubeWhiskeredFy1 =
      wilsonLoop grp cubeSrc cubeDst U cubeFaceFy1 := by
    dsimp only [cubeWhiskeredFy1]
    exact (holonomy_whisker grp cubeSrc cubeDst U _ cubeFaceFy1).trans
      (grp.conj_abelian hAb _ _)
  have hFx1 : wilsonLoop grp cubeSrc cubeDst U cubeWhiskeredFx1 =
      wilsonLoop grp cubeSrc cubeDst U cubeFaceFx1 := by
    dsimp only [cubeWhiskeredFx1]
    exact (holonomy_whisker grp cubeSrc cubeDst U _ cubeFaceFx1).trans
      (grp.conj_abelian hAb _ _)
  have hFz1 : wilsonLoop grp cubeSrc cubeDst U cubeWhiskeredFz1 =
      wilsonLoop grp cubeSrc cubeDst U cubeFaceFz1 := by
    dsimp only [cubeWhiskeredFz1]
    exact (holonomy_whisker grp cubeSrc cubeDst U _ cubeFaceFz1).trans
      (grp.conj_abelian hAb _ _)
  rw [← hFy1, ← hFx1, ← hFz1]
  exact cube_nonabelian_bianchi_identity grp U

/-! ## 5. Gribov Global Gauge-Fixing Obstruction (`Becoming.ParitySystem`) -/

/-- A finite `Z₂` gauge patch network with overlapping local patches `K` over sites `C`,
matching `Becoming.ParitySystem`. -/
structure GaugePatchNet (K C : Type) where
  sites : List C
  patches : List K
  inPatch : K → C → Bool
  targetParity : K → Bool
  sites_distinct : Becoming.Distinct sites
  patches_cover : ∀ k, k ∈ patches

/-- Exact bridge from a `GaugePatchNet` to `Becoming.ParitySystem`. -/
def GaugePatchNet.toParitySystem {K C : Type} (net : GaugePatchNet K C) :
    Becoming.ParitySystem K C :=
  ⟨net.sites, net.inPatch, net.targetParity⟩

/-- A local gauge section exists on patch `k` when some gauge assignment satisfies `k`. -/
def HasLocalGaugeSection {K C : Type} (net : GaugePatchNet K C) (k : K) : Prop :=
  ∃ g : C → Bool, net.toParitySystem.support k g

/-- A global gauge-fixing section exists when one context-free gauge assignment satisfies
every patch simultaneously. -/
def HasGlobalGaugeSection {K C : Type} (net : GaugePatchNet K C) : Prop :=
  ∃ g : C → Bool, ∀ k, net.toParitySystem.support k g

/-- A Gribov parity obstruction: a selection of patches counting every site evenly while
requiring an odd total transition parity. -/
def GribovObstruction {K C : Type} (net : GaugePatchNet K C) : Prop :=
  ∃ ks : List K, net.toParitySystem.Contradicts ks

/-- **Gribov Obstruction Forbids Global Gauge-Fixing (`gribov_obstruction_forbids_global_section`):**
Any `GribovObstruction` on `net` refutes `HasGlobalGaugeSection net` via
`Becoming.ParitySystem.contradicts_noGlobal`. -/
theorem gribov_obstruction_forbids_global_section {K C : Type} (net : GaugePatchNet K C)
    (hObs : GribovObstruction net) : ¬ HasGlobalGaugeSection net :=
  match hObs with
  | ⟨_, hContra⟩ => Becoming.ParitySystem.contradicts_noGlobal hContra

/-- **Gribov-Parity Equivalence (`gribov_iff_parity_contradiction`):**
With decidable site equality, no global gauge-fixing section exists on `net` if and only
if `net` exhibits a `Becoming.ParitySystem.Contradicts` obstruction (`noGlobal_iff`). -/
theorem gribov_iff_parity_contradiction {K C : Type} [DecidableEq C]
    (net : GaugePatchNet K C) :
    ¬ HasGlobalGaugeSection net ↔ GribovObstruction net :=
  net.toParitySystem.noGlobal_iff net.sites_distinct net.patches_cover

/-- Contextual gluing equivalence: local gauge sections glue into a single global section
exactly when no `GribovObstruction` exists (`Becoming.ParitySystem.glues_iff`). -/
theorem gribov_glues_iff_no_contradiction {K C : Type} [DecidableEq C]
    (net : GaugePatchNet K C) :
    (∃ X : Becoming.Contextual Unit K C Bool,
       X.within = net.toParitySystem.within ∧
       X.Respects net.toParitySystem.support () ∧
       X.Glues ()) ↔ ¬ GribovObstruction net :=
  net.toParitySystem.glues_iff net.sites_distinct net.patches_cover

/-! ### Concrete Frustrated `Z₂` Lattice Cycle Witness -/

inductive FrustratedCycleSite where
  | v0
  | v1
  | v2

inductive FrustratedCyclePatch where
  | e01
  | e12
  | e20

def frustratedSites : List FrustratedCycleSite := [.v0, .v1, .v2]

def frustratedPatches : List FrustratedCyclePatch := [.e01, .e12, .e20]

def frustratedInPatch : FrustratedCyclePatch → FrustratedCycleSite → Bool
  | .e01, .v0 => true
  | .e01, .v1 => true
  | .e01, .v2 => false
  | .e12, .v0 => false
  | .e12, .v1 => true
  | .e12, .v2 => true
  | .e20, .v0 => true
  | .e20, .v1 => false
  | .e20, .v2 => true

def frustratedTarget : FrustratedCyclePatch → Bool
  | .e01 => false
  | .e12 => false
  | .e20 => true

theorem frustratedSites_distinct : Becoming.Distinct frustratedSites :=
  And.intro (fun h => match h with | List.Mem.tail _ (List.Mem.tail _ h2) => nomatch h2)
    (And.intro (fun h => match h with | List.Mem.tail _ h1 => nomatch h1)
      (And.intro (fun h => nomatch h) trivial))

theorem frustratedPatches_cover : ∀ k : FrustratedCyclePatch, k ∈ frustratedPatches
  | .e01 => .head _
  | .e12 => .tail _ (.head _)
  | .e20 => .tail _ (.tail _ (.head _))

/-- Concrete 3-link frustrated `Z₂` cycle gauge patch network (total holonomy `-1`). -/
def frustratedZ2CycleNet : GaugePatchNet FrustratedCyclePatch FrustratedCycleSite where
  sites := frustratedSites
  patches := frustratedPatches
  inPatch := frustratedInPatch
  targetParity := frustratedTarget
  sites_distinct := frustratedSites_distinct
  patches_cover := frustratedPatches_cover

/-- Every site in the frustrated `Z₂` cycle is unforced inside every patch it belongs to
(`Becoming.Unforced`): each site can show either `false` or `true` in context. -/
theorem frustratedZ2Cycle_unforced :
    Becoming.Unforced frustratedZ2CycleNet.toParitySystem.within
      frustratedZ2CycleNet.toParitySystem.support := by
  intro k c b hIn
  cases k with
  | e01 =>
    cases c with
    | v0 =>
      refine ⟨fun s => match s with | .v0 => b | .v1 => b | .v2 => false, ?_, rfl⟩
      cases b <;> rfl
    | v1 =>
      refine ⟨fun s => match s with | .v0 => b | .v1 => b | .v2 => false, ?_, rfl⟩
      cases b <;> rfl
    | v2 => exact Bool.noConfusion hIn
  | e12 =>
    cases c with
    | v0 => exact Bool.noConfusion hIn
    | v1 =>
      refine ⟨fun s => match s with | .v1 => b | .v2 => b | .v0 => false, ?_, rfl⟩
      cases b <;> rfl
    | v2 =>
      refine ⟨fun s => match s with | .v1 => b | .v2 => b | .v0 => false, ?_, rfl⟩
      cases b <;> rfl
  | e20 =>
    cases c with
    | v0 =>
      refine ⟨fun s => match s with | .v0 => b | .v2 => !b | .v1 => false, ?_, rfl⟩
      cases b <;> rfl
    | v1 => exact Bool.noConfusion hIn
    | v2 =>
      refine ⟨fun s => match s with | .v2 => b | .v0 => !b | .v1 => false, ?_, rfl⟩
      cases b <;> rfl

/-- Every patch of `frustratedZ2CycleNet` admits a local gauge section in context. -/
theorem frustratedZ2Cycle_every_patch_has_local_section :
    ∀ k : FrustratedCyclePatch, HasLocalGaugeSection frustratedZ2CycleNet k
  | .e01 => ⟨fun _ => false, rfl⟩
  | .e12 => ⟨fun _ => false, rfl⟩
  | .e20 => ⟨fun s => match s with | .v0 => false | .v1 => false | .v2 => true, rfl⟩

/-- The three patches of `frustratedZ2CycleNet` form a `Becoming.ParitySystem.Contradicts`
obstruction. -/
theorem frustratedZ2Cycle_contradicts :
    frustratedZ2CycleNet.toParitySystem.Contradicts frustratedPatches :=
  ⟨fun s _ => match s with
     | .v0 => rfl
     | .v1 => rfl
     | .v2 => rfl,
   rfl⟩

/-- **Frustrated Cycle Gribov Obstruction:** Every local patch has a section in context,
yet no global gauge-fixing section exists, and any global assignment satisfies at most `2`
of the `3` patches while context-indexed sections satisfy all `3`. -/
theorem frustratedZ2Cycle_no_global_section :
    (∀ k, HasLocalGaugeSection frustratedZ2CycleNet k) ∧
    ¬ HasGlobalGaugeSection frustratedZ2CycleNet ∧
    ∀ g : FrustratedCycleSite → Bool,
      Becoming.total frustratedPatches
        (fun k => cond (frustratedZ2CycleNet.toParitySystem.met k g) 1 0) + 1 ≤ 3 :=
  ⟨frustratedZ2Cycle_every_patch_has_local_section,
   gribov_obstruction_forbids_global_section frustratedZ2CycleNet
     ⟨frustratedPatches, frustratedZ2Cycle_contradicts⟩,
   fun g => Becoming.ParitySystem.met_le frustratedZ2Cycle_contradicts g⟩

/-- Direct link to `Becoming.Gluing.Cycle`: a 3-site cycle with one frustrating boundary link
(`n = 2`, `close = true`) has odd polarity and admits no global assignment. -/
theorem frustratedZ2Cycle_gluing_cycle_link :
    Becoming.Gluing.Cycle.polarity 2 (fun _ => false) true = true ∧
    ¬ ∃ v : Nat → Bool, ∀ k, k ∈ Becoming.Gluing.Cycle.edges 2 →
      (Becoming.Gluing.Cycle.system 2 (fun _ => false) true).support k v :=
  ⟨rfl, fun h => Bool.noConfusion ((Becoming.Gluing.Cycle.met_iff_even 2 (fun _ => false) true).mp h)⟩

/-! ## 6. Bilateral Scale-Anchor Necessity (`Becoming.Kernel.Modal`) -/

/-- Discrete lattice-scale state carrying UV lattice spacing `uvSpacing`, IR reference extent
`irExtent`, and dimensionless bare ratio `bareRatio`. -/
structure ScaleState where
  uvSpacing : Nat
  irExtent : Nat
  bareRatio : Nat

/-- Scale-coupled physical admissibility observable: requires both a positive UV lattice
cutoff (`1 ≤ uvSpacing`) and separation below the IR reference extent
(`uvSpacing + bareRatio ≤ irExtent`). -/
def ScaleCoupledObs (s : ScaleState) : Prop :=
  1 ≤ s.uvSpacing ∧ s.uvSpacing + s.bareRatio ≤ s.irExtent

/-- One-sided UV-only summary (leaving IR extent unanchored). -/
def uvOnlySummary (s : ScaleState) : Nat × Nat :=
  (s.uvSpacing, s.bareRatio)

/-- One-sided IR-only summary (leaving UV lattice spacing unanchored). -/
def irOnlySummary (s : ScaleState) : Nat × Nat :=
  (s.irExtent, s.bareRatio)

/-- Bilateral UV + IR summary anchoring both UV spacing and IR extent. -/
def bilateralAnchorSummary (s : ScaleState) : Nat × Nat × Nat :=
  (s.uvSpacing, s.irExtent, s.bareRatio)

/-- Indistinguishability under unanchored IR scale shift (fixed UV spacing & bare ratio). -/
def uvOnlyScaleAgree (s1 s2 : ScaleState) : Prop :=
  uvOnlySummary s1 = uvOnlySummary s2

/-- Indistinguishability under unanchored UV scale shift (fixed IR extent & bare ratio). -/
def irOnlyScaleAgree (s1 s2 : ScaleState) : Prop :=
  irOnlySummary s1 = irOnlySummary s2

/-- Indistinguishability under bilateral UV + IR scale anchoring. -/
def bilateralAnchorAgree (s1 s2 : ScaleState) : Prop :=
  bilateralAnchorSummary s1 = bilateralAnchorSummary s2

def scaleWitnessGood : ScaleState := ⟨2, 5, 3⟩
def scaleWitnessIrCollapsed : ScaleState := ⟨2, 1, 3⟩
def scaleWitnessUvOverflow : ScaleState := ⟨4, 5, 3⟩

theorem scaleWitnessGood_obs : ScaleCoupledObs scaleWitnessGood :=
  ⟨Nat.succ_le_succ (Nat.zero_le 1), Nat.le_refl 5⟩

theorem scaleWitnessIrCollapsed_not_obs : ¬ ScaleCoupledObs scaleWitnessIrCollapsed :=
  fun ⟨_, hLe⟩ =>
    Nat.not_succ_le_zero 3 (Nat.le_of_succ_le_succ hLe)

theorem scaleWitnessUvOverflow_not_obs : ¬ ScaleCoupledObs scaleWitnessUvOverflow :=
  fun ⟨_, hLe⟩ =>
    Nat.not_succ_le_zero 1
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
          (Nat.le_of_succ_le_succ hLe)))))

/-- **One-Sided UV-Only Scale Shift Blinds Observables (`unanchored_scale_shift_blinds_observables`):**
Any certificate `Becoming.Kernel.Modal.Closed` under an unanchored IR scale shift
(`uvOnlyScaleAgree`) cannot be both sound and complete for `ScaleCoupledObs`. -/
theorem unanchored_scale_shift_blinds_observables
    (cert : ScaleState → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed uvOnlyScaleAgree cert) :
    ((∀ s, cert s → ScaleCoupledObs s) → ¬ cert scaleWitnessGood) ∧
    ((∀ s, ScaleCoupledObs s → cert s) → cert scaleWitnessIrCollapsed) ∧
    ¬ ((∀ s, ScaleCoupledObs s → cert s) ∧ (∀ s, cert s → ScaleCoupledObs s)) :=
  Becoming.Kernel.Modal.agree_refutes_closed_cert
    (u₁ := scaleWitnessGood) (u₂ := scaleWitnessIrCollapsed)
    (rfl : uvOnlyScaleAgree scaleWitnessGood scaleWitnessIrCollapsed)
    scaleWitnessGood_obs scaleWitnessIrCollapsed_not_obs cert hClosed

/-- **One-Sided IR-Only Scale Shift Blinds Observables (`ir_only_scale_shift_blinds_observables`):**
Any certificate `Becoming.Kernel.Modal.Closed` under an unanchored UV scale shift
(`irOnlyScaleAgree`) cannot be both sound and complete for `ScaleCoupledObs`. -/
theorem ir_only_scale_shift_blinds_observables
    (cert : ScaleState → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed irOnlyScaleAgree cert) :
    ((∀ s, cert s → ScaleCoupledObs s) → ¬ cert scaleWitnessGood) ∧
    ((∀ s, ScaleCoupledObs s → cert s) → cert scaleWitnessUvOverflow) ∧
    ¬ ((∀ s, ScaleCoupledObs s → cert s) ∧ (∀ s, cert s → ScaleCoupledObs s)) :=
  Becoming.Kernel.Modal.agree_refutes_closed_cert
    (u₁ := scaleWitnessGood) (u₂ := scaleWitnessUvOverflow)
    (rfl : irOnlyScaleAgree scaleWitnessGood scaleWitnessUvOverflow)
    scaleWitnessGood_obs scaleWitnessUvOverflow_not_obs cert hClosed

/-- **Unanchored Scale Parameter Non-Entailment (`unanchored_scale_not_entails`):**
Any law `ParamIndep` of the unanchored scale parameter `v : V` cannot entail any
scale-anchored target property violated by a counter-scale `v0`. -/
theorem unanchored_scale_not_entails {D V : Type} {law : D → V → Prop}
    (hInd : Becoming.Kernel.Modal.ParamIndep law) {Target : V → Prop}
    {d : D} {v : V} (hHolds : law d v) {v0 : V} (hFails : ¬ Target v0) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  hInd.cannot_entail hHolds hFails

theorem scaleState_eq_of_bilateral {s1 s2 : ScaleState}
    (h : bilateralAnchorSummary s1 = bilateralAnchorSummary s2) : s1 = s2 :=
  match s1, s2, h with
  | ⟨u1, i1, b1⟩, ⟨u2, i2, b2⟩, hEq =>
    have hu : u1 = u2 := congrArg Prod.fst hEq
    have hi : i1 = i2 := congrArg (fun p => p.2.1) hEq
    have hb : b1 = b2 := congrArg (fun p => p.2.2) hEq
    Eq.subst (motive := fun x => ScaleState.mk u1 i1 b1 = ScaleState.mk x i2 b2) hu
      (Eq.subst (motive := fun y => ScaleState.mk u1 i1 b1 = ScaleState.mk u1 y b2) hi
        (Eq.subst (motive := fun z => ScaleState.mk u1 i1 b1 = ScaleState.mk u1 i1 z) hb rfl))

theorem bilateral_refines_uvOnly :
    ∀ x y, bilateralAnchorAgree x y → uvOnlyScaleAgree x y :=
  fun _ _ hEq => congrArg uvOnlySummary (scaleState_eq_of_bilateral hEq)

theorem bilateral_refines_irOnly :
    ∀ x y, bilateralAnchorAgree x y → irOnlyScaleAgree x y :=
  fun _ _ hEq => congrArg irOnlySummary (scaleState_eq_of_bilateral hEq)

theorem bilateral_closed_obs :
    Becoming.Kernel.Modal.Closed bilateralAnchorAgree ScaleCoupledObs :=
  fun _ hs _ hEq => Eq.subst (motive := ScaleCoupledObs) (scaleState_eq_of_bilateral hEq) hs

/-- Packaged separation witness for `Becoming.Kernel.Modal.widening_refines_separates`
(avoiding bare 4-conjunct tuple signatures). -/
structure BilateralAnchorSeparation (AgreeCoarse AgreeWide : ScaleState → ScaleState → Prop)
    (Obs : ScaleState → Prop) (u1 u2 : ScaleState) : Prop where
  coarse_closed_stays_wide_closed :
    ∀ cert : ScaleState → Prop,
      Becoming.Kernel.Modal.Closed AgreeCoarse cert →
      Becoming.Kernel.Modal.Closed AgreeWide cert
  coarse_admits_no_exact_cert :
    ¬ ∃ cert : ScaleState → Prop,
      Becoming.Kernel.Modal.Closed AgreeCoarse cert ∧ ∀ u, cert u ↔ Obs u
  wide_separates_witness : ¬ AgreeWide u1 u2
  wide_strictly_refines_coarse : ∃ x y, AgreeCoarse x y ∧ ¬ AgreeWide x y

/-- **Bilateral Scale-Anchor Restores Uniqueness (`bilateral_scale_anchor_restores_uniqueness`):**
Anchoring both UV lattice spacing and IR reference extent (`bilateralAnchorSummary`):
(1) strictly refines both one-sided UV-only and IR-only coarse shift-equivalences and
restores an exact closed observable certificate via `Becoming.Kernel.Modal.widening_refines_separates`, and
(2) restores unique exact contextual readout across any family of scale-state observables via
`Becoming.Kernel.Modal.exactSummary_iff_fibers`. -/
theorem bilateral_scale_anchor_restores_uniqueness :
    BilateralAnchorSeparation uvOnlyScaleAgree bilateralAnchorAgree
      ScaleCoupledObs scaleWitnessGood scaleWitnessIrCollapsed ∧
    BilateralAnchorSeparation irOnlyScaleAgree bilateralAnchorAgree
      ScaleCoupledObs scaleWitnessGood scaleWitnessUvOverflow ∧
    (∀ (C : Type) (obs : C → ScaleState → Prop),
      Becoming.Kernel.Modal.ExactSummary obs bilateralAnchorSummary) :=
  have hWideCert : ∃ cert : ScaleState → Prop,
      Becoming.Kernel.Modal.Closed bilateralAnchorAgree cert ∧
      ∀ u, cert u ↔ ScaleCoupledObs u :=
    ⟨ScaleCoupledObs, bilateral_closed_obs, fun _ => Iff.rfl⟩
  have hUv := Becoming.Kernel.Modal.widening_refines_separates
    (u₁ := scaleWitnessGood) (u₂ := scaleWitnessIrCollapsed)
    bilateral_refines_uvOnly
    (rfl : uvOnlyScaleAgree scaleWitnessGood scaleWitnessIrCollapsed)
    scaleWitnessGood_obs scaleWitnessIrCollapsed_not_obs hWideCert
  have hIr := Becoming.Kernel.Modal.widening_refines_separates
    (u₁ := scaleWitnessGood) (u₂ := scaleWitnessUvOverflow)
    bilateral_refines_irOnly
    (rfl : irOnlyScaleAgree scaleWitnessGood scaleWitnessUvOverflow)
    scaleWitnessGood_obs scaleWitnessUvOverflow_not_obs hWideCert
  ⟨⟨hUv.1, hUv.2.1, hUv.2.2.1, hUv.2.2.2⟩,
   ⟨hIr.1, hIr.2.1, hIr.2.2.1, hIr.2.2.2⟩,
   fun _ obs =>
     (Becoming.Kernel.Modal.exactSummary_iff_fibers obs bilateralAnchorSummary).mpr
       fun _ _ hEq c =>
         Eq.subst (motive := fun z => obs c _ ↔ obs c z) (scaleState_eq_of_bilateral hEq) Iff.rfl⟩

/-- Any two anchored readouts decoding `bilateralAnchorSummary` on the same fiber must agree
uniquely (`Becoming.Kernel.Modal.merged_reads_alike`). -/
theorem bilateral_readout_unique_on_fiber {V : Type}
    {same : V → V → Prop} {f : ScaleState → V} {judge : Nat × Nat × Nat → V}
    (hJudge : ∀ s, judge (bilateralAnchorSummary s) = f s)
    {s1 s2 : ScaleState} (hEq : bilateralAnchorSummary s1 = bilateralAnchorSummary s2)
    (hSame : ∀ a b : V, a = b → same a b) :
    same (f s1) (f s2) :=
  Becoming.Kernel.Modal.merged_reads_alike
    (reads := fun w a => w = a) (same := same)
    (fun _ a b ha hb => hSame a b (ha.symm.trans hb))
    (judge := judge) hEq (hJudge s1) (hJudge s2)

end CFP9DiscreteGaugeGravity
