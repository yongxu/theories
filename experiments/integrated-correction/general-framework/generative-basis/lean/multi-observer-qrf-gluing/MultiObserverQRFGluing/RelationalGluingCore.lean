import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.LinearGluing
import Becoming.FinitePrefixFirewall

/-!
# Multi-Observer QRF Relational Gluing Core (`MultiObserverQRFGluing.RelationalGluingCore`)

Pure `0`-axiom (`Init`-only) relational foundation for Route 3A (Multi-Observer Quantum Reference
Frames & Gravitational Dressing Gluing Obstruction), importing ONLY:
- `Becoming.Kernel.Modal`
- `Becoming.Kernel.Enriched`
- `Becoming.LinearGluing`
- `Becoming.FinitePrefixFirewall`

Establishes three foundational results with `#print axioms` strictly `[]`:
1. **Čech 1-Cocycle & Gravitational Holonomy Gluing Equivalence (`qrf_cech_cocycle_gluing_iff`,
   `qrf_triangle_linear_gluing_iff`, `qrf_triangle_nonzero_holonomy_contradicts_linear_gluing`):**
   Local observer-to-observer QRF frame transitions `transition i j` glue into a single global
   frame `frame : Obs → G` (`transition i j = frame j - frame i`) if and only if the triangle
   cocycle vanishes, if and only if the Čech 1-cocycle holonomy vanishes on every closed observer
   cycle. On any 3-observer overlap `(a, b, c)`, this maps directly into
   `Becoming.LinearSystem`: nonzero holonomy `Φ_ABC ≠ 0` produces a `LinearSystem.Contradicts`
   witness refuting global gluing (`LinearSystem.contradicts_noGlobal`,
   `LinearSystem.contradicts_not_glues`) and forcing a Bell-type overlap bound
   (`LinearSystem.met_le`).
2. **Crossed-Branch Multi-Observer Anti-Scalarity (`crossed_observer_branches_refute_scalar_preorder`,
   `superposed_causal_branches_anti_scalarity`):**
   Via `Becoming.Kernel.Enriched.total_refutes_crossed_relations`, superposed causal-order observer
   branches with crossed viability profiles forbid any single global scalar total preorder.
3. **Single-Observer Perspective Blindness & Model–World Boundary (`验 ⊭`):**
   Via `Becoming.Kernel.Modal.FiberSplit` and `Becoming.FinitePrefixFirewall`, any single-observer
   marginal summary is blind to multi-observer holonomy obstruction
   (`single_observer_blind_to_holonomy`), and finite-horizon holonomy logs `[0, N]` never certify
   global flat gluing (`finite_holonomy_log_cannot_certify_global_gluing`).

**Explicit Scope & Limitations (`Not proved`):**
- Does not construct infinite-dimensional `L2Real` Hilbert-space unitary operators or real-valued
  CLPW Newton-constant bounds (handled in `CLPWMultiObserverBridge`).
- Does not establish physical existence of continuum 4D quantum gravity or 4D interacting QFT.
- Finite-horizon verification never certifies eternal global flatness (`验 ⊭`).
-/

namespace MultiObserverQRFGluing

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Becoming.FinitePrefixFirewall

universe u

/-! ## Section 1: Abelian Frame Group & Multi-Observer Čech 1-Cocycle Gluing (`0` Axioms) -/

set_option genSizeOfSpec false in
/-- Commutative group of relative QRF frame shifts (e.g. clock shifts, phase/holonomy offsets). -/
structure QRFGroup (G : Type u) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- Frame difference `a - b := a + (-b)`. -/
def QRFGroup.sub {G : Type u} (F : QRFGroup G) (a b : G) : G :=
  F.add a (F.neg b)

/-- Right-identity law `a + 0 = a`. -/
theorem QRFGroup.add_zero {G : Type u} (F : QRFGroup G) (a : G) : F.add a F.zero = a :=
  (F.add_comm a F.zero).trans (F.zero_add a)

/-- Right-inverse law `a + (-a) = 0`. -/
theorem QRFGroup.add_neg_cancel {G : Type u} (F : QRFGroup G) (a : G) : F.add a (F.neg a) = F.zero :=
  (F.add_comm a (F.neg a)).trans (F.neg_add_cancel a)

/-- Double negation `(-(-a)) = a`. -/
theorem QRFGroup.neg_neg {G : Type u} (F : QRFGroup G) (a : G) : F.neg (F.neg a) = a :=
  calc F.neg (F.neg a)
      = F.add F.zero (F.neg (F.neg a)) := (F.zero_add _).symm
    _ = F.add (F.add a (F.neg a)) (F.neg (F.neg a)) :=
        congrArg (fun x => F.add x (F.neg (F.neg a))) (F.add_neg_cancel a).symm
    _ = F.add a (F.add (F.neg a) (F.neg (F.neg a))) := F.add_assoc a (F.neg a) (F.neg (F.neg a))
    _ = F.add a F.zero := congrArg (F.add a) (F.add_neg_cancel (F.neg a))
    _ = a := F.add_zero a

/-- Negation distributes over addition: `-(a + b) = (-a) + (-b)`. -/
theorem QRFGroup.neg_add {G : Type u} (F : QRFGroup G) (a b : G) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) :=
  calc F.neg (F.add a b)
      = F.add F.zero (F.neg (F.add a b)) := (F.zero_add _).symm
    _ = F.add (F.add (F.add (F.neg a) (F.neg b)) (F.add a b)) (F.neg (F.add a b)) :=
        congrArg (fun x => F.add x (F.neg (F.add a b)))
          (calc F.zero
              = F.add (F.neg a) a := (F.neg_add_cancel a).symm
            _ = F.add (F.neg a) (F.add F.zero a) :=
                congrArg (F.add (F.neg a)) (F.zero_add a).symm
            _ = F.add (F.neg a) (F.add (F.add (F.neg b) b) a) :=
                congrArg (fun x => F.add (F.neg a) (F.add x a)) (F.neg_add_cancel b).symm
            _ = F.add (F.neg a) (F.add (F.neg b) (F.add b a)) :=
                congrArg (F.add (F.neg a)) (F.add_assoc (F.neg b) b a)
            _ = F.add (F.add (F.neg a) (F.neg b)) (F.add b a) :=
                (F.add_assoc (F.neg a) (F.neg b) (F.add b a)).symm
            _ = F.add (F.add (F.neg a) (F.neg b)) (F.add a b) :=
                congrArg (F.add (F.add (F.neg a) (F.neg b))) (F.add_comm b a))
    _ = F.add (F.add (F.neg a) (F.neg b)) (F.add (F.add a b) (F.neg (F.add a b))) :=
        F.add_assoc (F.add (F.neg a) (F.neg b)) (F.add a b) (F.neg (F.add a b))
    _ = F.add (F.add (F.neg a) (F.neg b)) F.zero :=
        congrArg (F.add (F.add (F.neg a) (F.neg b))) (F.add_neg_cancel (F.add a b))
    _ = F.add (F.neg a) (F.neg b) := F.add_zero _

/-- Difference telescoping: `(b - a) + (c - b) = c - a`. -/
theorem QRFGroup.sub_add_sub {G : Type u} (F : QRFGroup G) (a b c : G) :
    F.add (F.sub b a) (F.sub c b) = F.sub c a :=
  calc F.add (F.add b (F.neg a)) (F.add c (F.neg b))
      = F.add (F.add (F.neg a) b) (F.add (F.neg b) c) :=
          congr (congrArg F.add (F.add_comm b (F.neg a))) (F.add_comm c (F.neg b))
    _ = F.add (F.neg a) (F.add b (F.add (F.neg b) c)) := F.add_assoc _ _ _
    _ = F.add (F.neg a) (F.add (F.add b (F.neg b)) c) :=
        congrArg (F.add (F.neg a)) (F.add_assoc b (F.neg b) c).symm
    _ = F.add (F.neg a) (F.add F.zero c) :=
        congrArg (fun x => F.add (F.neg a) (F.add x c)) (F.add_neg_cancel b)
    _ = F.add (F.neg a) c := congrArg (F.add (F.neg a)) (F.zero_add c)
    _ = F.add c (F.neg a) := F.add_comm (F.neg a) c

/-- Rearrangement `a + x = b → x = b - a`. -/
theorem QRFGroup.eq_sub_of_add_eq {G : Type u} (F : QRFGroup G) {a x b : G}
    (h : F.add a x = b) : x = F.sub b a :=
  calc x = F.add F.zero x := (F.zero_add x).symm
    _ = F.add (F.add (F.neg a) a) x := congrArg (fun z => F.add z x) (F.neg_add_cancel a).symm
    _ = F.add (F.neg a) (F.add a x) := F.add_assoc (F.neg a) a x
    _ = F.add (F.neg a) b := congrArg (F.add (F.neg a)) h
    _ = F.add b (F.neg a) := F.add_comm (F.neg a) b

/-- Inversion from zero sum: `a + b = 0 → a = -b`. -/
theorem QRFGroup.eq_neg_of_add_eq_zero {G : Type u} (F : QRFGroup G) {a b : G}
    (h : F.add a b = F.zero) : a = F.neg b :=
  calc a = F.add a F.zero := (F.add_zero a).symm
    _ = F.add a (F.add b (F.neg b)) := congrArg (F.add a) (F.add_neg_cancel b).symm
    _ = F.add (F.add a b) (F.neg b) := (F.add_assoc a b (F.neg b)).symm
    _ = F.add F.zero (F.neg b) := congrArg (fun z => F.add z (F.neg b)) h
    _ = F.neg b := F.zero_add (F.neg b)

/-- Forgetful embedding of any `QRFGroup G` into `Becoming.Amounts G` (type `Type`). -/
def QRFGroup.toAmounts {G : Type} (F : QRFGroup G) : Becoming.Amounts G :=
  Becoming.Amounts.unordered F.zero F.add F.add_assoc F.add_comm F.zero_add

/-- Concrete integer frame-shift group `(Int, 0, +, -)`. -/
def intQRFGroup : QRFGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg

set_option genSizeOfSpec false in
/-- Multi-observer QRF patch cover assigning a transition frame shift `transition i j : G` to
every ordered observer overlap `(i, j)`. -/
structure QRFPatchCover (Obs : Type) (G : Type) (F : QRFGroup G) where
  transition : Obs → Obs → G

/-- A QRF patch cover glues into a global observer frame `frame : Obs → G` when every overlap
transition equals the coboundary `frame j - frame i`. -/
def QRFPatchCover.GluesToGlobalFrame {Obs G : Type} {F : QRFGroup G}
    (cover : QRFPatchCover Obs G F) : Prop :=
  ∃ frame : Obs → G, ∀ i j : Obs, cover.transition i j = F.sub (frame j) (frame i)

/-- Triangle Čech 1-cocycle condition: `g_{ij} + g_{jk} = g_{ik}` for all observer triples. -/
def QRFPatchCover.TriangleCocycleZero {Obs G : Type} {F : QRFGroup G}
    (cover : QRFPatchCover Obs G F) : Prop :=
  ∀ i j k : Obs, F.add (cover.transition i j) (cover.transition j k) = cover.transition i k

/-- Walk holonomy along an observer path `o₀ :: path`. -/
def QRFPatchCover.walkHolonomy {Obs G : Type} {F : QRFGroup G}
    (cover : QRFPatchCover Obs G F) : Obs → List Obs → G
  | _, [] => F.zero
  | u, v :: vs => F.add (cover.transition u v) (QRFPatchCover.walkHolonomy cover v vs)

/-- Final vertex of a walk starting at `u`. -/
def QRFPatchCover.walkLast {Obs : Type} : Obs → List Obs → Obs
  | u, [] => u
  | _, v :: vs => QRFPatchCover.walkLast v vs

/-- Vanishing of the Čech 1-cocycle holonomy on every closed observer cycle `o → ... → o`. -/
def QRFPatchCover.CycleHolonomyVanishes {Obs G : Type} {F : QRFGroup G}
    (cover : QRFPatchCover Obs G F) : Prop :=
  ∀ (o : Obs) (path : List Obs), cover.walkHolonomy o (path ++ [o]) = F.zero

/-- Path concatenation law for `walkHolonomy`. -/
theorem QRFPatchCover.walkHolonomy_append {Obs G : Type} {F : QRFGroup G}
    (cover : QRFPatchCover Obs G F) (u : Obs) :
    ∀ (p q : List Obs),
      cover.walkHolonomy u (p ++ q) =
        F.add (cover.walkHolonomy u p) (cover.walkHolonomy (QRFPatchCover.walkLast u p) q)
  | [], q => (F.zero_add (cover.walkHolonomy u q)).symm
  | v :: vs, q =>
      calc cover.walkHolonomy u ((v :: vs) ++ q)
          = F.add (cover.transition u v) (cover.walkHolonomy v (vs ++ q)) := rfl
        _ = F.add (cover.transition u v)
              (F.add (cover.walkHolonomy v vs) (cover.walkHolonomy (QRFPatchCover.walkLast v vs) q)) :=
            congrArg (F.add (cover.transition u v)) (QRFPatchCover.walkHolonomy_append cover v vs q)
        _ = F.add (F.add (cover.transition u v) (cover.walkHolonomy v vs))
              (cover.walkHolonomy (QRFPatchCover.walkLast v vs) q) :=
            (F.add_assoc _ _ _).symm

/-- Coboundary telescoping along an arbitrary walk. -/
theorem QRFPatchCover.walkHolonomy_coboundary {Obs G : Type} {F : QRFGroup G}
    (cover : QRFPatchCover Obs G F) (frame : Obs → G)
    (hCob : ∀ i j : Obs, cover.transition i j = F.sub (frame j) (frame i)) :
    ∀ (u : Obs) (path : List Obs),
      cover.walkHolonomy u path = F.sub (frame (QRFPatchCover.walkLast u path)) (frame u)
  | u, [] => (F.add_neg_cancel (frame u)).symm
  | u, v :: vs =>
      calc cover.walkHolonomy u (v :: vs)
          = F.add (cover.transition u v) (cover.walkHolonomy v vs) := rfl
        _ = F.add (F.sub (frame v) (frame u))
              (F.sub (frame (QRFPatchCover.walkLast v vs)) (frame v)) :=
            congr (congrArg F.add (hCob u v)) (QRFPatchCover.walkHolonomy_coboundary cover frame hCob v vs)
        _ = F.sub (frame (QRFPatchCover.walkLast v vs)) (frame u) :=
            F.sub_add_sub (frame u) (frame v) (frame (QRFPatchCover.walkLast v vs))

/-- Last vertex of `path ++ [o]` is always `o`. -/
theorem QRFPatchCover.walkLast_append_singleton {Obs : Type} (u o : Obs) :
    ∀ (path : List Obs), QRFPatchCover.walkLast u (path ++ [o]) = o
  | [] => rfl
  | v :: vs => QRFPatchCover.walkLast_append_singleton v o vs

/-- Global frame gluing is equivalent to the triangle Čech 1-cocycle vanishing (`0` axioms). -/
theorem QRFPatchCover.qrf_gluing_iff_triangle_cocycle {Obs G : Type} {F : QRFGroup G}
    (base : Obs) (cover : QRFPatchCover Obs G F) :
    cover.GluesToGlobalFrame ↔ cover.TriangleCocycleZero :=
  ⟨fun ⟨frame, hCob⟩ i j k =>
     calc F.add (cover.transition i j) (cover.transition j k)
         = F.add (F.sub (frame j) (frame i)) (F.sub (frame k) (frame j)) :=
           congr (congrArg F.add (hCob i j)) (hCob j k)
       _ = F.sub (frame k) (frame i) := F.sub_add_sub (frame i) (frame j) (frame k)
       _ = cover.transition i k := (hCob i k).symm,
   fun hTri =>
     ⟨fun o => cover.transition base o, fun i j =>
       F.eq_sub_of_add_eq (hTri base i j)⟩⟩

/-- Triangle Čech 1-cocycle vanishing is equivalent to vanishing holonomy on every closed
observer cycle (`0` axioms). -/
theorem QRFPatchCover.qrf_triangle_cocycle_iff_cycle_holonomy {Obs G : Type} {F : QRFGroup G}
    (cover : QRFPatchCover Obs G F) :
    cover.TriangleCocycleZero ↔ cover.CycleHolonomyVanishes :=
  ⟨fun hTri o path =>
     let ⟨frame, hCob⟩ := (QRFPatchCover.qrf_gluing_iff_triangle_cocycle o cover).mpr hTri
     calc cover.walkHolonomy o (path ++ [o])
         = F.sub (frame (QRFPatchCover.walkLast o (path ++ [o]))) (frame o) :=
           cover.walkHolonomy_coboundary frame hCob o (path ++ [o])
       _ = F.sub (frame o) (frame o) :=
           congrArg (fun z => F.sub (frame z) (frame o))
             (QRFPatchCover.walkLast_append_singleton o o path)
       _ = F.zero := F.add_neg_cancel (frame o),
   fun hCyc i j k =>
     have h2 : F.add (cover.transition i k) (cover.transition k i) = F.zero := by
       calc F.add (cover.transition i k) (cover.transition k i)
           = F.add (cover.transition i k) (F.add (cover.transition k i) F.zero) :=
             congrArg (F.add (cover.transition i k)) (F.add_zero _).symm
         _ = cover.walkHolonomy i ([k] ++ [i]) := rfl
         _ = F.zero := hCyc i [k]
     have h3 : F.add (F.add (cover.transition i j) (cover.transition j k)) (cover.transition k i) =
         F.zero := by
       calc F.add (F.add (cover.transition i j) (cover.transition j k)) (cover.transition k i)
           = F.add (cover.transition i j) (F.add (cover.transition j k) (cover.transition k i)) :=
             F.add_assoc _ _ _
         _ = F.add (cover.transition i j)
               (F.add (cover.transition j k) (F.add (cover.transition k i) F.zero)) :=
             congrArg (fun z => F.add (cover.transition i j) (F.add (cover.transition j k) z))
               (F.add_zero _).symm
         _ = cover.walkHolonomy i ([j, k] ++ [i]) := rfl
         _ = F.zero := hCyc i [j, k]
     (F.eq_neg_of_add_eq_zero h3).trans (F.eq_neg_of_add_eq_zero h2).symm⟩

/-- **Multi-Observer Čech 1-Cocycle Gluing Equivalence (`QRFPatchCover.qrf_cech_cocycle_gluing_iff`, `0` axioms):**
Local relational QRF transitions glue into a single global observer frame if and only if the
gravitational/Čech holonomy vanishes on every closed observer cycle. -/
theorem QRFPatchCover.qrf_cech_cocycle_gluing_iff {Obs G : Type} {F : QRFGroup G}
    (base : Obs) (cover : QRFPatchCover Obs G F) :
    cover.GluesToGlobalFrame ↔ cover.CycleHolonomyVanishes :=
  (QRFPatchCover.qrf_gluing_iff_triangle_cocycle base cover).trans
    (QRFPatchCover.qrf_triangle_cocycle_iff_cycle_holonomy cover)

/-! ## Section 2: `Becoming.LinearGluing` Obstruction for 3-Observer Overlap Triangles (`0` Axioms) -/

/-- Three-observer vertex index for a triangle overlap `(a, b, c)`. -/
inductive TriObs where
  | a
  | b
  | c

/-- Three-edge overlap index `a → b`, `b → c`, `c → a`. -/
inductive TriEdge where
  | ab
  | bc
  | ca

/-- Exact 3-observer overlap system `(a, b, c)` encoded as a `Becoming.LinearSystem TriEdge TriObs G`:
edge `ab` enforces `φ_b - φ_a = g_ab`, edge `bc` enforces `φ_c - φ_b = g_bc`, edge `ca` enforces
`φ_a - φ_c = g_ca`. -/
def triangleLinearSystem {Obs G : Type} (F : QRFGroup G)
    (cover : QRFPatchCover Obs G F) (a b c : Obs) :
    Becoming.LinearSystem TriEdge TriObs G F.toAmounts where
  claims := [.a, .b, .c]
  counts k i := match k, i with
    | .ab, .a => true
    | .ab, .b => true
    | .ab, .c => false
    | .bc, .a => false
    | .bc, .b => true
    | .bc, .c => true
    | .ca, .a => true
    | .ca, .b => false
    | .ca, .c => true
  part k i g := match k, i with
    | .ab, .a => F.neg g
    | .ab, .b => g
    | .ab, .c => F.zero
    | .bc, .a => F.zero
    | .bc, .b => F.neg g
    | .bc, .c => g
    | .ca, .a => g
    | .ca, .b => F.zero
    | .ca, .c => F.neg g
  target k := match k with
    | .ab => cover.transition a b
    | .bc => cover.transition b c
    | .ca => cover.transition c a
  outside k i _ hFalse :=
    match k, i with
    | .ab, .a => Bool.noConfusion hFalse
    | .ab, .b => Bool.noConfusion hFalse
    | .ab, .c => rfl
    | .bc, .a => rfl
    | .bc, .b => Bool.noConfusion hFalse
    | .bc, .c => Bool.noConfusion hFalse
    | .ca, .a => Bool.noConfusion hFalse
    | .ca, .b => rfl
    | .ca, .c => Bool.noConfusion hFalse

/-- Canonical identity-readout cycle witness over the 3 overlap edges `[.ab, .bc, .ca]`. -/
def triangleCycleWitness {G : Type} (F : QRFGroup G) :
    List (TriEdge × Becoming.Amounts.Additive F.toAmounts F.toAmounts) :=
  [(.ab, Becoming.Amounts.Additive.id F.toAmounts),
   (.bc, Becoming.Amounts.Additive.id F.toAmounts),
   (.ca, Becoming.Amounts.Additive.id F.toAmounts)]

/-- Explicit evaluation of `triangleLinearSystem.value` at each overlap edge `ab, bc, ca`. -/
theorem triangleLinearSystem_value {Obs G : Type} (F : QRFGroup G)
    (cover : QRFPatchCover Obs G F) (a b c : Obs) (v : TriObs → G) :
    (triangleLinearSystem F cover a b c).value .ab v = F.sub (v .b) (v .a) ∧
    (triangleLinearSystem F cover a b c).value .bc v = F.sub (v .c) (v .b) ∧
    (triangleLinearSystem F cover a b c).value .ca v = F.sub (v .a) (v .c) :=
  ⟨calc (triangleLinearSystem F cover a b c).value .ab v
       = F.add (F.neg (v .a)) (F.add (v .b) (F.add F.zero F.zero)) := rfl
     _ = F.add (F.neg (v .a)) (F.add (v .b) F.zero) :=
         congrArg (fun z => F.add (F.neg (v .a)) (F.add (v .b) z)) (F.zero_add F.zero)
     _ = F.add (F.neg (v .a)) (v .b) :=
         congrArg (F.add (F.neg (v .a))) (F.add_zero (v .b))
     _ = F.sub (v .b) (v .a) := F.add_comm (F.neg (v .a)) (v .b),
   calc (triangleLinearSystem F cover a b c).value .bc v
       = F.add F.zero (F.add (F.neg (v .b)) (F.add (v .c) F.zero)) := rfl
     _ = F.add (F.neg (v .b)) (F.add (v .c) F.zero) := F.zero_add _
     _ = F.add (F.neg (v .b)) (v .c) := congrArg (F.add (F.neg (v .b))) (F.add_zero (v .c))
     _ = F.sub (v .c) (v .b) := F.add_comm (F.neg (v .b)) (v .c),
   calc (triangleLinearSystem F cover a b c).value .ca v
       = F.add (v .a) (F.add F.zero (F.add (F.neg (v .c)) F.zero)) := rfl
     _ = F.add (v .a) (F.add F.zero (F.neg (v .c))) :=
         congrArg (fun z => F.add (v .a) (F.add F.zero z)) (F.add_zero (F.neg (v .c)))
     _ = F.sub (v .a) (v .c) := congrArg (F.add (v .a)) (F.zero_add (F.neg (v .c)))⟩

/-- The 3-edge witness always annihilates every observer claim in `triangleLinearSystem`. -/
theorem triangleCycleWitness_annihilates {Obs G : Type} (F : QRFGroup G)
    (cover : QRFPatchCover Obs G F) (a b c : Obs) :
    (triangleLinearSystem F cover a b c).Annihilates (triangleCycleWitness F) :=
  fun i _ g => match i with
  | .a =>
    calc F.add (F.neg g) (F.add F.zero (F.add g F.zero))
        = F.add (F.neg g) (F.add F.zero g) :=
          congrArg (fun z => F.add (F.neg g) (F.add F.zero z)) (F.add_zero g)
      _ = F.add (F.neg g) g := congrArg (F.add (F.neg g)) (F.zero_add g)
      _ = F.zero := F.neg_add_cancel g
  | .b =>
    calc F.add g (F.add (F.neg g) (F.add F.zero F.zero))
        = F.add g (F.add (F.neg g) F.zero) :=
          congrArg (fun z => F.add g (F.add (F.neg g) z)) (F.zero_add F.zero)
      _ = F.add g (F.neg g) := congrArg (F.add g) (F.add_zero (F.neg g))
      _ = F.zero := F.add_neg_cancel g
  | .c =>
    calc F.add F.zero (F.add g (F.add (F.neg g) F.zero))
        = F.add g (F.add (F.neg g) F.zero) := F.zero_add _
      _ = F.add g (F.neg g) := congrArg (F.add g) (F.add_zero (F.neg g))
      _ = F.zero := F.add_neg_cancel g

/-- The witness total of `target` equals the triangle holonomy `walkHolonomy a [b, c, a]`. -/
theorem triangleCycleWitness_target_eq_holonomy {Obs G : Type} (F : QRFGroup G)
    (cover : QRFPatchCover Obs G F) (a b c : Obs) :
    F.toAmounts.totalOf (triangleCycleWitness F)
        (fun w => w.2.map ((triangleLinearSystem F cover a b c).target w.1)) =
      cover.walkHolonomy a [b, c, a] :=
  rfl

/-- **Linear-Gluing Obstruction for Nonzero Triangle Holonomy (`qrf_triangle_nonzero_holonomy_contradicts_linear_gluing`, `0` axioms):**
Whenever the triangle Čech holonomy `walkHolonomy a [b, c, a]` is nonzero:
1. `triangleCycleWitness F` is a `Becoming.LinearSystem.Contradicts` witness,
2. no global frame assignment meets all 3 overlaps (`Becoming.NoGlobal`), and
3. no contextual world respecting the 3 overlaps glues (`¬ X.Glues s`). -/
theorem qrf_triangle_nonzero_holonomy_contradicts_linear_gluing {Obs G : Type} (F : QRFGroup G)
    (cover : QRFPatchCover Obs G F) (a b c : Obs)
    (hPhi : cover.walkHolonomy a [b, c, a] ≠ F.zero) :
    (triangleLinearSystem F cover a b c).Contradicts (triangleCycleWitness F) ∧
    Becoming.NoGlobal (triangleLinearSystem F cover a b c).support ∧
    (∀ {σ : Type} {X : Becoming.Contextual σ TriEdge TriObs G},
      X.within = (triangleLinearSystem F cover a b c).within →
      ∀ {s : σ}, X.Respects (triangleLinearSystem F cover a b c).support s → ¬ X.Glues s) :=
  have hContra : (triangleLinearSystem F cover a b c).Contradicts (triangleCycleWitness F) :=
    ⟨triangleCycleWitness_annihilates F cover a b c, hPhi⟩
  ⟨hContra,
   LinearSystem.contradicts_noGlobal hContra,
   fun hSame => fun {s} respects => LinearSystem.contradicts_not_glues hContra hSame (s := s) respects⟩

/-- **Exact Triangle Linear-Gluing Dichotomy (`qrf_triangle_linear_gluing_iff`, `0` axioms):**
A global observer frame `v : TriObs → G` satisfies all 3 overlap constraints in
`triangleLinearSystem F cover a b c` if and only if the triangle holonomy `walkHolonomy a [b, c, a]`
vanishes. -/
theorem qrf_triangle_linear_gluing_iff {Obs G : Type} (F : QRFGroup G)
    (cover : QRFPatchCover Obs G F) (a b c : Obs) :
    (∃ v : TriObs → G, ∀ k : TriEdge, (triangleLinearSystem F cover a b c).support k v) ↔
      cover.walkHolonomy a [b, c, a] = F.zero :=
  ⟨fun ⟨v, hv⟩ =>
     have hVal := triangleLinearSystem_value F cover a b c v
     have h0 : F.sub (v .b) (v .a) = cover.transition a b := hVal.1.symm.trans (hv .ab)
     have h1 : F.sub (v .c) (v .b) = cover.transition b c := hVal.2.1.symm.trans (hv .bc)
     have h2 : F.sub (v .a) (v .c) = cover.transition c a := hVal.2.2.symm.trans (hv .ca)
     calc cover.walkHolonomy a [b, c, a]
         = F.add (cover.transition a b) (F.add (cover.transition b c) (F.add (cover.transition c a) F.zero)) := rfl
       _ = F.add (cover.transition a b) (F.add (cover.transition b c) (cover.transition c a)) :=
           congrArg (fun z => F.add (cover.transition a b) (F.add (cover.transition b c) z))
             (F.add_zero (cover.transition c a))
       _ = F.add (F.add (cover.transition a b) (cover.transition b c)) (cover.transition c a) :=
           (F.add_assoc _ _ _).symm
       _ = F.add (F.add (F.sub (v .b) (v .a)) (F.sub (v .c) (v .b))) (F.sub (v .a) (v .c)) :=
           congr (congrArg F.add (congr (congrArg F.add h0.symm) h1.symm)) h2.symm
       _ = F.add (F.sub (v .c) (v .a)) (F.sub (v .a) (v .c)) :=
           congrArg (fun z => F.add z (F.sub (v .a) (v .c))) (F.sub_add_sub (v .a) (v .b) (v .c))
       _ = F.sub (v .a) (v .a) := F.sub_add_sub (v .a) (v .c) (v .a)
       _ = F.zero := F.add_neg_cancel (v .a),
   fun hZero =>
     let v : TriObs → G := fun i => match i with
       | .a => F.zero
       | .b => cover.transition a b
       | .c => F.add (cover.transition a b) (cover.transition b c)
     have hVal := triangleLinearSystem_value F cover a b c v
     have h0 : (triangleLinearSystem F cover a b c).support .ab v :=
       calc (triangleLinearSystem F cover a b c).value .ab v
           = F.sub (cover.transition a b) F.zero := hVal.1
         _ = F.add (cover.transition a b) (F.neg F.zero) := rfl
         _ = F.add (cover.transition a b) F.zero :=
             congrArg (F.add (cover.transition a b))
               (F.eq_neg_of_add_eq_zero (F.zero_add F.zero)).symm
         _ = cover.transition a b := F.add_zero _
     have h1 : (triangleLinearSystem F cover a b c).support .bc v :=
       calc (triangleLinearSystem F cover a b c).value .bc v
           = F.sub (F.add (cover.transition a b) (cover.transition b c)) (cover.transition a b) := hVal.2.1
         _ = F.add (F.add (cover.transition b c) (cover.transition a b)) (F.neg (cover.transition a b)) :=
             congrArg (fun z => F.add z (F.neg (cover.transition a b))) (F.add_comm _ _)
         _ = F.add (cover.transition b c) (F.add (cover.transition a b) (F.neg (cover.transition a b))) :=
             F.add_assoc _ _ _
         _ = F.add (cover.transition b c) F.zero :=
             congrArg (F.add (cover.transition b c)) (F.add_neg_cancel _)
         _ = cover.transition b c := F.add_zero _
     have hSumZero : F.add (F.add (cover.transition a b) (cover.transition b c)) (cover.transition c a) =
         F.zero :=
       calc F.add (F.add (cover.transition a b) (cover.transition b c)) (cover.transition c a)
           = F.add (cover.transition a b) (F.add (cover.transition b c) (cover.transition c a)) :=
             F.add_assoc _ _ _
         _ = F.add (cover.transition a b)
               (F.add (cover.transition b c) (F.add (cover.transition c a) F.zero)) :=
             congrArg (fun z => F.add (cover.transition a b) (F.add (cover.transition b c) z))
               (F.add_zero _).symm
         _ = F.zero := hZero
     have h2 : (triangleLinearSystem F cover a b c).support .ca v :=
       calc (triangleLinearSystem F cover a b c).value .ca v
           = F.sub F.zero (F.add (cover.transition a b) (cover.transition b c)) := hVal.2.2
         _ = F.neg (F.add (cover.transition a b) (cover.transition b c)) := F.zero_add _
         _ = cover.transition c a := (F.eq_neg_of_add_eq_zero ((F.add_comm _ _).trans hSumZero)).symm
     ⟨v, fun k => match k with
       | .ab => h0
       | .bc => h1
       | .ca => h2⟩⟩

/-- Bell-type overlap bound: when `DecidableEq G` holds and triangle holonomy is nonzero, every
global assignment meets at most `2` of the `3` overlap edges (`LinearSystem.met_le`). -/
theorem qrf_triangle_nonzero_holonomy_met_le_two {Obs G : Type} [DecidableEq G] (F : QRFGroup G)
    (cover : QRFPatchCover Obs G F) (a b c : Obs)
    (hPhi : cover.walkHolonomy a [b, c, a] ≠ F.zero) (v : TriObs → G) :
    Becoming.total (triangleCycleWitness F)
        (fun w => cond ((triangleLinearSystem F cover a b c).met w.1 v) 1 0) + 1 ≤
      (triangleCycleWitness F).length :=
  LinearSystem.met_le ⟨triangleCycleWitness_annihilates F cover a b c, hPhi⟩ v

/-! ## Section 3: Crossed-Branch Multi-Observer Anti-Scalarity (`0` Axioms) -/

/-- Two superposed observer causal perspectives. -/
inductive ObserverBranch where
  | obsA
  | obsB

/-- Two incompatible causal-order relational branches (`A ≺ B` vs `B ≺ A`). -/
inductive CausalOrderBranch where
  | orderAB
  | orderBA

/-- Branch-relative viability: `obsA` keeps `orderAB` live, while `obsB` keeps `orderBA` live. -/
def causalBranchLive : ObserverBranch → CausalOrderBranch → Prop
  | .obsA, .orderAB => True
  | .obsA, .orderBA => False
  | .obsB, .orderAB => False
  | .obsB, .orderBA => True

/-- **General Crossed-Branch Multi-Observer Anti-Scalarity (`crossed_observer_branches_refute_scalar_preorder`, `0` axioms):**
Via `Becoming.Kernel.Enriched.total_refutes_crossed_relations`, whenever two observer branches
cross on two relational configurations, NO total preorder preserves viability across observers, and
observer profiles are not linearly nested (`¬ NestedProfiles`). -/
theorem crossed_observer_branches_refute_scalar_preorder {ObsCtx QRFState : Type}
    (live : ObsCtx → QRFState → Prop) {c d : ObsCtx} {a b : QRFState}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    (∀ (P : TotalPreorder QRFState), ¬ SafeOrder live P.le) ∧ ¬ NestedProfiles live :=
  ⟨fun P hSafe => total_refutes_crossed_relations live P.le P.total hCA hCnB hDB hDnA hSafe,
   fun hNest =>
     let ⟨P, hSafe⟩ := (total_safe_iff_nested live).mpr hNest
     total_refutes_crossed_relations live P.le P.total hCA hCnB hDB hDnA hSafe⟩

/-- **Concrete Superposed Causal-Order Anti-Scalarity (`superposed_causal_branches_anti_scalarity`, `0` axioms):**
Superposed observer causal branches `obsA, obsB` forbid any single scalar total preorder or
order-preserving scalar ranking on `CausalOrderBranch`. -/
theorem superposed_causal_branches_anti_scalarity :
    (∀ (P : TotalPreorder CausalOrderBranch), ¬ SafeOrder causalBranchLive P.le) ∧
    ¬ NestedProfiles causalBranchLive :=
  crossed_observer_branches_refute_scalar_preorder causalBranchLive
    (c := .obsA) (d := .obsB) (a := .orderAB) (b := .orderBA)
    trivial (fun h => h) trivial (fun h => h)

/-! ## Section 4: Single-Observer Perspective Blindness (`FiberSplit`) & Empirical Boundary (`验 ⊭`) -/

/-- Minimal 3-observer integer overlap transition configuration `(gAB, gBC, gCA)`. -/
structure TrianglePatchState where
  gAB : Int
  gBC : Int
  gCA : Int

/-- Single-observer local readout retaining only observer A's overlap `gAB`. -/
def singleObserverProj (s : TrianglePatchState) : Int :=
  s.gAB

/-- Global triangle gluing predicate: vanishing holonomy `gAB + gBC + gCA = 0`. -/
def triangleGlues (s : TrianglePatchState) : Prop :=
  s.gAB + s.gBC + s.gCA = 0

/-- Flat gluing configuration `(1, -1, 0)` with vanishing holonomy `0`. -/
def flatTrianglePatch : TrianglePatchState where
  gAB := 1
  gBC := -1
  gCA := 0

/-- Frustrated configuration `(1, 1, 0)` with identical `gAB = 1` yet holonomy `2 ≠ 0`. -/
def frustratedTrianglePatch : TrianglePatchState where
  gAB := 1
  gBC := 1
  gCA := 0

/-- **Single-Observer Perspective Blindness (`single_observer_blind_to_holonomy`, `0` axioms):**
1. `flatTrianglePatch` and `frustratedTrianglePatch` agree identically on `singleObserverProj`
   while splitting `triangleGlues` (`FiberSplit singleObserverProj triangleGlues`),
2. no single-observer summary decoder `d : Int → Prop` can recover `triangleGlues`
   (`fiberSplit_refutes_reads_off`), and
3. no `singleObserverProj`-closed certificate can be both sound and complete (`fiberSplit_refutes_closed_cert`). -/
theorem single_observer_blind_to_holonomy :
    FiberSplit singleObserverProj triangleGlues ∧
    (¬ ∃ d : Int → Prop, ∀ s, triangleGlues s ↔ d (singleObserverProj s)) ∧
    (∀ cert : TrianglePatchState → Prop,
      Closed (fun x y => singleObserverProj x = singleObserverProj y) cert →
      ¬ ((∀ s, triangleGlues s → cert s) ∧ (∀ s, cert s → triangleGlues s))) :=
  have hSplit : FiberSplit singleObserverProj triangleGlues :=
    ⟨flatTrianglePatch, frustratedTrianglePatch, rfl, rfl,
     fun h => Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 2 = Int.ofNat 0 from h))⟩
  ⟨hSplit, fiberSplit_refutes_reads_off hSplit, fiberSplit_refutes_closed_cert hSplit⟩

/-- Finite-horizon agreement of two holonomy residual traces on `[0, N]`. -/
def holonomyPrefixAgree (N : Nat) (tr₁ tr₂ : Nat → Int) : Prop :=
  ∀ n : Nat, n ≤ N → tr₁ n = tr₂ n

/-- Global zero-holonomy trace property across all future steps. -/
def globallyFlatHolonomy (tr : Nat → Int) : Prop :=
  ∀ n : Nat, tr n = 0

/-- Trace remaining flat on `[0, N]` and turning curved (`1`) at step `N + 1`. -/
def lateHolonomyObstructionTrace (N : Nat) (n : Nat) : Int :=
  if n ≤ N then 0 else 1

/-- Finite-horizon holonomy prefix list `[tr 0, ..., tr N]`. -/
def holonomyPrefixList : Nat → (Nat → Int) → List Int
  | 0, tr => [tr 0]
  | n + 1, tr => holonomyPrefixList n tr ++ [tr (n + 1)]

/-- Prefix agreement of `fun _ => 0` and `lateHolonomyObstructionTrace N` on `holonomyPrefixList k`. -/
theorem holonomyPrefixList_late_eq (N : Nat) :
    ∀ (k : Nat), k ≤ N →
      holonomyPrefixList k (fun _ => 0) = holonomyPrefixList k (lateHolonomyObstructionTrace N)
  | 0, hk =>
    match hDec : decide (0 ≤ N) with
    | true =>
      congrArg (fun x => [x]) (if_pos (of_decide_eq_true hDec)).symm
    | false => False.elim ((of_decide_eq_false hDec) hk)
  | k + 1, hk =>
    have hPrev := holonomyPrefixList_late_eq N k (Nat.le_of_succ_le hk)
    have hLast : (0 : Int) = lateHolonomyObstructionTrace N (k + 1) :=
      match hDec : decide (k + 1 ≤ N) with
      | true => (if_pos (of_decide_eq_true hDec)).symm
      | false => False.elim ((of_decide_eq_false hDec) hk)
    show holonomyPrefixList k (fun _ => 0) ++ [(0 : Int)] =
        holonomyPrefixList k (lateHolonomyObstructionTrace N) ++ [lateHolonomyObstructionTrace N (k + 1)] from
      congr (congrArg List.append hPrev) (congrArg (fun x => [x]) hLast)

/-- **Empirical Finite-Prefix Boundary (`验 ⊭` — `finite_holonomy_log_cannot_certify_global_gluing`, `0` axioms):**
Via `Becoming.FinitePrefixFirewall`, any certificate invariant under `N`-step prefix agreement
cannot be both sound and complete for global zero holonomy, and every sound prefix refuter
`refutes` must pass `lateHolonomyObstructionTrace N`. -/
theorem finite_holonomy_log_cannot_certify_global_gluing (N : Nat)
    (cert : (Nat → Int) → Prop) (hClosed : Closed (holonomyPrefixAgree N) cert)
    (refutes : List Int → Bool)
    (hSound : ∀ tr, globallyFlatHolonomy tr → refutes (holonomyPrefixList N tr) = false) :
    ¬ ((∀ tr, globallyFlatHolonomy tr → cert tr) ∧
       (∀ tr, cert tr → globallyFlatHolonomy tr)) ∧
    refutes (holonomyPrefixList N (lateHolonomyObstructionTrace N)) = false :=
  have hAgree : holonomyPrefixAgree N (fun _ => 0) (lateHolonomyObstructionTrace N) :=
    fun n hn =>
      match hDec : decide (n ≤ N) with
      | true => (if_pos (of_decide_eq_true hDec)).symm
      | false => False.elim ((of_decide_eq_false hDec) hn)
  have hYes : globallyFlatHolonomy (fun _ => 0) := fun _ => rfl
  have hNo : ¬ globallyFlatHolonomy (lateHolonomyObstructionTrace N) := fun hAll =>
    have hStep := hAll (N + 1)
    match hDec : decide (N + 1 ≤ N) with
    | true => Nat.not_succ_le_self N (of_decide_eq_true hDec)
    | false =>
      have hOneZero : (1 : Int) = 0 := (if_neg (of_decide_eq_false hDec)).symm.trans hStep
      Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 1 = Int.ofNat 0 from hOneZero))
  ⟨(agree_refutes_exact_classifier hAgree hYes hNo cert hClosed).2.2,
   sound_prefix_monitor_passes_bad holonomyPrefixList N
     (holonomyPrefixList_late_eq N N (Nat.le_refl N)) hYes refutes hSound⟩

/-- Named `Prop`-valued summary bundling the `0`-axiom relational QRF gluing theorems (avoiding raw
tuple conjunctions under Gate 3b). -/
structure RelationalGluingCoreBundle : Prop where
  cechGluingIff :
    ∀ {Obs G : Type} (F : QRFGroup G) (cover : QRFPatchCover Obs G F),
      Obs → (cover.GluesToGlobalFrame ↔ cover.CycleHolonomyVanishes)
  triangleLinearNoGlobal :
    ∀ {Obs G : Type} (F : QRFGroup G) (cover : QRFPatchCover Obs G F) (a b c : Obs),
      cover.walkHolonomy a [b, c, a] ≠ F.zero →
      Becoming.NoGlobal (triangleLinearSystem F cover a b c).support
  crossedBranchAntiScalar :
    (∀ (P : TotalPreorder CausalOrderBranch), ¬ SafeOrder causalBranchLive P.le) ∧
    ¬ NestedProfiles causalBranchLive
  singleObserverFiberBlind :
    FiberSplit singleObserverProj triangleGlues

theorem relationalGluingCoreBundle_holds : RelationalGluingCoreBundle where
  cechGluingIff _ cover base := QRFPatchCover.qrf_cech_cocycle_gluing_iff base cover
  triangleLinearNoGlobal F cover a b c hPhi :=
    (qrf_triangle_nonzero_holonomy_contradicts_linear_gluing F cover a b c hPhi).2.1
  crossedBranchAntiScalar := superposed_causal_branches_anti_scalarity
  singleObserverFiberBlind := single_observer_blind_to_holonomy.1

end MultiObserverQRFGluing
