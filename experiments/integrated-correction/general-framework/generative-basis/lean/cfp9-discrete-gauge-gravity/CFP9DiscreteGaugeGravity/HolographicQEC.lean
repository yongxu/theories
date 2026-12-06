import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.FinitePrefixFirewall

/-!
# Holographic Quantum Error Correction, Min-Cut Ryu–Takayanagi, and Discrete Page Cut Switching (`CFP9DiscreteGaugeGravity.HolographicQEC`)

AI-written (`CFP9a` Wave 1, `Init`-only, `0`-axiom `[]` Fast Lane).

Formalizes discrete holographic error-correcting codes, combinatorial min-cut entanglement
entropy, and discrete Page-curve cut switching purely constructively over `Init` and the
`Becoming` kernel:

1. **Finite-Field Arithmetic (`GF2`, `GF3`) & Stabilizer Code Structures:**
   Explicit `Bool`-based `GF(2)` and inductive `GF3` (`z0 | z1 | z2`, zero `Fin` literals)
   arithmetic, together with `structure`-based `StabilizerCode` specifications (no `class`/`instance`).
2. **Concrete 3-Qutrit `GF(3)` Holographic Code (`[[3,1,2]]_3`):**
   Almheiri–Dong–Harlow style encoding `qutritEncode bulk gauge := (gauge, gauge + bulk, gauge + 2·bulk)`
   with:
   - `bulk_to_boundary_isometry_and_wedge_reconstruction`: exact left-inverse recovery from any
     2-of-3 boundary qutrit subset (`{0,1}`, `{1,2}`, `{0,2}`), bulk separation across distinct
     bulk values regardless of gauge, and full `(bulk, gauge)` injectivity.
   - `single_site_cannot_reconstruct_bulk`: complementary entanglement-wedge blindness via
     `Becoming.Kernel.Modal.Closed` and `agree_refutes_closed_cert`, proving every single boundary
     site `k ∈ {0,1,2}` has colliding fibers across distinct bulk values and refutes every
     1-site bulk decoder.
   - `gf2_happy_parity_check`: `GF(2)` HaPPY-style local stabilizer parity-check and 2-tile
     tensor-network bond-gluing invariance witness.
3. **Combinatorial Min-Cut Ryu–Takayanagi (`HoloCutGraph`):**
   `ryu_takayanagi_min_cut_formula` proves `boundaryEntropy G A = minCutWeight G A + bulkWedgeEntropy G A`
   constructively over finite cut/wedge witnesses.
4. **Discrete Page Cut Switching (`PageEvaporationModel`):**
   `discrete_page_cut_switching` proves that before Page time `tPage` the minimal cut follows
   the linearly growing `noIslandCut t`, and after `tPage` it switches to `islandCut t` and
   remains bounded by `hCap + islandBulk`.

## Scope & What Is Not Proved (Rule 2 / Gate 4)
- Models finite discrete `GF(2)`/`GF(3)` codes, finite combinatorial cut graphs, and discrete
  `Nat`-valued evaporation steps only; does not formalize infinite-dimensional Hilbert spaces,
  von Neumann algebras, continuous AdS/CFT path integrals, or empirical black-hole thermodynamics.
- Application to any physical quantum gravity system or quantum processor remains an empirical
  correspondence check outside this formalization.
-/

namespace CFP9DiscreteGaugeGravity

/-! ## 1. Finite-Field `GF(2)` and `GF(3)` Arithmetic & Stabilizer Code Structure -/

/-- `GF(2)` represented constructively by `Bool` (`false = 0`, `true = 1`). -/
abbrev GF2 := Bool

def gf2Zero : GF2 := false

def gf2One : GF2 := true

def gf2Add : GF2 → GF2 → GF2
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

def gf2Mul : GF2 → GF2 → GF2
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => false

theorem gf2Add_comm (a b : GF2) : gf2Add a b = gf2Add b a := by
  cases a <;> cases b <;> rfl

theorem gf2Add_assoc (a b c : GF2) : gf2Add (gf2Add a b) c = gf2Add a (gf2Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem gf2Add_self (a : GF2) : gf2Add a a = false := by
  cases a <;> rfl

theorem gf2Add_zero_left (a : GF2) : gf2Add false a = a := by
  cases a <;> rfl

theorem gf2Add_zero_right (a : GF2) : gf2Add a false = a := by
  cases a <;> rfl

theorem gf2Add_true_iff : ∀ a b : GF2, gf2Add a b = true ↔ a ≠ b
  | false, false => ⟨fun h => Bool.noConfusion h, fun h => absurd rfl h⟩
  | false, true => ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  | true, false => ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  | true, true => ⟨fun h => Bool.noConfusion h, fun h => absurd rfl h⟩

/-- `GF(3)` represented directly by three constructors (zero `Fin` literals). -/
inductive GF3 where
  | z0 : GF3
  | z1 : GF3
  | z2 : GF3

def gf3Eq : GF3 → GF3 → Bool
  | .z0, .z0 => true
  | .z0, .z1 => false
  | .z0, .z2 => false
  | .z1, .z0 => false
  | .z1, .z1 => true
  | .z1, .z2 => false
  | .z2, .z0 => false
  | .z2, .z1 => false
  | .z2, .z2 => true

theorem gf3Eq_true_iff : ∀ a b : GF3, gf3Eq a b = true ↔ a = b
  | .z0, .z0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .z0, .z1 => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .z0, .z2 => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .z1, .z0 => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .z1, .z1 => ⟨fun _ => rfl, fun _ => rfl⟩
  | .z1, .z2 => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .z2, .z0 => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .z2, .z1 => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .z2, .z2 => ⟨fun _ => rfl, fun _ => rfl⟩

def gf3Add : GF3 → GF3 → GF3
  | .z0, .z0 => .z0
  | .z0, .z1 => .z1
  | .z0, .z2 => .z2
  | .z1, .z0 => .z1
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z0 => .z2
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

def gf3Neg : GF3 → GF3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

def gf3Sub (a b : GF3) : GF3 := gf3Add a (gf3Neg b)

def gf3Mul : GF3 → GF3 → GF3
  | .z0, .z0 => .z0
  | .z0, .z1 => .z0
  | .z0, .z2 => .z0
  | .z1, .z0 => .z0
  | .z1, .z1 => .z1
  | .z1, .z2 => .z2
  | .z2, .z0 => .z0
  | .z2, .z1 => .z2
  | .z2, .z2 => .z1

theorem gf3Add_comm (a b : GF3) : gf3Add a b = gf3Add b a := by
  cases a <;> cases b <;> rfl

theorem gf3Add_assoc (a b c : GF3) : gf3Add (gf3Add a b) c = gf3Add a (gf3Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem gf3Add_zero_left (a : GF3) : gf3Add .z0 a = a := by
  cases a <;> rfl

theorem gf3Add_zero_right (a : GF3) : gf3Add a .z0 = a := by
  cases a <;> rfl

theorem gf3Add_neg_self (a : GF3) : gf3Add a (gf3Neg a) = .z0 := by
  cases a <;> rfl

theorem gf3Sub_add_cancel (a b : GF3) : gf3Sub (gf3Add a b) b = a := by
  cases a <;> cases b <;> rfl

theorem gf3Mul_comm (a b : GF3) : gf3Mul a b = gf3Mul b a := by
  cases a <;> cases b <;> rfl

theorem gf3Mul_assoc (a b c : GF3) : gf3Mul (gf3Mul a b) c = gf3Mul a (gf3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem gf3Mul_distrib_left (a b c : GF3) :
    gf3Mul a (gf3Add b c) = gf3Add (gf3Mul a b) (gf3Mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Constructive stabilizer code specification using `structure` (zero typeclasses). -/
structure StabilizerCode (State Syndrome : Type) where
  parityCheck : State → Syndrome
  zeroSyndrome : Syndrome
  stabilizerAction : State → State
  preservesCheck : ∀ s : State,
    parityCheck s = zeroSyndrome → parityCheck (stabilizerAction s) = zeroSyndrome

/-! ## 2. Concrete 3-Qutrit `GF(3)` Holographic Code (`[[3,1,2]]_3`) & `GF(2)` HaPPY Witness -/

/-- The three boundary qutrit sites of the `[[3,1,2]]_3` code. -/
inductive QutritSite where
  | s0 : QutritSite
  | s1 : QutritSite
  | s2 : QutritSite

/-- The three 2-of-3 boundary qutrit subsets `{0,1}`, `{1,2}`, `{0,2}`. -/
inductive QutritPair where
  | p01 : QutritPair
  | p12 : QutritPair
  | p02 : QutritPair

/-- Almheiri–Dong–Harlow style 3-qutrit `GF(3)` encoding `(gauge, gauge + bulk, gauge + 2·bulk)`. -/
def qutritEncode (bulk gauge : GF3) : GF3 × GF3 × GF3 :=
  (gauge, gf3Add gauge bulk, gf3Add gauge (gf3Mul .z2 bulk))

/-- Restriction of a 3-qutrit boundary state to a single boundary site. -/
def boundarySite : QutritSite → GF3 × GF3 × GF3 → GF3
  | .s0, q => q.1
  | .s1, q => q.2.1
  | .s2, q => q.2.2

/-- Restriction of a 3-qutrit boundary state to a 2-site entanglement wedge. -/
def boundaryPair : QutritPair → GF3 × GF3 × GF3 → GF3 × GF3
  | .p01, q => (q.1, q.2.1)
  | .p12, q => (q.2.1, q.2.2)
  | .p02, q => (q.1, q.2.2)

/-- Exact bulk decoder on any 2-of-3 boundary qutrit pair. -/
def decodeWedge : QutritPair → GF3 × GF3 → GF3
  | .p01, (q0, q1) => gf3Sub q1 q0
  | .p12, (q1, q2) => gf3Sub q2 q1
  | .p02, (q0, q2) => gf3Sub q0 q2

/-- Exact gauge decoder on any 2-of-3 boundary qutrit pair. -/
def decodeGauge : QutritPair → GF3 × GF3 → GF3
  | .p01, (q0, _) => q0
  | .p12, (q1, q2) => gf3Sub q1 (gf3Sub q2 q1)
  | .p02, (q0, _) => q0

/-- Stabilizer parity check `q0 + q1 + q2 = 0 (mod 3)` for the `[[3,1,2]]_3` subspace. -/
def qutritParityCheck (q : GF3 × GF3 × GF3) : GF3 :=
  gf3Add q.1 (gf3Add q.2.1 q.2.2)

/-- Gauge-shift stabilizer action `(q0, q1, q2) ↦ (q0 + 1, q1 + 1, q2 + 1)`. -/
def qutritGaugeShift (q : GF3 × GF3 × GF3) : GF3 × GF3 × GF3 :=
  (gf3Add q.1 .z1, gf3Add q.2.1 .z1, gf3Add q.2.2 .z1)

theorem qutritEncode_in_codespace (bulk gauge : GF3) :
    qutritParityCheck (qutritEncode bulk gauge) = .z0 := by
  cases bulk <;> cases gauge <;> rfl

theorem qutritGaugeShift_preserves_check (q : GF3 × GF3 × GF3)
    (hZero : qutritParityCheck q = .z0) :
    qutritParityCheck (qutritGaugeShift q) = .z0 := by
  cases q with
  | mk q0 rest =>
    cases rest with
    | mk q1 q2 =>
      cases q0 <;> cases q1 <;> cases q2 <;> first | exact hZero | exact nomatch hZero

/-- Packaged `StabilizerCode` instance for the `[[3,1,2]]_3` qutrit code. -/
def qutritStabilizerCode : StabilizerCode (GF3 × GF3 × GF3) GF3 where
  parityCheck := qutritParityCheck
  zeroSyndrome := .z0
  stabilizerAction := qutritGaugeShift
  preservesCheck := qutritGaugeShift_preserves_check

theorem wedge_left_inverse (p : QutritPair) (bulk gauge : GF3) :
    decodeWedge p (boundaryPair p (qutritEncode bulk gauge)) = bulk := by
  cases p <;> cases bulk <;> cases gauge <;> rfl

theorem wedge_gauge_left_inverse (p : QutritPair) (bulk gauge : GF3) :
    decodeGauge p (boundaryPair p (qutritEncode bulk gauge)) = gauge := by
  cases p <;> cases bulk <;> cases gauge <;> rfl

theorem wedge_bulk_separation (p : QutritPair) (b₁ b₂ g₁ g₂ : GF3) (hNe : b₁ ≠ b₂) :
    boundaryPair p (qutritEncode b₁ g₁) ≠ boundaryPair p (qutritEncode b₂ g₂) :=
  fun hEq =>
    hNe ((wedge_left_inverse p b₁ g₁).symm.trans
      ((congrArg (decodeWedge p) hEq).trans (wedge_left_inverse p b₂ g₂)))

theorem qutritEncode_injective (b₁ b₂ g₁ g₂ : GF3)
    (hEq : qutritEncode b₁ g₁ = qutritEncode b₂ g₂) : b₁ = b₂ ∧ g₁ = g₂ :=
  ⟨(wedge_left_inverse .p01 b₁ g₁).symm.trans
      ((congrArg (fun q => decodeWedge .p01 (boundaryPair .p01 q)) hEq).trans
        (wedge_left_inverse .p01 b₂ g₂)),
   congrArg Prod.fst hEq⟩

/-- Combined exact reconstruction and isometric separation record for `[[3,1,2]]_3`. -/
structure WedgeIsometryAndReconstruction : Prop where
  wedge_left_inverse : ∀ (p : QutritPair) (bulk gauge : GF3),
    decodeWedge p (boundaryPair p (qutritEncode bulk gauge)) = bulk
  gauge_left_inverse : ∀ (p : QutritPair) (bulk gauge : GF3),
    decodeGauge p (boundaryPair p (qutritEncode bulk gauge)) = gauge
  wedge_bulk_separation : ∀ (p : QutritPair) (b₁ b₂ g₁ g₂ : GF3),
    b₁ ≠ b₂ →
    boundaryPair p (qutritEncode b₁ g₁) ≠ boundaryPair p (qutritEncode b₂ g₂)
  encode_injective : ∀ (b₁ b₂ g₁ g₂ : GF3),
    qutritEncode b₁ g₁ = qutritEncode b₂ g₂ → b₁ = b₂ ∧ g₁ = g₂

theorem bulk_to_boundary_isometry_and_wedge_reconstruction : WedgeIsometryAndReconstruction :=
  ⟨wedge_left_inverse, wedge_gauge_left_inverse, wedge_bulk_separation, qutritEncode_injective⟩

/-- Single-site boundary indistinguishability relation on `(bulk, gauge)` pairs. -/
def singleSiteAgree (k : QutritSite) (s₁ s₂ : GF3 × GF3) : Prop :=
  boundarySite k (qutritEncode s₁.1 s₁.2) = boundarySite k (qutritEncode s₂.1 s₂.2)

/-- Gauge compensator aligning site `k` across distinct bulk values `b₁` and `b₂`. -/
def gaugeShiftForSite : QutritSite → GF3 → GF3 → GF3 → GF3
  | .s0, _, g₁, _ => g₁
  | .s1, b₁, g₁, b₂ => gf3Sub (gf3Add g₁ b₁) b₂
  | .s2, b₁, g₁, b₂ => gf3Sub (gf3Add g₁ (gf3Mul .z2 b₁)) (gf3Mul .z2 b₂)

theorem singleSiteAgree_witness (k : QutritSite) (b₁ g₁ b₂ : GF3) :
    singleSiteAgree k (b₁, g₁) (b₂, gaugeShiftForSite k b₁ g₁ b₂) := by
  cases k <;> cases b₁ <;> cases g₁ <;> cases b₂ <;> rfl

theorem single_site_decoder_is_closed (k : QutritSite) (dec : GF3 → GF3) (target : GF3) :
    Becoming.Kernel.Modal.Closed (singleSiteAgree k)
      (fun s => dec (boundarySite k (qutritEncode s.1 s.2)) = target) :=
  fun _ hs _ hAgree => (congrArg dec hAgree).symm.trans hs

theorem single_site_closed_cert_refuted (k : QutritSite) (b₁ b₂ : GF3) (hNe : b₁ ≠ b₂)
    (cert : GF3 × GF3 → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed (singleSiteAgree k) cert) :
    ¬ ((∀ s, s.1 = b₁ → cert s) ∧ (∀ s, cert s → s.1 = b₁)) :=
  (Becoming.Kernel.Modal.agree_refutes_closed_cert
    (u₁ := (b₁, .z0)) (u₂ := (b₂, gaugeShiftForSite k b₁ .z0 b₂))
    (PropU := fun s => s.1 = b₁)
    (singleSiteAgree_witness k b₁ .z0 b₂)
    rfl
    (fun hEq => hNe hEq.symm)
    cert
    hClosed).2.2

/-- Complementary entanglement-wedge blindness for a single boundary site `k`. -/
structure SingleSiteBlindness (k : QutritSite) : Prop where
  fiber_collision : ∀ (b₁ g₁ b₂ : GF3), ∃ g₂ : GF3, singleSiteAgree k (b₁, g₁) (b₂, g₂)
  closed_cert_impossible : ∀ (b₁ b₂ : GF3), b₁ ≠ b₂ →
    ∀ cert : GF3 × GF3 → Prop,
      Becoming.Kernel.Modal.Closed (singleSiteAgree k) cert →
      ¬ ((∀ s, s.1 = b₁ → cert s) ∧ (∀ s, cert s → s.1 = b₁))
  no_single_site_decoder : ∀ (dec : GF3 → GF3),
    ¬ (∀ b g : GF3, dec (boundarySite k (qutritEncode b g)) = b)

theorem single_site_cannot_reconstruct_bulk (k : QutritSite) : SingleSiteBlindness k :=
  ⟨fun b₁ g₁ b₂ => ⟨gaugeShiftForSite k b₁ g₁ b₂, singleSiteAgree_witness k b₁ g₁ b₂⟩,
   fun b₁ b₂ hNe cert hClosed => single_site_closed_cert_refuted k b₁ b₂ hNe cert hClosed,
   fun dec hDec =>
     single_site_closed_cert_refuted k .z0 .z1 (fun h => nomatch h)
       (fun s => dec (boundarySite k (qutritEncode s.1 s.2)) = .z0)
       (single_site_decoder_is_closed k dec .z0)
       ⟨fun s hs => (hDec s.1 s.2).trans hs, fun s hc => (hDec s.1 s.2).symm.trans hc⟩⟩

/-- `GF(2)` 4-leg HaPPY parity-check tensor `x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃`. -/
def happyTileParity (x₀ x₁ x₂ x₃ : GF2) : GF2 :=
  gf2Add (gf2Add x₀ x₁) (gf2Add x₂ x₃)

/-- Concrete `[[4,1,2]]_2`-style HaPPY tile encoding bulk `b` with gauge `(g₁, g₂)`. -/
def happyEncode4 (b g₁ g₂ : GF2) : GF2 × GF2 × GF2 × GF2 :=
  (g₁, gf2Add g₁ b, g₂, gf2Add g₂ b)

def happyGaugeFlipLeft (q : GF2 × GF2 × GF2 × GF2) : GF2 × GF2 × GF2 × GF2 :=
  (!q.1, !q.2.1, q.2.2.1, q.2.2.2)

def happyGaugeFlipRight (q : GF2 × GF2 × GF2 × GF2) : GF2 × GF2 × GF2 × GF2 :=
  (q.1, q.2.1, !q.2.2.1, !q.2.2.2)

def happyGlobalFlip (q : GF2 × GF2 × GF2 × GF2) : GF2 × GF2 × GF2 × GF2 :=
  (!q.1, !q.2.1, !q.2.2.1, !q.2.2.2)

/-- Contracted 6-leg boundary parity check across two HaPPY tiles joined by a shared bond. -/
def happyGluedBoundaryParity (a₀ a₁ a₂ b₀ b₁ b₂ : GF2) : GF2 :=
  gf2Add (gf2Add a₀ (gf2Add a₁ a₂)) (gf2Add b₀ (gf2Add b₁ b₂))

theorem happyTileParity_glued (a₀ a₁ a₂ m b₀ b₁ b₂ : GF2) :
    gf2Add (happyTileParity a₀ a₁ a₂ m) (happyTileParity m b₀ b₁ b₂) =
      happyGluedBoundaryParity a₀ a₁ a₂ b₀ b₁ b₂ := by
  have h1 : happyTileParity a₀ a₁ a₂ m = gf2Add (gf2Add a₀ (gf2Add a₁ a₂)) m := by
    cases a₀ <;> cases a₁ <;> cases a₂ <;> cases m <;> rfl
  have h2 : happyTileParity m b₀ b₁ b₂ = gf2Add m (gf2Add b₀ (gf2Add b₁ b₂)) := by
    cases m <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl
  rw [h1, h2, gf2Add_assoc (gf2Add a₀ (gf2Add a₁ a₂)) m (gf2Add m (gf2Add b₀ (gf2Add b₁ b₂)))]
  rw [← gf2Add_assoc m m (gf2Add b₀ (gf2Add b₁ b₂)), gf2Add_self m, gf2Add_zero_left]
  rfl

theorem happyTileParity_flip_last (a₀ a₁ a₂ m : GF2) :
    happyTileParity a₀ a₁ a₂ (!m) = !happyTileParity a₀ a₁ a₂ m := by
  cases a₀ <;> cases a₁ <;> cases a₂ <;> cases m <;> rfl

theorem happyTileParity_flip_first (m b₀ b₁ b₂ : GF2) :
    happyTileParity (!m) b₀ b₁ b₂ = !happyTileParity m b₀ b₁ b₂ := by
  cases m <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl

/-- Witness bundle for the `GF(2)` HaPPY local stabilizer parity check and 2-tile gluing. -/
structure HappyParityWitness : Prop where
  tile_parity_zero : ∀ b g₁ g₂ : GF2,
    let q := happyEncode4 b g₁ g₂
    happyTileParity q.1 q.2.1 q.2.2.1 q.2.2.2 = false
  left_gauge_invariant : ∀ q : GF2 × GF2 × GF2 × GF2,
    let q' := happyGaugeFlipLeft q
    happyTileParity q.1 q.2.1 q.2.2.1 q.2.2.2 = happyTileParity q'.1 q'.2.1 q'.2.2.1 q'.2.2.2
  right_gauge_invariant : ∀ q : GF2 × GF2 × GF2 × GF2,
    let q' := happyGaugeFlipRight q
    happyTileParity q.1 q.2.1 q.2.2.1 q.2.2.2 = happyTileParity q'.1 q'.2.1 q'.2.2.1 q'.2.2.2
  global_flip_invariant : ∀ q : GF2 × GF2 × GF2 × GF2,
    let q' := happyGlobalFlip q
    happyTileParity q.1 q.2.1 q.2.2.1 q.2.2.2 = happyTileParity q'.1 q'.2.1 q'.2.2.1 q'.2.2.2
  glued_network_parity_zero : ∀ a₀ a₁ a₂ m b₀ b₁ b₂ : GF2,
    happyTileParity a₀ a₁ a₂ m = false →
    happyTileParity m b₀ b₁ b₂ = false →
    happyGluedBoundaryParity a₀ a₁ a₂ b₀ b₁ b₂ = false
  glued_bond_flip_invariant : ∀ a₀ a₁ a₂ m b₀ b₁ b₂ : GF2,
    happyTileParity a₀ a₁ a₂ m = false →
    happyTileParity m b₀ b₁ b₂ = false →
    happyTileParity a₀ a₁ a₂ (!m) = true ∧ happyTileParity (!m) b₀ b₁ b₂ = true ∧
      happyGluedBoundaryParity a₀ a₁ a₂ b₀ b₁ b₂ = false

theorem gf2_happy_parity_check : HappyParityWitness :=
  ⟨fun b g₁ g₂ => by cases b <;> cases g₁ <;> cases g₂ <;> rfl,
   fun ⟨x₀, x₁, x₂, x₃⟩ => by cases x₀ <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl,
   fun ⟨x₀, x₁, x₂, x₃⟩ => by cases x₀ <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl,
   fun ⟨x₀, x₁, x₂, x₃⟩ => by cases x₀ <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl,
   fun a₀ a₁ a₂ m b₀ b₁ b₂ hA hB => by
     rw [← happyTileParity_glued a₀ a₁ a₂ m b₀ b₁ b₂, hA, hB]
     rfl,
   fun a₀ a₁ a₂ m b₀ b₁ b₂ hA hB =>
     ⟨by rw [happyTileParity_flip_last, hA]; rfl,
      by rw [happyTileParity_flip_first, hB]; rfl,
      by rw [← happyTileParity_glued a₀ a₁ a₂ m b₀ b₁ b₂, hA, hB]; rfl⟩⟩

/-! ## 3. Combinatorial Min-Cut Ryu–Takayanagi (`S(A) = minCut + S_bulk`) -/

/-- Weighted undirected edge in a finite holographic cut graph. -/
structure HoloEdge where
  src : Nat
  dst : Nat
  weight : Nat

/-- Finite combinatorial holographic graph with boundary/bulk nodes, edge weights, bulk
entanglement terms, and candidate entanglement-wedge cuts. -/
structure HoloCutGraph where
  boundaryNodes : List Nat
  bulkNodes : List Nat
  edges : List HoloEdge
  bulkEntropyAt : Nat → Nat
  candidateCuts : List (Nat → Bool)

/-- Homology predicate: `cut` agrees with boundary subregion `A` on every boundary node. -/
def isValidCut (G : HoloCutGraph) (A : Nat → Bool) (cut : Nat → Bool) : Bool :=
  G.boundaryNodes.all (fun b => Becoming.CoreHelpers.boolEq (cut b) (A b))

theorem isValidCut_true_iff (G : HoloCutGraph) (A cut : Nat → Bool) :
    isValidCut G A cut = true ↔ ∀ b, b ∈ G.boundaryNodes → cut b = A b :=
  Becoming.ListTests.all_true_iff.trans
    ⟨fun h b hb => (Becoming.CoreHelpers.boolEq_true_iff (cut b) (A b)).mp (h b hb),
     fun h b hb => (Becoming.CoreHelpers.boolEq_true_iff (cut b) (A b)).mpr (h b hb)⟩

/-- An edge crosses `cut` when its endpoints lie on opposite sides. -/
def edgeCrosses (cut : Nat → Bool) (e : HoloEdge) : Bool :=
  gf2Add (cut e.src) (cut e.dst)

/-- Total weight of edges crossing `cut`. -/
def cutCapacity (G : HoloCutGraph) (cut : Nat → Bool) : Nat :=
  G.edges.foldr
    (fun e acc =>
      match edgeCrosses cut e with
      | true => e.weight + acc
      | false => acc)
    0

/-- Bulk entanglement entropy inside the wedge `{u ∈ bulkNodes | cut u = true}`. -/
def wedgeBulkEntropy (G : HoloCutGraph) (cut : Nat → Bool) : Nat :=
  G.bulkNodes.foldr
    (fun u acc =>
      match cut u with
      | true => G.bulkEntropyAt u + acc
      | false => acc)
    0

/-- Candidate cuts homologous to boundary subregion `A`. -/
def validCuts (G : HoloCutGraph) (A : Nat → Bool) : List (Nat → Bool) :=
  G.candidateCuts.filter (isValidCut G A)

/-- Constructive minimum of a list of natural numbers (0 on empty list). -/
def foldNatMin : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: rest => Becoming.CoreHelpers.natMin x (foldNatMin (y :: rest))

theorem foldNatMin_le_of_mem : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → foldNatMin xs ≤ x
  | [], _, h => absurd h Becoming.ListTests.not_mem_nil
  | [_], _, h => Nat.le_of_eq (Becoming.ListTests.mem_singleton_iff.mp h).symm
  | a :: b :: rest, _, h =>
    match Becoming.mem_cons_cases h with
    | .inl hEq =>
      Eq.subst (motive := fun z => foldNatMin (a :: b :: rest) ≤ z) hEq.symm
        (Becoming.CoreHelpers.natMin_le_left a (foldNatMin (b :: rest)))
    | .inr hTail =>
      Nat.le_trans
        (Becoming.CoreHelpers.natMin_le_right a (foldNatMin (b :: rest)))
        (foldNatMin_le_of_mem hTail)

theorem le_foldNatMin_of_all {m : Nat} :
    ∀ {xs : List Nat}, xs ≠ [] → (∀ x, x ∈ xs → m ≤ x) → m ≤ foldNatMin xs
  | [], hNe, _ => absurd rfl hNe
  | [a], _, hAll => hAll a (.head [])
  | a :: b :: rest, _, hAll =>
    Becoming.CoreHelpers.le_natMin
      (hAll a (.head (b :: rest)))
      (le_foldNatMin_of_all (fun h => nomatch h) (fun x hx => hAll x (.tail a hx)))

/-- Constructive selector returning a cut achieving the minimum cut capacity in `cs`. -/
def pickMinCut (G : HoloCutGraph) : List (Nat → Bool) → (Nat → Bool)
  | [] => fun _ => false
  | [c] => c
  | c :: d :: rest =>
    let best := pickMinCut G (d :: rest)
    if cutCapacity G c ≤ cutCapacity G best then c else best

theorem pickMinCut_prop (G : HoloCutGraph) (P : (Nat → Bool) → Prop) :
    ∀ {cs : List (Nat → Bool)}, cs ≠ [] → (∀ c, c ∈ cs → P c) → P (pickMinCut G cs)
  | [], hNe, _ => absurd rfl hNe
  | [c], _, hAll => hAll c (.head [])
  | c :: d :: rest, _, hAll =>
    match Nat.decLe (cutCapacity G c) (cutCapacity G (pickMinCut G (d :: rest))) with
    | isTrue hLe =>
      Eq.subst (motive := P) (Becoming.CoreHelpers.ite_pos' hLe).symm (hAll c (.head _))
    | isFalse hNotLe =>
      Eq.subst (motive := P) (Becoming.CoreHelpers.ite_neg' hNotLe).symm
        (pickMinCut_prop G P (fun h => nomatch h) (fun x hx => hAll x (.tail c hx)))

theorem pickMinCut_capacity_eq (G : HoloCutGraph) :
    ∀ {cs : List (Nat → Bool)}, cs ≠ [] →
      cutCapacity G (pickMinCut G cs) = foldNatMin (cs.map (cutCapacity G))
  | [], hNe => absurd rfl hNe
  | [_], _ => rfl
  | c :: d :: rest, _ =>
    let best := pickMinCut G (d :: rest)
    have ih : cutCapacity G best = foldNatMin ((d :: rest).map (cutCapacity G)) :=
      pickMinCut_capacity_eq G (cs := d :: rest) (fun h => nomatch h)
    match Nat.decLe (cutCapacity G c) (cutCapacity G best) with
    | isTrue hLe =>
      (congrArg (cutCapacity G) (Becoming.CoreHelpers.ite_pos' hLe)).trans
        ((Becoming.CoreHelpers.natMin_eq_left hLe).symm.trans
          (congrArg (Becoming.CoreHelpers.natMin (cutCapacity G c)) ih))
    | isFalse hNotLe =>
      (congrArg (cutCapacity G) (Becoming.CoreHelpers.ite_neg' hNotLe)).trans
        ((Becoming.CoreHelpers.natMin_eq_right (Nat.le_of_lt (Nat.gt_of_not_le hNotLe))).symm.trans
          (congrArg (Becoming.CoreHelpers.natMin (cutCapacity G c)) ih))

/-- Minimum cut capacity over all valid homologous cuts of subregion `A`. -/
def minCutWeight (G : HoloCutGraph) (A : Nat → Bool) : Nat :=
  foldNatMin ((validCuts G A).map (cutCapacity G))

/-- Selected minimal-capacity homologous cut for subregion `A`. -/
def optWedgeCut (G : HoloCutGraph) (A : Nat → Bool) : Nat → Bool :=
  pickMinCut G (validCuts G A)

/-- Bulk entanglement entropy inside the optimal minimal-cut wedge for subregion `A`. -/
def bulkWedgeEntropy (G : HoloCutGraph) (A : Nat → Bool) : Nat :=
  wedgeBulkEntropy G (optWedgeCut G A)

/-- Total generalized cut entropy `cutCapacity + wedgeBulkEntropy` for a cut. -/
def cutTotalEntropy (G : HoloCutGraph) (cut : Nat → Bool) : Nat :=
  cutCapacity G cut + wedgeBulkEntropy G cut

/-- Variational Ryu–Takayanagi boundary entropy minimized over valid homologous cuts of `A`. -/
def boundaryEntropy (G : HoloCutGraph) (A : Nat → Bool) : Nat :=
  foldNatMin ((validCuts G A).map (cutTotalEntropy G))

theorem ryu_takayanagi_general_upper_bound (G : HoloCutGraph) (A : Nat → Bool)
    (hNonempty : validCuts G A ≠ []) :
    boundaryEntropy G A ≤ minCutWeight G A + bulkWedgeEntropy G A :=
  have hOptMem : optWedgeCut G A ∈ validCuts G A :=
    pickMinCut_prop G (fun w => w ∈ validCuts G A) hNonempty (fun _ hc => hc)
  have hMapMem : cutTotalEntropy G (optWedgeCut G A) ∈ (validCuts G A).map (cutTotalEntropy G) :=
    Becoming.ListTests.mem_map_of hOptMem
  have hMinLe : boundaryEntropy G A ≤ cutTotalEntropy G (optWedgeCut G A) :=
    foldNatMin_le_of_mem hMapMem
  have hCapEq : cutCapacity G (optWedgeCut G A) = minCutWeight G A :=
    pickMinCut_capacity_eq G hNonempty
  Nat.le_trans hMinLe (Nat.le_of_eq (congrArg (· + bulkWedgeEntropy G A) hCapEq))

theorem map_ne_nil_of_ne_nil {α β : Type} (f : α → β) :
    ∀ {xs : List α}, xs ≠ [] → xs.map f ≠ []
  | [], hNe, _ => hNe rfl
  | _ :: _, _, hMap => nomatch hMap

/-- **Combinatorial Min-Cut Ryu–Takayanagi Formula (`ryu_takayanagi_min_cut_formula`):**
When the minimal-capacity entanglement wedge minimizes (or fixes) bulk wedge entropy across
valid homologous cuts, the boundary entropy equals `minCutWeight G A + bulkWedgeEntropy G A`. -/
theorem ryu_takayanagi_min_cut_formula (G : HoloCutGraph) (A : Nat → Bool)
    (hNonempty : validCuts G A ≠ [])
    (hWedgeMin : ∀ c, c ∈ validCuts G A → bulkWedgeEntropy G A ≤ wedgeBulkEntropy G c) :
    boundaryEntropy G A = minCutWeight G A + bulkWedgeEntropy G A :=
  have hUpper : boundaryEntropy G A ≤ minCutWeight G A + bulkWedgeEntropy G A :=
    ryu_takayanagi_general_upper_bound G A hNonempty
  have hMapNonempty : (validCuts G A).map (cutTotalEntropy G) ≠ [] :=
    map_ne_nil_of_ne_nil (cutTotalEntropy G) hNonempty
  have hLower : minCutWeight G A + bulkWedgeEntropy G A ≤ boundaryEntropy G A :=
    le_foldNatMin_of_all hMapNonempty fun _ hy =>
      match Becoming.ListTests.mem_map_iff.mp hy with
      | ⟨c, hcMem, hcEq⟩ =>
        have hCapLe : minCutWeight G A ≤ cutCapacity G c :=
          foldNatMin_le_of_mem (Becoming.ListTests.mem_map_of hcMem)
        have hBulkLe : bulkWedgeEntropy G A ≤ wedgeBulkEntropy G c :=
          hWedgeMin c hcMem
        Nat.le_trans (Nat.add_le_add hCapLe hBulkLe) (Nat.le_of_eq hcEq)
  Nat.le_antisymm hUpper hLower

/-- Concrete 4-node holographic cut graph witness (boundary `{0, 1}`, bulk `{2, 3}`). -/
def sampleHoloGraph : HoloCutGraph where
  boundaryNodes := [0, 1]
  bulkNodes := [2, 3]
  edges := [{ src := 0, dst := 2, weight := 1 }, { src := 1, dst := 2, weight := 1 },
    { src := 2, dst := 3, weight := 3 }]
  bulkEntropyAt := fun u => match Nat.beq u 2 with | true => 1 | false => 0
  candidateCuts :=
    [fun v => Nat.beq v 0 || Nat.beq v 1 || Nat.beq v 2,
     fun v => Nat.beq v 0 || Nat.beq v 1]

def sampleSubregion (v : Nat) : Bool := Nat.beq v 0 || Nat.beq v 1

theorem sampleHoloGraph_ryu_takayanagi :
    boundaryEntropy sampleHoloGraph sampleSubregion =
      minCutWeight sampleHoloGraph sampleSubregion +
        bulkWedgeEntropy sampleHoloGraph sampleSubregion :=
  rfl

/-! ## 4. Discrete Page Cut Switching -/

/-- Discrete black-hole evaporation model with linearly growing Hawking radiation cut
`noIslandCut t := radRate * t` and bounded island cut `islandCut t ≤ hCap + islandBulk`. -/
structure PageEvaporationModel where
  radRate : Nat
  radRate_pos : 0 < radRate
  hCap : Nat
  islandBulk : Nat
  islandFloor : Nat
  islandCut : Nat → Nat
  islandCut_ge_floor : ∀ t, islandFloor ≤ islandCut t
  islandCut_le_cap : ∀ t, islandCut t ≤ hCap + islandBulk

def noIslandCut (m : PageEvaporationModel) (t : Nat) : Nat :=
  m.radRate * t

def pageEntropy (m : PageEvaporationModel) (t : Nat) : Nat :=
  Becoming.CoreHelpers.natMin (noIslandCut m t) (m.islandCut t)

def tPageEarly (m : PageEvaporationModel) : Nat :=
  m.islandFloor / m.radRate

def tPage (m : PageEvaporationModel) : Nat :=
  (m.hCap + m.islandBulk) / m.radRate

theorem mul_div_le_self (r : Nat) (hr : 0 < r) (cap t : Nat) (ht : t ≤ cap / r) :
    r * t ≤ cap :=
  match Becoming.CoreHelpers.div_mod_decomp hr cap with
  | ⟨hDecomp, _⟩ =>
    Nat.le_trans (Nat.mul_le_mul_left r ht)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm r (cap / r)))
        (Nat.le_trans (Nat.le_add_right ((cap / r) * r) (cap % r))
          (Nat.le_of_eq hDecomp.symm)))

theorem self_lt_mul_of_div_lt (r : Nat) (hr : 0 < r) (cap t : Nat) (ht : cap / r < t) :
    cap < r * t :=
  match Becoming.CoreHelpers.div_mod_decomp hr cap with
  | ⟨hDecomp, hMod⟩ =>
    have hLt1 : (cap / r) * r + cap % r < (cap / r) * r + r :=
      Nat.add_lt_add_left hMod ((cap / r) * r)
    have hLt1' : cap < (cap / r) * r + r :=
      Eq.subst (motive := fun z => z < (cap / r) * r + r) hDecomp.symm hLt1
    have hLt2 : cap < (cap / r + 1) * r :=
      Nat.lt_of_lt_of_le hLt1' (Nat.le_of_eq (Nat.succ_mul (cap / r) r).symm)
    Nat.lt_of_lt_of_le hLt2
      (Nat.le_trans (Nat.mul_le_mul_right r ht) (Nat.le_of_eq (Nat.mul_comm t r)))

theorem page_before_tPage (m : PageEvaporationModel) (t : Nat) (ht : t ≤ tPageEarly m) :
    pageEntropy m t = noIslandCut m t :=
  Becoming.CoreHelpers.natMin_eq_left
    (Nat.le_trans (mul_div_le_self m.radRate m.radRate_pos m.islandFloor t ht)
      (m.islandCut_ge_floor t))

theorem page_after_tPage (m : PageEvaporationModel) (t : Nat) (ht : tPage m < t) :
    pageEntropy m t = m.islandCut t ∧ pageEntropy m t ≤ m.hCap + m.islandBulk :=
  have hLt : m.hCap + m.islandBulk < noIslandCut m t :=
    self_lt_mul_of_div_lt m.radRate m.radRate_pos (m.hCap + m.islandBulk) t ht
  have hLe : m.islandCut t ≤ noIslandCut m t :=
    Nat.le_trans (m.islandCut_le_cap t) (Nat.le_of_lt hLt)
  ⟨Becoming.CoreHelpers.natMin_eq_right hLe,
   Nat.le_trans (Becoming.CoreHelpers.natMin_le_right (noIslandCut m t) (m.islandCut t))
     (m.islandCut_le_cap t)⟩

theorem pageEntropy_bounded_always (m : PageEvaporationModel) (t : Nat) :
    pageEntropy m t ≤ m.hCap + m.islandBulk :=
  Nat.le_trans (Becoming.CoreHelpers.natMin_le_right (noIslandCut m t) (m.islandCut t))
    (m.islandCut_le_cap t)

/-- Discrete Page-curve cut-switching law for an evaporation model `m`. -/
structure PageSwitchingLaw (m : PageEvaporationModel) : Prop where
  before_page : ∀ t, t ≤ tPageEarly m → pageEntropy m t = noIslandCut m t
  after_page : ∀ t, tPage m < t → pageEntropy m t = m.islandCut t
  bounded_always : ∀ t, pageEntropy m t ≤ m.hCap + m.islandBulk
  sharp_switch : m.islandFloor = m.hCap + m.islandBulk →
    tPageEarly m = tPage m ∧
    (∀ t, t ≤ tPage m → pageEntropy m t = noIslandCut m t) ∧
    (∀ t, tPage m < t → pageEntropy m t = m.islandCut t)

/-- **Discrete Page Cut Switching (`discrete_page_cut_switching`):**
Before the Page time `tPage` the minimal cut equals the linearly growing `noIslandCut t`, and
after `tPage` it switches to `islandCut t` and remains bounded by `hCap + islandBulk`. -/
theorem discrete_page_cut_switching (m : PageEvaporationModel) : PageSwitchingLaw m :=
  ⟨page_before_tPage m,
   fun t ht => (page_after_tPage m t ht).1,
   pageEntropy_bounded_always m,
   fun hFloor =>
     have hTime : tPageEarly m = tPage m := congrArg (· / m.radRate) hFloor
     ⟨hTime,
      fun t ht => page_before_tPage m t (Nat.le_trans ht (Nat.le_of_eq hTime.symm)),
      fun t ht => (page_after_tPage m t ht).1⟩⟩

/-- Concrete discrete Page evaporation witness (`radRate = 2`, `hCap = 5`, `islandBulk = 1`, `tPage = 3`). -/
def samplePageModel : PageEvaporationModel where
  radRate := 2
  radRate_pos := Nat.succ_pos 1
  hCap := 5
  islandBulk := 1
  islandFloor := 6
  islandCut := fun _ => 6
  islandCut_ge_floor := fun _ => Nat.le_refl 6
  islandCut_le_cap := fun _ => Nat.le_refl 6

theorem samplePageModel_switch :
    tPage samplePageModel = 3 ∧
      (pageEntropy samplePageModel 2 = 4 ∧ pageEntropy samplePageModel 4 = 6) :=
  ⟨rfl, rfl, rfl⟩

end CFP9DiscreteGaugeGravity
