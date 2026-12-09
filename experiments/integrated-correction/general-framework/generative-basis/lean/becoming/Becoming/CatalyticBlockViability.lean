import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.MultiScaleViability

/-!
# Stride ≥ 2 Catalytic Block Viability & Strict Multi-Scale Separation (`Becoming.CatalyticBlockViability`)

Pure (`0` axioms), `Init`-only catalytic block-return viability engine joining
`Becoming.Kernel.DissipativeOpen` (`trace_paired_le`, `RightCancellative`, `Network.pooled`),
`Becoming.Kernel.Modal` (`Closed`, `Gfp`), and `Becoming.MultiScaleViability` (`LaxSim`,
`lax_kernel_of_certificate`) (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` warnings).

Formalizes:
1. **Subtraction-Free Block Return & Excursion (`trace_epoch`, `catalytic_block_return`,
   `catalytic_block_excursion`):**
   Direct calls to `DiscreteDissipative.trace_paired_le` + `RightCancellative M` over any
   interchange scale: net block-boundary return yields `M.le (D.storage x') (D.storage x)`,
   while an in-block borrow bound `B` yields `M.le (D.storage u) (M.add (D.storage x) B)`.
2. **Catalytic Block `Gfp` Viability (`catalyticBlockSet`, `catalytic_block_gfp_viability`,
   `network_catalytic_block_gfp_viability`):**
   Certifies `Modal.Closed`, eternal `Modal.Gfp`, and all-traces guard preservation from
   block-boundary return + in-block borrow bound `B`, lifted to arbitrary `Network`s via
   `Network.pooled`.
3. **Bridge to `MultiScaleViability.LaxSim` (`SlackDist.rise`, `staticNatProcess`,
   `catalytic_block_to_laxSim`):**
   Constructs a genuine `LaxSim` onto `staticNatProcess` over `SlackDist.rise` whose
   `lax_kernel_of_certificate` at `Δ = 0` certifies `Viability.Kernel`.
4. **Witness B1 — Stride-2 Catalytic Borrow-and-Return Buffer (`catalytic_stride_two_strict_separation`):**
   Simultaneously proves: (1) 1-step neutrality fails, (2) NO storage sublevel is closed,
   (3) NO storage-only 1-step invariant certifies `guard`, (4) NO autonomous (time-free
   storage-only `Epoch`) unit-stride `LaxSim` onto a non-increasing `Nat` macro absorbs at
   any `Δ`, and (5) `catalytic_block_gfp_viability` certifies eternal `Gfp`,
   `catBuf_stride_two_symmetric_kernel` (via `catBuf_stride_two_symmetric_laxSim`, using the
   EXACT SAME symmetric `SlackDist.nat`, time-free `Epoch := fun _ _ => True`, and
   `staticNatProcess` as Clause 4, isolating stride `1` vs. stride `2` alone) certifies
   `Viability.Kernel` from both `(R, false)` and `(R, true)`, and `oscRun R B` witnesses a
   live infinite run oscillating `R ↔ R + B`.
5. **Witness B2 — Stride-3 2-Node Catalytic Handoff Network (`catalytic_handoff_network_strict_separation`):**
   Pooled 1-step neutrality fails at phase `0` and no pooled storage sublevel is closed, yet
   `network_catalytic_block_gfp_viability` certifies eternal `Modal.Gfp`.
-/

namespace Becoming.CatalyticBlockViability

open Becoming
open Generative
open Becoming.Kernel
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched

universe u v w z q

/-! ## 1. Subtraction-Free Block Return & Excursion -/

/-- Stepwise epoch transport along a `Generative.Trace` (`0` axioms). -/
theorem trace_epoch {X : Type v} {U : Type w} {P : Process X U}
    {Epoch : Nat → X → Prop}
    (hEpochStep : ∀ t x u x', Epoch t x → P.step x u x' → Epoch (t + 1) x') :
    ∀ {t₀ : Nat} {x x' : X} {us : List U},
      Epoch t₀ x → Trace P x us x' → Epoch (t₀ + us.length) x' :=
  Viability.epochTrace (fun hEp hStep => hEpochStep _ _ _ _ hEp hStep)

/-- **Catalytic Block Return (`catalytic_block_return`, `0` axioms):**
Direct call to `DiscreteDissipative.trace_paired_le` + `RightCancellative M` (no subtraction):
whenever pooled block draws do not exceed pooled block supplies, end-of-block storage does not
exceed start-of-block storage. -/
theorem catalytic_block_return {V : Type u} {M : DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : DissipativeOpen.Interchange M)
    (hCancel : RightCancellative M) {P : Process X U} (s d : U → V)
    (hStep : ∀ x u x', P.step x u x' → D.step x u x')
    (hs : ∀ x u x', P.step x u x' → M.le (s u) (D.outRate u (D.out x u)))
    (hd : ∀ x u x', P.step x u x' → M.le (D.inRate u (D.out x u)) (d u))
    {x x' : X} {us : List U} (hTr : Trace P x us x')
    (hReturn : M.le (M.sum us d) (M.sum us s)) :
    M.le (D.storage x') (D.storage x) :=
  hCancel
    (M.le_trans (D.trace_paired_le hI s d hStep hs hd hTr)
      (M.add_le_add (M.le_refl (D.storage x)) hReturn))

/-- **Catalytic Block Excursion (`catalytic_block_excursion`, `0` axioms):**
Direct call to `DiscreteDissipative.trace_paired_le` + `RightCancellative M` (no subtraction):
whenever an in-block prefix has pooled draws bounded by `M.add B (M.sum us s)`, the
intermediate storage stays within `M.add (D.storage x) B`. -/
theorem catalytic_block_excursion {V : Type u} {M : DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : DissipativeOpen.Interchange M)
    (hCancel : RightCancellative M) {P : Process X U} (s d : U → V)
    (hStep : ∀ x u x', P.step x u x' → D.step x u x')
    (hs : ∀ x u x', P.step x u x' → M.le (s u) (D.outRate u (D.out x u)))
    (hd : ∀ x u x', P.step x u x' → M.le (D.inRate u (D.out x u)) (d u))
    {B : V} {x u : X} {us : List U} (hTr : Trace P x us u)
    (hBorrow : M.le (M.sum us d) (M.add B (M.sum us s))) :
    M.le (D.storage u) (M.add (D.storage x) B) :=
  hCancel
    (M.le_trans (D.trace_paired_le hI s d hStep hs hd hTr)
      (M.le_trans (M.add_le_add (M.le_refl (D.storage x)) hBorrow)
        (DissipativeOpen.OrderedScale.le_of_eq M
          (DissipativeOpen.OrderedScale.add_assoc_of_interchange M hI
            (D.storage x) B (M.sum us s)).symm)))

/-! ## 2. Catalytic Block `Gfp` Viability & Network Lift -/

/-- States reachable strictly inside a sampling block from a block-start in `Epoch (σ k)` with
storage at most `R`. -/
def catalyticBlockSet {V : Type u} {M : DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (Allowed : X → U → Prop)
    (σ : Nat → Nat) (Epoch : Nat → X → Prop) (R : V) (x : X) : Prop :=
  ∃ (k : Nat) (x₀ : X) (w : List U),
    Epoch (σ k) x₀ ∧ D.sublevel R x₀ ∧ w.length < σ (k + 1) - σ k ∧
    Trace (D.toProcess Allowed) x₀ w x

theorem lt_or_eq_of_le_nat : ∀ {a b : Nat}, a ≤ b → a < b ∨ a = b
  | _, _, .refl => .inr rfl
  | _, _, .step h => .inl (Nat.lt_succ_of_le h)

/-- `catalyticBlockSet` is `Modal.Closed` under allowed steps whenever full blocks return
(`hReturn`). -/
theorem catalyticBlockSet_closed {V : Type u} {M : DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : DissipativeOpen.Interchange M)
    (hCancel : RightCancellative M) {Allowed : X → U → Prop}
    {σ : Nat → Nat} (hStrict : Strict σ)
    {Epoch : Nat → X → Prop}
    (hEpochStep : ∀ t x u x', Epoch t x → (D.toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → V)
    (hs : ∀ x u x', (D.toProcess Allowed).step x u x' → M.le (s u) (D.outRate u (D.out x u)))
    (hd : ∀ x u x', (D.toProcess Allowed).step x u x' → M.le (D.inRate u (D.out x u)) (d u))
    (R : V)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w x' → M.le (M.sum w d) (M.sum w s)) :
    Closed (D.allowedStepRel Allowed) (catalyticBlockSet D Allowed σ Epoch R) :=
  fun x ⟨k, x₀, w, hEp, hSub, hLt, hTr⟩ t ⟨u, hStep⟩ =>
    have hTr' : Trace (D.toProcess Allowed) x₀ (w ++ [u]) t :=
      trace_append_iff.mpr ⟨x, hTr, .cons hStep (.nil t)⟩
    have hLen : (w ++ [u]).length = w.length + 1 := ListTests.length_append w [u]
    match lt_or_eq_of_le_nat (hLt : w.length + 1 ≤ σ (k + 1) - σ k) with
    | .inl hIn =>
      ⟨k, x₀, w ++ [u], hEp, hSub, Nat.lt_of_le_of_lt (Nat.le_of_eq hLen) hIn, hTr'⟩
    | .inr hEnd =>
      have hFull : (w ++ [u]).length = σ (k + 1) - σ k := hLen.trans hEnd
      have hEp' : Epoch (σ (k + 1)) t :=
        Eq.subst (motive := fun n => Epoch n t)
          ((congrArg (σ k + ·) hFull).trans (add_sub_of_le (Nat.le_of_lt (hStrict k))))
          (trace_epoch hEpochStep hEp hTr')
      have hRet : M.le (D.storage t) (D.storage x₀) :=
        catalytic_block_return D hI hCancel s d (fun _ _ _ h => And.right h) hs hd hTr'
          (hReturn k x₀ (w ++ [u]) t hEp hFull hTr')
      ⟨k + 1, t, [], hEp', M.le_trans hRet hSub,
        Naturals.le_sub_of_add_le (hStrict (k + 1)), .nil t⟩

/-- **Catalytic Block `Gfp` Viability (`catalytic_block_gfp_viability`, `0` axioms):**
From block-boundary return (`hReturn`) and in-block borrow bound `B` (`hBorrow`),
`catalyticBlockSet` is `Modal.Closed`, every block-start state `(Epoch (σ 0) x₀, D.sublevel R x₀)`
lies in eternal `Modal.Gfp` for `guard`, and every reachable state satisfies `guard`. -/
theorem catalytic_block_gfp_viability {V : Type u} {M : DissipativeOpen.OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : DissipativeOpen.Interchange M)
    (hCancel : RightCancellative M) {Allowed : X → U → Prop}
    {σ : Nat → Nat} (hStrict : Strict σ)
    {Epoch : Nat → X → Prop}
    (hEpochStep : ∀ t x u x', Epoch t x → (D.toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → V)
    (hs : ∀ x u x', (D.toProcess Allowed).step x u x' → M.le (s u) (D.outRate u (D.out x u)))
    (hd : ∀ x u x', (D.toProcess Allowed).step x u x' → M.le (D.inRate u (D.out x u)) (d u))
    (R B : V)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w x' → M.le (M.sum w d) (M.sum w s))
    (hBorrow : ∀ k x₀ w u, Epoch (σ k) x₀ → w.length < σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w u → M.le (M.sum w d) (M.add B (M.sum w s)))
    {guard : X → Prop} (hSound : ∀ x, D.sublevel (M.add R B) x → guard x)
    {x₀ : X} (hEp₀ : Epoch (σ 0) x₀) (hSub₀ : D.sublevel R x₀) :
    Closed (D.allowedStepRel Allowed) (catalyticBlockSet D Allowed σ Epoch R) ∧
    Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) x₀ ∧
    (∀ x', (∃ us, Trace (D.toProcess Allowed) x₀ us x') → guard x') :=
  have hClosed : Closed (D.allowedStepRel Allowed) (catalyticBlockSet D Allowed σ Epoch R) :=
    catalyticBlockSet_closed D hI hCancel hStrict hEpochStep s d hs hd R hReturn
  have hWithin : ∀ x, catalyticBlockSet D Allowed σ Epoch R x → guard x :=
    fun x ⟨k, x₁, w, hEp₁, hSub₁, hLt₁, hTr₁⟩ =>
      have hExc : M.le (D.storage x) (M.add (D.storage x₁) B) :=
        catalytic_block_excursion D hI hCancel s d (fun _ _ _ h => And.right h) hs hd hTr₁
          (hBorrow k x₁ w x hEp₁ hLt₁ hTr₁)
      hSound x (M.le_trans hExc (M.add_le_add hSub₁ (M.le_refl B)))
  have hPost : PostFixed (guardBoxOp (D.allowedStepRel Allowed) guard)
      (catalyticBlockSet D Allowed σ Epoch R) :=
    (postFixed_guardBoxOp_iff (D.allowedStepRel Allowed) guard _).mpr ⟨hWithin, hClosed⟩
  have hStart : catalyticBlockSet D Allowed σ Epoch R x₀ :=
    ⟨0, x₀, [], hEp₀, hSub₀, Naturals.le_sub_of_add_le (hStrict 0), .nil x₀⟩
  have hGfp : Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) x₀ :=
    gfp_greatest hPost x₀ hStart
  ⟨hClosed, hGfp, (gfp_step_viability (D.toProcess Allowed) guard x₀).mp hGfp⟩

/-- **Network Catalytic Block `Gfp` Viability (`network_catalytic_block_gfp_viability`, `0` axioms):**
Applies `catalytic_block_gfp_viability` to the pooled dissipative component `N.pooled hI` of any
multi-node `Network`. -/
theorem network_catalytic_block_gfp_viability {V : Type u} {M : DissipativeOpen.OrderedScale V}
    {ι : Type q} {X : Type v} {U : Type w}
    (N : Network V M ι X U) (hI : DissipativeOpen.Interchange M)
    (hCancel : RightCancellative M) {Allowed : X → U → Prop}
    {σ : Nat → Nat} (hStrict : Strict σ)
    {Epoch : Nat → X → Prop}
    (hEpochStep : ∀ t x u x', Epoch t x →
      ((N.pooled hI).toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → V)
    (hs : ∀ x u x', ((N.pooled hI).toProcess Allowed).step x u x' →
      M.le (s u) ((N.pooled hI).outRate u ((N.pooled hI).out x u)))
    (hd : ∀ x u x', ((N.pooled hI).toProcess Allowed).step x u x' →
      M.le ((N.pooled hI).inRate u ((N.pooled hI).out x u)) (d u))
    (R B : V)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace ((N.pooled hI).toProcess Allowed) x₀ w x' → M.le (M.sum w d) (M.sum w s))
    (hBorrow : ∀ k x₀ w u, Epoch (σ k) x₀ → w.length < σ (k + 1) - σ k →
      Trace ((N.pooled hI).toProcess Allowed) x₀ w u → M.le (M.sum w d) (M.add B (M.sum w s)))
    {guard : X → Prop} (hSound : ∀ x, (N.pooled hI).sublevel (M.add R B) x → guard x)
    {x₀ : X} (hEp₀ : Epoch (σ 0) x₀) (hSub₀ : (N.pooled hI).sublevel R x₀) :
    Closed ((N.pooled hI).allowedStepRel Allowed)
      (catalyticBlockSet (N.pooled hI) Allowed σ Epoch R) ∧
    Gfp (guardBoxOp ((N.pooled hI).allowedStepRel Allowed) guard) x₀ ∧
    (∀ x', (∃ us, Trace ((N.pooled hI).toProcess Allowed) x₀ us x') → guard x') :=
  catalytic_block_gfp_viability (N.pooled hI) hI hCancel hStrict hEpochStep s d hs hd R B
    hReturn hBorrow hSound hEp₀ hSub₀

/-! ## 3. Bridge to `MultiScaleViability.LaxSim` (`SlackDist.rise` & `staticNatProcess`) -/

/-- One-sided upward excursion slack distance on `Nat`: `d x y = x - y` (how far `x` has risen
above `y`). Dual to `SlackDist.drop`. -/
def _root_.Becoming.SlackDist.rise : SlackDist Nat where
  d x y := x - y
  refl x := sub_eq_zero_of_le (Nat.le_refl x)
  tri x y z := CoreHelpers.sub_le_add_sub_nat x y z

/-- Static macro process on `Nat`: macro level stays invariant across block steps. -/
def staticNatProcess : Process Nat Unit :=
  ⟨fun q _ q' => q' = q⟩

/-- Every macro sublevel `q ≤ R` is a `Viability.Certificate` of `staticNatProcess`. -/
theorem staticNatProcess_certificate (R : Nat) :
    Viability.Certificate staticNatProcess (fun q => q ≤ R) (fun q => q ≤ R) :=
  ⟨fun _ h => h, fun _ _ _ hEq hq => hEq ▸ hq⟩

/-- **Bridge from Catalytic Block Viability to `MultiScaleViability.LaxSim` (`catalytic_block_to_laxSim`, `0` axioms):**
Constructs a `LaxSim` onto `staticNatProcess` over `SlackDist.rise` with `α = id`, `β = id`,
`ε = 0`, `η = B`. At `Δ = 0`, `lax_kernel_of_certificate` yields `Viability.Kernel`. -/
def catalytic_block_to_laxSim {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X U Y)
    {Allowed : X → U → Prop} (σ : Nat → Nat) (hStrict : Strict σ)
    (Epoch : Nat → X → Prop)
    (hEpochStep : ∀ t x u x', Epoch t x → (D.toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → Nat)
    (hs : ∀ x u x', (D.toProcess Allowed).step x u x' → s u ≤ D.outRate u (D.out x u))
    (hd : ∀ x u x', (D.toProcess Allowed).step x u x' → D.inRate u (D.out x u) ≤ d u)
    (B : Nat)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w x' →
      DissipativeOpen.natOrderedScale.sum w d ≤ DissipativeOpen.natOrderedScale.sum w s)
    (hBorrow : ∀ k x₀ w u, Epoch (σ k) x₀ → w.length < σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w u →
      DissipativeOpen.natOrderedScale.sum w d ≤ B + DissipativeOpen.natOrderedScale.sum w s) :
    LaxSim (D.toProcess Allowed) staticNatProcess D.storage σ SlackDist.rise where
  strict := hStrict
  Epoch := Epoch
  EpochQ := fun _ _ => True
  epoch_step := hEpochStep
  epoch_proj := fun _ _ _ => trivial
  α := id
  β := id
  α_mono := fun h => h
  β_mono := fun h => h
  β_ge_id := fun _ => Nat.le_refl _
  ε := 0
  η := B
  sim_block k x₀ q r w x' hEp _ hDist hLen hTr :=
    have hRet : D.storage x' ≤ D.storage x₀ :=
      catalytic_block_return D DissipativeOpen.natOrderedScale_interchange
        DissipativeOpen.natOrderedScale_rightCancellative s d
        (fun _ _ _ h => And.right h) hs hd hTr (hReturn k x₀ w x' hEp hLen hTr)
    have hLe : D.storage x₀ ≤ q + r :=
      Nat.le_trans (CoreHelpers.le_sub_add_nat (D.storage x₀) q)
        (Nat.add_comm (D.storage x₀ - q) q ▸ Nat.add_le_add_left hDist q)
    ⟨(), q, rfl, trivial, Naturals.sub_le_of_le_add
      (Nat.le_trans hRet (Nat.le_trans hLe (Nat.le_add_right (q + r) 0)))⟩
  excursion k x₀ q r w₁ u hEp _ hDist hLt hTr :=
    have hExc : D.storage u ≤ D.storage x₀ + B :=
      catalytic_block_excursion D DissipativeOpen.natOrderedScale_interchange
        DissipativeOpen.natOrderedScale_rightCancellative s d
        (fun _ _ _ h => And.right h) hs hd hTr (hBorrow k x₀ w₁ u hEp hLt hTr)
    have hLe : D.storage x₀ ≤ q + r :=
      Nat.le_trans (CoreHelpers.le_sub_add_nat (D.storage x₀) q)
        (Nat.add_comm (D.storage x₀ - q) q ▸ Nat.add_le_add_left hDist q)
    Naturals.sub_le_of_le_add
      (Nat.le_trans hExc
        (Nat.le_trans (Nat.add_le_add_right hLe B) (Nat.le_of_eq (Nat.add_assoc q r B))))

/-- Every `catalytic_block_to_laxSim` certifies `Viability.Kernel` via `lax_kernel_of_certificate`
at `Δ = 0`. -/
theorem catalytic_block_lax_kernel {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X U Y)
    {Allowed : X → U → Prop} (σ : Nat → Nat) (hStrict : Strict σ)
    (Epoch : Nat → X → Prop)
    (hEpochStep : ∀ t x u x', Epoch t x → (D.toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → Nat)
    (hs : ∀ x u x', (D.toProcess Allowed).step x u x' → s u ≤ D.outRate u (D.out x u))
    (hd : ∀ x u x', (D.toProcess Allowed).step x u x' → D.inRate u (D.out x u) ≤ d u)
    (R B : Nat)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w x' →
      DissipativeOpen.natOrderedScale.sum w d ≤ DissipativeOpen.natOrderedScale.sum w s)
    (hBorrow : ∀ k x₀ w u, Epoch (σ k) x₀ → w.length < σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w u →
      DissipativeOpen.natOrderedScale.sum w d ≤ B + DissipativeOpen.natOrderedScale.sum w s)
    {guard : X → Prop} (hSound : ∀ x, D.storage x ≤ R + B → guard x)
    {x₀ : X} (hEp₀ : Epoch (σ 0) x₀) (hSub₀ : D.storage x₀ ≤ R) :
    Viability.Kernel (D.toProcess Allowed) guard x₀ :=
  lax_kernel_of_certificate
    (catalytic_block_to_laxSim D σ hStrict Epoch hEpochStep s d hs hd B hReturn hBorrow)
    (staticNatProcess_certificate R) 0 (Nat.le_refl 0)
    (fun q u hq hDist => by
      have hLe : D.storage u ≤ q + (0 + B) :=
        Nat.le_trans (CoreHelpers.le_sub_add_nat (D.storage u) q)
          (Nat.add_comm (D.storage u - q) q ▸ Nat.add_le_add_left hDist q)
      have hBound : D.storage u ≤ R + B :=
        Nat.le_trans hLe (Nat.add_le_add hq (Nat.le_of_eq (Nat.zero_add B)))
      exact hSound u hBound)
    hEp₀ hSub₀

/-! ## 4. Witness B1: Stride-2 Catalytic Borrow-and-Return Buffer -/

/-- Phased buffer component with borrow/return step size `B`: `u = false` borrows `B`,
`u = true` returns `B`. -/
def catBuf (B : Nat) :
    DiscreteDissipative Nat DissipativeOpen.natOrderedScale (Nat × Bool) Bool Nat where
  step x u x' := match u with
    | false => x'.1 = x.1 + B ∧ x'.2 = true
    | true => x'.1 + B = x.1 ∧ x'.2 = false
  out x _ := x.1
  storage x := x.1
  inRate u _ := match u with | false => B | true => 0
  outRate u _ := match u with | false => 0 | true => B
  dissipative x u _ hStep := match u, hStep with
    | false, ⟨hLvl, _⟩ => Nat.le_of_eq (hLvl ▸ Nat.add_zero (x.1 + B))
    | true, ⟨hLvl, _⟩ => Nat.le_of_eq (hLvl.trans (Nat.add_zero x.1).symm)

/-- Phase-coupled admissibility for `catBuf B`: borrow (`false`) at phase `false`, return (`true`)
at phase `true`. -/
def catAllowed (x : Nat × Bool) (u : Bool) : Prop :=
  x.2 = u

/-- Stride-2 sampling schedule `σ₂ k = 2 * k`. -/
def strideTwo (k : Nat) : Nat := 2 * k

theorem strideTwo_strict : Strict strideTwo :=
  fun k => by
    unfold strideTwo
    rw [Nat.mul_succ, Nat.two_mul k]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 1)

theorem mod2_add2 (n : Nat) : (n + 2) % 2 = n % 2 :=
  CoreHelpers.mod_add_self 2 (Nat.succ_pos 1) n

theorem two_mul_mod2 : ∀ k : Nat, (2 * k) % 2 = 0
  | 0 => rfl
  | k + 1 => by
    have hEq : 2 * (k + 1) = 2 * k + 2 := Nat.mul_succ 2 k
    rw [hEq, mod2_add2, two_mul_mod2 k]

theorem mul2_add1_mod2 : ∀ m : Nat, (m * 2 + 1) % 2 = 1
  | 0 => rfl
  | m + 1 => by
    have hStep : (m + 1) * 2 + 1 = (m * 2 + 1) + 2 :=
      (congrArg (· + 1) (Nat.succ_mul m 2)).trans (Nat.add_right_comm (m * 2) 2 1)
    rw [hStep, mod2_add2, mul2_add1_mod2 m]

theorem mul2_mod2 : ∀ m : Nat, (m * 2) % 2 = 0
  | 0 => rfl
  | m + 1 => by rw [Nat.succ_mul m 2, mod2_add2, mul2_mod2 m]

theorem succ_mod2_eq_one {t : Nat} (h0 : t % 2 = 0) : (t + 1) % 2 = 1 := by
  have hDecomp := (CoreHelpers.div_mod_decomp (Nat.succ_pos 1) t).1
  have hq : t = (t / 2) * 2 := (h0 ▸ hDecomp).trans (Nat.add_zero _)
  have hNext : t + 1 = (t / 2) * 2 + 1 := congrArg (· + 1) hq
  exact hNext ▸ mul2_add1_mod2 (t / 2)

theorem succ_mod2_eq_zero {t : Nat} (h1 : t % 2 = 1) : (t + 1) % 2 = 0 := by
  have hDecomp := (CoreHelpers.div_mod_decomp (Nat.succ_pos 1) t).1
  have hq : t = (t / 2) * 2 + 1 := h1 ▸ hDecomp
  have hNext : t + 1 = (t / 2 + 1) * 2 :=
    calc t + 1
        = ((t / 2) * 2 + 1) + 1 := congrArg (· + 1) hq
      _ = (t / 2) * 2 + 2 := Nat.add_assoc _ 1 1
      _ = (t / 2 + 1) * 2 := (Nat.succ_mul (t / 2) 2).symm
  exact hNext ▸ mul2_mod2 (t / 2 + 1)

theorem strideTwo_gap (k : Nat) : strideTwo (k + 1) - strideTwo k = 2 := by
  unfold strideTwo
  rw [Nat.mul_succ, Naturals.add_sub_cancel_left]

theorem mod2_cases (t : Nat) : t % 2 = 0 ∨ t % 2 = 1 := by
  have hLt := (CoreHelpers.div_mod_decomp (Nat.succ_pos 1) t).2
  match hRem : t % 2, hLt with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | n + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

/-- Combined parity and `Nat.beq (· % 2) 0` reflection at `t` and `t + 1`. -/
theorem mod2_beq_pair (t : Nat) :
    (t % 2 = 0 ∧ Nat.beq (t % 2) 0 = true ∧ Nat.beq ((t + 1) % 2) 0 = false) ∨
      (t % 2 = 1 ∧ Nat.beq (t % 2) 0 = false ∧ Nat.beq ((t + 1) % 2) 0 = true) :=
  match mod2_cases t with
  | .inl hRem =>
    have h1 : (t + 1) % 2 = 1 := succ_mod2_eq_one hRem
    have hBeq0 : Nat.beq (t % 2) 0 = true := CoreHelpers.natBeq_true_iff.mpr hRem
    have hBeq1 : Nat.beq ((t + 1) % 2) 0 = false := by
      cases h : Nat.beq ((t + 1) % 2) 0 with
      | false => rfl
      | true =>
        exact absurd (h1.symm.trans (CoreHelpers.natBeq_true_iff.mp h)) (Naturals.succ_ne_zero 0)
    .inl ⟨hRem, hBeq0, hBeq1⟩
  | .inr hRem =>
    have h0 : (t + 1) % 2 = 0 := succ_mod2_eq_zero hRem
    have hBeq1 : Nat.beq (t % 2) 0 = false := by
      cases h : Nat.beq (t % 2) 0 with
      | false => rfl
      | true =>
        exact absurd (hRem.symm.trans (CoreHelpers.natBeq_true_iff.mp h)) (Naturals.succ_ne_zero 0)
    have hBeq0 : Nat.beq ((t + 1) % 2) 0 = true := CoreHelpers.natBeq_true_iff.mpr h0
    .inr ⟨hRem, hBeq1, hBeq0⟩

/-- Unpack any length-2 `Trace` into its two elementary steps. -/
theorem trace_eq_two {S : Type u} {A : Type v} {P : Process S A} {x₀ x' : S} {w : List A}
    (hLen : w.length = 2) (hTr : Trace P x₀ w x') :
    ∃ a₀ s₁ a₁, w = [a₀, a₁] ∧ P.step x₀ a₀ s₁ ∧ P.step s₁ a₁ x' := by
  cases hTr with
  | nil => exact absurd hLen (Naturals.succ_ne_zero 1).symm
  | cons h₀ rest₁ =>
    cases rest₁ with
    | nil => exact absurd (Nat.succ.inj hLen) (Naturals.succ_ne_zero 0).symm
    | cons h₁ rest₂ =>
      cases rest₂ with
      | nil => exact ⟨_, _, _, rfl, h₀, h₁⟩
      | cons _ _ => exact absurd (Nat.succ.inj (Nat.succ.inj hLen)) (Naturals.succ_ne_zero _)

/-- Unpack any `< 2`-length `Trace` into either empty or 1-step. -/
theorem trace_lt_two {S : Type u} {A : Type v} {P : Process S A} {x₀ x' : S} {w : List A}
    (hLt : w.length < 2) (hTr : Trace P x₀ w x') :
    (w = [] ∧ x' = x₀) ∨ (∃ a₀, w = [a₀] ∧ P.step x₀ a₀ x') := by
  cases hTr with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h₀ rest₁ =>
    cases rest₁ with
    | nil => exact .inr ⟨_, rfl, h₀⟩
    | cons _ _ =>
      exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLt)) (Nat.not_succ_le_zero _)

/-- Stride-2 phase epoch for `catBuf`: even steps at phase `false`, odd steps at phase `true`. -/
def catEpoch (t : Nat) (x : Nat × Bool) : Prop :=
  (t % 2 = 0 ∧ x.2 = false) ∨ (t % 2 = 1 ∧ x.2 = true)

theorem catEpoch_step (B : Nat) :
    ∀ t x u x', catEpoch t x → ((catBuf B).toProcess catAllowed).step x u x' → catEpoch (t + 1) x' :=
  fun _ _ u _ hEp ⟨hAll, hStep⟩ =>
    match hEp with
    | .inl ⟨h0, hF⟩ =>
      have hu : u = false := hAll.symm.trans hF
      match u, hu, hStep with
      | false, _, ⟨_, hT⟩ => .inr ⟨succ_mod2_eq_one h0, hT⟩
    | .inr ⟨h1, hT⟩ =>
      have hu : u = true := hAll.symm.trans hT
      match u, hu, hStep with
      | true, _, ⟨_, hF⟩ => .inl ⟨succ_mod2_eq_zero h1, hF⟩

theorem catBuf_block_return (B : Nat) :
    ∀ k x₀ w x', catEpoch (strideTwo k) x₀ → w.length = strideTwo (k + 1) - strideTwo k →
      Trace ((catBuf B).toProcess catAllowed) x₀ w x' →
      DissipativeOpen.natOrderedScale.sum w (fun u => (catBuf B).inRate u 0) ≤
        DissipativeOpen.natOrderedScale.sum w (fun u => (catBuf B).outRate u 0) :=
  fun k x₀ w x' hEp hLen hTr => by
    have hMod0 : strideTwo k % 2 = 0 := two_mul_mod2 k
    have hPh0 : x₀.2 = false := match hEp with
      | .inl ⟨_, hF⟩ => hF
      | .inr ⟨h1, _⟩ => absurd (hMod0.symm.trans h1) (Naturals.succ_ne_zero 0).symm
    have hTwo : strideTwo (k + 1) - strideTwo k = 2 := strideTwo_gap k
    obtain ⟨_, _, _, rfl, h₀, h₁⟩ := trace_eq_two (hLen.trans hTwo) hTr
    have hu₀ : _ = false := h₀.1.symm.trans hPh0
    have hu₁ : _ = true := h₁.1.symm.trans (by
      have hs0 := h₀.2
      rw [hu₀] at hs0
      exact hs0.2)
    rw [hu₀, hu₁]
    exact Nat.le_of_eq ((Nat.add_zero B).trans (Nat.zero_add (B + 0)).symm)

theorem catBuf_block_borrow (B : Nat) :
    ∀ k x₀ w u, catEpoch (strideTwo k) x₀ → w.length < strideTwo (k + 1) - strideTwo k →
      Trace ((catBuf B).toProcess catAllowed) x₀ w u →
      DissipativeOpen.natOrderedScale.sum w (fun a => (catBuf B).inRate a 0) ≤
        B + DissipativeOpen.natOrderedScale.sum w (fun a => (catBuf B).outRate a 0) :=
  fun k x₀ w u hEp hLt hTr => by
    have hMod0 : strideTwo k % 2 = 0 := two_mul_mod2 k
    have hPh0 : x₀.2 = false := match hEp with
      | .inl ⟨_, hF⟩ => hF
      | .inr ⟨h1, _⟩ => absurd (hMod0.symm.trans h1) (Naturals.succ_ne_zero 0).symm
    rcases trace_lt_two (strideTwo_gap k ▸ hLt) hTr with ⟨rfl, rfl⟩ | ⟨_, rfl, h₀⟩
    · exact Nat.zero_le (B + 0)
    · have hu₀ : _ = false := h₀.1.symm.trans hPh0
      rw [hu₀]
      exact Nat.le_of_eq (Nat.add_zero B).symm

/-- Live infinite oscillating run `R ↔ R + B` of `(catBuf B).toProcess catAllowed`. -/
def oscRun (R B : Nat) : Run ((catBuf B).toProcess catAllowed) where
  state t := cond (Nat.beq (t % 2) 0) (R, false) (R + B, true)
  act t := !(Nat.beq (t % 2) 0)
  step t :=
    match mod2_beq_pair t with
    | .inl ⟨_, hBeq0, hBeq1⟩ => by
      show catAllowed (cond (Nat.beq (t % 2) 0) (R, false) (R + B, true)) (!(Nat.beq (t % 2) 0)) ∧
        (catBuf B).step (cond (Nat.beq (t % 2) 0) (R, false) (R + B, true)) (!(Nat.beq (t % 2) 0))
          (cond (Nat.beq ((t + 1) % 2) 0) (R, false) (R + B, true))
      rw [hBeq0, hBeq1]
      exact ⟨rfl, rfl, rfl⟩
    | .inr ⟨_, hBeq1, hBeq0⟩ => by
      show catAllowed (cond (Nat.beq (t % 2) 0) (R, false) (R + B, true)) (!(Nat.beq (t % 2) 0)) ∧
        (catBuf B).step (cond (Nat.beq (t % 2) 0) (R, false) (R + B, true)) (!(Nat.beq (t % 2) 0))
          (cond (Nat.beq ((t + 1) % 2) 0) (R, false) (R + B, true))
      rw [hBeq1, hBeq0]
      exact ⟨rfl, rfl, rfl⟩

/-- Helper: storage-only time-free `Epoch` reaches `(R + k * B, false)` at `σ 0` for all `k`. -/
theorem catBuf_autonomous_epoch_ladder {R B : Nat} {σ : Nat → Nat}
    {ActQ : Type q} {R_macro : Process Nat ActQ}
    (sim : LaxSim ((catBuf B).toProcess catAllowed) R_macro (catBuf B).storage σ SlackDist.nat)
    (hTimeFree : ∀ t₁ t₂ x, sim.Epoch t₁ x → sim.Epoch t₂ x)
    (hStorageOnly : ∀ t x y, (catBuf B).storage x = (catBuf B).storage y →
      sim.Epoch t x → sim.Epoch t y)
    (hInit : sim.Epoch (σ 0) (R, false)) :
    ∀ k : Nat, sim.Epoch (σ 0) (R + k * B, false)
  | 0 => (congrArg (fun n => sim.Epoch (σ 0) (R + n, false)) (Nat.zero_mul B)).symm ▸ hInit
  | k + 1 =>
    have hk := catBuf_autonomous_epoch_ladder sim hTimeFree hStorageOnly hInit k
    have hStep : ((catBuf B).toProcess catAllowed).step
        (R + k * B, false) false (R + k * B + B, true) :=
      ⟨rfl, rfl, rfl⟩
    have hNext := hTimeFree (σ 0 + 1) (σ 0) _ (sim.epoch_step (σ 0) _ false _ hk hStep)
    have hEqStorage : R + k * B + B = R + (k + 1) * B :=
      (Nat.add_assoc R (k * B) B).trans (congrArg (R + ·) (Nat.succ_mul k B).symm)
    hEqStorage ▸ hStorageOnly (σ 0) (R + k * B + B, true) (R + k * B + B, false) rfl hNext

/-- Any legal 2-step trace of `catBuf B` from either phase (`false` or `true`) returns to the
exact starting storage (`x'.1 = x₀.1`). -/
theorem catBuf_two_step_exact_return (B : Nat) :
    ∀ (x₀ : Nat × Bool) (w : List Bool) (x' : Nat × Bool),
      w.length = 2 →
      Trace ((catBuf B).toProcess catAllowed) x₀ w x' →
      x'.1 = x₀.1 := by
  intro x₀ w x' hLen hTr
  obtain ⟨_, _, _, rfl, h₀, h₁⟩ := trace_eq_two hLen hTr
  cases hPh : x₀.2 with
  | false =>
    have hu₀ : _ = false := h₀.1.symm.trans hPh
    have hs₀ := h₀.2
    rw [hu₀] at hs₀
    have hu₁ : _ = true := h₁.1.symm.trans hs₀.2
    have hs₁ := h₁.2
    rw [hu₁] at hs₁
    exact add_right_cancel B (hs₁.1.trans hs₀.1)
  | true =>
    have hu₀ : _ = true := h₀.1.symm.trans hPh
    have hs₀ := h₀.2
    rw [hu₀] at hs₀
    have hu₁ : _ = false := h₁.1.symm.trans hs₀.2
    have hs₁ := h₁.2
    rw [hu₁] at hs₁
    exact hs₁.1.trans hs₀.1

/-- Any legal prefix of length `< 2` of `catBuf B` from either phase (`false` or `true`) stays
within symmetric distance `B` of starting storage (`distNat u.1 x₀.1 ≤ B`). -/
theorem catBuf_two_step_excursion (B : Nat) :
    ∀ (x₀ : Nat × Bool) (w : List Bool) (u : Nat × Bool),
      w.length < 2 →
      Trace ((catBuf B).toProcess catAllowed) x₀ w u →
      distNat u.1 x₀.1 ≤ B := by
  intro x₀ w u hLt hTr
  rcases trace_lt_two hLt hTr with ⟨rfl, rfl⟩ | ⟨_, rfl, h₀⟩
  · rw [distNat_self]
    exact Nat.zero_le B
  · cases hPh : x₀.2 with
    | false =>
      have hu₀ : _ = false := h₀.1.symm.trans hPh
      have hs₀ := h₀.2
      rw [hu₀] at hs₀
      rw [hs₀.1]
      unfold distNat
      rw [sub_eq_zero_of_le (Nat.le_add_right x₀.1 B), Nat.add_zero,
        Naturals.add_sub_cancel_left x₀.1 B]
      exact Nat.le_refl B
    | true =>
      have hu₀ : _ = true := h₀.1.symm.trans hPh
      have hs₀ := h₀.2
      rw [hu₀] at hs₀
      have hLe : _ ≤ x₀.1 := Nat.le_trans (Nat.le_add_right _ B) (Nat.le_of_eq hs₀.1)
      unfold distNat
      rw [sub_eq_zero_of_le hLe, Nat.zero_add, ← hs₀.1, Naturals.add_sub_cancel_left]
      exact Nat.le_refl B

/-- Pure-stride `LaxSim` for `catBuf B` using the **exact same** symmetric `SlackDist.nat`,
**exact same** time-free `Epoch := fun _ _ => True`, and **exact same** `staticNatProcess` as
the unit-stride impossibility clause (4), isolating stride `1` vs. stride `2` alone. -/
def catBuf_stride_two_symmetric_laxSim (B : Nat) :
    LaxSim ((catBuf B).toProcess catAllowed) staticNatProcess
      (catBuf B).storage strideTwo SlackDist.nat where
  strict := strideTwo_strict
  Epoch := fun _ _ => True
  EpochQ := fun _ _ => True
  epoch_step := fun _ _ _ _ _ _ => trivial
  epoch_proj := fun _ _ _ => trivial
  α := id
  β := id
  α_mono := fun h => h
  β_mono := fun h => h
  β_ge_id := fun _ => Nat.le_refl _
  ε := 0
  η := B
  sim_block k x₀ q r w x' _ _ hDist hLen hTr :=
    have hRet : x'.1 = x₀.1 := catBuf_two_step_exact_return B x₀ w x' (hLen.trans (strideTwo_gap k)) hTr
    ⟨(), q, rfl, trivial, by
      show distNat x'.1 q ≤ r + 0
      rw [hRet, Nat.add_zero]
      exact hDist⟩
  excursion k x₀ q r w₁ u _ _ hDist hLt hTr :=
    have hExc : distNat u.1 x₀.1 ≤ B :=
      catBuf_two_step_excursion B x₀ w₁ u ((strideTwo_gap k) ▸ hLt) hTr
    Nat.le_trans (distNat_tri u.1 x₀.1 q)
      (Nat.le_trans (Nat.add_le_add hExc hDist) (Nat.le_of_eq (Nat.add_comm B r)))

/-- Pure-stride `Viability.Kernel` certificate via `lax_kernel_of_certificate` at `Δ = 0` on
`catBuf_stride_two_symmetric_laxSim B` (holds for any initial state with storage `≤ R`,
including both `(R, false)` and `(R, true)`). -/
theorem catBuf_stride_two_symmetric_kernel (R B : Nat) {x₀ : Nat × Bool}
    (hSub₀ : (catBuf B).storage x₀ ≤ R) :
    Viability.Kernel ((catBuf B).toProcess catAllowed) (fun x => (catBuf B).storage x ≤ R + B) x₀ :=
  lax_kernel_of_certificate
    (catBuf_stride_two_symmetric_laxSim B)
    (staticNatProcess_certificate R) 0 (Nat.le_refl 0)
    (fun q u hq hDist => by
      have hDist' : distNat u.1 q ≤ B :=
        Nat.le_trans hDist (Nat.le_of_eq (Nat.zero_add B))
      have hDiff : u.1 - q ≤ B := Nat.le_trans (Nat.le_add_right _ _) hDist'
      have hLe : u.1 ≤ q + B :=
        Nat.le_trans (CoreHelpers.le_sub_add_nat u.1 q)
          (Nat.add_comm (u.1 - q) q ▸ Nat.add_le_add_left hDiff q)
      exact Nat.le_trans hLe (Nat.add_le_add_right hq B))
    trivial hSub₀

/-- **Witness B1 — Stride-2 Catalytic Borrow-and-Return Strict Separation (`catalytic_stride_two_strict_separation`, `0` axioms):**
For all `R, B : Nat` with `0 < B`, taking `guard x := (catBuf B).storage x ≤ R + B`:
1. 1-step neutrality fails at `(R, false)` with allowed action `false`.
2. NO storage sublevel `(catBuf B).sublevel R'` is `Modal.Closed`.
3. NO storage-only 1-step invariant `fun x => I ((catBuf B).storage x)` certifies `guard` from `(R, false)`.
4. NO autonomous (time-free storage-only `Epoch`) unit-stride `LaxSim` onto a non-increasing
   `Nat` macro absorbs at any `Δ`.
5. `catalytic_block_gfp_viability` certifies eternal `Modal.Gfp`,
   `catBuf_stride_two_symmetric_kernel` (using `catBuf_stride_two_symmetric_laxSim` over the
   exact same `SlackDist.nat`, time-free `Epoch := fun _ _ => True`, and `staticNatProcess` as
   Clause 4) absorbs at `Δ = 0` and certifies `Viability.Kernel` from both `(R, false)` and
   `(R, true)`, and `oscRun R B` witnesses a live infinite run oscillating `R ↔ R + B`. -/
theorem catalytic_stride_two_strict_separation (R B : Nat) (hB : 0 < B) :
    let D := catBuf B
    let guard : (Nat × Bool) → Prop := fun x => D.storage x ≤ R + B
    -- (1) 1-step neutrality fails
    (∃ x u, catAllowed x u ∧ D.outRate u (D.out x u) < D.inRate u (D.out x u)) ∧
    -- (2) NO storage sublevel is closed
    (∀ R', ¬ Closed (D.allowedStepRel catAllowed) (D.sublevel R')) ∧
    -- (3) NO storage-only 1-step invariant certifies `guard` from `(R, false)`
    (∀ I : Nat → Prop, I (D.storage (R, false)) →
      Closed (D.allowedStepRel catAllowed) (fun x => I (D.storage x)) →
      ¬ ∀ x, I (D.storage x) → guard x) ∧
    -- (4) NO autonomous (time-free storage-only `Epoch`) unit-stride `LaxSim` onto a non-increasing `Nat` macro absorbs
    (∀ {ActQ : Type} {R_macro : Process Nat ActQ} {σ : Nat → Nat}
      (sim : LaxSim (D.toProcess catAllowed) R_macro D.storage σ SlackDist.nat),
      (∀ k, σ (k + 1) = σ k + 1) →
      (∀ q b q', R_macro.step q b q' → q' ≤ q) →
      (∀ t₁ t₂ x, sim.Epoch t₁ x → sim.Epoch t₂ x) →
      (∀ t x y, D.storage x = D.storage y → sim.Epoch t x → sim.Epoch t y) →
      sim.Epoch (σ 0) (R, false) →
      ∀ Δ : Nat, ¬ (sim.α Δ + sim.ε ≤ Δ)) ∧
    -- (5) Eternal `Gfp` + pure-stride `SlackDist.nat` `Viability.Kernel` (both phases) + live infinite run
    (Gfp (guardBoxOp (D.allowedStepRel catAllowed) guard) (R, false) ∧
      ((catBuf_stride_two_symmetric_laxSim B).α 0 +
        (catBuf_stride_two_symmetric_laxSim B).ε ≤ 0) ∧
      Viability.Kernel (D.toProcess catAllowed) guard (R, false) ∧
      Viability.Kernel (D.toProcess catAllowed) guard (R, true) ∧
      (∀ k, (oscRun R B).state (2 * k) = (R, false) ∧
            (oscRun R B).state (2 * k + 1) = (R + B, true))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1)
    exact ⟨(R, false), false, rfl, hB⟩
  · -- (2)
    intro R' hClosed
    have hStep : ((catBuf B).toProcess catAllowed).step (R', false) false (R' + B, true) :=
      ⟨rfl, rfl, rfl⟩
    have hSub : (catBuf B).sublevel R' (R' + B, true) :=
      hClosed (R', false) (Nat.le_refl R') (R' + B, true) ⟨false, hStep⟩
    exact Nat.not_lt_of_le hSub ((Nat.add_zero R') ▸ Nat.add_lt_add_left hB R')
  · -- (3)
    intro I hIR hClosed hWithin
    have hStep1 : ((catBuf B).toProcess catAllowed).step (R, false) false (R + B, true) :=
      ⟨rfl, rfl, rfl⟩
    have hIRB : I (R + B) := hClosed (R, false) hIR (R + B, true) ⟨false, hStep1⟩
    have hStep2 : ((catBuf B).toProcess catAllowed).step (R + B, false) false (R + B + B, true) :=
      ⟨rfl, rfl, rfl⟩
    have hIR2B : I (R + B + B) := hClosed (R + B, false) hIRB (R + B + B, true) ⟨false, hStep2⟩
    have hLe : R + B + B ≤ R + B := hWithin (R + B + B, true) hIR2B
    exact Nat.not_lt_of_le hLe ((Nat.add_zero (R + B)) ▸ Nat.add_lt_add_left hB (R + B))
  · -- (4)
    intro ActQ R_macro σ sim hUnit hNonInc hTimeFree hStorageOnly hInit Δ hAbsorb
    have hDecomp := CoreHelpers.div_mod_decomp hB Δ
    let k := Δ / B
    have hKbLe : k * B ≤ Δ :=
      Nat.le_trans (Nat.le_add_right (k * B) (Δ % B)) (Nat.le_of_eq hDecomp.1.symm)
    have hLtSucc : Δ < (k + 1) * B := by
      have hEq1 : Δ < k * B + B := hDecomp.1 ▸ Nat.add_lt_add_left hDecomp.2 (k * B)
      exact (Nat.succ_mul k B).symm ▸ hEq1
    have hEpK : sim.Epoch (σ 0) (R + k * B, false) :=
      catBuf_autonomous_epoch_ladder sim hTimeFree hStorageOnly hInit k
    have hEpQ : sim.EpochQ 0 R := sim.epoch_proj 0 (R, false) hInit
    have hDist : SlackDist.nat.d ((catBuf B).storage (R + k * B, false)) R ≤ Δ := by
      show distNat (R + k * B) R ≤ Δ
      unfold distNat
      rw [sub_eq_zero_of_le (Nat.le_add_right R (k * B)), Nat.add_zero,
        Naturals.add_sub_cancel_left R (k * B)]
      exact hKbLe
    have hLen1 : ([false] : List Bool).length = σ (0 + 1) - σ 0 := by
      rw [Nat.zero_add, hUnit 0, Naturals.add_sub_cancel_left]
      rfl
    have hTr1 : Trace ((catBuf B).toProcess catAllowed) (R + k * B, false) [false]
        (R + k * B + B, true) :=
      .cons ⟨rfl, rfl, rfl⟩ (.nil _)
    obtain ⟨b, q', hStepQ, _, hNextDist⟩ :=
      sim.sim_block 0 (R + k * B, false) R Δ [false] (R + k * B + B, true)
        hEpK hEpQ hDist hLen1 hTr1
    have hQLe : q' ≤ R := hNonInc R b q' hStepQ
    have hLower : (k + 1) * B ≤ distNat (R + k * B + B) q' := by
      have hQLeBig : q' ≤ R + k * B + B :=
        Nat.le_trans hQLe (Nat.le_trans (Nat.le_add_right R (k * B)) (Nat.le_add_right _ B))
      have hDiff : (k + 1) * B ≤ (R + k * B + B) - q' := by
        have hEqSum : R + (k + 1) * B = R + k * B + B :=
          (congrArg (R + ·) (Nat.succ_mul k B)).trans (Nat.add_assoc R (k * B) B).symm
        have hAdd : q' + (k + 1) * B ≤ R + k * B + B :=
          hEqSum ▸ Nat.add_le_add_right hQLe ((k + 1) * B)
        exact Naturals.le_sub_of_add_le hAdd
      unfold distNat
      rw [sub_eq_zero_of_le hQLeBig, Nat.add_zero]
      exact hDiff
    have hContr : (k + 1) * B ≤ Δ :=
      Nat.le_trans hLower (Nat.le_trans hNextDist hAbsorb)
    exact Nat.not_lt_of_le hContr hLtSucc
  · -- (5)
    have hEp₀ : catEpoch (strideTwo 0) (R, false) := .inl ⟨rfl, rfl⟩
    have hViab := catalytic_block_gfp_viability (catBuf B)
      DissipativeOpen.natOrderedScale_interchange
      DissipativeOpen.natOrderedScale_rightCancellative
      strideTwo_strict (catEpoch_step B)
      (fun u => (catBuf B).outRate u 0) (fun u => (catBuf B).inRate u 0)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      R B (catBuf_block_return B) (catBuf_block_borrow B)
      (guard := fun x => (catBuf B).storage x ≤ R + B)
      (fun _ hx => hx) hEp₀ (Nat.le_refl R)
    have hKernF := catBuf_stride_two_symmetric_kernel R B (x₀ := (R, false)) (Nat.le_refl R)
    have hKernT := catBuf_stride_two_symmetric_kernel R B (x₀ := (R, true)) (Nat.le_refl R)
    refine ⟨hViab.2.1, Nat.le_refl 0, hKernF, hKernT, fun k => ⟨?_, ?_⟩⟩
    · show cond (Nat.beq ((2 * k) % 2) 0) (R, false) (R + B, true) = (R, false)
      rw [CoreHelpers.natBeq_true_iff.mpr (two_mul_mod2 k)]
      rfl
    · show cond (Nat.beq ((2 * k + 1) % 2) 0) (R, false) (R + B, true) = (R + B, true)
      have h1 : (2 * k + 1) % 2 = 1 := succ_mod2_eq_one (two_mul_mod2 k)
      have hBeq : Nat.beq ((2 * k + 1) % 2) 0 = false := by
        cases h : Nat.beq ((2 * k + 1) % 2) 0 with
        | false => rfl
        | true => exact absurd (h1.symm.trans (CoreHelpers.natBeq_true_iff.mp h)) (Naturals.succ_ne_zero 0)
      rw [hBeq]
      rfl

/-! ## 5. Witness B2: Stride-3 2-Node Catalytic Handoff Network -/

/-- Three-phase cyclic clock for the 2-node handoff network. -/
inductive Phase3
  | p0
  | p1
  | p2

/-- Two-node stride-3 catalytic handoff network over `Bool` (`false` = borrower, `true` = carrier):
at `p0`, node `false` borrows `B`; at `p1`, node `false` hands `B` off to node `true`;
at `p2`, node `true` returns `B`. -/
def handoffNet (B : Nat) :
    Network Nat DissipativeOpen.natOrderedScale Bool (Nat × Nat × Phase3) Phase3 where
  nodes := [false, true]
  step x u x' := match u with
    | .p0 => x'.1 = x.1 + B ∧ x'.2.1 = x.2.1 ∧ x'.2.2 = .p1
    | .p1 => x'.1 + B = x.1 ∧ x'.2.1 = x.2.1 + B ∧ x'.2.2 = .p2
    | .p2 => x'.1 = x.1 ∧ x'.2.1 + B = x.2.1 ∧ x'.2.2 = .p0
  storage j x := match j with
    | false => x.1
    | true => x.2.1
  inRate j _ u := match j, u with
    | false, .p0 => B
    | false, .p1 => 0
    | false, .p2 => 0
    | true, .p0 => 0
    | true, .p1 => B
    | true, .p2 => 0
  outRate j _ u := match j, u with
    | false, .p0 => 0
    | false, .p1 => B
    | false, .p2 => 0
    | true, .p0 => 0
    | true, .p1 => 0
    | true, .p2 => B
  dissipative j _ x u _ hStep := match j, u, hStep with
    | false, .p0, ⟨h1, _, _⟩ => Nat.le_of_eq (h1 ▸ Nat.add_zero (x.1 + B))
    | false, .p1, ⟨h1, _, _⟩ => Nat.le_of_eq (h1.trans (Nat.add_zero x.1).symm)
    | false, .p2, ⟨h1, _, _⟩ => Nat.le_of_eq (congrArg (· + 0) h1)
    | true, .p0, ⟨_, h2, _⟩ => Nat.le_of_eq (congrArg (· + 0) h2)
    | true, .p1, ⟨_, h2, _⟩ => Nat.le_of_eq (h2 ▸ Nat.add_zero (x.2.1 + B))
    | true, .p2, ⟨_, h2, _⟩ => Nat.le_of_eq (h2.trans (Nat.add_zero x.2.1).symm)

def handoffAllowed (x : Nat × Nat × Phase3) (u : Phase3) : Prop :=
  x.2.2 = u

def strideThree (k : Nat) : Nat := 3 * k

theorem strideThree_strict : Strict strideThree :=
  fun k => by
    unfold strideThree
    rw [Nat.mul_succ]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (3 * k)) (Nat.le_add_right (3 * k + 1) 2)

theorem mod3_add3 (n : Nat) : (n + 3) % 3 = n % 3 :=
  CoreHelpers.mod_add_self 3 (Nat.succ_pos 2) n

theorem three_mul_mod3 : ∀ k : Nat, (3 * k) % 3 = 0
  | 0 => rfl
  | k + 1 => by
    have hEq : 3 * (k + 1) = 3 * k + 3 := Nat.mul_succ 3 k
    rw [hEq, mod3_add3, three_mul_mod3 k]

theorem mul3_add1_mod3 : ∀ m : Nat, (m * 3 + 1) % 3 = 1
  | 0 => rfl
  | m + 1 => by
    have hStep : (m + 1) * 3 + 1 = (m * 3 + 1) + 3 :=
      (congrArg (· + 1) (Nat.succ_mul m 3)).trans (Nat.add_right_comm (m * 3) 3 1)
    rw [hStep, mod3_add3, mul3_add1_mod3 m]

theorem mul3_add2_mod3 : ∀ m : Nat, (m * 3 + 2) % 3 = 2
  | 0 => rfl
  | m + 1 => by
    have hStep : (m + 1) * 3 + 2 = (m * 3 + 2) + 3 :=
      (congrArg (· + 2) (Nat.succ_mul m 3)).trans (Nat.add_right_comm (m * 3) 3 2)
    rw [hStep, mod3_add3, mul3_add2_mod3 m]

theorem mul3_mod3 : ∀ m : Nat, (m * 3) % 3 = 0
  | 0 => rfl
  | m + 1 => by rw [Nat.succ_mul m 3, mod3_add3, mul3_mod3 m]

theorem succ_mod3_of_zero {t : Nat} (h0 : t % 3 = 0) : (t + 1) % 3 = 1 := by
  have hDecomp := (CoreHelpers.div_mod_decomp (Nat.succ_pos 2) t).1
  have hNext : t + 1 = (t / 3) * 3 + 1 := congrArg (· + 1) ((h0 ▸ hDecomp).trans (Nat.add_zero _))
  exact hNext ▸ mul3_add1_mod3 (t / 3)

theorem succ_mod3_of_one {t : Nat} (h1 : t % 3 = 1) : (t + 1) % 3 = 2 := by
  have hDecomp := (CoreHelpers.div_mod_decomp (Nat.succ_pos 2) t).1
  have hNext : t + 1 = (t / 3) * 3 + 2 := (congrArg (· + 1) (h1 ▸ hDecomp)).trans (Nat.add_assoc _ 1 1)
  exact hNext ▸ mul3_add2_mod3 (t / 3)

theorem succ_mod3_of_two {t : Nat} (h2 : t % 3 = 2) : (t + 1) % 3 = 0 := by
  have hDecomp := (CoreHelpers.div_mod_decomp (Nat.succ_pos 2) t).1
  have hq : t = (t / 3) * 3 + 2 := h2 ▸ hDecomp
  have hNext : t + 1 = (t / 3 + 1) * 3 :=
    calc t + 1
        = ((t / 3) * 3 + 2) + 1 := congrArg (· + 1) hq
      _ = (t / 3) * 3 + 3 := Nat.add_assoc _ 2 1
      _ = (t / 3 + 1) * 3 := (Nat.succ_mul (t / 3) 3).symm
  exact hNext ▸ mul3_mod3 (t / 3 + 1)

def handoffEpoch (t : Nat) (x : Nat × Nat × Phase3) : Prop :=
  (t % 3 = 0 ∧ x.2.2 = .p0) ∨ (t % 3 = 1 ∧ x.2.2 = .p1) ∨ (t % 3 = 2 ∧ x.2.2 = .p2)

theorem handoffEpoch_step (B : Nat) :
    ∀ t x u x', handoffEpoch t x →
      (((handoffNet B).pooled DissipativeOpen.natOrderedScale_interchange).toProcess handoffAllowed).step x u x' →
      handoffEpoch (t + 1) x' :=
  fun _ _ u _ hEp ⟨hAll, hStep⟩ =>
    match hEp with
    | .inl ⟨h0, hp0⟩ =>
      have hu : u = .p0 := hAll.symm.trans hp0
      match u, hu, hStep with
      | .p0, _, ⟨_, _, hp1⟩ => .inr (.inl ⟨succ_mod3_of_zero h0, hp1⟩)
    | .inr (.inl ⟨h1, hp1⟩) =>
      have hu : u = .p1 := hAll.symm.trans hp1
      match u, hu, hStep with
      | .p1, _, ⟨_, _, hp2⟩ => .inr (.inr ⟨succ_mod3_of_one h1, hp2⟩)
    | .inr (.inr ⟨h2, hp2⟩) =>
      have hu : u = .p2 := hAll.symm.trans hp2
      match u, hu, hStep with
      | .p2, _, ⟨_, _, hp0⟩ => .inl ⟨succ_mod3_of_two h2, hp0⟩

def handoffPoolDraw (B : Nat) : Phase3 → Nat
  | .p0 => B
  | .p1 => B
  | .p2 => 0

def handoffPoolSupply (B : Nat) : Phase3 → Nat
  | .p0 => 0
  | .p1 => B
  | .p2 => B

theorem handoff_pool_draw_eq (B : Nat) (x : Nat × Nat × Phase3) (u : Phase3) :
    ((handoffNet B).pooled DissipativeOpen.natOrderedScale_interchange).inRate u x = handoffPoolDraw B u :=
  match u with
  | .p0 => Nat.add_zero _
  | .p1 => Nat.zero_add _
  | .p2 => rfl

theorem handoff_pool_supply_eq (B : Nat) (x : Nat × Nat × Phase3) (u : Phase3) :
    ((handoffNet B).pooled DissipativeOpen.natOrderedScale_interchange).outRate u x = handoffPoolSupply B u :=
  match u with
  | .p0 => rfl
  | .p1 => Nat.add_zero _
  | .p2 => Nat.zero_add _

theorem handoff_block_return (B : Nat) :
    ∀ k x₀ w x', handoffEpoch (strideThree k) x₀ → w.length = strideThree (k + 1) - strideThree k →
      Trace (((handoffNet B).pooled DissipativeOpen.natOrderedScale_interchange).toProcess handoffAllowed) x₀ w x' →
      DissipativeOpen.natOrderedScale.sum w (handoffPoolDraw B) ≤
        DissipativeOpen.natOrderedScale.sum w (handoffPoolSupply B) :=
  fun k x₀ w x' hEp hLen hTr => by
    have hMod0 : strideThree k % 3 = 0 := three_mul_mod3 k
    have hp0 : x₀.2.2 = .p0 := match hEp with
      | .inl ⟨_, h⟩ => h
      | .inr (.inl ⟨h1, _⟩) => absurd (hMod0.symm.trans h1) (Naturals.succ_ne_zero 0).symm
      | .inr (.inr ⟨h2, _⟩) => absurd (hMod0.symm.trans h2) (Naturals.succ_ne_zero 1).symm
    have hThree : strideThree (k + 1) - strideThree k = 3 := by
      unfold strideThree
      rw [Nat.mul_succ, Naturals.add_sub_cancel_left]
    have hW3 : w.length = 3 := hLen.trans hThree
    cases hTr with
    | nil => exact absurd hW3 (Naturals.succ_ne_zero 2).symm
    | cons h₀ rest₁ =>
      cases rest₁ with
      | nil => exact absurd (Nat.succ.inj hW3) (Naturals.succ_ne_zero 1).symm
      | cons h₁ rest₂ =>
        cases rest₂ with
        | nil => exact absurd (Nat.succ.inj (Nat.succ.inj hW3)) (Naturals.succ_ne_zero 0).symm
        | cons h₂ rest₃ =>
          cases rest₃ with
          | nil =>
            have hu₀ : _ = Phase3.p0 := h₀.1.symm.trans hp0
            have hu₁ : _ = Phase3.p1 := h₁.1.symm.trans (by
              have hs0 := h₀.2
              rw [hu₀] at hs0
              exact hs0.2.2)
            have hu₂ : _ = Phase3.p2 := h₂.1.symm.trans (by
              have hs1 := h₁.2
              rw [hu₁] at hs1
              exact hs1.2.2)
            rw [hu₀, hu₁, hu₂]
            exact Nat.le_of_eq (Nat.zero_add (B + B)).symm
          | cons _ _ =>
            exact absurd (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hW3))) (Naturals.succ_ne_zero _)

theorem handoff_block_borrow (B : Nat) :
    ∀ k x₀ w u, handoffEpoch (strideThree k) x₀ → w.length < strideThree (k + 1) - strideThree k →
      Trace (((handoffNet B).pooled DissipativeOpen.natOrderedScale_interchange).toProcess handoffAllowed) x₀ w u →
      DissipativeOpen.natOrderedScale.sum w (handoffPoolDraw B) ≤
        B + DissipativeOpen.natOrderedScale.sum w (handoffPoolSupply B) :=
  fun k x₀ w u hEp hLt hTr => by
    have hMod0 : strideThree k % 3 = 0 := three_mul_mod3 k
    have hp0 : x₀.2.2 = .p0 := match hEp with
      | .inl ⟨_, h⟩ => h
      | .inr (.inl ⟨h1, _⟩) => absurd (hMod0.symm.trans h1) (Naturals.succ_ne_zero 0).symm
      | .inr (.inr ⟨h2, _⟩) => absurd (hMod0.symm.trans h2) (Naturals.succ_ne_zero 1).symm
    have hThree : strideThree (k + 1) - strideThree k = 3 := by
      unfold strideThree
      rw [Nat.mul_succ, Naturals.add_sub_cancel_left]
    have hWLt : w.length < 3 := hThree ▸ hLt
    cases hTr with
    | nil => exact Nat.zero_le (B + 0)
    | cons h₀ rest₁ =>
      cases rest₁ with
      | nil =>
        have hu₀ : _ = Phase3.p0 := h₀.1.symm.trans hp0
        rw [hu₀]
        exact Nat.le_of_eq (Nat.add_zero B).symm
      | cons h₁ rest₂ =>
        cases rest₂ with
        | nil =>
          have hu₀ : _ = Phase3.p0 := h₀.1.symm.trans hp0
          have hu₁ : _ = Phase3.p1 := h₁.1.symm.trans (by
            have hs0 := h₀.2
            rw [hu₀] at hs0
            exact hs0.2.2)
          rw [hu₀, hu₁]
          exact Nat.le_of_eq (by
            show B + (B + 0) = B + (0 + (B + 0))
            rw [Nat.add_zero, Nat.zero_add])
        | cons _ _ =>
          exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hWLt)))
            (Nat.not_succ_le_zero _)

/-- **Witness B2 — Stride-3 2-Node Catalytic Handoff Strict Separation (`catalytic_handoff_network_strict_separation`, `0` axioms):**
For all `R, B : Nat` with `0 < B`, taking `N := handoffNet B`, `D := N.pooled natOrderedScale_interchange`,
and `guard x := D.storage x ≤ R + B`:
1. Pooled 1-step neutrality fails at phase `0` (`(R, 0, .p0)` with allowed action `.p0`).
2. NO pooled storage sublevel `D.sublevel R'` is `Modal.Closed`.
3. `network_catalytic_block_gfp_viability` certifies eternal `Modal.Gfp` (and all-traces guard
   preservation) for every `(x₀, x₁, .p0)` with `x₀ + x₁ ≤ R`. -/
theorem catalytic_handoff_network_strict_separation (R B : Nat) (hB : 0 < B) :
    let N := handoffNet B
    let D := N.pooled DissipativeOpen.natOrderedScale_interchange
    let guard : (Nat × Nat × Phase3) → Prop := fun x => D.storage x ≤ R + B
    -- (1) Pooled 1-step neutrality fails at phase 0
    (∃ x u, handoffAllowed x u ∧ D.outRate u (D.out x u) < D.inRate u (D.out x u)) ∧
    -- (2) NO pooled storage sublevel is closed
    (∀ R', ¬ Closed (D.allowedStepRel handoffAllowed) (D.sublevel R')) ∧
    -- (3) `network_catalytic_block_gfp_viability` certifies eternal `Gfp`
    (∀ x₀ x₁, x₀ + x₁ ≤ R →
      Gfp (guardBoxOp (D.allowedStepRel handoffAllowed) guard) (x₀, x₁, .p0) ∧
      (∀ x', (∃ us, Trace (D.toProcess handoffAllowed) (x₀, x₁, .p0) us x') → guard x')) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1)
    refine ⟨(R, 0, .p0), .p0, rfl, ?_⟩
    rw [handoff_pool_supply_eq, handoff_pool_draw_eq]
    exact hB
  · -- (2)
    intro R' hClosed
    have hStep : (((handoffNet B).pooled DissipativeOpen.natOrderedScale_interchange).toProcess handoffAllowed).step
        (R', 0, .p0) .p0 (R' + B, 0, .p1) :=
      ⟨rfl, rfl, rfl, rfl⟩
    have hStartSub : ((handoffNet B).pooled DissipativeOpen.natOrderedScale_interchange).sublevel R' (R', 0, .p0) :=
      Nat.le_refl R'
    have hEndSub := hClosed (R', 0, .p0) hStartSub (R' + B, 0, .p1) ⟨.p0, hStep⟩
    exact Nat.not_lt_of_le hEndSub ((Nat.add_zero R') ▸ Nat.add_lt_add_left hB R')
  · -- (3)
    intro x₀ x₁ hx
    have hEp₀ : handoffEpoch (strideThree 0) (x₀, x₁, .p0) := .inl ⟨rfl, rfl⟩
    have hSub₀ : ((handoffNet B).pooled DissipativeOpen.natOrderedScale_interchange).sublevel R (x₀, x₁, .p0) := by
      show x₀ + (x₁ + 0) ≤ R
      rw [Nat.add_zero]
      exact hx
    have hViab := network_catalytic_block_gfp_viability (handoffNet B)
      DissipativeOpen.natOrderedScale_interchange
      DissipativeOpen.natOrderedScale_rightCancellative
      strideThree_strict (handoffEpoch_step B)
      (handoffPoolSupply B) (handoffPoolDraw B)
      (fun x u _ _ => Nat.le_of_eq (handoff_pool_supply_eq B x u).symm)
      (fun x u _ _ => Nat.le_of_eq (handoff_pool_draw_eq B x u))
      R B (handoff_block_return B) (handoff_block_borrow B)
      (guard := fun x => ((handoffNet B).pooled DissipativeOpen.natOrderedScale_interchange).storage x ≤ R + B)
      (fun _ hx => hx) hEp₀ hSub₀
    exact ⟨hViab.2.1, hViab.2.2⟩

end Becoming.CatalyticBlockViability
