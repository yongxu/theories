import Becoming.Laws
import Becoming.Viability
import Becoming.Sampling
import Becoming.CoreHelpers
import Becoming.LegacyPrelude

/-!
# Multi-scale viability: lax `(π, σ)` simulations and vertical composition

Given a projection `p : S → Q` and a section with `p (sectionMap q) = q` for every `q`,
`ProjectedLaws.reduced_law_exists_iff` equates existence of a commuting reduced law with fibre
consistency. In `WitnessTwoScale`, states with equal readings have different projected successors
under the same action. The composed lax simulation certifies the fine viability kernel at `(40, 0)`.

This module supplies:
* `SlackDist` and `LaxSim`: lax `(π, σ)`-viability simulation with boundary slack `(α, ε)` and
  inter-sample excursion slack `(β, η)`, tracked against epochs `Epoch` and `EpochQ`.
* `lax_kernel_of_certificate`, `lax_kernel_of_kernel`, and `lax_keptFor_linear`: infinite-horizon
  and finite-horizon viability transfer for arbitrary `Becoming.Strict σ` (including `σ 0 > 0`),
  the infinite-horizon ones through the block set below (`Becoming.Viability.epochTrace`), the
  finite-horizon one from `Becoming.Viability.blockTraceBound`.
* `PathLaxSim`, `LaxSim.toPath` and `path_lax_kernel_of_certificate`: the excursion inside a
  block measured against a macro path `mid q i` instead of the block-start macro state `q`,
  with the start's macro epoch a premise in place of `epoch_proj`, and a margin asked only at
  offsets inside a block. `lax_kernel_of_certificate` is the case of the constant path
  (`LaxSim.toPath`).
* `PathLaxSim.certifiedSet` and `PathLaxSim.blockSet`: the fine states within `Δ` of a macro state
  in `K` at a block start, and what is reached inside a block from them. At every stride the block
  set lies inside every fine invariant containing the certified set (`blockSet_least`); when `K` is
  closed under the macro steps and `α Δ + ε ≤ Δ` it is itself a fine invariant
  (`blockSet_invariant`), and from a macro certificate and a margin a fine
  `Viability.Certificate` (`blockSet_certificate`), whose kernel at a start meeting
  `certifiedSet_start`'s premises is `path_lax_kernel_of_certificate` (`Viability.Certificate.kernel`
  gives a kernel at every state of the block set). At block stride one (`σ (k + 1) = σ k + 1`) the two sets
  coincide, giving a fine certificate under the same premises (`PathLaxSim.unit_stride_certificate`).
* `LaxSim.certifiedSet`, `LaxSim.certifiedSet_start`, `LaxSim.certifiedSet_invariant` and
  `LaxSim.unit_stride_certificate`: the same at the constant path `LaxSim.toPath`.
* `LaxSim.comp` and `LaxSim.compAdditive`: vertical composition along multi-scale towers with lower
  boundary absorption or bounded-stride additive error. Both use epoch compatibility and a
  monotone modulus bounding the upper projection. Both retain `sim₂.α` and `sim₂.β`.
  The `Becoming.Tower` adapters live in `Becoming.MultiScaleTowerBridge`.
* `PathLaxSim.compTransport` composes two path simulations using a lower start epoch,
  compatible epochs, a monotone projection modulus, lower absorption, and a bound transporting
  each lower path point to the composite path. It and the grid-point constructor
  `PathLaxSim.compOf` specialize `PathLaxSim.compBound`. `LaxSim.compPath` applies
  `compTransport` to `sim₁.toPath`. Lower epoch projection supplies `start₁`, and the triangle
  inequality turns the placement bound into the transport bound. At `sim₂.toPath` with a
  constant composite path and zero placement slack, `LaxSim.comp_toPath` identifies this
  construction with the path reading of `LaxSim.comp` by `rfl`.
* `WitnessTwoScale`: a concrete two-scale countermodel (`S = Nat × Nat`, `Q₁ = Nat × Bool`,
  `Q₂ = Nat`) proving non-exact-lumping at both projections via `ProjectedLaws.reduced_law_exists_iff`,
  constructing `sim₁` and `sim₂`, composing them, and certifying `Viability.Kernel`.

23 November 2026. Every authored declaration in this module has an empty axiom report.
The environment audit finds `propext` in the three generated constructor `injEq` declarations.
-/

namespace Becoming

open Generative

universe u v w z

/-! ## Natural-number slack distances -/

/-- Absolute difference on `Nat`. -/
def distNat (x y : Nat) : Nat := (x - y) + (y - x)

theorem distNat_self (x : Nat) : distNat x x = 0 := by
  unfold distNat
  rw [sub_eq_zero_of_le (Nat.le_refl x)]

theorem distNat_symm (x y : Nat) : distNat x y = distNat y x :=
  Nat.add_comm (x - y) (y - x)

theorem distNat_tri (x y z : Nat) : distNat x z ≤ distNat x y + distNat y z :=
  Nat.le_trans
    (Nat.add_le_add (CoreHelpers.sub_le_add_sub_nat x y z) (CoreHelpers.sub_le_add_sub_nat z y x))
    (Nat.le_of_eq (Naturals.add_regroup (x - y) (y - z) (z - y) (y - x)))

theorem distNat_add_le (a b c d : Nat) : distNat (a + c) (b + d) ≤ distNat a b + distNat c d :=
  Nat.le_trans
    (Nat.add_le_add (CoreHelpers.sub_add_le_add_sub_nat a b c d) (CoreHelpers.sub_add_le_add_sub_nat b a d c))
    (Nat.le_of_eq (Nat.add_add_add_comm (a - b) (c - d) (b - a) (d - c)))

theorem distNat_sub_le (a b c d : Nat) : distNat (a - c) (b - d) ≤ distNat a b + distNat c d :=
  Nat.le_trans
    (Nat.add_le_add (CoreHelpers.sub_sub_le_add_sub_nat a b c d) (CoreHelpers.sub_sub_le_add_sub_nat b a d c))
    (Nat.le_of_eq ((Nat.add_add_add_comm (a - b) (d - c) (b - a) (c - d)).trans
      (congrArg (distNat a b + ·) (Nat.add_comm (d - c) (c - d)))))

theorem distNat_add_one (x y : Nat) : distNat (x + 1) y ≤ distNat x y + 1 :=
  Nat.le_trans (distNat_tri (x + 1) x y) (by
    have step : distNat (x + 1) x = 1 := by
      unfold distNat
      rw [succ_sub_self, sub_eq_zero_of_le (Nat.le_succ x)]
    rw [step, Nat.add_comm 1 (distNat x y)]
    exact Nat.le_refl _)

theorem distNat_sub_one : ∀ x y : Nat, distNat (x - 1) y ≤ distNat x y + 1
  | 0, y => Nat.le_trans (Nat.le_refl (distNat 0 y)) (Nat.le_add_right _ 1)
  | x + 1, y => Nat.le_trans (distNat_tri x (x + 1) y) (by
      have step : distNat x (x + 1) = 1 := by
        rw [distNat_symm]
        unfold distNat
        rw [succ_sub_self, sub_eq_zero_of_le (Nat.le_succ x)]
      rw [step, Nat.add_comm 1 (distNat (x + 1) y)]
      exact Nat.le_refl _)

/-- Natural-valued directed distance on `Q` with zero self-distance and the triangle inequality. -/
structure SlackDist (Q : Type u) where
  d : Q → Q → Nat
  refl : ∀ q, d q q = 0
  tri : ∀ q₁ q₂ q₃, d q₁ q₃ ≤ d q₁ q₂ + d q₂ q₃

/-- Canonical slack distance on `Nat`. -/
def SlackDist.nat : SlackDist Nat where
  d := distNat
  refl := distNat_self
  tri := distNat_tri

/-- Pullback of a slack distance along a projection. -/
def SlackDist.pullback {Q : Type u} {R : Type v} (f : Q → R) (M : SlackDist R) : SlackDist Q where
  d x y := M.d (f x) (f y)
  refl x := M.refl (f x)
  tri x y z := M.tri (f x) (f y) (f z)

/-- Canonical one-sided drawdown slack distance on `Nat`: `d x y = y - x`
    (how far `x` has dropped below `y`). Needs no symmetry; `tri` is `CoreHelpers.sub_le_add_sub_nat`. -/
def SlackDist.drop : SlackDist Nat where
  d x y := y - x
  refl x := sub_eq_zero_of_le (Nat.le_refl x)
  tri x y z :=
    Nat.le_trans (CoreHelpers.sub_le_add_sub_nat z y x)
      (Nat.add_comm (z - y) (y - x) ▸ Nat.le_refl _)

/-- Canonical `0`-axiom embedding of `SlackDist Q` into `Viability.QuasiDist Viability.natOrderedScale Q`. -/
def SlackDist.toQuasiDist {Q : Type u} (M : SlackDist Q) :
    Viability.QuasiDist Viability.natOrderedScale Q where
  d := M.d
  refl := M.refl
  tri := M.tri

/-- Inverse `0`-axiom view of a `Nat`-valued `Viability.QuasiDist` as a `SlackDist`. -/
def SlackDist.ofQuasiDist {Q : Type u}
    (M : Viability.QuasiDist Viability.natOrderedScale Q) : SlackDist Q where
  d := M.d
  refl := M.refl
  tri := M.tri

/-- Lift any deterministic 1-step contraction around `ref` over `SlackDist S` into `L0`
`Viability.ScaleTube Viability.natOrderedScale`, certifying `Viability.Kernel` via `ScaleTube`. -/
def SlackDist.toScaleTube {S : Type u} (M : SlackDist S)
    (step ref : S → S) (viable : S → Prop) (gain : Nat → Nat) (ε radius : Nat)
    (gain_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → gain r₁ ≤ gain r₂)
    (absorb : gain radius + ε ≤ radius)
    (step_contract : ∀ s, M.d (step s) (ref (step s)) ≤ gain (M.d s (ref s)) + ε)
    (tube_sound : ∀ s, M.d s (ref s) ≤ radius → viable s) :
    Viability.ScaleTube Viability.natOrderedScale S where
  metric := M.toQuasiDist
  step := step
  ref := ref
  viable := viable
  gain := gain
  ε := ε
  radius := radius
  gain_mono := gain_mono
  radius_closed := absorb
  step_contract := step_contract
  tube_sound := tube_sound

/-! ## Strict-sampling and trace-splitting helpers -/

section Helpers

theorem strict_mono_le {σ : Nat → Nat} (strict : Strict σ) : ∀ {a b : Nat}, a ≤ b → σ a ≤ σ b :=
  Viability.strict_mono_le strict

theorem strict_lt_of_lt {σ : Nat → Nat} (strict : Strict σ) {a b : Nat} (lt : σ a < σ b) : a < b :=
  Viability.strict_lt_of_lt strict lt

theorem strict_unbounded {σ : Nat → Nat} (strict : Strict σ) (t : Nat) : ∃ k, t < σ k :=
  ⟨t + 1, Nat.lt_of_le_of_lt (strict.le_self t) (strict t)⟩

theorem block_of_strict {σ : Nat → Nat} (strict : Strict σ) {t : Nat} (ge : σ 0 ≤ t) :
    ∃ k, σ k ≤ t ∧ t < σ (k + 1) :=
  Viability.block_of_strict strict ge

theorem trace_split {S : Type u} {A : Type v} {P : Process S A} :
    ∀ (m : Nat) {s t : S} {w : List A}, m ≤ w.length → Trace P s w t →
      ∃ w₁ w₂ u, w₁.length = m ∧ w₁.length + w₂.length = w.length ∧
        Trace P s w₁ u ∧ Trace P u w₂ t :=
  fun m _ _ _ le tr =>
    match Viability.trace_split m le tr with
    | ⟨u, w₁, w₂, heq, hlen, tr₁, tr₂⟩ =>
      ⟨w₁, w₂, u, hlen, (ListTests.length_append w₁ w₂).symm.trans (congrArg List.length heq.symm),
        tr₁, tr₂⟩

end Helpers

/-! ## Lax multi-scale simulation -/

/-- Lax `(π, σ)`-viability simulation from fine `(P, Epoch)` to coarse `(R, EpochQ)`
    with boundary gain/slack `(α, ε)` and inter-sample excursion gain/slack `(β, η)`. -/
structure LaxSim {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    (P : Process S A) (R : Process Q B)
    (π : S → Q) (σ : Nat → Nat) (M : SlackDist Q) where
  strict : Strict σ
  Epoch : Nat → S → Prop
  EpochQ : Nat → Q → Prop
  epoch_step : ∀ t s a s', Epoch t s → P.step s a s' → Epoch (t + 1) s'
  epoch_proj : ∀ k s, Epoch (σ k) s → EpochQ k (π s)
  α : Nat → Nat
  β : Nat → Nat
  α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂
  β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂
  β_ge_id : ∀ r, r ≤ β r
  ε : Nat
  η : Nat
  sim_block : ∀ k s q r w s',
    Epoch (σ k) s → EpochQ k q → M.d (π s) q ≤ r →
    w.length = σ (k + 1) - σ k → Trace P s w s' →
    ∃ b q', R.step q b q' ∧ EpochQ (k + 1) q' ∧ M.d (π s') q' ≤ α r + ε
  excursion : ∀ k s q r w₁ u,
    Epoch (σ k) s → EpochQ k q → M.d (π s) q ≤ r →
    w₁.length < σ (k + 1) - σ k → Trace P s w₁ u →
    M.d (π u) q ≤ β r + η

namespace LaxSim

/-- Iterated boundary slack over `m` blocks starting from initial slack `r`. -/
def slack (α : Nat → Nat) (ε : Nat) : Nat → Nat → Nat
  | 0, r => r
  | m + 1, r => slack α ε m (α r + ε)

theorem slack_eq_iterMap (α : Nat → Nat) (ε : Nat) :
    ∀ m r, slack α ε m r = Viability.iterMap (fun x => α x + ε) m r
  | 0, _ => rfl
  | m + 1, r => slack_eq_iterMap α ε m (α r + ε)

theorem slack_le_of_absorb {α : Nat → Nat} (α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂)
    {ε Δ : Nat} (absorb : α Δ + ε ≤ Δ) :
    ∀ m r, r ≤ Δ → slack α ε m r ≤ Δ :=
  fun m r le =>
    slack_eq_iterMap α ε m r ▸
      Viability.natOrderedScale.iterMap_le_of_absorb
        (fun h => Nat.le_trans (Nat.add_le_add_right (α_mono h) ε) absorb) m le

theorem slack_id (ε : Nat) : ∀ m r, slack id ε m r = r + m * ε
  | 0, r => (Nat.add_zero r).symm.trans (congrArg (r + ·) (Nat.zero_mul ε).symm)
  | m + 1, r =>
    (slack_id ε m (r + ε)).trans
      ((Nat.add_assoc r ε (m * ε)).trans
        (congrArg (r + ·) ((Nat.add_comm ε (m * ε)).trans (Nat.succ_mul m ε).symm)))

theorem epoch_trace {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) :
    ∀ {t₀ : Nat} {s : S} {w : List A} {u : S},
      sim.Epoch t₀ s → Trace P s w u → sim.Epoch (t₀ + w.length) u :=
  Viability.epochTrace (fun ep step => sim.epoch_step _ _ _ _ ep step)

end LaxSim

/-! ## Lax simulation with the excursion measured against a macro path -/

/-- Lax `(π, σ)`-viability simulation whose excursion inside a block is measured against a
macro path `mid q i` (`i` fine steps into the block from the block-start macro state `q`)
instead of `q` itself. Its fields are those of `LaxSim` with `mid` added, the excursion
measured against `mid q w₁.length`, and two fields dropped: `epoch_proj` (the start's macro
epoch is a premise of `path_lax_kernel_of_certificate` instead, so `EpochQ` may carry a set
that only the macro steps keep) and `β_ge_id`. -/
structure PathLaxSim {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    (P : Process S A) (R : Process Q B)
    (π : S → Q) (σ : Nat → Nat) (M : SlackDist Q) where
  strict : Strict σ
  Epoch : Nat → S → Prop
  EpochQ : Nat → Q → Prop
  epoch_step : ∀ t s a s', Epoch t s → P.step s a s' → Epoch (t + 1) s'
  α : Nat → Nat
  β : Nat → Nat
  α_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → α r₁ ≤ α r₂
  β_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → β r₁ ≤ β r₂
  ε : Nat
  η : Nat
  mid : Q → Nat → Q
  sim_block : ∀ k s q r w s',
    Epoch (σ k) s → EpochQ k q → M.d (π s) q ≤ r →
    w.length = σ (k + 1) - σ k → Trace P s w s' →
    ∃ b q', R.step q b q' ∧ EpochQ (k + 1) q' ∧ M.d (π s') q' ≤ α r + ε
  excursion : ∀ k s q r w₁ u,
    Epoch (σ k) s → EpochQ k q → M.d (π s) q ≤ r →
    w₁.length < σ (k + 1) - σ k → Trace P s w₁ u →
    M.d (π u) (mid q w₁.length) ≤ β r + η

/-- A `LaxSim` read as a `PathLaxSim` with the constant path `mid q _ := q`. -/
def LaxSim.toPath {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) : PathLaxSim P R π σ M where
  strict := sim.strict
  Epoch := sim.Epoch
  EpochQ := sim.EpochQ
  epoch_step := sim.epoch_step
  α := sim.α
  β := sim.β
  α_mono := sim.α_mono
  β_mono := sim.β_mono
  ε := sim.ε
  η := sim.η
  mid q _ := q
  sim_block := sim.sim_block
  excursion := sim.excursion

/-- Given starts in both epochs at reading error at most `r` and a fine trace long enough for
`m` blocks, obtain an `m`-step middle trace and a fine trace of the remaining length to the
original endpoint. The returned states satisfy their boundary epochs and
`M.d (π u) q_m ≤ LaxSim.slack sim.α sim.ε m r`. -/
theorem PathLaxSim.advance_blocks {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : PathLaxSim P R π σ M) :
    ∀ (m j₀ : Nat) {s : S} {q : Q} {r : Nat} {w : List A} {t : S},
      sim.Epoch (σ j₀) s → sim.EpochQ j₀ q → M.d (π s) q ≤ r →
      σ (j₀ + m) - σ j₀ ≤ w.length → Trace P s w t →
      ∃ u w_rem wR q_m,
        w_rem.length + (σ (j₀ + m) - σ j₀) = w.length ∧
        wR.length = m ∧
        Trace R q wR q_m ∧
        Trace P u w_rem t ∧
        sim.Epoch (σ (j₀ + m)) u ∧
        sim.EpochQ (j₀ + m) q_m ∧
        M.d (π u) q_m ≤ LaxSim.slack sim.α sim.ε m r :=
  fun m j₀ _ _ _ _ _ epS epQ d_le len_ge tr =>
    match Viability.blockAdvance
        (near := fun s q r => M.d (π s) q ≤ r) (gain := fun x => sim.α x + sim.ε)
        (strict_mono_le sim.strict) (fun ep step => sim.epoch_step _ _ _ _ ep step)
        sim.sim_block m j₀ epS epQ d_le len_ge tr with
    | ⟨u, w_rem, wR, q_m, hrem, hwR, trR, trP, epU, epQm, hd⟩ =>
      ⟨u, w_rem, wR, q_m, hrem, hwR, trR, trP, epU, epQm,
        (LaxSim.slack_eq_iterMap sim.α sim.ε m _).symm ▸ hd⟩

namespace LaxSim

/-- Advance `m` coarse blocks starting from block index `j₀`. -/
theorem advance_blocks {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) :
    ∀ (m j₀ : Nat) {s : S} {q : Q} {r : Nat} {w : List A} {t : S},
      sim.Epoch (σ j₀) s → sim.EpochQ j₀ q → M.d (π s) q ≤ r →
      σ (j₀ + m) - σ j₀ ≤ w.length → Trace P s w t →
      ∃ u w_rem wR q_m,
        w_rem.length + (σ (j₀ + m) - σ j₀) = w.length ∧
        wR.length = m ∧
        Trace R q wR q_m ∧
        Trace P u w_rem t ∧
        sim.Epoch (σ (j₀ + m)) u ∧
        sim.EpochQ (j₀ + m) q_m ∧
        M.d (π u) q_m ≤ slack sim.α sim.ε m r :=
  sim.toPath.advance_blocks

end LaxSim

/-! ## The certified set and the block set of a path lax simulation

`PathLaxSim.certifiedSet K Δ` holds the fine states at a block start (in the fine epoch at some
`σ k`) within `Δ` of a macro state `q` in the macro epoch at `k` with `K q`. `PathLaxSim.blockSet
K Δ` holds what is reached inside a block from a certified block start: a fine trace from such a
start, shorter than the block. At every stride the block set contains the certified set
(`certifiedSet_sub_blockSet`) and lies inside every fine invariant that contains it
(`blockSet_least`); when `K` is closed under the macro steps and `α Δ + ε ≤ Δ` it is itself a
fine invariant (`blockSet_invariant`), so it is then the least fine invariant containing the
certified set. A macro certificate and a margin at offsets inside a block make it a fine
`Viability.Certificate` (`blockSet_certificate`); `path_lax_kernel_of_certificate` is its
kernel at a start meeting `certifiedSet_start`'s premises (`Viability.Certificate.kernel` gives a
kernel at every state of the block set). At unit stride (`σ (k + 1) = σ k + 1`) the two sets coincide
(`blockSet_unit`), so the certified set is then a fine invariant and a fine certificate
(`certifiedSet_invariant`, `unit_stride_certificate`). -/

namespace PathLaxSim

section BlockSets

variable {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
  {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}

/-- The fine states a path lax simulation places within `Δ` of a macro state in `K` at a block
start: in their epoch at some sampled time `σ k`, with a macro state `q` in its epoch at `k`,
`K q` and `M.d (π s) q ≤ Δ`. -/
def certifiedSet (sim : PathLaxSim P R π σ M) (K : Q → Prop) (Δ : Nat) : S → Prop :=
  fun s => ∃ k q, sim.Epoch (σ k) s ∧ sim.EpochQ k q ∧ K q ∧ M.d (π s) q ≤ Δ

/-- The fine states reached inside a block from a certified block start: a start `s₀` in
`certifiedSet K Δ` with its witnesses `k` and `q`, and a fine trace from `s₀` of length less
than the block length `σ (k + 1) - σ k`. -/
def blockSet (sim : PathLaxSim P R π σ M) (K : Q → Prop) (Δ : Nat) : S → Prop :=
  fun s => ∃ (k : Nat) (q : Q) (s₀ : S) (w : List A), sim.Epoch (σ k) s₀ ∧ sim.EpochQ k q ∧ K q ∧ M.d (π s₀) q ≤ Δ ∧
    w.length < σ (k + 1) - σ k ∧ Trace P s₀ w s

/-- A trace shorter than one step stays where it starts. -/
private theorem eq_of_trace_lt_one :
    ∀ {s t : S} {w : List A}, w.length < 1 → Trace P s w t → s = t
  | _, _, [], _, .nil _ => rfl
  | _, _, _ :: _, lt, _ => absurd (Nat.le_of_succ_le_succ lt) (Nat.not_succ_le_zero _)

/-- A bound is reached or is not yet reached. -/
private theorem lt_or_eq_of_le_nat : ∀ {a b : Nat}, a ≤ b → a < b ∨ a = b
  | _, _, .refl => .inr rfl
  | _, _, .step le => .inl (Nat.lt_succ_of_le le)

/-- At every stride the certified set lies in the block set: a block start is reached from
itself by the empty trace, and the empty trace is shorter than every block. -/
theorem certifiedSet_sub_blockSet (sim : PathLaxSim P R π σ M) {K : Q → Prop} {Δ : Nat} :
    ∀ s, sim.certifiedSet K Δ s → sim.blockSet K Δ s :=
  fun s ⟨k, q, ep, epQ, hK, hd⟩ =>
    ⟨k, q, s, [], ep, epQ, hK, hd, Naturals.le_sub_of_add_le (sim.strict k), .nil s⟩

/-- At unit stride (`σ (k + 1) = σ k + 1` for every `k`) the block set lies in the certified set:
a trace shorter than a block of length one is empty. -/
theorem blockSet_unit (sim : PathLaxSim P R π σ M) (unit : ∀ k, σ (k + 1) = σ k + 1)
    {K : Q → Prop} {Δ : Nat} :
    ∀ s, sim.blockSet K Δ s → sim.certifiedSet K Δ s :=
  fun s ⟨k, q, s₀, w, ep, epQ, hK, hd, lt, tr⟩ =>
    have one : σ (k + 1) - σ k = 1 :=
      (congrArg (· - σ k) (unit k)).trans (succ_sub_self (σ k))
    have same : s₀ = s :=
      eq_of_trace_lt_one (Eq.subst (motive := fun n => w.length < n) one lt) tr
    ⟨k, q, Eq.subst (motive := fun x => sim.Epoch (σ k) x) same ep, epQ, hK,
      Eq.subst (motive := fun x => M.d (π x) q ≤ Δ) same hd⟩

/-- A start in the fine epoch at `σ 0` and the macro epoch at `0`, whose reading lies in `K`, is in
`certifiedSet K Δ`, at every stride and every radius. -/
theorem certifiedSet_start (sim : PathLaxSim P R π σ M) {K : Q → Prop} (Δ : Nat) {s₀ : S}
    (epoch₀ : sim.Epoch (σ 0) s₀) (epochQ₀ : sim.EpochQ 0 (π s₀)) (init : K (π s₀)) :
    sim.certifiedSet K Δ s₀ :=
  ⟨0, π s₀, epoch₀, epochQ₀, init, Nat.le_trans (Nat.le_of_eq (M.refl (π s₀))) (Nat.zero_le Δ)⟩

/-- **The block set lies inside every fine invariant containing the certified set**, at every
stride: what is reached from a certified block start stays in any set the fine steps keep and
that holds at the start. -/
theorem blockSet_least (sim : PathLaxSim P R π σ M) {K : Q → Prop} {Δ : Nat} {C : S → Prop}
    (closed : Invariant P C) (contains : ∀ s, sim.certifiedSet K Δ s → C s) :
    ∀ s, sim.blockSet K Δ s → C s :=
  fun _ ⟨k, q, s₀, _, ep, epQ, hK, hd, _, tr⟩ =>
    closed.trace tr (contains s₀ ⟨k, q, ep, epQ, hK, hd⟩)

/-- **The block set is a fine invariant** at every stride, when `K` is closed under the macro
steps and `α Δ + ε ≤ Δ`: a fine step from inside a block either stays inside it, or ends the
block, where `sim_block` gives a macro step to some `q'` in the macro epoch at `k + 1`, in `K`,
within `α Δ + ε ≤ Δ` of the fine state, which is in its epoch at `σ (k + 1)`: a new certified
block start. -/
theorem blockSet_invariant (sim : PathLaxSim P R π σ M) {K : Q → Prop} (closedK : Invariant R K)
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ) : Invariant P (sim.blockSet K Δ) :=
  fun s a t step ⟨k, q, s₀, w, ep, epQ, hK, hd, lt, tr⟩ =>
    have tr' : Trace P s₀ (w ++ [a]) t := trace_append_iff.mpr ⟨s, tr, .cons step (.nil t)⟩
    have len : (w ++ [a]).length = w.length + 1 := ListTests.length_append w [a]
    match lt_or_eq_of_le_nat (lt : w.length + 1 ≤ σ (k + 1) - σ k) with
    | .inl inside =>
      ⟨k, q, s₀, w ++ [a], ep, epQ, hK, hd, Nat.lt_of_le_of_lt (Nat.le_of_eq len) inside, tr'⟩
    | .inr ends =>
      have full : (w ++ [a]).length = σ (k + 1) - σ k := len.trans ends
      have ep' : sim.Epoch (σ (k + 1)) t :=
        Eq.subst (motive := fun n => sim.Epoch n t)
          ((congrArg (σ k + ·) full).trans (add_sub_of_le (Nat.le_of_lt (sim.strict k))))
          (Viability.epochTrace (fun ep step => sim.epoch_step _ _ _ _ ep step) ep tr')
      match sim.sim_block k s₀ q Δ (w ++ [a]) t ep epQ hd full tr' with
      | ⟨b, q', stepR, epQ', hd'⟩ =>
        ⟨k + 1, q', t, [], ep', epQ', closedK q b q' stepR hK, Nat.le_trans hd' absorb,
          Naturals.le_sub_of_add_le (sim.strict (k + 1)), .nil t⟩

/-- **The block set is a fine certificate** at every stride: from a macro
`Viability.Certificate R guardQ K`, absorption `α Δ + ε ≤ Δ`, and a margin giving `guardS u`
whenever `π u` is within `β Δ + η` of `sim.mid q i` for a guarded `q` and an offset `i` inside some
block, `blockSet K Δ` lies inside `guardS` (by the excursion field at the trace's length) and is
closed under the fine step (`blockSet_invariant`). -/
theorem blockSet_certificate (sim : PathLaxSim P R π σ M) {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K) (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q i u, guardQ q → (∃ k, i < σ (k + 1) - σ k) → M.d (π u) (sim.mid q i) ≤ sim.β Δ + sim.η → guardS u) :
    Viability.Certificate P guardS (sim.blockSet K Δ) :=
  ⟨fun s ⟨k, q, s₀, w, ep, epQ, hK, hd, lt, tr⟩ =>
      margin q w.length s (cert.within q hK) ⟨k, lt⟩ (sim.excursion k s₀ q Δ w s ep epQ hd lt tr),
    blockSet_invariant sim cert.closed Δ absorb⟩

/-- The certified set lies inside `guardS`, at every stride, when `K` lies inside `guardQ` and a
margin gives `guardS u` whenever `π u` is within `β Δ + η` of `sim.mid q 0` for a guarded `q`: the
excursion field at the empty trace bounds the distance to `sim.mid q 0`. -/
theorem certifiedSet_within (sim : PathLaxSim P R π σ M) {guardQ K : Q → Prop} {guardS : S → Prop}
    (within : ∀ q, K q → guardQ q) (Δ : Nat)
    (margin : ∀ q u, guardQ q → M.d (π u) (sim.mid q 0) ≤ sim.β Δ + sim.η → guardS u) :
    ∀ s, sim.certifiedSet K Δ s → guardS s :=
  fun s ⟨k, q, ep, epQ, hK, hd⟩ =>
    margin q s (within q hK)
      (sim.excursion k s q Δ [] s ep epQ hd (Naturals.le_sub_of_add_le (sim.strict k)) (.nil s))

/-- **At unit stride the certified set is a fine invariant** (`σ (k + 1) = σ k + 1` for every `k`,
`K` closed under the macro steps, `α Δ + ε ≤ Δ`): the block set's invariance read through the two
inclusions `certifiedSet_sub_blockSet` and `blockSet_unit`. -/
theorem certifiedSet_invariant (sim : PathLaxSim P R π σ M) (unit : ∀ k, σ (k + 1) = σ k + 1)
    {K : Q → Prop} (closedK : Invariant R K) (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ) :
    Invariant P (sim.certifiedSet K Δ) :=
  fun s a t step held =>
    blockSet_unit sim unit t
      (blockSet_invariant sim closedK Δ absorb s a t step (certifiedSet_sub_blockSet sim s held))

/-- **At unit stride the certified set is a fine certificate**: with `σ (k + 1) = σ k + 1`, a macro
`Viability.Certificate R guardQ K`, absorption `α Δ + ε ≤ Δ` and a margin at `sim.mid q 0`, the set
`certifiedSet K Δ` lies inside `guardS` (`certifiedSet_within`) and is closed under the fine step
(`certifiedSet_invariant`). -/
theorem unit_stride_certificate (sim : PathLaxSim P R π σ M) (unit : ∀ k, σ (k + 1) = σ k + 1)
    {guardQ K : Q → Prop} {guardS : S → Prop} (cert : Viability.Certificate R guardQ K) (Δ : Nat)
    (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) (sim.mid q 0) ≤ sim.β Δ + sim.η → guardS u) :
    Viability.Certificate P guardS (sim.certifiedSet K Δ) :=
  ⟨certifiedSet_within sim cert.within Δ margin, certifiedSet_invariant sim unit cert.closed Δ absorb⟩

end BlockSets

end PathLaxSim

/-! ## Viability kernel transfer theorems -/

/-- **Certificate transfer with the excursion measured against a macro path**: a macro
`Viability.Certificate` of `R`, absorption `sim.α Δ + sim.ε ≤ Δ`, the start in the fine epoch at
`σ 0` and in the macro epoch at `0`, the start's macro value in the certificate's set, and a
margin giving `guardS u` whenever `π u` is within `sim.β Δ + sim.η` of `sim.mid q i` for a
guarded `q` and an offset `i` inside some block, give a fine `Viability.Kernel` of `guardS`. The
margin is asked only at offsets `i < σ (k + 1) - σ k`, the offsets the excursion field produces.
Proved as the kernel of the fine certificate `PathLaxSim.blockSet_certificate` at the start, which
lies in `PathLaxSim.certifiedSet` (`PathLaxSim.certifiedSet_start`) and hence in the block set.
Each block start is certified again at radius `Δ` (`sim_block` at `Δ` and `absorb`), so this
route uses neither `α_mono` nor `β_mono`; `strict` only makes each block non-empty. -/
theorem path_lax_kernel_of_certificate {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : PathLaxSim P R π σ M)
    {guardQ : Q → Prop} {K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K)
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q i u, guardQ q → (∃ k, i < σ (k + 1) - σ k) →
      M.d (π u) (sim.mid q i) ≤ sim.β Δ + sim.η → guardS u)
    {s₀ : S} (epoch₀ : sim.Epoch (σ 0) s₀) (epochQ₀ : sim.EpochQ 0 (π s₀))
    (init : K (π s₀)) :
    Viability.Kernel P guardS s₀ :=
  (PathLaxSim.blockSet_certificate sim cert Δ absorb margin).kernel
    (PathLaxSim.certifiedSet_sub_blockSet sim s₀ (PathLaxSim.certifiedSet_start sim Δ epoch₀ epochQ₀ init))

/-- **Infinite-horizon certificate transfer**: a macro `Viability.Certificate` plus slack
    absorption `sim.α Δ + sim.ε ≤ Δ` and guard margin certifies a fine `Viability.Kernel`,
    for any `Becoming.Strict σ` (including `σ 0 > 0`). Proved as
    `path_lax_kernel_of_certificate` at the constant path `sim.toPath`, with the start's macro
    epoch from `epoch_proj`. -/
theorem lax_kernel_of_certificate {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M)
    {guardQ : Q → Prop} {K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K)
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β Δ + sim.η → guardS u)
    {s₀ : S} (epoch₀ : sim.Epoch (σ 0) s₀) (init : K (π s₀)) :
    Viability.Kernel P guardS s₀ :=
  path_lax_kernel_of_certificate sim.toPath cert Δ absorb
    (fun q _ u hq _ hd => margin q u hq hd) epoch₀ (sim.epoch_proj 0 s₀ epoch₀) init

/-- **Infinite-horizon kernel transfer** directly from `Viability.Kernel R guardQ (π s₀)`. -/
theorem lax_kernel_of_kernel {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M)
    {guardQ : Q → Prop} {guardS : S → Prop}
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β Δ + sim.η → guardS u)
    {s₀ : S} (epoch₀ : sim.Epoch (σ 0) s₀) (kernelQ : Viability.Kernel R guardQ (π s₀)) :
    Viability.Kernel P guardS s₀ :=
  match Viability.kernel_iff_certificate.mp kernelQ with
  | ⟨_, init, cert⟩ => lax_kernel_of_certificate sim cert Δ absorb margin epoch₀ init

/-- Given `sim.α = id`, a macro certificate and a fine start in its epoch whose reading lies
in the certified macro set, the sufficient margin `sim.β ((N - 1) * sim.ε) + sim.η` protects
`guardS` along all traces from that start with `w.length < σ N - σ 0` when `0 < N`. -/
theorem lax_keptFor_linear {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) (lin : sim.α = id)
    {guardQ : Q → Prop} {K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K)
    (N : Nat) (hN : 0 < N)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β ((N - 1) * sim.ε) + sim.η → guardS u)
    {s₀ : S} (epoch₀ : sim.Epoch (σ 0) s₀) (init : K (π s₀)) :
    ∀ w t, w.length < σ N - σ 0 → Trace P s₀ w t → guardS t := by
  let _ := hN
  intro w t w_lt tr
  obtain ⟨k, q_k, bs, _, hk_le, _, _, trR, d_ex⟩ :=
    Viability.blockTraceBound
      (near := fun s q r => M.d (π s) q ≤ r) (gain := fun x => sim.α x + sim.ε)
      (after := fun u q r => M.d (π u) q ≤ sim.β r + sim.η)
      (strict_mono_le sim.strict)
      (fun n => block_of_strict sim.strict (Nat.le_add_right (σ 0) n))
      (fun ep step => sim.epoch_step _ _ _ _ ep step)
      sim.sim_block sim.excursion epoch₀ (sim.epoch_proj 0 s₀ epoch₀)
      (Nat.le_of_eq (M.refl (π s₀))) tr
  have h_len_lt_N : σ 0 + w.length < σ N :=
    add_sub_of_le (strict_mono_le sim.strict (Nat.zero_le N)) ▸ Nat.add_lt_add_left w_lt (σ 0)
  have hk_le_N1 : k ≤ N - 1 :=
    CoreHelpers.le_pred_of_succ_le (strict_lt_of_lt sim.strict (Nat.lt_of_le_of_lt hk_le h_len_lt_N))
  have h_sl : Viability.iterMap (fun x => sim.α x + sim.ε) k 0 = k * sim.ε :=
    (LaxSim.slack_eq_iterMap sim.α sim.ε k 0).symm.trans
      (by rw [lin, LaxSim.slack_id, Nat.zero_add])
  exact margin q_k t (cert.within q_k (cert.closed.reach ⟨bs, trR⟩ init))
    (Nat.le_trans d_ex (Nat.add_le_add_right
      (sim.β_mono (h_sl.symm ▸ Nat.mul_le_mul_right sim.ε hk_le_N1)) sim.η))

/-- Finite-horizon linear-drift transfer from `Viability.Kernel R guardQ (π s₀)`. -/
theorem lax_keptFor_linear_of_kernel {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) (lin : sim.α = id)
    {guardQ : Q → Prop} {guardS : S → Prop}
    (N : Nat) (hN : 0 < N)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β ((N - 1) * sim.ε) + sim.η → guardS u)
    {s₀ : S} (epoch₀ : sim.Epoch (σ 0) s₀) (kernelQ : Viability.Kernel R guardQ (π s₀)) :
    ∀ w t, w.length < σ N - σ 0 → Trace P s₀ w t → guardS t :=
  match Viability.kernel_iff_certificate.mp kernelQ with
  | ⟨_, init, cert⟩ => lax_keptFor_linear sim lin cert N hN margin epoch₀ init

/-! ## Unit stride: the certified set is a fine certificate

At block stride one (`σ (k + 1) = σ k + 1`), if the macro set is closed under macro steps and
`sim.α Δ + sim.ε ≤ Δ`, the certified fine set at radius `Δ` is closed under fine steps. Given
a macro certificate and the margin of `lax_kernel_of_certificate`, this closure gives a fine
`Viability.Certificate`. Its `kernel` holds at every start in the certified fine set. Each is
proved as the `PathLaxSim` theorem of the same name at the constant path `sim.toPath`, whose
certified set is this one (`certifiedSet_toPath`, by `rfl`). -/

namespace LaxSim

/-- The fine states a lax simulation places within `Δ` of a macro state in `K`: in their epoch at
some sampled time `σ k`, with a macro state `q` in its epoch at `k`, `K q` and `M.d (π s) q ≤ Δ`. -/
def certifiedSet {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) (K : Q → Prop) (Δ : Nat) : S → Prop :=
  fun s => ∃ k q, sim.Epoch (σ k) s ∧ sim.EpochQ k q ∧ K q ∧ M.d (π s) q ≤ Δ

/-- The certified set of a `LaxSim` is that of its constant-path reading `sim.toPath`, by
definition. -/
theorem certifiedSet_toPath {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) (K : Q → Prop) (Δ : Nat) :
    sim.toPath.certifiedSet K Δ = sim.certifiedSet K Δ := rfl

/-- A start in its epoch at `σ 0` whose reading lies in `K` is in `certifiedSet K Δ`, at every
stride and every radius: `PathLaxSim.certifiedSet_start` at `sim.toPath`, with the start's macro
epoch from `epoch_proj`. -/
theorem certifiedSet_start {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) {K : Q → Prop} (Δ : Nat)
    {s₀ : S} (epoch₀ : sim.Epoch (σ 0) s₀) (init : K (π s₀)) :
    sim.certifiedSet K Δ s₀ :=
  PathLaxSim.certifiedSet_start sim.toPath Δ epoch₀ (sim.epoch_proj 0 s₀ epoch₀) init

/-- **At block stride one the certified set is closed under the fine step**
(`certifiedSet_invariant`): if `σ (k + 1) = σ k + 1` for every `k`, `K` is closed under the macro
steps and `α Δ + ε ≤ Δ`, then `certifiedSet K Δ` is an `Invariant` of the fine process. Proved as
`PathLaxSim.certifiedSet_invariant` at `sim.toPath`. -/
theorem certifiedSet_invariant {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) (unit : ∀ k, σ (k + 1) = σ k + 1)
    {K : Q → Prop} (closedK : Invariant R K) (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ) :
    Invariant P (sim.certifiedSet K Δ) :=
  PathLaxSim.certifiedSet_invariant sim.toPath unit closedK Δ absorb

/-- **At block stride one a lax simulation turns a macro certificate into a fine certificate**
(`unit_stride_certificate`): with `σ (k + 1) = σ k + 1`, a `Viability.Certificate R guardQ K`,
absorption `α Δ + ε ≤ Δ` and the margin of `lax_kernel_of_certificate`, the set
`certifiedSet K Δ` is a `Viability.Certificate P guardS`: inside `guardS` and closed under the
fine step. With `certifiedSet_start` it contains every start whose epoch and initial premises
(`epoch₀`, `init`) are those of `lax_kernel_of_certificate`. Proved as
`PathLaxSim.unit_stride_certificate` at `sim.toPath`: the margin is met at `sim.toPath.mid q 0 = q`,
by the excursion field at the empty trace, so `β_ge_id` is not used. -/
theorem unit_stride_certificate {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) (unit : ∀ k, σ (k + 1) = σ k + 1)
    {guardQ K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K)
    (Δ : Nat) (absorb : sim.α Δ + sim.ε ≤ Δ)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β Δ + sim.η → guardS u) :
    Viability.Certificate P guardS (sim.certifiedSet K Δ) :=
  PathLaxSim.unit_stride_certificate sim.toPath unit cert Δ absorb margin

end LaxSim

/-! ## The triangle core of vertical composition for path lax simulations -/

private theorem path_comp_distance {Q : Type u} (M : SlackDist Q) {x p y : Q} {b e ρ : Nat}
    (first : M.d x p ≤ e) (second : M.d p y ≤ b + ρ) :
    M.d x y ≤ b + (e + ρ) :=
  Nat.le_trans (M.tri x p y)
    (Nat.le_trans (Nat.add_le_add first second) (Nat.le_of_eq (Nat.add_left_comm e b ρ)))

/-- Compose at a strict fine stride from a step-preserved fine epoch and compatible starts.
Assume each full fine trace from an epoch start admits a middle trace of exactly the upper
block length, with directed error from the projected fine endpoint to the projected middle
endpoint at most `Bl`. Assume each proper fine prefix from such a start admits one middle trace
shorter than the upper block. For every `q` in `sim₂.EpochQ k`, its projected endpoint error
against the upper path, plus `X`, must bound the projected fine endpoint error against `mid`.
The composite keeps the upper gains and adds `Bl` and `X` to the boundary and excursion
slacks, respectively. -/
def PathLaxSim.compBound {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {Q₂ : Type u₂} {B₂ : Type v₂}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₂ : Nat → Nat} {M₂ : SlackDist Q₂}
    (sim₂ : PathLaxSim R₁ R₂ π₂ σ₂ M₂)
    (σ : Nat → Nat) (strict : Strict σ) (Epoch : Nat → S → Prop)
    (epoch_step : ∀ t s a s', Epoch t s → P.step s a s' → Epoch (t + 1) s')
    (start : ∀ k s, Epoch (σ k) s → sim₂.Epoch (σ₂ k) (π₁ s))
    (mid : Q₂ → Nat → Q₂) (Bl X : Nat)
    (bound_block : ∀ k s s' w, Epoch (σ k) s → w.length = σ (k + 1) - σ k → Trace P s w s' →
      ∃ w₁ q₁', w₁.length = σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧
        M₂.d (π₂ (π₁ s')) (π₂ q₁') ≤ Bl)
    (bound_ex : ∀ k s u w, Epoch (σ k) s → w.length < σ (k + 1) - σ k → Trace P s w u →
      ∃ w₁ q₁', w₁.length < σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧
        ∀ q, sim₂.EpochQ k q → M₂.d (π₂ (π₁ u)) (mid q w.length) ≤
          M₂.d (π₂ q₁') (sim₂.mid q w₁.length) + X) :
    PathLaxSim P R₂ (fun s => π₂ (π₁ s)) σ M₂ where
  strict := strict
  Epoch := Epoch
  EpochQ := sim₂.EpochQ
  epoch_step := epoch_step
  α := sim₂.α
  β := sim₂.β
  α_mono := sim₂.α_mono
  β_mono := sim₂.β_mono
  ε := sim₂.ε + Bl
  η := sim₂.η + X
  mid := mid
  sim_block k s q r w s' epS epQ d_le w_len tr :=
    match bound_block k s s' w epS w_len tr with
    | ⟨w₁, q₁', w₁_len, tr₁, d₁_le⟩ =>
      match sim₂.sim_block k (π₁ s) q r w₁ q₁' (start k s epS) epQ d_le w₁_len tr₁ with
      | ⟨b, q', step, epQ', d₂_le⟩ =>
        ⟨b, q', step, epQ',
          Nat.le_trans (M₂.tri (π₂ (π₁ s')) (π₂ q₁') q')
            (Nat.le_trans (Nat.add_le_add d₁_le d₂_le)
              (Nat.le_of_eq ((Nat.add_comm Bl (sim₂.α r + sim₂.ε)).trans
                (Nat.add_assoc (sim₂.α r) sim₂.ε Bl))))⟩
  excursion k s q r w u epS epQ d_le w_lt tr :=
    match bound_ex k s u w epS w_lt tr with
    | ⟨w₁, q₁', len, tr₁, bound⟩ =>
      Nat.le_trans (bound q epQ)
        (Nat.le_trans
          (Nat.add_le_add_right (sim₂.excursion k (π₁ s) q r w₁ q₁' (start k s epS) epQ d_le len tr₁) X)
          (Nat.le_of_eq (Nat.add_assoc _ _ _)))

/-- **Vertical composition through a projected middle endpoint.** Given an upper path
simulation `sim₂`, a strict fine stride and a step-preserved fine epoch, assume each fine
epoch start projects into the corresponding upper fine epoch. From such a start `s`, each
full fine block ending at `s'` must admit a middle trace from `π₁ s` of exactly the upper
block length, with `M₂.d (π₂ (π₁ s')) (π₂ q₁') ≤ Bl` at its endpoint `q₁'`. Each proper
fine prefix `w` ending at `u` must admit a middle trace `w₁` from `π₁ s` shorter than the
upper block, with `M₂.d (π₂ (π₁ u)) (π₂ q₁') ≤ Ex` and
`M₂.d (sim₂.mid q w₁.length) (mid q w.length) ≤ ρ` for every macro state `q`.
The composite uses `mid`, the upper gains and macro epochs, boundary slack `sim₂.ε + Bl`,
and excursion slack `sim₂.η + (Ex + ρ)`. The proof applies `PathLaxSim.compBound`, deriving
its excursion comparison by the triangle inequality through `π₂ q₁'` and `sim₂.mid q w₁.length`. -/
def PathLaxSim.compOf {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {Q₂ : Type u₂} {B₂ : Type v₂}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₂ : Nat → Nat} {M₂ : SlackDist Q₂}
    (sim₂ : PathLaxSim R₁ R₂ π₂ σ₂ M₂)
    (σ : Nat → Nat) (strict : Strict σ) (Epoch : Nat → S → Prop)
    (epoch_step : ∀ t s a s', Epoch t s → P.step s a s' → Epoch (t + 1) s')
    (start : ∀ k s, Epoch (σ k) s → sim₂.Epoch (σ₂ k) (π₁ s))
    (mid : Q₂ → Nat → Q₂) (Bl Ex ρ : Nat)
    (bound_block : ∀ k s s' w, Epoch (σ k) s → w.length = σ (k + 1) - σ k → Trace P s w s' →
      ∃ w₁ q₁', w₁.length = σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧
        M₂.d (π₂ (π₁ s')) (π₂ q₁') ≤ Bl)
    (bound_ex : ∀ k s u w, Epoch (σ k) s → w.length < σ (k + 1) - σ k → Trace P s w u →
      ∃ w₁ q₁', w₁.length < σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧
        (∀ q, M₂.d (sim₂.mid q w₁.length) (mid q w.length) ≤ ρ) ∧ M₂.d (π₂ (π₁ u)) (π₂ q₁') ≤ Ex) :
    PathLaxSim P R₂ (fun s => π₂ (π₁ s)) σ M₂ :=
  sim₂.compBound σ strict Epoch epoch_step start mid Bl (Ex + ρ) bound_block
    (fun k s u w ep lt tr =>
      match bound_ex k s u w ep lt tr with
      | ⟨w₁, q₁', len, tr₁, place, endpoint⟩ =>
        ⟨w₁, q₁', len, tr₁, fun q _ => path_comp_distance M₂ endpoint
          (Nat.le_trans (M₂.tri _ (sim₂.mid q w₁.length) _)
            (Nat.add_le_add_left (place q) _))⟩)

private def PathLaxSim.toLax {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : PathLaxSim P R π σ M)
    (proj : ∀ k s, sim.Epoch (σ k) s → sim.EpochQ k (π s))
    (ge : ∀ r, r ≤ sim.β r) (constant : ∀ q i, sim.mid q i = q) :
    LaxSim P R π σ M where
  strict := sim.strict
  Epoch := sim.Epoch
  EpochQ := sim.EpochQ
  epoch_step := sim.epoch_step
  epoch_proj := proj
  α := sim.α
  β := sim.β
  α_mono := sim.α_mono
  β_mono := sim.β_mono
  β_ge_id := ge
  ε := sim.ε
  η := sim.η
  sim_block := sim.sim_block
  excursion k s q r w u es eq d len tr :=
    (constant q w.length) ▸ sim.excursion k s q r w u es eq d len tr

/-! ## Vertical composition along multi-scale towers -/

namespace LaxSim

private theorem run_window_length {S : Type u} {A : Type v} {P : Process S A} (r : Run P) :
    ∀ n k, (r.window n k).length = k
  | _, 0 => rfl
  | n, k + 1 => congrArg Nat.succ (run_window_length r (n + 1) k)

/-- Finite-horizon linear-drift transfer stated directly along a `Run P`. -/
theorem keptFor_linear_run {S : Type u} {A : Type v} {Q : Type w} {B : Type z}
    {P : Process S A} {R : Process Q B} {π : S → Q} {σ : Nat → Nat} {M : SlackDist Q}
    (sim : LaxSim P R π σ M) (lin : sim.α = id)
    {guardQ : Q → Prop} {K : Q → Prop} {guardS : S → Prop}
    (cert : Viability.Certificate R guardQ K)
    (N : Nat) (hN : 0 < N)
    (margin : ∀ q u, guardQ q → M.d (π u) q ≤ sim.β ((N - 1) * sim.ε) + sim.η → guardS u)
    (r : Run P) (epoch₀ : sim.Epoch (σ 0) (r.state 0)) (init : K (π (r.state 0))) :
    ∀ n, n < σ N - σ 0 → guardS (r.state n) := fun n lt =>
  lax_keptFor_linear sim lin cert N hN margin epoch₀ init (r.window 0 n) (r.state n)
    ((run_window_length r 0 n).symm ▸ lt)
    (Eq.subst (motive := fun k => Trace P (r.state 0) (r.window 0 n) (r.state k))
      (Nat.zero_add n) (r.window_trace n 0))

/-- Construct the block-start simulation used by `compAdditive` from compatible epochs and
supplied lower block and excursion bounds, pushed through the upper projection modulus. -/
private def compOf {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {Q₂ : Type u₂} {B₂ : Type v₂}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : LaxSim P R₁ π₁ σ₁ M₁) (sim₂ : LaxSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ j q₁, sim₁.EpochQ j q₁ → sim₂.Epoch j q₁)
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δblock Δex : Nat)
    (bound_block : ∀ k s s' w,
      sim₁.Epoch (σ₁ (σ₂ k)) s → w.length = σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k) → Trace P s w s' →
      ∃ w₁ q₁', w₁.length = σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧ M₁.d (π₁ s') q₁' ≤ Δblock)
    (bound_ex : ∀ k s u w₁,
      sim₁.Epoch (σ₁ (σ₂ k)) s → w₁.length < σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k) → Trace P s w₁ u →
      ∃ w₁' q₁', w₁'.length < σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁' q₁' ∧ M₁.d (π₁ u) q₁' ≤ Δex) :
    LaxSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂ :=
  let path := PathLaxSim.compOf sim₂.toPath (fun k => σ₁ (σ₂ k)) (sim₁.strict.comp sim₂.strict) sim₁.Epoch
      sim₁.epoch_step (fun k s ep => epoch_compat (σ₂ k) (π₁ s) (sim₁.epoch_proj (σ₂ k) s ep))
      (fun q _ => q) (μ₂ Δblock) (μ₂ Δex) 0
      (fun k s s' w epS w_len tr =>
        match bound_block k s s' w epS w_len tr with
        | ⟨w₁, q₁', w₁_len, tr₁, d₁_le⟩ =>
          ⟨w₁, q₁', w₁_len, tr₁, Nat.le_trans (lip₂ (π₁ s') q₁') (μ₂_mono d₁_le)⟩)
      (fun k s u w epS w_lt tr =>
        match bound_ex k s u w epS w_lt tr with
        | ⟨w₁', q₁', w₁'_lt, tr₁, d₁_le⟩ =>
          ⟨w₁', q₁', w₁'_lt, tr₁, fun q => Nat.le_of_eq (M₂.refl q),
            Nat.le_trans (lip₂ (π₁ u) q₁') (μ₂_mono d₁_le)⟩)
  path.toLax (fun k s ep => sim₂.epoch_proj k (π₁ s)
    (epoch_compat (σ₂ k) (π₁ s) (sim₁.epoch_proj (σ₂ k) s ep))) sim₂.β_ge_id (fun _ _ => rfl)

end LaxSim

/-- For a fine prefix strictly inside an upper block starting in both lower epochs, obtain a
middle trace over the completed lower blocks and a fine trace of the residual length to the
prefix endpoint. The residual length is strictly less than the next lower block length.
At that lower boundary the returned states satisfy their epochs, with directed reading error
bounded by the iterated boundary slack from zero. -/
private theorem PathLaxSim.macro_excursion_split {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {P : Process S A} {R₁ : Process Q₁ B₁}
    {π₁ : S → Q₁} {σ₁ σ₂ : Nat → Nat} {M₁ : SlackDist Q₁}
    (sim₁ : PathLaxSim P R₁ π₁ σ₁ M₁) (strict₂ : Strict σ₂)
    {k : Nat} {s u : S} {w₁ : List A}
    (epS : sim₁.Epoch (σ₁ (σ₂ k)) s)
    (epStart : sim₁.EpochQ (σ₂ k) (π₁ s))
    (w₁_lt : w₁.length < σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k))
    (tr : Trace P s w₁ u) :
    ∃ (i : Nat) (s_i : S) (w_rem : List A) (w₁' : List B₁) (q₁' : Q₁),
      i < σ₂ (k + 1) - σ₂ k ∧
      w₁'.length = i ∧
      Trace R₁ (π₁ s) w₁' q₁' ∧
      w_rem.length + (σ₁ (σ₂ k + i) - σ₁ (σ₂ k)) = w₁.length ∧
      w_rem.length < σ₁ (σ₂ k + i + 1) - σ₁ (σ₂ k + i) ∧
      Trace P s_i w_rem u ∧
      sim₁.Epoch (σ₁ (σ₂ k + i)) s_i ∧
      sim₁.EpochQ (σ₂ k + i) q₁' ∧
      M₁.d (π₁ s_i) q₁' ≤ LaxSim.slack sim₁.α sim₁.ε i 0 := by
  have hk_lt_k1 : σ₂ k < σ₂ (k + 1) := strict₂ k
  have hσ_le : σ₁ (σ₂ k) ≤ σ₁ (σ₂ (k + 1)) := strict_mono_le sim₁.strict (Nat.le_of_lt hk_lt_k1)
  have h_pos_le : σ₁ 0 ≤ σ₁ (σ₂ k) + w₁.length :=
    Nat.le_trans (strict_mono_le sim₁.strict (Nat.zero_le (σ₂ k))) (Nat.le_add_right _ _)
  obtain ⟨j, hj_le, hj_lt⟩ := block_of_strict sim₁.strict h_pos_le
  have h_tot_lt : σ₁ (σ₂ k) + w₁.length < σ₁ (σ₂ (k + 1)) :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left w₁_lt (σ₁ (σ₂ k))) (Nat.le_of_eq (add_sub_of_le hσ_le))
  have h_σk_le_j : σ₂ k ≤ j :=
    Nat.le_of_lt_succ (strict_lt_of_lt sim₁.strict (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj_lt))
  have h_j_lt_σk1 : j < σ₂ (k + 1) :=
    strict_lt_of_lt sim₁.strict (Nat.lt_of_le_of_lt hj_le h_tot_lt)
  obtain ⟨i, hi_eq⟩ := le_dest h_σk_le_j
  have hi_lt : i < σ₂ (k + 1) - σ₂ k :=
    Naturals.lt_of_add_lt_add_left (k := σ₂ k)
      (Nat.lt_of_lt_of_le (hi_eq ▸ h_j_lt_σk1)
        (Nat.le_of_eq (add_sub_of_le (Nat.le_of_lt hk_lt_k1)).symm))
  have h_base_le : σ₁ (σ₂ k) ≤ σ₁ (σ₂ k + i) :=
    strict_mono_le sim₁.strict (Nat.le_add_right _ _)
  have h_len_ge : σ₁ (σ₂ k + i) - σ₁ (σ₂ k) ≤ w₁.length :=
    Naturals.sub_le_of_le_add (hi_eq ▸ hj_le)
  have hd0 : M₁.d (π₁ s) (π₁ s) ≤ 0 := Nat.le_of_eq (M₁.refl (π₁ s))
  obtain ⟨s_i, w_rem, w₁', q₁', rem_eq, w₁'_len, tr₁, tr_rem, epSi, epQ₁, d_i⟩ :=
    sim₁.advance_blocks i (σ₂ k) epS epStart hd0 h_len_ge tr
  have hj_lt' : σ₁ (σ₂ k) + w₁.length < σ₁ (σ₂ k + i + 1) := hi_eq ▸ hj_lt
  have h_rem_lt : w_rem.length < σ₁ (σ₂ k + i + 1) - σ₁ (σ₂ k + i) := by
    apply Naturals.lt_of_add_lt_add_left (k := σ₁ (σ₂ k + i))
    have eq1 : σ₁ (σ₂ k + i) + w_rem.length = σ₁ (σ₂ k) + w₁.length := by
      calc σ₁ (σ₂ k + i) + w_rem.length
          = (σ₁ (σ₂ k) + (σ₁ (σ₂ k + i) - σ₁ (σ₂ k))) + w_rem.length :=
              congrArg (· + w_rem.length) (add_sub_of_le h_base_le).symm
        _ = σ₁ (σ₂ k) + ((σ₁ (σ₂ k + i) - σ₁ (σ₂ k)) + w_rem.length) := Nat.add_assoc _ _ _
        _ = σ₁ (σ₂ k) + (w_rem.length + (σ₁ (σ₂ k + i) - σ₁ (σ₂ k))) :=
              congrArg (σ₁ (σ₂ k) + ·) (Nat.add_comm _ _)
        _ = σ₁ (σ₂ k) + w₁.length := congrArg (σ₁ (σ₂ k) + ·) rem_eq
    rw [eq1]
    exact Nat.lt_of_lt_of_le hj_lt'
      (Nat.le_of_eq (add_sub_of_le (Nat.le_of_lt (sim₁.strict (σ₂ k + i)))).symm)
  exact ⟨i, s_i, w_rem, w₁', q₁', hi_lt, w₁'_len, tr₁, rem_eq, h_rem_lt, tr_rem, epSi, epQ₁,
    d_i⟩

/-- A full upper block starting in both lower epochs has a middle trace of the required
length with endpoint error bounded by the lower boundary slack iterated from zero. -/
private theorem PathLaxSim.macro_block_bound {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {P : Process S A} {R₁ : Process Q₁ B₁}
    {π₁ : S → Q₁} {σ₁ σ₂ : Nat → Nat} {M₁ : SlackDist Q₁}
    (sim₁ : PathLaxSim P R₁ π₁ σ₁ M₁) (strict₂ : Strict σ₂) :
    ∀ k s s' w,
      sim₁.Epoch (σ₁ (σ₂ k)) s → sim₁.EpochQ (σ₂ k) (π₁ s) →
      w.length = σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k) → Trace P s w s' →
      ∃ w₁ q₁', w₁.length = σ₂ (k + 1) - σ₂ k ∧ Trace R₁ (π₁ s) w₁ q₁' ∧ M₁.d (π₁ s') q₁' ≤
        LaxSim.slack sim₁.α sim₁.ε (σ₂ (k + 1) - σ₂ k) 0 :=
  fun k s s' w epS epStart w_len tr =>
    let m := σ₂ (k + 1) - σ₂ k
    have hm_eq : σ₂ k + m = σ₂ (k + 1) := add_sub_of_le (Nat.le_of_lt (strict₂ k))
    have h_len_ge : σ₁ (σ₂ k + m) - σ₁ (σ₂ k) ≤ w.length :=
      Nat.le_of_eq ((congrArg (fun x => σ₁ x - σ₁ (σ₂ k)) hm_eq).trans w_len.symm)
    have hd0 : M₁.d (π₁ s) (π₁ s) ≤ 0 := Nat.le_of_eq (M₁.refl (π₁ s))
    match sim₁.advance_blocks m (σ₂ k) epS epStart hd0 h_len_ge tr with
    | ⟨u, w_rem, w₁, q₁', rem_eq, w₁_len, tr₁, tr_rem, _, _, d_m⟩ =>
      have h_rem_zero : w_rem.length = 0 := by
        apply add_right_cancel (σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k))
        have h1 : w_rem.length + (σ₁ (σ₂ (k + 1)) - σ₁ (σ₂ k)) = w.length := by
          rw [← hm_eq]
          exact rem_eq
        rw [h1, w_len, Nat.zero_add]
      match w_rem, h_rem_zero, tr_rem with
      | [], _, .nil _ =>
        ⟨w₁, q₁', w₁_len, tr₁, d_m⟩

/-- Compose two path simulations on the composed stride. At each upper block start,
`start₁` takes a fine state `s` satisfying `sim₁.Epoch (σ₁ (σ₂ k)) s` and places its
reading `π₁ s` in `sim₁.EpochQ (σ₂ k)`. Assume lower macro epochs imply upper fine epochs,
the monotone modulus `μ₂` bounds the upper projection, and the lower boundary absorbs at `Δ₁`.
For every in-block pair of offsets `j, i'` and independently chosen states `q₁, q`,
`transport` bounds the directed distance from `π₂ (sim₁.mid q₁ i')` to the composite path
from `q` at fine offset `i' + (σ₁ (σ₂ k + j) - σ₁ (σ₂ k))` by
`M₂.d (π₂ q₁) (sim₂.mid q j) + ρ`. The composite keeps the upper gains. Its boundary slack
is `sim₂.ε + μ₂ Δ₁` and its excursion slack is `sim₂.η + (μ₂ (sim₁.β Δ₁ + sim₁.η) + ρ)`. -/
def PathLaxSim.compTransport {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {Q₂ : Type u₂} {B₂ : Type v₂}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : PathLaxSim P R₁ π₁ σ₁ M₁) (sim₂ : PathLaxSim R₁ R₂ π₂ σ₂ M₂)
    (start₁ : ∀ k s, sim₁.Epoch (σ₁ (σ₂ k)) s → sim₁.EpochQ (σ₂ k) (π₁ s))
    (epoch_compat : ∀ j q₁, sim₁.EpochQ j q₁ → sim₂.Epoch j q₁)
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁)
    (mid : Q₂ → Nat → Q₂) (ρ : Nat)
    (transport : ∀ k j i' q₁ q, j < σ₂ (k + 1) - σ₂ k →
      i' < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k + j) →
      M₂.d (π₂ (sim₁.mid q₁ i')) (mid q (i' + (σ₁ (σ₂ k + j) - σ₁ (σ₂ k)))) ≤
        M₂.d (π₂ q₁) (sim₂.mid q j) + ρ) :
    PathLaxSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂ :=
  sim₂.compBound (fun k => σ₁ (σ₂ k)) (sim₁.strict.comp sim₂.strict) sim₁.Epoch sim₁.epoch_step
    (fun k s ep => epoch_compat _ _ (start₁ k s ep)) mid (μ₂ Δ₁) (μ₂ (sim₁.β Δ₁ + sim₁.η) + ρ)
    (fun k s t w es len tr =>
      match sim₁.macro_block_bound sim₂.strict k s t w es (start₁ k s es) len tr with
      | ⟨bs, x, hbs, tx, dx⟩ =>
        have radius := LaxSim.slack_le_of_absorb sim₁.α_mono absorb₁ bs.length 0 (Nat.zero_le Δ₁)
        ⟨bs, x, hbs, tx, Nat.le_trans (lip₂ _ _) (μ₂_mono (Nat.le_trans dx (hbs ▸ radius)))⟩)
    (fun k s u w es lt tr =>
      match sim₁.macro_excursion_split sim₂.strict es (start₁ k s es) lt tr with
      | ⟨j, t, wr, bs, x, hj, hbs, tx, offset, hr, remTrace, et, ex, dx⟩ =>
        have atGrid := Nat.le_trans dx (LaxSim.slack_le_of_absorb sim₁.α_mono absorb₁ j 0 (Nat.zero_le Δ₁))
        have atPath := sim₁.excursion _ t x Δ₁ wr u et ex atGrid hr remTrace
        ⟨bs, x, hbs ▸ hj, tx, fun q _ => by
          apply path_comp_distance M₂ (Nat.le_trans (lip₂ _ _) (μ₂_mono atPath))
          exact offset ▸ hbs.symm ▸ transport k j wr.length x q hj hr⟩)

namespace LaxSim

/-- **Vertical composition with a path upper level.** A block-start lower lax simulation
`sim₁ : LaxSim P R₁ π₁ σ₁ M₁` under a path upper lax simulation `sim₂ : PathLaxSim R₁ R₂ π₂ σ₂ M₂`
gives a path lax simulation `PathLaxSim P R₂ (π₂ ∘ π₁) (σ₁ ∘ σ₂) M₂` measured against a given
macro path `mid`, under `comp`'s premises (`epoch_compat`, a monotone Lipschitz modulus `μ₂`,
`sim₁.α Δ₁ + sim₁.ε ≤ Δ₁`) and a placement premise: for every macro state `q`, whenever a fine offset
`i` inside macro block `k` lies between the `j`-th and `(j + 1)`-th scale-1 block boundaries of
that block, `M₂.d (sim₂.mid q j) (mid q i) ≤ ρ` (`place`). This placement bound and the
triangle inequality give the transport inequality for `PathLaxSim.compTransport`. The boundary
slack is `sim₂.ε + μ₂ Δ₁` and the excursion slack is `sim₂.η + (μ₂ (sim₁.β Δ₁ + sim₁.η) + ρ)`. `LaxSim.comp` is its case at the constant path with `ρ = 0`
(`LaxSim.comp_toPath`). -/
def compPath {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {Q₂ : Type u₂} {B₂ : Type v₂}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : LaxSim P R₁ π₁ σ₁ M₁) (sim₂ : PathLaxSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ j q₁, sim₁.EpochQ j q₁ → sim₂.Epoch j q₁)
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁)
    (mid : Q₂ → Nat → Q₂) (ρ : Nat)
    (place : ∀ k j i q, j < σ₂ (k + 1) - σ₂ k →
      σ₁ (σ₂ k + j) - σ₁ (σ₂ k) ≤ i → i < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k) →
      M₂.d (sim₂.mid q j) (mid q i) ≤ ρ) :
    PathLaxSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂ :=
  sim₁.toPath.compTransport sim₂ (fun k => sim₁.epoch_proj (σ₂ k)) epoch_compat μ₂ μ₂_mono lip₂
    Δ₁ absorb₁ mid ρ (fun k j i' x q hj hi => by
      let offset := σ₁ (σ₂ k + j) - σ₁ (σ₂ k)
      have lower : offset ≤ i' + offset := Nat.le_add_left _ _
      have upper : i' + offset < σ₁ (σ₂ k + j + 1) - σ₁ (σ₂ k) :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi offset)
          (Nat.le_of_eq (CoreHelpers.sub_sub_cancel_mono
            (strict_mono_le sim₁.strict (Nat.le_add_right _ _)) (Nat.le_of_lt (sim₁.strict _))))
      exact Nat.le_trans (M₂.tri (π₂ x) (sim₂.mid q j) _)
        (Nat.add_le_add_left (place k j _ q hj lower upper) _))

/-- Compose two block-start simulations with compatible epochs and a monotone modulus
bounding the upper projection when the lower boundary absorbs at `Δ₁`
(`sim₁.α Δ₁ + sim₁.ε ≤ Δ₁`). -/
def comp {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {Q₂ : Type u₂} {B₂ : Type v₂}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : LaxSim P R₁ π₁ σ₁ M₁) (sim₂ : LaxSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ j q₁, sim₁.EpochQ j q₁ → sim₂.Epoch j q₁)
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁) :
    LaxSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂ :=
  let path := sim₁.compPath sim₂.toPath epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁ (fun q _ => q) 0
    (fun _ _ _ q _ _ _ => Nat.le_of_eq (M₂.refl q))
  path.toLax (fun k s ep => sim₂.epoch_proj k (π₁ s)
    (epoch_compat (σ₂ k) (π₁ s) (sim₁.epoch_proj (σ₂ k) s ep))) sim₂.β_ge_id (fun _ _ => rfl)

/-- `LaxSim.comp`, read as a path lax simulation, is `LaxSim.compPath` at `sim₂.toPath`, the
constant path `mid q _ := q` and `ρ = 0`, by `rfl`. -/
theorem comp_toPath {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {Q₂ : Type u₂} {B₂ : Type v₂}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : LaxSim P R₁ π₁ σ₁ M₁) (sim₂ : LaxSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ j q₁, sim₁.EpochQ j q₁ → sim₂.Epoch j q₁)
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (Δ₁ : Nat) (absorb₁ : sim₁.α Δ₁ + sim₁.ε ≤ Δ₁) :
    (LaxSim.comp sim₁ sim₂ epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁).toPath =
      LaxSim.compPath sim₁ sim₂.toPath epoch_compat μ₂ μ₂_mono lip₂ Δ₁ absorb₁ (fun q _ => q) 0
        (fun _ _ _ q _ _ _ => Nat.le_of_eq (M₂.refl q)) := rfl

/-- **Vertical composition — bounded-stride additive scale-1 mode**:
    given compatible epochs, a monotone modulus bounding the upper projection,
    `sim₁.α = id` and `∀ k, σ₂ (k + 1) - σ₂ k ≤ Mstride`, gives
    `ε := sim₂.ε + μ₂ (Mstride * sim₁.ε)` and the excursion slack
    `η := sim₂.η + μ₂ (sim₁.β ((Mstride - 1) * sim₁.ε) + sim₁.η)`. -/
def compAdditive {S : Type u} {A : Type v} {Q₁ : Type w} {B₁ : Type z}
    {Q₂ : Type u₂} {B₂ : Type v₂}
    {P : Process S A} {R₁ : Process Q₁ B₁} {R₂ : Process Q₂ B₂}
    {π₁ : S → Q₁} {π₂ : Q₁ → Q₂} {σ₁ σ₂ : Nat → Nat}
    {M₁ : SlackDist Q₁} {M₂ : SlackDist Q₂}
    (sim₁ : LaxSim P R₁ π₁ σ₁ M₁) (sim₂ : LaxSim R₁ R₂ π₂ σ₂ M₂)
    (epoch_compat : ∀ j q₁, sim₁.EpochQ j q₁ → sim₂.Epoch j q₁)
    (μ₂ : Nat → Nat) (μ₂_mono : ∀ {a b}, a ≤ b → μ₂ a ≤ μ₂ b)
    (lip₂ : ∀ x y, M₂.d (π₂ x) (π₂ y) ≤ μ₂ (M₁.d x y))
    (lin₁ : sim₁.α = id) (Mstride : Nat)
    (stride_bound : ∀ k, σ₂ (k + 1) - σ₂ k ≤ Mstride) :
    LaxSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂ :=
  have hM_pos : 0 < Mstride :=
    Nat.lt_of_lt_of_le (SupportGated.sub_pos_of_lt (sim₂.strict 0)) (stride_bound 0)
  compOf sim₁ sim₂ epoch_compat μ₂ μ₂_mono lip₂
    (Mstride * sim₁.ε) (sim₁.β ((Mstride - 1) * sim₁.ε) + sim₁.η)
    (fun k s s' w es len tr =>
      match sim₁.toPath.macro_block_bound sim₂.strict k s s' w es (sim₁.epoch_proj _ s es) len tr with
      | ⟨bs, x, hbs, tx, dx⟩ =>
        have linear : slack sim₁.α sim₁.ε (σ₂ (k + 1) - σ₂ k) 0 = (σ₂ (k + 1) - σ₂ k) * sim₁.ε := by
          rw [lin₁, slack_id, Nat.zero_add]
        ⟨bs, x, hbs, tx, Nat.le_trans dx
          (Nat.le_trans (Nat.le_of_eq linear) (Nat.mul_le_mul_right _ (stride_bound k)))⟩)
    (fun k s u w₁ epS w₁_lt tr =>
      match sim₁.toPath.macro_excursion_split sim₂.strict epS (sim₁.epoch_proj _ s epS) w₁_lt tr with
      | ⟨i, s_i, w_rem, w₁', q₁', hi_lt, w₁'_len, tr₁, _, h_rem_lt, tr_rem, epSi, epQ₁, d_i⟩ =>
        have hi_lt_M : i < Mstride := Nat.lt_of_lt_of_le hi_lt (stride_bound k)
        have hi_le_M1 : i ≤ Mstride - 1 := by
          match Mstride, hM_pos, hi_lt_M with
          | m + 1, _, hlt => exact Nat.le_of_lt_succ hlt
        have d_i_lin : M₁.d (π₁ s_i) q₁' ≤ i * sim₁.ε := by
          have h_sl : slack sim₁.α sim₁.ε i 0 = i * sim₁.ε := by
            rw [lin₁, slack_id, Nat.zero_add]
          exact h_sl ▸ d_i
        have d_ex := sim₁.excursion (σ₂ k + i) s_i q₁' (i * sim₁.ε) w_rem u epSi epQ₁
          d_i_lin h_rem_lt tr_rem
        ⟨w₁', q₁', w₁'_len ▸ hi_lt, tr₁,
          Nat.le_trans d_ex
            (Nat.add_le_add_right (sim₁.β_mono (Nat.mul_le_mul_right sim₁.ε hi_le_M1)) sim₁.η)⟩)

end LaxSim

/-! ## Constructive coarse-index lookup (shared with `MultiScaleTowerBridge` & `CausalAbstraction`) -/

/-- `coarsenAux σ t n` returns the largest `k ≤ n` satisfying `σ k ≤ t`,
or `0` if no such index exists. -/
def coarsenAux (σ : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if σ (k + 1) ≤ t then k + 1 else coarsenAux σ t k

def coarsenIndex (σ : Nat → Nat) (t : Nat) : Nat := coarsenAux σ t t

private theorem coarsenAux_eq {σ : Nat → Nat} (strict : Strict σ) {k t : Nat}
    (hle : σ k ≤ t) (hlt : t < σ (k + 1)) : ∀ n, k ≤ n → coarsenAux σ t n = k
  | 0, hk => (Nat.le_zero.mp hk).symm ▸ rfl
  | n + 1, hk =>
    match Nat.eq_or_lt_of_le hk with
    | .inl eq => by
      subst eq
      change (if σ (n + 1) ≤ t then n + 1 else coarsenAux σ t n) = n + 1
      exact CoreHelpers.ite_pos' hle
    | .inr lt => by
      have hk_le : k + 1 ≤ n + 1 := lt
      have hgt : t < σ (n + 1) := Nat.lt_of_lt_of_le hlt (strict_mono_le strict hk_le)
      change (if σ (n + 1) ≤ t then n + 1 else coarsenAux σ t n) = k
      rw [CoreHelpers.ite_neg' (Nat.not_le_of_gt hgt)]
      exact coarsenAux_eq strict hle hlt n (Nat.le_of_lt_succ lt)

theorem coarsenIndex_eq {σ : Nat → Nat} (strict : Strict σ) {k t : Nat}
    (hle : σ k ≤ t) (hlt : t < σ (k + 1)) : coarsenIndex σ t = k :=
  coarsenAux_eq strict hle hlt t (Nat.le_trans (strict.le_self k) hle)

theorem coarsenIndex_sample {σ : Nat → Nat} (strict : Strict σ) (k : Nat) :
    coarsenIndex σ (σ k) = k :=
  coarsenIndex_eq strict (Nat.le_refl _) (strict k)

-- `Becoming.Tower` adapters (`LaxSim.TowerSimPack`, `LaxSim.towerSim`, `Tower.flow_once`,
-- `Tower.uptake_sample`, `Tower.uptake_reads`, `towerProcess`, `towerLevelSim`,
-- `towerFlowSimPack`, `towerDirectLaxSim`, `tower_kernel_transfer`) live in
-- `Becoming.MultiScaleTowerBridge` under their exact `Becoming.*` FQNs.

/-! ## Concrete two-scale witness (`WitnessTwoScale`) -/

namespace WitnessTwoScale

/-! ### Arithmetic helpers for `div 2`, `mod 2`, `mod 4`, and `damp` -/

private theorem div2_add2 (n : Nat) : (n + 2) / 2 = n / 2 + 1 := CoreHelpers.div_add_self 2 (Nat.succ_pos 1) n

private theorem mod2_add2 (n : Nat) : (n + 2) % 2 = n % 2 := CoreHelpers.mod_add_self 2 (Nat.succ_pos 1) n

private theorem mod4_add4 (n : Nat) : (n + 4) % 4 = n % 4 := CoreHelpers.mod_add_self 4 (Nat.succ_pos 3) n

private theorem div2_rem : ∀ n : Nat, ∃ q r, n = 2 * q + r ∧ r < 2
  | 0 => ⟨0, 0, rfl, Nat.succ_pos 1⟩
  | 1 => ⟨0, 1, rfl, Nat.lt_succ_self 1⟩
  | n + 2 =>
    match div2_rem n with
    | ⟨q, r, eq, lt⟩ =>
      ⟨q + 1, r, by
        rw [Nat.mul_succ, Nat.add_right_comm (2 * q) 2 r, ← eq], lt⟩

private theorem div4_rem : ∀ n : Nat, ∃ q r, n = 4 * q + r ∧ r < 4
  | 0 => ⟨0, 0, rfl, by decide⟩
  | 1 => ⟨0, 1, rfl, by decide⟩
  | 2 => ⟨0, 2, rfl, by decide⟩
  | 3 => ⟨0, 3, rfl, by decide⟩
  | n + 4 =>
    match div4_rem n with
    | ⟨q, r, eq, lt⟩ =>
      ⟨q + 1, r, by
        rw [Nat.mul_succ, Nat.add_right_comm (4 * q) 4 r, ← eq], lt⟩

private theorem div2_of_two_mul_add {r : Nat} (hr : r < 2) : ∀ q, (2 * q + r) / 2 = q
  | 0 =>
    match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, hr => absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  | q + 1 => by
    rw [Nat.mul_succ, Nat.add_right_comm (2 * q) 2 r, div2_add2, div2_of_two_mul_add hr q]

private theorem mod2_of_two_mul_add {r : Nat} (hr : r < 2) : ∀ q, (2 * q + r) % 2 = r
  | 0 =>
    match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, hr => absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  | q + 1 => by
    rw [Nat.mul_succ, Nat.add_right_comm (2 * q) 2 r, mod2_add2, mod2_of_two_mul_add hr q]

private theorem mod4_of_four_mul_add {r : Nat} (hr : r < 4) : ∀ q, (4 * q + r) % 4 = r
  | 0 =>
    match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | _ + 4, hr => absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 4 _))
  | q + 1 => by
    rw [Nat.mul_succ, Nat.add_right_comm (4 * q) 4 r, mod4_add4, mod4_of_four_mul_add hr q]

private theorem div2_of_four_mul_add (r : Nat) : ∀ q, (4 * q + r) / 2 = 2 * q + r / 2
  | 0 => (Nat.zero_add r).symm ▸ (Nat.zero_add (r / 2)).symm
  | q + 1 => by
    rw [Nat.mul_succ, Nat.add_right_comm (4 * q) 4 r]
    show (4 * q + r + 2 + 2) / 2 = 2 * (q + 1) + r / 2
    rw [div2_add2, div2_add2, div2_of_four_mul_add r q, Nat.mul_succ, Nat.add_right_comm (2 * q) (r / 2) 2]

private theorem div2_mono {a b : Nat} (le : a ≤ b) : a / 2 ≤ b / 2 := by
  obtain ⟨qa, ra, ha, hra⟩ := div2_rem a
  obtain ⟨qb, rb, hb, hrb⟩ := div2_rem b
  rw [ha, hb, div2_of_two_mul_add hra qa, div2_of_two_mul_add hrb qb]
  match Nat.lt_or_ge qb qa with
  | .inr ge => exact ge
  | .inl lt =>
    have h1 : 2 * qb + rb < 2 * qa + ra := by
      have hqb1 : qb + 1 ≤ qa := lt
      have hrb1 : rb ≤ 1 := Nat.le_of_lt_succ hrb
      have hmul : 2 * qb + 2 ≤ 2 * qa := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left 2 hqb1
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left hrb1 (2 * qb))
        (Nat.add_lt_add_left (by decide : 1 < 2) (2 * qb)))
        (Nat.le_trans hmul (Nat.le_add_right _ _))
    exact absurd (ha ▸ hb ▸ le) (Nat.not_le_of_gt h1)

private theorem div2_add_le (u d : Nat) : (u + d) / 2 ≤ u / 2 + (d + 1) / 2 := by
  obtain ⟨qu, ru, hu, hru⟩ := div2_rem u
  obtain ⟨qd, rd, hd, hrd⟩ := div2_rem d
  rw [hu, hd, div2_of_two_mul_add hru qu]
  have sum_eq : 2 * qu + ru + (2 * qd + rd) = 2 * (qu + qd) + (ru + rd) := by
    rw [Nat.left_distrib 2 qu qd, Nat.add_assoc (2 * qu) ru _,
      Nat.add_left_comm ru (2 * qd) rd, ← Nat.add_assoc]
  rw [sum_eq]
  match ru, hru, rd, hrd with
  | 0, _, 0, _ =>
    rw [div2_of_two_mul_add (by decide : 0 < 2) (qu + qd),
      div2_of_two_mul_add (by decide : 1 < 2) qd]
    exact Nat.le_refl _
  | 0, _, 1, _ =>
    rw [div2_of_two_mul_add (by decide : 1 < 2) (qu + qd)]
    have h2 : (2 * qd + 1 + 1) / 2 = qd + 1 := by
      rw [Nat.add_assoc, ← Nat.mul_succ]
      exact div2_of_two_mul_add (by decide : 0 < 2) (qd + 1)
    rw [h2]
    exact Nat.le_succ _
  | 1, _, 0, _ =>
    rw [div2_of_two_mul_add (by decide : 1 < 2) (qu + qd),
      div2_of_two_mul_add (by decide : 1 < 2) qd]
    exact Nat.le_refl _
  | 1, _, 1, _ =>
    have h1 : (2 * (qu + qd) + (1 + 1)) / 2 = qu + qd + 1 := by
      rw [← Nat.mul_succ]
      exact div2_of_two_mul_add (by decide : 0 < 2) (qu + qd + 1)
    have h2 : (2 * qd + 1 + 1) / 2 = qd + 1 := by
      rw [Nat.add_assoc, ← Nat.mul_succ]
      exact div2_of_two_mul_add (by decide : 0 < 2) (qd + 1)
    rw [h1, h2, Nat.add_assoc]
    exact Nat.le_refl _
  | _ + 2, h, _, _ => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  | _, _, _ + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 _))

private theorem add_div2_le (a b : Nat) : a / 2 + b / 2 ≤ (a + b) / 2 := by
  obtain ⟨qa, ra, ha, hra⟩ := div2_rem a
  obtain ⟨qb, rb, hb, hrb⟩ := div2_rem b
  rw [ha, hb, div2_of_two_mul_add hra qa, div2_of_two_mul_add hrb qb]
  have le_sum : 2 * (qa + qb) ≤ 2 * qa + ra + (2 * qb + rb) := by
    rw [Nat.left_distrib 2 qa qb]
    exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hq : qa + qb = (2 * (qa + qb)) / 2 :=
    (div2_of_two_mul_add (by decide : 0 < 2) (qa + qb)).symm
  exact hq ▸ div2_mono le_sum

private theorem sub_div2_le_half {a b : Nat} (le : b ≤ a) : a / 2 - b / 2 ≤ (a - b + 1) / 2 := by
  have ha : a = b + (a - b) := (add_sub_of_le le).symm
  have h1 : a / 2 ≤ b / 2 + (a - b + 1) / 2 :=
    Nat.le_trans (Nat.le_of_eq (congrArg (· / 2) ha)) (div2_add_le b (a - b))
  exact Naturals.sub_le_of_le_add h1

private theorem succ_div2_le_self : ∀ d : Nat, 0 < d → (d + 1) / 2 ≤ d
  | 0, pos => absurd pos (Nat.lt_irrefl 0)
  | d, pos => by
    obtain ⟨q, r, eq, hr⟩ := div2_rem d
    match r, hr with
    | 0, _ =>
      match q with
      | 0 => exact absurd (eq ▸ pos : 0 < 2 * 0 + 0) (Nat.lt_irrefl 0)
      | q' + 1 =>
        rw [eq, Nat.add_zero]
        rw [div2_of_two_mul_add (by decide : 1 < 2) (q' + 1)]
        rw [Nat.two_mul (q' + 1)]
        exact Nat.le_add_left (q' + 1) (q' + 1)
    | 1, _ =>
      rw [eq, Nat.add_assoc, show (1 : Nat) + 1 = 2 from rfl, ← Nat.mul_succ]
      have h0 : (2 * (q + 1)) / 2 = q + 1 := by
        rw [← Nat.add_zero (2 * (q + 1))]
        exact div2_of_two_mul_add (by decide : 0 < 2) (q + 1)
      rw [h0, Nat.two_mul q, Nat.add_assoc]
      exact Nat.le_add_left (q + 1) q
    | _ + 2, hr => exact absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 2 _))

private theorem div2_le_self : ∀ n : Nat, n / 2 ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_trans (div2_mono (Nat.le_succ (n + 1))) (succ_div2_le_self (n + 1) (Nat.succ_pos n))

theorem distNat_div2 (a b : Nat) : distNat (a / 2) (b / 2) ≤ distNat a b := by
  have sub_le : ∀ x y : Nat, x / 2 - y / 2 ≤ x - y := fun x y =>
    match Nat.le_total x y with
    | .inl le =>
      Nat.le_trans (Nat.le_of_eq (sub_eq_zero_of_le (div2_mono le))) (Nat.zero_le _)
    | .inr ge =>
      match Nat.eq_or_lt_of_le ge with
      | .inl same => Nat.le_trans (Nat.le_of_eq (same ▸ sub_eq_zero_of_le (Nat.le_refl (y / 2)))) (Nat.zero_le _)
      | .inr lt =>
        Nat.le_trans (sub_div2_le_half ge) (succ_div2_le_self (x - y) (SupportGated.sub_pos_of_lt lt))
  exact Nat.add_le_add (sub_le a b) (sub_le b a)

private theorem mod4_succ {a b : Nat} (same : a % 4 = b % 4) : (a + 1) % 4 = (b + 1) % 4 := by
  obtain ⟨qa, ra, ha, hra⟩ := div4_rem a
  obtain ⟨qb, rb, hb, hrb⟩ := div4_rem b
  have hmod : ra = rb := by
    rw [ha, mod4_of_four_mul_add hra qa, hb, mod4_of_four_mul_add hrb qb] at same
    exact same
  subst hmod
  rw [ha, hb, Nat.add_assoc (4 * qa) ra 1, Nat.add_assoc (4 * qb) ra 1]
  match ra, hra with
  | 0, _ => rw [mod4_of_four_mul_add (by decide : 1 < 4) qa, mod4_of_four_mul_add (by decide : 1 < 4) qb]
  | 1, _ => rw [mod4_of_four_mul_add (by decide : 2 < 4) qa, mod4_of_four_mul_add (by decide : 2 < 4) qb]
  | 2, _ => rw [mod4_of_four_mul_add (by decide : 3 < 4) qa, mod4_of_four_mul_add (by decide : 3 < 4) qb]
  | 3, _ =>
    rw [← Nat.mul_succ 4 qa, ← Nat.mul_succ 4 qb]
    have h0a : (4 * (qa + 1)) % 4 = 0 := mod4_of_four_mul_add (by decide : 0 < 4) (qa + 1)
    have h0b : (4 * (qb + 1)) % 4 = 0 := mod4_of_four_mul_add (by decide : 0 < 4) (qb + 1)
    exact h0a.trans h0b.symm
  | _ + 4, hr => exact absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 4 _))

private theorem succ_mod2_beq (j : Nat) : (! (j % 2 == 1)) = ((j + 1) % 2 == 1) := by
  obtain ⟨q, r, eq, hr⟩ := div2_rem j
  rw [eq]
  match r, hr with
  | 0, _ =>
    rw [mod2_of_two_mul_add (by decide : 0 < 2) q, Nat.add_zero,
      mod2_of_two_mul_add (by decide : 1 < 2) q]
    rfl
  | 1, _ =>
    rw [mod2_of_two_mul_add (by decide : 1 < 2) q, Nat.add_assoc, ← Nat.mul_succ,
      ← Nat.add_zero (2 * (q + 1)), mod2_of_two_mul_add (by decide : 0 < 2) (q + 1)]
    rfl
  | _ + 2, hr => exact absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 2 _))

/-! ### Fine, mid, and macro dynamics -/

/-- Piecewise linear contraction toward `mid`. -/
def damp (mid z : Nat) : Nat :=
  if z < mid then mid - (mid - z) / 2 else mid + (z - mid) / 2

def damp40 : Nat → Nat := damp 40
def damp20 : Nat → Nat := damp 20

private theorem damp_le_of_le (mid : Nat) {z : Nat} (le : z ≤ mid) :
    damp mid z = mid - (mid - z) / 2 := by
  unfold damp
  match Nat.eq_or_lt_of_le le with
  | .inl same =>
    subst same
    rw [CoreHelpers.ite_neg' (Nat.lt_irrefl _), sub_eq_zero_of_le (Nat.le_refl _)]
    rfl
  | .inr lt => rw [CoreHelpers.ite_pos' lt]

private theorem damp_ge_of_ge (mid : Nat) {z : Nat} (ge : mid ≤ z) :
    damp mid z = mid + (z - mid) / 2 := by
  unfold damp
  rw [CoreHelpers.ite_neg' (Nat.not_lt_of_ge ge)]

private theorem damp_lip_ordered (mid : Nat) {a b : Nat} (le : a ≤ b) :
    distNat (damp mid a) (damp mid b) ≤ (b - a + 1) / 2 := by
  match Nat.le_total b mid, Nat.le_total a mid with
  | .inl hbm, _ =>
    have ham : a ≤ mid := Nat.le_trans le hbm
    rw [damp_le_of_le mid ham, damp_le_of_le mid hbm]
    have hsub : mid - b ≤ mid - a := Naturals.sub_antitone mid le
    have hdiv : (mid - b) / 2 ≤ (mid - a) / 2 := div2_mono hsub
    have hdivm : (mid - a) / 2 ≤ mid := Nat.le_trans (div2_le_self _) (Nat.sub_le mid a)
    have hda_le_db : mid - (mid - a) / 2 ≤ mid - (mid - b) / 2 := Naturals.sub_antitone mid hdiv
    unfold distNat
    rw [sub_eq_zero_of_le hda_le_db, Nat.zero_add, CoreHelpers.sub_sub_mid hdivm hdiv]
    exact Nat.le_trans (sub_div2_le_half hsub)
      (Nat.le_of_eq (congrArg (fun k => (k + 1) / 2) (CoreHelpers.sub_sub_mid hbm le)))
  | .inr hmb, .inr hma =>
    rw [damp_ge_of_ge mid hma, damp_ge_of_ge mid hmb]
    have hsub : a - mid ≤ b - mid := by
      obtain ⟨d, hd⟩ := le_dest hma
      rw [hd, Naturals.add_sub_cancel_left]
      exact Naturals.le_sub_of_add_le (Nat.add_comm mid d ▸ (hd ▸ le : mid + d ≤ b))
    have hdiv : (a - mid) / 2 ≤ (b - mid) / 2 := div2_mono hsub
    have hda_le_db : mid + (a - mid) / 2 ≤ mid + (b - mid) / 2 := Nat.add_le_add_left hdiv mid
    unfold distNat
    rw [sub_eq_zero_of_le hda_le_db, Nat.zero_add]
    have hsub_eq : (mid + (b - mid) / 2) - (mid + (a - mid) / 2) = (b - mid) / 2 - (a - mid) / 2 := by
      apply add_right_cancel (mid + (a - mid) / 2)
      rw [Naturals.sub_add_cancel hda_le_db]
      calc mid + (b - mid) / 2
          = mid + ((b - mid) / 2 - (a - mid) / 2 + (a - mid) / 2) :=
              congrArg (mid + ·) (Naturals.sub_add_cancel hdiv).symm
        _ = (mid + ((b - mid) / 2 - (a - mid) / 2)) + (a - mid) / 2 := (Nat.add_assoc _ _ _).symm
        _ = (((b - mid) / 2 - (a - mid) / 2) + mid) + (a - mid) / 2 :=
              congrArg (· + (a - mid) / 2) (Nat.add_comm _ _)
        _ = ((b - mid) / 2 - (a - mid) / 2) + (mid + (a - mid) / 2) := Nat.add_assoc _ _ _
    rw [hsub_eq]
    have diff_eq : (b - mid) - (a - mid) = b - a := by
      apply add_right_cancel (a - mid)
      rw [Naturals.sub_add_cancel hsub]
      apply add_right_cancel mid
      rw [Nat.add_assoc (b - a) (a - mid) mid, Naturals.sub_add_cancel hma,
        Naturals.sub_add_cancel le, Naturals.sub_add_cancel (Nat.le_trans hma le)]
    exact Nat.le_trans (sub_div2_le_half hsub) (Nat.le_of_eq (congrArg (fun k => (k + 1) / 2) diff_eq))
  | .inr hmb, .inl ham =>
    rw [damp_le_of_le mid ham, damp_ge_of_ge mid hmb]
    have hdm : (mid - a) / 2 ≤ mid := Nat.le_trans (div2_le_self _) (Nat.sub_le mid a)
    have hda_le_db : mid - (mid - a) / 2 ≤ mid + (b - mid) / 2 :=
      Nat.le_trans (Nat.sub_le mid _) (Nat.le_add_right mid _)
    unfold distNat
    rw [sub_eq_zero_of_le hda_le_db, Nat.zero_add, CoreHelpers.add_sub_mid hdm]
    have diff_eq : (mid - a) + (b - mid) = b - a := by
      apply add_right_cancel a
      rw [Nat.add_comm (mid - a) (b - mid), Nat.add_assoc (b - mid) (mid - a) a,
        Naturals.sub_add_cancel ham, Naturals.sub_add_cancel hmb, Naturals.sub_add_cancel le]
    exact Nat.le_trans (add_div2_le (mid - a) (b - mid))
      (Nat.le_trans (div2_mono (Nat.le_succ _))
        (Nat.le_of_eq (congrArg (fun k => (k + 1) / 2) diff_eq)))

theorem damp_lip (mid a b : Nat) : distNat (damp mid a) (damp mid b) ≤ (distNat a b + 1) / 2 :=
  match Nat.le_total a b with
  | .inl le =>
    have h_eq : distNat a b = b - a := by unfold distNat; rw [sub_eq_zero_of_le le, Nat.zero_add]
    h_eq ▸ damp_lip_ordered mid le
  | .inr ge =>
    have h_eq : distNat a b = a - b := by unfold distNat; rw [sub_eq_zero_of_le ge, Nat.add_zero]
    h_eq ▸ (distNat_symm (damp mid a) (damp mid b)).symm ▸ damp_lip_ordered mid ge

private theorem two_mul_sub {c m : Nat} (le : c ≤ m) : 2 * (m - c) = 2 * m - 2 * c :=
  have h : 2 * (m - c) + 2 * c = 2 * m :=
    (Nat.left_distrib 2 (m - c) c).symm.trans (congrArg (2 * ·) (Naturals.sub_add_cancel le))
  (Naturals.add_sub_cancel (2 * (m - c)) (2 * c)).symm.trans (congrArg (· - 2 * c) h)

/-- Twice the half of `d` is within `1` of `d`, for every `d`. -/
theorem double_half_close (d : Nat) : distNat (2 * (d / 2)) d ≤ 1 :=
  match CoreHelpers.div_mod_decomp (by decide : 0 < 2) d with
  | ⟨eq, lt⟩ =>
    have h0 : distNat (2 * (d / 2)) (d / 2 * 2) = 0 :=
      (congrArg (distNat (2 * (d / 2))) (Nat.mul_comm (d / 2) 2)).trans (distNat_self _)
    have he : distNat 0 (d % 2) = d % 2 :=
      (congrArg (· + d % 2) (sub_eq_zero_of_le (Nat.zero_le (d % 2))) :
        distNat 0 (d % 2) = 0 + d % 2).trans (Nat.zero_add (d % 2))
    Nat.le_trans (Nat.le_of_eq (congrArg (distNat (2 * (d / 2))) eq))
      (Nat.le_trans (distNat_add_le (2 * (d / 2)) (d / 2 * 2) 0 (d % 2))
        (Nat.le_trans
          (Nat.le_of_eq ((congr (congrArg (· + ·) h0) he).trans (Nat.zero_add (d % 2))))
          (Nat.le_of_lt_succ lt)))

/-- One damp step toward `m`, doubled, differs from one damp step toward `2 m` of the doubled
value by at most `1`, for every `m` and `x`. -/
theorem damp_double_close (m x : Nat) : distNat (2 * damp m x) (damp (2 * m) (2 * x)) ≤ 1 := by
  have hd : ∀ d : Nat, 2 * d / 2 = d := fun d => by
    rw [Nat.mul_comm 2 d]
    exact CoreHelpers.div_mul_add_rem (by decide : 0 < 2) (by decide : 0 < 2) d
  match Nat.le_total m x with
  | .inl ge =>
    obtain ⟨d, rfl⟩ := le_dest ge
    have hl : 2 * damp m (m + d) = 2 * m + 2 * (d / 2) := by
      rw [damp_ge_of_ge m (Nat.le_add_right m d), Naturals.add_sub_cancel_left m d,
        Nat.left_distrib]
    have hr : damp (2 * m) (2 * (m + d)) = 2 * m + d := by
      rw [Nat.left_distrib, damp_ge_of_ge (2 * m) (Nat.le_add_right (2 * m) (2 * d)),
        Naturals.add_sub_cancel_left (2 * m) (2 * d), hd d]
    rw [hl, hr]
    exact Nat.le_trans (distNat_add_le (2 * m) (2 * m) (2 * (d / 2)) d)
      (Nat.le_trans
        (Nat.le_of_eq ((congrArg (· + distNat (2 * (d / 2)) d) (distNat_self (2 * m))).trans
          (Nat.zero_add _)))
        (double_half_close d))
  | .inr le =>
    obtain ⟨d, rfl⟩ := le_dest le
    have hl : 2 * damp (x + d) x = 2 * (x + d) - 2 * (d / 2) := by
      rw [damp_le_of_le (x + d) (Nat.le_add_right x d), Naturals.add_sub_cancel_left x d]
      exact two_mul_sub (Nat.le_trans (div2_le_self d) (Nat.le_add_left d x))
    have hsub : 2 * (x + d) - 2 * x = 2 * d := by
      rw [Nat.left_distrib]
      exact Naturals.add_sub_cancel_left (2 * x) (2 * d)
    have hr : damp (2 * (x + d)) (2 * x) = 2 * (x + d) - d := by
      rw [damp_le_of_le (2 * (x + d)) (Nat.mul_le_mul_left 2 (Nat.le_add_right x d)), hsub, hd d]
    rw [hl, hr]
    exact Nat.le_trans (distNat_sub_le (2 * (x + d)) (2 * (x + d)) (2 * (d / 2)) d)
      (Nat.le_trans
        (Nat.le_of_eq ((congrArg (· + distNat (2 * (d / 2)) d) (distNat_self (2 * (x + d)))).trans
          (Nat.zero_add _)))
        (double_half_close d))

/-- If a reading `π` commutes with one damp step up to `1` (damp toward `m` on the fine side,
toward `m'` on the coarse side), then one damp step from fine `x` and coarse `y` with
`distNat (π x) y ≤ r` ends within `(r + 1) / 2 + 1`. -/
theorem damp_block (π : Nat → Nat) (m m' : Nat)
    (close : ∀ x, distNat (π (damp m x)) (damp m' (π x)) ≤ 1) (x y r : Nat)
    (h : distNat (π x) y ≤ r) : distNat (π (damp m x)) (damp m' y) ≤ (r + 1) / 2 + 1 :=
  Nat.le_trans (distNat_tri (π (damp m x)) (damp m' (π x)) (damp m' y))
    (Nat.le_trans
      (Nat.add_le_add (close x)
        (Nat.le_trans (damp_lip m' (π x) y) (div2_mono (Nat.add_le_add_right h 1))))
      (Nat.le_of_eq (Nat.add_comm 1 ((r + 1) / 2))))

private theorem damp40_half_dist : ∀ q : Nat, distNat (damp40 q / 2) (damp20 (q / 2)) ≤ 1 := by
  intro q
  match Nat.lt_or_ge q 40 with
  | .inl lt =>
    have hle : q ≤ 39 := Nat.le_of_lt_succ lt
    have all_ok : (downFrom 39).all (fun k => Nat.ble (distNat (damp40 k / 2) (damp20 (k / 2))) 1) = true := rfl
    exact Nat.le_of_ble_eq_true (ListTests.all_mem all_ok (mem_downFrom hle))
  | .inr ge =>
    obtain ⟨d, hd⟩ := le_dest ge
    subst hd
    have h40 : damp40 (40 + d) = 40 + d / 2 := by
      unfold damp40
      rw [damp_ge_of_ge 40 (Nat.le_add_right 40 d), Naturals.add_sub_cancel_left 40 d]
    have h20 : damp20 ((40 + d) / 2) = 20 + (d / 2) / 2 := by
      unfold damp20
      have hq2 : (40 + d) / 2 = 20 + d / 2 := by
        have h40_eq : 40 + d = 4 * 10 + d := rfl
        rw [h40_eq, div2_of_four_mul_add d 10]
      rw [hq2, damp_ge_of_ge 20 (Nat.le_add_right 20 (d / 2)), Naturals.add_sub_cancel_left 20 (d / 2)]
    have h40_div : (40 + d / 2) / 2 = 20 + (d / 2) / 2 := by
      have h40_eq : 40 + d / 2 = 4 * 10 + d / 2 := rfl
      rw [h40_eq, div2_of_four_mul_add (d / 2) 10]
    rw [h40, h40_div, h20, distNat_self]
    exact Nat.zero_le 1

/-- Fine step with 4-phase micro-oscillation and damping at phase 3. -/
def next (s : Nat × Nat) (_ : Unit) : Nat × Nat :=
  (match s.2 % 4 with
   | 0 => s.1 - 1
   | 1 => s.1
   | 2 => s.1 + 1
   | _ => damp40 s.1,
   s.2 + 1)

def P : Process (Nat × Nat) Unit := Viability.disturbed next (fun _ => True)
def guardS (s : Nat × Nat) : Prop := 22 ≤ s.1
def s₀ : Nat × Nat := (40, 0)

def π₁ (s : Nat × Nat) : Nat × Bool := (s.1, (s.2 / 2) % 2 == 1)
def σ₁ (j : Nat) : Nat := 2 * j
def M₁ : SlackDist (Nat × Bool) := SlackDist.pullback Prod.fst SlackDist.nat

def next₁ (q : Nat × Bool) (_ : Unit) : Nat × Bool :=
  if q.2 then (damp40 q.1, false) else (q.1, true)

def R₁ : Process (Nat × Bool) Unit := Viability.disturbed next₁ (fun _ => True)

def π₂ (q : Nat × Bool) : Nat := q.1 / 2
def σ₂ (k : Nat) : Nat := 2 * k
def M₂ : SlackDist Nat := SlackDist.nat
def R₂ : Process Nat Unit := Viability.disturbed (fun c _ => damp20 c) (fun _ => True)

def guardQ₂ (c : Nat) : Prop := c = 20
def K (c : Nat) : Prop := c = 20

def Epoch₀ (t : Nat) (s : Nat × Nat) : Prop := s.2 % 4 = t % 4
def Epoch₁ (j : Nat) (q : Nat × Bool) : Prop := q.2 = (j % 2 == 1)
def Epoch₂ (_ : Nat) (_ : Nat) : Prop := True

/-! ### Explicit non-exact-lumping via `ProjectedLaws.reduced_law_exists_iff` -/

def sectionMap₁ (q : Nat × Bool) : Nat × Nat := (q.1, if q.2 then 2 else 0)
def sectionMap₂ (c : Nat) : Nat × Bool := (2 * c, false)
def sectionMap₁₂ (c : Nat) : Nat × Nat := (2 * c, 0)

theorem back₁ : ∀ q, π₁ (sectionMap₁ q) = q
  | (x, true) => congrArg (x, ·) (by decide : ((2 / 2) % 2 == 1) = true)
  | (x, false) => congrArg (x, ·) (by decide : ((0 / 2) % 2 == 1) = false)

theorem back₂ : ∀ c, π₂ (sectionMap₂ c) = c := fun c => by
  unfold π₂ sectionMap₂
  exact div2_of_two_mul_add (by decide : 0 < 2) c

theorem back₁₂ : ∀ c, π₂ (π₁ (sectionMap₁₂ c)) = c := fun c => by
  unfold π₂ π₁ sectionMap₁₂
  exact div2_of_two_mul_add (by decide : 0 < 2) c

theorem not_fibreConsistent₁ : ¬ ProjectedLaws.FibreConsistent next π₁ := fun fc =>
  absurd (congrArg Prod.snd (fc (40, 0) (40, 1) rfl ())) (by decide)

theorem no_reduced_law₁ : ¬ ∃ reduced, ProjectedLaws.Commuting next reduced π₁ := fun found =>
  not_fibreConsistent₁ ((ProjectedLaws.reduced_law_exists_iff next π₁ sectionMap₁ back₁).mp found)

theorem not_fibreConsistent₂ : ¬ ProjectedLaws.FibreConsistent next₁ π₂ := fun fc =>
  absurd (fc (39, true) (38, true) rfl ()) (by decide)

theorem no_reduced_law₂ : ¬ ∃ reduced, ProjectedLaws.Commuting next₁ reduced π₂ := fun found =>
  not_fibreConsistent₂ ((ProjectedLaws.reduced_law_exists_iff next₁ π₂ sectionMap₂ back₂).mp found)

theorem not_fibreConsistent₁₂ : ¬ ProjectedLaws.FibreConsistent next (fun s => π₂ (π₁ s)) := fun fc =>
  absurd (fc (40, 0) (40, 1) rfl ()) (by decide)

theorem no_reduced_law₁₂ :
    ¬ ∃ reduced, ProjectedLaws.Commuting next reduced (fun s => π₂ (π₁ s)) := fun found =>
  not_fibreConsistent₁₂
    ((ProjectedLaws.reduced_law_exists_iff next (fun s => π₂ (π₁ s)) sectionMap₁₂ back₁₂).mp found)

/-! ### Construction of `sim₁`, `sim₂`, and composed `sim₁₂` -/

private theorem list_len2_cases (w : List Unit) (hw : w.length = 2) : w = [(), ()] := by
  cases w with
  | nil => exact absurd hw (Nat.ne_of_lt (Nat.succ_pos 1))
  | cons a w1 => cases w1 with
    | nil => exact absurd hw (Nat.ne_of_lt (Nat.lt_succ_self 1))
    | cons b w2 => cases w2 with
      | nil => cases a; cases b; rfl
      | cons _ _ =>
        exact absurd hw (Nat.ne_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))

private theorem list_lt2_cases (w : List Unit) (hw : w.length < 2) : w = [] ∨ w = [()] := by
  cases w with
  | nil => exact Or.inl rfl
  | cons a w1 => cases w1 with
    | nil => cases a; exact Or.inr rfl
    | cons _ _ => exact absurd hw (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

private theorem epoch_proj₁_aux (j p : Nat) (hp : p % 4 = (2 * j) % 4) :
    ((p / 2) % 2 == 1) = (j % 2 == 1) := by
  obtain ⟨qp, rp, hp_eq, hrp⟩ := div4_rem p
  obtain ⟨qj, rj, hj_eq, hrj⟩ := div2_rem j
  have h2j : 2 * j = 4 * qj + 2 * rj := by
    rw [hj_eq, Nat.left_distrib 2 (2 * qj) rj, ← mul_assoc_nat 2 2 qj]
  have h2rj_lt : 2 * rj < 4 :=
    match rj, hrj with
    | 0, _ => by decide
    | 1, _ => by decide
    | _ + 2, hr => absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  rw [hp_eq, h2j, mod4_of_four_mul_add hrp qp, mod4_of_four_mul_add h2rj_lt qj] at hp
  rw [hp_eq, hp, div2_of_four_mul_add (2 * rj) qp]
  have hr2 : (2 * rj) / 2 = rj :=
    match rj, hrj with
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, hr => absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  rw [hr2, hj_eq, mod2_of_two_mul_add hrj qp, mod2_of_two_mul_add hrj qj]

private theorem epoch0_2j_cases (j _ p : Nat) (hp : p % 4 = (2 * j) % 4) :
    ((j % 2 == 1) = false ∧ p % 4 = 0 ∧ (p + 1) % 4 = 1) ∨
    ((j % 2 == 1) = true ∧ p % 4 = 2 ∧ (p + 1) % 4 = 3) := by
  obtain ⟨qp, rp, hp_eq, hrp⟩ := div4_rem p
  obtain ⟨qj, rj, hj_eq, hrj⟩ := div2_rem j
  have h2j : 2 * j = 4 * qj + 2 * rj := by
    rw [hj_eq, Nat.left_distrib 2 (2 * qj) rj, ← mul_assoc_nat 2 2 qj]
  have h2rj_lt : 2 * rj < 4 :=
    match rj, hrj with
    | 0, _ => by decide
    | 1, _ => by decide
    | _ + 2, hr => absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  rw [hp_eq, h2j, mod4_of_four_mul_add hrp qp, mod4_of_four_mul_add h2rj_lt qj] at hp
  match rj, hrj with
  | 0, _ =>
    left
    have hjp : p = 4 * qp := by rw [hp_eq, hp]; rfl
    refine ⟨by rw [hj_eq, mod2_of_two_mul_add (by decide : 0 < 2) qj]; rfl, ?_, ?_⟩
    · rw [hjp]; exact mod4_of_four_mul_add (by decide : 0 < 4) qp
    · rw [hjp]; exact mod4_of_four_mul_add (by decide : 1 < 4) qp
  | 1, _ =>
    right
    have hjp : p = 4 * qp + 2 := by rw [hp_eq, hp]
    refine ⟨by rw [hj_eq, mod2_of_two_mul_add (by decide : 1 < 2) qj]; rfl, ?_, ?_⟩
    · rw [hjp]; exact mod4_of_four_mul_add (by decide : 2 < 4) qp
    · rw [hjp, Nat.add_assoc]; exact mod4_of_four_mul_add (by decide : 3 < 4) qp
  | _ + 2, hr => exact absurd hr (Nat.not_lt_of_ge (Nat.le_add_left 2 _))

private theorem damp40_add1_dist (x q : Nat) : distNat (damp40 (x + 1)) (damp40 q) ≤ distNat x q + 1 := by
  have h1 : distNat (damp40 (x + 1)) (damp40 q) ≤ (distNat (x + 1) q + 1) / 2 := damp_lip 40 (x + 1) q
  have h2 : (distNat (x + 1) q + 1) / 2 ≤ (distNat x q + 1 + 1) / 2 :=
    div2_mono (Nat.add_le_add_right (distNat_add_one x q) 1)
  have h3 : (distNat x q + 1 + 1) / 2 = distNat x q / 2 + 1 := by
    rw [Nat.add_assoc]
    exact div2_add2 (distNat x q)
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans (Nat.le_of_eq h3)
    (Nat.add_le_add_right (div2_le_self (distNat x q)) 1)))

def sim₁ : LaxSim P R₁ π₁ σ₁ M₁ where
  strict _ := Nat.lt_add_of_pos_right (by decide : 0 < 2)
  Epoch := Epoch₀
  EpochQ := Epoch₁
  epoch_step t s a s' ep step := by
    obtain ⟨_, moved⟩ := step
    subst moved
    exact mod4_succ ep
  epoch_proj j s ep := epoch_proj₁_aux j s.2 ep
  α := id
  β := id
  α_mono le := le
  β_mono le := le
  β_ge_id _ := Nat.le_refl _
  ε := 1
  η := 1
  sim_block j s q₁ r w s' epS epQ d_le w_len tr := by
    have w_len2 : w.length = 2 := by
      have h2 : σ₁ (j + 1) - σ₁ j = 2 := by
        unfold σ₁
        rw [Nat.mul_succ]
        exact Naturals.add_sub_cancel_left (2 * j) 2
      exact w_len.trans h2
    have hw_eq : w = [(), ()] := list_len2_cases w w_len2
    subst hw_eq
    have hs' : s' = next (next s ()) () := ((Viability.trace_disturbed_iff.mp tr).2).symm
    subst hs'
    obtain ⟨x, p⟩ := s
    obtain ⟨q, b⟩ := q₁
    have hb : b = (j % 2 == 1) := epQ
    refine ⟨(), next₁ (q, b) (), ⟨trivial, rfl⟩, ?_, ?_⟩
    · unfold Epoch₁ next₁
      rw [hb]
      cases hpar : (j % 2 == 1) with
      | false => exact (succ_mod2_beq j ▸ hpar ▸ rfl : true = ((j + 1) % 2 == 1))
      | true => exact (succ_mod2_beq j ▸ hpar ▸ rfl : false = ((j + 1) % 2 == 1))
    · match epoch0_2j_cases j x p epS with
      | Or.inl ⟨hj, hp0, hp1⟩ =>
        have hstep1 : next (x, p) () = (x - 1, p + 1) := by unfold next; rw [hp0]
        have hstep2 : next (x - 1, p + 1) () = (x - 1, p + 2) := by unfold next; rw [hp1]
        have hqstep : next₁ (q, b) () = (q, true) := by unfold next₁; rw [hb, hj]; rfl
        rw [hstep1, hstep2, hqstep]
        exact Nat.le_trans (distNat_sub_one x q) (Nat.add_le_add_right d_le 1)
      | Or.inr ⟨hj, hp2, hp3⟩ =>
        have hstep1 : next (x, p) () = (x + 1, p + 1) := by unfold next; rw [hp2]
        have hstep2 : next (x + 1, p + 1) () = (damp40 (x + 1), p + 2) := by unfold next; rw [hp3]
        have hqstep : next₁ (q, b) () = (damp40 q, false) := by unfold next₁; rw [hb, hj]; rfl
        rw [hstep1, hstep2, hqstep]
        exact Nat.le_trans (damp40_add1_dist x q) (Nat.add_le_add_right d_le 1)
  excursion j s q₁ r w₁ u epS epQ d_le w₁_lt tr := by
    have w_lt2 : w₁.length < 2 := by
      have h2 : σ₁ (j + 1) - σ₁ j = 2 := by
        unfold σ₁
        rw [Nat.mul_succ]
        exact Naturals.add_sub_cancel_left (2 * j) 2
      exact Nat.lt_of_lt_of_le w₁_lt (Nat.le_of_eq h2)
    cases list_lt2_cases w₁ w_lt2 with
    | inl hw0 =>
      subst hw0
      have hu : u = s := ((Viability.trace_disturbed_iff.mp tr).2).symm
      subst hu
      exact Nat.le_trans d_le (Nat.le_add_right r 1)
    | inr hw1 =>
      subst hw1
      have hu : u = next s () := ((Viability.trace_disturbed_iff.mp tr).2).symm
      subst hu
      obtain ⟨x, p⟩ := s
      match epoch0_2j_cases j x p epS with
      | Or.inl ⟨_, hp0, _⟩ =>
        have hstep1 : next (x, p) () = (x - 1, p + 1) := by unfold next; rw [hp0]
        rw [hstep1]
        exact Nat.le_trans (distNat_sub_one x q₁.1) (Nat.add_le_add_right d_le 1)
      | Or.inr ⟨_, hp2, _⟩ =>
        have hstep1 : next (x, p) () = (x + 1, p + 1) := by unfold next; rw [hp2]
        rw [hstep1]
        exact Nat.le_trans (distNat_add_one x q₁.1) (Nat.add_le_add_right d_le 1)

def sim₂ : LaxSim R₁ R₂ π₂ σ₂ M₂ where
  strict _ := Nat.lt_add_of_pos_right (by decide : 0 < 2)
  Epoch := Epoch₁
  EpochQ := Epoch₂
  epoch_step j q₁ a q₁' ep step := by
    obtain ⟨_, moved⟩ := step
    subst moved
    unfold Epoch₁ next₁
    rw [ep]
    cases hpar : (j % 2 == 1) with
    | false => exact (succ_mod2_beq j ▸ hpar ▸ rfl : true = ((j + 1) % 2 == 1))
    | true => exact (succ_mod2_beq j ▸ hpar ▸ rfl : false = ((j + 1) % 2 == 1))
  epoch_proj _ _ _ := trivial
  α r := (r + 1) / 2
  β := id
  α_mono le := div2_mono (Nat.add_le_add_right le 1)
  β_mono le := le
  β_ge_id _ := Nat.le_refl _
  ε := 1
  η := 0
  sim_block k q₁ c r w q₁' epS _ d_le w_len tr := by
    have w_len2 : w.length = 2 := by
      have h2 : σ₂ (k + 1) - σ₂ k = 2 := by
        unfold σ₂
        rw [Nat.mul_succ]
        exact Naturals.add_sub_cancel_left (2 * k) 2
      exact w_len.trans h2
    have hw_eq : w = [(), ()] := list_len2_cases w w_len2
    subst hw_eq
    have hq' : q₁' = next₁ (next₁ q₁ ()) () := ((Viability.trace_disturbed_iff.mp tr).2).symm
    subst hq'
    obtain ⟨q, b⟩ := q₁
    have hb : b = false := by
      have h2k : (2 * k) % 2 = 0 := mod2_of_two_mul_add (by decide : 0 < 2) k
      have hep : b = ((2 * k) % 2 == 1) := epS
      rw [h2k] at hep
      exact hep
    subst hb
    have hsteps : next₁ (next₁ (q, false) ()) () = (damp40 q, false) := rfl
    rw [hsteps]
    refine ⟨(), damp20 c, ⟨trivial, rfl⟩, trivial, ?_⟩
    exact damp_block (fun z => z / 2) 40 20 damp40_half_dist q c r d_le
  excursion k q₁ c r w₁ u epS _ d_le w₁_lt tr := by
    have w_lt2 : w₁.length < 2 := by
      have h2 : σ₂ (k + 1) - σ₂ k = 2 := by
        unfold σ₂
        rw [Nat.mul_succ]
        exact Naturals.add_sub_cancel_left (2 * k) 2
      exact Nat.lt_of_lt_of_le w₁_lt (Nat.le_of_eq h2)
    cases list_lt2_cases w₁ w_lt2 with
    | inl hw0 =>
      subst hw0
      have hu : u = q₁ := ((Viability.trace_disturbed_iff.mp tr).2).symm
      subst hu
      exact d_le
    | inr hw1 =>
      subst hw1
      have hu : u = next₁ q₁ () := ((Viability.trace_disturbed_iff.mp tr).2).symm
      subst hu
      obtain ⟨q, b⟩ := q₁
      have hb : b = false := by
        have h2k : (2 * k) % 2 = 0 := mod2_of_two_mul_add (by decide : 0 < 2) k
        have hep : b = ((2 * k) % 2 == 1) := epS
        rw [h2k] at hep
        exact hep
      subst hb
      exact d_le

def sim₁₂ : LaxSim P R₂ (fun s => π₂ (π₁ s)) (fun k => σ₁ (σ₂ k)) M₂ :=
  LaxSim.compAdditive sim₁ sim₂ (fun _ _ ep => ep) id (fun le => le)
    (fun x y => distNat_div2 x.1 y.1) rfl 2 (fun k => by
      unfold σ₂
      rw [Nat.mul_succ, Naturals.add_sub_cancel_left]
      exact Nat.le_refl 2)

theorem sim₁₂_params : sim₁₂.ε = 3 ∧ sim₁₂.η = 2 := ⟨rfl, rfl⟩

theorem kernel_cert : Viability.Certificate R₂ guardQ₂ K where
  within _ h := h
  closed _ _ _ step h := by
    obtain ⟨_, moved⟩ := step
    subst moved
    subst h
    rfl

private theorem margin_two_scale (q : Nat) (u : Nat × Nat) (gq : guardQ₂ q)
    (hd : M₂.d (π₂ (π₁ u)) q ≤ sim₁₂.β 6 + sim₁₂.η) : guardS u := by
  have hq : q = 20 := gq
  subst hq
  have hd8 : distNat (u.1 / 2) 20 ≤ 8 := hd
  have hsub : 20 - u.1 / 2 ≤ 8 := Nat.le_trans (Nat.le_add_left _ _) hd8
  have h12 : 12 ≤ u.1 / 2 :=
    le_of_add_le_add_right 8
      (Nat.le_trans (Nat.le_of_eq (by decide : 12 + 8 = 20))
        (Nat.le_trans (CoreHelpers.le_sub_add_nat 20 (u.1 / 2))
          (Nat.le_trans (Nat.add_le_add_right hsub (u.1 / 2))
            (Nat.le_of_eq (Nat.add_comm 8 (u.1 / 2))))))
  obtain ⟨qu, ru, hu, hru⟩ := div2_rem u.1
  rw [hu, div2_of_two_mul_add hru qu] at h12
  have h24 : 24 ≤ 2 * qu := Nat.mul_le_mul_left 2 h12
  exact Nat.le_trans (by decide : 22 ≤ 24)
    (Nat.le_trans h24 (Nat.le_trans (Nat.le_add_right (2 * qu) ru) (Nat.le_of_eq hu.symm)))

/-- Certified fine-scale viability kernel for `(40, 0)` via composed 2-scale lax simulation. -/
theorem viability_kernel : Viability.Kernel P guardS s₀ :=
  lax_kernel_of_certificate sim₁₂ kernel_cert 6 (by decide : sim₁₂.α 6 + sim₁₂.ε ≤ 6)
    margin_two_scale rfl rfl

end WitnessTwoScale

end Becoming
