import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.Kernel.Diagonal
import Becoming.Kernel.FiniteCounting
import Becoming.MultiScaleViability

/-!
# Catalytic-Margin Diagonalization & Metric Finite-Library Packing (`Becoming.CatalyticDiagonal`)

Pure (`0` axioms), `Init`-only join between `Becoming.Kernel.Diagonal`,
`Becoming.Kernel.FiniteCounting`, `Becoming.Kernel.Enriched`, and
`Becoming.Kernel.DissipativeOpen` (`0` axioms, `0` `propext`, `0` `Classical.choice`,
`0` `Quot.sound`, `0` warnings).

Formalizes:
1. **Constructive Two-Relation Finite Stock Exhaustion (`stock_unheld_rel`):**
   Generalizes `FiniteCounting.stock_unheld` from a transitive equivalence `same` to a
   metric-compatible `(near, sep)` pair with zero decidability and zero symmetry on `sep`.
2. **Eckmann–Hilton Commutativity (`add_comm_of_interchange`):**
   Derives `M.add a b = M.add b a` from `OrderedScale.Interchange M`.
3. **Quantitative Catalytic Compression Diagonal (`approx`, `approx_says_congr`,
   `dpi_lifts_moves`, `catalytic_compression_diagonal`):**
   Directly invokes `Diagonal.gap_unsaid`, `QuasiDist.tri`, and `IsScaleDPI` to show that
   any self-indexed predictor family fails to `r₁`-approximate any target within `r₂` of a
   diagonal shift whose observable image under a DPI map moves beyond `M.add r₁ r₂`.
4. **Metric Finite-Library Packing Wall (`approx_gaps_far_slack`, `approx_gaps_far`,
   `approx_unfolding_unheld_slack`, `approx_unfolding_unheld`):**
   Connects `Diagonal.Unfolds` to `stock_unheld_rel`, proving that no finite library of
   predictors `r`-covers all diagonal gaps of an unfolding whose shift moves beyond
   `M.add r_chase (M.add r r)` (specializing to `M.add r r` when `r_chase = M.zero`).
5. **Proof-Term Joins to `DissipativeOpen`, `BoundaryCone`, and `VSimulation`:**
   `catalytic_load_step_far`, `catalytic_load_moves`, `dissipative_drain_step_far`,
   `dissipative_drain_trace_fuel`, `BoundaryCone.no_self_tracking_catalytic`, and
   `VSimulation.no_catalytic_self_sim`.
6. **Concrete `Nat` Non-Vacuous & Exact Sharpness Witnesses:**
   Realized via `natBufferComponent`, `SlackDist.nat.toQuasiDist`, and `natUnfolding δ`, with
   non-vacuous drain trace witness (`natBuffer_drain_witness`), exact single-stage sharpness
   (`r < δ` fails vs. `δ ≤ r` succeeds at `ψ _ x := x`), and exact packing sharpness
   (`packing_sharpness`, `packing_sharpness_iff`: `2 * r < δ` iff no finite library `r`-covers
   every diagonal gap, for ALL `δ` even or odd).
-/

namespace Becoming.CatalyticDiagonal

open Becoming
open Generative
open Becoming.Kernel
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched

universe u v w z q u₂ v₂

/-! ## 1. Constructive Two-Relation Finite Stock Exhaustion & Eckmann–Hilton -/

/-- **Two-Relation Constructive Finite Stock Exhaustion (`stock_unheld_rel`, `0` axioms):**
If `near a x` and `near a y` exclude `sep x y`, then no finite list `stock : List B`
can `near`-cover a sequence `d : Nat → B` whose distinct indices are pairwise `sep`-apart.
Requires zero decidability and zero transitivity of `near`. -/
theorem stock_unheld_rel {B : Type u} (near sep : B → B → Prop)
    (hCompat : ∀ a x y, near a x → near a y → ¬ sep x y) :
    ∀ (stock : List B) (d : Nat → B),
      (∀ m n, m < n → sep (d m) (d n)) →
      ¬ ∀ n, ∃ b, b ∈ stock ∧ near b (d n)
  | [], _, _, hCov => match hCov 0 with | ⟨_, hb, _⟩ => nomatch hb
  | a :: rest, d, hSep, hCov =>
    have notBoth : ¬ ((∃ k, near a (d (k + k))) ∧ (∃ m, near a (d (m + m + 1)))) :=
      fun ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ =>
        match Nat.lt_or_gt_of_ne (FiniteCounting.two_ne_odd k m) with
        | .inl hlt => hCompat a (d (k + k)) (d (m + m + 1)) hk hm (hSep _ _ hlt)
        | .inr hgt => hCompat a (d (m + m + 1)) (d (k + k)) hm hk (hSep _ _ hgt)
    have evens : ¬ (∃ k, near a (d (k + k))) → False := fun hNone =>
      stock_unheld_rel near sep hCompat rest (fun n => d (n + n))
        (fun _ _ hlt => hSep _ _ (Nat.add_lt_add hlt hlt))
        (fun n => match hCov (n + n) with
          | ⟨b, hb, hNear⟩ => match mem_cons_cases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hNear⟩)
            | .inr hMem => ⟨b, hMem, hNear⟩)
    have odds : ¬ (∃ m, near a (d (m + m + 1))) → False := fun hNone =>
      stock_unheld_rel near sep hCompat rest (fun n => d (n + n + 1))
        (fun _ _ hlt => hSep _ _ (Nat.succ_lt_succ (Nat.add_lt_add hlt hlt)))
        (fun n => match hCov (n + n + 1) with
          | ⟨b, hb, hNear⟩ => match mem_cons_cases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hNear⟩)
            | .inr hMem => ⟨b, hMem, hNear⟩)
    evens (fun e => odds (fun o => notBoth ⟨e, o⟩))

/-- **Eckmann–Hilton Commutativity from Four-Term Interchange (`add_comm_of_interchange`, `0` axioms):**
Any `OrderedScale` obeying `Interchange` has commutative addition. -/
theorem add_comm_of_interchange {V : Type u} (M : DissipativeOpen.OrderedScale V)
    (hI : DissipativeOpen.Interchange M) (a b : V) : M.add a b = M.add b a :=
  calc M.add a b
      = M.add (M.add M.zero a) (M.add b M.zero) :=
          congr (congrArg M.add (M.zero_add a).symm) (M.add_zero b).symm
    _ = M.add (M.add M.zero b) (M.add a M.zero) := hI M.zero a b M.zero
    _ = M.add b a :=
          congr (congrArg M.add (M.zero_add b)) (M.add_zero a)

/-! ## 2. Quantitative Catalytic Compression Diagonal -/

/-- Quantitative `r`-approximation of `g : A → B` by a self-indexed family `ψ : A → A → B`
over a `QuasiDist M B`: some member `a : A` tracks `g` within margin `r` everywhere. -/
def approx {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    (dB : QuasiDist M B) (ψ : A → A → B) (g : A → B) (r : V) : Prop :=
  Diagonal.Says (fun x y => M.le (dB.d x y) r) ψ g

/-- Triangle-inequality congruence for quantitative approximation: an `r₁`-approximation of `g`
gives an `(r₁ + r₂)`-approximation of any `g'` within `r₂` of `g`. -/
theorem approx_says_congr {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    {dB : QuasiDist M B} {ψ : A → A → B} {g g' : A → B} {r₁ r₂ : V}
    (hApprox : approx dB ψ g r₁) (hClose : ∀ x, M.le (dB.d (g x) (g' x)) r₂) :
    approx dB ψ g' (M.add r₁ r₂) :=
  match hApprox with
  | ⟨a, ha⟩ => ⟨a, fun x =>
      M.le_trans (dB.tri (ψ a x) (g x) (g' x)) (M.add_le_add (ha x) (hClose x))⟩

/-- A non-expansive DPI observable `obs` lifts motion beyond `r` in `dC` to `Diagonal.Moves`
beyond `r` in `dB`. -/
theorem dpi_lifts_moves {V : Type u} {M : OrderedScale V} {B : Type v} {C : Type w}
    {dB : QuasiDist M B} {dC : QuasiDist M C} {obs : Modal.AdmissibleMap B C}
    (hDPI : IsScaleDPI dB dC obs) {f : B → B} {r : V}
    (hMovesC : ∀ b, ¬ M.le (dC.d (obs.apply b) (obs.apply (f b))) r) :
    Diagonal.Moves (fun x y => M.le (dB.d x y) r) f :=
  fun b hLe => hMovesC b (M.le_trans (hDPI b (f b)) hLe)

/-- **Abstract Section-16 Catalytic Compression Diagonal (`catalytic_compression_diagonal`, `0` axioms):**
Combines `Diagonal.gap_unsaid`, `QuasiDist.tri` (via `approx_says_congr`), and `IsScaleDPI` (via
`dpi_lifts_moves`). If `f : B → B` moves every value beyond `M.add r₁ r₂` under a DPI observable
`obs`, then NO self-indexed family `ψ : A → A → B` can `r₁`-approximate any `g : A → B` lying
within `r₂` of `Diagonal.gap f ψ`. -/
theorem catalytic_compression_diagonal {V : Type u} {M : OrderedScale V}
    {A : Type v} {B : Type w} {C : Type z}
    {dB : QuasiDist M B} {dC : QuasiDist M C} {obs : Modal.AdmissibleMap B C}
    (hDPI : IsScaleDPI dB dC obs)
    {f : B → B} (ψ : A → A → B) {g : A → B} {r₁ r₂ : V}
    (hMovesC : ∀ b, ¬ M.le (dC.d (obs.apply b) (obs.apply (f b))) (M.add r₁ r₂))
    (hClose : ∀ x, M.le (dB.d (g x) (Diagonal.gap f ψ x)) r₂) :
    ¬ approx dB ψ g r₁ :=
  fun hApprox =>
    Diagonal.gap_unsaid (dpi_lifts_moves hDPI hMovesC) ψ
      (approx_says_congr hApprox hClose)

/-! ## 3. Metric Finite-Library Packing Wall -/

/-- Any two diagonal gaps at distinct stages `m < n` of an unfolding `U` are separated beyond
`tol` at some diagonal witness `a : A`, whenever `same` has directed error at most `r_chase` and
`f` moves every value beyond `M.add r_chase tol`. -/
theorem approx_gaps_far_slack {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    {dB : QuasiDist M B} {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Diagonal.Unfolds same f φ)
    {r_chase : V} (hChase : ∀ x y, same x y → M.le (dB.d x y) r_chase)
    {tol : V} (hMoves : Diagonal.Moves (fun x y => M.le (dB.d x y) (M.add r_chase tol)) f)
    {m n : Nat} (hlt : m < n) :
    ∃ a, ¬ M.le (dB.d (Diagonal.gap f (φ m) a) (Diagonal.gap f (φ n) a)) tol := by
  obtain ⟨k, hk⟩ := le_dest hlt
  have hEqN : n = (m + 1) + k := hk
  have hSays : Diagonal.Says same (φ n) (Diagonal.gap f (φ m)) :=
    hEqN ▸ U.keeps_on (m + 1) k (U.chases m)
  obtain ⟨a, ha⟩ := hSays
  refine ⟨a, fun hFar => ?_⟩
  have hSelf : M.le (dB.d (φ n a a) (Diagonal.gap f (φ m) a)) r_chase :=
    hChase _ _ (ha a)
  have hTri : M.le (dB.d (φ n a a) (f (φ n a a)))
      (M.add (dB.d (φ n a a) (Diagonal.gap f (φ m) a))
        (dB.d (Diagonal.gap f (φ m) a) (Diagonal.gap f (φ n) a))) :=
    dB.tri (φ n a a) (Diagonal.gap f (φ m) a) (f (φ n a a))
  have hBound : M.le (dB.d (φ n a a) (f (φ n a a))) (M.add r_chase tol) :=
    M.le_trans hTri (M.add_le_add hSelf hFar)
  exact hMoves (φ n a a) hBound

/-- Specialization of `approx_gaps_far_slack` at zero chase error (`r_chase = M.zero`). -/
theorem approx_gaps_far {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    {dB : QuasiDist M B} {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Diagonal.Unfolds same f φ)
    (hZero : ∀ x y, same x y → M.le (dB.d x y) M.zero)
    {tol : V} (hMoves : Diagonal.Moves (fun x y => M.le (dB.d x y) tol) f)
    {m n : Nat} (hlt : m < n) :
    ∃ a, ¬ M.le (dB.d (Diagonal.gap f (φ m) a) (Diagonal.gap f (φ n) a)) tol :=
  approx_gaps_far_slack U hZero
    (fun b hLe => hMoves b (M.le_trans hLe (DissipativeOpen.OrderedScale.le_of_eq M (M.zero_add tol))))
    hlt

/-- **Metric Finite-Library Packing Wall with Chase Slack (`approx_unfolding_unheld_slack`, `0` axioms):**
Calling `stock_unheld_rel` and `approx_gaps_far_slack`, if `dB` is symmetric, `U` unfolds `f`,
`same` has directed error at most `r_chase`, and `f` moves every value beyond
`M.add r_chase (M.add r r)`, then NO finite library `stock : List (A → B)` covers every diagonal
gap `Diagonal.gap f (φ n)` within margin `r`. -/
theorem approx_unfolding_unheld_slack {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    {dB : QuasiDist M B} (hSymm : ∀ x y, M.le (dB.d x y) (dB.d y x))
    {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Diagonal.Unfolds same f φ)
    {r_chase : V} (hChase : ∀ x y, same x y → M.le (dB.d x y) r_chase)
    {r : V} (hMoves : Diagonal.Moves (fun x y => M.le (dB.d x y) (M.add r_chase (M.add r r))) f)
    (stock : List (A → B)) :
    ¬ ∀ n, ∃ g, g ∈ stock ∧ ∀ x, M.le (dB.d (g x) (Diagonal.gap f (φ n) x)) r :=
  stock_unheld_rel
    (near := fun g h => ∀ x, M.le (dB.d (g x) (h x)) r)
    (sep := fun h₁ h₂ => ∃ x, ¬ M.le (dB.d (h₁ x) (h₂ x)) (M.add r r))
    (fun a h₁ h₂ ha₁ ha₂ ⟨x, hFar⟩ =>
      have hTri : M.le (dB.d (h₁ x) (h₂ x)) (M.add r r) :=
        M.le_trans (dB.tri (h₁ x) (a x) (h₂ x))
          (M.add_le_add (M.le_trans (hSymm (h₁ x) (a x)) (ha₁ x)) (ha₂ x))
      hFar hTri)
    stock (fun n => Diagonal.gap f (φ n))
    (fun _ _ hlt => approx_gaps_far_slack U hChase hMoves hlt)

/-- **Metric Finite-Library Packing Wall (`approx_unfolding_unheld`, `0` axioms):**
Specialization of `approx_unfolding_unheld_slack` at zero chase error (`r_chase = M.zero`). -/
theorem approx_unfolding_unheld {V : Type u} {M : OrderedScale V} {A : Type v} {B : Type w}
    {dB : QuasiDist M B} (hSymm : ∀ x y, M.le (dB.d x y) (dB.d y x))
    {same : B → B → Prop} {f : B → B} {φ : Nat → A → A → B}
    (U : Diagonal.Unfolds same f φ)
    (hZero : ∀ x y, same x y → M.le (dB.d x y) M.zero)
    {r : V} (hMoves : Diagonal.Moves (fun x y => M.le (dB.d x y) (M.add r r)) f)
    (stock : List (A → B)) :
    ¬ ∀ n, ∃ g, g ∈ stock ∧ ∀ x, M.le (dB.d (g x) (Diagonal.gap f (φ n) x)) r :=
  approx_unfolding_unheld_slack hSymm U hZero
    (fun b hLe => hMoves b
      (M.le_trans hLe (DissipativeOpen.OrderedScale.le_of_eq M (M.zero_add (M.add r r)))))
    stock

/-! ## 4. Joins to `DissipativeOpen`, `BoundaryCone`, and `VSimulation` -/

/-- Canonical `Nat` `QuasiDist` over `DissipativeOpen.natOrderedScale`, unwrapped from `SlackDist.nat`. -/
def natQuasiDist : QuasiDist DissipativeOpen.natOrderedScale Nat :=
  SlackDist.nat.toQuasiDist

/-- **Single-Step Catalytic Load Moves (`catalytic_load_step_far`, `0` axioms):**
Whenever a single transition `D.step x u x'` carries a strict net load exceeding margin `r`
(`supply + r < draw` with `storage x + draw ≤ storage x' + supply`) on a `Nat` dissipative
component whose storage is DPI-dominated by `dX`, `x` and `x'` are separated beyond `r` in `dX`. -/
theorem catalytic_load_step_far {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X U Y)
    {dX : QuasiDist DissipativeOpen.natOrderedScale X}
    (hDPI : IsScaleDPI dX natQuasiDist ⟨D.storage⟩)
    {x x' : X} {u : U} {r : Nat}
    (_hStep : D.step x u x')
    (hBal : D.storage x + D.draw u (D.out x u) ≤ D.storage x' + D.supply u (D.out x u))
    (hLoad : D.supply u (D.out x u) + r < D.draw u (D.out x u)) :
    ¬ (dX.d x x' ≤ r) := by
  intro hLe
  have hLe' : distNat (D.storage x) (D.storage x') ≤ r :=
    Nat.le_trans (hDPI x x') hLe
  have hDiff : D.storage x' - D.storage x ≤ r :=
    Nat.le_trans (Nat.le_add_left _ _) hLe'
  have hUpper : D.storage x' ≤ D.storage x + r :=
    Nat.le_trans (CoreHelpers.le_sub_add_nat (D.storage x') (D.storage x))
      (Nat.add_comm (D.storage x' - D.storage x) (D.storage x) ▸
        Nat.add_le_add_left hDiff (D.storage x))
  have hSum : D.storage x + D.draw u (D.out x u) ≤
      D.storage x + (D.supply u (D.out x u) + r) :=
    Nat.le_trans hBal
      (Nat.le_trans (Nat.add_le_add_right hUpper _)
        (Nat.le_of_eq ((Nat.add_assoc (D.storage x) r _).trans
          (congrArg (D.storage x + ·) (Nat.add_comm r _)))))
  exact Nat.not_lt_of_le (Naturals.le_of_add_le_add_left hSum) hLoad

/-- **Catalytic Load Moves (`catalytic_load_moves`, `0` axioms):**
Whenever an endomap `f : X → X` executes transitions `D.step x (u x) (f x)` carrying a strict
net load exceeding margin `r` (`supply + r < draw` with `storage x + draw ≤ storage (f x) + supply`)
on a `Nat` dissipative component whose storage is DPI-dominated by `dX`, `f` moves every state
beyond `r` in `dX`. -/
theorem catalytic_load_moves {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X U Y)
    {dX : QuasiDist DissipativeOpen.natOrderedScale X}
    (hDPI : IsScaleDPI dX natQuasiDist ⟨D.storage⟩)
    {u : X → U} {f : X → X} {r : Nat}
    (hStep : ∀ x, D.step x (u x) (f x))
    (hBal : ∀ x, D.storage x + D.draw (u x) (D.out x (u x)) ≤
      D.storage (f x) + D.supply (u x) (D.out x (u x)))
    (hLoad : ∀ x, D.supply (u x) (D.out x (u x)) + r < D.draw (u x) (D.out x (u x))) :
    Diagonal.Moves (fun a b => dX.d a b ≤ r) f :=
  fun x => catalytic_load_step_far D hDPI (hStep x) (hBal x) (hLoad x)

/-- **Single-Step Dissipative Drain Moves (`dissipative_drain_step_far`, `0` axioms):**
Whenever a single transition `D.step x u x'` of a `Nat` dissipative component drains beyond
margin `r` (`draw + r < supply`) and `D.storage` is DPI-dominated by `dX`, `x` and `x'` are
separated beyond `r` in `dX`. -/
theorem dissipative_drain_step_far {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X U Y)
    {dX : QuasiDist DissipativeOpen.natOrderedScale X}
    (hDPI : IsScaleDPI dX natQuasiDist ⟨D.storage⟩)
    {x x' : X} {u : U} {r : Nat}
    (hStep : D.step x u x')
    (hDrain : D.draw u (D.out x u) + r < D.supply u (D.out x u)) :
    ¬ (dX.d x x' ≤ r) := by
  intro hLe
  have hLe' : distNat (D.storage x) (D.storage x') ≤ r :=
    Nat.le_trans (hDPI x x') hLe
  have hDiss := D.dissipative x u x' hStep
  have hDiff : D.storage x - D.storage x' ≤ r :=
    Nat.le_trans (Nat.le_add_right _ _) hLe'
  have hUpper : D.storage x ≤ D.storage x' + r :=
    Nat.le_trans (CoreHelpers.le_sub_add_nat (D.storage x) (D.storage x'))
      (Nat.add_comm (D.storage x - D.storage x') (D.storage x') ▸
        Nat.add_le_add_left hDiff (D.storage x'))
  have hSum : D.storage x' + D.supply u (D.out x u) ≤
      D.storage x' + (D.draw u (D.out x u) + r) :=
    Nat.le_trans hDiss
      (Nat.le_trans (Nat.add_le_add_right hUpper _)
        (Nat.le_of_eq ((Nat.add_assoc (D.storage x') r _).trans
          (congrArg (D.storage x' + ·) (Nat.add_comm r _)))))
  exact Nat.not_lt_of_le (Naturals.le_of_add_le_add_left hSum) hDrain

/-- **Dissipative Drain Trace Fuel Bound (`dissipative_drain_trace_fuel`, `0` axioms):**
Along any finite trace `Trace (D.toProcess Allowed) x us x'` where every allowed step drains
strictly beyond `r` (`draw + r < supply`), `us.length` consecutive drains consume at least
`us.length * (r + 1)` initial storage: `us.length * (r + 1) + D.storage x' ≤ D.storage x`. -/
theorem dissipative_drain_trace_fuel {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Nat DissipativeOpen.natOrderedScale X U Y)
    {Allowed : X → U → Prop} {r : Nat}
    (hDrain : ∀ y a, Allowed y a → D.draw a (D.out y a) + r < D.supply a (D.out y a)) :
    ∀ {x x' : X} {us : List U},
      Trace (D.toProcess Allowed) x us x' →
      us.length * (r + 1) + D.storage x' ≤ D.storage x
  | x, _, [], .nil _ => by
    rw [List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact Nat.le_refl (D.storage x)
  | x, x', u :: us, @Trace.cons _ _ _ _ m _ _ _ hStep rest => by
    have hIH := dissipative_drain_trace_fuel D hDrain rest
    have hDiss := D.dissipative x u m hStep.2
    have hDr : D.draw u (D.out x u) + (r + 1) ≤ D.supply u (D.out x u) :=
      hDrain x u hStep.1
    have hStepFuel : D.storage m + (r + 1) ≤ D.storage x := by
      apply le_of_add_le_add_right (D.draw u (D.out x u))
      have h1 : D.storage m + (r + 1) + D.draw u (D.out x u) =
          D.storage m + (D.draw u (D.out x u) + (r + 1)) :=
        (Nat.add_assoc _ _ _).trans
          (congrArg (D.storage m + ·) (Nat.add_comm (r + 1) _))
      exact h1 ▸ Nat.le_trans (Nat.add_le_add_left hDr (D.storage m)) hDiss
    have hLen : (u :: us).length * (r + 1) + D.storage x' =
        (us.length * (r + 1) + D.storage x') + (r + 1) := by
      change (us.length + 1) * (r + 1) + D.storage x' =
        (us.length * (r + 1) + D.storage x') + (r + 1)
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (r + 1) (D.storage x'), ← Nat.add_assoc]
    exact hLen ▸ Nat.le_trans (Nat.add_le_add_right hIH (r + 1)) hStepFuel

/-- **No Self-Tracking Catalytic `BoundaryCone` (`BoundaryCone.no_self_tracking_catalytic`, `0` axioms):**
If a `BoundaryCone` step reaches a state `t` executing a family member `ψ q` whose reference
`cone.ref t` lies within `r₂` of `Diagonal.gap f ψ` while `f` moves a DPI observable beyond
`cone.radius + r₂`, then the starting state cannot lie in `cone.coneSet`. -/
theorem _root_.Becoming.Kernel.Enriched.BoundaryCone.no_self_tracking_catalytic
    {V : Type u} {M : DissipativeOpen.OrderedScale V}
    {S : Type v} {Act : Type w} {A : Type z} {B : Type u₂} {C : Type v₂}
    (cone : BoundaryCone M S Act)
    {dB : QuasiDist M B} {dC : QuasiDist M C}
    (obsB : A → Modal.AdmissibleMap S B) (obsC : Modal.AdmissibleMap B C)
    (hDPI_B : ∀ x, IsScaleDPI cone.metric dB (obsB x))
    (hDPI_C : IsScaleDPI dB dC obsC)
    {f : B → B} (ψ : A → A → B) {r₂ : V}
    (hMovesC : ∀ b, ¬ M.le (dC.d (obsC.apply b) (obsC.apply (f b))) (M.add cone.radius r₂))
    {s t : S} {a : Act} (hStep : cone.proc.step s a t)
    {q : A} (hState : ∀ x, (obsB x).apply t = ψ q x)
    (hRef : ∀ x, M.le (dB.d ((obsB x).apply (cone.ref t)) (Diagonal.gap f ψ x)) r₂) :
    ¬ cone.coneSet s :=
  fun hs =>
    have ht : M.le (cone.metric.d t (cone.ref t)) cone.radius :=
      cone.closed s hs t ⟨a, hStep⟩
    have hApprox : approx dB ψ (fun x => (obsB x).apply (cone.ref t)) cone.radius :=
      ⟨q, fun x =>
        M.le_trans
          (DissipativeOpen.OrderedScale.le_of_eq M
            (congrArg (fun u => dB.d u ((obsB x).apply (cone.ref t))) (hState x).symm))
          (M.le_trans (hDPI_B x t (cone.ref t)) ht)⟩
    catalytic_compression_diagonal hDPI_C ψ hMovesC hRef hApprox

/-- **No Catalytic Self-Simulation (`VSimulation.no_catalytic_self_sim`, `0` axioms):**
No absorbing-radius `VSimulation` can track a process `P` across a step `P.step s a s'` whose
target `eval s'` lies within `r₂` of `Diagonal.gap f ψ` whenever `sim.near` binds `ψ q` to
`eval s` and `f` moves a DPI observable beyond `radius + r₂`. -/
theorem _root_.Becoming.Kernel.Enriched.VSimulation.no_catalytic_self_sim
    {V : Type u} {M : OrderedScale V}
    {S : Type v} {Act : Type w} {Q : Type z} {ActQ : Type q} {B : Type u₂} {C : Type v₂}
    {P : Process S Act} {R : Process Q ActQ} (sim : VSimulation M P R)
    {radius r₀ r₂ : V}
    (hAbsorb : ∀ {r : V}, M.le r radius → M.le (sim.gain r) radius)
    {dB : QuasiDist M B} {dC : QuasiDist M C} {obsC : Modal.AdmissibleMap B C}
    (hDPI_C : IsScaleDPI dB dC obsC)
    {f : B → B} (ψ : Q → Q → B) (eval : S → Q → B)
    (hSimApprox : ∀ s q r, sim.near s q r → ∀ x, M.le (dB.d (ψ q x) (eval s x)) r)
    (hMovesC : ∀ b, ¬ M.le (dC.d (obsC.apply b) (obsC.apply (f b))) (M.add radius r₂))
    {s s' : S} {a : Act} (hStep : P.step s a s')
    (hGap : ∀ x, M.le (dB.d (eval s' x) (Diagonal.gap f ψ x)) r₂)
    {q : Q} (hr₀ : M.le r₀ radius) :
    ¬ sim.near s q r₀ :=
  fun hNear =>
    match sim.absorb_step hAbsorb hStep (sim.near_mono hr₀ hNear) with
    | ⟨_, q', _, hNear'⟩ =>
      have hApprox : approx dB ψ (eval s') radius :=
        ⟨q', hSimApprox s' q' radius hNear'⟩
      catalytic_compression_diagonal hDPI_C ψ hMovesC hGap hApprox

/-! ## 5. Concrete `Nat` Non-Vacuous & Exact Sharpness Witnesses -/

/-- Exact `δ`-shift endomap on `Nat`: shifts by `+ δ` below `δ` and `- δ` from `δ` upward. -/
def flipδ (δ b : Nat) : Nat :=
  if b < δ then b + δ else b - δ

/-- Every `b : Nat` is moved by exact `SlackDist.nat` distance `δ` under `flipδ δ`. -/
theorem flipδ_dist (δ b : Nat) : distNat b (flipδ δ b) = δ :=
  match Nat.lt_or_ge b δ with
  | .inl hlt => by
    unfold flipδ
    rw [CoreHelpers.ite_pos' hlt]
    unfold distNat
    rw [sub_eq_zero_of_le (Nat.le_add_right b δ), Nat.zero_add,
      Naturals.add_sub_cancel_left b δ]
  | .inr hge => by
    unfold flipδ
    rw [CoreHelpers.ite_neg' (Nat.not_lt_of_ge hge)]
    unfold distNat
    rw [sub_eq_zero_of_le (Nat.sub_le b δ), Nat.add_zero]
    exact add_right_cancel (b - δ)
      ((Naturals.sub_add_cancel (Nat.sub_le b δ)).trans (Naturals.add_sub_of_le hge).symm)

/-- When `r < δ`, `flipδ δ` moves every value beyond `r` in `natQuasiDist`. -/
theorem flipδ_moves {δ r : Nat} (hlt : r < δ) :
    Diagonal.Moves (fun x y => natQuasiDist.d x y ≤ r) (flipδ δ) :=
  fun b hLe =>
    Nat.not_lt_of_le (Nat.le_trans (Nat.le_of_eq (flipδ_dist δ b).symm) hLe) hlt

/-- `natBufferComponent` executes `flipδ δ` at every `x : Nat` using alternating load/drain
inputs `(δ, 0)` and `(0, δ)`, and realizes `catalytic_load_moves` on pure load `x ↦ x + δ`. -/
theorem natBuffer_flip_witness (δ : Nat) :
    (∀ x, natBufferComponent.step x (if x < δ then (δ, 0) else (0, δ)) (flipδ δ x)) ∧
    (∀ r, r < δ → Diagonal.Moves (fun a b => natQuasiDist.d a b ≤ r) (· + δ)) :=
  ⟨fun x =>
     match Nat.lt_or_ge x δ with
     | .inl hlt => by
       unfold flipδ
       rw [CoreHelpers.ite_pos' hlt, CoreHelpers.ite_pos' hlt]
       exact rfl
     | .inr hge => by
       unfold flipδ
       rw [CoreHelpers.ite_neg' (Nat.not_lt_of_ge hge),
         CoreHelpers.ite_neg' (Nat.not_lt_of_ge hge)]
       exact Naturals.sub_add_cancel hge,
   fun r hlt =>
     catalytic_load_moves natBufferComponent
       (dpi_scale_id natQuasiDist)
       (u := fun _ => (δ, 0)) (f := (· + δ))
       (fun _ => rfl)
       (fun _ => Nat.le_refl _)
       (fun _ => Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add r)) hlt)⟩

/-- Input sequence of `n` consecutive `(0, r + 1)` drains. -/
def drainTraceInputs (r : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (0, r + 1) :: drainTraceInputs r n

theorem drainTraceInputs_length (r : Nat) : ∀ n, (drainTraceInputs r n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (drainTraceInputs_length r n)

theorem natBuffer_drain_trace (r : Nat) :
    ∀ n, Trace (natBufferComponent.toProcess (fun _ u => u = (0, r + 1)))
      (n * (r + 1)) (drainTraceInputs r n) 0
  | 0 => (Nat.zero_mul (r + 1)).symm ▸ .nil 0
  | n + 1 =>
    have hStep : (natBufferComponent.toProcess (fun _ u => u = (0, r + 1))).step
        ((n + 1) * (r + 1)) (0, r + 1) (n * (r + 1)) :=
      ⟨rfl, (Nat.succ_mul n (r + 1)).symm.trans (Nat.add_zero _).symm⟩
    .cons hStep (natBuffer_drain_trace r n)

/-- **Non-Vacuous `natBufferComponent` Drain Witness (`natBuffer_drain_witness`, `0` axioms):**
Starting at `n * (r + 1)`, taking `n` steps of `(0, r + 1)` reaches `0`, obeys
`dissipative_drain_trace_fuel`, and `dissipative_drain_step_far` separates each step by `> r`. -/
theorem natBuffer_drain_witness (n r : Nat) :
    (drainTraceInputs r n).length = n ∧
    Trace (natBufferComponent.toProcess (fun _ u => u = (0, r + 1)))
      (n * (r + 1)) (drainTraceInputs r n) 0 ∧
    ((drainTraceInputs r n).length * (r + 1) + natBufferComponent.storage 0 ≤
      natBufferComponent.storage (n * (r + 1))) ∧
    (∀ k, ¬ (natQuasiDist.d ((k + 1) * (r + 1)) (k * (r + 1)) ≤ r)) :=
  ⟨drainTraceInputs_length r n,
   natBuffer_drain_trace r n,
   dissipative_drain_trace_fuel natBufferComponent
     (fun _ _ hu => hu ▸ ((Nat.zero_add r).symm ▸ Nat.lt_succ_self r))
     (natBuffer_drain_trace r n),
   fun k =>
     dissipative_drain_step_far natBufferComponent (dpi_scale_id natQuasiDist)
       (u := (0, r + 1))
       ((Nat.succ_mul k (r + 1)).symm.trans (Nat.add_zero _).symm)
       ((Nat.zero_add r).symm ▸ Nat.lt_succ_self r)⟩

/-- Constructive `Nat`-valued diagonal unfolding at step `δ`: slot `n + 1` applies `flipδ δ`
to the stage-`n` diagonal value. -/
def natUnfolding (δ : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, x => if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x

theorem natUnfolding_fresh (δ : Nat) : ∀ n a, n < a → ∀ x, natUnfolding δ n a x = 0
  | 0, _, _, _ => rfl
  | n + 1, a, h, x => by
    have ne : a ≠ n + 1 := fun e => Nat.lt_irrefl (n + 1) (e ▸ h)
    show (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = 0
    exact (CoreHelpers.ite_neg' ne).trans (natUnfolding_fresh δ n a (Nat.lt_of_succ_lt h) x)

theorem natUnfolding_zero (δ : Nat) : ∀ n x, natUnfolding δ n 0 x = 0
  | 0, _ => rfl
  | n + 1, x => by
    show (if (0 : Nat) = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n 0 x) = 0
    exact (CoreHelpers.ite_neg' (Naturals.succ_ne_zero n).symm).trans (natUnfolding_zero δ n x)

/-- `natUnfolding δ` constructively witnesses `Diagonal.Unfolds Eq (flipδ δ)`. -/
theorem natUnfolding_unfolds (δ : Nat) : Diagonal.Unfolds Eq (flipδ δ) (natUnfolding δ) where
  keeps n g := fun ⟨a, ha⟩ =>
    match decEq a (n + 1) with
    | isTrue e => ⟨0, fun x => (natUnfolding_zero δ (n + 1) x).trans
        ((natUnfolding_fresh δ n a (e ▸ Nat.lt_succ_self n) x).symm.trans (ha x))⟩
    | isFalse ne => ⟨a, fun x => by
        show (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = g x
        exact (CoreHelpers.ite_neg' ne).trans (ha x)⟩
  chases n := ⟨n + 1, fun x => by
    show (if n + 1 = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n (n + 1) x) =
      flipδ δ (natUnfolding δ n x x)
    exact CoreHelpers.ite_pos' rfl⟩

/-- Every entry produced by `natUnfolding δ` is either `0` or `δ`. -/
theorem natUnfolding_values (δ : Nat) :
    ∀ n a x, natUnfolding δ n a x = 0 ∨ natUnfolding δ n a x = δ
  | 0, _, _ => .inl rfl
  | n + 1, a, x =>
    match decEq a (n + 1) with
    | isTrue e => by
      show (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = 0 ∨
        (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = δ
      rw [CoreHelpers.ite_pos' e]
      match natUnfolding_values δ n x x with
      | .inl h0 =>
        rw [h0]
        match Nat.eq_zero_or_pos δ with
        | .inl hd0 =>
          unfold flipδ
          rw [hd0, CoreHelpers.ite_neg' (Nat.lt_irrefl 0)]
          exact .inl rfl
        | .inr hdPos =>
          unfold flipδ
          rw [CoreHelpers.ite_pos' hdPos, Nat.zero_add]
          exact .inr rfl
      | .inr hd =>
        rw [hd]
        unfold flipδ
        rw [CoreHelpers.ite_neg' (Nat.lt_irrefl δ), sub_eq_zero_of_le (Nat.le_refl δ)]
        exact .inl rfl
    | isFalse ne => by
      show (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = 0 ∨
        (if a = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n a x) = δ
      rw [CoreHelpers.ite_neg' ne]
      exact natUnfolding_values δ n a x

/-- Every diagonal gap of `natUnfolding δ` takes values only in `{0, δ}`. -/
theorem natUnfolding_gap_values (δ n x : Nat) :
    Diagonal.gap (flipδ δ) (natUnfolding δ n) x = 0 ∨
    Diagonal.gap (flipδ δ) (natUnfolding δ n) x = δ := by
  have h := natUnfolding_values δ (n + 1) (n + 1) x
  change (if n + 1 = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n (n + 1) x) = 0 ∨
    (if n + 1 = n + 1 then flipδ δ (natUnfolding δ n x x) else natUnfolding δ n (n + 1) x) = δ at h
  rw [CoreHelpers.ite_pos' rfl] at h
  exact h

/-- **Single-Stage Sharpness Witness (`single_stage_sharpness`, `0` axioms):**
For any shift `δ : Nat`:
1. Whenever `r < δ`, NO family `ψ : Nat → Nat → Nat` `r`-approximates `Diagonal.gap (flipδ δ) ψ`
   (by `catalytic_compression_diagonal` at identity DPI and `r₂ = 0`).
2. Whenever `δ ≤ r`, the constant-identity family `ψ _ x := x` succeeds at `r`. -/
theorem single_stage_sharpness (δ : Nat) :
    (∀ r, r < δ → ∀ (ψ : Nat → Nat → Nat),
      ¬ approx natQuasiDist ψ (Diagonal.gap (flipδ δ) ψ) r) ∧
    (∀ r, δ ≤ r →
      approx natQuasiDist (fun _ x => x)
        (Diagonal.gap (flipδ δ) (fun _ x => x)) r) :=
  ⟨fun r hlt ψ =>
     catalytic_compression_diagonal (dpi_scale_id natQuasiDist) ψ
       (r₁ := r) (r₂ := 0)
       (fun b hLe => flipδ_moves (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_zero r).symm) hlt) b hLe)
       (fun _ => Nat.le_of_eq (distNat_self _)),
   fun _ hle => ⟨0, fun x =>
     Nat.le_trans (Nat.le_of_eq (flipδ_dist δ x)) hle⟩⟩

/-- **Packing Sharpness Witness (`packing_sharpness`, `0` axioms):**
For any shift `δ : Nat` (even OR odd):
1. Whenever `2 * r < δ`, NO finite library `stock : List (Nat → Nat)` `r`-covers every gap
   `Diagonal.gap (flipδ δ) (natUnfolding δ n)` (calling `approx_unfolding_unheld`).
2. Whenever `δ ≤ 2 * r`, the 1-element library `[fun _ => r]` `r`-covers every stage `n`. -/
theorem packing_sharpness (δ : Nat) :
    (∀ r, 2 * r < δ → ∀ stock : List (Nat → Nat),
      ¬ ∀ n, ∃ g, g ∈ stock ∧
        ∀ x, natQuasiDist.d (g x) (Diagonal.gap (flipδ δ) (natUnfolding δ n) x) ≤ r) ∧
    (∀ r, δ ≤ 2 * r → ∀ n, ∃ g, g ∈ [fun _ : Nat => r] ∧
      ∀ x, natQuasiDist.d (g x) (Diagonal.gap (flipδ δ) (natUnfolding δ n) x) ≤ r) :=
  ⟨fun r hlt stock =>
     approx_unfolding_unheld
       (dB := natQuasiDist)
       (fun x y => Nat.le_of_eq (distNat_symm x y))
       (natUnfolding_unfolds δ)
       (fun x _ h => Nat.le_of_eq (h ▸ distNat_self x))
       (r := r)
       (flipδ_moves (Nat.lt_of_le_of_lt (Nat.le_of_eq (Naturals.two_mul r).symm) hlt))
       stock,
   fun r hLe n => ⟨fun _ => r, .head [], fun x => by
     have h2r : δ ≤ r + r := Nat.le_trans hLe (Nat.le_of_eq (Naturals.two_mul r))
     match natUnfolding_gap_values δ n x with
     | .inl h0 =>
       show distNat r (Diagonal.gap (flipδ δ) (natUnfolding δ n) x) ≤ r
       rw [h0]
       unfold distNat
       rw [sub_eq_zero_of_le (Nat.zero_le r), Nat.add_zero, Nat.sub_zero]
       exact Nat.le_refl r
     | .inr hd =>
       show distNat r (Diagonal.gap (flipδ δ) (natUnfolding δ n) x) ≤ r
       rw [hd]
       match Nat.lt_or_ge r δ with
       | .inl hlt =>
         unfold distNat
         rw [sub_eq_zero_of_le (Nat.le_of_lt hlt), Nat.zero_add]
         exact Naturals.le_of_add_le_add_left (k := r)
           ((Naturals.add_sub_of_le (Nat.le_of_lt hlt)).symm ▸ h2r)
       | .inr hge =>
         unfold distNat
         rw [sub_eq_zero_of_le hge, Nat.add_zero]
         exact Nat.sub_le r δ⟩⟩

/-- **Exact Packing Sharpness Characterization (`packing_sharpness_iff`, `0` axioms):**
For ALL `δ, r : Nat` (even or odd): `2 * r < δ` if and only if no finite library
`stock : List (Nat → Nat)` `r`-covers every diagonal gap `Diagonal.gap (flipδ δ) (natUnfolding δ n)`. -/
theorem packing_sharpness_iff (δ r : Nat) :
    (2 * r < δ) ↔
      ∀ stock : List (Nat → Nat),
        ¬ ∀ n, ∃ g, g ∈ stock ∧
          ∀ x, natQuasiDist.d (g x) (Diagonal.gap (flipδ δ) (natUnfolding δ n) x) ≤ r :=
  ⟨fun hlt stock => (packing_sharpness δ).1 r hlt stock,
   fun hNo =>
     match Nat.lt_or_ge (2 * r) δ with
     | .inl hlt => hlt
     | .inr hge => False.elim (hNo [fun _ => r] ((packing_sharpness δ).2 r hge))⟩

end Becoming.CatalyticDiagonal
