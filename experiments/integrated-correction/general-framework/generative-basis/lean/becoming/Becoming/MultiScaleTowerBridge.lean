import Becoming.MultiScaleViability
import Becoming.Tower
import Becoming.LaxChain

/-!
# Multi-scale viability bridge to `Becoming.Tower` (`Becoming.MultiScaleTowerBridge`)

Upward concrete bridge connecting `Becoming.MultiScaleViability.LaxSim` to `Becoming.Tower`:
recursive tower composition (`LaxSim.TowerSimPack`, `LaxSim.towerSim`), flow/uptake sampling
identities (`Tower.flow_once`, `Tower.uptake_sample`, `Tower.uptake_reads`), and scale-invariant
downward viability kernel transfer (`towerProcess`, `towerLevelSim`, `towerFlowSimPack`,
`towerDirectLaxSim`, `tower_kernel_transfer`).

The tower composition is `Becoming.LaxChain`'s `LaxSim.chain` at the refinements `T.refine`
(`LaxSim.TowerSimPack` is `LaxSim.ChainPack` there), so the composed stock-tower simulation's
slack is read off `LaxSim.chain_eps` and `LaxSim.chain_eta`: no boundary slack, and excursion
slack the sum of the per-level uptake bounds (`towerFlowSimPack_eps`, `towerFlowSimPack_eta`).
(Paragraph AI-written, 29 November 2026.)

Extracted in Wave 3 (`ECW3`) so `Becoming.MultiScaleViability` drops `import Becoming.Tower`
while keeping every fully qualified `Becoming.*` declaration name and type signature identical.

AI-written, 27 November 2026. Every declaration compiles with an empty axiom report (`0` axioms).
-/

namespace Becoming

open Generative

namespace LaxSim

/-- Bundled result of composing `n + 1` tower levels down to level `0`: the chain pack of
`T.refine`. -/
abbrev TowerSimPack {F C : Type} [DecidableEq F] (T : Tower F C)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (M_at : ∀ n, SlackDist (S_at n))
    (epoch_at : ∀ n, Nat → S_at (n + 1) → Prop)
    (n : Nat) :=
  ChainPack T.refine S_at A_at P_at M_at epoch_at n

/-- Recursive composition of contractive simulations along a `Becoming.Tower`, producing a
    simulation from level `n + 1` to level `0` along `T.reads (n + 1)`. -/
def towerSim {F C : Type} [DecidableEq F] (T : Tower F C)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (π_step : ∀ n, S_at (n + 1) → S_at n)
    (M_at : ∀ n, SlackDist (S_at n))
    (sim_step : ∀ n, LaxSim (P_at (n + 1)) (P_at n) (π_step n) (T.refine n) (M_at n))
    (compat : ∀ n j q, (sim_step (n + 1)).EpochQ j q → (sim_step n).Epoch j q)
    (μ_step : Nat → Nat → Nat)
    (μ_mono : ∀ n {a b}, a ≤ b → μ_step n a ≤ μ_step n b)
    (lip : ∀ n x y, (M_at n).d (π_step n x) (π_step n y) ≤ μ_step n ((M_at (n + 1)).d x y))
    (Δ_step : Nat → Nat)
    (absorb : ∀ n, (sim_step (n + 1)).α (Δ_step n) + (sim_step (n + 1)).ε ≤ Δ_step n) :
    ∀ n, TowerSimPack T S_at A_at P_at M_at (fun k => (sim_step k).Epoch) n :=
  chain T.refine S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb

end LaxSim

/-! ## Tower flow-stock instantiation of `LaxSim` and `TowerSimPack` -/

/-- Every level of a `Tower` automatically lists each relatum once (`Flow.sample_once`). -/
theorem Tower.flow_once {F C : Type} [DecidableEq F] (T : Tower F C) (n : Nat) :
    (T.flow n).Once :=
  T.flow_sample n ▸ Flow.sample_once (T.refine n)

/-- Coarse uptake on `cs` at level `n` equals summed fine uptake across `span (T.refine n) k`. -/
theorem Tower.uptake_sample {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C)
    (n k : Nat) :
    (T.flow n).uptake cs k = total (span (T.refine n) k) ((T.flow (n + 1)).uptake cs) := by
  change total cs ((T.flow n).taken k) =
    total (span (T.refine n) k) (fun j => total cs ((T.flow (n + 1)).taken j))
  rw [T.flow_sample n]
  have hswap : total cs (fun c => total (span (T.refine n) k) (fun j => (T.flow (n + 1)).taken j c)) =
      total (span (T.refine n) k) (fun j => total cs ((T.flow (n + 1)).taken j)) :=
    total_swap (fun c j => (T.flow (n + 1)).taken j c) (span (T.refine n) k) cs
  refine (total_congr_on (as := cs) fun c _ => ?_).trans hswap
  exact Flow.sample_taken (T.refine n) (T.flow_once (n + 1)) k c

theorem total_span_steps (q : Nat → Nat) {σ : Nat → Nat} (strict : Strict σ) :
    ∀ n T, total (steps T n) (fun j => total (span σ j) q) =
      total (steps (σ T) (σ (T + n) - σ T)) q
  | 0, T => (congrArg (fun k => total (steps (σ T) k) q)
      (sub_eq_zero_of_le (Nat.le_refl (σ T)))).symm
  | n + 1, T => by
    have hT : σ T ≤ σ (T + 1) := Nat.le_of_lt (strict T)
    have hTn : σ (T + 1) ≤ σ (T + (n + 1)) :=
      strict_mono_le strict (Nat.succ_le_succ (Nat.le_add_right T n))
    have split : (σ (T + 1) - σ T) + (σ (T + (n + 1)) - σ (T + 1)) = σ (T + (n + 1)) - σ T :=
      (Nat.add_comm _ _).trans (CoreHelpers.sub_sub_cancel_mono hT hTn)
    have ih := total_span_steps q strict n (T + 1)
    have shift : T + 1 + n = T + (n + 1) := Nat.add_right_comm T 1 n
    rw [shift] at ih
    calc total (steps T (n + 1)) (fun j => total (span σ j) q)
        = total (span σ T) q + total (steps (T + 1) n) (fun j => total (span σ j) q) := rfl
      _ = total (steps (σ T) (σ (T + 1) - σ T)) q +
            total (steps (σ (T + 1)) (σ (T + (n + 1)) - σ (T + 1))) q :=
          congrArg (total (span σ T) q + ·) ih
      _ = total (steps (σ T) (σ (T + 1) - σ T)) q +
            total (steps (σ T + (σ (T + 1) - σ T)) (σ (T + (n + 1)) - σ (T + 1))) q := by
          rw [add_sub_of_le hT]
      _ = total (steps (σ T) ((σ (T + 1) - σ T) + (σ (T + (n + 1)) - σ (T + 1)))) q :=
          (total_steps_add q (σ T) _ _).symm
      _ = total (steps (σ T) (σ (T + (n + 1)) - σ T)) q :=
          congrArg (fun m => total (steps (σ T) m) q) split

theorem total_span_comp (q : Nat → Nat) {σ τ : Nat → Nat}
    (strictσ : Strict σ) (strictτ : Strict τ) (k : Nat) :
    total (span (fun s => σ (τ s)) k) q = total (span τ k) (fun j => total (span σ j) q) := by
  unfold span
  have h := (total_span_steps q strictσ (τ (k + 1) - τ k) (τ k)).symm
  rwa [add_sub_of_le (Nat.le_of_lt (strictτ k))] at h

/-- Coarsest level-0 uptake on `cs` equals summed fine uptake across `span (T.reads (n + 1)) k`. -/
theorem Tower.uptake_reads {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C)
    (n k : Nat) :
    (T.flow 0).uptake cs k = total (span (T.reads (n + 1)) k) ((T.flow (n + 1)).uptake cs) := by
  induction n with
  | zero => exact T.uptake_sample cs 0 k
  | succ n ih =>
    calc (T.flow 0).uptake cs k
        = total (span (T.reads (n + 1)) k) ((T.flow (n + 1)).uptake cs) := ih
      _ = total (span (T.reads (n + 1)) k)
            (fun j => total (span (T.refine (n + 1)) j) ((T.flow (n + 2)).uptake cs)) :=
          total_congr_on fun j _ => T.uptake_sample cs (n + 1) j
      _ = total (span (T.reads (n + 2)) k) ((T.flow (n + 2)).uptake cs) :=
          (total_span_comp ((T.flow (n + 2)).uptake cs)
            (T.strict (n + 1)) (T.reads_strict (n + 1)) k).symm

/-- Time-and-stock process at level `n` of a `Tower` for condition family `cs`. -/
def towerProcess {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C) (n : Nat) :
    Process (Nat × Nat) Unit :=
  ⟨fun s _ s' => s'.1 = s.1 + 1 ∧ s'.2 = (T.web n).stock cs (s.1 + 1)⟩

theorem towerProcess_trace {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C)
    (n : Nat) :
    ∀ {w : List Unit} {t₀ : Nat} {s s' : Nat × Nat},
      s = (t₀, (T.web n).stock cs t₀) →
      Trace (towerProcess T cs n) s w s' →
      s' = (t₀ + w.length, (T.web n).stock cs (t₀ + w.length))
  | [], _, _, _, ep, .nil _ => ep
  | _ :: rest, t₀, _, _, ep, .cons step tr => by
    obtain ⟨h1, h2⟩ := step
    subst ep
    have ep' : _ = (t₀ + 1, (T.web n).stock cs (t₀ + 1)) := Prod.ext h1 h2
    have htr := towerProcess_trace T cs n ep' tr
    rwa [Nat.add_right_comm t₀ 1 rest.length] at htr

theorem total_steps_mono (q : Nat → Nat) {T m N : Nat} (hle : m ≤ N) :
    total (steps T m) q ≤ total (steps T N) q := by
  have heq : m + (N - m) = N := add_sub_of_le hle
  rw [← heq, total_steps_add q T m (N - m)]
  exact Nat.le_add_right _ _

/-- Adjacent-level projection coarsening time via `T.refine n` while preserving stock verbatim. -/
def towerProj {F C : Type} [DecidableEq F] (T : Tower F C) (n : Nat) (s : Nat × Nat) : Nat × Nat :=
  (coarsenIndex (T.refine n) s.1, s.2)

/-- Canonical stock-drop slack metric on `Nat × Nat`. -/
def towerDropDist : SlackDist (Nat × Nat) :=
  SlackDist.pullback Prod.snd SlackDist.drop

def towerSimToLevel {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C)
    (n m : Nat) (σ : Nat → Nat) (strict : Strict σ)
    (web_eq : T.web m = (T.web (n + 1)).sample σ)
    (uptake_eq : ∀ k, (T.flow m).uptake cs k = total (span σ k) ((T.flow (n + 1)).uptake cs))
    (bal : (T.flow (n + 1)).Balances (T.web (n + 1)))
    (η : Nat) (uptakeBound : ∀ k, (T.flow m).uptake cs k ≤ η) :
    LaxSim (towerProcess T cs (n + 1)) (towerProcess T cs m)
      (fun s => (coarsenIndex σ s.1, s.2)) σ towerDropDist where
  strict := strict
  Epoch t s := s = (t, (T.web (n + 1)).stock cs t)
  EpochQ k q := q = (k, (T.web m).stock cs k)
  epoch_step t s a s' ep step := by
    obtain ⟨h1, h2⟩ := step
    subst ep
    exact Prod.ext h1 h2
  epoch_proj k s ep := by
    subst ep
    have hstock : (T.web (n + 1)).stock cs (σ k) = (T.web m).stock cs k := by
      rw [web_eq]; rfl
    exact Prod.ext (coarsenIndex_sample strict k) hstock
  α _ := 0
  β := id
  α_mono _ := Nat.le_refl 0
  β_mono le := le
  β_ge_id _ := Nat.le_refl _
  ε := 0
  η := η
  sim_block k s q r w s' ep epQ _ w_len tr := by
    have hlen : σ k + w.length = σ (k + 1) :=
      w_len.symm ▸ add_sub_of_le (Nat.le_of_lt (strict k))
    have hs' := hlen ▸ towerProcess_trace T cs (n + 1) ep tr
    refine ⟨(), (k + 1, (T.web m).stock cs (k + 1)), ?_, rfl, ?_⟩
    · subst epQ; exact ⟨rfl, rfl⟩
    have hstock : (T.web (n + 1)).stock cs (σ (k + 1)) = (T.web m).stock cs (k + 1) := by
      rw [web_eq]; rfl
    change (T.web m).stock cs (k + 1) - s'.2 ≤ 0
    rw [hs', hstock, sub_eq_zero_of_le (Nat.le_refl _)]
    exact Nat.le_refl 0
  excursion k s q r w₁ u ep epQ _ w₁_lt tr := by
    have hu := towerProcess_trace T cs (n + 1) ep tr
    have hstock : (T.web m).stock cs k = (T.web (n + 1)).stock cs (σ k) := by
      rw [web_eq]; rfl
    have hacc := bal.accumulates cs (σ k) w₁.length
    have hle : (T.web (n + 1)).stock cs (σ k) ≤
        (T.web (n + 1)).stock cs (σ k + w₁.length) + total (steps (σ k) w₁.length) ((T.flow (n + 1)).uptake cs) :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hacc.symm)
    have hdrop : (T.web (n + 1)).stock cs (σ k) - (T.web (n + 1)).stock cs (σ k + w₁.length) ≤
        total (steps (σ k) w₁.length) ((T.flow (n + 1)).uptake cs) :=
      Naturals.sub_le_of_le_add hle
    have hmono : total (steps (σ k) w₁.length) ((T.flow (n + 1)).uptake cs) ≤ (T.flow m).uptake cs k := by
      rw [uptake_eq k]
      exact total_steps_mono ((T.flow (n + 1)).uptake cs) (Nat.le_of_lt w₁_lt)
    change q.2 - u.2 ≤ id r + η
    rw [epQ, hu, hstock]
    exact Nat.le_trans hdrop (Nat.le_trans hmono (Nat.le_trans (uptakeBound k) (Nat.le_add_left η r)))

/-- **Adjacent-level `LaxSim` on any balanced `Tower`**: transfers level `n + 1` to level `n`
    along `T.refine n` with `α := fun _ => 0`, `ε := 0`, `β := id`, `η := η` from coarse uptake
    bound `(T.flow n).uptake cs k ≤ η` (no `Once` or stride-bound premise required). -/
def towerLevelSim {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C) (n : Nat)
    (bal : (T.flow (n + 1)).Balances (T.web (n + 1)))
    (η : Nat) (uptakeBound : ∀ k, (T.flow n).uptake cs k ≤ η) :
    LaxSim (towerProcess T cs (n + 1)) (towerProcess T cs n)
      (towerProj T n) (T.refine n) towerDropDist :=
  towerSimToLevel T cs n n (T.refine n) (T.strict n) (T.web_sample n) (T.uptake_sample cs n)
    bal η uptakeBound

/-- **Concrete `TowerSimPack` via `LaxSim.towerSim`** from level `n + 1` to level `0` along `T.reads (n + 1)`. -/
def towerFlowSimPack {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C)
    (bal : ∀ n, (T.flow (n + 1)).Balances (T.web (n + 1)))
    (η_at : Nat → Nat) (uptakeBound : ∀ n k, (T.flow n).uptake cs k ≤ η_at n)
    (n : Nat) :
    LaxSim.TowerSimPack T (fun _ => Nat × Nat) (fun _ => Unit)
      (towerProcess T cs) (fun _ => towerDropDist)
      (fun k t s => s = (t, (T.web (k + 1)).stock cs t)) n :=
  LaxSim.towerSim T (fun _ => Nat × Nat) (fun _ => Unit)
    (towerProcess T cs) (towerProj T) (fun _ => towerDropDist)
    (fun k => towerLevelSim T cs k (bal k) (η_at k) (uptakeBound k))
    (fun _ _ _ h => h) (fun _ => id) (fun _ _ _ le => le) (fun _ _ _ => Nat.le_refl _)
    (fun _ => 0) (fun _ => Nat.le_refl 0) n

/-- The composed stock-tower simulation has no boundary slack, at every depth
(`LaxSim.chain_eps` with zero absorbing radii and identity moduli). -/
theorem towerFlowSimPack_eps {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C)
    (bal : ∀ n, (T.flow (n + 1)).Balances (T.web (n + 1)))
    (η_at : Nat → Nat) (uptakeBound : ∀ n k, (T.flow n).uptake cs k ≤ η_at n)
    (n : Nat) :
    (towerFlowSimPack T cs bal η_at uptakeBound n).sim.ε = 0 :=
  calc (towerFlowSimPack T cs bal η_at uptakeBound n).sim.ε
      = 0 + total (steps 0 n) (fun k => LaxSim.chainMod (fun _ => id) k 0) :=
        LaxSim.chain_eps T.refine (fun _ => Nat × Nat) (fun _ => Unit)
          (towerProcess T cs) (towerProj T) (fun _ => towerDropDist)
          (fun k => towerLevelSim T cs k (bal k) (η_at k) (uptakeBound k))
          (fun _ _ _ h => h) (fun _ => id) (fun _ _ _ le => le) (fun _ _ _ => Nat.le_refl _)
          (fun _ => 0) (fun _ => Nat.le_refl 0) n
    _ = total (steps 0 n) (fun k => LaxSim.chainMod (fun _ => id) k 0) := Nat.zero_add _
    _ = total (steps 0 n) (fun _ => 0) :=
        total_congr_on fun k _ => (LaxSim.chainMod_id k 0 : LaxSim.chainMod (fun _ => id) k 0 = 0)
    _ = 0 := total_zero (steps 0 n)

/-- Its excursion slack is the sum of the per-level uptake bounds of levels `0` to `n`
(`LaxSim.chain_eta`). (`tower_kernel_transfer` goes through one direct simulation and needs
only the level-`0` bound.) -/
theorem towerFlowSimPack_eta {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C)
    (bal : ∀ n, (T.flow (n + 1)).Balances (T.web (n + 1)))
    (η_at : Nat → Nat) (uptakeBound : ∀ n k, (T.flow n).uptake cs k ≤ η_at n)
    (n : Nat) :
    (towerFlowSimPack T cs bal η_at uptakeBound n).sim.η = total (steps 0 (n + 1)) η_at :=
  calc (towerFlowSimPack T cs bal η_at uptakeBound n).sim.η
      = η_at 0 + total (steps 0 n)
          (fun k => LaxSim.chainMod (fun _ => id) k (id 0 + η_at (k + 1))) :=
        LaxSim.chain_eta T.refine (fun _ => Nat × Nat) (fun _ => Unit)
          (towerProcess T cs) (towerProj T) (fun _ => towerDropDist)
          (fun k => towerLevelSim T cs k (bal k) (η_at k) (uptakeBound k))
          (fun _ _ _ h => h) (fun _ => id) (fun _ _ _ le => le) (fun _ _ _ => Nat.le_refl _)
          (fun _ => 0) (fun _ => Nat.le_refl 0) n
    _ = η_at 0 + total (steps 0 n) (fun k => η_at (k + 1)) :=
        congrArg (η_at 0 + ·) (total_congr_on fun k _ =>
          ((LaxSim.chainMod_id k (id 0 + η_at (k + 1))).trans (Nat.zero_add (η_at (k + 1))) :
            LaxSim.chainMod (fun _ => id) k (id 0 + η_at (k + 1)) = η_at (k + 1)))
    _ = η_at 0 + total (steps (0 + 1) n) η_at :=
        congrArg (η_at 0 + ·) (total_steps_succ η_at 0 n).symm
    _ = total (steps 0 (n + 1)) η_at := rfl

/-- **Scale-invariant direct `LaxSim`** from level `n + 1` to level `0` along `T.reads (n + 1)`
    with level-independent excursion slack `η := U₀` (mirroring `Tower.changes_within`). -/
def towerDirectLaxSim {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C) (n : Nat)
    (bal : (T.flow (n + 1)).Balances (T.web (n + 1)))
    (U₀ : Nat) (coarseBound : ∀ k, (T.flow 0).uptake cs k ≤ U₀) :
    LaxSim (towerProcess T cs (n + 1)) (towerProcess T cs 0)
      (fun s => (coarsenIndex (T.reads (n + 1)) s.1, s.2)) (T.reads (n + 1)) towerDropDist :=
  towerSimToLevel T cs n 0 (T.reads (n + 1)) (T.reads_strict (n + 1))
    (T.web_zero (n + 1)) (T.uptake_reads cs n) bal U₀ coarseBound

theorem towerProcess_trace_replicate {F C : Type} [DecidableEq F]
    (T : Tower F C) (cs : List C) (n : Nat) :
    ∀ (d t₀ : Nat),
      Trace (towerProcess T cs n) (t₀, (T.web n).stock cs t₀) (List.replicate d ())
        (t₀ + d, (T.web n).stock cs (t₀ + d))
  | 0, _ => .nil _
  | d + 1, t₀ =>
    .cons ⟨rfl, rfl⟩
      (Eq.subst (motive := fun x => Trace (towerProcess T cs n)
          (t₀ + 1, (T.web n).stock cs (t₀ + 1)) (List.replicate d ()) (x, (T.web n).stock cs x))
        (Nat.add_right_comm t₀ 1 d) (towerProcess_trace_replicate T cs n d (t₀ + 1)))

/-- **Scale-invariant downward viability transfer across a `Tower`** via `lax_kernel_of_kernel`:
    if level `0` stays at or above `thr + U₀`, then level `n + 1` stays at or above `thr` at every
    fine step `t ≥ T.reads (n + 1) 0` (independent of refinement depth `n`). -/
theorem tower_kernel_transfer {F C : Type} [DecidableEq F] (T : Tower F C) (cs : List C) (n : Nat)
    (bal : (T.flow (n + 1)).Balances (T.web (n + 1)))
    (thr U₀ : Nat) (coarseBound : ∀ k, (T.flow 0).uptake cs k ≤ U₀)
    (coarseSafe : ∀ s, thr + U₀ ≤ (T.web 0).stock cs s) :
    ∀ t, T.reads (n + 1) 0 ≤ t → thr ≤ (T.web (n + 1)).stock cs t := by
  have kernelQ : Viability.Kernel (towerProcess T cs 0) (fun q => thr + U₀ ≤ q.2)
      (0, (T.web 0).stock cs 0) := by
    intro q ⟨w, tr⟩
    have hq := towerProcess_trace T cs 0 rfl tr
    rw [hq, Nat.zero_add]
    exact coarseSafe w.length
  have hstart : (coarsenIndex (T.reads (n + 1)) (T.reads (n + 1) 0),
      (T.web (n + 1)).stock cs (T.reads (n + 1) 0)) = (0, (T.web 0).stock cs 0) :=
    Prod.ext (coarsenIndex_sample (T.reads_strict (n + 1)) 0)
      (congrArg (fun W : Web F C => W.stock cs 0) (T.web_zero (n + 1)).symm)
  have kernelS : Viability.Kernel (towerProcess T cs (n + 1)) (fun u => thr ≤ u.2)
      (T.reads (n + 1) 0, (T.web (n + 1)).stock cs (T.reads (n + 1) 0)) :=
    lax_kernel_of_kernel (towerDirectLaxSim T cs n bal U₀ coarseBound) 0 (Nat.le_refl 0)
      (fun q u gq hd => by
        have h1 : thr + U₀ ≤ q.2 := gq
        have h2 : q.2 - u.2 ≤ U₀ := Nat.le_trans hd (Nat.le_of_eq (Nat.zero_add U₀))
        exact le_of_add_le_add_right U₀
          (Nat.le_trans h1 (Nat.le_trans (CoreHelpers.le_sub_add_nat q.2 u.2)
            (Nat.le_trans (Nat.add_le_add_right h2 u.2) (Nat.le_of_eq (Nat.add_comm U₀ u.2))))))
      rfl (hstart ▸ kernelQ)
  intro t ht
  have heq : T.reads (n + 1) 0 + (t - T.reads (n + 1) 0) = t := add_sub_of_le ht
  have tr : Trace (towerProcess T cs (n + 1))
      (T.reads (n + 1) 0, (T.web (n + 1)).stock cs (T.reads (n + 1) 0))
      (List.replicate (t - T.reads (n + 1) 0) ()) (t, (T.web (n + 1)).stock cs t) :=
    Eq.subst (motive := fun x => Trace (towerProcess T cs (n + 1))
        (T.reads (n + 1) 0, (T.web (n + 1)).stock cs (T.reads (n + 1) 0))
        (List.replicate (t - T.reads (n + 1) 0) ()) (x, (T.web (n + 1)).stock cs x))
      heq (towerProcess_trace_replicate T cs (n + 1) (t - T.reads (n + 1) 0) (T.reads (n + 1) 0))
  exact kernelS (t, (T.web (n + 1)).stock cs t) ⟨_, tr⟩

end Becoming
