import Becoming.MultiScaleViability
import Becoming.Tower

/-!
# Chains of lax simulations: accumulated slack and kernel transfer (`Becoming.LaxChain`)

`LaxSim.comp` composes two lax simulations. This module composes any number of them along a
family of refinements `ρ 0, ρ 1, …` and states what the composition accumulates.

* **The chain.** Given links `sim_step n` from level `n + 1` to level `n` along `ρ n`, adjacent
  epochs compatible, projections Lipschitz with monotone moduli `μ_step n`, and for each finer
  link `n + 1` an absorbing radius `Δ_step n`, `LaxSim.chain` composes the links from level
  `n + 1` down to level `0` along `readsAlong ρ (n + 1)` (`LaxSim.ChainPack`).
* **Accumulated slack in per-link data, for every depth.** The composed boundary slack is the
  coarsest link's slack plus, for each finer link `k + 1`, its absorbing radius `Δ_step k`
  pushed through the moduli `μ_0 ∘ … ∘ μ_k` (`LaxSim.chain_eps`); the composed excursion slack is
  the coarsest link's plus, for each finer link `k + 1`, `β_{k+1} (Δ_step k) + η_{k+1}` pushed
  through the same moduli (`LaxSim.chain_eta`). The composed gains are the coarsest link's
  (`LaxSim.chain_alpha`, `LaxSim.chain_beta`).
* **Kernel transfer through the chain.** A certificate at level `0` and one radius absorbing the
  accumulated boundary slack under the coarsest gain give a kernel at level `n + 1`, with the
  hypotheses stated in per-link data only (`lax_kernel_of_chain_certificate`).

Limits. The condition is sufficient, not necessary, and the margin is not claimed attained:
`LaxSim.comp` charges each finer link its absorbing radius once in the boundary slack and again
in the excursion slack. Only contractive links are composed (each finer link needs an absorbing
radius); additive links (`α = id`, as in `LaxSim.compAdditive`) are not covered.
`towerFlowSimPack` and `WitnessChain.tower` have identity moduli; `WitnessChain.doubleTower` has
moduli `d ↦ 2 d` on two links, where the identity is refuted as a modulus
(`WitnessChain.identity_not_modulus`).

29 November 2026. Every declaration compiles with an empty axiom report.
-/

namespace Becoming

open Generative

namespace LaxSim

/-- Bundled result of composing `n + 1` links down to level `0`. -/
structure ChainPack (ρ : Nat → Nat → Nat)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (M_at : ∀ n, SlackDist (S_at n))
    (epoch_at : ∀ n, Nat → S_at (n + 1) → Prop)
    (n : Nat) where
  π : S_at (n + 1) → S_at 0
  sim : LaxSim (P_at (n + 1)) (P_at 0) π (readsAlong ρ (n + 1)) (M_at 0)
  ep_eq : sim.Epoch = epoch_at n
  μ : Nat → Nat
  μ_mono : ∀ {a b}, a ≤ b → μ a ≤ μ b
  lip : ∀ x y, (M_at 0).d (π x) (π y) ≤ μ ((M_at (n + 1)).d x y)

/-- Recursive composition of contractive links along a refinement family: link `n` runs from
level `n + 1` to level `n` along `ρ n`; the result runs from level `n + 1` to level `0` along
`readsAlong ρ (n + 1)`, each finer link composed by `LaxSim.comp` with its absorbing radius. -/
def chain (ρ : Nat → Nat → Nat)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (π_step : ∀ n, S_at (n + 1) → S_at n)
    (M_at : ∀ n, SlackDist (S_at n))
    (sim_step : ∀ n, LaxSim (P_at (n + 1)) (P_at n) (π_step n) (ρ n) (M_at n))
    (compat : ∀ n j q, (sim_step (n + 1)).EpochQ j q → (sim_step n).Epoch j q)
    (μ_step : Nat → Nat → Nat)
    (μ_mono : ∀ n {a b}, a ≤ b → μ_step n a ≤ μ_step n b)
    (lip : ∀ n x y, (M_at n).d (π_step n x) (π_step n y) ≤ μ_step n ((M_at (n + 1)).d x y))
    (Δ_step : Nat → Nat)
    (absorb : ∀ n, (sim_step (n + 1)).α (Δ_step n) + (sim_step (n + 1)).ε ≤ Δ_step n) :
    ∀ n, ChainPack ρ S_at A_at P_at M_at (fun k => (sim_step k).Epoch) n
  | 0 =>
    { π := π_step 0
      sim := sim_step 0
      ep_eq := rfl
      μ := μ_step 0
      μ_mono := fun le => μ_mono 0 le
      lip := lip 0 }
  | n + 1 =>
    let pack := chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n
    let compat' : ∀ j q, (sim_step (n + 1)).EpochQ j q → pack.sim.Epoch j q :=
      fun j q hq => Eq.mpr (congrFun (congrFun pack.ep_eq j) q) (compat n j q hq)
    let sim' := comp (sim_step (n + 1)) pack.sim compat'
      pack.μ (fun le => pack.μ_mono le) pack.lip (Δ_step n) (absorb n)
    { π := fun s => pack.π (π_step (n + 1) s)
      sim := sim'
      ep_eq := rfl
      μ := fun d => pack.μ (μ_step (n + 1) d)
      μ_mono := fun le => pack.μ_mono (μ_mono (n + 1) le)
      lip := fun x y =>
        Nat.le_trans (pack.lip (π_step (n + 1) x) (π_step (n + 1) y))
          (pack.μ_mono (lip (n + 1) x y)) }

/-- The composed Lipschitz modulus `μ_0 ∘ … ∘ μ_n`. -/
def chainMod (μ_step : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => μ_step 0
  | n + 1 => fun d => chainMod μ_step n (μ_step (n + 1) d)

/-- With identity moduli, the composed modulus is the identity. -/
theorem chainMod_id : ∀ k d, chainMod (fun _ d => d) k d = d
  | 0, _ => rfl
  | k + 1, d => chainMod_id k d

/-- The composed projection from level `n + 1` to level `0`. -/
def chainProj {S_at : Nat → Type} (π_step : ∀ n, S_at (n + 1) → S_at n) :
    ∀ n, S_at (n + 1) → S_at 0
  | 0 => π_step 0
  | n + 1 => fun s => chainProj π_step n (π_step (n + 1) s)

/-- The definition read off, used to state the transfer in per-link data: the projection of the
chain is `chainProj`. -/
theorem chain_proj (ρ : Nat → Nat → Nat)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (π_step : ∀ n, S_at (n + 1) → S_at n)
    (M_at : ∀ n, SlackDist (S_at n))
    (sim_step : ∀ n, LaxSim (P_at (n + 1)) (P_at n) (π_step n) (ρ n) (M_at n))
    (compat : ∀ n j q, (sim_step (n + 1)).EpochQ j q → (sim_step n).Epoch j q)
    (μ_step : Nat → Nat → Nat)
    (μ_mono : ∀ n {a b}, a ≤ b → μ_step n a ≤ μ_step n b)
    (lip : ∀ n x y, (M_at n).d (π_step n x) (π_step n y) ≤ μ_step n ((M_at (n + 1)).d x y))
    (Δ_step : Nat → Nat)
    (absorb : ∀ n, (sim_step (n + 1)).α (Δ_step n) + (sim_step (n + 1)).ε ≤ Δ_step n) :
    ∀ n s, (chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n).π s =
      chainProj π_step n s
  | 0, _ => rfl
  | n + 1, s =>
    chain_proj ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n
      (π_step (n + 1) s)

/-- The definition read off, used to state the transfer in per-link data: the modulus of the
chain is `chainMod`. -/
theorem chain_mod (ρ : Nat → Nat → Nat)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (π_step : ∀ n, S_at (n + 1) → S_at n)
    (M_at : ∀ n, SlackDist (S_at n))
    (sim_step : ∀ n, LaxSim (P_at (n + 1)) (P_at n) (π_step n) (ρ n) (M_at n))
    (compat : ∀ n j q, (sim_step (n + 1)).EpochQ j q → (sim_step n).Epoch j q)
    (μ_step : Nat → Nat → Nat)
    (μ_mono : ∀ n {a b}, a ≤ b → μ_step n a ≤ μ_step n b)
    (lip : ∀ n x y, (M_at n).d (π_step n x) (π_step n y) ≤ μ_step n ((M_at (n + 1)).d x y))
    (Δ_step : Nat → Nat)
    (absorb : ∀ n, (sim_step (n + 1)).α (Δ_step n) + (sim_step (n + 1)).ε ≤ Δ_step n) :
    ∀ n d, (chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n).μ d =
      chainMod μ_step n d
  | 0, _ => rfl
  | n + 1, d =>
    chain_mod ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n
      (μ_step (n + 1) d)

/-- The definition read off, used to state the transfer in per-link data: the boundary gain of
the chain is the coarsest link's. -/
theorem chain_alpha (ρ : Nat → Nat → Nat)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (π_step : ∀ n, S_at (n + 1) → S_at n)
    (M_at : ∀ n, SlackDist (S_at n))
    (sim_step : ∀ n, LaxSim (P_at (n + 1)) (P_at n) (π_step n) (ρ n) (M_at n))
    (compat : ∀ n j q, (sim_step (n + 1)).EpochQ j q → (sim_step n).Epoch j q)
    (μ_step : Nat → Nat → Nat)
    (μ_mono : ∀ n {a b}, a ≤ b → μ_step n a ≤ μ_step n b)
    (lip : ∀ n x y, (M_at n).d (π_step n x) (π_step n y) ≤ μ_step n ((M_at (n + 1)).d x y))
    (Δ_step : Nat → Nat)
    (absorb : ∀ n, (sim_step (n + 1)).α (Δ_step n) + (sim_step (n + 1)).ε ≤ Δ_step n) :
    ∀ n r,
      (chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n).sim.α r =
        (sim_step 0).α r
  | 0, _ => rfl
  | n + 1, r =>
    chain_alpha ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n r

/-- The definition read off, used to state the transfer in per-link data: the excursion gain of
the chain is the coarsest link's. -/
theorem chain_beta (ρ : Nat → Nat → Nat)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (π_step : ∀ n, S_at (n + 1) → S_at n)
    (M_at : ∀ n, SlackDist (S_at n))
    (sim_step : ∀ n, LaxSim (P_at (n + 1)) (P_at n) (π_step n) (ρ n) (M_at n))
    (compat : ∀ n j q, (sim_step (n + 1)).EpochQ j q → (sim_step n).Epoch j q)
    (μ_step : Nat → Nat → Nat)
    (μ_mono : ∀ n {a b}, a ≤ b → μ_step n a ≤ μ_step n b)
    (lip : ∀ n x y, (M_at n).d (π_step n x) (π_step n y) ≤ μ_step n ((M_at (n + 1)).d x y))
    (Δ_step : Nat → Nat)
    (absorb : ∀ n, (sim_step (n + 1)).α (Δ_step n) + (sim_step (n + 1)).ε ≤ Δ_step n) :
    ∀ n r,
      (chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n).sim.β r =
        (sim_step 0).β r
  | 0, _ => rfl
  | n + 1, r =>
    chain_beta ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n r

/-- **Accumulated boundary slack.** For every depth `n`, the boundary slack of `n + 1` composed
links is the coarsest link's slack plus, for each finer link `k + 1`, its absorbing radius
`Δ_step k` pushed through the moduli `μ_0 ∘ … ∘ μ_k` below it. -/
theorem chain_eps (ρ : Nat → Nat → Nat)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (π_step : ∀ n, S_at (n + 1) → S_at n)
    (M_at : ∀ n, SlackDist (S_at n))
    (sim_step : ∀ n, LaxSim (P_at (n + 1)) (P_at n) (π_step n) (ρ n) (M_at n))
    (compat : ∀ n j q, (sim_step (n + 1)).EpochQ j q → (sim_step n).Epoch j q)
    (μ_step : Nat → Nat → Nat)
    (μ_mono : ∀ n {a b}, a ≤ b → μ_step n a ≤ μ_step n b)
    (lip : ∀ n x y, (M_at n).d (π_step n x) (π_step n y) ≤ μ_step n ((M_at (n + 1)).d x y))
    (Δ_step : Nat → Nat)
    (absorb : ∀ n, (sim_step (n + 1)).α (Δ_step n) + (sim_step (n + 1)).ε ≤ Δ_step n) :
    ∀ n,
      (chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n).sim.ε =
        (sim_step 0).ε + total (steps 0 n) (fun k => chainMod μ_step k (Δ_step k))
  | 0 => rfl
  | n + 1 =>
    have last : total (steps 0 (n + 1)) (fun k => chainMod μ_step k (Δ_step k)) =
        total (steps 0 n) (fun k => chainMod μ_step k (Δ_step k)) + chainMod μ_step n (Δ_step n) :=
      (total_steps_add (fun k => chainMod μ_step k (Δ_step k)) 0 n 1).trans
        (congrArg (fun k => total (steps 0 n) (fun k => chainMod μ_step k (Δ_step k)) +
          (chainMod μ_step k (Δ_step k) + 0)) (Nat.zero_add n))
    show (chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n).sim.ε +
        (chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n).μ
          (Δ_step n) =
        (sim_step 0).ε + total (steps 0 (n + 1)) (fun k => chainMod μ_step k (Δ_step k)) from
    (congr (congrArg (· + ·)
        (chain_eps ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n))
        (chain_mod ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n
          (Δ_step n))).trans
      ((Nat.add_assoc (sim_step 0).ε (total (steps 0 n) (fun k => chainMod μ_step k (Δ_step k)))
          (chainMod μ_step n (Δ_step n))).trans
        (congrArg ((sim_step 0).ε + ·) last.symm))

/-- **Accumulated excursion slack.** For every depth `n`, the excursion slack of `n + 1` composed
links is the coarsest link's plus, for each finer link `k + 1`, `β_{k+1} (Δ_step k) + η_{k+1}`
pushed through the moduli `μ_0 ∘ … ∘ μ_k`. Each finer link is charged here in addition to its
`Δ_step k` in `chain_eps`. -/
theorem chain_eta (ρ : Nat → Nat → Nat)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (π_step : ∀ n, S_at (n + 1) → S_at n)
    (M_at : ∀ n, SlackDist (S_at n))
    (sim_step : ∀ n, LaxSim (P_at (n + 1)) (P_at n) (π_step n) (ρ n) (M_at n))
    (compat : ∀ n j q, (sim_step (n + 1)).EpochQ j q → (sim_step n).Epoch j q)
    (μ_step : Nat → Nat → Nat)
    (μ_mono : ∀ n {a b}, a ≤ b → μ_step n a ≤ μ_step n b)
    (lip : ∀ n x y, (M_at n).d (π_step n x) (π_step n y) ≤ μ_step n ((M_at (n + 1)).d x y))
    (Δ_step : Nat → Nat)
    (absorb : ∀ n, (sim_step (n + 1)).α (Δ_step n) + (sim_step (n + 1)).ε ≤ Δ_step n) :
    ∀ n,
      (chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n).sim.η =
        (sim_step 0).η + total (steps 0 n)
          (fun k => chainMod μ_step k ((sim_step (k + 1)).β (Δ_step k) + (sim_step (k + 1)).η))
  | 0 => rfl
  | n + 1 =>
    have last : total (steps 0 (n + 1))
          (fun k => chainMod μ_step k ((sim_step (k + 1)).β (Δ_step k) + (sim_step (k + 1)).η)) =
        total (steps 0 n)
          (fun k => chainMod μ_step k ((sim_step (k + 1)).β (Δ_step k) + (sim_step (k + 1)).η)) +
          chainMod μ_step n ((sim_step (n + 1)).β (Δ_step n) + (sim_step (n + 1)).η) :=
      (total_steps_add
          (fun k => chainMod μ_step k ((sim_step (k + 1)).β (Δ_step k) + (sim_step (k + 1)).η))
          0 n 1).trans
        (congrArg (fun k => total (steps 0 n)
            (fun k => chainMod μ_step k ((sim_step (k + 1)).β (Δ_step k) + (sim_step (k + 1)).η)) +
          (chainMod μ_step k ((sim_step (k + 1)).β (Δ_step k) + (sim_step (k + 1)).η) + 0))
          (Nat.zero_add n))
    show (chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n).sim.η +
        (chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n).μ
          ((sim_step (n + 1)).β (Δ_step n) + (sim_step (n + 1)).η) =
        (sim_step 0).η + total (steps 0 (n + 1))
          (fun k => chainMod μ_step k ((sim_step (k + 1)).β (Δ_step k) + (sim_step (k + 1)).η)) from
    (congr (congrArg (· + ·)
        (chain_eta ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n))
        (chain_mod ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n
          ((sim_step (n + 1)).β (Δ_step n) + (sim_step (n + 1)).η))).trans
      ((Nat.add_assoc (sim_step 0).η
          (total (steps 0 n)
            (fun k => chainMod μ_step k ((sim_step (k + 1)).β (Δ_step k) + (sim_step (k + 1)).η)))
          (chainMod μ_step n ((sim_step (n + 1)).β (Δ_step n) + (sim_step (n + 1)).η))).trans
        (congrArg ((sim_step 0).η + ·) last.symm))

end LaxSim

/-- **Kernel transfer through a chain of lax links.** Given per-link simulations from level
`n + 1` down to level `0` (each finer link with an absorbing radius `Δ_step k`, adjacent epochs
compatible, projections Lipschitz with monotone moduli `μ_step k`), a certificate at level `0`,
and one radius `D` that absorbs the accumulated boundary slack under the coarsest link's gain,
every state reachable at level `n + 1` from an epoch-aligned start whose projection is in the
certificate satisfies any guard that holds within `β_0 D` plus the accumulated excursion slack
of a guarded coarse state. The hypotheses mention only per-link data. The condition is
sufficient, not necessary; the margin is not claimed attained. -/
theorem lax_kernel_of_chain_certificate (ρ : Nat → Nat → Nat)
    (S_at : Nat → Type) (A_at : Nat → Type)
    (P_at : ∀ n, Process (S_at n) (A_at n))
    (π_step : ∀ n, S_at (n + 1) → S_at n)
    (M_at : ∀ n, SlackDist (S_at n))
    (sim_step : ∀ n, LaxSim (P_at (n + 1)) (P_at n) (π_step n) (ρ n) (M_at n))
    (compat : ∀ n j q, (sim_step (n + 1)).EpochQ j q → (sim_step n).Epoch j q)
    (μ_step : Nat → Nat → Nat)
    (μ_mono : ∀ n {a b}, a ≤ b → μ_step n a ≤ μ_step n b)
    (lip : ∀ n x y, (M_at n).d (π_step n x) (π_step n y) ≤ μ_step n ((M_at (n + 1)).d x y))
    (Δ_step : Nat → Nat)
    (absorb : ∀ n, (sim_step (n + 1)).α (Δ_step n) + (sim_step (n + 1)).ε ≤ Δ_step n)
    (n : Nat)
    {guardQ K : S_at 0 → Prop} {guardS : S_at (n + 1) → Prop}
    (cert : Viability.Certificate (P_at 0) guardQ K) (D : Nat)
    (absorbAll : (sim_step 0).α D +
        ((sim_step 0).ε + total (steps 0 n) (fun k => LaxSim.chainMod μ_step k (Δ_step k))) ≤ D)
    (margin : ∀ q u, guardQ q →
        (M_at 0).d (LaxSim.chainProj π_step n u) q ≤
          (sim_step 0).β D + ((sim_step 0).η + total (steps 0 n)
            (fun k => LaxSim.chainMod μ_step k
              ((sim_step (k + 1)).β (Δ_step k) + (sim_step (k + 1)).η))) →
        guardS u)
    {s₀ : S_at (n + 1)} (epoch₀ : (sim_step n).Epoch (readsAlong ρ (n + 1) 0) s₀)
    (init : K (LaxSim.chainProj π_step n s₀)) :
    Viability.Kernel (P_at (n + 1)) guardS s₀ :=
  let pack :=
    LaxSim.chain ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip Δ_step absorb n
  lax_kernel_of_certificate pack.sim cert D
    (Nat.le_trans (Nat.le_of_eq
        ((congrArg (· + pack.sim.ε)
            (LaxSim.chain_alpha ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip
              Δ_step absorb n D)).trans
          (congrArg ((sim_step 0).α D + ·)
            (LaxSim.chain_eps ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip
              Δ_step absorb n)))) absorbAll)
    (fun q u gq hd => margin q u gq
      (Nat.le_trans
        (Nat.le_of_eq (congrArg (fun x => (M_at 0).d x q)
          (LaxSim.chain_proj ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip
            Δ_step absorb n u).symm))
        (Nat.le_trans hd (Nat.le_of_eq
          ((congrArg (· + pack.sim.η)
              (LaxSim.chain_beta ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip
                Δ_step absorb n D)).trans
            (congrArg ((sim_step 0).β D + ·)
              (LaxSim.chain_eta ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip
                Δ_step absorb n)))))))
    (Eq.mpr (congrFun (congrFun pack.ep_eq (readsAlong ρ (n + 1) 0)) s₀) epoch₀)
    (Eq.mpr (congrArg K
      (LaxSim.chain_proj ρ S_at A_at P_at π_step M_at sim_step compat μ_step μ_mono lip
        Δ_step absorb n s₀)) init)

end Becoming
