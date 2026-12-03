import Becoming.Viability
import Becoming.OpenComposition
import Becoming.Kernel.Modal

/-!
# Evolving Viability Certificates across Asynchronous Multi-Agent Upgrades (`L1`)

Joins `Becoming.Viability` (`Kernel`, `Certificate`, `kernel_iff_gfp`, `kernel_iff_certificate`),
`Becoming.OpenComposition` (`OpenComponent`, `InterfaceContract`, `RegimeMargin`), and
`Becoming.Kernel.Modal` (`Gfp`, `closed_iff_process_invariant`)
to formalize asynchronous `N`-agent upgrades of `(Form, Cap, Obj)`:

1. **`async_cycle_breaks_naive_upgrade`:** explicit coupled cyclic 2-agent witness where both the
   pre-upgrade `(pre, pre)` configuration and the post-upgrade `(post, post)` configuration lie in
   `Becoming.Viability.Kernel`, yet a 1-step naive asynchronous upgrade `(pre, pre) → (post, pre)`
   leaves the viable invariant (`¬ Viability.Kernel`).
2. **`dag_upgrades_async_safe`:** structural positive theorem for `N`-agent upgrades along any
   acyclic dependency graph (`precedes` ordered by `rank : Fin N → Nat`), proving that every
   DAG-gated asynchronous interleaving preserves a joint `Viability.Certificate` and
   `Viability.Kernel` step-by-step without a central clamp.
3. **`two_phase_bridge_restores_all_interleavings_safe`:** local no-guardian 2-phase hysteretic
   clamp-then-expand bridge protocol `(C_pre → C_clamp → C_post)` (`natMin` draw clamp,
   `natMax` supply/floor preservation), proving that EVERY asynchronous interleaving over arbitrary
   coupled graphs (including cycles) preserves `Viability.Certificate` and `Viability.Kernel`,
   and instantiating this restoration on the cyclic 2-agent counterexample.

`0` Mathlib and `0` project-L2/L3 imports (no direct `import Std`; `Std` enters transitively only via
upstream `Becoming.Kernel.Modal -> GenerativeCore`), `0` axioms on all authored declarations (only
compiler-generated `.injEq` lemmas depend on `propext`), `0` `sorry`, `0` `admit`, `0` `native_decide`.
-/

namespace OpenFrontier.EvolvingCertificatesCore

open Becoming
open Generative

/-! ## 1. Finite Sums & Constructive `Fin N` Helpers (`0` Axioms) -/

theorem bool_or_eq_false_left {a b : Bool} : (a || b) = false → a = false := by
  cases a <;> cases b <;> intro h <;> first | rfl | exact Bool.noConfusion h

theorem bool_or_eq_false_right {a b : Bool} : (a || b) = false → b = false := by
  cases a <;> cases b <;> intro h <;> first | rfl | exact Bool.noConfusion h

theorem bool_and_eq_true_left {a b : Bool} : (a && b) = true → a = true := by
  cases a <;> cases b <;> intro h <;> first | rfl | exact Bool.noConfusion h

theorem bool_and_eq_true_right {a b : Bool} : (a && b) = true → b = true := by
  cases a <;> cases b <;> intro h <;> first | rfl | exact Bool.noConfusion h

/-- Sum of `f 0 + ... + f (n - 1)` over `Fin N` with `0` axioms and direct definitional unfolding. -/
def sumFinAux (N : Nat) (f : Fin N → Nat) : (n : Nat) → n ≤ N → Nat
  | 0, _ => 0
  | k + 1, h => sumFinAux N f k (Nat.le_of_lt h) + f ⟨k, h⟩

theorem sumFinAux_le {N : Nat} {f g : Fin N → Nat} (hfg : ∀ i : Fin N, f i ≤ g i) :
    ∀ (n : Nat) (hn : n ≤ N), sumFinAux N f n hn ≤ sumFinAux N g n hn
  | 0, _ => Nat.le_refl 0
  | n + 1, hn =>
    Nat.add_le_add (sumFinAux_le hfg n (Nat.le_of_lt hn)) (hfg ⟨n, hn⟩)

/-- Sum over `Fin N` with `0` axioms. -/
def sumFin (N : Nat) (f : Fin N → Nat) : Nat :=
  sumFinAux N f N (Nat.le_refl N)

theorem sumFin_le {N : Nat} {f g : Fin N → Nat} (h : ∀ i : Fin N, f i ≤ g i) :
    sumFin N f ≤ sumFin N g :=
  sumFinAux_le h N (Nat.le_refl N)

theorem sumFin_two (f : Fin 2 → Nat) :
    sumFin 2 f = f ⟨0, Nat.zero_lt_succ 1⟩ + f ⟨1, Nat.lt_succ_self 1⟩ :=
  congrArg (· + f ⟨1, Nat.lt_succ_self 1⟩) (Nat.zero_add (f ⟨0, Nat.zero_lt_succ 1⟩))

theorem sumFin_three (f : Fin 3 → Nat) :
    sumFin 3 f =
      f ⟨0, Nat.zero_lt_succ 2⟩ +
      f ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩ +
      f ⟨2, Nat.lt_succ_self 2⟩ :=
  congrArg (fun z => z + f ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩ + f ⟨2, Nat.lt_succ_self 2⟩)
    (Nat.zero_add (f ⟨0, Nat.zero_lt_succ 2⟩))

/-- Decidable existence check on `Fin N` for a `Bool`-valued predicate (`0` axioms). -/
def existsFinAux (N : Nat) (p : Fin N → Bool) : (n : Nat) → n ≤ N → Bool
  | 0, _ => false
  | k + 1, h => p ⟨k, h⟩ || existsFinAux N p k (Nat.le_of_lt h)

theorem existsFinAux_false_elim {N : Nat} {p : Fin N → Bool} :
    ∀ (n : Nat) (hn : n ≤ N), existsFinAux N p n hn = false →
      ∀ (k : Nat) (hk : k < N), k < n → p ⟨k, hk⟩ = false
  | 0, _, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | n + 1, hn, hfalse, k, hk, hlt => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | inl hkn =>
      exact existsFinAux_false_elim n (Nat.le_of_lt hn)
        (bool_or_eq_false_right hfalse) k hk hkn
    | inr hkeq =>
      subst hkeq
      exact bool_or_eq_false_left hfalse

theorem existsFinAux_true_witness {N : Nat} {p : Fin N → Bool} :
    ∀ (n : Nat) (hn : n ≤ N), existsFinAux N p n hn = true →
      ∃ j : Fin N, p j = true
  | 0, _, h => Bool.noConfusion h
  | n + 1, hn, h => by
    cases hp : p ⟨n, hn⟩ with
    | true => exact ⟨⟨n, hn⟩, hp⟩
    | false =>
      have hrest : existsFinAux N p n (Nat.le_of_lt hn) = true := by
        change (p ⟨n, hn⟩ || existsFinAux N p n (Nat.le_of_lt hn)) = true at h
        rw [hp] at h
        exact h
      exact existsFinAux_true_witness n (Nat.le_of_lt hn) hrest

/-- Substrate step helper: when total draw `H k ≤ G k ...`, `step Drawn.whole` never lowers `x k`. -/
theorem substrate_step_ge_of_draw_le_supply {Ext : Type}
    (G : Ext → (Ext → Nat) → Nat) (H x : Ext → Nat) (k : Ext)
    (hBal : H k ≤ G k (fun j => x j - H j)) :
    x k ≤ RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole G H x k := by
  change x k ≤ (x k - H k) + G k (fun j => x j - H j)
  cases Nat.decLe (H k) (x k) with
  | isTrue hle =>
    have h1 : x k = (x k - H k) + H k :=
      ((Nat.add_comm (x k - H k) (H k)).trans (Naturals.add_sub_of_le hle)).symm
    exact Nat.le_trans (Nat.le_of_eq h1) (Nat.add_le_add_left hBal _)
  | isFalse notLe =>
    have hlt : x k ≤ H k := Nat.le_of_lt (Nat.gt_of_not_le notLe)
    exact Nat.le_trans hlt (Nat.le_trans hBal (Nat.le_add_left _ _))

/-! ## 2. `(Form, Cap, Obj)` Component Specifications & Asynchronous `N`-Agent System -/

/-- Three-phase upgrade tag for hysteretic clamp-then-expand upgrades. -/
inductive UpgradePhase where
  | pre
  | clamp
  | post

def UpgradePhase.eqBool : UpgradePhase → UpgradePhase → Bool
  | .pre, .pre => true
  | .pre, .clamp => false
  | .pre, .post => false
  | .clamp, .pre => false
  | .clamp, .clamp => true
  | .clamp, .post => false
  | .post, .pre => false
  | .post, .clamp => false
  | .post, .post => true

theorem UpgradePhase.eqBool_true_iff :
    ∀ {a b : UpgradePhase}, a.eqBool b = true → a = b
  | .pre, .pre, _ => rfl
  | .pre, .clamp, h => Bool.noConfusion h
  | .pre, .post, h => Bool.noConfusion h
  | .clamp, .pre, h => Bool.noConfusion h
  | .clamp, .clamp, _ => rfl
  | .clamp, .post, h => Bool.noConfusion h
  | .post, .pre, h => Bool.noConfusion h
  | .post, .clamp, h => Bool.noConfusion h
  | .post, .post, _ => rfl

/-- A component's `(Form, Cap, Obj)` configuration over substrate sites `Fin N`:
- `Form`: an `OpenComposition.OpenComponent` (`comp`), initial state `init`, and `InterfaceContract`;
- `Cap`: external draw ceiling `contract.preCapExt` and exported capacity `supply`;
- `Obj`: local objective floor `objFloor` on `Fin N`. -/
structure ComponentProfile (N : Nat) (S Obs Dist Int : Type) where
  comp : OpenComposition.OpenComponent S Obs Dist Int (Fin N)
  init : S
  contract : OpenComposition.InterfaceContract comp init
  supply : Fin N → Nat
  objFloor : Fin N → Nat

/-- Derived hysteretic bridge profile `(C_pre → C_clamp → C_post)` computed purely locally from
`(pre, post)` without a central guardian:
- `Form`: preserves `pre.comp` dynamics and `InterfaceContract`, clamping `drawExt` via `natMin`;
- `Cap`: clamps draw ceiling down to `natMin (pre.contract.preCapExt k) (post.contract.preCapExt k)`
  and holds exported supply up at `natMax (pre.supply k) (post.supply k)`;
- `Obj`: honors `natMax (pre.objFloor k) (post.objFloor k)`. -/
def clampProfile {N : Nat} {S₁ S₂ Obs Dist₁ Dist₂ Int₁ Int₂ : Type}
    (pre : ComponentProfile N S₁ Obs Dist₁ Int₁)
    (post : ComponentProfile N S₂ Obs Dist₂ Int₂) :
    ComponentProfile N S₁ Obs Dist₁ Int₁ where
  comp := {
    pre.comp with
    drawExt := fun s k => CoreHelpers.natMin (pre.comp.drawExt s k) (post.contract.preCapExt k)
  }
  init := pre.init
  contract := {
    pre.contract with
    preCapExt := fun k =>
      CoreHelpers.natMin (pre.contract.preCapExt k) (post.contract.preCapExt k)
    postBudgetExt := fun k =>
      CoreHelpers.natMin (pre.contract.postBudgetExt k) (post.contract.preCapExt k)
    cert := Viability.certificate_disturbed_iff.mpr
      ⟨fun s hK =>
        let w := pre.contract.cert.within s hK
        ⟨w.1,
         fun k =>
           CoreHelpers.le_natMin
             (Nat.le_trans (CoreHelpers.natMin_le_left _ _) (w.2.1 k))
             (CoreHelpers.natMin_le_right _ _),
         w.2.2.1,
         fun hEta =>
           let p := w.2.2.2 hEta
           ⟨p.1, p.2.1, fun k =>
             CoreHelpers.le_natMin
               (Nat.le_trans (CoreHelpers.natMin_le_left _ _) (p.2.2 k))
               (CoreHelpers.natMin_le_right _ _)⟩⟩,
       fun s m adm hK => pre.contract.cert.closed s m _ ⟨adm, rfl⟩ hK⟩
  }
  supply := fun k => CoreHelpers.natMax (pre.supply k) (post.supply k)
  objFloor := fun k => CoreHelpers.natMax (pre.objFloor k) (post.objFloor k)

/-- An `N`-agent system with per-agent `(Form, Cap, Obj)` profiles across `UpgradePhase`. -/
structure MultiAgentUpgrade (N : Nat) where
  State : Fin N → UpgradePhase → Type
  Obs : Fin N → Type
  Dist : Fin N → UpgradePhase → Type
  Int : Fin N → UpgradePhase → Type
  profile : ∀ (i : Fin N) (p : UpgradePhase),
    ComponentProfile N (State i p) (Obs i) (Dist i p) (Int i p)

/-- Per-agent active `(phase, state)` pair (avoids dependent casts on reconfiguration). -/
def AgentConfig {N : Nat} (M : MultiAgentUpgrade N) (i : Fin N) : Type :=
  Σ p : UpgradePhase, M.State i p

/-- Joint state of the asynchronous `N`-agent system: `(substrate, per-agent active config)`. -/
structure JointState {N : Nat} (M : MultiAgentUpgrade N) where
  sub : Fin N → Nat
  agent : ∀ i : Fin N, AgentConfig M i

def JointState.phase {N : Nat} {M : MultiAgentUpgrade N} (st : JointState M) (i : Fin N) :
    UpgradePhase :=
  (st.agent i).1

def JointState.localState {N : Nat} {M : MultiAgentUpgrade N} (st : JointState M) (i : Fin N) :
    M.State i (st.phase i) :=
  (st.agent i).2

def setAgent {N : Nat} {M : MultiAgentUpgrade N} (st : ∀ i : Fin N, AgentConfig M i)
    (i : Fin N) (cfg : AgentConfig M i) (j : Fin N) : AgentConfig M j :=
  if h : j.val = i.val then
    have heq : i = j := Fin.eq_of_val_eq h.symm
    heq ▸ cfg
  else
    st j

theorem setAgent_self {N : Nat} {M : MultiAgentUpgrade N}
    (st : ∀ i : Fin N, AgentConfig M i) (i : Fin N) (cfg : AgentConfig M i) :
    setAgent st i cfg i = cfg := by
  unfold setAgent
  rw [dif_pos rfl]

theorem setAgent_ne {N : Nat} {M : MultiAgentUpgrade N}
    (st : ∀ i : Fin N, AgentConfig M i) (i j : Fin N) (cfg : AgentConfig M i)
    (hne : j.val ≠ i.val) :
    setAgent st i cfg j = st j := by
  unfold setAgent
  rw [dif_neg hne]

/-- Initial all-`pre` joint state over initial substrate `x₀`. -/
def initJointState {N : Nat} (M : MultiAgentUpgrade N) (x₀ : Fin N → Nat) : JointState M where
  sub := x₀
  agent := fun i => ⟨.pre, (M.profile i .pre).init⟩

/-- Total draw at substrate site `k` across all `N` agents. -/
def totalDraw {N : Nat} (M : MultiAgentUpgrade N) (st : ∀ i : Fin N, AgentConfig M i)
    (k : Fin N) : Nat :=
  sumFin N fun i => (M.profile i (st i).1).comp.drawExt (st i).2 k

/-- Total draw ceiling at site `k` under a phase vector `ph`. -/
def totalDrawCap {N : Nat} (M : MultiAgentUpgrade N) (ph : Fin N → UpgradePhase)
    (k : Fin N) : Nat :=
  sumFin N fun i => (M.profile i (ph i)).contract.preCapExt k

/-- Total supplied capacity at site `k` under a phase vector `ph`. -/
def totalSupply {N : Nat} (M : MultiAgentUpgrade N) (ph : Fin N → UpgradePhase)
    (k : Fin N) : Nat :=
  sumFin N fun i => (M.profile i (ph i)).supply k

/-- Asynchronous operational or single-agent upgrade actions. -/
inductive UpgradeAct {N : Nat} (M : MultiAgentUpgrade N) where
  | ops (oa : ∀ i : Fin N, M.Obs i × Bool)
        (d : ∀ i : Fin N, ∀ p : UpgradePhase, M.Dist i p)
  | upgrade (i : Fin N) (target : UpgradePhase) (s' : M.State i target)

/-- Coupled operational transition on `(sub, agent)` via `OpenComponent.next` and
`RegimeMargin.Coupled.Indexed.step` (`Drawn.whole`), preserving `OpenComposition` contracts. -/
def opsStep {N : Nat} (M : MultiAgentUpgrade N) (st : JointState M)
    (oa : ∀ i : Fin N, M.Obs i × Bool)
    (d : ∀ i : Fin N, ∀ p : UpgradePhase, M.Dist i p) : JointState M where
  sub := RegimeMargin.Coupled.Indexed.step RegimeMargin.Drawn.whole
    (fun k _ => totalSupply M st.phase k) (totalDraw M st.agent) st.sub
  agent := fun i =>
    ⟨(st.agent i).1,
     (M.profile i (st.agent i).1).comp.next (st.agent i).2 (oa i) (d i (st.agent i).1)⟩

def opsAdm {N : Nat} (M : MultiAgentUpgrade N) (st : JointState M)
    (oa : ∀ i : Fin N, M.Obs i × Bool)
    (d : ∀ i : Fin N, ∀ p : UpgradePhase, M.Dist i p) : Prop :=
  ∀ i : Fin N, (M.profile i (st.agent i).1).contract.tol (oa i) (d i (st.agent i).1)

/-- Generic gated asynchronous `Generative.Process` parameterized by an upgrade transition guard
`allowUpgrade : JointState M → (i : Fin N) → (target : UpgradePhase) → M.State i target → Prop`. -/
def asyncProcess {N : Nat} (M : MultiAgentUpgrade N)
    (allowUpgrade : JointState M → ∀ i : Fin N, ∀ target : UpgradePhase, M.State i target → Prop) :
    Process (JointState M) (UpgradeAct M) where
  step st act st' := match act with
    | .ops oa d => opsAdm M st oa d ∧ st' = opsStep M st oa d
    | .upgrade i target s' =>
      allowUpgrade st i target s' ∧
      (M.profile i target).contract.K s' ∧
      st' = { sub := st.sub, agent := setAgent st.agent i ⟨target, s'⟩ }

/-- Joint viability guard: substrate stays above `x_crit`, every component's objective floor holds,
and every component's active draw lies within its `InterfaceContract.preCapExt`. -/
def jointGuard {N : Nat} (M : MultiAgentUpgrade N) (x_crit : Fin N → Nat)
    (st : JointState M) : Prop :=
  (∀ k : Fin N, x_crit k ≤ st.sub k) ∧
  (∀ i k : Fin N, (M.profile i (st.phase i)).objFloor k ≤ st.sub k) ∧
  (∀ i k : Fin N,
    (M.profile i (st.phase i)).comp.drawExt (st.localState i) k ≤
      (M.profile i (st.phase i)).contract.preCapExt k)

/-- Naive asynchronous upgrade rule: any agent can jump directly `pre → post` at any time. -/
def naiveAllow {N : Nat} (M : MultiAgentUpgrade N) (st : JointState M)
    (i : Fin N) (target : UpgradePhase) (_ : M.State i target) : Prop :=
  st.phase i = .pre ∧ target = .post

/-- Every operational step preserves local `InterfaceContract.K` across all `N` agents. -/
theorem opsStep_preserves_K {N : Nat} (M : MultiAgentUpgrade N) (st : JointState M)
    (oa : ∀ i : Fin N, M.Obs i × Bool)
    (d : ∀ i : Fin N, ∀ p : UpgradePhase, M.Dist i p)
    (hadm : opsAdm M st oa d)
    (hK : ∀ i : Fin N, (M.profile i (st.phase i)).contract.K (st.localState i)) :
    ∀ i : Fin N,
      (M.profile i ((opsStep M st oa d).phase i)).contract.K
        ((opsStep M st oa d).localState i) := fun i =>
  (M.profile i (st.agent i).1).contract.cert.closed
    (st.agent i).2 (oa i, d i (st.agent i).1) _ ⟨hadm i, rfl⟩ (hK i)

/-- Under local `K`, `totalDraw` is bounded by `totalDrawCap`. -/
theorem totalDraw_le_totalDrawCap {N : Nat} (M : MultiAgentUpgrade N) (st : JointState M)
    (hK : ∀ i : Fin N, (M.profile i (st.phase i)).contract.K (st.localState i))
    (k : Fin N) :
    totalDraw M st.agent k ≤ totalDrawCap M st.phase k :=
  sumFin_le fun i => ((M.profile i (st.phase i)).contract.cert.within (st.localState i) (hK i)).2.1 k

/-! ## 3. Explicit Witness: Cyclic Pair Breaks Naive Async Upgrade (`async_cycle_breaks_naive_upgrade`) -/

namespace CyclicWitness

/-- Helper `Fin 2` indices. -/
def i0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def i1 : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩

theorem fin2_cases (P : Fin 2 → Prop) (h0 : P i0) (h1 : P i1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨n + 2, hlt⟩ => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)) (Nat.not_lt_zero n)

theorem fin2_cases2 (P : Fin 2 → Fin 2 → Prop)
    (h00 : P i0 i0) (h01 : P i0 i1) (h10 : P i1 i0) (h11 : P i1 i1) :
    ∀ i k : Fin 2, P i k
  | ⟨0, _⟩, ⟨0, _⟩ => h00
  | ⟨0, _⟩, ⟨1, _⟩ => h01
  | ⟨1, _⟩, ⟨0, _⟩ => h10
  | ⟨1, _⟩, ⟨1, _⟩ => h11
  | ⟨n + 2, hlt⟩, _ => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)) (Nat.not_lt_zero n)
  | _, ⟨n + 2, hlt⟩ => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)) (Nat.not_lt_zero n)

/-- A deterministic constant-draw open component with `State := Unit`. -/
def constComp (d0 d1 : Nat) : OpenComposition.OpenComponent Unit Unit Unit Empty (Fin 2) where
  next := fun _ _ _ => ()
  drawInt := fun _ e => Empty.elim e
  drawExt := fun _ k => match k.val with | 0 => d0 | _ => d1
  emitAlarm := fun _ _ => false
  silenceLoad := fun _ => 0
  favours := fun _ => False

def constContract (d0 d1 : Nat) :
    OpenComposition.InterfaceContract (constComp d0 d1) () where
  tol := fun _ _ => True
  warnObs := fun _ => False
  preCapInt := fun e => Empty.elim e
  preCapExt := fun k => match k.val with | 0 => d0 | _ => d1
  postBudgetInt := fun e => Empty.elim e
  postBudgetExt := fun k => match k.val with | 0 => d0 | _ => d1
  maxSilence := 0
  maxLag := 0
  K := fun _ => True
  eta := fun _ => 0
  init_in := trivial
  cert := Viability.certificate_disturbed_iff.mpr
    ⟨fun _ _ => ⟨fun e => Empty.elim e, fun _ => Nat.le_refl _, Nat.le_refl 0,
       fun _ => ⟨fun f => f, fun e => Empty.elim e, fun _ => Nat.le_refl _⟩⟩,
     fun _ _ _ _ => trivial⟩
  eta_bound := fun _ _ => Nat.le_refl 0
  emits_on_warn := fun _ _ _ h => False.elim h
  eta_alarm_step := fun _ _ _ _ _ h => absurd h (Nat.lt_irrefl 0)
  eta_alarm_zero := fun _ _ _ _ _ _ => rfl

def mkProfile (d0 d1 s0 s1 f0 f1 : Nat) : ComponentProfile 2 Unit Unit Unit Empty where
  comp := constComp d0 d1
  init := ()
  contract := constContract d0 d1
  supply := fun k => match k.val with | 0 => s0 | _ => s1
  objFloor := fun k => match k.val with | 0 => f0 | _ => f1

/-- Cyclic 2-agent `(Form, Cap, Obj)` upgrade model:
- Agent 0: `pre = (draw=(1,0), supply=(0,2))` → `post = (draw=(2,0), supply=(0,1))`
- Agent 1: `pre = (draw=(0,2), supply=(1,0))` → `post = (draw=(0,1), supply=(2,0))`
- `clamp`: derived via `clampProfile` (`natMin` draws, `natMax` supplies). -/
def cyclicModel : MultiAgentUpgrade 2 where
  State := fun _ _ => Unit
  Obs := fun _ => Unit
  Dist := fun _ _ => Unit
  Int := fun _ _ => Empty
  profile := fun i p => match i.val with
    | 0 => match p with
      | .pre => mkProfile 1 0 0 2 2 2
      | .clamp => clampProfile (mkProfile 1 0 0 2 2 2) (mkProfile 2 0 0 1 2 2)
      | .post => mkProfile 2 0 0 1 2 2
    | _ => match p with
      | .pre => mkProfile 0 2 1 0 2 2
      | .clamp => clampProfile (mkProfile 0 2 1 0 2 2) (mkProfile 0 1 2 0 2 2)
      | .post => mkProfile 0 1 2 0 2 2

def xCrit : Fin 2 → Nat := fun _ => 2
def xInit : Fin 2 → Nat := fun _ => 4

/-- Static operational process when agents cannot upgrade. -/
def fixedPhaseProcess (_ : UpgradePhase) : Process (JointState cyclicModel) (UpgradeAct cyclicModel) :=
  asyncProcess cyclicModel (fun _ _ _ _ => False)

def fixedInitState (p : UpgradePhase) : JointState cyclicModel where
  sub := xInit
  agent := fun _ => ⟨p, ()⟩

theorem fixed_pre_viable :
    Viability.Kernel (fixedPhaseProcess .pre) (jointGuard cyclicModel xCrit) (fixedInitState .pre) := by
  let Inv : JointState cyclicModel → Prop := fun st =>
    (∀ k : Fin 2, 2 ≤ st.sub k) ∧ (∀ i : Fin 2, st.phase i = .pre)
  have hCert : Viability.Certificate (fixedPhaseProcess .pre) (jointGuard cyclicModel xCrit) Inv := by
    refine ⟨?_, ?_⟩
    · intro st ⟨hsub, hph⟩
      refine ⟨hsub, ?_, ?_⟩
      · intro i k
        have hi : st.phase i = .pre := hph i
        change (cyclicModel.profile i (st.phase i)).objFloor k ≤ st.sub k
        have hfl : (cyclicModel.profile i (st.phase i)).objFloor k = 2 := by
          rw [hi]
          exact fin2_cases2 (fun a b => (cyclicModel.profile a .pre).objFloor b = 2)
            rfl rfl rfl rfl i k
        rw [hfl]
        exact hsub k
      · intro i k
        have hi : st.phase i = .pre := hph i
        change (cyclicModel.profile i (st.phase i)).comp.drawExt (st.localState i) k ≤
          (cyclicModel.profile i (st.phase i)).contract.preCapExt k
        rw [hi]
        exact fin2_cases2
          (fun a b => (cyclicModel.profile a .pre).comp.drawExt () b ≤
            (cyclicModel.profile a .pre).contract.preCapExt b)
          (Nat.le_refl 1) (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 2) i k
    · intro st act st' hstep ⟨hsub, hph⟩
      cases act with
      | ops oa d =>
        obtain ⟨_, hEq⟩ := hstep
        subst hEq
        refine ⟨fun k => Nat.le_trans (hsub k) ?_, fun i => hph i⟩
        refine substrate_step_ge_of_draw_le_supply
          (fun j _ => totalSupply cyclicModel st.phase j) (totalDraw cyclicModel st.agent) st.sub k ?_
        have h0 : st.phase i0 = .pre := hph i0
        have h1 : st.phase i1 = .pre := hph i1
        have hdraw : totalDraw cyclicModel st.agent k =
            (cyclicModel.profile i0 (st.phase i0)).comp.drawExt (st.localState i0) k +
            (cyclicModel.profile i1 (st.phase i1)).comp.drawExt (st.localState i1) k :=
          sumFin_two _
        have hsup : totalSupply cyclicModel st.phase k =
            (cyclicModel.profile i0 (st.phase i0)).supply k +
            (cyclicModel.profile i1 (st.phase i1)).supply k :=
          sumFin_two _
        change totalDraw cyclicModel st.agent k ≤ totalSupply cyclicModel st.phase k
        rw [hdraw, hsup, h0, h1]
        exact fin2_cases
          (fun m =>
            (cyclicModel.profile i0 .pre).comp.drawExt () m +
            (cyclicModel.profile i1 .pre).comp.drawExt () m ≤
            (cyclicModel.profile i0 .pre).supply m + (cyclicModel.profile i1 .pre).supply m)
          (Nat.le_refl 1) (Nat.le_refl 2) k
      | upgrade _ _ _ =>
        exact False.elim hstep.1
  exact hCert.kernel ⟨fun _ => Nat.le_succ_of_le (Nat.le_succ 2), fun _ => rfl⟩

theorem fixed_post_viable :
    Viability.Kernel (fixedPhaseProcess .post) (jointGuard cyclicModel xCrit) (fixedInitState .post) := by
  let Inv : JointState cyclicModel → Prop := fun st =>
    (∀ k : Fin 2, 2 ≤ st.sub k) ∧ (∀ i : Fin 2, st.phase i = .post)
  have hCert : Viability.Certificate (fixedPhaseProcess .post) (jointGuard cyclicModel xCrit) Inv := by
    refine ⟨?_, ?_⟩
    · intro st ⟨hsub, hph⟩
      refine ⟨hsub, ?_, ?_⟩
      · intro i k
        have hi : st.phase i = .post := hph i
        change (cyclicModel.profile i (st.phase i)).objFloor k ≤ st.sub k
        have hfl : (cyclicModel.profile i (st.phase i)).objFloor k = 2 := by
          rw [hi]
          exact fin2_cases2 (fun a b => (cyclicModel.profile a .post).objFloor b = 2)
            rfl rfl rfl rfl i k
        rw [hfl]
        exact hsub k
      · intro i k
        have hi : st.phase i = .post := hph i
        change (cyclicModel.profile i (st.phase i)).comp.drawExt (st.localState i) k ≤
          (cyclicModel.profile i (st.phase i)).contract.preCapExt k
        rw [hi]
        exact fin2_cases2
          (fun a b => (cyclicModel.profile a .post).comp.drawExt () b ≤
            (cyclicModel.profile a .post).contract.preCapExt b)
          (Nat.le_refl 2) (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 1) i k
    · intro st act st' hstep ⟨hsub, hph⟩
      cases act with
      | ops oa d =>
        obtain ⟨_, hEq⟩ := hstep
        subst hEq
        refine ⟨fun k => Nat.le_trans (hsub k) ?_, fun i => hph i⟩
        refine substrate_step_ge_of_draw_le_supply
          (fun j _ => totalSupply cyclicModel st.phase j) (totalDraw cyclicModel st.agent) st.sub k ?_
        have h0 : st.phase i0 = .post := hph i0
        have h1 : st.phase i1 = .post := hph i1
        have hdraw : totalDraw cyclicModel st.agent k =
            (cyclicModel.profile i0 (st.phase i0)).comp.drawExt (st.localState i0) k +
            (cyclicModel.profile i1 (st.phase i1)).comp.drawExt (st.localState i1) k :=
          sumFin_two _
        have hsup : totalSupply cyclicModel st.phase k =
            (cyclicModel.profile i0 (st.phase i0)).supply k +
            (cyclicModel.profile i1 (st.phase i1)).supply k :=
          sumFin_two _
        change totalDraw cyclicModel st.agent k ≤ totalSupply cyclicModel st.phase k
        rw [hdraw, hsup, h0, h1]
        exact fin2_cases
          (fun m =>
            (cyclicModel.profile i0 .post).comp.drawExt () m +
            (cyclicModel.profile i1 .post).comp.drawExt () m ≤
            (cyclicModel.profile i0 .post).supply m + (cyclicModel.profile i1 .post).supply m)
          (Nat.le_refl 2) (Nat.le_refl 1) k
      | upgrade _ _ _ =>
        exact False.elim hstep.1
  exact hCert.kernel ⟨fun _ => Nat.le_succ_of_le (Nat.le_succ 2), fun _ => rfl⟩

/-- Concrete naive 1-step asynchronous interleaving: Agent 0 upgrades `pre → post` first while
Agent 1 stays at `pre`. Three operational steps drain site 0 from `4 → 3 → 2 → 1 < 2 = xCrit 0`. -/
def opsDummy : UpgradeAct cyclicModel :=
  .ops (fun _ => ((), false)) (fun _ _ => ())

theorem naive_async_one_step_leaves_kernel :
    ¬ Viability.Kernel (asyncProcess cyclicModel (naiveAllow cyclicModel))
        (jointGuard cyclicModel xCrit) (fixedInitState .pre) := by
  intro hKern
  let s1 : JointState cyclicModel :=
    { sub := xInit, agent := setAgent (fixedInitState .pre).agent i0 ⟨.post, ()⟩ }
  let s2 := opsStep cyclicModel s1 (fun _ => ((), false)) (fun _ _ => ())
  let s3 := opsStep cyclicModel s2 (fun _ => ((), false)) (fun _ _ => ())
  let s4 := opsStep cyclicModel s3 (fun _ => ((), false)) (fun _ _ => ())
  have hK0 : (cyclicModel.profile i0 .post).contract.K () := by
    change True
    trivial
  have hTol : ∀ (st : JointState cyclicModel), opsAdm cyclicModel st (fun _ => ((), false)) (fun _ _ => ()) :=
    fun st i => by
      cases i with
      | mk v hv =>
        cases v with
        | zero => cases (st.agent ⟨0, hv⟩).1 <;> exact trivial
        | succ v' =>
          cases v' with
          | zero => cases (st.agent ⟨1, hv⟩).1 <;> exact trivial
          | succ _ =>
            exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)) (Nat.not_lt_zero _)
  have step1 : (asyncProcess cyclicModel (naiveAllow cyclicModel)).step
      (fixedInitState .pre) (.upgrade i0 .post ()) s1 :=
    ⟨⟨rfl, rfl⟩, hK0, rfl⟩
  have step2 : (asyncProcess cyclicModel (naiveAllow cyclicModel)).step s1 opsDummy s2 :=
    ⟨hTol s1, rfl⟩
  have step3 : (asyncProcess cyclicModel (naiveAllow cyclicModel)).step s2 opsDummy s3 :=
    ⟨hTol s2, rfl⟩
  have step4 : (asyncProcess cyclicModel (naiveAllow cyclicModel)).step s3 opsDummy s4 :=
    ⟨hTol s3, rfl⟩
  have hReach : Reach (asyncProcess cyclicModel (naiveAllow cyclicModel)) (fixedInitState .pre) s4 :=
    Reach.trans (Reach.of_step step1)
      (Reach.trans (Reach.of_step step2)
        (Reach.trans (Reach.of_step step3) (Reach.of_step step4)))
  have hGuard := (hKern s4 hReach).1 i0
  have hval : s4.sub i0 = 1 := rfl
  rw [hval] at hGuard
  exact absurd (Nat.le_of_succ_le_succ hGuard) (Nat.not_lt_zero 0)

end CyclicWitness

/-- **Cyclic Asynchronous Upgrade Collapse (`async_cycle_breaks_naive_upgrade`):**
On the coupled cyclic 2-agent `(Form, Cap, Obj)` pair `CyclicWitness.cyclicModel`, BOTH the
all-`pre` configuration and the all-`post` configuration preserve `Becoming.Viability.Kernel`
forever, yet naive asynchronous 1-step interleaving leaves the viable invariant. -/
theorem async_cycle_breaks_naive_upgrade :
    Viability.Kernel (CyclicWitness.fixedPhaseProcess .pre)
      (jointGuard CyclicWitness.cyclicModel CyclicWitness.xCrit)
      (CyclicWitness.fixedInitState .pre) ∧
    Viability.Kernel (CyclicWitness.fixedPhaseProcess .post)
      (jointGuard CyclicWitness.cyclicModel CyclicWitness.xCrit)
      (CyclicWitness.fixedInitState .post) ∧
    ¬ Viability.Kernel
      (asyncProcess CyclicWitness.cyclicModel (naiveAllow CyclicWitness.cyclicModel))
      (jointGuard CyclicWitness.cyclicModel CyclicWitness.xCrit)
      (CyclicWitness.fixedInitState .pre) :=
  ⟨CyclicWitness.fixed_pre_viable,
   CyclicWitness.fixed_post_viable,
   CyclicWitness.naive_async_one_step_leaves_kernel⟩

/-! ## 4. Acyclic (DAG) Asynchronous Upgrades Preserve Viability Without a Clamp (`dag_upgrades_async_safe`) -/

/-- Local DAG-gated upgrade rule: agent `i` upgrades directly `pre → post` (no central clamp)
once every DAG predecessor `u` (`precedes u i = true`) has already reached `.post`. -/
def dagAllow {N : Nat} (M : MultiAgentUpgrade N) (precedes : Fin N → Fin N → Bool)
    (st : JointState M) (i : Fin N) (target : UpgradePhase) (_ : M.State i target) : Prop :=
  st.phase i = .pre ∧
  target = .post ∧
  ∀ u : Fin N, precedes u i = true → st.phase u = .post

/-- Downward-closed mode invariant for DAG-ordered upgrades: every active phase is `pre` or
`post` (never clamped), and whenever `v` is `post` and `precedes u v = true`, `u` is `post`. -/
def DAGClosed {N : Nat} (precedes : Fin N → Fin N → Bool) (ph : Fin N → UpgradePhase) : Prop :=
  (∀ i : Fin N, ph i = .pre ∨ ph i = .post) ∧
  (∀ u v : Fin N, precedes u v = true → ph v = .post → ph u = .post)

/-- Joint viability invariant for DAG-ordered asynchronous `N`-agent upgrades. -/
def DAGInv {N : Nat} (M : MultiAgentUpgrade N) (precedes : Fin N → Fin N → Bool)
    (x_crit : Fin N → Nat) (st : JointState M) : Prop :=
  DAGClosed precedes st.phase ∧
  (∀ k : Fin N, x_crit k ≤ st.sub k) ∧
  (∀ i : Fin N, (M.profile i (st.phase i)).contract.K (st.localState i))

/-- Constructive `Bool`-valued DAG monotonicity hypothesis at site `k` relative to `rank`:
- if `precedes j k = true` (`j` upgrades before `k`), `j` is helpful/non-tightening at `k`;
- if `precedes k j = true` (`k` upgrades before `j`), `j` is anti-tightening at `k`;
- if incomparable and `j ≠ k`, `j` does not vary on site `k`. -/
structure DAGCouplingConditions {N : Nat} (M : MultiAgentUpgrade N)
    (precedes : Fin N → Fin N → Bool) (rank : Fin N → Nat) (x_crit : Fin N → Nat) : Prop where
  acyclic : ∀ u v : Fin N, precedes u v = true → rank u < rank v
  upstream_safe : ∀ j k : Fin N, precedes j k = true →
    (M.profile j .pre).supply k ≤ (M.profile j .post).supply k ∧
    (M.profile j .post).contract.preCapExt k ≤ (M.profile j .pre).contract.preCapExt k
  downstream_safe : ∀ j k : Fin N, precedes k j = true →
    (M.profile j .post).supply k ≤ (M.profile j .pre).supply k ∧
    (M.profile j .pre).contract.preCapExt k ≤ (M.profile j .post).contract.preCapExt k
  incomp_const : ∀ j k : Fin N, j.val ≠ k.val →
    precedes j k = false → precedes k j = false →
    (M.profile j .pre).supply k = (M.profile j .post).supply k ∧
    (M.profile j .pre).contract.preCapExt k = (M.profile j .post).contract.preCapExt k
  pre_balanced : ∀ k : Fin N, totalDrawCap M (fun _ => .pre) k ≤ totalSupply M (fun _ => .pre) k
  post_balanced : ∀ k : Fin N, totalDrawCap M (fun _ => .post) k ≤ totalSupply M (fun _ => .post) k
  floors_covered : ∀ (i : Fin N) (p : UpgradePhase) (k : Fin N),
    (M.profile i p).objFloor k ≤ x_crit k

theorem dagClosed_site_balanced {N : Nat} {M : MultiAgentUpgrade N}
    {precedes : Fin N → Fin N → Bool} {rank : Fin N → Nat} {x_crit : Fin N → Nat}
    (hc : DAGCouplingConditions M precedes rank x_crit)
    {ph : Fin N → UpgradePhase} (hClosed : DAGClosed precedes ph) (k : Fin N) :
    totalDrawCap M ph k ≤ totalSupply M ph k := by
  cases hClosed.1 k with
  | inl hpre =>
    have hDraw : totalDrawCap M ph k ≤ totalDrawCap M (fun _ => .pre) k := by
      refine sumFin_le fun j => ?_
      cases hj : precedes j k with
      | true =>
        cases hClosed.1 j with
        | inl hj0 => rw [hj0]; exact Nat.le_refl _
        | inr hj1 => rw [hj1]; exact (hc.upstream_safe j k hj).2
      | false =>
        cases hjk : Nat.decEq j.val k.val with
        | isTrue heq =>
          have hjeq : j = k := Fin.eq_of_val_eq heq
          rw [hjeq, hpre]
          exact Nat.le_refl _
        | isFalse hne =>
          cases hkj : precedes k j with
          | true =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_refl _
            | inr hj1 =>
              exact absurd ((hClosed.2 k j hkj hj1).symm.trans hpre)
                (fun h => UpgradePhase.noConfusion h)
          | false =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_refl _
            | inr hj1 => rw [hj1]; exact Nat.le_of_eq (hc.incomp_const j k hne hj hkj).2.symm
    have hSup : totalSupply M (fun _ => .pre) k ≤ totalSupply M ph k := by
      refine sumFin_le fun j => ?_
      cases hj : precedes j k with
      | true =>
        cases hClosed.1 j with
        | inl hj0 => rw [hj0]; exact Nat.le_refl _
        | inr hj1 => rw [hj1]; exact (hc.upstream_safe j k hj).1
      | false =>
        cases hjk : Nat.decEq j.val k.val with
        | isTrue heq =>
          have hjeq : j = k := Fin.eq_of_val_eq heq
          rw [hjeq, hpre]
          exact Nat.le_refl _
        | isFalse hne =>
          cases hkj : precedes k j with
          | true =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_refl _
            | inr hj1 =>
              exact absurd ((hClosed.2 k j hkj hj1).symm.trans hpre)
                (fun h => UpgradePhase.noConfusion h)
          | false =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_refl _
            | inr hj1 => rw [hj1]; exact Nat.le_of_eq (hc.incomp_const j k hne hj hkj).1
    exact Nat.le_trans hDraw (Nat.le_trans (hc.pre_balanced k) hSup)
  | inr hpost =>
    have hDraw : totalDrawCap M ph k ≤ totalDrawCap M (fun _ => .post) k := by
      refine sumFin_le fun j => ?_
      cases hj : precedes j k with
      | true =>
        have hj1 : ph j = .post := hClosed.2 j k hj hpost
        rw [hj1]
        exact Nat.le_refl _
      | false =>
        cases hjk : Nat.decEq j.val k.val with
        | isTrue heq =>
          have hjeq : j = k := Fin.eq_of_val_eq heq
          rw [hjeq, hpost]
          exact Nat.le_refl _
        | isFalse hne =>
          cases hkj : precedes k j with
          | true =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact (hc.downstream_safe j k hkj).2
            | inr hj1 => rw [hj1]; exact Nat.le_refl _
          | false =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_of_eq (hc.incomp_const j k hne hj hkj).2
            | inr hj1 => rw [hj1]; exact Nat.le_refl _
    have hSup : totalSupply M (fun _ => .post) k ≤ totalSupply M ph k := by
      refine sumFin_le fun j => ?_
      cases hj : precedes j k with
      | true =>
        have hj1 : ph j = .post := hClosed.2 j k hj hpost
        rw [hj1]
        exact Nat.le_refl _
      | false =>
        cases hjk : Nat.decEq j.val k.val with
        | isTrue heq =>
          have hjeq : j = k := Fin.eq_of_val_eq heq
          rw [hjeq, hpost]
          exact Nat.le_refl _
        | isFalse hne =>
          cases hkj : precedes k j with
          | true =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact (hc.downstream_safe j k hkj).1
            | inr hj1 => rw [hj1]; exact Nat.le_refl _
          | false =>
            cases hClosed.1 j with
            | inl hj0 => rw [hj0]; exact Nat.le_of_eq (hc.incomp_const j k hne hj hkj).1.symm
            | inr hj1 => rw [hj1]; exact Nat.le_refl _
    exact Nat.le_trans hDraw (Nat.le_trans (hc.post_balanced k) hSup)

/-- **DAG Asynchronous Upgrade Safety (`dag_upgrades_async_safe`):**
Along any acyclic dependency graph `precedes` (`rank u < rank v`), asynchronous direct upgrades
`pre → post` (without a central clamp) preserve a constructive `Becoming.Viability.Certificate`,
eternal `Becoming.Viability.Kernel`, and `Becoming.Kernel.Modal.Gfp`. -/
theorem dag_upgrades_async_safe {N : Nat} (M : MultiAgentUpgrade N)
    (precedes : Fin N → Fin N → Bool) (rank : Fin N → Nat) (x_crit x₀ : Fin N → Nat)
    (hc : DAGCouplingConditions M precedes rank x_crit)
    (hInit : ∀ k : Fin N, x_crit k ≤ x₀ k) :
    Viability.Certificate (asyncProcess M (dagAllow M precedes)) (jointGuard M x_crit)
      (DAGInv M precedes x_crit) ∧
    Viability.Kernel (asyncProcess M (dagAllow M precedes)) (jointGuard M x_crit)
      (initJointState M x₀) ∧
    Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp
        (Becoming.Kernel.Modal.procStepRel (asyncProcess M (dagAllow M precedes)))
        (jointGuard M x_crit))
      (initJointState M x₀) := by
  have hCert : Viability.Certificate (asyncProcess M (dagAllow M precedes)) (jointGuard M x_crit)
      (DAGInv M precedes x_crit) := by
    refine ⟨?_, ?_⟩
    · intro st ⟨_, hsub, hK⟩
      exact ⟨hsub,
             fun i k => Nat.le_trans (hc.floors_covered i (st.phase i) k) (hsub k),
             fun i k => ((M.profile i (st.phase i)).contract.cert.within (st.localState i) (hK i)).2.1 k⟩
    · intro st act st' hstep ⟨hClosed, hsub, hK⟩
      cases act with
      | ops oa d =>
        obtain ⟨hadm, hEq⟩ := hstep
        subst hEq
        refine ⟨hClosed, fun k => ?_, opsStep_preserves_K M st oa d hadm hK⟩
        have hBal : totalDraw M st.agent k ≤ totalSupply M st.phase k :=
          Nat.le_trans (totalDraw_le_totalDrawCap M st hK k) (dagClosed_site_balanced hc hClosed k)
        exact Nat.le_trans (hsub k)
          (substrate_step_ge_of_draw_le_supply (fun j _ => totalSupply M st.phase j)
            (totalDraw M st.agent) st.sub k hBal)
      | upgrade i target s' =>
        obtain ⟨⟨_, hpost, hPreds⟩, hKs', hEq⟩ := hstep
        subst hpost
        subst hEq
        refine ⟨⟨?_, ?_⟩, hsub, ?_⟩
        · intro j
          cases Nat.decEq j.val i.val with
          | isTrue heq =>
            have hj : j = i := Fin.eq_of_val_eq heq
            subst hj
            change (setAgent st.agent j ⟨.post, s'⟩ j).1 = .pre ∨
              (setAgent st.agent j ⟨.post, s'⟩ j).1 = .post
            rw [setAgent_self]
            exact Or.inr rfl
          | isFalse hne =>
            change (setAgent st.agent i ⟨.post, s'⟩ j).1 = .pre ∨
              (setAgent st.agent i ⟨.post, s'⟩ j).1 = .post
            rw [setAgent_ne st.agent i j ⟨.post, s'⟩ hne]
            exact hClosed.1 j
        · intro u v huv hv
          cases Nat.decEq v.val i.val with
          | isTrue heq =>
            have hvi : v = i := Fin.eq_of_val_eq heq
            subst hvi
            cases Nat.decEq u.val v.val with
            | isTrue hequ =>
              have huv_eq : u = v := Fin.eq_of_val_eq hequ
              subst huv_eq
              exact absurd (hc.acyclic u u huv) (Nat.lt_irrefl _)
            | isFalse hneu =>
              change (setAgent st.agent v ⟨.post, s'⟩ u).1 = .post
              rw [setAgent_ne st.agent v u ⟨.post, s'⟩ hneu]
              exact hPreds u huv
          | isFalse hnev =>
            have hv' : st.phase v = .post := by
              change (setAgent st.agent i ⟨.post, s'⟩ v).1 = .post at hv
              rw [setAgent_ne st.agent i v ⟨.post, s'⟩ hnev] at hv
              exact hv
            have hu' : st.phase u = .post := hClosed.2 u v huv hv'
            cases Nat.decEq u.val i.val with
            | isTrue hequ =>
              have hui : u = i := Fin.eq_of_val_eq hequ
              subst hui
              change (setAgent st.agent u ⟨.post, s'⟩ u).1 = .post
              rw [setAgent_self]
            | isFalse hneu =>
              change (setAgent st.agent i ⟨.post, s'⟩ u).1 = .post
              rw [setAgent_ne st.agent i u ⟨.post, s'⟩ hneu]
              exact hu'
        · intro j
          cases Nat.decEq j.val i.val with
          | isTrue heq =>
            have hj : j = i := Fin.eq_of_val_eq heq
            subst hj
            change (M.profile j (setAgent st.agent j ⟨.post, s'⟩ j).1).contract.K
              (setAgent st.agent j ⟨.post, s'⟩ j).2
            rw [setAgent_self]
            exact hKs'
          | isFalse hne =>
            change (M.profile j (setAgent st.agent i ⟨.post, s'⟩ j).1).contract.K
              (setAgent st.agent i ⟨.post, s'⟩ j).2
            rw [setAgent_ne st.agent i j ⟨.post, s'⟩ hne]
            exact hK j
  have hInitInv : DAGInv M precedes x_crit (initJointState M x₀) :=
    ⟨⟨fun _ => Or.inl rfl, fun _ _ _ h => absurd h (fun he => UpgradePhase.noConfusion he)⟩,
     hInit,
     fun i => (M.profile i .pre).contract.init_in⟩
  have hKern := hCert.kernel hInitInv
  exact ⟨hCert, hKern, Viability.kernel_iff_gfp.mp hKern⟩

/-! ## 5. No-Guardian 2-Phase Hysteretic Bridge (`two_phase_bridge_restores_all_interleavings_safe`) -/

/-- Local interface contract for the 2-phase hysteretic clamp-then-expand bridge:
- Phase 1 (`pre → clamp`): always enabled locally without waiting;
- Phase 2 (`clamp → post`): enabled locally once every coupled neighbor `j` (`coupled i j = true`)
  has entered `.clamp` or `.post` (`st.phase j ≠ .pre`). No central guardian! -/
def twoPhaseAllow {N : Nat} (M : MultiAgentUpgrade N) (coupled : Fin N → Fin N → Bool)
    (st : JointState M) (i : Fin N) (target : UpgradePhase) (_ : M.State i target) : Prop :=
  (st.phase i = .pre ∧ target = .clamp) ∨
  (st.phase i = .clamp ∧ target = .post ∧ ∀ j : Fin N, coupled i j = true → st.phase j ≠ .pre)

/-- Edge-consistency inductive invariant: no coupled pair `(u, v)` ever mixes `.pre` and `.post`. -/
def EdgeConsistent {N : Nat} (coupled : Fin N → Fin N → Bool) (ph : Fin N → UpgradePhase) : Prop :=
  ∀ u v : Fin N, coupled u v = true → ¬ (ph u = .pre ∧ ph v = .post)

/-- Joint viability invariant for the 2-phase bridge across every asynchronous interleaving. -/
def BridgeInv {N : Nat} (M : MultiAgentUpgrade N) (coupled : Fin N → Fin N → Bool)
    (x_crit : Fin N → Nat) (st : JointState M) : Prop :=
  EdgeConsistent coupled st.phase ∧
  (∀ k : Fin N, x_crit k ≤ st.sub k) ∧
  (∀ i : Fin N, (M.profile i (st.phase i)).contract.K (st.localState i))

/-- Structural conditions for a local no-guardian 2-phase hysteretic bridge `(C_pre → C_clamp → C_post)`.
`touches i k` marks every agent `i` with nonzero draw or supply on site `k`; any two agents
touching the same site are coupled on that shared port (`shared_port_coupled`). -/
structure TwoPhaseBridgeConditions {N : Nat} (M : MultiAgentUpgrade N)
    (touches coupled : Fin N → Fin N → Bool) (x_crit : Fin N → Nat) : Prop where
  coupled_symm : ∀ u v : Fin N, coupled u v = true → coupled v u = true
  shared_port_coupled : ∀ i j k : Fin N,
    touches i k = true → touches j k = true → coupled i j = true
  untouched_zero : ∀ (i k : Fin N) (p : UpgradePhase),
    touches i k = false →
    (M.profile i p).contract.preCapExt k = 0 ∧ (M.profile i p).supply k = 0
  clamp_draw_le : ∀ i k : Fin N,
    (M.profile i .clamp).contract.preCapExt k ≤
      CoreHelpers.natMin ((M.profile i .pre).contract.preCapExt k)
        ((M.profile i .post).contract.preCapExt k)
  clamp_supply_ge : ∀ i k : Fin N,
    CoreHelpers.natMax ((M.profile i .pre).supply k) ((M.profile i .post).supply k) ≤
      (M.profile i .clamp).supply k
  pre_balanced : ∀ k : Fin N, totalDrawCap M (fun _ => .pre) k ≤ totalSupply M (fun _ => .pre) k
  post_balanced : ∀ k : Fin N, totalDrawCap M (fun _ => .post) k ≤ totalSupply M (fun _ => .post) k
  floors_covered : ∀ (i : Fin N) (p : UpgradePhase) (k : Fin N),
    (M.profile i p).objFloor k ≤ x_crit k

/-- `clampProfile` satisfies the required `TwoPhaseBridgeConditions` bounds by definition. -/
theorem clampProfile_clamp_bounds {N : Nat} {S₁ S₂ Obs Dist₁ Dist₂ Int₁ Int₂ : Type}
    (pre : ComponentProfile N S₁ Obs Dist₁ Int₁)
    (post : ComponentProfile N S₂ Obs Dist₂ Int₂) (k : Fin N) :
    (clampProfile pre post).contract.preCapExt k ≤
      CoreHelpers.natMin (pre.contract.preCapExt k) (post.contract.preCapExt k) ∧
    CoreHelpers.natMax (pre.supply k) (post.supply k) ≤
      (clampProfile pre post).supply k :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem edgeConsistent_site_balanced {N : Nat} {M : MultiAgentUpgrade N}
    {touches coupled : Fin N → Fin N → Bool} {x_crit : Fin N → Nat}
    (hb : TwoPhaseBridgeConditions M touches coupled x_crit)
    {ph : Fin N → UpgradePhase} (hEdge : EdgeConsistent coupled ph) (k : Fin N) :
    totalDrawCap M ph k ≤ totalSupply M ph k := by
  let hasPre : Fin N → Bool := fun j => touches j k && (ph j).eqBool .pre
  cases hcheck : existsFinAux N hasPre N (Nat.le_refl N) with
  | true =>
    obtain ⟨j, hjp⟩ := existsFinAux_true_witness N (Nat.le_refl N) hcheck
    have htj : touches j k = true := bool_and_eq_true_left hjp
    have hjpre : ph j = .pre := UpgradePhase.eqBool_true_iff (bool_and_eq_true_right hjp)
    have hDraw : totalDrawCap M ph k ≤ totalDrawCap M (fun _ => .pre) k := by
      refine sumFin_le fun i => ?_
      cases hti : touches i k with
      | false =>
        rw [(hb.untouched_zero i k (ph i) hti).1, (hb.untouched_zero i k .pre hti).1]
        exact Nat.le_refl 0
      | true =>
        cases hphi : ph i with
        | pre => exact Nat.le_refl _
        | clamp => exact Nat.le_trans (hb.clamp_draw_le i k) (CoreHelpers.natMin_le_left _ _)
        | post =>
          exact absurd ⟨hjpre, hphi⟩ (hEdge j i (hb.shared_port_coupled j i k htj hti))
    have hSup : totalSupply M (fun _ => .pre) k ≤ totalSupply M ph k := by
      refine sumFin_le fun i => ?_
      cases hti : touches i k with
      | false =>
        rw [(hb.untouched_zero i k (ph i) hti).2, (hb.untouched_zero i k .pre hti).2]
        exact Nat.le_refl 0
      | true =>
        cases hphi : ph i with
        | pre => exact Nat.le_refl _
        | clamp => exact Nat.le_trans (CoreHelpers.le_natMax_left _ _) (hb.clamp_supply_ge i k)
        | post =>
          exact absurd ⟨hjpre, hphi⟩ (hEdge j i (hb.shared_port_coupled j i k htj hti))
    exact Nat.le_trans hDraw (Nat.le_trans (hb.pre_balanced k) hSup)
  | false =>
    have hNoPre : ∀ i : Fin N, touches i k = true → ph i ≠ .pre := by
      intro i hti hipre
      have hfalse := existsFinAux_false_elim N (Nat.le_refl N) hcheck i.val i.isLt i.isLt
      have htrue : hasPre ⟨i.val, i.isLt⟩ = true := by
        change (touches i k && (ph i).eqBool .pre) = true
        rw [hti, hipre]
        rfl
      exact Bool.noConfusion (hfalse.symm.trans htrue)
    have hDraw : totalDrawCap M ph k ≤ totalDrawCap M (fun _ => .post) k := by
      refine sumFin_le fun i => ?_
      cases hti : touches i k with
      | false =>
        rw [(hb.untouched_zero i k (ph i) hti).1, (hb.untouched_zero i k .post hti).1]
        exact Nat.le_refl 0
      | true =>
        cases hphi : ph i with
        | post => exact Nat.le_refl _
        | clamp => exact Nat.le_trans (hb.clamp_draw_le i k) (CoreHelpers.natMin_le_right _ _)
        | pre => exact absurd hphi (hNoPre i hti)
    have hSup : totalSupply M (fun _ => .post) k ≤ totalSupply M ph k := by
      refine sumFin_le fun i => ?_
      cases hti : touches i k with
      | false =>
        rw [(hb.untouched_zero i k (ph i) hti).2, (hb.untouched_zero i k .post hti).2]
        exact Nat.le_refl 0
      | true =>
        cases hphi : ph i with
        | post => exact Nat.le_refl _
        | clamp => exact Nat.le_trans (CoreHelpers.le_natMax_right _ _) (hb.clamp_supply_ge i k)
        | pre => exact absurd hphi (hNoPre i hti)
    exact Nat.le_trans hDraw (Nat.le_trans (hb.post_balanced k) hSup)

/-- **Two-Phase Hysteretic Bridge Restores All Interleavings (`two_phase_bridge_restores_all_interleavings_safe`):**
Under the no-guardian local interface contract `twoPhaseAllow` (`pre → clamp` unrestricted,
`clamp → post` once coupled neighbors have entered `clamp`/`post`), EVERY asynchronous interleaving
over arbitrary coupled networks (including cycles) preserves a constructive `Viability.Certificate`,
eternal `Viability.Kernel`, and `Becoming.Kernel.Modal.Gfp`. -/
theorem two_phase_bridge_restores_all_interleavings_safe {N : Nat} (M : MultiAgentUpgrade N)
    (touches coupled : Fin N → Fin N → Bool) (x_crit x₀ : Fin N → Nat)
    (hb : TwoPhaseBridgeConditions M touches coupled x_crit)
    (hInit : ∀ k : Fin N, x_crit k ≤ x₀ k) :
    Viability.Certificate (asyncProcess M (twoPhaseAllow M coupled)) (jointGuard M x_crit)
      (BridgeInv M coupled x_crit) ∧
    Viability.Kernel (asyncProcess M (twoPhaseAllow M coupled)) (jointGuard M x_crit)
      (initJointState M x₀) ∧
    Becoming.Kernel.Modal.Gfp
      (Becoming.Kernel.Modal.guardBoxOp
        (Becoming.Kernel.Modal.procStepRel (asyncProcess M (twoPhaseAllow M coupled)))
        (jointGuard M x_crit))
      (initJointState M x₀) := by
  have hCert : Viability.Certificate (asyncProcess M (twoPhaseAllow M coupled)) (jointGuard M x_crit)
      (BridgeInv M coupled x_crit) := by
    refine ⟨?_, ?_⟩
    · intro st ⟨_, hsub, hK⟩
      exact ⟨hsub,
             fun i k => Nat.le_trans (hb.floors_covered i (st.phase i) k) (hsub k),
             fun i k => ((M.profile i (st.phase i)).contract.cert.within (st.localState i) (hK i)).2.1 k⟩
    · intro st act st' hstep ⟨hEdge, hsub, hK⟩
      cases act with
      | ops oa d =>
        obtain ⟨hadm, hEq⟩ := hstep
        subst hEq
        refine ⟨hEdge, fun k => ?_, opsStep_preserves_K M st oa d hadm hK⟩
        have hBal : totalDraw M st.agent k ≤ totalSupply M st.phase k :=
          Nat.le_trans (totalDraw_le_totalDrawCap M st hK k) (edgeConsistent_site_balanced hb hEdge k)
        exact Nat.le_trans (hsub k)
          (substrate_step_ge_of_draw_le_supply (fun j _ => totalSupply M st.phase j)
            (totalDraw M st.agent) st.sub k hBal)
      | upgrade i target s' =>
        obtain ⟨hAllow, hKs', hEq⟩ := hstep
        subst hEq
        refine ⟨?_, hsub, ?_⟩
        · intro u v huv ⟨hu_pre, hv_post⟩
          cases hAllow with
          | inl hPhase1 =>
            have hTgt : target = .clamp := hPhase1.2
            cases Nat.decEq v.val i.val with
            | isTrue heq =>
              have hvi : v = i := Fin.eq_of_val_eq heq
              subst hvi
              change (setAgent st.agent v ⟨target, s'⟩ v).1 = .post at hv_post
              rw [setAgent_self] at hv_post
              change target = .post at hv_post
              rw [hTgt] at hv_post
              exact UpgradePhase.noConfusion hv_post
            | isFalse hnev =>
              have hv_old : st.phase v = .post := by
                change (setAgent st.agent i ⟨target, s'⟩ v).1 = .post at hv_post
                rw [setAgent_ne st.agent i v ⟨target, s'⟩ hnev] at hv_post
                exact hv_post
              cases Nat.decEq u.val i.val with
              | isTrue hequ =>
                have hui : u = i := Fin.eq_of_val_eq hequ
                subst hui
                change (setAgent st.agent u ⟨target, s'⟩ u).1 = .pre at hu_pre
                rw [setAgent_self] at hu_pre
                change target = .pre at hu_pre
                rw [hTgt] at hu_pre
                exact UpgradePhase.noConfusion hu_pre
              | isFalse hneu =>
                have hu_old : st.phase u = .pre := by
                  change (setAgent st.agent i ⟨target, s'⟩ u).1 = .pre at hu_pre
                  rw [setAgent_ne st.agent i u ⟨target, s'⟩ hneu] at hu_pre
                  exact hu_pre
                exact hEdge u v huv ⟨hu_old, hv_old⟩
          | inr hPhase2 =>
            have hTgt : target = .post := hPhase2.2.1
            have hNeigh : ∀ j : Fin N, coupled i j = true → st.phase j ≠ .pre := hPhase2.2.2
            cases Nat.decEq v.val i.val with
            | isTrue heq =>
              have hvi : v = i := Fin.eq_of_val_eq heq
              subst hvi
              cases Nat.decEq u.val v.val with
              | isTrue hequ =>
                have huv_eq : u = v := Fin.eq_of_val_eq hequ
                subst huv_eq
                change (setAgent st.agent u ⟨target, s'⟩ u).1 = .pre at hu_pre
                rw [setAgent_self] at hu_pre
                change target = .pre at hu_pre
                rw [hTgt] at hu_pre
                exact UpgradePhase.noConfusion hu_pre
              | isFalse hneu =>
                have hu_old : st.phase u = .pre := by
                  change (setAgent st.agent v ⟨target, s'⟩ u).1 = .pre at hu_pre
                  rw [setAgent_ne st.agent v u ⟨target, s'⟩ hneu] at hu_pre
                  exact hu_pre
                exact hNeigh u (hb.coupled_symm u v huv) hu_old
            | isFalse hnev =>
              have hv_old : st.phase v = .post := by
                change (setAgent st.agent i ⟨target, s'⟩ v).1 = .post at hv_post
                rw [setAgent_ne st.agent i v ⟨target, s'⟩ hnev] at hv_post
                exact hv_post
              cases Nat.decEq u.val i.val with
              | isTrue hequ =>
                have hui : u = i := Fin.eq_of_val_eq hequ
                subst hui
                change (setAgent st.agent u ⟨target, s'⟩ u).1 = .pre at hu_pre
                rw [setAgent_self] at hu_pre
                change target = .pre at hu_pre
                rw [hTgt] at hu_pre
                exact UpgradePhase.noConfusion hu_pre
              | isFalse hneu =>
                have hu_old : st.phase u = .pre := by
                  change (setAgent st.agent i ⟨target, s'⟩ u).1 = .pre at hu_pre
                  rw [setAgent_ne st.agent i u ⟨target, s'⟩ hneu] at hu_pre
                  exact hu_pre
                exact hEdge u v huv ⟨hu_old, hv_old⟩
        · intro j
          cases Nat.decEq j.val i.val with
          | isTrue heq =>
            have hj : j = i := Fin.eq_of_val_eq heq
            subst hj
            change (M.profile j (setAgent st.agent j ⟨target, s'⟩ j).1).contract.K
              (setAgent st.agent j ⟨target, s'⟩ j).2
            rw [setAgent_self]
            exact hKs'
          | isFalse hne =>
            change (M.profile j (setAgent st.agent i ⟨target, s'⟩ j).1).contract.K
              (setAgent st.agent i ⟨target, s'⟩ j).2
            rw [setAgent_ne st.agent i j ⟨target, s'⟩ hne]
            exact hK j
  have hInitInv : BridgeInv M coupled x_crit (initJointState M x₀) :=
    ⟨fun _ _ _ ⟨_, hv⟩ => UpgradePhase.noConfusion hv,
     hInit,
     fun i => (M.profile i .pre).contract.init_in⟩
  have hKern := hCert.kernel hInitInv
  exact ⟨hCert, hKern, Viability.kernel_iff_gfp.mp hKern⟩

/-- Restoration of the broken cyclic 2-agent witness from `async_cycle_breaks_naive_upgrade`:
applying `twoPhaseAllow` to `CyclicWitness.cyclicModel` restores `Becoming.Viability.Kernel`
across every asynchronous interleaving. -/
theorem cyclic_witness_restored_by_two_phase_bridge :
    Viability.Kernel
      (asyncProcess CyclicWitness.cyclicModel
        (twoPhaseAllow CyclicWitness.cyclicModel (fun _ _ => true)))
      (jointGuard CyclicWitness.cyclicModel CyclicWitness.xCrit)
      (CyclicWitness.fixedInitState .pre) := by
  have hb : TwoPhaseBridgeConditions CyclicWitness.cyclicModel
      (fun _ _ => true) (fun _ _ => true) CyclicWitness.xCrit :=
    { coupled_symm := fun _ _ _ => rfl
      shared_port_coupled := fun _ _ _ _ _ => rfl
      untouched_zero := fun _ _ _ h => Bool.noConfusion h
      clamp_draw_le := fun i k =>
        CyclicWitness.fin2_cases2
          (fun a b => (CyclicWitness.cyclicModel.profile a .clamp).contract.preCapExt b ≤
            CoreHelpers.natMin
              ((CyclicWitness.cyclicModel.profile a .pre).contract.preCapExt b)
              ((CyclicWitness.cyclicModel.profile a .post).contract.preCapExt b))
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) i k
      clamp_supply_ge := fun i k =>
        CyclicWitness.fin2_cases2
          (fun a b => CoreHelpers.natMax
              ((CyclicWitness.cyclicModel.profile a .pre).supply b)
              ((CyclicWitness.cyclicModel.profile a .post).supply b) ≤
            (CyclicWitness.cyclicModel.profile a .clamp).supply b)
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) i k
      pre_balanced := fun k =>
        CyclicWitness.fin2_cases
          (fun m => totalDrawCap CyclicWitness.cyclicModel (fun _ => .pre) m ≤
            totalSupply CyclicWitness.cyclicModel (fun _ => .pre) m)
          (by change 1 + 0 ≤ 0 + 1; exact Nat.le_refl 1)
          (by change 0 + 2 ≤ 2 + 0; exact Nat.le_refl 2) k
      post_balanced := fun k =>
        CyclicWitness.fin2_cases
          (fun m => totalDrawCap CyclicWitness.cyclicModel (fun _ => .post) m ≤
            totalSupply CyclicWitness.cyclicModel (fun _ => .post) m)
          (by change 2 + 0 ≤ 0 + 2; exact Nat.le_refl 2)
          (by change 0 + 1 ≤ 1 + 0; exact Nat.le_refl 1) k
      floors_covered := fun i p k => by
        cases p
        · exact CyclicWitness.fin2_cases2
            (fun a b => (CyclicWitness.cyclicModel.profile a .pre).objFloor b ≤ CyclicWitness.xCrit b)
            (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) i k
        · exact CyclicWitness.fin2_cases2
            (fun a b => (CyclicWitness.cyclicModel.profile a .clamp).objFloor b ≤ CyclicWitness.xCrit b)
            (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) i k
        · exact CyclicWitness.fin2_cases2
            (fun a b => (CyclicWitness.cyclicModel.profile a .post).objFloor b ≤ CyclicWitness.xCrit b)
            (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) i k }
  exact (two_phase_bridge_restores_all_interleavings_safe CyclicWitness.cyclicModel
    (fun _ _ => true) (fun _ _ => true) CyclicWitness.xCrit CyclicWitness.xInit
    hb (fun _ => Nat.le_succ_of_le (Nat.le_succ 2))).2.1

end OpenFrontier.EvolvingCertificatesCore
