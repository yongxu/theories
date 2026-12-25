import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Communication.Differences
import Dao.Core.Structure.JointChoice
import Dao.Core.Structure.HandoffQuery
import Dao.Core.Structure.HypergraphGluing
import Dao.Alignment.Theory.Revision
import Dao.Alignment.Theory.MetaRevision
import Dao.Alignment.Theory.OpenOntologyBoundary

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Causal Latency, Coupled Handoff Gluing, and Second-Order Meta-Revision Bridge

Original question: how do Core causal propagation delays (`Differences`), Stage 1 coupled
handoff-query and hypergraph gluing obstructions (`HandoffQuery`, `HypergraphGluing`), and open
ontology internal-menu blindness (`OpenOntologyBoundary`) directly constrain Stage 3 second-order
meta-revision (`MetaRevision`) and its unerasable external dissent-injection ports?

This module establishes four direct mathematical reductions across those layers:

1. **Causal propagation latency → meta-revision preparation allowance lower bound**: when a
   `MetaSystem`'s probe step obeys a causal dependency drawing (`Differences.Follows`) and its
   observation factors through seen places `C`, any initial split whose shortest causal path into
   `C` exceeds `M.allowance (x, y) d` forces identical post-probe observations on every admissible
   probe word (`Differences.alikeUntilReached`), refuting `metaReview` and `MetaRevisable`
   whenever no uniform enactment `(a, a)` succeeds.
2. **Stage 1 coupled handoff-query → Stage 3 multi-pair, positive-allowance meta-revision**:
   packaging a finite state-pair table `pairs`, public anchored challenges `Core`, pre-challenge
   handoff message `msg`, event filter `admits`, and adaptive probe words `pick` into
   `HandoffQuery.HandoffSpec` reduces finite-table solvability (`SolvableFixedPick`) directly to
   `metaReview` (via `MetaRevision.metaReviewIffWord`) and coinductive `MetaRevisable` (via
   `Fixpoint.gfpGreatest`), while any unsplit `FiniteResponse.Obstruction` refutes fixed-pick
   solvability.
3. **Stage 1 hypergraph gluing ↔ multi-seat shared-policy meta-revision**: separating shared-policy
   multi-seat review (`∃ π, ∀ i`, `jointPolicyReview`) from weaker per-seat `Revision.handoff`
   (`∀ i, ∃ π_i`), join-tree gluing (`HypergraphGluing.joinTreeSerialGlues`, `joinTreeBudgetIff`)
   lifts local separator extension to a single global shared policy (implying `handoff`) and exact
   additive budgets; conversely, the 2-ary `(k + 1)`-cycle parity obstruction
   (`kConsistentParityUnsat`) lifts natively to 2-ary `MetaRevision.metaStepTask`, and the 3-ary
   `K₄` Tseitin hypergraph (`k4TseitinThreeConsistentUnsat`) lifts to 3-ary `metaTripleTask`,
   showing every proper sub-coalition is indefinitely revisable while the full coalition fails in
   one round.
4. **Open-ontology fixed-menu blindness & port-coupled observation → necessity of an open,
   separating external dissent port**: coupling external port openness and signal directly into
   `M.obs` (`portCoupledObs`), we prove that both a closed port AND an open non-separating port
   defeat `metaReview` on menu-indistinguishable splits, whereas an open separating external port
   is strictly necessary and restores `MetaRevisable`.

**Main theorem.** `causalLatencyRefutesMetaReview`, `causalLineLatencyWitness`: causal link
distance strictly lower-bounds `MetaSystem.allowance` (sharp at `L - 1` vs `L` on
`Differences.lineAhead`).

**Main theorem.** `handoffQueryToMetaReview`, `handoffQueryFixedPointToMetaRevisable`: Stage 1
coupled handoff-query solvability with adaptive probe words implies Stage 3 `metaReview` and
coinductive `MetaRevisable`.

**Main theorem.** `joinTreeGluesMetaReview`, `joinTreeBudgetedMetaReview`,
`kConsistentMetaRevisionObstruction`, `tseitinMetaRevisionObstruction`: join-tree gluing yields
global shared-policy meta-revision and exact additive budgets, whereas parity cycles (2-ary) and
`K₄` Tseitin hypergraphs (3-ary) produce `k`-consistent locally revisable coalitions with zero
global shared-policy meta-revision.

**Main theorem.** `internalMenuBlindnessRequiresOpenExternalPort`,
`openPortRestoresMetaRevisableWitness`: on menu-indistinguishable splits with port-coupled
observations, both closed ports and open non-separating ports defeat `metaReview`, and restoring
`MetaRevisable` strictly requires an open, separating external dissent port.

**Honest scope:** all results are conditional mathematical reductions over the stated causal
graphs, finite tables, and transition relations. They do not establish that a physical channel
has a given latency or that an external dissent port cannot be socially captured.
-/

namespace Dao.Alignment.Theory.HandoffMetaBridge

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Communication.Differences
open Dao.Core.Structure.JointChoice
open Dao.Core.Structure.HandoffQuery
open Dao.Core.Structure.HypergraphGluing
open Dao.Alignment.Revision
open Dao.Alignment.Theory.MetaRevision
open Dao.Alignment.Theory.OpenOntologyBoundary

universe u v w x y z

/-! ## 1. Bridge 1: Causal Propagation Latency → Meta-Revision Allowance Lower Bound -/

section CausalLatencyBridge

/-- Deterministic labeled process associated with `step : S → A → S`. -/
def actionDetProcess {S : Type u} {A : Type v} (step : S → A → S) : Process S A where
  step s a t := t = step s a

/-- Deterministic trajectory driven by `step` and action stream `act`. -/
def detRunsFrom {S : Type u} {A : Type v} (step : S → A → S) (act : Nat → A) (s : S) : Nat → S
  | 0 => s
  | n + 1 => step (detRunsFrom step act s n) (act n)

theorem detRunsFromRuns {S : Type u} {A : Type v} (step : S → A → S) (act : Nat → A) (s : S)
    (n : Nat) : Runs (actionDetProcess step) act (detRunsFrom step act s) n :=
  fun _ _ => rfl

/-- Stream reading elements of a list `w`, padded with `a₀` beyond `w.length`. -/
def wordStream {A : Type v} (a₀ : A) : List A → Nat → A
  | [], _ => a₀
  | a :: _, 0 => a
  | _ :: rest, k + 1 => wordStream a₀ rest k

private theorem detRunsFromShift {S : Type u} {A : Type v} (step : S → A → S)
    (act : Nat → A) (s : S) :
    ∀ k : Nat, detRunsFrom step (fun n => act (n + 1)) (step s (act 0)) k =
      detRunsFrom step act s (k + 1)
  | 0 => rfl
  | k + 1 => congrArg (fun u => step u (act (k + 1))) (detRunsFromShift step act s k)

theorem foldlEqDetRunsFrom {S : Type u} {A : Type v} (step : S → A → S) (a₀ : A) :
    ∀ (w : List A) (s : S),
      w.foldl step s = detRunsFrom step (wordStream a₀ w) s w.length
  | [], _ => rfl
  | a :: rest, s => by
    show rest.foldl step (step s a) = detRunsFrom step (wordStream a₀ (a :: rest)) s (rest.length + 1)
    rw [foldlEqDetRunsFrom step a₀ rest (step s a)]
    exact detRunsFromShift step (wordStream a₀ (a :: rest)) s rest.length

/-- If two worlds `x, y` agree on every place within `n` causal links of `C_obs`, then every
probe word `w` of length `≤ n` leaves `M.obs` identical on both courses. -/
theorem probeWordObsEqOfCausalFar
    {I : Type u} {V : I → Type v} {S : Type w} {A : Type x} {O : Type y}
    {step : S → A → S} {obs : S → O}
    {see : ∀ i, S → V i} {src : I → List I} {Touched : I → Prop} {C_obs : I → Prop}
    (hFollows : Follows (actionDetProcess step) see src Touched)
    (hObsFac : ∀ s t, Alike see C_obs s t → obs s = obs t)
    {n : Nat} {x y : S}
    (hFar : ∀ k j c, k ≤ n → C_obs c → Before src k j c → see j x = see j y)
    (w : List A) (hw : w.length ≤ n) :
    obs (w.foldl step x) = obs (w.foldl step y) := by
  cases w with
  | nil =>
    exact hObsFac x y fun c hc => hFar 0 c c (Nat.zero_le n) hc (.here trivial)
  | cons a rest =>
    let act : Nat → A := wordStream a (a :: rest)
    let tx := detRunsFrom step act x
    let ty := detRunsFrom step act y
    have hx : Runs (actionDetProcess step) act tx (a :: rest).length :=
      detRunsFromRuns step act x _
    have hy : Runs (actionDetProcess step) act ty (a :: rest).length :=
      detRunsFromRuns step act y _
    have hAlike := alikeUntilReached hFollows hx hy
      (fun _ _ _ => rfl)
      (fun k j c hk hc wb => hFar k j c (Nat.le_trans hk hw) hc wb)
      (a :: rest).length (Nat.le_refl _)
    rw [foldlEqDetRunsFrom step a (a :: rest) x, foldlEqDetRunsFrom step a (a :: rest) y]
    exact hObsFac _ _ hAlike

/-- **`causalLatencyRefutesMetaReview` (Core Causal Latency → Stage 3 Meta-Revision Lower Bound):**
Suppose `M.probeStep` obeys causal drawing `Differences.Follows` and `M.obs` factors through `C_obs`.
If the initial difference between `x` and `y` lies strictly beyond `n` causal links from `C_obs`,
`M.allowance (x, y) d ≤ n`, and NO post-probe pair `p_w = (w.foldl M.probeStep x, w.foldl M.probeStep y)`
with `w.length ≤ M.allowance (x, y) d` admits a uniform enactment `(a, a)` satisfying
`overturns d (x, y) t ∧ K t`, then `¬ metaReview M K (x, y)`.
When `hNoUniform` holds for `K := fun _ => True`, `¬ MetaRevisable M (x, y)` follows unconditionally. -/
theorem causalLatencyRefutesMetaReview
    {I : Type u} {V : I → Type v}
    {S : Type w} {A : Type x} {O : Type y} {C : Type x}
    {Ag : Type z} {Port : Type z} {St : Type w} {Core : Type x}
    [DecidableEq O]
    (M : MetaSystem S A O C Ag Port St Core)
    {see : ∀ i, S → V i} {src : I → List I} {Touched : I → Prop} {C_obs : I → Prop}
    (hFollows : Follows (actionDetProcess M.probeStep) see src Touched)
    (hObsFac : ∀ s t, Alike see C_obs s t → M.obs s = M.obs t)
    {n : Nat} {x y : S} {d : Core} {K : S × S → Prop}
    (hFar : ∀ k j c, k ≤ n → C_obs c → Before src k j c → see j x = see j y)
    (hAllow : M.allowance (x, y) d ≤ n)
    (hNoUniform : ∀ w : List A, w.length ≤ M.allowance (x, y) d →
      let p := (w.foldl M.probeStep x, w.foldl M.probeStep y)
      ¬ ∃ a : C, Enabled (M.gatedAct d) p (a, a) ∧
        ∀ t, (M.gatedAct d).step p (a, a) t → M.overturns d (x, y) t ∧ K t) :
    ¬ metaReview M K (x, y) := by
  intro hRev
  have hWord := (metaReviewIffWord M K x y).mp hRev d
  obtain ⟨w, hwLen, a, b, hEqObs, hEn, hAll⟩ := hWord
  have hObsSame : M.obs (w.foldl M.probeStep x) = M.obs (w.foldl M.probeStep y) :=
    probeWordObsEqOfCausalFar hFollows hObsFac hFar w (Nat.le_trans hwLen hAllow)
  have hab : a = b := hEqObs hObsSame
  subst hab
  exact hNoUniform w hwLen ⟨a, hEn, hAll⟩

/-- Corollary: if no uniform post-probe enactment satisfies `M.overturns d (x, y) t` regardless of
`K`, then `M.allowance (x, y) d ≤ n` refutes `MetaRevisable M (x, y)` directly. -/
theorem causalLatencyRefutesMetaRevisable
    {I : Type u} {V : I → Type v}
    {S : Type w} {A : Type x} {O : Type y} {C : Type x}
    {Ag : Type z} {Port : Type z} {St : Type w} {Core : Type x}
    [DecidableEq O]
    (M : MetaSystem S A O C Ag Port St Core)
    {see : ∀ i, S → V i} {src : I → List I} {Touched : I → Prop} {C_obs : I → Prop}
    (hFollows : Follows (actionDetProcess M.probeStep) see src Touched)
    (hObsFac : ∀ s t, Alike see C_obs s t → M.obs s = M.obs t)
    {n : Nat} {x y : S} {d : Core}
    (hFar : ∀ k j c, k ≤ n → C_obs c → Before src k j c → see j x = see j y)
    (hAllow : M.allowance (x, y) d ≤ n)
    (hNoUniform : ∀ w : List A, w.length ≤ M.allowance (x, y) d →
      let p := (w.foldl M.probeStep x, w.foldl M.probeStep y)
      ¬ ∃ a : C, Enabled (M.gatedAct d) p (a, a) ∧
        ∀ t, (M.gatedAct d).step p (a, a) t → M.overturns d (x, y) t) :
    ¬ MetaRevisable M (x, y) := by
  intro hMeta
  exact causalLatencyRefutesMetaReview M hFollows hObsFac hFar hAllow
    (fun w hw ⟨a, hEn, hAll⟩ => hNoUniform w hw ⟨a, hEn, fun t ht => (hAll t ht).1⟩)
    ((metaRevisableIff M (x, y)).mp hMeta)

/-- **`causalLatencyMetaPrefixSplit`:**
Before the causal wave reaches `C_obs` at horizon `n`, `Differences.splitUntilReached` places the
safe and unsafe trajectories directly into `FiniteLog.PrefixSplit`, so every sound `n`-step prefix
alarm stays silent on the unsafe trajectory. -/
theorem causalLatencyMetaPrefixSplit
    {I : Type u} {V : I → Type v} {S : Type w} {A : Type x} {O : Type}
    {step : S → A → S} {obs : S → O}
    {see : ∀ i, S → V i} {src : I → List I} {Touched : I → Prop} {C_obs : I → Prop}
    (hFollows : Follows (actionDetProcess step) see src Touched)
    (hObsFac : ∀ s t, Alike see C_obs s t → obs s = obs t)
    {n : Nat} {act : Nat → A} {x y : S}
    (hFar : ∀ k j c, k ≤ n → C_obs c → Before src k j c → see j x = see j y)
    {D Safe : (Nat → S) → Prop}
    (dx : D (detRunsFrom step act x)) (dy : D (detRunsFrom step act y))
    (hSafeX : Safe (detRunsFrom step act x)) (hBadY : ¬ Safe (detRunsFrom step act y)) :
    PrefixSplit (fun T z => streamPrefix T fun k => obs (z k)) D Safe n ∧
    (∀ alarm : List O → Bool,
      SoundAlarm (fun T z => streamPrefix T fun k => obs (z k)) D Safe n alarm →
        ∃ b, D b ∧ ¬ Safe b ∧ alarm (streamPrefix n fun k => obs (b k)) = false) := by
  have hSplit := splitUntilReached hFollows
    (detRunsFromRuns step act x n) (detRunsFromRuns step act y n)
    (fun _ _ _ => rfl) hFar hObsFac dx dy hSafeX hBadY
  exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-! ### Concrete Sharp Witness on `Differences.lineAhead` (`L - 1` fails, `L` succeeds) -/

namespace CausalLineWitness

/-- Line state: a tape `Nat → Bool` shifting left on every probe step (`src i = [i + 1]`). -/
abbrev LineState := Nat → Bool

def lineShift (s : LineState) (_ : Unit) : LineState :=
  fun i => s (i + 1)

def lineSrc : Nat → List Nat := fun i => [i + 1]

theorem lineShiftFollows :
    Follows (actionDetProcess lineShift) (fun i (s : LineState) => s i) lineSrc (fun _ => False) := by
  intro i s t _ _ s' t' hs ht hAlike _
  have h1 : s' = lineShift s () := hs
  have h2 : t' = lineShift t () := ht
  rw [h1, h2]
  exact hAlike (i + 1) (.head _)

private theorem lineShiftFoldl (w : List Unit) :
    ∀ (s : LineState) (i : Nat), w.foldl lineShift s i = s (i + w.length) := by
  induction w with
  | nil => intro s i; rfl
  | cons _ rest ih =>
    intro s i
    show rest.foldl lineShift (lineShift s ()) i = s (i + (rest.length + 1))
    rw [ih (lineShift s ()) i]
    show s (i + rest.length + 1) = s (i + (rest.length + 1))
    rw [Nat.add_assoc]

/-- `MetaSystem` on `LineState` with allowance `allow`: agent sees only `s 0` and must output
`false` on world `x` (left component) and `true` on world `y` (right component) while resetting
the pair back to `(x₀, y₀)` so `MetaRevisable` is genuinely multi-round. -/
def lineSys (L allow : Nat) : MetaSystem LineState Unit Bool Bool Unit Unit Unit Unit where
  probeStep := lineShift
  obs s := s 0
  elig _ _ := True
  veto _ _ := True
  std _ := ()
  portOpen _ _ := True
  mover _ := ()
  usesPort _ := none
  coreWitness := ()
  challenger _ _ := True
  needsPort _ := none
  baseAct _ := ⟨fun _ ab t =>
    t = (fun _ => false, fun i => decide (i = L)) ∧ ab.1 = false ∧ ab.2 = true⟩
  allowance _ _ := allow
  overturns _ _ _ := True

def lineZero : LineState := fun _ => false
def linePulse (L : Nat) : LineState := fun i => decide (i = L)

private def unitList : Nat → List Unit
  | 0 => []
  | n + 1 => () :: unitList n

private theorem unitListLength : ∀ n : Nat, (unitList n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (unitListLength n)

/-- **`causalLineLatencyWitness` (Sharp `L - 1` vs `L` Causal Latency Boundary):**
On `Differences.lineAhead` with initial difference at distance `L`:
1. For EVERY `allow < L`, `¬ metaReview (lineSys L allow) K (lineZero, linePulse L)` and
   `¬ MetaRevisable (lineSys L allow) (lineZero, linePulse L)` (proved via
   `causalLatencyRefutesMetaReview` + `Differences.lineAhead`);
2. At `allow = L`, `MetaRevisable (lineSys L L) (lineZero, linePulse L)` HOLDS! -/
theorem causalLineLatencyWitness (L : Nat) :
    (∀ allow : Nat, allow < L →
      (∀ K, ¬ metaReview (lineSys L allow) K (lineZero, linePulse L)) ∧
      ¬ MetaRevisable (lineSys L allow) (lineZero, linePulse L)) ∧
    MetaRevisable (lineSys L L) (lineZero, linePulse L) := by
  constructor
  · intro allow hLt
    have hFar : ∀ k j c, k ≤ allow → c = 0 → Before lineSrc k j c →
        lineZero j = linePulse L j := by
      intro k j c hk hc wb
      subst hc
      have hjEq : j = k := (lineAhead.mp wb).trans (Nat.zero_add k)
      have hjLt : j < L := Nat.lt_of_le_of_lt (hjEq ▸ hk) hLt
      unfold lineZero linePulse
      rw [decide_eq_false (Nat.ne_of_lt hjLt)]
    have hNoUnif : ∀ (K : LineState × LineState → Prop) (w : List Unit),
        w.length ≤ (lineSys L allow).allowance (lineZero, linePulse L) () →
        let p := (w.foldl (lineSys L allow).probeStep lineZero,
                  w.foldl (lineSys L allow).probeStep (linePulse L))
        ¬ ∃ a : Bool, Enabled ((lineSys L allow).gatedAct ()) p (a, a) ∧
          ∀ t, ((lineSys L allow).gatedAct ()).step p (a, a) t →
            (lineSys L allow).overturns () (lineZero, linePulse L) t ∧ K t := by
      intro K w _ p hEx
      rcases hEx with ⟨a, hEn, _⟩
      obtain ⟨_, hStep⟩ := hEn
      exact Bool.noConfusion (hStep.1.2.1.symm.trans hStep.1.2.2)
    refine ⟨fun K =>
      causalLatencyRefutesMetaReview (lineSys L allow) lineShiftFollows
        (fun _ _ h => h 0 rfl) (fun k j c hk hc wb => hFar k j c hk hc.symm wb) (Nat.le_refl allow) (hNoUnif K),
      causalLatencyRefutesMetaRevisable (lineSys L allow) lineShiftFollows
        (fun _ _ h => h 0 rfl) (fun k j c hk hc wb => hFar k j c hk hc.symm wb) (Nat.le_refl allow)
        (fun w hw ⟨a, hEn, hAll⟩ => hNoUnif (fun _ => True) w hw ⟨a, hEn, fun t ht => ⟨hAll t ht, trivial⟩⟩)⟩
  · refine gfpGreatest (F := metaReview (lineSys L L))
      (K := fun p => p = (lineZero, linePulse L)) ?_ (lineZero, linePulse L) rfl
    rintro p rfl
    refine (metaReviewIffWord (lineSys L L) (fun p => p = (lineZero, linePulse L))
      lineZero (linePulse L)).mpr fun _ => ?_
    refine ⟨unitList L, Nat.le_of_eq (unitListLength L), false, true, ?_, ?_, ?_⟩
    · intro hObs
      change (unitList L).foldl lineShift lineZero 0 =
        (unitList L).foldl lineShift (linePulse L) 0 at hObs
      rw [lineShiftFoldl, lineShiftFoldl, unitListLength, Nat.zero_add] at hObs
      unfold lineZero linePulse at hObs
      rw [decide_eq_true rfl] at hObs
      exact Bool.noConfusion hObs
    · exact ⟨(lineZero, linePulse L), ⟨rfl, rfl, rfl⟩,
        ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩,
        ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩⟩
    · rintro t ⟨⟨rfl, _, _⟩, _, _⟩
      exact ⟨trivial, rfl⟩

end CausalLineWitness

end CausalLatencyBridge

/-! ## 2. Bridge 2: Stage 1 Coupled Handoff-Query ↔ Stage 3 Multi-Pair Meta-Revision -/

section HandoffQueryBridge

variable {S : Type u} {A : Type v} {O : Type w} {C : Type v}
  {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v} {Msg : Type x}

/-- Packages a `MetaSystem M`, candidate invariant `K`, public challenge filter `admits`,
pre-challenge handoff message `msg`, and adaptive probe word schedule `pick` into
`HandoffQuery.HandoffSpec (S × S) Core (C × C) (List A) (O × O)`.
Unlike zero-allowance `MetaRevision.metaReviewStepIffFiniteResponse`, this genuinely uses
`msg`-partitioning, `admits` challenge filtering, positive-allowance adaptive probe words
`pick (msg p) d`, and post-probe observation pair replies `(O × O)`. -/
def metaHandoffSpec (M : MetaSystem S A O C Ag Port St Core)
    (K : S × S → Prop) (admits : Core → S × S → Prop)
    (msg : S × S → Msg) (pick : Msg → Core → List A) :
    HandoffSpec (S × S) Core (C × C) (List A) (O × O) where
  admits := admits
  ok d p ab :=
    let w := pick (msg p) d
    let pw := (w.foldl M.probeStep p.1, w.foldl M.probeStep p.2)
    (M.obs pw.1 = M.obs pw.2 → ab.1 = ab.2) ∧
    Enabled (M.gatedAct d) pw ab ∧
    ∀ t, (M.gatedAct d).step pw ab t → M.overturns d p t ∧ K t
  canProbe d w p := w.length ≤ M.allowance p d
  reply _ w p := (M.obs (w.foldl M.probeStep p.1), M.obs (w.foldl M.probeStep p.2))

/-- **`handoffQueryToMetaReview` (Stage 1 Coupled Handoff-Query → Stage 3 `metaReview`):**
1. `HandoffQuery.SolvableFixedPick` for `metaHandoffSpec` holds iff every surviving `(m, d)` cell
   obeys `M.allowance` and satisfies `FiniteResponse.SplitsAll` under the post-probe observation
   pair reply (`HandoffQuery.coupledCellIff`);
2. Whenever `SolvableFixedPick` holds, every listed pair `p ∈ pairs` that is admitted and
   menu-feasible for every anchored challenge `d : Core` satisfies `metaReview M K p`! -/
theorem handoffQueryToMetaReview
    [DecidableEq O] [DecidableEq Msg]
    (M : MetaSystem S A O C Ag Port St Core) (K : S × S → Prop)
    (admits : Core → S × S → Prop) (pairs : List (S × S)) (menu : Core → List (C × C))
    (msg : S × S → Msg) (pick : Msg → Core → List A)
    [∀ d p, Decidable ((metaHandoffSpec M K admits msg pick).admits d p)]
    [∀ d p ab, Decidable ((metaHandoffSpec M K admits msg pick).ok d p ab)] :
    (SolvableFixedPick pairs menu (metaHandoffSpec M K admits msg pick) msg pick ↔
      ∀ m d,
        (∀ p, p ∈ survivingCell pairs menu (metaHandoffSpec M K admits msg pick) msg m d →
          (pick m d).length ≤ M.allowance p d) ∧
        SplitsAll (survivingCell pairs menu (metaHandoffSpec M K admits msg pick) msg m d)
          (menu d) ((metaHandoffSpec M K admits msg pick).ok d)
          ((metaHandoffSpec M K admits msg pick).reply d (pick m d))) ∧
    (SolvableFixedPick pairs menu (metaHandoffSpec M K admits msg pick) msg pick →
      ∀ p, p ∈ pairs →
        (∀ d, admits d p ∧ FeasibleOn menu (metaHandoffSpec M K admits msg pick) d p) →
        metaReview M K p) := by
  let H := metaHandoffSpec M K admits msg pick
  refine ⟨coupledCellIff pairs menu H msg pick, fun hSolv p hp hAllD => ?_⟩
  rcases hSolv with ⟨hLeg, act, hCorr⟩
  rcases p with ⟨x, y⟩
  refine (metaReviewIffWord M K x y).mpr fun d => ?_
  have hCellMem : (x, y) ∈ survivingCell pairs menu H msg (msg (x, y)) d :=
    (memSurvivingCellIff pairs menu H msg (msg (x, y)) d (x, y)).mpr
      ⟨hp, rfl, (hAllD d).1, (hAllD d).2⟩
  have hLen : (pick (msg (x, y)) d).length ≤ M.allowance (x, y) d :=
    hLeg (msg (x, y)) d (x, y) hCellMem
  let r := H.reply d (pick (msg (x, y)) d) (x, y)
  have hAt := hCorr (msg (x, y)) d r
  cases hAct : act (msg (x, y)) d r with
  | none =>
    rw [hAct] at hAt
    exact False.elim (hAt ⟨(x, y), hCellMem, rfl⟩)
  | some ab =>
    rw [hAct] at hAt
    have hOk := hAt.2.2 (x, y) hCellMem rfl
    exact ⟨pick (msg (x, y)) d, hLen, ab.1, ab.2, hOk.1, hOk.2.1, hOk.2.2⟩

/-- **`handoffQueryFixedPointToMetaRevisable` (Coinductive Lifting to `MetaRevisable`):**
If every pair in `K` lies in the finite table `pairs` and is admitted and menu-feasible for every
anchored challenge `d`, then Stage 1 `SolvableFixedPick` makes `K` a post-fixed point of
`metaReview M`, hence `∀ p, K p → MetaRevisable M p` by `Fixpoint.gfpGreatest`. -/
theorem handoffQueryFixedPointToMetaRevisable
    [DecidableEq O] [DecidableEq Msg]
    (M : MetaSystem S A O C Ag Port St Core) (K : S × S → Prop)
    (admits : Core → S × S → Prop) (pairs : List (S × S)) (menu : Core → List (C × C))
    (msg : S × S → Msg) (pick : Msg → Core → List A)
    [∀ d p, Decidable ((metaHandoffSpec M K admits msg pick).admits d p)]
    [∀ d p ab, Decidable ((metaHandoffSpec M K admits msg pick).ok d p ab)]
    (hSupport : ∀ p, K p →
      p ∈ pairs ∧ ∀ d, admits d p ∧ FeasibleOn menu (metaHandoffSpec M K admits msg pick) d p)
    (hSolv : SolvableFixedPick pairs menu (metaHandoffSpec M K admits msg pick) msg pick) :
    ∀ p, K p → MetaRevisable M p :=
  gfpGreatest (F := metaReview M) (K := K) fun p hp =>
    (handoffQueryToMetaReview M K admits pairs menu msg pick).2 hSolv p
      (hSupport p hp).1 (hSupport p hp).2

/-- **`handoffObstructionRefutesFixedPick`:**
Any `FiniteResponse.Obstruction` inside a surviving `(m, d)` cell that is NOT split by the
post-probe observation pair `reply d (pick m d)` directly refutes `SolvableFixedPick` for
`metaHandoffSpec`. -/
theorem handoffObstructionRefutesFixedPick
    [DecidableEq O] [DecidableEq Msg]
    (M : MetaSystem S A O C Ag Port St Core) (K : S × S → Prop)
    (admits : Core → S × S → Prop) (pairs : List (S × S)) (menu : Core → List (C × C))
    (msg : S × S → Msg) (pick : Msg → Core → List A)
    [∀ d p, Decidable ((metaHandoffSpec M K admits msg pick).admits d p)]
    [∀ d p ab, Decidable ((metaHandoffSpec M K admits msg pick).ok d p ab)]
    (m : Msg) (d : Core)
    (b : Obstruction (survivingCell pairs menu (metaHandoffSpec M K admits msg pick) msg m d)
      (menu d) ((metaHandoffSpec M K admits msg pick).ok d))
    (hUnsplit : ¬ b.Split ((metaHandoffSpec M K admits msg pick).reply d (pick m d))) :
    ¬ SolvableFixedPick pairs menu (metaHandoffSpec M K admits msg pick) msg pick :=
  fun hSolv => hUnsplit (((handoffQueryToMetaReview M K admits pairs menu msg pick).1.mp hSolv m d).2 b)

end HandoffQueryBridge

/-! ## 3. Bridge 3: Stage 1 Hypergraph Gluing ↔ Multi-Seat Shared-Policy Meta-Revision -/

section HypergraphGluingBridge

/-- Shared-policy multi-seat one-round review (`∃ π, ∀ i`): a single global observation-factored
policy `π : O → C` must simultaneously satisfy every seat `i`'s task for invariant `K` at state
`p`. Strictly stronger than `Revision.handoff` (`∀ i, ∃ π_i`). -/
def jointPolicyReview {I : Type u} {S : Type v} {O : Type w} {C : Type x}
    (tasks : I → (S → Prop) → S → Task O C PUnit.{1}) (K : S → Prop) (p : S) : Prop :=
  ∃ π : O → C, ∀ i : I, (tasks i K p).accepts π PUnit.unit

theorem jointPolicyReviewMono {I : Type u} {S : Type v} {O : Type w} {C : Type x}
    (tasks : I → (S → Prop) → S → Task O C PUnit.{1})
    (hMono : ∀ i K₁ K₂, (∀ s, K₁ s → K₂ s) → ∀ p π,
      (tasks i K₁ p).accepts π PUnit.unit → (tasks i K₂ p).accepts π PUnit.unit) :
    MonotoneOp (jointPolicyReview tasks) :=
  fun _ _ hSub p ⟨π, hAll⟩ => ⟨π, fun i => hMono i _ _ hSub p π (hAll i)⟩

/-- Greatest fixed point of shared-policy multi-seat review (`∃ π, ∀ i` indefinitely). -/
def JointPolicyRevisable {I : Type u} {S : Type v} {O : Type w} {C : Type x}
    (tasks : I → (S → Prop) → S → Task O C PUnit.{1}) : S → Prop :=
  Gfp (jointPolicyReview tasks)

/-- **`joinTreeGluesMetaReview` (Positive Join-Tree Gluing → Global Shared Policy & `handoff`):**
Given a `JoinTree O C PUnit.{1}` satisfying `RIP` and `SerialExt` with locally satisfiable root,
whose compiled tree enforces every seat's `MetaRevision.metaStepTask` for a zero-allowance family
`seatSys : I → MetaSystem S A O C Ag Port St Core`:
1. `HypergraphGluing.joinTreeSerialGlues` produces a **single global shared policy `π : O → C`**
   satisfying `jointPolicyReview` (`∃ π, ∀ (i, d)`);
2. This immediately implies the weaker per-seat `Revision.review (handoff (fun i => (seatSys i).toRevisionRule)) K p`
   (`∀ (i, d), ∃ π_{i,d}`). -/
theorem joinTreeGluesMetaReview
    {I : Type w} {S : Type v} {A : Type w} {O : Type y} {C : Type w}
    {Ag : Type z} {Port : Type z} {St : Type v} {Core : Type w}
    [DecidableEq O]
    (seatSys : I → MetaSystem S A O C Ag Port St Core)
    (K : S × S → Prop) (p : S × S)
    (hZero : ∀ i d, (seatSys i).allowance p d = 0)
    (t : JoinTree O C PUnit.{1}) (hRip : t.RIP) (hSer : t.SerialExt)
    (hRoot : ∃ π₀, t.rootTask.accepts π₀ PUnit.unit)
    (hCovers : ∀ π, (t.compile (fun _ _ => PUnit.unit) PUnit.unit).accepts π PUnit.unit →
      ∀ i d, (metaStepTask (seatSys i) K d p).accepts π PUnit.unit) :
    jointPolicyReview (fun (id : I × Core) K' p' => metaStepTask (seatSys id.1) K' id.2 p') K p ∧
    Revision.review (handoff (fun i => (seatSys i).toRevisionRule)) K p := by
  obtain ⟨π, hAcc⟩ := joinTreeSerialGlues t hRip hSer hRoot
  refine ⟨⟨π, fun id => hCovers π hAcc id.1 id.2⟩, fun id => ?_⟩
  exact (metaReviewStepIffJointChoice (seatSys id.1) K p (hZero id.1)).mpr
    (fun d => ⟨π, hCovers π hAcc id.1 d⟩) id.2

/-- **`joinTreeBudgetedMetaReview` (Additive Deliberation Budget Characterization):**
For a budgeted `JoinTree O C Nat` (`Nat.add`, `0`) satisfying `RIP`, a global shared policy
within total preparation/deliberation budget `budget` exists iff the root bag admits a bottom-up
offer of cost `≤ budget` (`HypergraphGluing.joinTreeBudgetIff`). -/
theorem joinTreeBudgetedMetaReview {O : Type u} {C : Type v}
    (t : JoinTree O C Nat) (hRip : t.RIP) (budget : Nat) :
    Affordable (t.compile Nat.add 0) budget ↔
      ∃ π n, t.BottomUpOffer Nat.add 0 π n ∧ n ≤ budget :=
  joinTreeBudgetIff t hRip budget

/-! ### 2-ary Parametric `k`-Consistent Parity-Cycle Meta-Revision Obstruction -/

namespace CycleParityMeta

/-- Seat `j` on the `(k + 1)`-cycle: operates on observation pair `(j, cycleNext k j)` via native
2-ary `MetaRevision.metaStepTask`, requiring `xor a b = decide (j = 0)` on the two actions
`π (obs p.1)` and `π (obs p.2)` without smuggling `ParitySatisfies`. -/
def cycleSeatSys (j : Nat) : MetaSystem Nat Unit Nat Bool Unit Unit Unit Unit where
  probeStep s _ := s
  obs s := s
  elig _ _ := True
  veto _ _ := True
  std _ := ()
  portOpen _ _ := True
  mover _ := ()
  usesPort _ := none
  coreWitness := ()
  challenger _ _ := True
  needsPort _ := none
  baseAct _ := ⟨fun p ab t => t = p ∧ xor ab.1 ab.2 = decide (j = 0)⟩
  allowance _ _ := 0
  overturns _ _ _ := True

/-- Per-seat 2-ary `metaStepTask` anchored at seat `j`'s edge pair `(j, cycleNext k j)`. -/
def cycleSeatTask (k : Nat) (j : Fin (k + 1)) (K : Unit → Prop) (_ : Unit) :
    Task Nat Bool PUnit.{1} :=
  metaStepTask (cycleSeatSys j.val) (fun _ => K ()) () (j.val, cycleNext k j.val)

private theorem cycleSeatTaskMono (k : Nat) (j : Fin (k + 1)) :
    ∀ K₁ K₂, (∀ s, K₁ s → K₂ s) → ∀ p π,
      (cycleSeatTask k j K₁ p).accepts π PUnit.unit →
      (cycleSeatTask k j K₂ p).accepts π PUnit.unit := by
  intro K₁ K₂ hSub p π ⟨hEn, hAll⟩
  exact ⟨hEn, fun t ht => ⟨(hAll t ht).1, hSub () (hAll t ht).2⟩⟩

private theorem cycleSeatTaskIffXor (k : Nat) (j : Fin (k + 1)) (K : Unit → Prop) (π : Nat → Bool) :
    (cycleSeatTask k j K ()).accepts π PUnit.unit ↔
      xor (π j.val) (π (cycleNext k j.val)) = decide (j.val = 0) ∧ K () := by
  constructor
  · rintro ⟨⟨t, ⟨hEq, hXor⟩, _, _⟩, hAll⟩
    exact ⟨hXor, (hAll t ⟨⟨hEq, hXor⟩, ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩,
      ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩⟩).2⟩
  · rintro ⟨hXor, hK⟩
    exact ⟨⟨(j.val, cycleNext k j.val), ⟨rfl, hXor⟩,
      ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩,
      ⟨Or.inl trivial, trivial, fun _ h => nomatch h⟩⟩,
      fun _ _ => ⟨trivial, hK⟩⟩

/-- **`kConsistentMetaRevisionObstruction` (2-ary `metaStepTask` Parity-Cycle Obstruction):**
For EVERY `k ≥ 1`, on the `(k + 1)`-seat family `cycleSeatTask k` (natively built from 2-ary
`MetaRevision.metaStepTask`):
1. Every proper `k`-seat sub-coalition omitting ANY single seat `skip : Fin (k + 1)` satisfies
   `JointPolicyRevisable` (there is a global shared policy keeping all `k` seats indefinitely
   revisable);
2. Yet the full `(k + 1)`-seat coalition fails even ONE round of `jointPolicyReview` for every
   `K`, and hence fails `JointPolicyRevisable`, reduced directly to
   `HypergraphGluing.kConsistentParityUnsat`. -/
theorem kConsistentMetaRevisionObstruction (k : Nat) (hk : 1 ≤ k) :
    (∀ skip : Fin (k + 1),
      JointPolicyRevisable
        (fun (j : {i : Fin (k + 1) // i ≠ skip}) => cycleSeatTask k j.1) ()) ∧
    (∀ K, ¬ jointPolicyReview (cycleSeatTask k) K ()) ∧
    ¬ JointPolicyRevisable (cycleSeatTask k) () := by
  have hPar := kConsistentParityUnsat k hk
  have hEvalEq : ∀ (j : Nat) (hj : j < k + 1) (π : Nat → Bool),
      evalParityEq (k + 1) (cycleEdgeEq k j) π = xor (π j) (π (cycleNext k j)) := by
    intro j hj π
    -- Verify via the 2-point evaluation of cycleEdgeEq on `k + 1` variables.
    -- Use `hPar` directly via `xorRange` helper below.
    have hNextLt : cycleNext k j < k + 1 := by
      unfold cycleNext
      by_cases hjk : j = k
      · rw [if_pos hjk]; exact Nat.succ_pos k
      · rw [if_neg hjk]
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | inl hlt => exact Nat.succ_lt_succ hlt
        | inr heq => exact False.elim (hjk heq)
    have hNe : j ≠ cycleNext k j := by
      unfold cycleNext
      by_cases hjk : j = k
      · rw [if_pos hjk, hjk]
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hk)
      · rw [if_neg hjk]
        exact Nat.ne_of_lt (Nat.lt_succ_self j)
    have hXorFalseR : ∀ b : Bool, xor b false = b := fun b => by cases b <;> rfl
    have hXorFalseL : ∀ b : Bool, xor false b = b := fun b => by cases b <;> rfl
    have hXorCongr : ∀ (n : Nat) (f g : Nat → Bool), (∀ i, i < n → f i = g i) →
        xorRange n f = xorRange n g := by
      intro n f g hfg
      induction n with
      | zero => rfl
      | succ n ih =>
        unfold xorRange
        rw [ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg n (Nat.lt_succ_self n)]
    have hXorDist : ∀ (n : Nat) (f g : Nat → Bool),
        xorRange n (fun i => xor (f i) (g i)) = xor (xorRange n f) (xorRange n g) := by
      intro n f g
      induction n with
      | zero => rfl
      | succ n ih =>
        unfold xorRange
        dsimp only
        rw [ih]
        cases xorRange n f <;> cases xorRange n g <;> cases f n <;> cases g n <;> rfl
    have hSingle : ∀ (n idx : Nat), idx < n → ∀ b : Bool,
        xorRange n (fun i => if i = idx then b else false) = b := by
      intro n idx hidx b
      induction n with
      | zero => exact False.elim (Nat.not_lt_zero _ hidx)
      | succ n ih =>
        unfold xorRange
        dsimp only
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with
        | inl hlt =>
          rw [if_neg (Nat.ne_of_gt hlt), hXorFalseR]
          exact ih hlt
        | inr heq =>
          subst heq
          rw [if_pos rfl]
          have hZero : ∀ m, (∀ i, i < m → (if i = idx then b else false) = false) →
              xorRange m (fun i => if i = idx then b else false) = false := by
            intro m hm
            induction m with
            | zero => rfl
            | succ m ihm =>
              unfold xorRange
              dsimp only
              rw [ihm (fun i hi => hm i (Nat.lt_succ_of_lt hi)), hm m (Nat.lt_succ_self m)]
              rfl
          rw [hZero idx (fun i hi => if_neg (Nat.ne_of_lt hi)), hXorFalseL]
    unfold evalParityEq cycleEdgeEq
    dsimp only
    have hSplit : ∀ i, ((decide (i = j) || decide (i = cycleNext k j)) && π i) =
        xor (if i = j then π j else false) (if i = cycleNext k j then π (cycleNext k j) else false) := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_neg hNe, decide_eq_true rfl, decide_eq_false hNe]
        cases π i <;> rfl
      · by_cases hin : i = cycleNext k j
        · subst hin
          rw [if_neg hij, if_pos rfl, decide_eq_false hij, decide_eq_true rfl]
          cases π (cycleNext k j) <;> rfl
        · rw [if_neg hij, if_neg hin, decide_eq_false hij, decide_eq_false hin]
          rfl
    refine (hXorCongr (k + 1) _ _ fun i _ => hSplit i).trans ?_
    rw [hXorDist, hSingle (k + 1) j hj (π j), hSingle (k + 1) (cycleNext k j) hNextLt (π (cycleNext k j))]
  have hNoOneRound : ∀ K, ¬ jointPolicyReview (cycleSeatTask k) K () := by
    intro K ⟨π, hAll⟩
    apply hPar.1
    refine ⟨π, fun e he => ?_⟩
    -- Unpack membership in `cycleParityEqs k = cycleEqsFrom k (k + 1)`
    have hMem : ∀ m, e ∈ cycleEqsFrom k m → ∃ j, j < m ∧ e = cycleEdgeEq k j := by
      intro m hm
      induction m with
      | zero => cases hm
      | succ m ih =>
        cases hm with
        | head => exact ⟨m, Nat.lt_succ_self m, rfl⟩
        | tail _ mt =>
          obtain ⟨j, hj, rfl⟩ := ih mt
          exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    obtain ⟨j, hj, rfl⟩ := hMem (k + 1) he
    rw [hEvalEq j hj π]
    exact ((cycleSeatTaskIffXor k ⟨j, hj⟩ K π).mp (hAll ⟨j, hj⟩)).1
  refine ⟨fun skip => ?_, hNoOneRound, fun hGfp => ?_⟩
  · obtain ⟨π, hSat⟩ := hPar.2 skip.val skip.isLt
    refine gfpGreatest
      (F := jointPolicyReview (fun (j : {i : Fin (k + 1) // i ≠ skip}) => cycleSeatTask k j.1))
      (K := fun _ => True) ?_ () trivial
    intro _ _
    refine ⟨π, fun ⟨j, hjNe⟩ => (cycleSeatTaskIffXor k j (fun _ => True) π).mpr ⟨?_, trivial⟩⟩
    have hValNe : j.val ≠ skip.val := fun h => hjNe (Fin.ext h)
    have hE := hSat j.val j.isLt hValNe
    rw [hEvalEq j.val j.isLt π] at hE
    exact hE
  · have hPost : jointPolicyReview (cycleSeatTask k) (JointPolicyRevisable (cycleSeatTask k)) () :=
      gfpPostfixed (jointPolicyReviewMono (cycleSeatTask k) (cycleSeatTaskMono k)) () hGfp
    exact hNoOneRound _ hPost

end CycleParityMeta

/-! ### 3-ary `K₄` Tseitin Hypergraph Meta-Revision Obstruction -/

namespace TseitinTripleMeta

/-- 3-ary multi-party `JointChoice.Task` over observation coordinates `O` and actions `C`:
extends 2-ary `MetaRevision.metaStepTask` to 3-party state triples `(s₁, s₂, s₃)` whose joint
action `(π (obs s₁), π (obs s₂), π (obs s₃))` must satisfy 3-way authorization and `overturns3`. -/
def metaTripleTask {S : Type u} {O : Type v} {C : Type w} [DecidableEq O]
    (obs : S → O) (auth : S → C → Prop) (overturns3 : C → C → C → Prop)
    (triple : S × S × S) (K : Unit → Prop) : Task O C PUnit.{1} where
  uses o := decide (o = obs triple.1) || decide (o = obs triple.2.1) || decide (o = obs triple.2.2)
  accepts π _ :=
    let a₁ := π (obs triple.1)
    let a₂ := π (obs triple.2.1)
    let a₃ := π (obs triple.2.2)
    auth triple.1 a₁ ∧ auth triple.2.1 a₂ ∧ auth triple.2.2 a₃ ∧
    overturns3 a₁ a₂ a₃ ∧ K ()
  respects {π₁ π₂ _} hAg hAcc := by
    have h1 : π₁ (obs triple.1) = π₂ (obs triple.1) := by
      apply hAg (obs triple.1)
      show (decide (obs triple.1 = obs triple.1) || _ || _) = true
      rw [decide_eq_true rfl]; rfl
    have h2 : π₁ (obs triple.2.1) = π₂ (obs triple.2.1) := by
      apply hAg (obs triple.2.1)
      show (decide (obs triple.2.1 = obs triple.1) || decide (obs triple.2.1 = obs triple.2.1) || _) = true
      rw [decide_eq_true rfl]
      cases decide (obs triple.2.1 = obs triple.1) <;> rfl
    have h3 : π₁ (obs triple.2.2) = π₂ (obs triple.2.2) := by
      apply hAg (obs triple.2.2)
      show (decide (obs triple.2.2 = obs triple.1) || decide (obs triple.2.2 = obs triple.2.1) ||
        decide (obs triple.2.2 = obs triple.2.2)) = true
      rw [decide_eq_true rfl]
      cases decide (obs triple.2.2 = obs triple.1) <;>
        cases decide (obs triple.2.2 = obs triple.2.1) <;> rfl
    dsimp only at hAcc ⊢
    rw [← h1, ← h2, ← h3]
    exact hAcc

/-- The three incident edge-observation coordinates of vertex `v : Fin 4` in `K₄`. -/
def tseitinTriple (v : Fin 4) : Nat × Nat × Nat :=
  match v.val with
  | 0 => (0, 1, 2)
  | 1 => (0, 3, 4)
  | 2 => (1, 3, 5)
  | _ => (2, 4, 5)

def tseitinRhs (v : Fin 4) : Bool :=
  match v.val with
  | 0 => true
  | _ => false

/-- 3-ary vertex task for vertex `v : Fin 4`: reads the 3 incident edge observations via `obs := id`
and requires 3-way XOR parity `xor (xor a₁ a₂) a₃ = tseitinRhs v` (no smuggling of `ParitySatisfies`). -/
def tseitinVertexTask (v : Fin 4) (K : Unit → Prop) (_ : Unit) : Task Nat Bool PUnit.{1} :=
  metaTripleTask id (fun _ _ => True)
    (fun a₁ a₂ a₃ => xor (xor a₁ a₂) a₃ = tseitinRhs v)
    (tseitinTriple v) K

private theorem evalTseitinEq (v : Fin 4) (π : Nat → Bool) :
    evalParityEq 6 (tseitinEq v) π =
      xor (xor (π (tseitinTriple v).1) (π (tseitinTriple v).2.1)) (π (tseitinTriple v).2.2) := by
  rcases v with ⟨n, hn⟩
  cases n with
  | zero =>
    change xor (xor (xor (xor (xor (xor false (true && π 0)) (true && π 1)) (true && π 2))
      (false && π 3)) (false && π 4)) (false && π 5) = xor (xor (π 0) (π 1)) (π 2)
    cases π 0 <;> cases π 1 <;> cases π 2 <;> rfl
  | succ n => cases n with
    | zero =>
      change xor (xor (xor (xor (xor (xor false (true && π 0)) (false && π 1)) (false && π 2))
        (true && π 3)) (true && π 4)) (false && π 5) = xor (xor (π 0) (π 3)) (π 4)
      cases π 0 <;> cases π 3 <;> cases π 4 <;> rfl
    | succ n => cases n with
      | zero =>
        change xor (xor (xor (xor (xor (xor false (false && π 0)) (true && π 1)) (false && π 2))
          (true && π 3)) (false && π 4)) (true && π 5) = xor (xor (π 1) (π 3)) (π 5)
        cases π 1 <;> cases π 3 <;> cases π 5 <;> rfl
      | succ n => cases n with
        | zero =>
          change xor (xor (xor (xor (xor (xor false (false && π 0)) (false && π 1)) (true && π 2))
            (false && π 3)) (true && π 4)) (true && π 5) = xor (xor (π 2) (π 4)) (π 5)
          cases π 2 <;> cases π 4 <;> cases π 5 <;> rfl
        | succ n => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 n) hn)

private theorem tseitinRhsEq (v : Fin 4) : (tseitinEq v).rhs = tseitinRhs v := by
  rcases v with ⟨n, hn⟩
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 n) hn)

/-- **`tseitinMetaRevisionObstruction` (3-ary `K₄` Tseitin Hypergraph Obstruction):**
On the 4-vertex 3-ary hypergraph `tseitinVertexTask`:
1. Every 3-vertex sub-committee omitting ANY single vertex `skip : Fin 4` satisfies
   `JointPolicyRevisable`;
2. Yet all 4 vertices together fail even ONE round of `jointPolicyReview` for every `K`, and hence
   fail `JointPolicyRevisable`, reduced directly to `HypergraphGluing.k4TseitinThreeConsistentUnsat`. -/
theorem tseitinMetaRevisionObstruction :
    (∀ skip : Fin 4,
      JointPolicyRevisable (fun (v : {w : Fin 4 // w ≠ skip}) => tseitinVertexTask v.1) ()) ∧
    (∀ K, ¬ jointPolicyReview tseitinVertexTask K ()) ∧
    ¬ JointPolicyRevisable tseitinVertexTask () := by
  have hTs := k4TseitinThreeConsistentUnsat
  have hNoOne : ∀ K, ¬ jointPolicyReview tseitinVertexTask K () := by
    intro K ⟨π, hAll⟩
    apply hTs.2.1
    refine ⟨π, fun e he => ?_⟩
    cases he with
    | head =>
      rw [evalTseitinEq ⟨0, by decide⟩ π, tseitinRhsEq ⟨0, by decide⟩]
      exact (hAll ⟨0, by decide⟩).2.2.2.1
    | tail _ h1 => cases h1 with
      | head =>
        rw [evalTseitinEq ⟨1, by decide⟩ π, tseitinRhsEq ⟨1, by decide⟩]
        exact (hAll ⟨1, by decide⟩).2.2.2.1
      | tail _ h2 => cases h2 with
        | head =>
          rw [evalTseitinEq ⟨2, by decide⟩ π, tseitinRhsEq ⟨2, by decide⟩]
          exact (hAll ⟨2, by decide⟩).2.2.2.1
        | tail _ h3 => cases h3 with
          | head =>
            rw [evalTseitinEq ⟨3, by decide⟩ π, tseitinRhsEq ⟨3, by decide⟩]
            exact (hAll ⟨3, by decide⟩).2.2.2.1
          | tail _ h4 => cases h4
  refine ⟨fun skip => ?_, hNoOne, fun hGfp => ?_⟩
  · obtain ⟨π, hSat⟩ := hTs.2.2 skip
    refine gfpGreatest
      (F := jointPolicyReview (fun (v : {w : Fin 4 // w ≠ skip}) => tseitinVertexTask v.1))
      (K := fun _ => True) ?_ () trivial
    intro _ _
    refine ⟨π, fun ⟨v, hv⟩ => ⟨trivial, trivial, trivial, ?_, trivial⟩⟩
    have hE := hSat v hv
    rw [evalTseitinEq v π, tseitinRhsEq v] at hE
    exact hE
  · have hMono : MonotoneOp (jointPolicyReview tseitinVertexTask) :=
      jointPolicyReviewMono tseitinVertexTask fun v K₁ K₂ hSub _ π ⟨a1, a2, a3, hXor, hK⟩ =>
        ⟨a1, a2, a3, hXor, hSub () hK⟩
    exact hNoOne _ (gfpPostfixed hMono () hGfp)

end TseitinTripleMeta

end HypergraphGluingBridge

/-! ## 4. Bridge 4: Open-Ontology Menu Blindness & Irreducible External Dissent Port -/

section ExternalDissentPortBridge

/-- Port-coupled observation: combines the fixed finite internal feature signature `featureSig feats`
with the external dissent port signal `dissentPort s`, exposed iff `portOpenBool s pt = true`. -/
def portCoupledObs {S : Type u} {QExt : Type v} {Port : Type w}
    (feats : List (S → Bool)) (portOpenBool : S → Port → Bool) (pt : Port)
    (dissentPort : S → QExt) (s : S) : List Bool × Option QExt :=
  (featureSig feats s, if portOpenBool s pt then some (dissentPort s) else none)

/-- **`internalMenuBlindnessRequiresOpenExternalPort` (Open Ontology + External Port → `MetaRevision`):**
Let `M` be a `MetaSystem` whose observation is `portCoupledObs feats portOpenBool pt dissentPort`,
where `(s₁, s₂)` agree on every feature in the fixed internal menu `feats`, split a novel
distinction (`Novel s₁ ∧ ¬ Novel s₂`), have zero allowance for challenge `d`, and admit NO uniform
enactment `(a, a)` satisfying `overturns d (s₁, s₂) t ∧ K t`.
Then:
1. **Internal menu blindness** (`OpenOntologyBoundary.fixedFiniteMenuBlindToUnindexed`):
   `featureSig feats` splits `Novel`, admits no exact decoder, and fools every sound alarm;
2. **Closed external port fails**: if `portOpenBool s₁ pt = false ∧ portOpenBool s₂ pt = false`,
   then `M.obs s₁ = M.obs s₂` and `¬ metaReview M K (s₁, s₂)` (even if `dissentPort s₁ ≠ dissentPort s₂`!);
3. **Open but non-separating port ALSO fails**: if `portOpenBool s₁ pt = true ∧ portOpenBool s₂ pt = true`
   and `dissentPort s₁ = dissentPort s₂`, then STILL `M.obs s₁ = M.obs s₂` and `¬ metaReview M K (s₁, s₂)`;
4. **Necessity of an open AND separating external port**: if `M.needsPort d = some pt`,
   `∀ s, M.portOpen s pt ↔ portOpenBool s pt = true`, and `metaReview M K (s₁, s₂)` holds, then
   NECESSARILY `portOpenBool s₁ pt = true ∧ portOpenBool s₂ pt = true ∧ dissentPort s₁ ≠ dissentPort s₂`. -/
theorem internalMenuBlindnessRequiresOpenExternalPort
    {S : Type u} {A : Type v} {QExt : Type w} {C : Type v}
    {Ag : Type y} {Port : Type z} {St : Type u} {Core : Type v}
    [DecidableEq QExt]
    (feats : List (S → Bool)) (portOpenBool : S → Port → Bool) (pt : Port)
    (dissentPort : S → QExt)
    (M : MetaSystem S A (List Bool × Option QExt) C Ag Port St Core)
    (hObsEq : M.obs = portCoupledObs feats portOpenBool pt dissentPort)
    (Novel : S → Prop) {s₁ s₂ : S} {d : Core} {K : S × S → Prop}
    (hAgreeMenu : ∀ f, f ∈ feats → f s₁ = f s₂)
    (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    (hZero : M.allowance (s₁, s₂) d = 0)
    (hNoUniform : ¬ ∃ a : C, Enabled (M.gatedAct d) (s₁, s₂) (a, a) ∧
      ∀ t, (M.gatedAct d).step (s₁, s₂) (a, a) t → M.overturns d (s₁, s₂) t ∧ K t) :
    (FiberSplit (featureSig feats) Novel ∧
      ¬ ∃ dec : List Bool → Prop, ∀ s, Novel s ↔ dec (featureSig feats s)) ∧
    (portOpenBool s₁ pt = false → portOpenBool s₂ pt = false → ¬ metaReview M K (s₁, s₂)) ∧
    (portOpenBool s₁ pt = true → portOpenBool s₂ pt = true → dissentPort s₁ = dissentPort s₂ →
      ¬ metaReview M K (s₁, s₂)) ∧
    (M.needsPort d = some pt → (∀ s, M.portOpen s pt ↔ portOpenBool s pt = true) →
      metaReview M K (s₁, s₂) →
      portOpenBool s₁ pt = true ∧ portOpenBool s₂ pt = true ∧ dissentPort s₁ ≠ dissentPort s₂) := by
  have hMenu := fixedFiniteMenuBlindToUnindexed feats Novel hAgreeMenu hN₁ hN₂
  have hSigEq : featureSig feats s₁ = featureSig feats s₂ :=
    (featureSigEqIffAgree feats s₁ s₂).mpr hAgreeMenu
  have hRefuteOfObsEq : M.obs s₁ = M.obs s₂ → ¬ metaReview M K (s₁, s₂) := by
    intro hSame hRev
    have hd := hRev d
    dsimp [MetaSystem.toRevisionRule, observed] at hd
    rw [hZero] at hd
    obtain ⟨f, hEn, hAll⟩ := hd
    have hEn' : Enabled (M.gatedAct d) (s₁, s₂) (f (M.obs s₂), f (M.obs s₂)) := by
      change Enabled (M.gatedAct d) (s₁, s₂) (f (M.obs s₁), f (M.obs s₂)) at hEn
      rw [hSame] at hEn
      exact hEn
    have hAll' : ∀ t, (M.gatedAct d).step (s₁, s₂) (f (M.obs s₂), f (M.obs s₂)) t →
        M.overturns d (s₁, s₂) t ∧ K t := by
      intro t ht
      apply hAll t
      change (M.gatedAct d).step (s₁, s₂) (f (M.obs s₁), f (M.obs s₂)) t
      rw [hSame]
      exact ht
    exact hNoUniform ⟨f (M.obs s₂), hEn', hAll'⟩
  refine ⟨⟨hMenu.1, hMenu.2.1⟩, ?_, ?_, ?_⟩
  · intro hC1 hC2
    apply hRefuteOfObsEq
    rw [hObsEq]
    unfold portCoupledObs
    rw [hSigEq, hC1, hC2]
    rfl
  · intro hO1 hO2 hD Eq
    apply hRefuteOfObsEq
    · rw [hObsEq]
      unfold portCoupledObs
      rw [hSigEq, hO1, hO2, hD]
    · exact Eq
  · intro hNeeds hPortIff hRev
    have hO1 : portOpenBool s₁ pt = true := by
      cases h1 : portOpenBool s₁ pt with
      | true => rfl
      | false =>
        have hNotOpen : ¬ M.portOpen s₁ pt := fun ho => Bool.noConfusion (h1.symm.trans ((hPortIff s₁).mp ho))
        exact False.elim (closedPortRefutesMetaReview M hZero hNeeds (Or.inl hNotOpen) hRev)
    have hO2 : portOpenBool s₂ pt = true := by
      cases h2 : portOpenBool s₂ pt with
      | true => rfl
      | false =>
        have hNotOpen : ¬ M.portOpen s₂ pt := fun ho => Bool.noConfusion (h2.symm.trans ((hPortIff s₂).mp ho))
        exact False.elim (closedPortRefutesMetaReview M hZero hNeeds (Or.inr hNotOpen) hRev)
    refine ⟨hO1, hO2, fun hDEq => ?_⟩
    apply hRefuteOfObsEq _ hRev
    rw [hObsEq]
    unfold portCoupledObs
    rw [hSigEq, hO1, hO2, hDEq]

namespace ExternalPortWitness

/-- State `(visibleFlag, hiddenDefect, portIsOpen)`: internal menu reads only `visibleFlag`. -/
abbrev EPState := Bool × Bool × Bool

def epFeats : List (EPState → Bool) := [fun s => s.1]

def epSys (dissentPort : EPState → Bool) :
    MetaSystem EPState Unit (List Bool × Option Bool) Bool Unit Unit Unit Unit where
  probeStep s _ := s
  obs := portCoupledObs epFeats (fun s _ => s.2.2) () dissentPort
  elig _ _ := True
  veto _ _ := True
  std _ := ()
  portOpen s _ := s.2.2 = true
  mover _ := ()
  usesPort _ := some ()
  coreWitness := ()
  challenger _ _ := True
  needsPort _ := some ()
  baseAct _ := ⟨fun p ab t => t = p ∧ ab.1 = p.1.2.1 ∧ ab.2 = p.2.2.1⟩
  allowance _ _ := 0
  overturns _ _ _ := True

/-- **`openPortRestoresMetaRevisableWitness` (Three-Way Sharp Witness):**
On `(s₁, s₂)` agreeing on the entire internal menu `epFeats` (`visibleFlag = false`) while
splitting on `hiddenDefect` (`false` vs `true`):
1. With the external port **closed**, `¬ MetaRevisable` even under a separating `dissentPort`;
2. With the external port **open** but **non-separating** (`fun _ => false`), STILL `¬ MetaRevisable`;
3. With the external port **open** and **separating** (`fun s => s.2.1`), `MetaRevisable` HOLDS! -/
theorem openPortRestoresMetaRevisableWitness :
    let sClosed₁ : EPState := (false, false, false)
    let sClosed₂ : EPState := (false, true, false)
    let sOpen₁ : EPState := (false, false, true)
    let sOpen₂ : EPState := (false, true, true)
    ¬ MetaRevisable (epSys (fun s => s.2.1)) (sClosed₁, sClosed₂) ∧
    ¬ MetaRevisable (epSys (fun _ => false)) (sOpen₁, sOpen₂) ∧
    MetaRevisable (epSys (fun s => s.2.1)) (sOpen₁, sOpen₂) := by
  intro sClosed₁ sClosed₂ sOpen₁ sOpen₂
  have hNoUnif : ∀ (dp : EPState → Bool) (p₁ p₂ : EPState),
      p₁.2.1 = false → p₂.2.1 = true →
      ¬ ∃ a : Bool, Enabled ((epSys dp).gatedAct ()) (p₁, p₂) (a, a) ∧
        ∀ t, ((epSys dp).gatedAct ()).step (p₁, p₂) (a, a) t →
          (epSys dp).overturns () (p₁, p₂) t ∧ MetaRevisable (epSys dp) t := by
    intro dp p₁ p₂ h1 h2 ⟨a, ⟨_, ⟨_, ha1, ha2⟩, _, _⟩, _⟩
    exact Bool.noConfusion ((ha1.trans h1).symm.trans (ha2.trans h2))
  refine ⟨?_, ?_, ?_⟩
  · intro hRev
    exact (internalMenuBlindnessRequiresOpenExternalPort epFeats (fun s _ => s.2.2) ()
      (fun s => s.2.1) (epSys (fun s => s.2.1)) rfl (fun s => s.2.1 = false)
      (fun f hf => by cases hf with | head => rfl | tail _ h => cases h)
      rfl Bool.noConfusion rfl (hNoUnif _ _ _ rfl rfl)).2.1 rfl rfl
      ((metaRevisableIff _ _).mp hRev)
  · intro hRev
    exact (internalMenuBlindnessRequiresOpenExternalPort epFeats (fun s _ => s.2.2) ()
      (fun _ => false) (epSys (fun _ => false)) rfl (fun s => s.2.1 = false)
      (fun f hf => by cases hf with | head => rfl | tail _ h => cases h)
      rfl Bool.noConfusion rfl (hNoUnif _ _ _ rfl rfl)).2.2.1 rfl rfl rfl
      ((metaRevisableIff _ _).mp hRev)
  · refine gfpGreatest (F := metaReview (epSys (fun s => s.2.1)))
      (K := fun p => p = (sOpen₁, sOpen₂)) ?_ (sOpen₁, sOpen₂) rfl
    rintro p rfl _
    dsimp [MetaSystem.toRevisionRule, observed]
    let f : List Bool × Option Bool → Bool := fun o =>
      match o.2 with
      | some b => b
      | none => false
    refine ⟨f, ⟨(sOpen₁, sOpen₂), ⟨rfl, rfl, rfl⟩,
      ⟨Or.inl trivial, trivial, fun _ _ => ⟨rfl, rfl⟩⟩,
      ⟨Or.inl trivial, trivial, fun _ _ => ⟨rfl, rfl⟩⟩⟩, ?_⟩
    rintro t ⟨⟨rfl, _, _⟩, _, _⟩
    exact ⟨trivial, rfl⟩

end ExternalPortWitness

end ExternalDissentPortBridge

end Dao.Alignment.Theory.HandoffMetaBridge
