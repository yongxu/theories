import Becoming.DynamicSiteCapDiscovery
import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.Kernel.FiniteCounting

/-!
# Endogenous Unbounded-Catalog `Site`/`cap` Discovery (`Becoming.OpenSiteCapDiscovery`)

Stratum 1 `0`-axiom `Init`-only module extending `Becoming.DynamicSiteCapDiscovery` to an
unindexed growing-catalog regime with **no** prestated global finite `Site` type or global
`Handle` catalog:

1. **Part 1 — Unindexed Growing-Catalog Protocol (`OpenCatalogStage`, `CatalogRefinement`,
   `CatalogHandoff`, `OpenCatalogChain`, `chainProcess`):**
   Each stage `k : Nat` carries its own local `Handle`, `Site`, `State`, `Act`, `Obs` types
   (`Type u`), local process/guard/reserve/floor, local handle catalog, retained anchors,
   discovered distinct sites, and shared-cap constraints. `CatalogRefinement` provides the
   anchor pullback (`projState`, `anchor_guard`, `anchor_floor`, `anchor_reserve`), embeds prior
   sites injectively on `S₀.sites`, preserves prior shared-cap constraints, and records newly
   arrived handles and stage shared-cap entries. `CatalogHandoff` tracks `probeDraw + switchDraw`
   headroom and local invariant certificates. `OpenCatalogChain` composes arbitrary chains of
   stage refinements and handoffs into `chainProcess`.

2. **Part 2 — Endogenous History-Driven Discovery & Unbounded Viable Tower:**
   - `history_probe_discovers_stage_refinement`: Chronologically ordered (`t_probe ≤ t_reprobe ≤
     t_commit`) discovery/verification step: `DynamicSiteCapDiscovery.probeSameSite` selects fresh
     handle representatives (`discoveredNovelReps`) and determines the distinct-site count up to
     physical renaming (while `discoveredStage.sites` maps those discovered representatives into
     `S₁.Site` via `inp.routeSeq₁ inp.t_probe`), `jointLoadProbe` verifies joint-load admissibility
     of `assign` at `t_reprobe`, `confirmLeaseReprobe` verifies alias consistency of `assign` +
     retained anchors, and caller-supplied `DiscoveredCapSpec`, `LeaseWindow`, headroom bounds, and
     `Viability.Certificate` are transported into an anchored `CatalogRefinement` and
     `CatalogHandoff` (preserving `BatchFitsSites`, `DiscoveredCapSafe`, and `MultiResourceAdmits`
     at `t_commit`, and expanding `sites.length` whenever a newly arrived handle separates from all
     prior anchors).
   - `endogenous_open_catalog_viable_chain`: Every `OpenCatalogChain` lies in
     `Viability.Kernel (chainProcess C) (chainFullGuard C)`, keeping every stage's guard, floor,
     and composed anchor pullbacks back to every earlier stage forever.
   - `open_catalog_escapes_every_fixed_finite_bound` & `towerBank_sharedCap_strictly_tighter`:
     Constructs a concrete `0`-axiom growing-tower witness (`growingCatalogChain`) with
     non-redundant binding shared-cap bottlenecks (`cap = 1` across coupled site pairs), proving
     eternal viability across `chainProcess` (replenishing headroom via `4 → 4 → 5 → 6` intra-stage
     renewal) and proving that for every fixed finite bound `N : Nat`, a reachable viable stage
     strictly exceeds `N` distinct sites and `N` shared-cap constraints (and cannot injectively
     embed into any `N`-element global catalog, via `Kernel.FiniteCounting.no_injective_into_shorter_list`).

3. **Part 3 — Obstruction Walls (Modal/Overdraft, Lawvere Diagonal, and Multi-Resource Indistinguishability):**
   - `unprobeable_or_immediate_overdraft_wall`: Arm 1 (`Kernel.Modal.agree_refutes_closed_cert`)
     rules out any `probeObs`-closed certificate/policy that is *both sound and complete* whenever
     an unprobeable arriving coupling splits viability across identical probe observations (a
     conservative policy may still preserve soundness by declining ambiguous inputs). Arm 2 rules
     out an *immediate* `CatalogHandoff` at `(st₀, probeDraw, switchDraw)` when `reserve < floor +
     probeDraw + switchDraw` (waiting and replenishing reserve before handoff can still succeed).
   - `diagonal_coupling_escapes_fixed_probe_catalog`: Abstract Lawvere diagonal wall via
     `Kernel.Diagonal.gap_unsaid` (together with `unfolding_diagonal_couplings_escape_finite_catalog`
     via `Kernel.Diagonal.unfolding_unfolds` and `Kernel.FiniteCounting.indexed_stock_unheld`).
   - `finite_probe_catalog_escaped_by_shared_cap`: Separate physical multi-resource bank
     indistinguishability obstruction showing `escapingSharedBank M` matches `unsharedNatBank` on
     every `jointLoadProbe` of length `≤ M` while rejecting the `(M + 1)`-site batch that
     `unsharedNatBank` admits.

Compiles from Lean's prelude alone (`leanprover/lean4:v4.30.0-rc2`, `0` axioms, `0` warnings,
`0` disallowed tokens, `0` `MARKET_WORDS` in declaration names).
-/

namespace Becoming

namespace OpenSiteCapDiscovery

open Generative
open DynamicSiteCapDiscovery

universe u v

/-! ## Part 0: List & Distinct Helpers (`0`-axiom `Init`-only) -/

theorem list_map_id {α : Type u} : ∀ (xs : List α), xs.map id = xs
  | [] => rfl
  | x :: rest => congrArg (x :: ·) (list_map_id rest)

theorem list_map_comp {α : Type u} {β : Type u} {γ : Type u} (f : α → β) (g : β → γ) :
    ∀ (xs : List α), (xs.map f).map g = xs.map (fun x => g (f x))
  | [] => rfl
  | x :: rest => congrArg (g (f x) :: ·) (list_map_comp f g rest)

theorem list_map_ext {α : Type u} {β : Type v} {f g : α → β} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → f x = g x) → xs.map f = xs.map g
  | [], _ => rfl
  | x :: rest, hExt => by
    have hHead : f x = g x := hExt x (.head rest)
    have hTail : rest.map f = rest.map g := list_map_ext (fun y hy => hExt y (.tail x hy))
    show f x :: rest.map f = g x :: rest.map g
    rw [hHead, hTail]

theorem distinct_map_of_inj {α : Type u} {β : Type v} (f : α → β) :
    ∀ {xs : List α}, Distinct xs →
      (∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) →
      Distinct (xs.map f)
  | [], _, _ => trivial
  | x :: rest, ⟨hxNotMem, hxRest⟩, hInj => by
    refine ⟨?_, distinct_map_of_inj f hxRest (fun a b ma mb => hInj a b (.tail x ma) (.tail x mb))⟩
    intro hMemMap
    obtain ⟨y, hyMem, hyEq⟩ := ListTests.mem_map_iff.mp hMemMap
    have hxy : x = y := hInj x y (.head rest) (.tail x hyMem) hyEq.symm
    exact hxNotMem (hxy ▸ hyMem)

theorem list_length_append {α : Type u} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: rest, ys => by
    show (rest ++ ys).length + 1 = (rest.length + 1) + ys.length
    rw [list_length_append rest ys, Nat.add_right_comm rest.length 1 ys.length]

theorem list_length_map {α : Type u} {β : Type v} (f : α → β) :
    ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (list_length_map f rest)

theorem exists_eq_add_of_lt_nat : ∀ {m n : Nat}, m < n → ∃ k : Nat, n = m + k + 1
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | m, n + 1, h =>
    match Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ h) with
    | .inl hLt =>
      let ⟨k, hk⟩ := exists_eq_add_of_lt_nat hLt
      ⟨k + 1, by rw [hk]; exact (Nat.add_assoc m k 1 ▸ Nat.add_right_comm (m + k) 1 1).symm⟩
    | .inr hEq => ⟨0, by rw [hEq]⟩

theorem foldr_natMax_length_le {α : Type u} : ∀ (xs : List (List α)) (M : Nat),
    (∀ l, l ∈ xs → l.length ≤ M) →
    xs.foldr (fun l acc => CoreHelpers.natMax l.length acc) 0 ≤ M
  | [], _, _ => Nat.zero_le _
  | l :: rest, M, hAll =>
    CoreHelpers.natMax_le (hAll l (.head rest))
      (foldr_natMax_length_le rest M (fun l' ml' => hAll l' (.tail l ml')))

theorem le_foldr_natMax_length {α : Type u} : ∀ (xs : List (List α)) (l : List α),
    l ∈ xs → l.length ≤ xs.foldr (fun x acc => CoreHelpers.natMax x.length acc) 0
  | [], _, hMem => absurd hMem ListTests.not_mem_nil
  | _ :: _, _, .head _ => CoreHelpers.le_natMax_left _ _
  | x :: rest, l, .tail _ hMem =>
    Nat.le_trans (le_foldr_natMax_length rest l hMem) (CoreHelpers.le_natMax_right x.length _)

/-! ## Part 1: Unindexed Growing-Catalog Protocol -/

/-- A single open-catalog stage with purely local `Handle`, `Site`, `State`, `Act`, `Obs` types,
local dynamics/guard/reserve/floor, local handle catalog, retained anchors, discovered distinct
sites, and shared-cap constraints. No global finite `Site` or `Handle` type is assumed. -/
structure OpenCatalogStage : Type (u + 1) where
  Handle : Type u
  Site : Type u
  State : Type u
  Act : Type u
  Obs : Type u
  proc : Process State Act
  guard : State → Prop
  obs : State → Obs
  reserve : State → Site → Nat
  floor : Site → Nat
  guard_floor : ∀ st s, guard st → floor s ≤ reserve st s
  handles : List Handle
  anchors : List Handle
  sites : List Site
  sites_distinct : Distinct sites
  sharedCaps : List (List Site × Nat)
  anchors_in_handles : ∀ a, a ∈ anchors → a ∈ handles

/-- Anchored stage refinement from `S₀` to `S₁`: pulls refined states back via `projState`
(`anchor_guard`, `anchor_floor`, `anchor_reserve`), embeds prior sites injectively on `S₀.sites`,
preserves prior handles, anchors, and shared-cap constraints, and records newly arrived handles
(`arrivedHandles`) alongside stage shared-cap entries (`arrivedSharedCaps`). -/
structure CatalogRefinement (S₀ S₁ : OpenCatalogStage.{u}) : Type u where
  projState : S₁.State → S₀.State
  embedSite : S₀.Site → S₁.Site
  embedHandle : S₀.Handle → S₁.Handle
  arrivedHandles : List S₁.Handle
  arrivedSharedCaps : List (List S₁.Site × Nat)
  anchor_guard : ∀ st₁, S₁.guard st₁ → S₀.guard (projState st₁)
  anchor_floor : ∀ s₀, S₀.floor s₀ ≤ S₁.floor (embedSite s₀)
  anchor_reserve : ∀ st₁ s₀, S₁.reserve st₁ (embedSite s₀) ≤ S₀.reserve (projState st₁) s₀
  embedSite_mem : ∀ s₀, s₀ ∈ S₀.sites → embedSite s₀ ∈ S₁.sites
  embedSite_inj : ∀ s₀ s₀', s₀ ∈ S₀.sites → s₀' ∈ S₀.sites →
    embedSite s₀ = embedSite s₀' → s₀ = s₀'
  anchors_retained : ∀ a₀, a₀ ∈ S₀.anchors → embedHandle a₀ ∈ S₁.anchors
  handles_cover : ∀ h₀, h₀ ∈ S₀.handles → embedHandle h₀ ∈ S₁.handles
  sharedCaps_preserve : ∀ sc, sc ∈ S₀.sharedCaps →
    (sc.1.map embedSite, sc.2) ∈ S₁.sharedCaps
  arrived_in_handles : ∀ h₁, h₁ ∈ arrivedHandles → h₁ ∈ S₁.handles
  arrivedCaps_in_stage : ∀ sc, sc ∈ arrivedSharedCaps → sc ∈ S₁.sharedCaps

/-- Identity refinement on any stage `S`. -/
def CatalogRefinement.refl (S : OpenCatalogStage.{u}) : CatalogRefinement S S where
  projState st := st
  embedSite s := s
  embedHandle h := h
  arrivedHandles := []
  arrivedSharedCaps := []
  anchor_guard _ hg := hg
  anchor_floor _ := Nat.le_refl _
  anchor_reserve _ _ := Nat.le_refl _
  embedSite_mem _ hs := hs
  embedSite_inj _ _ _ _ hEq := hEq
  anchors_retained _ ha := ha
  handles_cover _ hh := hh
  sharedCaps_preserve sc hsc := by
    have hId : (sc.1.map id, sc.2) = sc := congrArg (fun l => (l, sc.2)) (list_map_id sc.1)
    change (sc.1.map id, sc.2) ∈ S.sharedCaps
    rw [hId]
    exact hsc
  arrived_in_handles _ hMem := absurd hMem ListTests.not_mem_nil
  arrivedCaps_in_stage _ hMem := absurd hMem ListTests.not_mem_nil

/-- Sequential composition of stage refinements `S₀ → S₁ → S₂`, propagating `anchor_guard`,
`anchor_floor`, `anchor_reserve`, injective site embeddings, and shared-cap preservation. -/
def CatalogRefinement.comp {S₀ S₁ S₂ : OpenCatalogStage.{u}}
    (r₀₁ : CatalogRefinement S₀ S₁) (r₁₂ : CatalogRefinement S₁ S₂) :
    CatalogRefinement S₀ S₂ where
  projState st₂ := r₀₁.projState (r₁₂.projState st₂)
  embedSite s₀ := r₁₂.embedSite (r₀₁.embedSite s₀)
  embedHandle h₀ := r₁₂.embedHandle (r₀₁.embedHandle h₀)
  arrivedHandles := r₀₁.arrivedHandles.map r₁₂.embedHandle ++ r₁₂.arrivedHandles
  arrivedSharedCaps :=
    r₀₁.arrivedSharedCaps.map (fun sc => (sc.1.map r₁₂.embedSite, sc.2)) ++ r₁₂.arrivedSharedCaps
  anchor_guard st₂ hg := r₀₁.anchor_guard _ (r₁₂.anchor_guard st₂ hg)
  anchor_floor s₀ := Nat.le_trans (r₀₁.anchor_floor s₀) (r₁₂.anchor_floor (r₀₁.embedSite s₀))
  anchor_reserve st₂ s₀ :=
    Nat.le_trans (r₁₂.anchor_reserve st₂ (r₀₁.embedSite s₀))
      (r₀₁.anchor_reserve (r₁₂.projState st₂) s₀)
  embedSite_mem s₀ hs₀ := r₁₂.embedSite_mem _ (r₀₁.embedSite_mem s₀ hs₀)
  embedSite_inj s₀ s₀' hs₀ hs₀' hEq :=
    r₀₁.embedSite_inj s₀ s₀' hs₀ hs₀'
      (r₁₂.embedSite_inj _ _ (r₀₁.embedSite_mem s₀ hs₀) (r₀₁.embedSite_mem s₀' hs₀') hEq)
  anchors_retained a₀ ha₀ := r₁₂.anchors_retained _ (r₀₁.anchors_retained a₀ ha₀)
  handles_cover h₀ hh₀ := r₁₂.handles_cover _ (r₀₁.handles_cover h₀ hh₀)
  sharedCaps_preserve sc hsc := by
    have h1 := r₁₂.sharedCaps_preserve _ (r₀₁.sharedCaps_preserve sc hsc)
    have hMap : (sc.1.map r₀₁.embedSite).map r₁₂.embedSite =
        sc.1.map (fun s₀ => r₁₂.embedSite (r₀₁.embedSite s₀)) :=
      list_map_comp r₀₁.embedSite r₁₂.embedSite sc.1
    rw [hMap] at h1
    exact h1
  arrived_in_handles h₂ hMem := by
    cases ListTests.mem_append_iff.mp hMem with
    | inl hFrom01 =>
      obtain ⟨h₁, mh₁, hEq⟩ := ListTests.mem_map_iff.mp hFrom01
      exact hEq ▸ r₁₂.handles_cover h₁ (r₀₁.arrived_in_handles h₁ mh₁)
    | inr hFrom12 => exact r₁₂.arrived_in_handles h₂ hFrom12
  arrivedCaps_in_stage sc hMem := by
    cases ListTests.mem_append_iff.mp hMem with
    | inl hFrom01 =>
      obtain ⟨sc₁, msc₁, hEq⟩ := ListTests.mem_map_iff.mp hFrom01
      exact hEq ▸ r₁₂.sharedCaps_preserve sc₁ (r₀₁.arrivedCaps_in_stage sc₁ msc₁)
    | inr hFrom12 => exact r₁₂.arrivedCaps_in_stage sc hFrom12

/-- Stage refinement never shrinks the number of discovered distinct sites. -/
theorem CatalogRefinement.sites_length_le {S₀ S₁ : OpenCatalogStage.{u}}
    (r : CatalogRefinement S₀ S₁) : S₀.sites.length ≤ S₁.sites.length :=
  length_le_of_matched (S := fun s₀ s₁ => r.embedSite s₀ = s₁) S₀.sites_distinct
    (fun s₀ hs₀ => ⟨r.embedSite s₀, r.embedSite_mem s₀ hs₀, rfl⟩)
    (fun _ _ _ hs₀ hs₀' h1 h2 => r.embedSite_inj _ _ hs₀ hs₀' (h1.trans h2.symm))

/-- A newly discovered site outside `r.embedSite`'s image strictly increases `sites.length`. -/
theorem CatalogRefinement.sites_length_lt_of_fresh {S₀ S₁ : OpenCatalogStage.{u}}
    (r : CatalogRefinement S₀ S₁) (s_new : S₁.Site) (hMem : s_new ∈ S₁.sites)
    (hFresh : ∀ s₀, s₀ ∈ S₀.sites → r.embedSite s₀ ≠ s_new) :
    S₀.sites.length < S₁.sites.length := by
  obtain ⟨p, q, hSplit⟩ := List.append_of_mem hMem
  have hLe : S₀.sites.length ≤ (p ++ q).length :=
    length_le_of_matched (S := fun s₀ s₁ => r.embedSite s₀ = s₁) S₀.sites_distinct
      (fun s₀ hs₀ =>
        have hNe : r.embedSite s₀ ≠ s_new := hFresh s₀ hs₀
        ⟨r.embedSite s₀, mem_remove hNe (hSplit ▸ r.embedSite_mem s₀ hs₀), rfl⟩)
      (fun _ _ _ hs₀ hs₀' h1 h2 => r.embedSite_inj _ _ hs₀ hs₀' (h1.trans h2.symm))
  have hLen : S₁.sites.length = (p ++ q).length + 1 :=
    (congrArg List.length hSplit).trans ((ListTests.length_append p (s_new :: q)).trans
      (Nat.add_succ p.length q.length ▸ congrArg (· + 1) (ListTests.length_append p q).symm))
  rw [hLen]
  exact Nat.lt_succ_of_le hLe

/-- Admissible stage handoff from `S₀` to `S₁`: pairs a `CatalogRefinement` with pre/post
states, probe and switchover reserve draws bounded by remaining headroom, and an invariant
certificate `cert₁` for `S₁`. -/
structure CatalogHandoff (S₀ S₁ : OpenCatalogStage.{u}) : Type u where
  ref : CatalogRefinement S₀ S₁
  preState : S₀.State
  postState : S₁.State
  probeDraw : S₀.Site → Nat
  switchDraw : S₀.Site → Nat
  pre_guard : S₀.guard preState
  headroom_covered : ∀ s₀, S₀.floor s₀ + (probeDraw s₀ + switchDraw s₀) ≤ S₀.reserve preState s₀
  post_reserve_bound : ∀ s₀,
    S₁.reserve postState (ref.embedSite s₀) ≤ S₀.reserve preState s₀ - (probeDraw s₀ + switchDraw s₀)
  K₁ : S₁.State → Prop
  cert₁ : Viability.Certificate S₁.proc S₁.guard K₁
  post_in_K₁ : K₁ postState

/-- Every admissible handoff places `postState` in `Viability.Kernel S₁.proc S₁.guard` and
pulls every reachable `S₁`-state back to `S₀.guard` and `S₀.floor`. -/
theorem CatalogHandoff.post_viable_and_anchored {S₀ S₁ : OpenCatalogStage.{u}}
    (h : CatalogHandoff S₀ S₁) :
    Viability.Kernel S₁.proc S₁.guard h.postState ∧
    (∀ st₁, Reach S₁.proc h.postState st₁ →
      S₀.guard (h.ref.projState st₁) ∧
      ∀ s₀, S₀.floor s₀ ≤ S₁.reserve st₁ (h.ref.embedSite s₀)) := by
  have hKern : Viability.Kernel S₁.proc S₁.guard h.postState := h.cert₁.kernel h.post_in_K₁
  refine ⟨hKern, fun st₁ hReach => ?_⟩
  have hG₁ : S₁.guard st₁ := hKern st₁ hReach
  refine ⟨h.ref.anchor_guard st₁ hG₁, fun s₀ => ?_⟩
  exact Nat.le_trans (h.ref.anchor_floor s₀) (S₁.guard_floor st₁ (h.ref.embedSite s₀) hG₁)

/-- An open-ended chain of stages `k : Nat`, with an initial viable stage `0` and an
admissible `CatalogHandoff` into each successor stage `k + 1` reachable within stage `k`. -/
structure OpenCatalogChain : Type (u + 1) where
  stage : Nat → OpenCatalogStage.{u}
  init0 : (stage 0).State
  K₀ : (stage 0).State → Prop
  cert₀ : Viability.Certificate (stage 0).proc (stage 0).guard K₀
  init0_in_K₀ : K₀ init0
  handoff : ∀ k : Nat, CatalogHandoff (stage k) (stage (k + 1))
  handoff_reach : ∀ k : Nat,
    Reach (stage k).proc
      (match k with | 0 => init0 | k' + 1 => (handoff k').postState)
      (handoff k).preState

/-- Combined state space `Σ k, (C.stage k).State` across an open catalog chain. -/
abbrev ChainState (C : OpenCatalogChain.{u}) : Type u :=
  Σ k : Nat, (C.stage k).State

/-- Initial state entered at stage `k` of `C`. -/
def stageInit (C : OpenCatalogChain.{u}) : (k : Nat) → (C.stage k).State
  | 0 => C.init0
  | k + 1 => (C.handoff k).postState

/-- Actions of the tower process: either an intra-stage step or an upgrade handoff `k → k + 1`. -/
inductive ChainAct (C : OpenCatalogChain.{u}) : Type u where
  | intra (k : Nat) (act : (C.stage k).Act)
  | advance (k : Nat)

/-- Transitions of the tower process over `C`. -/
inductive ChainStep (C : OpenCatalogChain.{u}) :
    ChainState C → ChainAct C → ChainState C → Prop where
  | intra (k : Nat) (st st' : (C.stage k).State) (act : (C.stage k).Act)
      (hStep : (C.stage k).proc.step st act st') :
      ChainStep C ⟨k, st⟩ (.intra k act) ⟨k, st'⟩
  | advance (k : Nat) :
      ChainStep C ⟨k, (C.handoff k).preState⟩ (.advance k) ⟨k + 1, (C.handoff k).postState⟩

/-- The full open-catalog tower process. -/
def chainProcess (C : OpenCatalogChain.{u}) : Process (ChainState C) (ChainAct C) where
  step := ChainStep C

/-- Composed refinement from stage `j` to stage `j + d`. -/
def composeRef (C : OpenCatalogChain.{u}) (j : Nat) :
    ∀ d : Nat, CatalogRefinement (C.stage j) (C.stage (j + d))
  | 0 => CatalogRefinement.refl (C.stage j)
  | d + 1 => CatalogRefinement.comp (composeRef C j d) (C.handoff (j + d)).ref

/-- Stage-indexed invariant across `C`: stage `0` uses `C.K₀`, stage `k + 1` uses `(C.handoff k).K₁`. -/
def ChainInv (C : OpenCatalogChain.{u}) : ChainState C → Prop
  | ⟨0, st⟩ => C.K₀ st
  | ⟨k' + 1, st⟩ => (C.handoff k').K₁ st

/-- Full anchored guard: current stage guard holds, and for every earlier stage `j` (`cst.1 = j + d`),
the composed anchor pullback preserves `(C.stage j).guard` and `(C.stage j).floor`. -/
def chainFullGuard (C : OpenCatalogChain.{u}) (cst : ChainState C) : Prop :=
  (C.stage cst.1).guard cst.2 ∧
  ∀ j d (h : cst.1 = j + d),
    let stJd : (C.stage (j + d)).State := h ▸ cst.2
    (C.stage j).guard ((composeRef C j d).projState stJd) ∧
    ∀ s₀, (C.stage j).floor s₀ ≤
      (C.stage (j + d)).reserve stJd ((composeRef C j d).embedSite s₀)

theorem reach_stage_to_chain {C : OpenCatalogChain.{u}} (k : Nat)
    {st st' : (C.stage k).State} (hReach : Reach (C.stage k).proc st st') :
    Reach (chainProcess C) ⟨k, st⟩ ⟨k, st'⟩ := by
  obtain ⟨as, htr⟩ := hReach
  refine ⟨as.map (.intra k), ?_⟩
  induction htr with
  | nil s => exact Trace.nil (P := chainProcess C) (Sigma.mk k s)
  | cons hStep _ ih => exact Trace.cons (ChainStep.intra k _ _ _ hStep) ih

/-- Every stage `k`'s entry state `⟨k, stageInit C k⟩` is reachable from `⟨0, C.init0⟩`. -/
theorem chain_reaches_stage (C : OpenCatalogChain.{u}) :
    ∀ k : Nat, Reach (chainProcess C) ⟨0, C.init0⟩ ⟨k, stageInit C k⟩
  | 0 => Reach.refl _ _
  | k + 1 =>
    Reach.trans
      (Reach.trans (chain_reaches_stage C k) (reach_stage_to_chain k (C.handoff_reach k)))
      (Reach.of_step (ChainStep.advance k))

/-! ## Part 2: Endogenous History-Driven Discovery & Unbounded Viable Tower -/

/-- Decidable pulse-incidence separator using ONLY `DynamicSiteCapDiscovery.probeSameSite`:
returns `true` iff `h` aliases onto NONE of the representatives in `reps`. -/
def probeSeparatesAll {Handle Site : Type} (eqS : Site → Site → Bool)
    (r : Handle → Site) (q : Site → Nat) (reps : List Handle) (h : Handle) : Bool :=
  reps.all (fun rep => Bool.not (probeSameSite eqS r q h rep))

theorem probeSeparatesAll_true_iff {Handle Site : Type}
    {eqS : Site → Site → Bool} (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (r : Handle → Site) (q : Site → Nat) (reps : List Handle) (h : Handle) :
    probeSeparatesAll eqS r q reps h = true ↔ ∀ rep, rep ∈ reps → r h ≠ r rep := by
  unfold probeSeparatesAll
  refine ⟨fun hAll rep mRep => ?_, fun hNe => ?_⟩
  · have hNot : Bool.not (probeSameSite eqS r q h rep) = true :=
      ListTests.all_true_iff.mp hAll rep mRep
    intro hEq
    have hProbe : probeSameSite eqS r q h rep = true :=
      (probeSameSite_true_iff eqS_iff r q h rep).mpr hEq
    rw [hProbe] at hNot
    exact Bool.noConfusion hNot
  · refine ListTests.all_true_iff.mpr fun rep mRep => ?_
    cases hp : probeSameSite eqS r q h rep with
    | false => rfl
    | true =>
      exact absurd ((probeSameSite_true_iff eqS_iff r q h rep).mp hp) (hNe rep mRep)

/-- Endogenous discovery filter: scans `candidates` using ONLY `probeSameSite`, retaining one
fresh representative per previously unseen physical site. -/
def discoverNovelReps {Handle Site : Type} (eqS : Site → Site → Bool)
    (r : Handle → Site) (q : Site → Nat) :
    List Handle → List Handle → List Handle
  | _, [] => []
  | seen, h :: rest =>
    cond (probeSeparatesAll eqS r q seen h)
      (h :: discoverNovelReps eqS r q (h :: seen) rest)
      (discoverNovelReps eqS r q seen rest)

theorem discoverNovelReps_mem {Handle Site : Type} (eqS : Site → Site → Bool)
    (r : Handle → Site) (q : Site → Nat) :
    ∀ (seen candidates : List Handle) (h : Handle),
      h ∈ discoverNovelReps eqS r q seen candidates → h ∈ candidates
  | _, [], _, hMem => absurd hMem ListTests.not_mem_nil
  | seen, c :: rest, h, hMem => by
    unfold discoverNovelReps at hMem
    cases hs : probeSeparatesAll eqS r q seen c with
    | true =>
      rw [hs] at hMem
      cases hMem with
      | head => exact .head rest
      | tail _ mTail => exact .tail c (discoverNovelReps_mem eqS r q (c :: seen) rest h mTail)
    | false =>
      rw [hs] at hMem
      exact .tail c (discoverNovelReps_mem eqS r q seen rest h hMem)

theorem discoverNovelReps_nonempty_of_witness {Handle Site : Type}
    {eqS : Site → Site → Bool} (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (r : Handle → Site) (q : Site → Nat) :
    ∀ (seen candidates : List Handle) (h_new : Handle),
      h_new ∈ candidates →
      (∀ rep, rep ∈ seen → r h_new ≠ r rep) →
      ∃ rep', rep' ∈ discoverNovelReps eqS r q seen candidates
  | _, [], _, hMem, _ => absurd hMem ListTests.not_mem_nil
  | seen, c :: rest, h_new, hMem, hSep => by
    dsimp only [discoverNovelReps]
    cases hs : probeSeparatesAll eqS r q seen c with
    | true =>
      exact ⟨c, .head _⟩
    | false =>
      cases hMem with
      | head =>
        have hTrue : probeSeparatesAll eqS r q seen c = true :=
          (probeSeparatesAll_true_iff eqS_iff r q seen c).mpr hSep
        exact absurd (hs.symm.trans hTrue) (fun h => Bool.noConfusion h)
      | tail _ mRest =>
        exact discoverNovelReps_nonempty_of_witness eqS_iff r q seen rest h_new mRest hSep

theorem discoverNovelReps_routes_distinct {Handle Site : Type}
    {eqS : Site → Site → Bool} (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (r : Handle → Site) (q : Site → Nat) :
    ∀ (seen candidates : List Handle),
      Distinct (seen.map r) →
      Distinct ((discoverNovelReps eqS r q seen candidates).map r) ∧
      ∀ s₁ s₂, s₁ ∈ seen.map r → s₂ ∈ (discoverNovelReps eqS r q seen candidates).map r → s₁ ≠ s₂
  | _, [], _ => ⟨trivial, fun _ _ _ m2 => absurd m2 ListTests.not_mem_nil⟩
  | seen, c :: rest, hDistSeen => by
    dsimp only [discoverNovelReps]
    cases hs : probeSeparatesAll eqS r q seen c with
    | false =>
      exact discoverNovelReps_routes_distinct eqS_iff r q seen rest hDistSeen
    | true =>
      have hSepC : ∀ rep, rep ∈ seen → r c ≠ r rep :=
        (probeSeparatesAll_true_iff eqS_iff r q seen c).mp hs
      have hcNotSeen : r c ∉ seen.map r := by
        intro hMemMap
        obtain ⟨rep, mRep, hEq⟩ := ListTests.mem_map_iff.mp hMemMap
        exact hSepC rep mRep hEq.symm
      have hDistCS : Distinct ((c :: seen).map r) := ⟨hcNotSeen, hDistSeen⟩
      have ih := discoverNovelReps_routes_distinct eqS_iff r q (c :: seen) rest hDistCS
      refine ⟨⟨?_, ih.1⟩, fun s₁ s₂ ms₁ ms₂ => ?_⟩
      · intro hMemRest
        exact ih.2 (r c) (r c) (.head _) hMemRest rfl
      · cases ms₂ with
        | head =>
          intro hEq
          exact hcNotSeen (hEq ▸ ms₁)
        | tail _ mRest =>
          exact ih.2 s₁ s₂ (.tail _ ms₁) mRest

/-- Visible-history transition package from stage `S₀` into a newly probed stage `S₁`:
bundles local types, routing sequence, `MultiResourceBank`, pulse/joint-load/lease-reprobe
receipts, headroom bounds, and local invariant certificate `cert₁`. -/
structure HistoryProbeInput (S₀ : OpenCatalogStage.{0}) (st₀ : S₀.State) where
  Handle₁ : Type
  Site₁ : Type
  Pool₁ : Type
  State₁ : Type
  Act₁ : Type
  Obs₁ : Type
  eqS₁ : Site₁ → Site₁ → Bool
  eqS₁_iff : ∀ a b, eqS₁ a b = true ↔ a = b
  proc₁ : Process State₁ Act₁
  guard₁ : State₁ → Prop
  obs₁ : State₁ → Obs₁
  reserve₁ : State₁ → Site₁ → Nat
  floor₁ : Site₁ → Nat
  guard_floor₁ : ∀ st s, guard₁ st → floor₁ s ≤ reserve₁ st s
  routeSeq₁ : RouteAt Handle₁ Site₁
  q₁ : Site₁ → Nat
  bank₁ : MultiResourceBank Site₁ Pool₁
  t_probe : Nat
  t_reprobe : Nat
  t_commit : Nat
  probe_le_reprobe : t_probe ≤ t_reprobe
  reprobe_le_commit : t_reprobe ≤ t_commit
  embedHandle : S₀.Handle → Handle₁
  embedSite : S₀.Site → Site₁
  embedSite_inj : ∀ s₀ s₀', s₀ ∈ S₀.sites → s₀' ∈ S₀.sites →
    embedSite s₀ = embedSite s₀' → s₀ = s₀'
  siteRep : S₀.Site → S₀.Handle
  siteRep_mem : ∀ s, s ∈ S₀.sites → siteRep s ∈ S₀.anchors
  siteRep_route : ∀ s, s ∈ S₀.sites →
    routeSeq₁ t_probe (embedHandle (siteRep s)) = embedSite s
  arrivedHandles : List Handle₁
  assign : List Handle₁
  assign_in_catalog : ∀ h, h ∈ assign →
    h ∈ (S₀.handles.map embedHandle ++ arrivedHandles)
  lease_ok : LeaseWindow routeSeq₁ (S₀.handles.map embedHandle ++ arrivedHandles)
    t_reprobe t_commit
  reprobe_ok : confirmLeaseReprobe eqS₁ routeSeq₁ q₁ (S₀.anchors.map embedHandle)
    assign t_probe t_reprobe = true
  joint_probe_ok : jointLoadProbe eqS₁ bank₁ (routeSeq₁ t_reprobe) assign = true
  spec : DiscoveredCapSpec Site₁
  spec_site_cov : ∀ s, spec.discSiteCap s = bank₁.siteCap s
  spec_pool_cov : ∀ p, p ∈ bank₁.poolList →
    (bank₁.poolSites p, bank₁.poolCap p) ∈ spec.sharedCaps
  spec_pool_sound : ∀ sc, sc ∈ spec.sharedCaps →
    ∃ p, p ∈ bank₁.poolList ∧ sc = (bank₁.poolSites p, bank₁.poolCap p)
  sharedCaps_extend : ∀ sc, sc ∈ S₀.sharedCaps →
    (sc.1.map embedSite, sc.2) ∈ spec.sharedCaps
  projState : State₁ → S₀.State
  anchor_guard : ∀ st₁, guard₁ st₁ → S₀.guard (projState st₁)
  anchor_floor : ∀ s₀, S₀.floor s₀ ≤ floor₁ (embedSite s₀)
  anchor_reserve : ∀ st₁ s₀, reserve₁ st₁ (embedSite s₀) ≤ S₀.reserve (projState st₁) s₀
  probeDraw : S₀.Site → Nat
  switchDraw : S₀.Site → Nat
  pre_guard : S₀.guard st₀
  headroom_covered : ∀ s₀, S₀.floor s₀ + (probeDraw s₀ + switchDraw s₀) ≤ S₀.reserve st₀ s₀
  postState : State₁
  post_reserve_bound : ∀ s₀,
    reserve₁ postState (embedSite s₀) ≤ S₀.reserve st₀ s₀ - (probeDraw s₀ + switchDraw s₀)
  K₁ : State₁ → Prop
  cert₁ : Viability.Certificate proc₁ guard₁ K₁
  post_in_K₁ : K₁ postState

/-- Novel handle representatives extracted from `inp.arrivedHandles` using ONLY
`DynamicSiteCapDiscovery.probeSameSite`. -/
def discoveredNovelReps {S₀ : OpenCatalogStage.{0}} {st₀ : S₀.State}
    (inp : HistoryProbeInput S₀ st₀) : List inp.Handle₁ :=
  let oldReps := S₀.sites.map (fun s => inp.embedHandle (inp.siteRep s))
  discoverNovelReps inp.eqS₁ (inp.routeSeq₁ inp.t_probe) inp.q₁ oldReps inp.arrivedHandles

theorem oldReps_routes_eq {S₀ : OpenCatalogStage.{0}} {st₀ : S₀.State}
    (inp : HistoryProbeInput S₀ st₀) :
    (S₀.sites.map (fun s => inp.embedHandle (inp.siteRep s))).map (inp.routeSeq₁ inp.t_probe) =
      S₀.sites.map inp.embedSite := by
  rw [list_map_comp]
  exact list_map_ext inp.siteRep_route

theorem discoveredSites_distinct {S₀ : OpenCatalogStage.{0}} {st₀ : S₀.State}
    (inp : HistoryProbeInput S₀ st₀) :
    Distinct (S₀.sites.map inp.embedSite ++
      (discoveredNovelReps inp).map (inp.routeSeq₁ inp.t_probe)) := by
  let oldReps := S₀.sites.map (fun s => inp.embedHandle (inp.siteRep s))
  have hMapEq : oldReps.map (inp.routeSeq₁ inp.t_probe) = S₀.sites.map inp.embedSite :=
    oldReps_routes_eq inp
  have hDistOld : Distinct (oldReps.map (inp.routeSeq₁ inp.t_probe)) := by
    rw [hMapEq]
    exact distinct_map_of_inj inp.embedSite S₀.sites_distinct inp.embedSite_inj
  have hRes := discoverNovelReps_routes_distinct inp.eqS₁_iff (inp.routeSeq₁ inp.t_probe)
    inp.q₁ oldReps inp.arrivedHandles hDistOld
  rw [hMapEq] at hRes
  exact Becoming.distinct_append
    (distinct_map_of_inj inp.embedSite S₀.sites_distinct inp.embedSite_inj)
    hRes.1 (fun x hx hy => hRes.2 x x hx hy rfl)

/-- Stage `S₁` constructed from `inp`: `probeSameSite` selects `discoveredNovelReps inp`
and determines the distinct-site count up to physical renaming, while `sites` maps those
discovered representatives into `inp.Site₁` via `inp.routeSeq₁ inp.t_probe`. -/
def discoveredStage {S₀ : OpenCatalogStage.{0}} {st₀ : S₀.State}
    (inp : HistoryProbeInput S₀ st₀) : OpenCatalogStage.{0} where
  Handle := inp.Handle₁
  Site := inp.Site₁
  State := inp.State₁
  Act := inp.Act₁
  Obs := inp.Obs₁
  proc := inp.proc₁
  guard := inp.guard₁
  obs := inp.obs₁
  reserve := inp.reserve₁
  floor := inp.floor₁
  guard_floor := inp.guard_floor₁
  handles := S₀.handles.map inp.embedHandle ++ inp.arrivedHandles
  anchors := S₀.anchors.map inp.embedHandle ++ discoveredNovelReps inp
  sites := S₀.sites.map inp.embedSite ++
    (discoveredNovelReps inp).map (inp.routeSeq₁ inp.t_probe)
  sites_distinct := discoveredSites_distinct inp
  sharedCaps := inp.spec.sharedCaps
  anchors_in_handles a ha := by
    cases ListTests.mem_append_iff.mp ha with
    | inl mOld =>
      obtain ⟨a₀, ma₀, hEq⟩ := ListTests.mem_map_iff.mp mOld
      exact hEq ▸ ListTests.mem_append_iff.mpr
        (.inl (ListTests.mem_map_of (S₀.anchors_in_handles a₀ ma₀)))
    | inr mNew =>
      exact ListTests.mem_append_iff.mpr
        (.inr (discoverNovelReps_mem _ _ _ _ _ a mNew))

/-- Anchored `CatalogRefinement` from `S₀` into `discoveredStage inp`. -/
def discoveredRefinement {S₀ : OpenCatalogStage.{0}} {st₀ : S₀.State}
    (inp : HistoryProbeInput S₀ st₀) : CatalogRefinement S₀ (discoveredStage inp) where
  projState := inp.projState
  embedSite := inp.embedSite
  embedHandle := inp.embedHandle
  arrivedHandles := inp.arrivedHandles
  arrivedSharedCaps := inp.spec.sharedCaps
  anchor_guard := inp.anchor_guard
  anchor_floor := inp.anchor_floor
  anchor_reserve := inp.anchor_reserve
  embedSite_mem _ hs₀ :=
    ListTests.mem_append_iff.mpr (.inl (ListTests.mem_map_of hs₀))
  embedSite_inj := inp.embedSite_inj
  anchors_retained _ ha₀ :=
    ListTests.mem_append_iff.mpr (.inl (ListTests.mem_map_of ha₀))
  handles_cover _ hh₀ :=
    ListTests.mem_append_iff.mpr (.inl (ListTests.mem_map_of hh₀))
  sharedCaps_preserve := inp.sharedCaps_extend
  arrived_in_handles _ mh₁ := ListTests.mem_append_iff.mpr (.inr mh₁)
  arrivedCaps_in_stage _ msc := msc

/-- Admissible `CatalogHandoff` from `(S₀, st₀)` into `(discoveredStage inp, inp.postState)`. -/
def discoveredHandoff {S₀ : OpenCatalogStage.{0}} {st₀ : S₀.State}
    (inp : HistoryProbeInput S₀ st₀) : CatalogHandoff S₀ (discoveredStage inp) where
  ref := discoveredRefinement inp
  preState := st₀
  postState := inp.postState
  probeDraw := inp.probeDraw
  switchDraw := inp.switchDraw
  pre_guard := inp.pre_guard
  headroom_covered := inp.headroom_covered
  post_reserve_bound := inp.post_reserve_bound
  K₁ := inp.K₁
  cert₁ := inp.cert₁
  post_in_K₁ := inp.post_in_K₁

/-- **Endogenous Stage Discovery & Verification (`history_probe_discovers_stage_refinement`):**
Under chronological probe/lease epochs (`t_probe ≤ t_reprobe ≤ t_commit`):
1. `DynamicSiteCapDiscovery.probeSameSite` selects the fresh handle representatives
   (`discoveredNovelReps`) without a site-ID oracle and determines the distinct-site count up to
   physical renaming, while `discoveredStage.sites` maps those discovered representatives into
   `S₁.Site` via `inp.routeSeq₁ inp.t_probe` (strictly growing `sites.length` whenever any arrived
   handle separates from all prior anchors);
2. Verifies joint-load admissibility of `inp.assign` at `t_reprobe` via `jointLoadProbe` and
   alias consistency of `inp.assign` + retained anchors between `t_probe` and `t_reprobe` via
   `confirmLeaseReprobe`;
3. Transports the caller-supplied `DiscoveredCapSpec`, `LeaseWindow`, headroom bounds, and local
   `Viability.Certificate` into an anchored `CatalogRefinement` and `CatalogHandoff`, certifying
   `Viability.Kernel`, pullback to `S₀`, and commit-time admissibility (`BatchFitsSites`,
   `DiscoveredCapSafe`, `MultiResourceAdmits`) for `inp.assign` at `t_commit`.
(Note: `inp.spec`, `inp.lease_ok`, and `inp.cert₁` are supplied by the caller rather than inferred
from bare history alone, and lease consistency is verified specifically for `inp.assign` and
`S₀.anchors`.) -/
theorem history_probe_discovers_stage_refinement {S₀ : OpenCatalogStage.{0}} {st₀ : S₀.State}
    (inp : HistoryProbeInput S₀ st₀) :
    Viability.Kernel (discoveredStage inp).proc (discoveredStage inp).guard inp.postState ∧
    (∀ st₁, Reach (discoveredStage inp).proc inp.postState st₁ →
      S₀.guard (inp.projState st₁) ∧
      ∀ s₀, S₀.floor s₀ ≤ (discoveredStage inp).reserve st₁ (inp.embedSite s₀)) ∧
    BatchFitsSites inp.eqS₁ (inp.routeSeq₁ inp.t_commit) inp.assign inp.bank₁.siteCap ∧
    DiscoveredCapSafe inp.spec (handleLoadAt inp.eqS₁ (inp.routeSeq₁ inp.t_commit) inp.assign) ∧
    MultiResourceAdmits inp.bank₁ (handleLoadAt inp.eqS₁ (inp.routeSeq₁ inp.t_commit) inp.assign) ∧
    (∀ h₁ a, h₁ ∈ inp.assign → a ∈ S₀.anchors.map inp.embedHandle →
      (inp.routeSeq₁ inp.t_reprobe h₁ = inp.routeSeq₁ inp.t_reprobe a ↔
       inp.routeSeq₁ inp.t_probe h₁ = inp.routeSeq₁ inp.t_probe a)) ∧
    ((∃ h_new, h_new ∈ inp.arrivedHandles ∧
        ∀ s, s ∈ S₀.sites →
          probeSameSite inp.eqS₁ (inp.routeSeq₁ inp.t_probe) inp.q₁
            h_new (inp.embedHandle (inp.siteRep s)) = false) →
      S₀.sites.length < (discoveredStage inp).sites.length) := by
  have hViab := (discoveredHandoff inp).post_viable_and_anchored
  have hDrift := (confirmLeaseReprobe_catches_alias_drift inp.eqS₁_iff inp.routeSeq₁ inp.q₁
    (S₀.anchors.map inp.embedHandle) inp.assign inp.t_probe inp.t_reprobe inp.reprobe_ok).2
  have hAdmReprobe : MultiResourceAdmits inp.bank₁
      (handleLoadAt inp.eqS₁ (inp.routeSeq₁ inp.t_reprobe) inp.assign) :=
    (jointLoadProbe_true_iff_multiResourceAdmits inp.eqS₁_iff inp.bank₁
      (inp.routeSeq₁ inp.t_reprobe) inp.assign).mp inp.joint_probe_ok
  have hEqAssign : ∀ h, h ∈ inp.assign →
      inp.routeSeq₁ inp.t_commit h = inp.routeSeq₁ inp.t_reprobe h :=
    fun h mh => inp.lease_ok inp.t_commit h inp.reprobe_le_commit (Nat.le_refl _)
      (inp.assign_in_catalog h mh)
  have hLoadEq : ∀ s, handleLoadAt inp.eqS₁ (inp.routeSeq₁ inp.t_commit) inp.assign s =
      handleLoadAt inp.eqS₁ (inp.routeSeq₁ inp.t_reprobe) inp.assign s :=
    handleLoadAt_congr_on_assign inp.eqS₁ hEqAssign
  have hAdmCommit : MultiResourceAdmits inp.bank₁
      (handleLoadAt inp.eqS₁ (inp.routeSeq₁ inp.t_commit) inp.assign) := by
    refine ⟨fun s => ?_, fun p mp => ?_⟩
    · rw [hLoadEq s]
      exact hAdmReprobe.1 s
    · have hSumEq : sumSitesLoad (inp.bank₁.poolSites p)
          (handleLoadAt inp.eqS₁ (inp.routeSeq₁ inp.t_commit) inp.assign) =
          sumSitesLoad (inp.bank₁.poolSites p)
            (handleLoadAt inp.eqS₁ (inp.routeSeq₁ inp.t_reprobe) inp.assign) := by
        induction (inp.bank₁.poolSites p) with
        | nil => rfl
        | cons s rest ih =>
          unfold sumSitesLoad at ih ⊢
          dsimp only [List.foldr]
          rw [hLoadEq s, ih]
      rw [hSumEq]
      exact hAdmReprobe.2 p mp
  have hFitsReprobe : BatchFitsSites inp.eqS₁ (inp.routeSeq₁ inp.t_reprobe) inp.assign
      inp.bank₁.siteCap := fun h _ => hAdmReprobe.1 (inp.routeSeq₁ inp.t_reprobe h)
  have hFitsCommit : BatchFitsSites inp.eqS₁ (inp.routeSeq₁ inp.t_commit) inp.assign
      inp.bank₁.siteCap :=
    leaseWindow_preserves_commit_load inp.eqS₁ inp.routeSeq₁
      (S₀.handles.map inp.embedHandle ++ inp.arrivedHandles) inp.assign inp.bank₁.siteCap
      inp.t_reprobe inp.t_commit inp.lease_ok inp.reprobe_le_commit inp.assign_in_catalog hFitsReprobe
  have hSpecCommit : DiscoveredCapSafe inp.spec
      (handleLoadAt inp.eqS₁ (inp.routeSeq₁ inp.t_commit) inp.assign) :=
    (jointCapSpec_sound_and_complete inp.bank₁ inp.spec inp.spec_site_cov inp.spec_pool_cov
      inp.spec_pool_sound _).mpr hAdmCommit
  refine ⟨hViab.1, hViab.2, hFitsCommit, hSpecCommit, hAdmCommit, hDrift, ?_⟩
  rintro ⟨h_new, mNew, hSep⟩
  have hSepOld : ∀ rep, rep ∈ S₀.sites.map (fun s => inp.embedHandle (inp.siteRep s)) →
      inp.routeSeq₁ inp.t_probe h_new ≠ inp.routeSeq₁ inp.t_probe rep := by
    intro rep mRep hEq
    obtain ⟨s, ms, rfl⟩ := ListTests.mem_map_iff.mp mRep
    have hProbeTrue := (probeSameSite_true_iff inp.eqS₁_iff (inp.routeSeq₁ inp.t_probe) inp.q₁
      h_new (inp.embedHandle (inp.siteRep s))).mpr hEq
    exact Bool.noConfusion (hProbeTrue.symm.trans (hSep s ms))
  obtain ⟨rep', mRep'⟩ := discoverNovelReps_nonempty_of_witness inp.eqS₁_iff
    (inp.routeSeq₁ inp.t_probe) inp.q₁
    (S₀.sites.map (fun s => inp.embedHandle (inp.siteRep s))) inp.arrivedHandles h_new mNew hSepOld
  have hMapEq := oldReps_routes_eq inp
  have hDistOld : Distinct ((S₀.sites.map (fun s => inp.embedHandle (inp.siteRep s))).map
      (inp.routeSeq₁ inp.t_probe)) := by
    rw [hMapEq]
    exact distinct_map_of_inj inp.embedSite S₀.sites_distinct inp.embedSite_inj
  have hDisj := (discoverNovelReps_routes_distinct inp.eqS₁_iff (inp.routeSeq₁ inp.t_probe)
    inp.q₁ _ inp.arrivedHandles hDistOld).2
  have hNewSiteMem : inp.routeSeq₁ inp.t_probe rep' ∈ (discoveredStage inp).sites :=
    ListTests.mem_append_iff.mpr (.inr (ListTests.mem_map_of mRep'))
  have hFresh : ∀ s₀, s₀ ∈ S₀.sites →
      (discoveredRefinement inp).embedSite s₀ ≠ inp.routeSeq₁ inp.t_probe rep' := by
    intro s₀ hs₀ hEq
    have hs1 : inp.routeSeq₁ inp.t_probe (inp.embedHandle (inp.siteRep s₀)) ∈
        (S₀.sites.map (fun s => inp.embedHandle (inp.siteRep s))).map (inp.routeSeq₁ inp.t_probe) :=
      ListTests.mem_map_of (ListTests.mem_map_of hs₀)
    have hs2 : inp.routeSeq₁ inp.t_probe rep' ∈
        (discoveredNovelReps inp).map (inp.routeSeq₁ inp.t_probe) :=
      ListTests.mem_map_of mRep'
    exact hDisj _ _ hs1 hs2 ((inp.siteRep_route s₀ hs₀).trans hEq)
  exact (discoveredRefinement inp).sites_length_lt_of_fresh
    (inp.routeSeq₁ inp.t_probe rep') hNewSiteMem hFresh

/-- **Eternal Viability Across an Open-Catalog Chain (`endogenous_open_catalog_viable_chain`):**
Any `OpenCatalogChain` maintains `Viability.Kernel` for `chainFullGuard` forever across arbitrary
intra-stage steps and stage transitions, preserving every stage's guard, floor, and composed
anchor pullbacks back to every earlier stage. -/
theorem endogenous_open_catalog_viable_chain (C : OpenCatalogChain.{u}) :
    Viability.Kernel (chainProcess C) (chainFullGuard C) ⟨0, C.init0⟩ := by
  have hCert : Viability.Certificate (chainProcess C) (chainFullGuard C) (ChainInv C) := by
    refine ⟨fun cst hInv => ?_, fun cst act cst' hStep hInv => ?_⟩
    · rcases cst with ⟨k, st⟩
      have hGuardCurr : (C.stage k).guard st := by
        cases k with
        | zero => exact C.cert₀.within st hInv
        | succ k' => exact (C.handoff k').cert₁.within st hInv
      refine ⟨hGuardCurr, fun j d hEq => ?_⟩
      have hGuardJd : (C.stage (j + d)).guard (hEq ▸ st) := by
        cases hEq
        exact hGuardCurr
      have hPull : ∀ (j d : Nat) (st' : (C.stage (j + d)).State),
          (C.stage (j + d)).guard st' →
          (C.stage j).guard ((composeRef C j d).projState st') ∧
          ∀ s₀, (C.stage j).floor s₀ ≤
            (C.stage (j + d)).reserve st' ((composeRef C j d).embedSite s₀) := by
        intro j' d' st' hg
        have hgPull := (composeRef C j' d').anchor_guard st' hg
        refine ⟨hgPull, fun s₀ => ?_⟩
        exact Nat.le_trans ((composeRef C j' d').anchor_floor s₀)
          ((C.stage (j' + d')).guard_floor st' ((composeRef C j' d').embedSite s₀) hg)
      exact hPull j d (hEq ▸ st) hGuardJd
    · cases hStep with
      | intra k st st' act hProcStep =>
        cases k with
        | zero => exact C.cert₀.closed st act st' hProcStep hInv
        | succ k' => exact (C.handoff k').cert₁.closed st act st' hProcStep hInv
      | advance k =>
        exact (C.handoff k).post_in_K₁
  exact hCert.kernel C.init0_in_K₀

/-- Every reachable state along `chainProcess C` satisfies current guard/floor and all composed
earlier-stage anchor pullbacks. -/
theorem endogenous_open_catalog_viable_chain_stages (C : OpenCatalogChain.{u})
    (cst : ChainState C) (hReach : Reach (chainProcess C) ⟨0, C.init0⟩ cst) :
    (C.stage cst.1).guard cst.2 ∧
    (∀ s, (C.stage cst.1).floor s ≤ (C.stage cst.1).reserve cst.2 s) ∧
    (∀ j d (h : cst.1 = j + d),
      let stJd : (C.stage (j + d)).State := h ▸ cst.2
      (C.stage j).guard ((composeRef C j d).projState stJd) ∧
      ∀ s₀, (C.stage j).floor s₀ ≤
        (C.stage (j + d)).reserve stJd ((composeRef C j d).embedSite s₀)) := by
  have hG := endogenous_open_catalog_viable_chain C cst hReach
  exact ⟨hG.1, fun s => (C.stage cst.1).guard_floor cst.2 s hG.1, hG.2⟩

/-! ### Concrete Unbounded Growing-Catalog Tower (`open_catalog_escapes_every_fixed_finite_bound`) -/

/-- Recursively growing site type at stage `k` (no prestated global finite `Site` type). -/
def TowerSite : Nat → Type
  | 0 => Unit
  | k + 1 => Sum (TowerSite k) Unit

abbrev TowerSite.zero : TowerSite 0 := ()
abbrev TowerSite.prev {k : Nat} (s : TowerSite k) : TowerSite (k + 1) := Sum.inl s
abbrev TowerSite.fresh {k : Nat} : TowerSite (k + 1) := Sum.inr ()

theorem TowerSite.prev_inj {k : Nat} {a b : TowerSite k}
    (h : TowerSite.prev a = TowerSite.prev b) : a = b :=
  Sum.inl.inj h

def eqTowerSite : (k : Nat) → TowerSite k → TowerSite k → Bool
  | 0 => fun _ _ => true
  | k + 1 => fun a b => match a, b with
    | .inl x, .inl y => eqTowerSite k x y
    | .inr _, .inr _ => true
    | .inl _, .inr _ => false
    | .inr _, .inl _ => false

theorem eqTowerSite_iff : ∀ (k : Nat) (a b : TowerSite k), eqTowerSite k a b = true ↔ a = b
  | 0 => fun () () => ⟨fun _ => rfl, fun _ => rfl⟩
  | k + 1 => fun a b => match a, b with
    | .inl x, .inl y =>
      ⟨fun h => congrArg TowerSite.prev ((eqTowerSite_iff k x y).mp h),
       fun h => (eqTowerSite_iff k x y).mpr (TowerSite.prev_inj h)⟩
    | .inr (), .inr () => ⟨fun _ => rfl, fun _ => rfl⟩
    | .inl _, .inr _ => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
    | .inr _, .inl _ => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

def towerSites : ∀ k : Nat, List (TowerSite k)
  | 0 => [TowerSite.zero]
  | k + 1 => (towerSites k).map TowerSite.prev ++ [TowerSite.fresh]

theorem towerSites_length : ∀ k : Nat, (towerSites k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    show ((towerSites k).map TowerSite.prev ++ [TowerSite.fresh]).length = k + 2
    rw [list_length_append, list_length_map, towerSites_length k]
    rfl

theorem mem_towerSites : ∀ (k : Nat) (s : TowerSite k), s ∈ towerSites k
  | 0 => fun () => .head _
  | k + 1 => fun s => match s with
    | .inl s' => ListTests.mem_append_iff.mpr (.inl (ListTests.mem_map_of (mem_towerSites k s')))
    | .inr () => ListTests.mem_append_iff.mpr (.inr (.head _))

theorem towerSites_distinct : ∀ k : Nat, Distinct (towerSites k)
  | 0 => ⟨fun h => absurd h ListTests.not_mem_nil, trivial⟩
  | k + 1 => by
    have hSingle : Distinct ([TowerSite.fresh] : List (TowerSite (k + 1))) :=
      ⟨fun h => absurd h ListTests.not_mem_nil, trivial⟩
    refine Becoming.distinct_append
      (distinct_map_of_inj TowerSite.prev (towerSites_distinct k)
        (fun a b _ _ h => TowerSite.prev_inj h))
      hSingle
      (fun x hx hy => ?_)
    obtain ⟨_, _, hPrev⟩ := ListTests.mem_map_iff.mp hx
    have hFresh := ListTests.mem_singleton_iff.mp hy
    exact nomatch (hPrev.trans hFresh)

/-- Latest arrived site at stage `k`, coupled into a binding cap-`1` pair at stage `k + 1`. -/
def latestSite : (k : Nat) → TowerSite k
  | 0 => TowerSite.zero
  | _ + 1 => TowerSite.fresh

/-- Inductively growing shared-cap pool list at stage `k`: preserves all prior pools and adds a
non-redundant binding cap-`1` constraint coupling `TowerSite.prev (latestSite k)` with
`TowerSite.fresh` at each stage `k + 1`. -/
def towerPools : ∀ k : Nat, List (List (TowerSite k) × Nat)
  | 0 => [([TowerSite.zero], 1)]
  | k + 1 =>
    (towerPools k).map (fun p => (p.1.map TowerSite.prev, p.2)) ++
      [([TowerSite.prev (latestSite k), TowerSite.fresh], 1)]

theorem towerPools_length : ∀ k : Nat, (towerPools k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    show ((towerPools k).map (fun p : List (TowerSite k) × Nat => (p.1.map TowerSite.prev, p.2)) ++
      [([TowerSite.prev (latestSite k), TowerSite.fresh], 1)]).length = k + 2
    rw [list_length_append, list_length_map, towerPools_length k]
    rfl

def towerBank (k : Nat) : MultiResourceBank (TowerSite k) (List (TowerSite k) × Nat) where
  siteCap _ := 1
  poolList := towerPools k
  poolSites p := p.1
  poolCap p := p.2

def towerSpec (k : Nat) : DiscoveredCapSpec (TowerSite k) where
  discSiteCap _ := 1
  sharedCaps := towerPools k

theorem towerSpec_length (k : Nat) : (towerSpec k).sharedCaps.length = k + 1 :=
  towerPools_length k

/-- Local state at stage `k`: site-reserve vector and lag bit `eta`. -/
abbrev TowerState (k : Nat) : Type := (TowerSite k → Nat) × Nat

def towerWarnTriggered (k : Nat) (x : TowerSite k → Nat) : Bool :=
  (towerSites k).any (fun s => Nat.blt (x s) 5)

def towerStepFn (k : Nat) (st : TowerState k) : TowerState k :=
  let draw : Nat := if st.2 = 0 then 0 else 1
  let postX : TowerSite k → Nat := fun s => st.1 s - draw
  let nextX : TowerSite k → Nat := fun s =>
    postX s + OpenEndedComposition.selfGain s postX
  let nextEta : Nat := if towerWarnTriggered k st.1 then 0 else st.2
  (nextX, nextEta)

def towerProc (k : Nat) : Process (TowerState k) Unit where
  step st _ st' := st' = towerStepFn k st

def towerGuard (k : Nat) (st : TowerState k) : Prop :=
  ∀ s : TowerSite k, 3 ≤ st.1 s

def towerInv (k : Nat) (st : TowerState k) : Prop :=
  st.2 ≤ 1 ∧ ∀ s : TowerSite k, 3 + st.2 ≤ st.1 s

theorem towerCert (k : Nat) : Viability.Certificate (towerProc k) (towerGuard k) (towerInv k) := by
  refine ⟨fun st ⟨_, hMargin⟩ s => Nat.le_trans (Nat.le_add_right 3 st.2) (hMargin s), ?_⟩
  intro ⟨x, eta⟩ _ st' hStep ⟨hEta, hMargin⟩
  cases hStep
  cases eta with
  | zero =>
    refine ⟨?_, fun s => ?_⟩
    · show (if towerWarnTriggered k x then 0 else 0) ≤ 1
      cases towerWarnTriggered k x <;> exact Nat.zero_le 1
    · have hNextEta : (if towerWarnTriggered k x then 0 else 0) = 0 := by
        cases towerWarnTriggered k x <;> rfl
      show 3 + (if towerWarnTriggered k x then 0 else 0) ≤
        (x s - 0) + OpenEndedComposition.selfGain s (fun t => x t - 0)
      rw [hNextEta]
      exact Nat.le_trans (hMargin s) (Nat.le_add_right _ _)
  | succ m =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hEta)
    subst hm0
    have hGe4 : ∀ s, 4 ≤ x s := fun s => hMargin s
    have hDraw1 : (if (1 : Nat) = 0 then 0 else 1) = 1 := rfl
    have hNextEtaLe : (if towerWarnTriggered k x then 0 else 1) ≤ 1 := by
      cases towerWarnTriggered k x <;> exact Nat.le_of_ble_eq_true rfl
    refine ⟨hNextEtaLe, fun s => ?_⟩
    have hSub3 : 3 ≤ x s - 1 := Naturals.le_sub_of_add_le (hGe4 s)
    have hGain : OpenEndedComposition.selfGain s (fun t => x t - 1) = 1 :=
      if_pos (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 2 ≤ 3) hSub3)
    have hEqX : (x s - 1) + OpenEndedComposition.selfGain s (fun t => x t - 1) = x s := by
      rw [hGain, Nat.add_comm]
      exact Naturals.add_sub_of_le (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 1 ≤ 4) (hGe4 s))
    show 3 + (if towerWarnTriggered k x then 0 else 1) ≤
      (x s - (if (1 : Nat) = 0 then 0 else 1)) +
      OpenEndedComposition.selfGain s (fun t => x t - (if (1 : Nat) = 0 then 0 else 1))
    rw [hDraw1, hEqX]
    exact Nat.le_trans (Nat.add_le_add_left hNextEtaLe 3) (hGe4 s)

def towerProjState (k : Nat) (st : TowerState (k + 1)) : TowerState k :=
  (fun s => st.1 (TowerSite.prev s), st.2)

/-- Canonical `OpenCatalogStage.{0}` at stage `k` of the growing tower. -/
def towerStage (k : Nat) : OpenCatalogStage.{0} where
  Handle := TowerSite k
  Site := TowerSite k
  State := TowerState k
  Act := Unit
  Obs := Bool
  proc := towerProc k
  guard := towerGuard k
  obs st := towerWarnTriggered k st.1
  reserve st s := st.1 s
  floor _ := 3
  guard_floor _ s hg := hg s
  handles := towerSites k
  anchors := towerSites k
  sites := towerSites k
  sites_distinct := towerSites_distinct k
  sharedCaps := (towerSpec k).sharedCaps
  anchors_in_handles _ ha := ha

abbrev towerStage0 : OpenCatalogStage.{0} := towerStage 0

theorem towerStage0_sharedCaps_length : towerStage0.sharedCaps.length = 1 :=
  towerSpec_length 0

def towerInit4 : (k : Nat) → TowerState k := fun _ => (fun _ => 4, 1)

theorem towerWarnTriggered_4 (k : Nat) : towerWarnTriggered k (fun _ => 4) = true := by
  unfold towerWarnTriggered
  refine ListTests.any_true_iff.mpr ?_
  cases k with
  | zero => exact ⟨TowerSite.zero, .head _, rfl⟩
  | succ k' => exact ⟨TowerSite.fresh, mem_towerSites (k' + 1) TowerSite.fresh, rfl⟩

theorem towerStepFn_4_1 (k : Nat) : towerStepFn k (fun _ => 4, 1) = (fun _ => 4, 0) := by
  unfold towerStepFn
  rw [towerWarnTriggered_4 k]
  rfl

theorem towerStepFn_4_0 (k : Nat) : towerStepFn k (fun _ => 4, 0) = (fun _ => 5, 0) := by
  unfold towerStepFn
  have hFalse : towerWarnTriggered k (fun _ => 4) = true := towerWarnTriggered_4 k
  rw [hFalse]
  rfl

theorem towerStepFn_5_0 (k : Nat) : towerStepFn k (fun _ => 5, 0) = (fun _ => 6, 0) := by
  unfold towerStepFn
  have hNot : towerWarnTriggered k (fun _ => 5) = false := by
    unfold towerWarnTriggered
    cases hAny : (towerSites k).any (fun s => Nat.blt 5 5) with
    | false => rfl
    | true =>
      obtain ⟨s, _, hBlt⟩ := ListTests.any_true_iff.mp hAny
      exact Bool.noConfusion hBlt
  rw [hNot]
  rfl

/-- Three intra-stage renewal steps replenish reserve `4 → 4 → 5 → 6` in `(towerProc k)`. -/
theorem towerReach_4_to_6 (k : Nat) :
    Reach (towerProc k) (fun _ => 4, 1) (fun _ => 6, 0) := by
  have s1 : (towerProc k).step (fun _ => 4, 1) () (fun _ => 4, 0) := (towerStepFn_4_1 k).symm
  have s2 : (towerProc k).step (fun _ => 4, 0) () (fun _ => 5, 0) := (towerStepFn_4_0 k).symm
  have s3 : (towerProc k).step (fun _ => 5, 0) () (fun _ => 6, 0) := (towerStepFn_5_0 k).symm
  exact Reach.trans (Reach.of_step s1) (Reach.trans (Reach.of_step s2) (Reach.of_step s3))

theorem fresh_handleLoad_prev {k : Nat} (s : TowerSite k) :
    handleLoadAt (eqTowerSite (k + 1)) id ([TowerSite.fresh] : List (TowerSite (k + 1)))
      (TowerSite.prev s) = 0 := by
  show cond (eqTowerSite (k + 1) TowerSite.fresh (TowerSite.prev s)) 1 0 = 0
  rfl

theorem fresh_handleLoad_fresh (k : Nat) :
    handleLoadAt (eqTowerSite (k + 1)) id ([TowerSite.fresh] : List (TowerSite (k + 1)))
      TowerSite.fresh = 1 := by
  show cond (eqTowerSite (k + 1) TowerSite.fresh TowerSite.fresh) 1 0 = 1
  rfl

theorem fresh_sumSitesLoad_prev {k : Nat} : ∀ (ps : List (TowerSite k)),
    sumSitesLoad (ps.map TowerSite.prev)
      (handleLoadAt (eqTowerSite (k + 1)) id ([TowerSite.fresh] : List (TowerSite (k + 1)))) = 0
  | [] => rfl
  | s :: rest => by
    show handleLoadAt (eqTowerSite (k + 1)) id ([TowerSite.fresh] : List (TowerSite (k + 1)))
        (TowerSite.prev s) +
      sumSitesLoad (rest.map TowerSite.prev)
        (handleLoadAt (eqTowerSite (k + 1)) id ([TowerSite.fresh] : List (TowerSite (k + 1)))) = 0
    rw [fresh_handleLoad_prev s, fresh_sumSitesLoad_prev rest]

/-- Concrete history probe input from `towerStage k` to stage `k + 1` using chronological
timestamps `t_probe := 0 ≤ t_reprobe := 1 ≤ t_commit := 2` and `probeSameSite`, `jointLoadProbe`,
`DiscoveredCapSpec`, and `confirmLeaseReprobe`. -/
def towerProbeInput (k : Nat) : HistoryProbeInput (towerStage k) (fun _ => 6, 0) where
  Handle₁ := TowerSite (k + 1)
  Site₁ := TowerSite (k + 1)
  Pool₁ := List (TowerSite (k + 1)) × Nat
  State₁ := TowerState (k + 1)
  Act₁ := Unit
  Obs₁ := Bool
  eqS₁ := eqTowerSite (k + 1)
  eqS₁_iff := eqTowerSite_iff (k + 1)
  proc₁ := towerProc (k + 1)
  guard₁ := towerGuard (k + 1)
  obs₁ st := towerWarnTriggered (k + 1) st.1
  reserve₁ st s := st.1 s
  floor₁ _ := 3
  guard_floor₁ _ s hg := hg s
  routeSeq₁ _ h := h
  q₁ _ := 0
  bank₁ := towerBank (k + 1)
  t_probe := 0
  t_reprobe := 1
  t_commit := 2
  probe_le_reprobe := Nat.le_of_ble_eq_true rfl
  reprobe_le_commit := Nat.le_of_ble_eq_true rfl
  embedHandle := TowerSite.prev
  embedSite := TowerSite.prev
  embedSite_inj _ _ _ _ h := TowerSite.prev_inj h
  siteRep s := s
  siteRep_mem s hs := hs
  siteRep_route _ _ := rfl
  arrivedHandles := [TowerSite.fresh]
  assign := [TowerSite.fresh]
  assign_in_catalog h mh := by
    cases ListTests.mem_singleton_iff.mp mh
    exact ListTests.mem_append_iff.mpr (.inr (.head _))
  lease_ok _ _ _ _ _ := rfl
  reprobe_ok := by
    unfold confirmLeaseReprobe
    refine ListTests.all_true_iff.mpr fun h₁ mh₁ => ?_
    cases ListTests.mem_singleton_iff.mp mh₁
    refine ListTests.and_true_iff.mpr ⟨?_, ?_⟩
    · refine ListTests.all_true_iff.mpr fun h₂ mh₂ => ?_
      cases ListTests.mem_singleton_iff.mp mh₂
      exact CoreHelpers.boolEq_refl _
    · refine ListTests.all_true_iff.mpr fun a _ => ?_
      exact CoreHelpers.boolEq_refl _
  joint_probe_ok := by
    unfold jointLoadProbe
    refine ListTests.and_true_iff.mpr ⟨?_, ?_⟩
    · refine ListTests.all_true_iff.mpr fun h mh => ?_
      cases ListTests.mem_singleton_iff.mp mh
      show Nat.ble (handleLoadAt (eqTowerSite (k + 1)) id ([TowerSite.fresh] : List (TowerSite (k + 1))) TowerSite.fresh) 1 = true
      rfl
    · refine ListTests.all_true_iff.mpr fun p mp => ?_
      cases ListTests.mem_append_iff.mp mp with
      | inl mOld =>
        obtain ⟨q, _, hEq⟩ := ListTests.mem_map_iff.mp mOld
        cases hEq
        show Nat.ble (sumSitesLoad (q.1.map TowerSite.prev)
          (handleLoadAt (eqTowerSite (k + 1)) id ([TowerSite.fresh] : List (TowerSite (k + 1))))) q.2 = true
        rw [fresh_sumSitesLoad_prev q.1]
        exact (CoreHelpers.natBle_true_iff 0 q.2).mpr (Nat.zero_le _)
      | inr mNew =>
        cases ListTests.mem_singleton_iff.mp mNew
        show Nat.ble (handleLoadAt (eqTowerSite (k + 1)) id ([TowerSite.fresh] : List (TowerSite (k + 1)))
            (TowerSite.prev (latestSite k)) +
          (handleLoadAt (eqTowerSite (k + 1)) id ([TowerSite.fresh] : List (TowerSite (k + 1)))
            TowerSite.fresh + 0)) 1 = true
        rw [fresh_handleLoad_prev (latestSite k), fresh_handleLoad_fresh k]
        rfl
  spec := towerSpec (k + 1)
  spec_site_cov _ := rfl
  spec_pool_cov _ mp := mp
  spec_pool_sound sc msc := ⟨sc, msc, rfl⟩
  sharedCaps_extend sc msc :=
    ListTests.mem_append_iff.mpr (.inl (ListTests.mem_map_of msc))
  projState := towerProjState k
  anchor_guard st hg s := hg (TowerSite.prev s)
  anchor_floor _ := Nat.le_refl 3
  anchor_reserve _ _ := Nat.le_refl _
  probeDraw _ := 1
  switchDraw _ := 1
  pre_guard _ := Nat.le_of_ble_eq_true rfl
  headroom_covered _ := Nat.le_of_ble_eq_true rfl
  postState := (fun _ => 4, 1)
  post_reserve_bound _ := Nat.le_of_ble_eq_true rfl
  K₁ := towerInv (k + 1)
  cert₁ := towerCert (k + 1)
  post_in_K₁ := ⟨Nat.le_refl 1, fun _ => Nat.le_refl 4⟩

theorem tower_discoverNovelReps_fresh (k : Nat) :
    discoverNovelReps (eqTowerSite (k + 1)) (fun h : TowerSite (k + 1) => h) (fun _ => 0)
      ((towerSites k).map TowerSite.prev) [TowerSite.fresh] = [TowerSite.fresh] := by
  have hSep : probeSeparatesAll (eqTowerSite (k + 1)) (fun h : TowerSite (k + 1) => h) (fun _ => 0)
      ((towerSites k).map TowerSite.prev) TowerSite.fresh = true := by
    refine (probeSeparatesAll_true_iff (eqTowerSite_iff (k + 1)) _ _ _ _).mpr ?_
    intro rep mRep hEq
    obtain ⟨s, _, rfl⟩ := ListTests.mem_map_iff.mp mRep
    exact nomatch hEq
  dsimp only [discoverNovelReps]
  rw [hSep]
  rfl

theorem mkOpenCatalogStage_lists_eq {H S St A O : Type}
    {proc : Process St A} {guard : St → Prop} {obs : St → O}
    {res : St → S → Nat} {fl : S → Nat}
    {gf : ∀ st s, guard st → fl s ≤ res st s}
    {h₁ h₂ a₁ a₂ : List H} {s₁ s₂ : List S}
    {d₁ : Distinct s₁} {d₂ : Distinct s₂}
    {sc : List (List S × Nat)}
    {ah₁ : ∀ a, a ∈ a₁ → a ∈ h₁} {ah₂ : ∀ a, a ∈ a₂ → a ∈ h₂}
    (eh : h₁ = h₂) (ea : a₁ = a₂) (es : s₁ = s₂) :
    OpenCatalogStage.mk H S St A O proc guard obs res fl gf h₁ a₁ s₁ d₁ sc ah₁ =
    OpenCatalogStage.mk H S St A O proc guard obs res fl gf h₂ a₂ s₂ d₂ sc ah₂ := by
  cases eh; cases ea; cases es; rfl

/-- The endogenously discovered stage `discoveredStage (towerProbeInput k)` equals `towerStage (k + 1)`. -/
theorem discoveredStage_tower_eq (k : Nat) :
    discoveredStage (towerProbeInput k) = towerStage (k + 1) := by
  have hH : (discoveredStage (towerProbeInput k)).handles = towerSites (k + 1) := rfl
  have hA : (discoveredStage (towerProbeInput k)).anchors = towerSites (k + 1) := by
    show (towerStage k).anchors.map (towerProbeInput k).embedHandle ++
      discoveredNovelReps (towerProbeInput k) = towerSites (k + 1)
    dsimp only [discoveredNovelReps, towerProbeInput, towerStage]
    rw [tower_discoverNovelReps_fresh k]
    rfl
  have hS : (discoveredStage (towerProbeInput k)).sites = towerSites (k + 1) := by
    show (towerStage k).sites.map (towerProbeInput k).embedSite ++
      (discoveredNovelReps (towerProbeInput k)).map ((towerProbeInput k).routeSeq₁ (towerProbeInput k).t_probe) =
      towerSites (k + 1)
    dsimp only [discoveredNovelReps, towerProbeInput, towerStage]
    rw [tower_discoverNovelReps_fresh k]
    rfl
  exact mkOpenCatalogStage_lists_eq hH hA hS

theorem handoff_cast_preState {S₀ S₁ S₂ : OpenCatalogStage.{0}}
    (hEq : S₁ = S₂) (h : CatalogHandoff S₀ S₁) :
    (hEq ▸ h).preState = h.preState := by
  cases hEq; rfl

theorem handoff_cast_postState {S₀ S₁ S₂ : OpenCatalogStage.{0}} {T : Type}
    (hEq : S₁ = S₂) (h₁ : S₁.State = T) (h₂ : S₂.State = T)
    (h : CatalogHandoff S₀ S₁) :
    h₂ ▸ (hEq ▸ h).postState = h₁ ▸ h.postState := by
  cases hEq; rfl

/-- Stage handoff `k → k + 1` produced directly by `discoveredHandoff (towerProbeInput k)`. -/
def towerHandoff (k : Nat) : CatalogHandoff (towerStage k) (towerStage (k + 1)) :=
  discoveredStage_tower_eq k ▸ discoveredHandoff (towerProbeInput k)

theorem towerHandoff_pre_eq (k : Nat) :
    (towerHandoff k).preState = (fun _ => 6, 0) :=
  handoff_cast_preState (discoveredStage_tower_eq k) (discoveredHandoff (towerProbeInput k))

theorem towerHandoff_post_eq (k : Nat) :
    (towerHandoff k).postState = (fun _ => 4, 1) :=
  handoff_cast_postState (discoveredStage_tower_eq k) rfl rfl (discoveredHandoff (towerProbeInput k))

theorem tower_handoff_reach (k : Nat) :
    Reach (towerStage k).proc
      (match k with | 0 => (fun _ => 4, 1) | k' + 1 => (towerHandoff k').postState)
      (towerHandoff k).preState := by
  cases k with
  | zero =>
    change Reach (towerProc 0) (fun _ => 4, 1) (towerHandoff 0).preState
    rw [towerHandoff_pre_eq 0]
    exact towerReach_4_to_6 0
  | succ k' =>
    change Reach (towerProc (k' + 1)) (towerHandoff k').postState (towerHandoff (k' + 1)).preState
    rw [towerHandoff_post_eq k', towerHandoff_pre_eq (k' + 1)]
    exact towerReach_4_to_6 (k' + 1)

/-- Concrete `0`-axiom growing-catalog chain whose stages and handoffs are built via
`discoveredStage` / `discoveredHandoff` (`history_probe_discovers_stage_refinement`). -/
def growingCatalogChain : OpenCatalogChain.{0} where
  stage := towerStage
  init0 := (fun _ => 4, 1)
  K₀ := towerInv 0
  cert₀ := towerCert 0
  init0_in_K₀ := ⟨Nat.le_refl 1, fun _ => Nat.le_refl 4⟩
  handoff := towerHandoff
  handoff_reach := tower_handoff_reach

/-- **Escaping Every Fixed Finite Bound (`open_catalog_escapes_every_fixed_finite_bound`):**
The endogenous growing-catalog tower `growingCatalogChain`:
1. Is eternally viable in `Viability.Kernel (chainProcess growingCatalogChain)
   (chainFullGuard growingCatalogChain)` from `⟨0, growingCatalogChain.init0⟩`;
2. For **every** fixed finite bound `N : Nat`, reaches a viable stage `k` (at `k = N`) whose
   discovered distinct sites and shared-cap constraints both strictly exceed `N`, and whose
   site catalog cannot injectively map into ANY `N`-element global catalog (`Kernel.FiniteCounting`). -/
theorem open_catalog_escapes_every_fixed_finite_bound :
    Viability.Kernel (chainProcess growingCatalogChain)
      (chainFullGuard growingCatalogChain) ⟨0, growingCatalogChain.init0⟩ ∧
    ∀ N : Nat, ∃ k st,
      Reach (chainProcess growingCatalogChain) ⟨0, growingCatalogChain.init0⟩ ⟨k, st⟩ ∧
      chainFullGuard growingCatalogChain ⟨k, st⟩ ∧
      N < (growingCatalogChain.stage k).sites.length ∧
      N < (growingCatalogChain.stage k).sharedCaps.length ∧
      ∀ {β : Type} (globalCatalog : List β), globalCatalog.length ≤ N →
        ∀ f : (growingCatalogChain.stage k).Site → β,
          (∀ s₁ s₂, s₁ ∈ (growingCatalogChain.stage k).sites →
            s₂ ∈ (growingCatalogChain.stage k).sites → f s₁ = f s₂ → s₁ = s₂) →
          (∀ s, s ∈ (growingCatalogChain.stage k).sites → f s ∈ globalCatalog) →
          False := by
  have hKern := endogenous_open_catalog_viable_chain growingCatalogChain
  refine ⟨hKern, fun N => ?_⟩
  refine ⟨N, stageInit growingCatalogChain N, chain_reaches_stage growingCatalogChain N,
    hKern _ (chain_reaches_stage growingCatalogChain N), ?_, ?_, ?_⟩
  · show N < (towerSites N).length
    rw [towerSites_length N]
    exact Nat.lt_succ_self N
  · show N < (towerSpec N).sharedCaps.length
    rw [towerSpec_length N]
    exact Nat.lt_succ_self N
  · intro β globalCatalog hLen f hInj hCov
    have hShort : globalCatalog.length < (growingCatalogChain.stage N).sites.length := by
      show globalCatalog.length < (towerSites N).length
      rw [towerSites_length N]
      exact Nat.lt_of_le_of_lt hLen (Nat.lt_succ_self N)
    exact Kernel.FiniteCounting.no_injective_into_shorter_list
      (growingCatalogChain.stage N).sites_distinct f hCov hInj hShort

/-- **Non-Redundant Shared-Cap Witness (`towerBank_sharedCap_strictly_tighter`):**
At every transition stage `k + 1` of `growingCatalogChain`, the newly added coupling
`([TowerSite.prev (latestSite k), TowerSite.fresh], 1)` is genuinely tighter than per-site
capacities (`siteCap = 1`): the conflicting pair `[TowerSite.prev (latestSite k), TowerSite.fresh]`
passes `BatchFitsSites`, yet fails `MultiResourceAdmits (towerBank (k + 1))`,
`DiscoveredCapSafe (towerSpec (k + 1))`, and `jointLoadProbe`; meanwhile `[TowerSite.fresh]`
passes all three. -/
theorem towerBank_sharedCap_strictly_tighter (k : Nat) :
    let conflict : List (TowerSite (k + 1)) := [TowerSite.prev (latestSite k), TowerSite.fresh]
    let admissible : List (TowerSite (k + 1)) := [TowerSite.fresh]
    BatchFitsSites (eqTowerSite (k + 1)) id conflict (towerBank (k + 1)).siteCap ∧
    ¬ MultiResourceAdmits (towerBank (k + 1)) (handleLoadAt (eqTowerSite (k + 1)) id conflict) ∧
    ¬ DiscoveredCapSafe (towerSpec (k + 1)) (handleLoadAt (eqTowerSite (k + 1)) id conflict) ∧
    jointLoadProbe (eqTowerSite (k + 1)) (towerBank (k + 1)) id conflict = false ∧
    MultiResourceAdmits (towerBank (k + 1)) (handleLoadAt (eqTowerSite (k + 1)) id admissible) ∧
    DiscoveredCapSafe (towerSpec (k + 1)) (handleLoadAt (eqTowerSite (k + 1)) id admissible) ∧
    jointLoadProbe (eqTowerSite (k + 1)) (towerBank (k + 1)) id admissible = true := by
  intro conflict admissible
  have hFitsConflict : BatchFitsSites (eqTowerSite (k + 1)) id conflict
      (towerBank (k + 1)).siteCap := by
    intro h _
    show handleLoadAt (eqTowerSite (k + 1)) id conflict h ≤ 1
    unfold handleLoadAt
    dsimp only [conflict, List.foldr, id]
    cases hb₁ : eqTowerSite (k + 1) (TowerSite.prev (latestSite k)) h with
    | true =>
      have hEq : TowerSite.prev (latestSite k) = h := (eqTowerSite_iff (k + 1) _ _).mp hb₁
      have hb₂ : eqTowerSite (k + 1) TowerSite.fresh h = false := by
        rw [← hEq]
        rfl
      rw [hb₂]
      exact Nat.le_refl 1
    | false =>
      cases eqTowerSite (k + 1) TowerSite.fresh h <;> exact Nat.le_of_ble_eq_true rfl
  have hBindMem : ([TowerSite.prev (latestSite k), TowerSite.fresh], 1) ∈ (towerBank (k + 1)).poolList :=
    ListTests.mem_append_iff.mpr (.inr (.head _))
  have hLoadPrev : handleLoadAt (eqTowerSite (k + 1)) id conflict (TowerSite.prev (latestSite k)) = 1 := by
    show cond (eqTowerSite (k + 1) (TowerSite.prev (latestSite k)) (TowerSite.prev (latestSite k)))
        (cond (eqTowerSite (k + 1) TowerSite.fresh (TowerSite.prev (latestSite k))) 1 0 + 1)
        (cond (eqTowerSite (k + 1) TowerSite.fresh (TowerSite.prev (latestSite k))) 1 0) = 1
    have hSelf : eqTowerSite (k + 1) (TowerSite.prev (latestSite k)) (TowerSite.prev (latestSite k)) = true :=
      (eqTowerSite_iff (k + 1) _ _).mpr rfl
    rw [hSelf]
    rfl
  have hLoadFresh : handleLoadAt (eqTowerSite (k + 1)) id conflict TowerSite.fresh = 1 := by
    show cond (eqTowerSite (k + 1) (TowerSite.prev (latestSite k)) TowerSite.fresh)
        (cond (eqTowerSite (k + 1) TowerSite.fresh TowerSite.fresh) 1 0 + 1)
        (cond (eqTowerSite (k + 1) TowerSite.fresh TowerSite.fresh) 1 0) = 1
    rfl
  have hSumTwo : sumSitesLoad ([TowerSite.prev (latestSite k), TowerSite.fresh])
      (handleLoadAt (eqTowerSite (k + 1)) id conflict) = 2 := by
    show handleLoadAt (eqTowerSite (k + 1)) id conflict (TowerSite.prev (latestSite k)) +
      (handleLoadAt (eqTowerSite (k + 1)) id conflict TowerSite.fresh + 0) = 2
    rw [hLoadPrev, hLoadFresh]
  have hNotAdm : ¬ MultiResourceAdmits (towerBank (k + 1))
      (handleLoadAt (eqTowerSite (k + 1)) id conflict) := by
    intro hAdm
    have hPool := hAdm.2 ([TowerSite.prev (latestSite k), TowerSite.fresh], 1) hBindMem
    change sumSitesLoad ([TowerSite.prev (latestSite k), TowerSite.fresh])
      (handleLoadAt (eqTowerSite (k + 1)) id conflict) ≤ 1 at hPool
    rw [hSumTwo] at hPool
    exact absurd hPool (by decide)
  have hNotSpec : ¬ DiscoveredCapSafe (towerSpec (k + 1))
      (handleLoadAt (eqTowerSite (k + 1)) id conflict) := by
    intro hSafe
    exact hNotAdm ((jointCapSpec_sound_and_complete (towerBank (k + 1)) (towerSpec (k + 1))
      (fun _ => rfl) (fun _ mp => mp) (fun sc msc => ⟨sc, msc, rfl⟩) _).mp hSafe)
  have hProbeFalse : jointLoadProbe (eqTowerSite (k + 1)) (towerBank (k + 1)) id conflict = false := by
    cases hb : jointLoadProbe (eqTowerSite (k + 1)) (towerBank (k + 1)) id conflict with
    | false => rfl
    | true =>
      exact absurd ((jointLoadProbe_true_iff_multiResourceAdmits (eqTowerSite_iff (k + 1))
        (towerBank (k + 1)) id conflict).mp hb) hNotAdm
  have hProbeTrue : jointLoadProbe (eqTowerSite (k + 1)) (towerBank (k + 1)) id admissible = true :=
    (towerProbeInput k).joint_probe_ok
  have hAdmGood : MultiResourceAdmits (towerBank (k + 1))
      (handleLoadAt (eqTowerSite (k + 1)) id admissible) :=
    (jointLoadProbe_true_iff_multiResourceAdmits (eqTowerSite_iff (k + 1))
      (towerBank (k + 1)) id admissible).mp hProbeTrue
  have hSpecGood : DiscoveredCapSafe (towerSpec (k + 1))
      (handleLoadAt (eqTowerSite (k + 1)) id admissible) :=
    (jointCapSpec_sound_and_complete (towerBank (k + 1)) (towerSpec (k + 1))
      (fun _ => rfl) (fun _ mp => mp) (fun sc msc => ⟨sc, msc, rfl⟩) _).mpr hAdmGood
  exact ⟨hFitsConflict, hNotAdm, hNotSpec, hProbeFalse, hAdmGood, hSpecGood, hProbeTrue⟩

/-! ## Part 3: Obstruction Walls (Modal/Overdraft, Lawvere Diagonal, and Multi-Resource Indistinguishability) -/

/-! ### Part 3a: Unprobeable Coupling & Immediate Overdraft Wall -/

/-- **Unprobeable Coupling Refutation (`unprobeable_coupling_refutes_exact_history_policy`):**
Direct application of `Kernel.Modal.agree_refutes_closed_cert`: whenever two arriving substrate
configurations `u₁, u₂` produce identical probe observations (`probeObs u₁ = probeObs u₂`) while
`Viable u₁` and `¬ Viable u₂`, no `probeObs`-reading policy or `Agree`-closed certificate can be
**both sound and complete** (a conservative policy may still preserve soundness by declining `u₁`). -/
theorem unprobeable_coupling_refutes_exact_history_policy {U : Type u} {Q : Type v}
    (probeObs : U → Q) (Viable : U → Prop)
    {u₁ u₂ : U} (hSameObs : probeObs u₁ = probeObs u₂)
    (hYes : Viable u₁) (hNo : ¬ Viable u₂)
    (policy : Q → Bool) :
    policy (probeObs u₁) = policy (probeObs u₂) ∧
    ((∀ u, policy (probeObs u) = true → Viable u) → policy (probeObs u₁) ≠ true) ∧
    ((∀ u, Viable u → policy (probeObs u) = true) → policy (probeObs u₂) = true) ∧
    ¬ ((∀ u, Viable u → policy (probeObs u) = true) ∧
       (∀ u, policy (probeObs u) = true → Viable u)) ∧
    ∀ cert : U → Prop, Kernel.Modal.Closed (fun a b => probeObs a = probeObs b) cert →
      ((∀ u, cert u → Viable u) → ¬ cert u₁) ∧
      ((∀ u, Viable u → cert u) → cert u₂) ∧
      ¬ ((∀ u, Viable u → cert u) ∧ (∀ u, cert u → Viable u)) := by
  let Agree : U → U → Prop := fun a b => probeObs a = probeObs b
  let polCert : U → Prop := fun u => policy (probeObs u) = true
  have hPolClosed : Kernel.Modal.Closed Agree polCert := by
    intro a ha b hEq
    change policy (probeObs b) = true
    rw [← hEq]
    exact ha
  have hRefPol := Kernel.Modal.agree_refutes_closed_cert (Agree := Agree) (PropU := Viable)
    hSameObs hYes hNo polCert hPolClosed
  refine ⟨congrArg policy hSameObs, hRefPol.1, hRefPol.2.1, hRefPol.2.2, ?_⟩
  intro cert hClosed
  exact Kernel.Modal.agree_refutes_closed_cert (PropU := Viable) hSameObs hYes hNo cert hClosed

/-- **Immediate Overdraft Wall (`immediate_overdraft_blocks_handoff`):**
Whenever `probeDraw s₀ + switchDraw s₀` exceeds remaining headroom above `S₀.floor s₀` at
`preState = st₀`, no **immediate** `CatalogHandoff` exists from `(S₀, st₀)` with those draws, and
(for positive floor `0 < S₀.floor s₀`) any post-handoff state whose reserve drops to
`S₀.reserve st₀ s₀ - (probeDraw s₀ + switchDraw s₀)` breaks `S₁.guard` under any anchored
refinement. (Waiting and replenishing reserve before handoff can still succeed, as
`growingCatalogChain` illustrates via `towerReach_4_to_6`.) -/
theorem immediate_overdraft_blocks_handoff {S₀ S₁ : OpenCatalogStage.{u}}
    (st₀ : S₀.State) (s₀ : S₀.Site) (probeDraw switchDraw : S₀.Site → Nat)
    (hOverdraft : S₀.reserve st₀ s₀ < S₀.floor s₀ + (probeDraw s₀ + switchDraw s₀)) :
    (∀ h : CatalogHandoff S₀ S₁,
      h.preState = st₀ → h.probeDraw = probeDraw → h.switchDraw = switchDraw → False) ∧
    (0 < S₀.floor s₀ →
      ∀ (r : CatalogRefinement S₀ S₁) (st₁ : S₁.State),
        S₁.reserve st₁ (r.embedSite s₀) ≤ S₀.reserve st₀ s₀ - (probeDraw s₀ + switchDraw s₀) →
        ¬ S₁.guard st₁) := by
  refine ⟨fun h hPre hProbe hSwitch => ?_, fun hPosFloor r st₁ hResBound hGuard => ?_⟩
  · have hCov := h.headroom_covered s₀
    rw [hPre, hProbe, hSwitch] at hCov
    exact Nat.not_le_of_gt hOverdraft hCov
  · have hFloor := Nat.le_trans (r.anchor_floor s₀)
      (S₁.guard_floor st₁ (r.embedSite s₀) hGuard)
    have hSubLt : S₀.reserve st₀ s₀ - (probeDraw s₀ + switchDraw s₀) < S₀.floor s₀ := by
      cases Nat.lt_or_ge (S₀.reserve st₀ s₀) (probeDraw s₀ + switchDraw s₀) with
      | inl hLt =>
        have hZero : S₀.reserve st₀ s₀ - (probeDraw s₀ + switchDraw s₀) = 0 :=
          sub_eq_zero_of_le (Nat.le_of_lt hLt)
        rw [hZero]
        exact hPosFloor
      | inr hGe =>
        have hAddLt : (S₀.reserve st₀ s₀ - (probeDraw s₀ + switchDraw s₀)) +
            (probeDraw s₀ + switchDraw s₀) < S₀.floor s₀ + (probeDraw s₀ + switchDraw s₀) := by
          rw [Nat.add_comm (S₀.reserve st₀ s₀ - (probeDraw s₀ + switchDraw s₀)) _,
            Naturals.add_sub_of_le hGe]
          exact hOverdraft
        exact Nat.lt_of_add_lt_add_right hAddLt
    exact Nat.not_le_of_gt hSubLt (Nat.le_trans hFloor hResBound)

/-- **Combined Obstruction Wall (`unprobeable_or_immediate_overdraft_wall`):**
Under either failure hypothesis:
- (a) an arriving coupling `u₂` agrees with a viable `u₁` on `probeObs` while violating `Viable`:
  by `Kernel.Modal.agree_refutes_closed_cert`, NO `probeObs`-closed certificate is both sound and
  complete (conservative policies that decline ambiguous inputs can still remain sound);
- (b) `probeDraw + switchDraw` exceeds remaining headroom above `S₀.floor` at `(S₀, st₀)`:
  NO immediate `CatalogHandoff` exists from `(S₀, st₀)` with those draws (replenishing first can
  still recover viability). -/
theorem unprobeable_or_immediate_overdraft_wall
    {U : Type u} {Q : Type v} (probeObs : U → Q) (Viable : U → Prop)
    {S₀ S₁ : OpenCatalogStage.{u}} (st₀ : S₀.State) (s₀ : S₀.Site)
    (probeDraw switchDraw : S₀.Site → Nat)
    (hFail : (∃ u₁ u₂ : U, probeObs u₁ = probeObs u₂ ∧ Viable u₁ ∧ ¬ Viable u₂) ∨
      S₀.reserve st₀ s₀ < S₀.floor s₀ + (probeDraw s₀ + switchDraw s₀)) :
    (∃ u₁ u₂ : U, ∀ cert : U → Prop,
      Kernel.Modal.Closed (fun a b => probeObs a = probeObs b) cert →
      ((∀ u, cert u → Viable u) → ¬ cert u₁) ∧
      ((∀ u, Viable u → cert u) → cert u₂) ∧
      ¬ ((∀ u, Viable u → cert u) ∧ (∀ u, cert u → Viable u))) ∨
    ((∀ h : CatalogHandoff S₀ S₁,
        h.preState = st₀ → h.probeDraw = probeDraw → h.switchDraw = switchDraw → False) ∧
      (0 < S₀.floor s₀ →
        ∀ (r : CatalogRefinement S₀ S₁) (st₁ : S₁.State),
          S₁.reserve st₁ (r.embedSite s₀) ≤ S₀.reserve st₀ s₀ - (probeDraw s₀ + switchDraw s₀) →
          ¬ S₁.guard st₁)) := by
  cases hFail with
  | inl hUnprobeable =>
    obtain ⟨u₁, u₂, hObsEq, hYes, hNo⟩ := hUnprobeable
    refine .inl ⟨u₁, u₂, fun cert hClosed => ?_⟩
    exact Kernel.Modal.agree_refutes_closed_cert (PropU := Viable)
      hObsEq hYes hNo cert hClosed
  | inr hOverdraft =>
    exact .inr (immediate_overdraft_blocks_handoff st₀ s₀ probeDraw switchDraw hOverdraft)

/-- Concrete witness instantiating both obstruction arms on `DynamicSiteCapDiscovery`'s
`bankIndep` vs `bankShared` (no `≤ 2`-probe-closed certificate is both sound and complete) and on
`towerStage0` at reserve `4` (`probeDraw + switchDraw = 2` blocks immediate handoff; waiting via
`towerReach_4_to_6` replenishes to `6` and succeeds). -/
theorem unprobeable_shared_cap_or_immediate_overdraft_witness :
    (∀ C : MultiResourceBank DynSite Unit → Bool,
      (∀ b₁ b₂, (∀ hs : List DynHandle, hs.length ≤ 2 →
        jointLoadProbe eqDynSite b₁ routeStatic3 hs =
        jointLoadProbe eqDynSite b₂ routeStatic3 hs) → C b₁ = C b₂) →
      C bankIndep = C bankShared ∧
      MultiResourceAdmits bankIndep (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux]) ∧
      ¬ MultiResourceAdmits bankShared (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux]) ∧
      ∀ cert : MultiResourceBank DynSite Unit → Prop,
        Kernel.Modal.Closed
          (fun b₁ b₂ => ∀ hs : List DynHandle, hs.length ≤ 2 →
            jointLoadProbe eqDynSite b₁ routeStatic3 hs =
            jointLoadProbe eqDynSite b₂ routeStatic3 hs) cert →
        ¬ ((∀ b, MultiResourceAdmits b (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux]) →
              cert b) ∧
           (∀ b, cert b →
              MultiResourceAdmits b (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux])))) ∧
    ((∀ h : CatalogHandoff towerStage0 (towerStage 1),
        h.preState = (fun _ => 4, 1) →
        h.probeDraw = (fun _ => 1) →
        h.switchDraw = (fun _ => 1) → False) ∧
      (∀ (r : CatalogRefinement towerStage0 (towerStage 1))
          (st₁ : (towerStage 1).State),
        (towerStage 1).reserve st₁ (r.embedSite TowerSite.zero) ≤ 4 - (1 + 1) →
        ¬ (towerStage 1).guard st₁)) := by
  refine ⟨fun C hOnly2 => ?_, ?_⟩
  · have hWall := pairwise_only_probing_blind_to_shared_cap C hOnly2
    refine ⟨hWall.2.1, hWall.2.2.1, hWall.2.2.2, fun cert hClosed => ?_⟩
    exact (Kernel.Modal.agree_refutes_closed_cert
      (PropU := fun b => MultiResourceAdmits b (handleLoadAt eqDynSite routeStatic3 [.hA, .hB_new, .hAux]))
      hWall.1 hWall.2.2.1 hWall.2.2.2 cert hClosed).2.2
  · have hOv := immediate_overdraft_blocks_handoff (S₀ := towerStage0) (S₁ := towerStage 1)
      (fun _ => 4, 1) TowerSite.zero (fun _ => 1) (fun _ => 1) (by decide)
    exact ⟨hOv.1, hOv.2 (by decide)⟩

/-! ### Part 3b: Abstract Lawvere Diagonal Wall -/

/-- **Lawvere Diagonal Wall Against Any Fixed Probe Catalog (`diagonal_coupling_escapes_fixed_probe_catalog`):**
Purely via `Kernel.Diagonal.gap_unsaid`: for ANY fixed `A`-indexed probe/coupling catalog
`ψ : A → A → Bool`, the diagonal arriving coupling `Kernel.Diagonal.gap (fun b => !b) ψ`
is NOT realized by any member `a : A` of the fixed catalog. -/
theorem diagonal_coupling_escapes_fixed_probe_catalog {A : Type u} (ψ : A → A → Bool) :
    ¬ Kernel.Diagonal.Says Eq ψ (Kernel.Diagonal.gap (fun b => !b) ψ) ∧
    ∀ a : A, ∃ x : A, ψ a x ≠ Kernel.Diagonal.gap (fun b => !b) ψ x := by
  have hUnsaid : ¬ Kernel.Diagonal.Says Eq ψ (Kernel.Diagonal.gap (fun b => !b) ψ) :=
    Kernel.Diagonal.gap_unsaid Kernel.Diagonal.flip_moves ψ
  refine ⟨hUnsaid, fun a => ⟨a, fun hEq => ?_⟩⟩
  exact Kernel.Diagonal.flip_moves (ψ a a) hEq

/-- **Open Unfolding Diagonal Separation (`unfolding_diagonal_couplings_escape_finite_catalog`):**
No `L`-bounded fixed probe catalog `r : Nat → Nat → Bool` captures every stage's diagonal
arriving coupling along `Kernel.Diagonal.unfolding` (`Kernel.FiniteCounting.indexed_stock_unheld`),
and no later stage of `unfolding` returns to an earlier expressive scope (`Unfolds.never_returns`). -/
theorem unfolding_diagonal_couplings_escape_finite_catalog (L : Nat) (r : Nat → Nat → Bool) :
    (¬ ∀ n, ∃ i, i < L ∧
      ∀ x, r i x = Kernel.Diagonal.gap (fun b => !b) (Kernel.Diagonal.unfolding n) x) ∧
    (∀ n k, ¬ ∀ g, Kernel.Diagonal.Says Eq (Kernel.Diagonal.unfolding (n + 1 + k)) g →
      Kernel.Diagonal.Says Eq (Kernel.Diagonal.unfolding n) g) := by
  refine ⟨?_, fun n k => Kernel.Diagonal.unfolding_unfolds.never_returns Kernel.Diagonal.flip_moves n k⟩
  exact Kernel.FiniteCounting.indexed_stock_unheld
    (fun _ _ h => h.symm) (fun _ _ _ h1 h2 => h1.trans h2) L r
    (fun n => Kernel.Diagonal.gap (fun b => !b) (Kernel.Diagonal.unfolding n))
    (fun m n hLt hSame => by
      obtain ⟨k, hkEq⟩ := exists_eq_add_of_lt_nat hLt
      rw [hkEq, Nat.add_right_comm m k 1] at hSame
      exact Kernel.Diagonal.unfolding_unfolds.gaps_differ Kernel.Diagonal.flip_moves
        (fun _ _ _ h1 h2 => h1.trans h2) m k hSame)

/-! ### Part 3c: Physical Multi-Resource Shared-Cap Indistinguishability Obstruction -/

/-- Concrete `MultiResourceBank` escaping any bounded probe-batch list `probeCatalog`:
if every batch in `probeCatalog` has length `≤ M`, `escapingSharedBank M` (`(M + 1)`-site pool
with `poolCap = M`) gives identical `jointLoadProbe` outcomes to `unsharedNatBank` on every
batch in `probeCatalog` while rejecting the `(M + 1)`-site batch `Undecided.upto (M + 1)`.
(This is a finite multi-resource pool indistinguishability obstruction, distinct from the
Lawvere diagonal wall in Part 3b.) -/
def escapingSharedBank (M : Nat) : MultiResourceBank Nat Unit where
  siteCap _ := 1
  poolList := [()]
  poolSites _ := Undecided.upto (M + 1)
  poolCap _ := M

def eqNatBool : Nat → Nat → Bool := Nat.beq

theorem eqNatBool_iff : ∀ a b : Nat, eqNatBool a b = true ↔ a = b :=
  fun _ _ => CoreHelpers.natBeq_true_iff

def unsharedNatBank : MultiResourceBank Nat Unit where
  siteCap _ := 1
  poolList := []
  poolSites _ := []
  poolCap _ := 0

theorem sumSitesLoad_eq_zero_of_all_zero {Site : Type} (load : Site → Nat) :
    ∀ {sites : List Site}, (∀ s, s ∈ sites → load s = 0) → sumSitesLoad sites load = 0
  | [], _ => rfl
  | s :: rest, hZero => by
    show load s + sumSitesLoad rest load = 0
    rw [hZero s (.head rest), sumSitesLoad_eq_zero_of_all_zero load (fun x mx => hZero x (.tail s mx))]

theorem sumSitesLoad_cons_handleLoadAt_le {Handle Site : Type}
    {eqS : Site → Site → Bool} (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (r : Handle → Site) (h : Handle) (rest : List Handle) :
    ∀ {sites : List Site}, Distinct sites →
      sumSitesLoad sites (handleLoadAt eqS r (h :: rest)) ≤
        sumSitesLoad sites (handleLoadAt eqS r rest) + 1
  | [], _ => Nat.zero_le _
  | s :: tail, ⟨hsNotMem, hDistTail⟩ => by
    have ih := sumSitesLoad_cons_handleLoadAt_le eqS_iff r h rest hDistTail
    cases hb : eqS (r h) s with
    | false =>
      have hHead : handleLoadAt eqS r (h :: rest) s = handleLoadAt eqS r rest s := by
        show cond (eqS (r h) s) (handleLoadAt eqS r rest s + 1) (handleLoadAt eqS r rest s) =
          handleLoadAt eqS r rest s
        rw [hb]
        rfl
      show handleLoadAt eqS r (h :: rest) s + sumSitesLoad tail (handleLoadAt eqS r (h :: rest)) ≤
        handleLoadAt eqS r rest s + sumSitesLoad tail (handleLoadAt eqS r rest) + 1
      rw [hHead, Nat.add_assoc]
      exact Nat.add_le_add_left ih _
    | true =>
      have hEqS : r h = s := (eqS_iff (r h) s).mp hb
      have hHead : handleLoadAt eqS r (h :: rest) s = handleLoadAt eqS r rest s + 1 := by
        show cond (eqS (r h) s) (handleLoadAt eqS r rest s + 1) (handleLoadAt eqS r rest s) =
          handleLoadAt eqS r rest s + 1
        rw [hb]
        rfl
      have hTailEq : sumSitesLoad tail (handleLoadAt eqS r (h :: rest)) =
          sumSitesLoad tail (handleLoadAt eqS r rest) := by
        clear ih
        induction tail with
        | nil => rfl
        | cons t ts ihT =>
          have htNe : t ≠ s := fun hts => hsNotMem (hts ▸ .head ts)
          have hbf : eqS (r h) t = false := by
            cases hbt : eqS (r h) t with
            | false => rfl
            | true => exact absurd (hEqS.symm.trans ((eqS_iff (r h) t).mp hbt)).symm htNe
          have hT : handleLoadAt eqS r (h :: rest) t = handleLoadAt eqS r rest t := by
            show cond (eqS (r h) t) (handleLoadAt eqS r rest t + 1) (handleLoadAt eqS r rest t) =
              handleLoadAt eqS r rest t
            rw [hbf]
            rfl
          have hRestEq := ihT (fun hMem => hsNotMem (.tail t hMem)) hDistTail.2
          show handleLoadAt eqS r (h :: rest) t + sumSitesLoad ts (handleLoadAt eqS r (h :: rest)) =
            handleLoadAt eqS r rest t + sumSitesLoad ts (handleLoadAt eqS r rest)
          rw [hT, hRestEq]
      show handleLoadAt eqS r (h :: rest) s + sumSitesLoad tail (handleLoadAt eqS r (h :: rest)) ≤
        handleLoadAt eqS r rest s + sumSitesLoad tail (handleLoadAt eqS r rest) + 1
      rw [hHead, hTailEq, Nat.add_right_comm (handleLoadAt eqS r rest s) 1 _]
      exact Nat.le_refl _

theorem sumSitesLoad_handleLoadAt_le_length {Handle Site : Type}
    {eqS : Site → Site → Bool} (eqS_iff : ∀ a b, eqS a b = true ↔ a = b)
    (r : Handle → Site) {sites : List Site} (hDist : Distinct sites) :
    ∀ (assign : List Handle),
      sumSitesLoad sites (handleLoadAt eqS r assign) ≤ assign.length
  | [] =>
    Nat.le_of_eq (sumSitesLoad_eq_zero_of_all_zero _ (fun _ _ => rfl))
  | h :: rest =>
    Nat.le_trans (sumSitesLoad_cons_handleLoadAt_le eqS_iff r h rest hDist)
      (Nat.add_le_add_right (sumSitesLoad_handleLoadAt_le_length eqS_iff r hDist rest) 1)

theorem lt_of_mem_upto : ∀ {n k : Nat}, k ∈ Undecided.upto n → k < n
  | 0, _, mem => nomatch mem
  | n + 1, _, mem => match ListTests.mem_cons_iff.mp mem with
    | .inl same => Eq.subst (motive := fun x => x < n + 1) same.symm (Nat.lt_succ_self n)
    | .inr rest => Nat.lt_trans (lt_of_mem_upto rest) (Nat.lt_succ_self n)

theorem distinct_upto : ∀ n : Nat, Distinct (Undecided.upto n)
  | 0 => trivial
  | n + 1 => by
    show Distinct (n :: Undecided.upto n)
    exact ⟨fun hMem => Nat.lt_irrefl n (lt_of_mem_upto hMem), distinct_upto n⟩

theorem handleLoadAt_id_of_mem_distinct {α : Type} {eqA : α → α → Bool}
    (eqA_iff : ∀ a b, eqA a b = true ↔ a = b) :
    ∀ {xs : List α} {x : α}, Distinct xs → x ∈ xs → handleLoadAt eqA id xs x = 1
  | [], _, _, hMem => absurd hMem ListTests.not_mem_nil
  | a :: rest, x, ⟨haNotMem, hDistRest⟩, hMem => by
    cases hMem with
    | head =>
      have hNone : ∀ y, y ∈ rest → eqA (id y) a = false := by
        intro y my
        cases hb : eqA y a with
        | false => exact hb
        | true => exact absurd (((eqA_iff y a).mp hb) ▸ my) haNotMem
      have hZero : handleLoadAt eqA id rest a = 0 :=
        handleLoadAt_eq_zero_of_all_false eqA id a hNone
      have hTrue : eqA a a = true := (eqA_iff a a).mpr rfl
      show cond (eqA (id a) a) (handleLoadAt eqA id rest a + 1) (handleLoadAt eqA id rest a) = 1
      change cond (eqA a a) (handleLoadAt eqA id rest a + 1) (handleLoadAt eqA id rest a) = 1
      rw [hTrue, hZero]
      rfl
    | tail _ mRest =>
      have hNe : a ≠ x := fun hEq => haNotMem (hEq ▸ mRest)
      have hFalse : eqA a x = false := by
        cases hb : eqA a x with
        | false => rfl
        | true => exact absurd ((eqA_iff a x).mp hb) hNe
      have ih := handleLoadAt_id_of_mem_distinct eqA_iff hDistRest mRest
      show cond (eqA (id a) x) (handleLoadAt eqA id rest x + 1) (handleLoadAt eqA id rest x) = 1
      dsimp only [id]
      rw [hFalse, ih]
      rfl

theorem sumSitesLoad_handleLoadAt_self_distinct {α : Type} {eqA : α → α → Bool}
    (eqA_iff : ∀ a b, eqA a b = true ↔ a = b) (xs : List α) (hDist : Distinct xs) :
    ∀ sub : List α, (∀ x, x ∈ sub → x ∈ xs) →
      sumSitesLoad sub (handleLoadAt eqA id xs) = sub.length
  | [], _ => rfl
  | x :: rest, hSub => by
    have h1 := handleLoadAt_id_of_mem_distinct eqA_iff hDist (hSub x (.head rest))
    have hRest := sumSitesLoad_handleLoadAt_self_distinct eqA_iff xs hDist rest
      (fun y my => hSub y (.tail x my))
    show handleLoadAt eqA id xs x + sumSitesLoad rest (handleLoadAt eqA id xs) = rest.length + 1
    rw [h1, hRest, Nat.add_comm]

/-- **Concrete Shared-Cap Indistinguishability Against Any Finite Probe Catalog
(`finite_probe_catalog_escaped_by_shared_cap`):**
For any finite list of probe batches `probeCatalog : List (List Nat)` (with max batch size `M`),
`escapingSharedBank M` gives identical `jointLoadProbe` outcomes to `unsharedNatBank` on every
batch in `probeCatalog` (both fail any repeated-handle batch at `siteCap = 1` and agree on all
batches of length `≤ M`), while rejecting the `(M + 1)`-site batch `Undecided.upto (M + 1)` that
`unsharedNatBank` admits. -/
theorem finite_probe_catalog_escaped_by_shared_cap (probeCatalog : List (List Nat)) :
    let M := probeCatalog.foldr (fun hs acc => CoreHelpers.natMax hs.length acc) 0
    (∀ hs, hs ∈ probeCatalog →
      jointLoadProbe eqNatBool unsharedNatBank id hs =
      jointLoadProbe eqNatBool (escapingSharedBank M) id hs) ∧
    MultiResourceAdmits unsharedNatBank
      (handleLoadAt eqNatBool id (Undecided.upto (M + 1))) ∧
    ¬ MultiResourceAdmits (escapingSharedBank M)
      (handleLoadAt eqNatBool id (Undecided.upto (M + 1))) := by
  intro M
  refine ⟨fun hs mhs => ?_, ?_, ?_⟩
  · have hLen : hs.length ≤ M := le_foldr_natMax_length probeCatalog hs mhs
    have hSum : sumSitesLoad (Undecided.upto (M + 1)) (handleLoadAt eqNatBool id hs) ≤ M :=
      Nat.le_trans (sumSitesLoad_handleLoadAt_le_length eqNatBool_iff id (distinct_upto (M + 1)) hs)
        hLen
    have hBle : Nat.ble (sumSitesLoad (Undecided.upto (M + 1))
        (handleLoadAt eqNatBool id hs)) M = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr hSum
    show (hs.all (fun h => Nat.ble (handleLoadAt eqNatBool id hs h) 1) && true) =
      (hs.all (fun h => Nat.ble (handleLoadAt eqNatBool id hs h) 1) &&
        (Nat.ble (sumSitesLoad (Undecided.upto (M + 1))
          (handleLoadAt eqNatBool id hs)) M && true))
    rw [hBle]
    rfl
  · refine ⟨fun s => ?_, fun _ mp => absurd mp ListTests.not_mem_nil⟩
    cases Nat.decLe (s + 1) (M + 1) with
    | isTrue hsLt =>
      have hMem : s ∈ Undecided.upto (M + 1) := Undecided.mem_upto hsLt
      rw [handleLoadAt_id_of_mem_distinct eqNatBool_iff (distinct_upto (M + 1)) hMem]
      exact Nat.le_refl 1
    | isFalse hsNot =>
      have hNone : ∀ y, y ∈ Undecided.upto (M + 1) → eqNatBool (id y) s = false := by
        intro y my
        cases hb : eqNatBool y s with
        | false => exact hb
        | true =>
          have hEq : y = s := (eqNatBool_iff y s).mp hb
          exact absurd (hEq ▸ lt_of_mem_upto my) hsNot
      rw [handleLoadAt_eq_zero_of_all_false eqNatBool id s hNone]
      exact Nat.zero_le 1
  · intro hAdm
    have hPool := hAdm.2 () (.head _)
    have hSum : sumSitesLoad (Undecided.upto (M + 1))
        (handleLoadAt eqNatBool id (Undecided.upto (M + 1))) = M + 1 := by
      rw [sumSitesLoad_handleLoadAt_self_distinct eqNatBool_iff _ (distinct_upto (M + 1)) _
        (fun _ mx => mx)]
      exact Kernel.FiniteCounting.upto_length (M + 1)
    change sumSitesLoad (Undecided.upto (M + 1))
      (handleLoadAt eqNatBool id (Undecided.upto (M + 1))) ≤ M at hPool
    rw [hSum] at hPool
    exact Nat.not_succ_le_self M hPool

end OpenSiteCapDiscovery

end Becoming
