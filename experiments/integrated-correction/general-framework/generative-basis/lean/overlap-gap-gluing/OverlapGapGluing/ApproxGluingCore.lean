import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.OplaxHistory
import OverlapGapGluing.LocalGlobalGluing
import OverlapGapGluing.OverlapGapCore
import ScaleRenormalization.RenormalizationCore

/-!
# Approximate Local–Global Gluing, Oplax RG Core, and Dynamic Plaquette Holonomy
(`OverlapGapGluing.ApproxGluingCore`)

Pure `0`-axiom, `Init`-only L1 core (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0`
`Quot.sound`, `0` `Mathlib` imports) extending `LocalGlobalGluing` and `OverlapGapCore` with:

1. **Approximate Gluing & Defect Allowances (`netDefect`, `ApproxGlobalSection`,
   `HasApproxGlobalSection`):**
   Exact local-to-global gluing corresponds to zero violated contexts
   (`approxGluing_zero_defect_iff_allowed`, `approxGluing_exact_section_iff_zero_defect`).
   On parity systems, every contradicting selection forces positive defect
   (`approxGluing_parity_contradiction_defect_pos`), and `m` disjoint contradicting blocks force
   defect at least `m` (`approxGluing_disjoint_contradiction_blocks_lower`), while the 3-context odd
   parity cycle separates exact gluing from `slack = 1` approximate gluing
   (`approxGluing_exact_vs_slack_one_separation`).
2. **Oplax RG Defect Envelopes & `CutAt` Horizons (`oplaxNatEnvelope`, `approxGluing_cutAt_horizon`):**
   Recursive discrete RG defect envelope `d (n + 1) ≤ amp * d n + inj`
   (`oplaxNatEnvelope_step_bound`), exact linear growth at marginal `amp = 1`
   (`oplaxNatEnvelope_marginal_eq`), `Becoming.Kernel.FiniteCounting.CutAt` turnaround-window
   impossibility once cumulative defect crosses `cap`, and `ApproxRGMorphism` bridging
   `ScaleRenormalization.RenormalizationCore.RGMorphism` / `ExactLifting` with `Becoming.OplaxHistory.chi`.
3. **Dynamic Plaquette Holonomy Transitions (`PlaquetteEdges`, `plaquetteHolonomy`,
   `gaugeFlipCorner`, `togglePlaquetteEdge`):**
   Vertex gauge flips preserve 4-cycle plaquette holonomy
   (`plaquetteHolonomy_gauge_corner_invariant`), single-edge toggles flip it
   (`plaquetteHolonomy_toggle_edge_flips`), local 3-edge marginals split flat vs. twisted
   plaquette holonomy (`plaquetteWalk_marginal_blind_to_holonomy`), and step-bounded holonomy
   walks inherit the `OverlapGapCore` intermediate-value trap (`plaquetteWalk_step_stable_hits_gap`).
4. **Multi-Observer QRF Approximate Gluing Core (`ObserverFrameNet`, `qrfPairwiseDefectCount`):**
   Zero pairwise defect characterizes compatible observer frames
   (`qrfCore_zero_defect_iff_all_compat`), while twisted 3-observer cycles split single-observer
   marginal summaries (`qrfCore_single_observer_marginal_fiber_split`), composing cleanly
   underneath `MultiObserverQRFGluing` (`PF1`) without `Mathlib`.

What is not proved here: real-valued geometric convergence (`0 ≤ α < 1`), real `log` conservation,
and empirical correspondence on physical or neural systems (`AGENTS.md` Rule 2).
-/

namespace OverlapGapGluing.ApproxGluingCore

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open Becoming.OplaxHistory
open OverlapGapGluing
open ScaleRenormalization.RenormalizationCore

/-! ## 1. Approximate Local-to-Global Gluing & Defect Allowances -/

/-- Number of contexts in `net` violated by candidate global assignment `g`. -/
def netDefect {K C : Type} (net : LocalContextNet K C) (g : C → Bool) : Nat :=
  countWhere net.contexts (fun k => !net.localAllowed k g)

/-- Structural equality of `countWhere` over `l₁ ++ l₂`. -/
theorem approxGluing_countWhere_append {α : Type} (p : α → Bool) :
    ∀ l₁ l₂ : List α, countWhere (l₁ ++ l₂) p = countWhere l₁ p + countWhere l₂ p
  | [], l₂ => (Nat.zero_add (countWhere l₂ p)).symm
  | a :: l₁, l₂ =>
    show countWhere (l₁ ++ l₂) p + bit (p a) = (countWhere l₁ p + bit (p a)) + countWhere l₂ p from
      (congrArg (· + bit (p a)) (approxGluing_countWhere_append p l₁ l₂)).trans
        (Nat.add_right_comm (countWhere l₁ p) (countWhere l₂ p) (bit (p a)))

/-- A `countWhere` sum is zero iff the test is `false` on every listed element. -/
theorem approxGluing_countWhere_zero_iff {α : Type} (p : α → Bool) :
    ∀ l : List α, countWhere l p = 0 ↔ ∀ x, x ∈ l → p x = false
  | [] => ⟨(fun _ _ hm => nomatch hm), (fun _ => rfl)⟩
  | a :: l =>
    ⟨fun h x hx =>
      have hL : countWhere l p = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h))
      have hB : bit (p a) = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h))
      have hpa : p a = false := match p a, hB with
        | false, _ => rfl
        | true, hb => absurd hb (Becoming.Naturals.succ_ne_zero 0)
      match Becoming.mem_cons_cases hx with
      | .inl hEq => Eq.subst (motive := fun y => p y = false) hEq.symm hpa
      | .inr hIn => (approxGluing_countWhere_zero_iff p l).mp hL x hIn,
     fun hAll =>
      Becoming.Naturals.add_congr
        ((approxGluing_countWhere_zero_iff p l).mpr (fun x hx => hAll x (List.Mem.tail a hx)))
        (congrArg bit (hAll a (List.Mem.head l)))⟩

/-- Some element of `l` passes `p` whenever `1 ≤ countWhere l p`. -/
theorem approxGluing_exists_of_one_le_countWhere {α : Type} (p : α → Bool) :
    ∀ l : List α, 1 ≤ countWhere l p → ∃ x, x ∈ l ∧ p x = true
  | [], h => absurd h (Nat.not_lt_zero 0)
  | a :: l, h =>
    match hpa : p a with
    | true => ⟨a, List.Mem.head l, hpa⟩
    | false =>
      have h0 : bit (p a) = 0 := congrArg bit hpa
      have hRest : 1 ≤ countWhere l p :=
        Nat.le_trans h (Nat.le_of_eq (congrArg (countWhere l p + ·) h0))
      match approxGluing_exists_of_one_le_countWhere p l hRest with
      | ⟨x, hx, hp⟩ => ⟨x, List.Mem.tail a hx, hp⟩

/-- At least `1` element passes `p` whenever some listed element passes `p`. -/
theorem approxGluing_one_le_countWhere_of_mem {α : Type} (p : α → Bool) :
    ∀ {l : List α} {x : α}, x ∈ l → p x = true → 1 ≤ countWhere l p
  | [], _, hm, _ => nomatch hm
  | a :: _, _, hm, hp =>
    match Becoming.mem_cons_cases hm with
    | .inl hEq =>
      have hpa : p a = true := Eq.subst (motive := fun y => p y = true) hEq hp
      Nat.le_trans (Nat.le_of_eq (congrArg bit hpa).symm) (Nat.le_add_left _ _)
    | .inr hIn =>
      Nat.le_trans (approxGluing_one_le_countWhere_of_mem p hIn hp) (Nat.le_add_right _ _)

/-- Zero defect is equivalent to every listed context allowing `g`. -/
theorem approxGluing_zero_defect_iff_allowed {K C : Type} (net : LocalContextNet K C)
    (g : C → Bool) :
    netDefect net g = 0 ↔ ∀ k, k ∈ net.contexts → net.localAllowed k g = true :=
  ⟨fun h k hk =>
     have hNot : (!net.localAllowed k g) = false :=
       (approxGluing_countWhere_zero_iff (fun k => !net.localAllowed k g) net.contexts).mp h k hk
     match net.localAllowed k g, hNot with
     | true, _ => rfl
     | false, hf => Bool.noConfusion hf,
   fun h =>
     (approxGluing_countWhere_zero_iff (fun k => !net.localAllowed k g) net.contexts).mpr
       (fun k hk => congrArg not (h k hk))⟩

/-- A `LocalContextNet` has an exact global section iff some assignment has defect `0`. -/
theorem approxGluing_exact_section_iff_zero_defect {K C : Type} (net : LocalContextNet K C) :
    net.HasGlobalSection ↔ ∃ g : C → Bool, netDefect net g = 0 :=
  ⟨fun ⟨g, hg⟩ => ⟨g, (approxGluing_zero_defect_iff_allowed net g).mpr hg⟩,
   fun ⟨g, hg⟩ => ⟨g, (approxGluing_zero_defect_iff_allowed net g).mp hg⟩⟩

/-- Approximate global section: `g` violates at most `slack` contexts in `net`. -/
def ApproxGlobalSection {K C : Type} (net : LocalContextNet K C) (slack : Nat)
    (g : C → Bool) : Prop :=
  netDefect net g ≤ slack

/-- Existence of an approximate global section within `slack`. -/
def HasApproxGlobalSection {K C : Type} (net : LocalContextNet K C) (slack : Nat) : Prop :=
  ∃ g : C → Bool, ApproxGlobalSection net slack g

/-- Monotonicity of approximate gluing in the defect allowance `slack`. -/
theorem approxGluing_monotone_slack {K C : Type} (net : LocalContextNet K C)
    {slack slack' : Nat} (hle : slack ≤ slack') (h : HasApproxGlobalSection net slack) :
    HasApproxGlobalSection net slack' :=
  match h with
  | ⟨g, hg⟩ => ⟨g, Nat.le_trans hg hle⟩

/-- On a `Distinct` sublist `xs` contained in `ys`, `countWhere xs p ≤ countWhere ys p`. -/
theorem approxGluing_countWhere_le_sublist_distinct {α : Type} (p : α → Bool)
    {xs ys : List α} (hDist : Becoming.Distinct xs) (hSub : ∀ a, a ∈ xs → a ∈ ys) :
    countWhere xs p ≤ countWhere ys p :=
  have h1 : countWhere xs p = (pick xs p).length := countWhere_eq_pick_length p xs
  have h2 : countWhere ys p = (pick ys p).length := countWhere_eq_pick_length p ys
  have hPickDist : Becoming.Distinct (pick xs p) := distinct_pick p hDist
  have hMem : ∀ a, a ∈ pick xs p → a ∈ pick ys p := fun a ha =>
    let rec mem_pick_of : ∀ {l : List α}, a ∈ l → p a = true → a ∈ pick l p
      | [], hm, _ => nomatch hm
      | b :: l, hm, hp =>
        match Becoming.mem_cons_cases hm with
        | .inl hEq =>
          have hpb : p b = true := Eq.subst (motive := fun y => p y = true) hEq hp
          show a ∈ bif p b then b :: pick l p else pick l p from
            Eq.subst (motive := fun t => a ∈ cond t (b :: pick l p) (pick l p)) hpb.symm
              (Eq.subst (motive := fun y => y ∈ b :: pick l p) hEq.symm (List.Mem.head (pick l p)))
        | .inr hIn =>
          let ih := mem_pick_of hIn hp
          show a ∈ bif p b then b :: pick l p else pick l p from
            match p b with
            | true => List.Mem.tail b ih
            | false => ih
    mem_pick_of (hSub a (mem_pick ha).1) (mem_pick ha).2
  Nat.le_trans (Nat.le_of_eq h1)
    (Nat.le_trans
      (Becoming.length_le_of_matched (S := fun a b => a = b) hPickDist
        (fun a ha => ⟨a, hMem a ha, rfl⟩)
        (fun _ _ _ _ _ he1 he2 => he1.trans he2.symm))
      (Nat.le_of_eq h2.symm))

/-- Every assignment leaves at least `1` context violated in any parity system containing a
contradicting selection `ks ⊆ all`. -/
theorem approxGluing_parity_contradiction_defect_pos {K C : Type}
    (S : Becoming.ParitySystem K C) (all : List K) {ks : List K}
    (hSub : ∀ k, k ∈ ks → k ∈ all) (hContra : S.Contradicts ks) (g : C → Bool) :
    1 ≤ netDefect (parityContextNet S all) g :=
  match Becoming.ParitySystem.unmet_of_contradicts hContra g with
  | ⟨k, hMem, hUnmet⟩ =>
    have hMetFalse : S.met k g = false :=
      Becoming.ListTests.false_iff_not.mpr fun hMet =>
        hUnmet ((parity_met_iff_support S k g).mp hMet)
    approxGluing_one_le_countWhere_of_mem (fun k => !S.met k g)
      (hSub k hMem) (congrArg not hMetFalse)

/-- Summing over a list of blocks each contributing at least `1` violation gives at least
`blocks.length` total violations over `blocks.flatten`. -/
theorem approxGluing_flatten_defect_ge_blocks {α : Type} (p : α → Bool) :
    ∀ blocks : List (List α),
      (∀ b, b ∈ blocks → 1 ≤ countWhere b p) →
      blocks.length ≤ countWhere blocks.flatten p
  | [], _ => Nat.zero_le 0
  | b :: rest, hAll =>
    have hb : 1 ≤ countWhere b p := hAll b (List.Mem.head rest)
    have hr : rest.length ≤ countWhere rest.flatten p :=
      approxGluing_flatten_defect_ge_blocks p rest (fun x hx => hAll x (List.Mem.tail b hx))
    have hApp : countWhere (b ++ rest.flatten) p = countWhere b p + countWhere rest.flatten p :=
      approxGluing_countWhere_append p b rest.flatten
    Nat.le_trans (Nat.add_le_add hr hb)
      (Nat.le_trans (Nat.le_of_eq (Nat.add_comm (countWhere rest.flatten p) (countWhere b p)))
        (Nat.le_of_eq hApp.symm))

/-- **Disjoint contradiction blocks force linear defect lower bound:**
If `blocks` is a list of parity-contradicting selections whose flattened list `blocks.flatten` is
duplicate-free (`Distinct`) and contained in `all`, then every global candidate `g` violates at
least `blocks.length` contexts of `parityContextNet S all`. -/
theorem approxGluing_disjoint_contradiction_blocks_lower {K C : Type}
    (S : Becoming.ParitySystem K C) (all : List K) (blocks : List (List K))
    (hDist : Becoming.Distinct blocks.flatten)
    (hSub : ∀ k, k ∈ blocks.flatten → k ∈ all)
    (hContra : ∀ b, b ∈ blocks → S.Contradicts b) (g : C → Bool) :
    blocks.length ≤ netDefect (parityContextNet S all) g :=
  have hEach : ∀ b, b ∈ blocks → 1 ≤ countWhere b (fun k => !S.met k g) := fun b hb =>
    match Becoming.ParitySystem.unmet_of_contradicts (hContra b hb) g with
    | ⟨k, hkMem, hkUnmet⟩ =>
      have hkFalse : S.met k g = false :=
        Becoming.ListTests.false_iff_not.mpr fun hMet =>
          hkUnmet ((parity_met_iff_support S k g).mp hMet)
      approxGluing_one_le_countWhere_of_mem (fun k => !S.met k g) hkMem (congrArg not hkFalse)
  Nat.le_trans
    (approxGluing_flatten_defect_ge_blocks (fun k => !S.met k g) blocks hEach)
    (approxGluing_countWhere_le_sublist_distinct (fun k => !S.met k g) hDist hSub)

/-- When disjoint contradiction blocks outnumber `slack`, no `slack`-approximate global section
exists. -/
theorem approxGluing_blocks_exceed_slack_refutes_section {K C : Type}
    (S : Becoming.ParitySystem K C) (all : List K) (blocks : List (List K))
    (slack : Nat) (hDist : Becoming.Distinct blocks.flatten)
    (hSub : ∀ k, k ∈ blocks.flatten → k ∈ all)
    (hContra : ∀ b, b ∈ blocks → S.Contradicts b) (hOver : slack < blocks.length) :
    ¬ HasApproxGlobalSection (parityContextNet S all) slack :=
  fun ⟨g, hg⟩ =>
    Nat.lt_irrefl slack
      (Nat.lt_of_lt_of_le hOver
        (Nat.le_trans
          (approxGluing_disjoint_contradiction_blocks_lower S all blocks hDist hSub hContra g)
          hg))

/-! ### Concrete 3-context odd parity cycle witness -/

/-- Three contexts on `Fin 3` claims requiring `x₀ ⊕ x₁ = 1`, `x₁ ⊕ x₂ = 1`, `x₂ ⊕ x₀ = 1`. -/
def oddCycle3ParitySystem : Becoming.ParitySystem (Fin 3) (Fin 3) where
  claims := [⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, ⟨2, Nat.lt_succ_self 2⟩]
  counts k c := match k.val, c.val with
    | 0, 0 => true | 0, 1 => true | 0, _ => false
    | 1, 1 => true | 1, 2 => true | 1, _ => false
    | _, 0 => true | _, 2 => true | _, _ => false
  odd _ := true

/-- Context net of the 3-context odd parity cycle. -/
def oddCycle3Net : LocalContextNet (Fin 3) (Fin 3) :=
  parityContextNet oddCycle3ParitySystem
    [⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, ⟨2, Nat.lt_succ_self 2⟩]

theorem oddCycle3_contradicts :
    oddCycle3ParitySystem.Contradicts
      [⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, ⟨2, Nat.lt_succ_self 2⟩] :=
  ⟨fun c _ => by
     cases c with
     | mk v hv =>
       match v, hv with
       | 0, _ => rfl
       | 1, _ => rfl
       | 2, _ => rfl
       | v' + 3, hv => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 3 v')),
   rfl⟩

/-- **Exact vs. approximate gluing separation (`approxGluing_exact_vs_slack_one_separation`):**
The 3-context odd parity cycle admits NO exact global section (`HasGlobalSection` is false), yet
admits a `slack = 1` approximate global section (`false, true, false` satisfies 2 of 3). -/
theorem approxGluing_exact_vs_slack_one_separation :
    ¬ oddCycle3Net.HasGlobalSection ∧ HasApproxGlobalSection oddCycle3Net 1 :=
  ⟨parity_contradiction_forbids_global_section oddCycle3ParitySystem
     [⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, ⟨2, Nat.lt_succ_self 2⟩]
     (fun _ h => h) oddCycle3_contradicts,
   ⟨fun i => match i.val with | 1 => true | _ => false, Nat.le_refl 1⟩⟩

/-! ## 2. Oplax RG Defect Envelopes, `CutAt` Horizons, and Approximate Lifting -/

/-- Discrete recursive envelope `e (n + 1) = amp * e n + inj` starting at `d₀`. -/
def oplaxNatEnvelope (amp inj d₀ : Nat) : Nat → Nat
  | 0 => d₀
  | n + 1 => amp * oplaxNatEnvelope amp inj d₀ n + inj

/-- Any discrete defect sequence obeying `d (n + 1) ≤ amp * d n + inj` and `d 0 ≤ d₀` stays
within `oplaxNatEnvelope amp inj d₀ n` at every step `n`. -/
theorem oplaxNatEnvelope_step_bound (amp inj d₀ : Nat) (d : Nat → Nat)
    (h0 : d 0 ≤ d₀) (hStep : ∀ n, d (n + 1) ≤ amp * d n + inj) :
    ∀ n : Nat, d n ≤ oplaxNatEnvelope amp inj d₀ n
  | 0 => h0
  | n + 1 =>
    Nat.le_trans (hStep n)
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left amp (oplaxNatEnvelope_step_bound amp inj d₀ d h0 hStep n)) inj)

/-- At marginal amplification `amp = 1`, the envelope grows linearly as `d₀ + n * inj`. -/
theorem oplaxNatEnvelope_marginal_eq (inj d₀ : Nat) :
    ∀ n : Nat, oplaxNatEnvelope 1 inj d₀ n = d₀ + n * inj
  | 0 => (Nat.add_zero d₀).symm.trans (congrArg (d₀ + ·) (Nat.zero_mul inj).symm)
  | n + 1 =>
    have ih := oplaxNatEnvelope_marginal_eq inj d₀ n
    show 1 * oplaxNatEnvelope 1 inj d₀ n + inj = d₀ + (n + 1) * inj from
      (congrArg (· + inj) ((Nat.one_mul _).trans ih)).trans
        ((Nat.add_assoc d₀ (n * inj) inj).trans
          (congrArg (d₀ + ·) (Nat.succ_mul n inj).symm))

/-- A defect trajectory stays within `cap` at step `n`. -/
def DefectWithinCap (d : Nat → Nat) (cap n : Nat) : Prop :=
  d n ≤ cap

theorem defectWithinCap_antitone {d : Nat → Nat} (hMono : MonotoneNat d) (cap : Nat) :
    AntitoneNat (DefectWithinCap d cap) :=
  fun _ _ hle hLater => Nat.le_trans (hMono hle) hLater

/-- **Competing-clocks defect horizon (`approxGluing_cutAt_horizon`):**
If a non-decreasing defect sequence `d` breaches `cap` at some step `M`, then there exists a
unique `Becoming.Kernel.FiniteCounting.CutAt` point `N ≤ M` such that a correction with delay `δ`
stays within `cap` iff `t + δ < N`, and fails irreversibly whenever `N ≤ t + δ`. -/
theorem approxGluing_cutAt_horizon (d : Nat → Nat) (hMono : MonotoneNat d) (cap : Nat)
    {M : Nat} (hBreach : cap < d M) :
    ∃ N, N ≤ M ∧ CutAt (DefectWithinCap d cap) N ∧
      (∀ t δ, DefectWithinCap d cap (t + δ) ↔ t + δ < N) ∧
      (∀ t δ, N ≤ t + δ → ¬ DefectWithinCap d cap (t + δ)) :=
  have hDec : ∀ n, DefectWithinCap d cap n ∨ ¬ DefectWithinCap d cap n := fun n =>
    match Nat.decLe (d n) cap with
    | .isTrue h => .inl h
    | .isFalse h => .inr h
  have hAnti : AntitoneNat (DefectWithinCap d cap) := defectWithinCap_antitone hMono cap
  match cutAt_of_past hDec (Nat.not_le_of_gt hBreach) with
  | ⟨N, hNle, hCut⟩ =>
    ⟨N, hNle, hCut,
     fun t δ => CutAt.turn_in_time_iff hAnti hCut t δ,
     fun _ _ hLate => CutAt.late_turn_fails hAnti hCut hLate⟩

/-- An approximate space–time renormalization morphism bridging `RGMorphism` with an explicit
macro-defect tolerance `ε : Nat` under a macro discrepancy `dist₂`. -/
structure ApproxRGMorphism {S₁ S₂ : Type} (U₁ : Unfolding S₁) (U₂ : Unfolding S₂)
    (dist₂ : S₂ → S₂ → Nat) (ε : Nat) where
  base : RGMorphism U₁ U₂
  approx_lift : ∀ s q', U₂.step (base.proj s) q' →
    ∃ t, stepPow U₁.step base.stride s t ∧ dist₂ (base.proj t) q' ≤ ε

/-- When `dist₂` separates distinct states and `ε = 0`, `ApproxRGMorphism` recovers exact
`ScaleRenormalization.RenormalizationCore.ExactLifting`. -/
theorem approxRG_zero_defect_eq_exactLifting {S₁ S₂ : Type}
    {U₁ : Unfolding S₁} {U₂ : Unfolding S₂} {dist₂ : S₂ → S₂ → Nat}
    (hSep : ∀ x y, dist₂ x y = 0 → x = y)
    (R : ApproxRGMorphism U₁ U₂ dist₂ 0) : ExactLifting R.base :=
  fun s q' hStep =>
    match R.approx_lift s q' hStep with
    | ⟨t, hPow, hDist⟩ =>
      ⟨t, hPow, hSep (R.base.proj t) q' (Nat.eq_zero_of_le_zero hDist)⟩

/-- Whenever two `chi F H K` witnesses `(u₁, u₂)` land on the same macro pullback element
`(chi F H K).map u₁ = (chi F H K).map u₂` while splitting a micro predicate `P`, no closed macro
predicate `cert` recovers `P` (`oplax_chi_fiber_split_refutes_macro_cert`, `0` axioms). -/
theorem oplax_chi_fiber_split_refutes_macro_cert (F : SpanFunctor) {A D C : Type}
    (H : RelSpan A D) (K : RelSpan D C)
    {P : (F.onSpan (compSpan H K)).W → Prop}
    (hSplit : FiberSplit (chi F H K).map P)
    (cert : (F.onSpan (compSpan H K)).W → Prop)
    (hClosed : Closed (FiberRel (chi F H K).map) cert) :
    ¬ ((∀ u, P u → cert u) ∧ (∀ u, cert u → P u)) :=
  match hSplit with
  | ⟨_, _, hEq, hYes, hNo⟩ =>
    (agree_refutes_closed_cert (Agree := FiberRel (chi F H K).map) hEq hYes hNo cert hClosed).2.2

/-! ## 3. Dynamic Plaquette Holonomy State Transitions (L1 Core of KRW5 Door 1) -/

/-- Four oriented links of a 2D square plaquette `(00)-(01)-(11)-(10)` carrying `ℤ/2ℤ` parities. -/
structure PlaquetteEdges where
  e01 : Bool
  e12 : Bool
  e23 : Bool
  e30 : Bool

/-- GF(2) plaquette holonomy (`false` = flat, `true` = broken-twist holonomy). -/
def plaquetteHolonomy (p : PlaquetteEdges) : Bool :=
  Becoming.addParity (Becoming.addParity p.e01 p.e12) (Becoming.addParity p.e23 p.e30)

/-- Corner gauge transformation flipping the two edges incident to corner `c : Fin 4`. -/
def gaugeFlipCorner (c : Fin 4) (p : PlaquetteEdges) : PlaquetteEdges :=
  match c.val with
  | 0 => { e01 := !p.e01, e12 := p.e12, e23 := p.e23, e30 := !p.e30 }
  | 1 => { e01 := !p.e01, e12 := !p.e12, e23 := p.e23, e30 := p.e30 }
  | 2 => { e01 := p.e01, e12 := !p.e12, e23 := !p.e23, e30 := p.e30 }
  | _ => { e01 := p.e01, e12 := p.e12, e23 := !p.e23, e30 := !p.e30 }

/-- Single-edge toggle flipping exactly one edge `e : Fin 4` of a plaquette. -/
def togglePlaquetteEdge (e : Fin 4) (p : PlaquetteEdges) : PlaquetteEdges :=
  match e.val with
  | 0 => { e01 := !p.e01, e12 := p.e12, e23 := p.e23, e30 := p.e30 }
  | 1 => { e01 := p.e01, e12 := !p.e12, e23 := p.e23, e30 := p.e30 }
  | 2 => { e01 := p.e01, e12 := p.e12, e23 := !p.e23, e30 := p.e30 }
  | _ => { e01 := p.e01, e12 := p.e12, e23 := p.e23, e30 := !p.e30 }

/-- **Vertex gauge invariance of plaquette holonomy (`plaquetteHolonomy_gauge_corner_invariant`):**
Flipping both edges at any corner preserves `plaquetteHolonomy`. -/
theorem plaquetteHolonomy_gauge_corner_invariant (c : Fin 4) (p : PlaquetteEdges) :
    plaquetteHolonomy (gaugeFlipCorner c p) = plaquetteHolonomy p := by
  cases c with
  | mk v hv =>
    cases p with
    | mk a b d e =>
      match v, hv with
      | 0, _ => cases a <;> cases b <;> cases d <;> cases e <;> rfl
      | 1, _ => cases a <;> cases b <;> cases d <;> cases e <;> rfl
      | 2, _ => cases a <;> cases b <;> cases d <;> cases e <;> rfl
      | 3, _ => cases a <;> cases b <;> cases d <;> cases e <;> rfl
      | v' + 4, hv => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 4 v'))

/-- **Single-edge toggle flips plaquette holonomy (`plaquetteHolonomy_toggle_edge_flips`).** -/
theorem plaquetteHolonomy_toggle_edge_flips (e : Fin 4) (p : PlaquetteEdges) :
    plaquetteHolonomy (togglePlaquetteEdge e p) = !(plaquetteHolonomy p) := by
  cases e with
  | mk v hv =>
    cases p with
    | mk a b d f =>
      match v, hv with
      | 0, _ => cases a <;> cases b <;> cases d <;> cases f <;> rfl
      | 1, _ => cases a <;> cases b <;> cases d <;> cases f <;> rfl
      | 2, _ => cases a <;> cases b <;> cases d <;> cases f <;> rfl
      | 3, _ => cases a <;> cases b <;> cases d <;> cases f <;> rfl
      | v' + 4, hv => exact absurd hv (Nat.not_lt_of_ge (Nat.le_add_left 4 v'))

/-- Number of broken-twist plaquettes (`plaquetteHolonomy = true`) in a list. -/
def brokenTwistCount (ps : List PlaquetteEdges) : Nat :=
  countWhere ps plaquetteHolonomy

theorem plaquetteWalk_zero_twist_iff_all_flat (ps : List PlaquetteEdges) :
    brokenTwistCount ps = 0 ↔ ∀ p, p ∈ ps → plaquetteHolonomy p = false :=
  approxGluing_countWhere_zero_iff plaquetteHolonomy ps

/-- 3-edge local marginal summary `(e01, e12, e23)` of a plaquette. -/
def plaquetteMarginal3 (p : PlaquetteEdges) : Bool × Bool × Bool :=
  (p.e01, p.e12, p.e23)

/-- **Zero-marginal stealth vs. plaquette holonomy (`plaquetteWalk_marginal_blind_to_holonomy`):**
Two plaquette states share the same 3-edge marginal summary while splitting flatness
(`plaquetteHolonomy = false`), refuting every local marginal certificate. -/
theorem plaquetteWalk_marginal_blind_to_holonomy
    (cert : PlaquetteEdges → Prop) (hClosed : Closed (FiberRel plaquetteMarginal3) cert) :
    FiberSplit plaquetteMarginal3 (fun p => plaquetteHolonomy p = false) ∧
      ¬ ((∀ p, plaquetteHolonomy p = false → cert p) ∧
         (∀ p, cert p → plaquetteHolonomy p = false)) :=
  let pFlat : PlaquetteEdges := ⟨false, false, false, false⟩
  let pTwist : PlaquetteEdges := ⟨false, false, false, true⟩
  have hSplit : FiberSplit plaquetteMarginal3 (fun p => plaquetteHolonomy p = false) :=
    ⟨pFlat, pTwist, rfl, rfl, Bool.noConfusion⟩
  ⟨hSplit,
   (agree_refutes_closed_cert (Agree := FiberRel plaquetteMarginal3)
     (PropU := fun p => plaquetteHolonomy p = false)
     (u₁ := pFlat) (u₂ := pTwist) rfl rfl (fun h => Bool.noConfusion h) cert hClosed).2.2⟩

/-- Holonomy indicator word of an `m`-plaquette lattice configuration. -/
def plaquetteHolonomyWord {m : Nat} (cfg : Fin m → PlaquetteEdges) : Word m :=
  fun i => plaquetteHolonomy (cfg i)

/-- **Step-bounded holonomy walk hits any wider overlap gap (`plaquetteWalk_step_stable_hits_gap`):**
On any interpolation path of plaquette configurations whose holonomy word moves at most `δ` bits per
step (`IsStepStable`), crossing an overlap gap `(lo, hi)` with `lo + δ < hi` hits an invalid
configuration at some intermediate step. -/
theorem plaquetteWalk_step_stable_hits_gap {Inst : Type} {m T δ lo hi : Nat}
    (sys : OGPSystem Inst m) (I : InterpolationPath Inst T) (ref : Word m)
    (read : Inst → Fin m → PlaquetteEdges)
    (hGap : HasOverlapGap sys I ref lo hi)
    (hStable : IsStepStable I (fun s => plaquetteHolonomyWord (read s)) δ)
    (hBand : lo + δ < hi)
    (hStart : hi ≤ overlapCount ref (plaquetteHolonomyWord (read (I.step ⟨0, Nat.zero_lt_succ T⟩))))
    (hEnd : overlapCount ref (plaquetteHolonomyWord (read (I.step ⟨T, Nat.lt_succ_self T⟩))) ≤ lo) :
    ∃ t : Fin (T + 1), ¬ sys.valid (I.step t) (plaquetteHolonomyWord (read (I.step t))) :=
  stable_evolution_hits_overlap_gap sys I ref (fun s => plaquetteHolonomyWord (read s))
    hGap hStable hBand hStart hEnd

/-! ## 4. Multi-Observer QRF Approximate Gluing Core (`PF1` L1 Foundation) -/

/-- A multi-observer Quantum Reference Frame (QRF) gluing network over observers `Obs` and
relational claims `C`: lists observer pairs to be checked for transition compatibility, each
observer's local frame assignment, and a Boolean pair-defect indicator (`true` = mismatch). -/
structure ObserverFrameNet (Obs C : Type) where
  pairs : List (Obs × Obs)
  frame : Obs → (C → Bool)
  pairDefect : Obs → Obs → (C → Bool) → (C → Bool) → Bool

/-- Total number of mismatched observer overlap pairs. -/
def qrfPairwiseDefectCount {Obs C : Type} (net : ObserverFrameNet Obs C) : Nat :=
  countWhere net.pairs (fun ij => net.pairDefect ij.1 ij.2 (net.frame ij.1) (net.frame ij.2))

/-- Zero pairwise defect holds iff every listed observer pair is transition-compatible. -/
theorem qrfCore_zero_defect_iff_all_compat {Obs C : Type} (net : ObserverFrameNet Obs C) :
    qrfPairwiseDefectCount net = 0 ↔
      ∀ ij, ij ∈ net.pairs → net.pairDefect ij.1 ij.2 (net.frame ij.1) (net.frame ij.2) = false :=
  approxGluing_countWhere_zero_iff
    (fun (ij : Obs × Obs) => net.pairDefect ij.1 ij.2 (net.frame ij.1) (net.frame ij.2))
    net.pairs

/-- Concrete 3-observer QRF network parameterized by a global bit assignment `f : Fin 3 → Bool`
checking cycle edges `(0,1)`, `(1,2)`, `(2,0)` by XOR parity mismatch. -/
def qrfThreeObsNet (f : Fin 3 → Bool) : ObserverFrameNet (Fin 3) Unit where
  pairs := [(⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩),
    (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, ⟨2, Nat.lt_succ_self 2⟩),
    (⟨2, Nat.lt_succ_self 2⟩, ⟨0, Nat.zero_lt_succ 2⟩)]
  frame i _ := f i
  pairDefect _ _ a b := Becoming.addParity (a ()) (b ())

/-- Observer-0 single-frame marginal readout. -/
def qrfObs0Marginal (f : Fin 3 → Bool) : Bool :=
  f ⟨0, Nat.zero_lt_succ 2⟩

/-- **Single-observer marginal blindness (`qrfCore_single_observer_marginal_fiber_split`):**
Two 3-observer QRF assignments share identical observer-0 local reading while splitting exact
global compatibility (`qrfPairwiseDefectCount = 0`), refuting every closed single-observer
certificate. -/
theorem qrfCore_single_observer_marginal_fiber_split
    (cert : (Fin 3 → Bool) → Prop) (hClosed : Closed (FiberRel qrfObs0Marginal) cert) :
    FiberSplit qrfObs0Marginal (fun f => qrfPairwiseDefectCount (qrfThreeObsNet f) = 0) ∧
      ¬ ((∀ f, qrfPairwiseDefectCount (qrfThreeObsNet f) = 0 → cert f) ∧
         (∀ f, cert f → qrfPairwiseDefectCount (qrfThreeObsNet f) = 0)) :=
  let fGood : Fin 3 → Bool := fun _ => false
  let fBad : Fin 3 → Bool := fun i => match i.val with | 0 => false | _ => true
  have hZero : qrfPairwiseDefectCount (qrfThreeObsNet fGood) = 0 := rfl
  have hNonZero : qrfPairwiseDefectCount (qrfThreeObsNet fBad) ≠ 0 :=
    fun h => Nat.noConfusion h
  have hSplit : FiberSplit qrfObs0Marginal
      (fun f => qrfPairwiseDefectCount (qrfThreeObsNet f) = 0) :=
    ⟨fGood, fBad, rfl, hZero, hNonZero⟩
  ⟨hSplit,
   (agree_refutes_closed_cert (Agree := FiberRel qrfObs0Marginal)
     (PropU := fun f => qrfPairwiseDefectCount (qrfThreeObsNet f) = 0)
     (u₁ := fGood) (u₂ := fBad) rfl hZero hNonZero cert hClosed).2.2⟩

end OverlapGapGluing.ApproxGluingCore
