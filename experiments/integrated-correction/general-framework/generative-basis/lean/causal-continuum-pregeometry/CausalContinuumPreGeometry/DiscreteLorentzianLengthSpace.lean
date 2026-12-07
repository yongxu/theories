import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import CFP9DiscreteGaugeGravity.DynamicCausalSets

/-!
# Discrete Lorentzian Length Spaces & Sormani–Vega Null Distance (`CausalContinuumPreGeometry.DiscreteLorentzianLengthSpace`)

AI-written (CFP11a Stage 2a, Layer `L1`, 7 December 2026). Pure `0`-axiom `[]`, `Init`-only module
extending `Becoming.Kernel.Modal`, `Becoming.Kernel.FiniteCounting`, and
`CFP9DiscreteGaugeGravity.DynamicCausalSets` without `Mathlib`, `Std`, `Lean`, `UniversalKernel`,
`QuantumOperatorLayer`, `propext`, `Classical.choice`, `Quot.sound`, `sorry`, `admit`, or `axiom`.

Formalizes Stage 2a of causal-continuum pregeometry:
1. **Discrete Lorentzian Length Space (`DiscreteLorentzianSpace`):**
   Carrier `X`, strict causal precedence `prec` (irreflexive and transitive), and proper-time
   functional `tau : X → X → Nat` obeying `tau x x = 0`, positivity `prec x y → 0 < tau x y`,
   and the reverse triangle inequality `prec x y → prec y z → tau x y + tau y z ≤ tau x z`.
2. **Constructive Longest-Chain Instance (`causalPosetToLorentzian`):**
   Maps any finite `C : CausalPoset` to a `DiscreteLorentzianSpace` over `PosetEvent C`
   (`{ x : Nat // x < C.size }`) with `tau` defined constructively by bounded Bellman–Ford
   longest causal chain iteration `longestChainTau`, proved sound & complete via pigeonhole.
3. **Monotone Time Function & Discrete Sormani–Vega Null Distance (`TimeFunc`, `CausalMesh`, `nullDist`):**
   Constructively computes the discrete Sormani–Vega null distance `nullDist S M t x y` as
   the minimum null length over piecewise-causal zigzag paths via `nullDistDP` (bounded at
   `M.nodes.length` steps using decidable cycle-shortcutting).
4. **Constructive `0`-Axiom Metric Laws:**
   Proves `nullDist_self`, `nullDist_symm`, `nullDist_triangle`, and
   `nullDist_causal_eq_time_diff` (`S.prec x y → nullDist S M t x y = t.val y - t.val x`).
-/

namespace CausalContinuumPreGeometry

open Becoming
open Becoming.Kernel.FiniteCounting
open CFP9DiscreteGaugeGravity

/-! ## 1. Discrete Lorentzian Length Space & Longest-Chain Instance -/

/-- Discrete Lorentzian length space `(X, prec, tau)` with `Nat`-valued proper time `tau`
satisfying diagonal vanishing, causal positivity, and the reverse triangle inequality. -/
structure DiscreteLorentzianSpace where
  X : Type
  prec : X → X → Prop
  prec_irrefl : ∀ x, ¬ prec x x
  prec_trans : ∀ x y z, prec x y → prec y z → prec x z
  tau : X → X → Nat
  tau_diag : ∀ x, tau x x = 0
  tau_pos_of_prec : ∀ x y, prec x y → 0 < tau x y
  rev_triangle : ∀ x y z, prec x y → prec y z → tau x y + tau y z ≤ tau x z

/-- Explicit causal chain `x ≺ w₁ ≺ ... ≺ w_k ≺ y` inside `C : CausalPoset`. -/
def IsCausalChain (C : CausalPoset) : Nat → Nat → List Nat → Prop
  | x, y, [] => C.prec x y
  | x, y, w :: ws => C.prec x w ∧ IsCausalChain C w y ws

theorem isCausalChain_prec (C : CausalPoset) :
    ∀ ws x y, IsCausalChain C x y ws → C.prec x y
  | [], _, _, h => h
  | _ :: ws, x, y, ⟨hxw, hRest⟩ =>
    have hwy : C.prec _ y := isCausalChain_prec C ws _ y hRest
    have hxLt := (C.bounded _ _ hxw).1
    have hwLt := (C.bounded _ _ hxw).2
    have hyLt := (C.bounded _ _ hwy).2
    C.trans x _ y hxLt hwLt hyLt hxw hwy

theorem isCausalChain_append (C : CausalPoset) :
    ∀ ws₁ ws₂ x y z, IsCausalChain C x y ws₁ → IsCausalChain C y z ws₂ →
      IsCausalChain C x z (ws₁ ++ y :: ws₂)
  | [], _, _, _, _, hxy, hyz => ⟨hxy, hyz⟩
  | _ :: ws₁, ws₂, _, _, _, ⟨hxw, hRest⟩, hyz =>
    ⟨hxw, isCausalChain_append C ws₁ ws₂ _ _ _ hRest hyz⟩

theorem isCausalChain_mem_prec (C : CausalPoset) :
    ∀ ws x y v, IsCausalChain C x y ws → v ∈ ws → C.prec x v
  | [], _, _, _, _, hMem => nomatch hMem
  | w :: ws, x, y, v, ⟨hxw, hRest⟩, hMem =>
    match mem_cons_cases hMem with
    | .inl hEq => hEq ▸ hxw
    | .inr hTail =>
      have hwv := isCausalChain_mem_prec C ws w y v hRest hTail
      have hxLt := (C.bounded _ _ hxw).1
      have hwLt := (C.bounded _ _ hxw).2
      have hvLt := (C.bounded _ _ hwv).2
      C.trans x w v hxLt hwLt hvLt hxw hwv

theorem isCausalChain_mem_lt (C : CausalPoset) :
    ∀ ws x y v, IsCausalChain C x y ws → v ∈ x :: ws → v < C.size
  | [], x, y, _, hxy, hMem =>
    match mem_cons_cases hMem with
    | .inl hEq => hEq ▸ (C.bounded x y hxy).1
    | .inr hTail => nomatch hTail
  | w :: ws, x, _, v, ⟨hxw, hRest⟩, hMem =>
    match mem_cons_cases hMem with
    | .inl hEq => hEq ▸ (C.bounded x w hxw).1
    | .inr hTail => isCausalChain_mem_lt C ws w _ v hRest hTail

theorem isCausalChain_distinct (C : CausalPoset) :
    ∀ ws x y, IsCausalChain C x y ws → Distinct (x :: ws)
  | [], _, _, _ => And.intro (fun h => nomatch h) trivial
  | w :: ws, x, y, ⟨hxw, hRest⟩ =>
    And.intro
      (fun hMem =>
        have hxv := isCausalChain_mem_prec C (w :: ws) x y x ⟨hxw, hRest⟩ hMem
        Bool.noConfusion (hxv.symm.trans (C.irrefl x (C.bounded x w hxw).1)))
      (isCausalChain_distinct C ws w y hRest)

theorem isCausalChain_length_le (C : CausalPoset) (ws : List Nat) (x y : Nat)
    (hChain : IsCausalChain C x y ws) : ws.length + 1 ≤ C.size := by
  have hDist : Distinct (x :: ws) := isCausalChain_distinct C ws x y hChain
  have hCov : ∀ v, v ∈ x :: ws → v ∈ Undecided.upto C.size := fun v hv =>
    Undecided.mem_upto (isCausalChain_mem_lt C ws x y v hChain hv)
  have hLe : (x :: ws).length ≤ (Undecided.upto C.size).length :=
    length_le_of_matched (S := fun a b => a = b) hDist
      (fun a ha => ⟨a, hCov a ha, rfl⟩)
      (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)
  rwa [upto_length C.size] at hLe

/-- One Bellman–Ford longest-chain relaxation step on `C : CausalPoset`. -/
def chainStep (C : CausalPoset) (prev : Nat → Nat → Nat) (x y : Nat) : Nat :=
  CoreHelpers.natMax
    (if C.rel x y then 1 else 0)
    (CoreHelpers.foldNatMax (Undecided.upto C.size) fun z =>
      if C.rel x z && C.rel z y then 1 + prev z y else 0)

/-- `k`-step bounded longest causal-chain length from `x` to `y` in `C`. -/
def chainIter (C : CausalPoset) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y => chainStep C (chainIter C k) x y

/-- Constructive longest-chain proper time `tau C x y := chainIter C C.size x y`. -/
def longestChainTau (C : CausalPoset) (x y : Nat) : Nat :=
  chainIter C C.size x y

theorem natMax_cases (a b : Nat) :
    (CoreHelpers.natMax a b = a ∧ b ≤ a) ∨ (CoreHelpers.natMax a b = b ∧ a ≤ b) :=
  match Nat.decLe a b with
  | isTrue hle => .inr ⟨if_pos hle, hle⟩
  | isFalse hnot => .inl ⟨if_neg hnot, Nat.le_of_lt (Nat.gt_of_not_le hnot)⟩

theorem foldNatMax_attains_pos {α : Type} (f : α → Nat) :
    ∀ xs : List α, 0 < CoreHelpers.foldNatMax xs f →
      ∃ z, z ∈ xs ∧ f z = CoreHelpers.foldNatMax xs f
  | [], hPos => absurd hPos (Nat.lt_irrefl 0)
  | a :: xs, hPos =>
    match natMax_cases (f a) (CoreHelpers.foldNatMax xs f) with
    | .inl ⟨hEq, _⟩ => ⟨a, .head xs, hEq.symm⟩
    | .inr ⟨hEq, _⟩ =>
      have hRest : 0 < CoreHelpers.foldNatMax xs f := hEq ▸ hPos
      match foldNatMax_attains_pos f xs hRest with
      | ⟨z, hMem, hz⟩ => ⟨z, .tail a hMem, hz.trans hEq.symm⟩

theorem foldNatMax_mono {α : Type} (f g : α → Nat) (hLe : ∀ z, f z ≤ g z) :
    ∀ xs : List α, CoreHelpers.foldNatMax xs f ≤ CoreHelpers.foldNatMax xs g
  | [] => Nat.le_refl 0
  | a :: xs =>
    CoreHelpers.natMax_le
      (Nat.le_trans (hLe a) (CoreHelpers.le_natMax_left _ _))
      (Nat.le_trans (foldNatMax_mono f g hLe xs) (CoreHelpers.le_natMax_right _ _))

theorem chainIter_mono_succ (C : CausalPoset) :
    ∀ k x y, chainIter C k x y ≤ chainIter C (k + 1) x y
  | 0, _, _ => Nat.zero_le _
  | k + 1, x, y =>
    CoreHelpers.natMax_le
      (CoreHelpers.le_natMax_left _ _)
      (Nat.le_trans
        (foldNatMax_mono _ _ (fun z => by
          cases (C.rel x z && C.rel z y) with
          | true => exact Nat.add_le_add_left (chainIter_mono_succ C k z y) 1
          | false => exact Nat.le_refl 0) (Undecided.upto C.size))
        (CoreHelpers.le_natMax_right _ _))

theorem chainIter_mono (C : CausalPoset) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (x y : Nat) :
    chainIter C k₁ x y ≤ chainIter C k₂ x y := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (chainIter_mono_succ C _ x y)

theorem chainIter_sound (C : CausalPoset) :
    ∀ k x y, 0 < chainIter C k x y →
      ∃ ws, IsCausalChain C x y ws ∧ ws.length + 1 = chainIter C k x y
  | 0, _, _, hPos => absurd hPos (Nat.lt_irrefl 0)
  | k + 1, x, y, hPos =>
    match natMax_cases
        (if C.rel x y then 1 else 0)
        (CoreHelpers.foldNatMax (Undecided.upto C.size) fun z =>
          if C.rel x z && C.rel z y then 1 + chainIter C k z y else 0) with
    | .inl ⟨hEq, _⟩ => by
      have hdPos : 0 < (if C.rel x y then 1 else 0) := hEq ▸ hPos
      cases hRel : C.rel x y with
      | false =>
        rw [hRel] at hdPos
        exact absurd hdPos (Nat.lt_irrefl 0)
      | true =>
        refine ⟨[], hRel, ?_⟩
        have hStep : chainIter C (k + 1) x y = (if C.rel x y then 1 else 0) := hEq
        rw [hStep, hRel]
        rfl
    | .inr ⟨hEq, _⟩ => by
      have hfPos : 0 < CoreHelpers.foldNatMax (Undecided.upto C.size) (fun z =>
          if C.rel x z && C.rel z y then 1 + chainIter C k z y else 0) := hEq ▸ hPos
      obtain ⟨z, _, hzEq⟩ := foldNatMax_attains_pos _ (Undecided.upto C.size) hfPos
      have hzPos : 0 < (if C.rel x z && C.rel z y then 1 + chainIter C k z y else 0) := hzEq.symm ▸ hfPos
      cases hAnd : (C.rel x z && C.rel z y) with
      | false =>
        rw [hAnd] at hzPos
        exact absurd hzPos (Nat.lt_irrefl 0)
      | true =>
        have hxz : C.prec x z := ListTests.and_left hAnd
        have hzy : C.prec z y := ListTests.and_right hAnd
        have hVal : 1 + chainIter C k z y = chainIter C (k + 1) x y := by
          have hStep : chainIter C (k + 1) x y =
              CoreHelpers.foldNatMax (Undecided.upto C.size) (fun z =>
                if C.rel x z && C.rel z y then 1 + chainIter C k z y else 0) := hEq
          rw [hStep, ← hzEq, if_pos hAnd]
        cases hk : chainIter C k z y with
        | zero =>
          have hxy : C.prec x y :=
            C.trans x z y (C.bounded x z hxz).1 (C.bounded x z hxz).2 (C.bounded z y hzy).2 hxz hzy
          refine ⟨[], hxy, ?_⟩
          rw [← hVal, hk]
          rfl
        | succ m =>
          have ihPos : 0 < chainIter C k z y := hk ▸ Nat.succ_pos m
          obtain ⟨ws, hChain, hLen⟩ := chainIter_sound C k z y ihPos
          refine ⟨z :: ws, ⟨hxz, hChain⟩, ?_⟩
          rw [← hVal, ← hLen]
          change (ws.length + 1) + 1 = 1 + (ws.length + 1)
          exact Nat.add_comm (ws.length + 1) 1

theorem chainIter_complete (C : CausalPoset) :
    ∀ ws x y, IsCausalChain C x y ws → ws.length + 1 ≤ chainIter C (ws.length + 1) x y
  | [], x, y, hxy => by
    have hd : (if C.rel x y then 1 else 0) = 1 := if_pos hxy
    change 1 ≤ chainStep C (chainIter C 0) x y
    exact hd ▸ CoreHelpers.le_natMax_left _ _
  | w :: ws, x, y, ⟨hxw, hRest⟩ => by
    have ih := chainIter_complete C ws w y hRest
    have hwy : C.prec w y := isCausalChain_prec C ws w y hRest
    have hwLt : w < C.size := (C.bounded x w hxw).2
    have hMem : w ∈ Undecided.upto C.size := Undecided.mem_upto hwLt
    have hAnd : (C.rel x w && C.rel w y) = true := ListTests.and_true_iff.mpr ⟨hxw, hwy⟩
    have hTerm : 1 + chainIter C (ws.length + 1) w y ≤
        CoreHelpers.foldNatMax (Undecided.upto C.size) (fun z =>
          if C.rel x z && C.rel z y then 1 + chainIter C (ws.length + 1) z y else 0) := by
      have hLe := CoreHelpers.le_foldNatMax_of_mem
        (f := fun z => if C.rel x z && C.rel z y then 1 + chainIter C (ws.length + 1) z y else 0) hMem
      change (if (C.rel x w && C.rel w y) = true then 1 + chainIter C (ws.length + 1) w y else 0) ≤ _ at hLe
      rwa [if_pos hAnd] at hLe
    have hAdd : (w :: ws).length + 1 ≤ 1 + chainIter C (ws.length + 1) w y := by
      change (ws.length + 1) + 1 ≤ 1 + chainIter C (ws.length + 1) w y
      rw [Nat.add_comm 1 (chainIter C (ws.length + 1) w y)]
      exact Nat.add_le_add_right ih 1
    exact Nat.le_trans hAdd (Nat.le_trans hTerm (CoreHelpers.le_natMax_right _ _))

theorem longestChainTau_ge_chain (C : CausalPoset) (ws : List Nat) (x y : Nat)
    (hChain : IsCausalChain C x y ws) : ws.length + 1 ≤ longestChainTau C x y :=
  Nat.le_trans (chainIter_complete C ws x y hChain)
    (chainIter_mono C (isCausalChain_length_le C ws x y hChain) x y)

/-- Event subtype for a finite `CausalPoset`. -/
structure PosetEvent (C : CausalPoset) where
  val : Nat
  lt : val < C.size

theorem posetEvent_ext {C : CausalPoset} {a b : PosetEvent C} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem listLengthAppend {α : Type} : ∀ xs ys : List α, (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (listLengthAppend xs ys)).trans (Nat.succ_add xs.length ys.length).symm

/-- **Constructive Longest-Chain `DiscreteLorentzianSpace` from Any `CausalPoset` (`causalPosetToLorentzian`, `0` axioms):**
Every `C : CausalPoset` canonically induces a `DiscreteLorentzianSpace` via `longestChainTau C`. -/
def causalPosetToLorentzian (C : CausalPoset) : DiscreteLorentzianSpace where
  X := PosetEvent C
  prec := fun x y => C.prec x.val y.val
  prec_irrefl := fun x hx => Bool.noConfusion (hx.symm.trans (C.irrefl x.val x.lt))
  prec_trans := fun x y z hxy hyz => C.trans x.val y.val z.val x.lt y.lt z.lt hxy hyz
  tau := fun x y => longestChainTau C x.val y.val
  tau_diag := fun x => by
    cases h : longestChainTau C x.val x.val with
    | zero => rfl
    | succ k =>
      have hPos : 0 < chainIter C C.size x.val x.val := by
        change 0 < longestChainTau C x.val x.val
        rw [h]
        exact Nat.succ_pos k
      obtain ⟨ws, hChain, _⟩ := chainIter_sound C C.size x.val x.val hPos
      have hSelf := isCausalChain_prec C ws x.val x.val hChain
      exact absurd (hSelf.symm.trans (C.irrefl x.val x.lt)) Bool.noConfusion
  tau_pos_of_prec := fun x y hxy =>
    Nat.lt_of_lt_of_le (Nat.succ_pos 0) (longestChainTau_ge_chain C [] x.val y.val hxy)
  rev_triangle := fun x y z hxy hyz => by
    have hxPos : 0 < chainIter C C.size x.val y.val :=
      Nat.lt_of_lt_of_le (Nat.succ_pos 0) (longestChainTau_ge_chain C [] x.val y.val hxy)
    have hyPos : 0 < chainIter C C.size y.val z.val :=
      Nat.lt_of_lt_of_le (Nat.succ_pos 0) (longestChainTau_ge_chain C [] y.val z.val hyz)
    obtain ⟨ws₁, hC₁, hL₁⟩ := chainIter_sound C C.size x.val y.val hxPos
    obtain ⟨ws₂, hC₂, hL₂⟩ := chainIter_sound C C.size y.val z.val hyPos
    have hJoin : IsCausalChain C x.val z.val (ws₁ ++ y.val :: ws₂) :=
      isCausalChain_append C ws₁ ws₂ x.val y.val z.val hC₁ hC₂
    have hGe := longestChainTau_ge_chain C (ws₁ ++ y.val :: ws₂) x.val z.val hJoin
    have hLen : (ws₁ ++ y.val :: ws₂).length + 1 = (ws₁.length + 1) + (ws₂.length + 1) := by
      rw [listLengthAppend]
      change ws₁.length + (ws₂.length + 1) + 1 = (ws₁.length + 1) + (ws₂.length + 1)
      rw [Nat.add_assoc, Nat.add_comm (ws₂.length + 1) 1, ← Nat.add_assoc]
    change longestChainTau C x.val y.val + longestChainTau C y.val z.val ≤ longestChainTau C x.val z.val
    change chainIter C C.size x.val y.val + chainIter C C.size y.val z.val ≤ longestChainTau C x.val z.val
    rw [← hL₁, ← hL₂, ← hLen]
    exact hGe

/-! ## 2. Time Functions, Zigzag Paths, and Discrete Sormani–Vega Null Distance -/

/-- Strictly monotone cosmological time function `t : X → Nat` on a `DiscreteLorentzianSpace`. -/
structure TimeFunc (S : DiscreteLorentzianSpace) where
  val : S.X → Nat
  strict_mono : ∀ x y, S.prec x y → val x < val y

/-- Constructive finite atlas/mesh on a `DiscreteLorentzianSpace` providing decidable vertex
equality and causal precedence over an exhaustive node list `nodes`. -/
structure CausalMesh (S : DiscreteLorentzianSpace) where
  nodes : List S.X
  complete : ∀ x : S.X, x ∈ nodes
  eqBool : S.X → S.X → Bool
  eqBool_iff : ∀ x y, eqBool x y = true ↔ x = y
  precBool : S.X → S.X → Bool
  precBool_iff : ∀ x y, precBool x y = true ↔ S.prec x y

def buildPosetEvents (C : CausalPoset) : ∀ n : Nat, n ≤ C.size → List (PosetEvent C)
  | 0, _ => []
  | n + 1, hn => buildPosetEvents C n (Nat.le_of_lt hn) ++ [⟨n, hn⟩]

theorem mem_buildPosetEvents (C : CausalPoset) :
    ∀ n (hn : n ≤ C.size) (x : PosetEvent C), x.val < n → x ∈ buildPosetEvents C n hn
  | 0, _, _, hx => absurd hx (Nat.not_lt_zero _)
  | n + 1, hn, x, hx =>
    match Nat.lt_or_ge x.val n with
    | .inl hlt =>
      mem_append_of_left _ (mem_buildPosetEvents C n (Nat.le_of_lt hn) x hlt)
    | .inr hge =>
      have hEq : x = ⟨n, hn⟩ := posetEvent_ext (Nat.le_antisymm (Nat.le_of_lt_succ hx) hge)
      mem_append_of_right _ (hEq ▸ .head [])

/-- Canonical `CausalMesh` for `causalPosetToLorentzian C`. -/
def causalPosetMesh (C : CausalPoset) : CausalMesh (causalPosetToLorentzian C) where
  nodes := buildPosetEvents C C.size (Nat.le_refl C.size)
  complete := fun x => mem_buildPosetEvents C C.size (Nat.le_refl C.size) x x.lt
  eqBool := fun x y => Nat.beq x.val y.val
  eqBool_iff := fun x y =>
    ⟨fun h => posetEvent_ext (CoreHelpers.natBeq_true_iff.mp h),
     fun h => CoreHelpers.natBeq_true_iff.mpr (congrArg PosetEvent.val h)⟩
  precBool := fun x y => C.rel x.val y.val
  precBool_iff := fun x y => by
    change C.rel x.val y.val = true ↔ C.prec x.val y.val
    exact Iff.rfl

/-- Symmetric `Nat` absolute difference `|a - b|`. -/
def natDist (a b : Nat) : Nat :=
  (a - b) + (b - a)

theorem natDist_self (a : Nat) : natDist a a = 0 := by
  change (a - a) + (a - a) = 0
  rw [sub_eq_zero_of_le (Nat.le_refl a)]

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a :=
  Nat.add_comm (a - b) (b - a)

theorem natDist_triangle (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c := by
  change (a - c) + (c - a) ≤ ((a - b) + (b - a)) + ((b - c) + (c - b))
  have h1 : a - c ≤ (a - b) + (b - c) := CoreHelpers.sub_le_add_sub_nat a b c
  have h2 : c - a ≤ (c - b) + (b - a) := CoreHelpers.sub_le_add_sub_nat c b a
  have hSum := Nat.add_le_add h1 h2
  have hRearr : ((a - b) + (b - c)) + ((c - b) + (b - a)) =
      ((a - b) + (b - a)) + ((b - c) + (c - b)) := by
    calc ((a - b) + (b - c)) + ((c - b) + (b - a))
        = (a - b) + ((b - c) + ((c - b) + (b - a))) := Nat.add_assoc _ _ _
      _ = (a - b) + (((b - c) + (c - b)) + (b - a)) := congrArg ((a - b) + ·) (Nat.add_assoc _ _ _).symm
      _ = (a - b) + ((b - a) + ((b - c) + (c - b))) := congrArg ((a - b) + ·) (Nat.add_comm _ _)
      _ = ((a - b) + (b - a)) + ((b - c) + (c - b)) := (Nat.add_assoc _ _ _).symm
  exact Nat.le_trans hSum (Nat.le_of_eq hRearr)

theorem natDist_eq_sub_of_lt {a b : Nat} (hlt : a < b) : natDist a b = b - a := by
  change (a - b) + (b - a) = b - a
  rw [sub_eq_zero_of_le (Nat.le_of_lt hlt), Nat.zero_add]

/-- Piecewise-causal zigzag path from `x` to `y` following `vs : List S.X` (`vs.length` steps). -/
def ZigzagPath (S : DiscreteLorentzianSpace) : S.X → S.X → List S.X → Prop
  | x, y, [] => x = y
  | x, y, u :: us => (S.prec x u ∨ S.prec u x) ∧ ZigzagPath S u y us

/-- Sormani–Vega null length of a piecewise-causal zigzag path with respect to `t`. -/
def pathNullLen (S : DiscreteLorentzianSpace) (t : TimeFunc S) : S.X → List S.X → Nat
  | _, [] => 0
  | x, u :: us => natDist (t.val x) (t.val u) + pathNullLen S t u us

theorem zigzag_append (S : DiscreteLorentzianSpace) (t : TimeFunc S) :
    ∀ vs₁ vs₂ x y z, ZigzagPath S x y vs₁ → ZigzagPath S y z vs₂ →
      ZigzagPath S x z (vs₁ ++ vs₂) ∧
      pathNullLen S t x (vs₁ ++ vs₂) = pathNullLen S t x vs₁ + pathNullLen S t y vs₂
  | [], vs₂, x, y, z, hxy, hyz => by
    have hEq : x = y := hxy
    subst hEq
    exact ⟨hyz, (Nat.zero_add _).symm⟩
  | u :: vs₁, vs₂, x, y, z, ⟨hStep, hRest⟩, hyz => by
    obtain ⟨hZip, hLen⟩ := zigzag_append S t vs₁ vs₂ u y z hRest hyz
    refine ⟨⟨hStep, hZip⟩, ?_⟩
    change natDist (t.val x) (t.val u) + pathNullLen S t u (vs₁ ++ vs₂) =
      (natDist (t.val x) (t.val u) + pathNullLen S t u vs₁) + pathNullLen S t y vs₂
    rw [hLen, Nat.add_assoc]

theorem zigzag_rev_aux (S : DiscreteLorentzianSpace) (t : TimeFunc S) :
    ∀ vs₁ vs₂ x y z,
      ZigzagPath S x y vs₁ → ZigzagPath S x z vs₂ →
      ∃ rev, ZigzagPath S y z rev ∧ rev.length = vs₁.length + vs₂.length ∧
        pathNullLen S t y rev = pathNullLen S t x vs₁ + pathNullLen S t x vs₂ := by
  intro vs₁
  induction vs₁ with
  | nil =>
    intro vs₂ x y z hxy hxz
    have hEq : x = y := hxy
    subst hEq
    exact ⟨vs₂, hxz, (Nat.zero_add vs₂.length).symm, (Nat.zero_add _).symm⟩
  | cons u us ih =>
    intro vs₂ x y z ⟨hxu, huy⟩ hxz
    have hux : S.prec u x ∨ S.prec x u := hxu.elim .inr .inl
    obtain ⟨rev, hZ, hLen, hNull⟩ := ih (x :: vs₂) u y z huy ⟨hux, hxz⟩
    refine ⟨rev, hZ, ?_, ?_⟩
    · rw [hLen]
      change us.length + (vs₂.length + 1) = (us.length + 1) + vs₂.length
      rw [Nat.add_assoc, Nat.add_comm vs₂.length 1, ← Nat.add_assoc]
    · rw [hNull]
      change pathNullLen S t u us + (natDist (t.val u) (t.val x) + pathNullLen S t x vs₂) =
        (natDist (t.val x) (t.val u) + pathNullLen S t u us) + pathNullLen S t x vs₂
      rw [natDist_symm (t.val u) (t.val x), ← Nat.add_assoc,
        Nat.add_comm (pathNullLen S t u us) (natDist (t.val x) (t.val u))]

theorem zigzag_rev (S : DiscreteLorentzianSpace) (t : TimeFunc S)
    {x y : S.X} {vs : List S.X} (hPath : ZigzagPath S x y vs) :
    ∃ vsRev, ZigzagPath S y x vsRev ∧ vsRev.length = vs.length ∧
      pathNullLen S t y vsRev = pathNullLen S t x vs := by
  obtain ⟨rev, hZ, hL, hN⟩ := zigzag_rev_aux S t vs [] x y x hPath rfl
  change rev.length = vs.length + 0 at hL
  change pathNullLen S t y rev = pathNullLen S t x vs + 0 at hN
  rw [Nat.add_zero] at hL hN
  exact ⟨rev, hZ, hL, hN⟩

theorem natDist_le_pathNullLen (S : DiscreteLorentzianSpace) (t : TimeFunc S) :
    ∀ vs x y, ZigzagPath S x y vs → natDist (t.val x) (t.val y) ≤ pathNullLen S t x vs
  | [], x, y, hxy => by
    have hEq : x = y := hxy
    subst hEq
    rw [natDist_self]
    exact Nat.le_refl 0
  | u :: us, x, y, ⟨_, hRest⟩ =>
    Nat.le_trans (natDist_triangle (t.val x) (t.val u) (t.val y))
      (Nat.add_le_add_left (natDist_le_pathNullLen S t us u y hRest) _)

/-! ### Cycle-Shortcutting via Decidable Duplicate Elimination (`0` axioms) -/

def memBool {α : Type} (eqBool : α → α → Bool) (u : α) : List α → Bool
  | [] => false
  | a :: as => eqBool u a || memBool eqBool u as

theorem memBool_true_iff {α : Type} {eqBool : α → α → Bool}
    (hEq : ∀ x y, eqBool x y = true ↔ x = y) (u : α) :
    ∀ xs : List α, memBool eqBool u xs = true ↔ u ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | a :: as =>
    ⟨fun h =>
      match ListTests.or_true_iff.mp h with
      | .inl hu => (hEq u a).mp hu ▸ .head as
      | .inr hMem => .tail a ((memBool_true_iff hEq u as).mp hMem),
     fun h =>
      match mem_cons_cases h with
      | .inl hu => ListTests.or_true_iff.mpr (.inl ((hEq u a).mpr hu))
      | .inr hMem => ListTests.or_true_iff.mpr (.inr ((memBool_true_iff hEq u as).mpr hMem))⟩

def isDistinctBool {α : Type} (eqBool : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => match memBool eqBool a as with | true => false | false => isDistinctBool eqBool as

theorem isDistinctBool_true_iff {α : Type} {eqBool : α → α → Bool}
    (hEq : ∀ x y, eqBool x y = true ↔ x = y) :
    ∀ xs : List α, isDistinctBool eqBool xs = true ↔ Distinct xs
  | [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | a :: as =>
    ⟨fun h => by
      change (match memBool eqBool a as with | true => false | false => isDistinctBool eqBool as) = true at h
      cases hm : memBool eqBool a as with
      | true =>
        rw [hm] at h
        exact Bool.noConfusion h
      | false =>
        rw [hm] at h
        have hNotMem : ¬ a ∈ as := fun hMem =>
          Bool.noConfusion (((memBool_true_iff hEq a as).mpr hMem).symm.trans hm)
        exact And.intro hNotMem ((isDistinctBool_true_iff hEq as).mp h),
     fun ⟨hNotMem, hDist⟩ => by
      change (match memBool eqBool a as with | true => false | false => isDistinctBool eqBool as) = true
      cases hm : memBool eqBool a as with
      | true => exact absurd ((memBool_true_iff hEq a as).mp hm) hNotMem
      | false => exact (isDistinctBool_true_iff hEq as).mpr hDist⟩

def splitAfterDup {α : Type} (eqBool : α → α → Bool) (u : α) : List α → List α
  | [] => []
  | a :: as => if eqBool u a then as else splitAfterDup eqBool u as

theorem splitAfterDup_spec {S : DiscreteLorentzianSpace} {t : TimeFunc S}
    {eqBool : S.X → S.X → Bool} (hEq : ∀ x y, eqBool x y = true ↔ x = y)
    (u z : S.X) :
    ∀ ws x, memBool eqBool u ws = true → ZigzagPath S x z ws →
      ZigzagPath S u z (splitAfterDup eqBool u ws) ∧
      (splitAfterDup eqBool u ws).length < ws.length ∧
      pathNullLen S t u (splitAfterDup eqBool u ws) ≤ pathNullLen S t x ws
  | [], _, hMem, _ => absurd hMem Bool.noConfusion
  | a :: as, x, hMem, ⟨_, hRest⟩ =>
    match hTest : eqBool u a with
    | true => by
      have hua : u = a := (hEq u a).mp hTest
      have hSplit : splitAfterDup eqBool u (a :: as) = as := if_pos hTest
      rw [hSplit]
      refine ⟨hua ▸ hRest, Nat.lt_succ_self as.length, ?_⟩
      subst hua
      exact Nat.le_add_left _ _
    | false => by
      have hMemAs : memBool eqBool u as = true := by
        change (eqBool u a || memBool eqBool u as) = true at hMem
        rw [hTest] at hMem
        exact hMem
      have hSplit : splitAfterDup eqBool u (a :: as) = splitAfterDup eqBool u as := by
        change (if eqBool u a then as else splitAfterDup eqBool u as) = splitAfterDup eqBool u as
        rw [hTest]
        rfl
      rw [hSplit]
      obtain ⟨hZ, hLen, hNull⟩ := splitAfterDup_spec hEq u z as a hMemAs hRest
      exact ⟨hZ, Nat.lt_succ_of_lt hLen, Nat.le_trans hNull (Nat.le_add_left _ _)⟩

def findDupStep {α : Type} (eqBool : α → α → Bool) : List α → List α
  | [] => []
  | a :: as =>
    if memBool eqBool a as then a :: splitAfterDup eqBool a as
    else a :: findDupStep eqBool as

theorem findDupStep_spec {S : DiscreteLorentzianSpace} {t : TimeFunc S}
    {eqBool : S.X → S.X → Bool} (hEq : ∀ x y, eqBool x y = true ↔ x = y)
    (z : S.X) :
    ∀ ws x, isDistinctBool eqBool (x :: ws) = false → ZigzagPath S x z ws →
      ∃ ws', ZigzagPath S x z ws' ∧ ws'.length < ws.length ∧
        pathNullLen S t x ws' ≤ pathNullLen S t x ws
  | [], x, hNotDist, _ => by
    change (!(false) && true) = false at hNotDist
    exact Bool.noConfusion hNotDist
  | a :: as, x, hNotDist, ⟨hStep, hRest⟩ => by
    change (match memBool eqBool x (a :: as) with | true => false | false => isDistinctBool eqBool (a :: as)) = false at hNotDist
    cases hxMem : memBool eqBool x (a :: as) with
    | true =>
      obtain ⟨hZ, hLen, hNull⟩ := splitAfterDup_spec hEq x z (a :: as) x hxMem ⟨hStep, hRest⟩
      exact ⟨splitAfterDup eqBool x (a :: as), hZ, hLen, hNull⟩
    | false =>
      have hRestNotDist : isDistinctBool eqBool (a :: as) = false := by
        rw [hxMem] at hNotDist
        exact hNotDist
      obtain ⟨ws', hZ', hLen', hNull'⟩ := findDupStep_spec hEq z as a hRestNotDist hRest
      exact ⟨a :: ws', ⟨hStep, hZ'⟩, Nat.succ_lt_succ hLen', Nat.add_le_add_left hNull' _⟩

theorem zigzag_shortcut_aux (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    (x z : S.X) :
    ∀ k : Nat, ∀ ws : List S.X, ws.length ≤ k → ZigzagPath S x z ws →
      ∃ ws', ws'.length ≤ M.nodes.length ∧ ZigzagPath S x z ws' ∧
        pathNullLen S t x ws' ≤ pathNullLen S t x ws
  | 0, ws, hLen, hPath =>
    ⟨ws, Nat.le_trans hLen (Nat.zero_le _), hPath, Nat.le_refl _⟩
  | k + 1, ws, hLen, hPath =>
    match hDist : isDistinctBool M.eqBool (x :: ws) with
    | true => by
      have hD : Distinct (x :: ws) := (isDistinctBool_true_iff M.eqBool_iff (x :: ws)).mp hDist
      have hLe : (x :: ws).length ≤ M.nodes.length :=
        length_le_of_matched (S := fun a b => a = b) hD
          (fun a _ => ⟨a, M.complete a, rfl⟩)
          (fun _ _ _ _ _ h1 h2 => h1.trans h2.symm)
      exact ⟨ws, Nat.le_trans (Nat.le_succ _) hLe, hPath, Nat.le_refl _⟩
    | false => by
      obtain ⟨ws', hZ', hLt', hNull'⟩ := findDupStep_spec M.eqBool_iff z ws x hDist hPath
      have hLeK : ws'.length ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt' hLen)
      obtain ⟨ws'', hLeN, hZ'', hNull''⟩ := zigzag_shortcut_aux S M t x z k ws' hLeK hZ'
      exact ⟨ws'', hLeN, hZ'', Nat.le_trans hNull'' hNull'⟩

theorem zigzag_shortcut (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    {x z : S.X} {ws : List S.X} (hPath : ZigzagPath S x z ws) :
    ∃ ws', ws'.length ≤ M.nodes.length ∧ ZigzagPath S x z ws' ∧
      pathNullLen S t x ws' ≤ pathNullLen S t x ws :=
  zigzag_shortcut_aux S M t x z ws.length ws (Nat.le_refl _) hPath

/-! ### Bellman–Ford Discrete Sormani–Vega Null Distance (`nullDist`) -/

/-- Upper sentinel for disconnected pairs (`M.nodes.length * max t + 1`). -/
def nullSentinel (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) : Nat :=
  M.nodes.length * CoreHelpers.foldNatMax M.nodes t.val + 1

/-- `k`-step Bellman–Ford relaxation for discrete Sormani–Vega null distance. -/
def nullDistDP (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) :
    Nat → S.X → S.X → Nat
  | 0, x, y => if M.eqBool x y then 0 else nullSentinel S M t
  | k + 1, x, y =>
    CoreHelpers.natMin (nullDistDP S M t k x y)
      (M.nodes.foldr (fun u acc =>
        CoreHelpers.natMin
          (if M.precBool x u || M.precBool u x then
            CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t k u y)
           else nullSentinel S M t)
          acc) (nullSentinel S M t))

/-- **Discrete Sormani–Vega Null Distance (`nullDist`):**
Bellman–Ford minimum null length over piecewise-causal zigzag paths bounded by `M.nodes.length`. -/
def nullDist (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) (x y : S.X) : Nat :=
  nullDistDP S M t M.nodes.length x y

theorem natMin_cases (a b : Nat) :
    (CoreHelpers.natMin a b = a ∧ a ≤ b) ∨ (CoreHelpers.natMin a b = b ∧ b ≤ a) :=
  match Nat.decLe a b with
  | isTrue hle => .inl ⟨if_pos hle, hle⟩
  | isFalse hnot => .inr ⟨if_neg hnot, Nat.le_of_lt (Nat.gt_of_not_le hnot)⟩

theorem natMin_foldr_le_init {α : Type} (f : α → Nat) (init : Nat) :
    ∀ xs : List α, xs.foldr (fun u acc => CoreHelpers.natMin (f u) acc) init ≤ init
  | [] => Nat.le_refl _
  | _ :: xs => Nat.le_trans (CoreHelpers.natMin_le_right _ _) (natMin_foldr_le_init f init xs)

theorem natMin_foldr_le_of_mem {α : Type} (f : α → Nat) (init : Nat) :
    ∀ {xs : List α} {u : α}, u ∈ xs →
      xs.foldr (fun v acc => CoreHelpers.natMin (f v) acc) init ≤ f u
  | [], _, hm => nomatch hm
  | _ :: _, _, .head _ => CoreHelpers.natMin_le_left _ _
  | _ :: _, _, .tail _ hm =>
    Nat.le_trans (CoreHelpers.natMin_le_right _ _) (natMin_foldr_le_of_mem f init hm)

theorem natMin_foldr_attains_lt {α : Type} (f : α → Nat) (init : Nat) :
    ∀ xs : List α,
      xs.foldr (fun v acc => CoreHelpers.natMin (f v) acc) init < init →
      ∃ u, u ∈ xs ∧ f u = xs.foldr (fun v acc => CoreHelpers.natMin (f v) acc) init
  | [], hLt => absurd hLt (Nat.lt_irrefl init)
  | a :: xs, hLt =>
    match natMin_cases (f a) (xs.foldr (fun v acc => CoreHelpers.natMin (f v) acc) init) with
    | .inl ⟨hEq, _⟩ => ⟨a, .head xs, hEq.symm⟩
    | .inr ⟨hEq, _⟩ =>
      have hRestLt : xs.foldr (fun v acc => CoreHelpers.natMin (f v) acc) init < init := hEq ▸ hLt
      match natMin_foldr_attains_lt f init xs hRestLt with
      | ⟨u, hm, hu⟩ => ⟨u, .tail a hm, hu.trans hEq.symm⟩

theorem nullDistDP_le_sentinel (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) :
    ∀ k x y, nullDistDP S M t k x y ≤ nullSentinel S M t
  | 0, x, y => by
    change (if M.eqBool x y then 0 else nullSentinel S M t) ≤ nullSentinel S M t
    cases M.eqBool x y with
    | true => exact Nat.zero_le _
    | false => exact Nat.le_refl _
  | k + 1, x, y =>
    Nat.le_trans (CoreHelpers.natMin_le_left _ _) (nullDistDP_le_sentinel S M t k x y)

theorem nullDistDP_mono_succ (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    (k : Nat) (x y : S.X) :
    nullDistDP S M t (k + 1) x y ≤ nullDistDP S M t k x y :=
  CoreHelpers.natMin_le_left _ _

theorem nullDistDP_mono (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (x y : S.X) :
    nullDistDP S M t k₂ x y ≤ nullDistDP S M t k₁ x y := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (nullDistDP_mono_succ S M t _ x y) ih

theorem nullDistDP_sound (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) :
    ∀ k x y, nullDistDP S M t k x y < nullSentinel S M t →
      ∃ vs, vs.length ≤ k ∧ ZigzagPath S x y vs ∧ pathNullLen S t x vs = nullDistDP S M t k x y
  | 0, x, y, hLt => by
    cases hb : M.eqBool x y with
    | false =>
      have hEq : nullDistDP S M t 0 x y = nullSentinel S M t := by
        change (if M.eqBool x y then 0 else nullSentinel S M t) = nullSentinel S M t
        rw [hb]
        rfl
      rw [hEq] at hLt
      exact absurd hLt (Nat.lt_irrefl _)
    | true =>
      have hEq : x = y := (M.eqBool_iff x y).mp hb
      have h0 : nullDistDP S M t 0 x y = 0 := if_pos hb
      rw [h0]
      exact ⟨[], Nat.le_refl 0, hEq, rfl⟩
  | k + 1, x, y, hLt => by
    let foldVal := M.nodes.foldr (fun u acc =>
      CoreHelpers.natMin
        (if M.precBool x u || M.precBool u x then
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t k u y)
         else nullSentinel S M t)
        acc) (nullSentinel S M t)
    cases natMin_cases (nullDistDP S M t k x y) foldVal with
    | inl hMin =>
      have hLtK : nullDistDP S M t k x y < nullSentinel S M t := hMin.1 ▸ hLt
      obtain ⟨vs, hLen, hPath, hNull⟩ := nullDistDP_sound S M t k x y hLtK
      refine ⟨vs, Nat.le_succ_of_le hLen, hPath, ?_⟩
      change pathNullLen S t x vs = CoreHelpers.natMin (nullDistDP S M t k x y) foldVal
      rw [hMin.1, hNull]
    | inr hMin =>
      have hFoldLt : foldVal < nullSentinel S M t := hMin.1 ▸ hLt
      obtain ⟨u, _, huEq⟩ := natMin_foldr_attains_lt _ (nullSentinel S M t) M.nodes hFoldLt
      have huLt : (if M.precBool x u || M.precBool u x then
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t k u y)
         else nullSentinel S M t) < nullSentinel S M t := huEq.symm ▸ hFoldLt
      cases hPrec : (M.precBool x u || M.precBool u x) with
      | false =>
        rw [hPrec] at huLt
        exact absurd huLt (Nat.lt_irrefl _)
      | true =>
        have hStep : S.prec x u ∨ S.prec u x :=
          match ListTests.or_true_iff.mp hPrec with
          | .inl h1 => .inl ((M.precBool_iff x u).mp h1)
          | .inr h2 => .inr ((M.precBool_iff u x).mp h2)
        have hMinEq : CoreHelpers.natMin (nullSentinel S M t)
            (natDist (t.val x) (t.val u) + nullDistDP S M t k u y) = foldVal := by
          have huEq' : (if (M.precBool x u || M.precBool u x) = true then
              CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t k u y)
             else nullSentinel S M t) = foldVal := huEq
          rwa [if_pos hPrec] at huEq'
        have hSumLt : natDist (t.val x) (t.val u) + nullDistDP S M t k u y < nullSentinel S M t := by
          cases natMin_cases (nullSentinel S M t)
              (natDist (t.val x) (t.val u) + nullDistDP S M t k u y) with
          | inl hm =>
            have hAbs : nullSentinel S M t = foldVal := hm.1.symm.trans hMinEq
            exact absurd (hAbs ▸ hFoldLt) (Nat.lt_irrefl _)
          | inr hm => exact hm.1 ▸ (hMinEq ▸ hFoldLt)
        have hSubLt : nullDistDP S M t k u y < nullSentinel S M t :=
          Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSumLt
        obtain ⟨vs, hLen, hPath, hNull⟩ := nullDistDP_sound S M t k u y hSubLt
        refine ⟨u :: vs, Nat.succ_le_succ hLen, ⟨hStep, hPath⟩, ?_⟩
        have hDP : nullDistDP S M t (k + 1) x y = foldVal := hMin.1
        rw [hDP, ← hMinEq]
        change natDist (t.val x) (t.val u) + pathNullLen S t u vs =
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t k u y)
        rw [hNull, CoreHelpers.natMin_eq_right (Nat.le_of_lt (hNull ▸ hSumLt))]

theorem nullDistDP_le_path (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) :
    ∀ vs x y, ZigzagPath S x y vs →
      nullDistDP S M t vs.length x y ≤ pathNullLen S t x vs
  | [], x, y, hxy => by
    have hEq : x = y := hxy
    have hb : M.eqBool x y = true := (M.eqBool_iff x y).mpr hEq
    have h0 : nullDistDP S M t 0 x y = 0 := if_pos hb
    change nullDistDP S M t 0 x y ≤ 0
    rw [h0]
    exact Nat.le_refl 0
  | u :: us, x, y, ⟨hStep, hRest⟩ => by
    have ih := nullDistDP_le_path S M t us u y hRest
    have hPrec : (M.precBool x u || M.precBool u x) = true :=
      ListTests.or_true_iff.mpr (hStep.elim
        (fun h => .inl ((M.precBool_iff x u).mpr h))
        (fun h => .inr ((M.precBool_iff u x).mpr h)))
    have hFold : M.nodes.foldr (fun v acc =>
        CoreHelpers.natMin
          (if M.precBool x v || M.precBool v x then
            CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val v) + nullDistDP S M t us.length v y)
           else nullSentinel S M t)
          acc) (nullSentinel S M t) ≤
        CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t us.length u y) := by
      have hMem := natMin_foldr_le_of_mem
        (fun v => if M.precBool x v || M.precBool v x then
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val v) + nullDistDP S M t us.length v y)
         else nullSentinel S M t)
        (nullSentinel S M t) (M.complete u)
      change M.nodes.foldr (fun v acc => CoreHelpers.natMin
        (if M.precBool x v || M.precBool v x then
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val v) + nullDistDP S M t us.length v y)
         else nullSentinel S M t) acc) (nullSentinel S M t) ≤
        (if (M.precBool x u || M.precBool u x) = true then
          CoreHelpers.natMin (nullSentinel S M t) (natDist (t.val x) (t.val u) + nullDistDP S M t us.length u y)
         else nullSentinel S M t) at hMem
      rwa [if_pos hPrec] at hMem
    have hStepLe : nullDistDP S M t (us.length + 1) x y ≤
        natDist (t.val x) (t.val u) + nullDistDP S M t us.length u y :=
      Nat.le_trans (CoreHelpers.natMin_le_right _ _)
        (Nat.le_trans hFold (CoreHelpers.natMin_le_right _ _))
    exact Nat.le_trans hStepLe (Nat.add_le_add_left ih _)

theorem nullDist_le_of_path (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    {x y : S.X} {vs : List S.X} (hPath : ZigzagPath S x y vs) :
    nullDist S M t x y ≤ pathNullLen S t x vs := by
  obtain ⟨vs', hLen, hPath', hNull'⟩ := zigzag_shortcut S M t hPath
  have hDP := nullDistDP_le_path S M t vs' x y hPath'
  have hMono := nullDistDP_mono S M t hLen x y
  exact Nat.le_trans hMono (Nat.le_trans hDP hNull')

/-- **Metric Law 1 (`nullDist_self`, `0` axioms):** `nullDist S M t x x = 0`. -/
theorem nullDist_self (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S) (x : S.X) :
    nullDist S M t x x = 0 :=
  Nat.le_zero.mp (nullDist_le_of_path S M t (vs := []) rfl)

/-- **Metric Law 2 (`nullDist_symm`, `0` axioms):** `nullDist S M t x y = nullDist S M t y x`. -/
theorem nullDist_symm (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    (x y : S.X) :
    nullDist S M t x y = nullDist S M t y x := by
  have hSymmLe : ∀ a b, nullDist S M t a b ≤ nullDist S M t b a := by
    intro a b
    cases Nat.lt_or_ge (nullDist S M t b a) (nullSentinel S M t) with
    | inr hGe =>
      have hEq : nullDist S M t b a = nullSentinel S M t :=
        Nat.le_antisymm (nullDistDP_le_sentinel S M t M.nodes.length b a) hGe
      rw [hEq]
      exact nullDistDP_le_sentinel S M t M.nodes.length a b
    | inl hLt =>
      obtain ⟨vs, _, hPath, hNull⟩ := nullDistDP_sound S M t M.nodes.length b a hLt
      obtain ⟨vsRev, hPathRev, _, hNullRev⟩ := zigzag_rev S t hPath
      have hLe := nullDist_le_of_path S M t hPathRev
      rw [hNullRev, hNull] at hLe
      exact hLe
  exact Nat.le_antisymm (hSymmLe x y) (hSymmLe y x)

/-- **Metric Law 3 (`nullDist_triangle`, `0` axioms):**
`nullDist S M t x z ≤ nullDist S M t x y + nullDist S M t y z`. -/
theorem nullDist_triangle (S : DiscreteLorentzianSpace) (M : CausalMesh S) (t : TimeFunc S)
    (x y z : S.X) :
    nullDist S M t x z ≤ nullDist S M t x y + nullDist S M t y z := by
  cases Nat.lt_or_ge (nullDist S M t x y) (nullSentinel S M t) with
  | inr hGe1 =>
    exact Nat.le_trans (nullDistDP_le_sentinel S M t M.nodes.length x z)
      (Nat.le_trans hGe1 (Nat.le_add_right _ _))
  | inl hLt1 =>
    cases Nat.lt_or_ge (nullDist S M t y z) (nullSentinel S M t) with
    | inr hGe2 =>
      exact Nat.le_trans (nullDistDP_le_sentinel S M t M.nodes.length x z)
        (Nat.le_trans hGe2 (Nat.le_add_left _ _))
    | inl hLt2 =>
      obtain ⟨vs₁, _, hP₁, hN₁⟩ := nullDistDP_sound S M t M.nodes.length x y hLt1
      obtain ⟨vs₂, _, hP₂, hN₂⟩ := nullDistDP_sound S M t M.nodes.length y z hLt2
      obtain ⟨hPZ, hNZ⟩ := zigzag_append S t vs₁ vs₂ x y z hP₁ hP₂
      have hLe := nullDist_le_of_path S M t hPZ
      rw [hNZ, hN₁, hN₂] at hLe
      exact hLe

/-- **Metric Law 4 (`nullDist_causal_eq_time_diff`, `0` axioms):**
Along any causal relation `S.prec x y`, the discrete Sormani–Vega null distance collapses
exactly to the time difference `t.val y - t.val x`. -/
theorem nullDist_causal_eq_time_diff (S : DiscreteLorentzianSpace) (M : CausalMesh S)
    (t : TimeFunc S) {x y : S.X} (hPrec : S.prec x y) :
    nullDist S M t x y = t.val y - t.val x := by
  have hUpper : nullDist S M t x y ≤ t.val y - t.val x := by
    have hPath : ZigzagPath S x y [y] := ⟨.inl hPrec, rfl⟩
    have hLe := nullDist_le_of_path S M t hPath
    have hLen : pathNullLen S t x [y] = t.val y - t.val x := by
      change natDist (t.val x) (t.val y) + 0 = t.val y - t.val x
      rw [Nat.add_zero, natDist_eq_sub_of_lt (t.strict_mono x y hPrec)]
    exact hLen ▸ hLe
  have hPosNodes : 1 ≤ M.nodes.length := by
    cases hNodes : M.nodes with
    | nil =>
      have hMem := M.complete x
      rw [hNodes] at hMem
      exact absurd hMem ListTests.not_mem_nil
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hValBound : t.val y - t.val x < nullSentinel S M t := by
    have hMax : t.val y ≤ CoreHelpers.foldNatMax M.nodes t.val :=
      CoreHelpers.le_foldNatMax_of_mem (M.complete y)
    have hMul : CoreHelpers.foldNatMax M.nodes t.val ≤
        M.nodes.length * CoreHelpers.foldNatMax M.nodes t.val :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hPosNodes)
    have hSub : t.val y - t.val x ≤ t.val y := Nat.sub_le _ _
    exact Nat.lt_succ_of_le (Nat.le_trans hSub (Nat.le_trans hMax hMul))
  have hLower : t.val y - t.val x ≤ nullDist S M t x y := by
    have hLt : nullDist S M t x y < nullSentinel S M t := Nat.lt_of_le_of_lt hUpper hValBound
    obtain ⟨vs, _, hPath, hNull⟩ := nullDistDP_sound S M t M.nodes.length x y hLt
    have hTri := natDist_le_pathNullLen S t vs x y hPath
    rw [hNull, natDist_eq_sub_of_lt (t.strict_mono x y hPrec)] at hTri
    exact hTri
  exact Nat.le_antisymm hUpper hLower

end CausalContinuumPreGeometry
