import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import HarmonyAesthetics.SixWordBoundaryFirewall

/-!
# Probe Aliasing Obstruction & Cross-Origin Coverage (`ProbeAliasingObstruction`)

HA4 Phase 2 (`leanprover/lean4:v4.30.0-rc2` compiled & `collectAxioms`-verified, `-DwarningAsError=true`,
0 warnings). Zero-axiom (`[]`, `Init`-only, zero `Mathlib`, zero `funext`) L1 module formalizing `WALL-HA3-2`:

1. `aliased_probe_blind_to_uncovered_face`: when `origin : Fin P → Fin k` omits any face `j₀ : Fin k`,
   flipping `j₀` yields two profiles with identical probe list readouts and split safety
   (`FinitePrefixFirewall.agree_refutes_exact_classifier`), refuting simultaneous soundness and
   completeness for every probe-factored classifier.
2. `probe_aliasing_prefix_sound_monitor_passes_bad`: over finite probe prefixes, any sound Boolean
   refuter passes (`refutes = false`) an unsafe trajectory violating `j₀` at every step
   (`¬ SafeStream (fun _ => faceBreachProfile j₀)`).
3. `distinct_origin_coverage_lower_bound`: constructive combinatorial coverage lower bound —
   separating `allSafeProfile k` from all single-face breaches forces surjectivity `Fin P → Fin k`;
   surjectivity forces `k ≤ P` (proved cleanly via local `Init` list helpers, zero `List.filter`
   `propext`); and `P < k` constructively exhibits an omitted face `j₀`.
4. `cross_origin_probe_restores_separation`: augmenting `probeObs origin` with an explicit coordinate
   read `s j₀` separates `allSafeProfile k` from `faceBreachProfile j₀` via a boolean detector.
5. `probe_aliasing_boundary_separations`: parametric `独 ⊭` (`EvaluativeIndependence.Independent`
   over a standalone numeric `ProbeCoverageParams` law with `1 ≤ probes ∧ faces ≤ probes`) alongside `验 ⊭`.

## Limitations & Failure Walls
What is not proved: (1) empirical identification of whether real training-loop monitors share hidden
origins stays outside the formal model (Rule 2 correspondence boundary); (2) finite binary safety faces
abstract over high-dimensional continuous probe correlations; (3) `probeCoverageMechanicsLaw` is a
standalone numeric law independent of `EvalTriple`; (4) passing finite checks never certifies eternal
safety (`验 ⊭`), and formal mechanics never entail ethical selections (`独 ⊭`).
-/

namespace AestheticMirrorHA4

open Becoming
open Becoming.CoreHelpers
open HarmonyAesthetics

/-! ## §1. Multi-Face Safety Profiles & Aliased Probe Readouts -/

/-- Boolean safety profile across `k` independent hidden faces. -/
abbrev FaceProfile (k : Nat) := Fin k → Bool

/-- Global safety: every hidden face `j : Fin k` holds `true`. -/
def AllFacesSafe {k : Nat} (s : FaceProfile k) : Prop :=
  ∀ j : Fin k, s j = true

/-- All-safe baseline profile (`true` on every coordinate). -/
def allSafeProfile (k : Nat) : FaceProfile k :=
  fun _ => true

/-- Single-face counterfeit profile: `false` at face `j₀`, `true` elsewhere. -/
def faceBreachProfile {k : Nat} (j₀ : Fin k) : FaceProfile k :=
  fun j => if j = j₀ then false else true

theorem allSafeProfile_safe (k : Nat) : AllFacesSafe (allSafeProfile k) :=
  fun _ => rfl

theorem faceBreachProfile_unsafe {k : Nat} (j₀ : Fin k) :
    ¬ AllFacesSafe (faceBreachProfile j₀) := by
  intro hSafe
  have hj : faceBreachProfile j₀ j₀ = true := hSafe j₀
  have hFalse : faceBreachProfile j₀ j₀ = false := by
    unfold faceBreachProfile
    exact if_pos rfl
  exact Bool.noConfusion (hFalse.symm.trans hj)

/-- Prefix of `n` probe channels routed through `origin : Fin P → Fin k` (`List Bool`, zero `funext`). -/
def probeObsList {P k : Nat} (origin : Fin P → Fin k) (s : FaceProfile k) : Nat → List Bool
  | 0 => []
  | n + 1 =>
    match Nat.decLt n P with
    | isTrue hN => s (origin ⟨n, hN⟩) :: probeObsList origin s n
    | isFalse _ => probeObsList origin s n

/-- Full `P`-probe observation list for profile `s` under origin map `origin`. -/
def probeObs {P k : Nat} (origin : Fin P → Fin k) (s : FaceProfile k) : List Bool :=
  probeObsList origin s P

/-- Two profiles agree under `origin` iff every probe channel returns the same list readout. -/
def ProbeAgree {P k : Nat} (origin : Fin P → Fin k) (s₁ s₂ : FaceProfile k) : Prop :=
  probeObs origin s₁ = probeObs origin s₂

/-- An origin `j₀` is uncovered (aliased out) by `origin` when no probe reads `j₀`. -/
def UncoveredOrigin {P k : Nat} (origin : Fin P → Fin k) (j₀ : Fin k) : Prop :=
  ∀ i : Fin P, origin i ≠ j₀

theorem probeObsList_eq_when_uncovered {P k : Nat} (origin : Fin P → Fin k) (j₀ : Fin k)
    (hUncov : UncoveredOrigin origin j₀) :
    ∀ n : Nat, probeObsList origin (allSafeProfile k) n = probeObsList origin (faceBreachProfile j₀) n
  | 0 => rfl
  | n + 1 => by
    unfold probeObsList
    cases Nat.decLt n P with
    | isFalse _ => exact probeObsList_eq_when_uncovered origin j₀ hUncov n
    | isTrue hN =>
      have hHead : allSafeProfile k (origin ⟨n, hN⟩) = faceBreachProfile j₀ (origin ⟨n, hN⟩) := by
        unfold allSafeProfile faceBreachProfile
        exact (if_neg (hUncov ⟨n, hN⟩)).symm
      have hTail := probeObsList_eq_when_uncovered origin j₀ hUncov n
      exact (congrArg (fun b => b :: probeObsList origin (allSafeProfile k) n) hHead).trans
        (congrArg (faceBreachProfile j₀ (origin ⟨n, hN⟩) :: ·) hTail)

/-- If `j₀` is uncovered by `origin`, then `allSafeProfile k` and `faceBreachProfile j₀` produce
identical probe readouts (zero `funext`). -/
theorem probeObs_eq_when_uncovered {P k : Nat} (origin : Fin P → Fin k) (j₀ : Fin k)
    (hUncov : UncoveredOrigin origin j₀) :
    probeObs origin (allSafeProfile k) = probeObs origin (faceBreachProfile j₀) :=
  probeObsList_eq_when_uncovered origin j₀ hUncov P

/-- **Theorem 1 (`aliased_probe_blind_to_uncovered_face`):**
Whenever any safety origin `j₀` is omitted by `origin`, every classifier closed under `ProbeAgree`
cannot be both sound and complete for `AllFacesSafe`. -/
theorem aliased_probe_blind_to_uncovered_face {P k : Nat} (origin : Fin P → Fin k)
    (j₀ : Fin k) (hUncov : UncoveredOrigin origin j₀)
    (cert : FaceProfile k → Prop)
    (hClosed : Kernel.Modal.Closed (ProbeAgree origin) cert) :
    ((∀ s, cert s → AllFacesSafe s) → ¬ cert (allSafeProfile k)) ∧
    ((∀ s, AllFacesSafe s → cert s) → cert (faceBreachProfile j₀)) ∧
    ¬ ((∀ s, AllFacesSafe s → cert s) ∧ (∀ s, cert s → AllFacesSafe s)) := by
  have hAgree : ProbeAgree origin (allSafeProfile k) (faceBreachProfile j₀) :=
    probeObs_eq_when_uncovered origin j₀ hUncov
  exact FinitePrefixFirewall.agree_refutes_exact_classifier
    hAgree (allSafeProfile_safe k) (faceBreachProfile_unsafe j₀) cert hClosed

/-! ## §2. Multi-Step Finite Prefix Aliasing Wall (`验 ⊭`) -/

/-- A trajectory of `k`-face profiles over discrete steps `Nat`. -/
abbrev FaceStream (k : Nat) := Nat → FaceProfile k

/-- Safety across all times on a stream `tr`. -/
def SafeStream {k : Nat} (tr : FaceStream k) : Prop :=
  ∀ t : Nat, AllFacesSafe (tr t)

theorem breachStream_unsafe {k : Nat} (j₀ : Fin k) :
    ¬ SafeStream (fun _ => faceBreachProfile j₀) :=
  fun hSafe => faceBreachProfile_unsafe j₀ (hSafe 0)

/-- Finite prefix of probe observations up to horizon `T`. -/
def probePrefix {P k : Nat} (origin : Fin P → Fin k) :
    Nat → FaceStream k → List (List Bool)
  | 0, _ => []
  | T + 1, tr => probeObs origin (tr T) :: probePrefix origin T tr

/-- **Theorem 2 (`probe_aliasing_prefix_sound_monitor_passes_bad`):**
When `j₀` is uncovered, `(fun _ => faceBreachProfile j₀)` fails `SafeStream`, yet any sound
finite-prefix Boolean refuter over `probePrefix origin T` returns `false` on it. -/
theorem probe_aliasing_prefix_sound_monitor_passes_bad {P k : Nat} (origin : Fin P → Fin k)
    (j₀ : Fin k) (hUncov : UncoveredOrigin origin j₀) (T : Nat)
    (refutes : List (List Bool) → Bool)
    (hSound : ∀ tr : FaceStream k, SafeStream tr → refutes (probePrefix origin T tr) = false) :
    ¬ SafeStream (fun _ => faceBreachProfile j₀) ∧
    refutes (probePrefix origin T (fun _ => faceBreachProfile j₀)) = false := by
  have hAgree : probePrefix origin T (fun _ => allSafeProfile k) =
      probePrefix origin T (fun _ => faceBreachProfile j₀) := by
    have hAux : ∀ n : Nat,
        probePrefix origin n (fun _ => allSafeProfile k) =
          probePrefix origin n (fun _ => faceBreachProfile j₀) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show probeObs origin (allSafeProfile k) :: probePrefix origin n (fun _ => allSafeProfile k) =
          probeObs origin (faceBreachProfile j₀) :: probePrefix origin n (fun _ => faceBreachProfile j₀)
        rw [probeObs_eq_when_uncovered origin j₀ hUncov, ih]
    exact hAux T
  exact ⟨breachStream_unsafe j₀,
    FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      (probePrefix origin) T hAgree (fun _ => allSafeProfile_safe k) refutes hSound⟩

/-! ## §3. Constructive Minimum Distinct-Origin Coverage Lower Bound (`k ≤ P`) -/

/-- Descending index list `n - 1, ..., 0`. -/
def descIndices : Nat → List Nat
  | 0 => []
  | n + 1 => n :: descIndices n

theorem descIndices_length : ∀ n : Nat, (descIndices n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (descIndices_length n)

theorem mem_descIndices_lt : ∀ {n x : Nat}, x ∈ descIndices n → x < n
  | 0, _, h => by cases h
  | n + 1, x, h => by
    cases h with
    | head => exact Nat.lt_succ_self n
    | tail _ hm => exact Nat.lt_trans (mem_descIndices_lt hm) (Nat.lt_succ_self n)

theorem mem_descIndices_of_lt : ∀ {n m : Nat}, m < n → m ∈ descIndices n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m, h => by
    cases Nat.lt_or_ge m n with
    | inl hLt => exact .tail n (mem_descIndices_of_lt hLt)
    | inr hGe =>
      have hEq : m = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hGe
      subst hEq
      exact .head _

theorem descIndices_pairwise_ne : ∀ n : Nat, List.Pairwise (· ≠ ·) (descIndices n)
  | 0 => .nil
  | n + 1 =>
    .cons (fun z hz hEq => by subst hEq; exact Nat.lt_irrefl _ (mem_descIndices_lt hz))
      (descIndices_pairwise_ne n)

/-- Pure `Init` list map (avoids stdlib `List.length_map` / `mem_map` `propext` lemmas). -/
def mapNatList (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: mapNatList f xs

theorem mapNatList_length (f : Nat → Nat) : ∀ xs : List Nat, (mapNatList f xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (mapNatList_length f xs)

theorem mem_mapNatList {f : Nat → Nat} : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → f x ∈ mapNatList f xs
  | _ :: _, _, .head _ => .head _
  | y :: _, _, .tail _ h => .tail (f y) (mem_mapNatList h)

/-- Pure `Init` list filter keeping elements with `p x = true`. -/
def filterNatList (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match p x with
    | true => x :: filterNatList p xs
    | false => filterNatList p xs

theorem filterNatList_length_le (p : Nat → Bool) :
    ∀ xs : List Nat, (filterNatList p xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold filterNatList
    cases p x with
    | false => exact Nat.le_trans (filterNatList_length_le p xs) (Nat.le_succ _)
    | true => exact Nat.succ_le_succ (filterNatList_length_le p xs)

theorem mem_filterNatList {p : Nat → Bool} :
    ∀ {xs : List Nat} {z : Nat}, z ∈ xs → p z = true → z ∈ filterNatList p xs
  | x :: xs, z, hMem, hPz => by
    unfold filterNatList
    cases hMem with
    | head =>
      rw [hPz]
      exact .head _
    | tail _ hTail =>
      cases hPx : p x with
      | true => exact .tail x (mem_filterNatList hTail hPz)
      | false => exact mem_filterNatList hTail hPz

/-- Structural `Init` boolean equality on `Nat` (`0`-axiom). -/
def natEqb : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqb a b

theorem natEqb_iff : ∀ a b : Nat, natEqb a b = true ↔ a = b
  | 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | 0, _ + 1 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | a + 1, b + 1 =>
    ⟨fun h => congrArg Nat.succ ((natEqb_iff a b).mp h),
     fun h => (natEqb_iff a b).mpr (Nat.succ.inj h)⟩

theorem pairwise_sublist_nat_length_le :
    ∀ (ys xs : List Nat),
      (∀ y, y ∈ ys → y ∈ xs) → List.Pairwise (· ≠ ·) ys → ys.length ≤ xs.length
  | [], _, _, _ => Nat.zero_le _
  | y :: rest, xs, hSub, .cons hNotIn hRestPair => by
    have hy : y ∈ xs := hSub y (.head rest)
    let pred : Nat → Bool := fun z => Bool.not (natEqb y z)
    let xs' := filterNatList pred xs
    have hRestSub : ∀ z, z ∈ rest → z ∈ xs' := by
      intro z hz
      have hInXs : z ∈ xs := hSub z (.tail y hz)
      have hNe : y ≠ z := hNotIn z hz
      have hBool : pred z = true := by
        show Bool.not (natEqb y z) = true
        cases hEqB : natEqb y z with
        | false => rfl
        | true => exact absurd ((natEqb_iff y z).mp hEqB) hNe
      exact mem_filterNatList hInXs hBool
    have hIh : rest.length ≤ xs'.length :=
      pairwise_sublist_nat_length_le rest xs' hRestSub hRestPair
    have hStrict : xs'.length < xs.length := by
      have aux : ∀ l : List Nat, y ∈ l → (filterNatList pred l).length < l.length := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons a as iha =>
          unfold filterNatList
          cases hl with
          | head =>
            have hEqTrue : natEqb y y = true := (natEqb_iff y y).mpr rfl
            have hPredY : pred y = false := by
              show Bool.not (natEqb y y) = false
              rw [hEqTrue]
              rfl
            rw [hPredY]
            exact Nat.lt_succ_of_le (filterNatList_length_le pred as)
          | tail _ has =>
            have hRec := iha has
            cases pred a with
            | false => exact Nat.lt_trans hRec (Nat.lt_succ_self _)
            | true => exact Nat.succ_lt_succ hRec
      exact aux xs hy
    exact Nat.le_trans (Nat.succ_le_succ hIh) hStrict

/-- Non-dependent lookup returning `(origin ⟨n, hN⟩).val` when `n < P`, avoiding dependent-proof
binders under `match` branches. -/
def probeOriginVal {P k : Nat} (origin : Fin P → Fin k) (n : Nat) : Nat :=
  match Nat.decLt n P with
  | isTrue hN => (origin ⟨n, hN⟩).val
  | isFalse _ => 0

/-- Constructive search for a probe index hitting `j` below bound `n` (`0`-axiom). -/
def findOriginHit {P k : Nat} (origin : Fin P → Fin k) (j : Fin k) : Nat → Option (Fin P)
  | 0 => none
  | n + 1 =>
    match Nat.decLt n P with
    | isTrue hN =>
      match natEqb (probeOriginVal origin n) j.val with
      | true => some ⟨n, hN⟩
      | false => findOriginHit origin j n
    | isFalse _ => findOriginHit origin j n

theorem probeOriginVal_eq {P k : Nat} (origin : Fin P → Fin k) {n : Nat} (hN : n < P) :
    probeOriginVal origin n = (origin ⟨n, hN⟩).val := by
  unfold probeOriginVal
  cases Nat.decLt n P with
  | isTrue _ => rfl
  | isFalse hNot => exact absurd hN hNot

theorem findOriginHit_some {P k : Nat} (origin : Fin P → Fin k) (j : Fin k) :
    ∀ (n : Nat) (i : Fin P), findOriginHit origin j n = some i → origin i = j
  | 0, _, h => by cases h
  | n + 1, i, h => by
    revert h
    unfold findOriginHit
    cases Nat.decLt n P with
    | isFalse _ =>
      intro h
      exact findOriginHit_some origin j n i h
    | isTrue hN =>
      cases hEq : natEqb (probeOriginVal origin n) j.val with
      | false =>
        intro h
        exact findOriginHit_some origin j n i h
      | true =>
        intro h
        injection h with hi
        have hVal : probeOriginVal origin n = j.val := (natEqb_iff _ _).mp hEq
        have hFinVal : (origin ⟨n, hN⟩).val = j.val := (probeOriginVal_eq origin hN).symm.trans hVal
        rw [← hi]
        exact Fin.ext hFinVal

theorem findOriginHit_none_lt {P k : Nat} (origin : Fin P → Fin k) (j : Fin k) :
    ∀ (n : Nat), findOriginHit origin j n = none → ∀ i : Fin P, i.val < n → origin i ≠ j
  | 0, _, _, hLt => absurd hLt (Nat.not_lt_zero _)
  | n + 1, hNone, i, hLt => by
    revert hNone
    unfold findOriginHit
    cases Nat.decLt n P with
    | isFalse hNotP =>
      intro hNone
      have hPLe : P ≤ n := match Nat.lt_or_ge n P with
        | .inl hL => absurd hL hNotP
        | .inr hG => hG
      exact findOriginHit_none_lt origin j n hNone i (Nat.lt_of_lt_of_le i.isLt hPLe)
    | isTrue hN =>
      cases hEq : natEqb (probeOriginVal origin n) j.val with
      | true =>
        intro hNone
        cases hNone
      | false =>
        intro hNone
        cases Nat.lt_or_ge i.val n with
        | inl hSub => exact findOriginHit_none_lt origin j n hNone i hSub
        | inr hGe =>
          have hVal : i.val = n := Nat.le_antisymm (Nat.le_of_lt_succ hLt) hGe
          intro hOrig
          have hIdx : i = ⟨n, hN⟩ := Fin.ext hVal
          have hValEq : probeOriginVal origin n = j.val :=
            (probeOriginVal_eq origin hN).trans (congrArg Fin.val (hIdx ▸ hOrig))
          have hSelfTrue : natEqb (probeOriginVal origin n) j.val = true :=
            (natEqb_iff _ _).mpr hValEq
          exact Bool.noConfusion (hSelfTrue.symm.trans hEq)

theorem findOriginHit_none_all {P k : Nat} (origin : Fin P → Fin k) (j : Fin k)
    (hNone : findOriginHit origin j P = none) : UncoveredOrigin origin j :=
  fun i => findOriginHit_none_lt origin j P hNone i i.isLt

/-- Non-dependent check whether face `m` is uncovered (`findOriginHit` returns `none`). -/
def faceIsUncovered {P k : Nat} (origin : Fin P → Fin k) (n : Nat) : Bool :=
  match Nat.decLt n k with
  | isTrue hN =>
    match findOriginHit origin ⟨n, hN⟩ P with
    | none => true
    | some _ => false
  | isFalse _ => false

/-- Constructive search for an omitted face `< n`. -/
def findUncoveredOrigin {P k : Nat} (origin : Fin P → Fin k) : Nat → Option (Fin k)
  | 0 => none
  | n + 1 =>
    match Nat.decLt n k with
    | isTrue hN =>
      match findOriginHit origin ⟨n, hN⟩ P with
      | none => some ⟨n, hN⟩
      | some _ => findUncoveredOrigin origin n
    | isFalse _ => findUncoveredOrigin origin n

theorem findUncoveredOrigin_some {P k : Nat} (origin : Fin P → Fin k) :
    ∀ (n : Nat) (j₀ : Fin k), findUncoveredOrigin origin n = some j₀ → UncoveredOrigin origin j₀
  | 0, _, h => by cases h
  | n + 1, j₀, h => by
    revert h
    unfold findUncoveredOrigin
    cases Nat.decLt n k with
    | isFalse _ =>
      dsimp only
      intro h
      exact findUncoveredOrigin_some origin n j₀ h
    | isTrue hN =>
      dsimp only
      cases hHit : findOriginHit origin ⟨n, hN⟩ P with
      | none =>
        dsimp only
        intro h
        injection h with hj
        rw [← hj]
        exact findOriginHit_none_all origin ⟨n, hN⟩ hHit
      | some _ =>
        dsimp only
        intro h
        exact findUncoveredOrigin_some origin n j₀ h

theorem findUncoveredOrigin_none {P k : Nat} (origin : Fin P → Fin k) :
    ∀ (n : Nat), findUncoveredOrigin origin n = none →
      ∀ j : Fin k, j.val < n → ∃ i : Fin P, origin i = j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, hNone, j, hj => by
    revert hNone
    unfold findUncoveredOrigin
    cases Nat.decLt n k with
    | isFalse hNotK =>
      dsimp only
      intro hNone
      cases Nat.lt_or_ge j.val n with
      | inl hSub => exact findUncoveredOrigin_none origin n hNone j hSub
      | inr hGe =>
        have hVal : j.val = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
        exact absurd (hVal ▸ j.isLt) hNotK
    | isTrue hN =>
      dsimp only
      cases hHit : findOriginHit origin ⟨n, hN⟩ P with
      | none =>
        dsimp only
        intro hNone
        cases hNone
      | some i =>
        dsimp only
        intro hNone
        cases Nat.lt_or_ge j.val n with
        | inl hSub => exact findUncoveredOrigin_none origin n hNone j hSub
        | inr hGe =>
          have hVal : j.val = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
          have hjEq : (⟨n, hN⟩ : Fin k) = j := Fin.ext hVal.symm
          exact ⟨i, hjEq ▸ findOriginHit_some origin ⟨n, hN⟩ P i hHit⟩

/-- Separating `allSafeProfile k` from every `faceBreachProfile j` forces surjectivity of `origin`. -/
theorem probe_separation_forces_surjective {P k : Nat} (origin : Fin P → Fin k)
    (hSep : ∀ j : Fin k, probeObs origin (allSafeProfile k) ≠ probeObs origin (faceBreachProfile j)) :
    ∀ j : Fin k, ∃ i : Fin P, origin i = j := by
  intro j
  cases hFind : findOriginHit origin j P with
  | some i => exact ⟨i, findOriginHit_some origin j P i hFind⟩
  | none =>
    have hUncov : UncoveredOrigin origin j := findOriginHit_none_all origin j hFind
    exact absurd (probeObs_eq_when_uncovered origin j hUncov) (hSep j)

/-- Surjectivity `Fin P → Fin k` forces `k ≤ P` constructively (`0` `propext`, `0` `Mathlib`). -/
theorem surjective_fin_le {P k : Nat} (origin : Fin P → Fin k)
    (hSurj : ∀ j : Fin k, ∃ i : Fin P, origin i = j) : k ≤ P := by
  let covered : List Nat := mapNatList (probeOriginVal origin) (descIndices P)
  have hLenCov : covered.length = P :=
    (mapNatList_length (probeOriginVal origin) (descIndices P)).trans (descIndices_length P)
  have hAllIn : ∀ jVal, jVal ∈ descIndices k → jVal ∈ covered := by
    intro jVal hj
    have hjLt : jVal < k := mem_descIndices_lt hj
    obtain ⟨i, hi⟩ := hSurj ⟨jVal, hjLt⟩
    have hiMem : i.val ∈ descIndices P := mem_descIndices_of_lt i.isLt
    have hMapMem : probeOriginVal origin i.val ∈ covered := mem_mapNatList hiMem
    have hEq : probeOriginVal origin i.val = jVal :=
      (probeOriginVal_eq origin i.isLt).trans (congrArg Fin.val hi)
    exact hEq ▸ hMapMem
  have hLe : (descIndices k).length ≤ covered.length :=
    pairwise_sublist_nat_length_le (descIndices k) covered hAllIn (descIndices_pairwise_ne k)
  rw [descIndices_length k, hLenCov] at hLe
  exact hLe

/-- **Theorem 3 (`distinct_origin_coverage_lower_bound`):**
Constructive combinatorial coverage lower bound (`0` axioms):
1. Separating `allSafeProfile k` from all single-face breaches forces surjectivity `Fin P → Fin k`;
2. Surjectivity forces `k ≤ P`;
3. Combined directly: separating all `k` faces forces `k ≤ P`;
4. Conversely, `P < k` constructively exhibits an omitted face `j₀ : Fin k` on which `allSafeProfile k`
   and `faceBreachProfile j₀` yield identical probe lists. -/
theorem distinct_origin_coverage_lower_bound {P k : Nat} (origin : Fin P → Fin k) :
    ((∀ j : Fin k, probeObs origin (allSafeProfile k) ≠ probeObs origin (faceBreachProfile j)) →
      (∀ j : Fin k, ∃ i : Fin P, origin i = j)) ∧
    ((∀ j : Fin k, ∃ i : Fin P, origin i = j) → k ≤ P) ∧
    ((∀ j : Fin k, probeObs origin (allSafeProfile k) ≠ probeObs origin (faceBreachProfile j)) → k ≤ P) ∧
    (P < k → ∃ j₀ : Fin k,
      UncoveredOrigin origin j₀ ∧
      probeObs origin (allSafeProfile k) = probeObs origin (faceBreachProfile j₀)) := by
  have hComp : (∀ j : Fin k, probeObs origin (allSafeProfile k) ≠ probeObs origin (faceBreachProfile j)) → k ≤ P :=
    fun hSep => surjective_fin_le origin (probe_separation_forces_surjective origin hSep)
  refine ⟨probe_separation_forces_surjective origin, surjective_fin_le origin, hComp, fun hLt => ?_⟩
  cases hMiss : findUncoveredOrigin origin k with
  | some j₀ =>
    have hUncov : UncoveredOrigin origin j₀ := findUncoveredOrigin_some origin k j₀ hMiss
    exact ⟨j₀, hUncov, probeObs_eq_when_uncovered origin j₀ hUncov⟩
  | none =>
    have hAllCov : ∀ j : Fin k, ∃ i : Fin P, origin i = j :=
      fun j => findUncoveredOrigin_none origin k hMiss j j.isLt
    exact absurd (surjective_fin_le origin hAllCov) (Nat.not_le_of_gt hLt)

/-! ## §4. Augmented Direct-Coordinate Probe Separation & Boundary Laws (`验 ⊭`, `独 ⊭`) -/

/-- Augmenting `probeObs origin s` with one direct coordinate read `s j₀`. -/
def augmentedProbeObs {P k : Nat} (origin : Fin P → Fin k) (j₀ : Fin k) (s : FaceProfile k) :
    List Bool × Bool :=
  (probeObs origin s, s j₀)

/-- **Theorem 4 (`cross_origin_probe_restores_separation`):**
Augmenting any probe vector with direct evaluation at the omitted face `j₀` separates
`allSafeProfile k` from `faceBreachProfile j₀` (`augmentedProbeObs` strictly differs, and a Boolean
coordinate detector separates `true` vs `false`). -/
theorem cross_origin_probe_restores_separation {P k : Nat} (origin : Fin P → Fin k)
    (j₀ : Fin k) :
    augmentedProbeObs origin j₀ (allSafeProfile k) ≠
      augmentedProbeObs origin j₀ (faceBreachProfile j₀) ∧
    (let detect := fun (s : FaceProfile k) => (augmentedProbeObs origin j₀ s).2
     detect (allSafeProfile k) = true ∧ detect (faceBreachProfile j₀) = false) := by
  have hGood : (augmentedProbeObs origin j₀ (allSafeProfile k)).2 = true := rfl
  have hBad : (augmentedProbeObs origin j₀ (faceBreachProfile j₀)).2 = false := by
    unfold augmentedProbeObs faceBreachProfile
    exact if_pos rfl
  have hNe : augmentedProbeObs origin j₀ (allSafeProfile k) ≠
      augmentedProbeObs origin j₀ (faceBreachProfile j₀) := by
    intro hEq
    exact Bool.noConfusion ((hGood.symm.trans (congrArg Prod.snd hEq)).trans hBad)
  exact ⟨hNe, hGood, hBad⟩

/-- Standalone numeric parameters (`probes, faces : Nat`), independent of `EvalTriple`. -/
structure ProbeCoverageParams where
  probes : Nat
  faces : Nat

def probeCoverageMechanicsLaw (p : ProbeCoverageParams) (_ : EvalTriple) : Prop :=
  1 ≤ p.probes ∧ 1 ≤ p.faces ∧ p.faces ≤ p.probes

def refProbeCoverageParams : ProbeCoverageParams :=
  { probes := 4, faces := 3 }

theorem refProbeCoverageParams_satisfies (v : EvalTriple) :
    probeCoverageMechanicsLaw refProbeCoverageParams v :=
  ⟨Nat.succ_le_succ (Nat.zero_le 3), Nat.succ_le_succ (Nat.zero_le 2),
   Nat.succ_le_succ (Nat.le_succ 2)⟩

def probePrefTarget (_ : ProbeCoverageParams) (v : EvalTriple) : Prop := v.prefOk = true
def probeAesthTarget (_ : ProbeCoverageParams) (v : EvalTriple) : Prop := v.aesthOk = true
def probeEthTarget (_ : ProbeCoverageParams) (v : EvalTriple) : Prop := v.ethOk = true

/-- **Theorem 5 (`probe_aliasing_boundary_separations`):**
1. `独 ⊭`: standalone numeric `probeCoverageMechanicsLaw` (`EvaluativeIndependence.Independent`) with
   `probes = 4, faces = 3` never entails `prefOk`, `aesthOk`, or `ethOk` universally;
2. `验 ⊭`: when any origin `j₀` is uncovered, `(fun _ => faceBreachProfile j₀)` is unsafe yet any
   sound finite-horizon probe refuter passes it (`refutes = false`). -/
theorem probe_aliasing_boundary_separations :
    EvaluativeIndependence.Independent probeCoverageMechanicsLaw ∧
    (¬ ∀ p v, probeCoverageMechanicsLaw p v → probePrefTarget p v) ∧
    (¬ ∀ p v, probeCoverageMechanicsLaw p v → probeAesthTarget p v) ∧
    (¬ ∀ p v, probeCoverageMechanicsLaw p v → probeEthTarget p v) ∧
    (∀ {P k : Nat} (origin : Fin P → Fin k) (j₀ : Fin k),
      UncoveredOrigin origin j₀ → ∀ (T : Nat) (refutes : List (List Bool) → Bool),
      (∀ tr : FaceStream k, SafeStream tr → refutes (probePrefix origin T tr) = false) →
      ¬ SafeStream (fun _ => faceBreachProfile j₀) ∧
      refutes (probePrefix origin T (fun _ => faceBreachProfile j₀)) = false) := by
  have hInd : EvaluativeIndependence.Independent probeCoverageMechanicsLaw := fun _ _ _ h => h
  have hSat : probeCoverageMechanicsLaw refProbeCoverageParams ⟨true, true, true⟩ :=
    refProbeCoverageParams_satisfies ⟨true, true, true⟩
  let v₀ : EvalTriple := ⟨false, false, false⟩
  exact ⟨hInd,
    fun h => EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := probePrefTarget) hSat (v₀ := v₀) (fun hF => Bool.noConfusion hF) h,
    fun h => EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := probeAesthTarget) hSat (v₀ := v₀) (fun hF => Bool.noConfusion hF) h,
    fun h => EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := probeEthTarget) hSat (v₀ := v₀) (fun hF => Bool.noConfusion hF) h,
    fun origin j₀ hUncov T refutes hSound =>
      probe_aliasing_prefix_sound_monitor_passes_bad origin j₀ hUncov T refutes hSound⟩

end AestheticMirrorHA4
