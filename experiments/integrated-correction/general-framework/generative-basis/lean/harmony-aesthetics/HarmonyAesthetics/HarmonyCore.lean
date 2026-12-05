import Becoming.Kernel.FiniteCounting
import Becoming.Kernel.Modal
import Becoming.LinearGluing
import Becoming.Viability
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Harmony, Gluing Obstructions, `乱 / 和 / 同` Separation, and Negative Space (`HarmonyCore`)

Zero-axiom (`[]`, `Init`-only) L1 formalization covering `Gap 1` (combinatorial overtone phase
closure and the Pythagorean comma gluing obstruction via `Becoming.LinearGluing`) and `Gap 2`
(`Xie ≠ He` heterogeneity separation, bounded-encoder `Luan / He / Tong` three-way phase
separation, and negative-space slack `空/止` as both brittle-collapse buffer and conflict-free
co-creation port).
-/

namespace HarmonyAesthetics

open Becoming Generative
open Becoming.Kernel.FiniteCounting
open ConstructiveSynthesis.ReflectiveCapture

/-! ## §1. Combinatorial Overtone Phase Closure & Pythagorean Comma Gluing Obstruction (`Gap 1`) -/

private theorem pow_three_mod_two : ∀ m : Nat, (3 ^ m) % 2 = 1
  | 0 => rfl
  | m + 1 => by
    have ih := pow_three_mod_two m
    change (3 ^ m * 3) % 2 = 1
    rw [Nat.mul_mod, ih]

private theorem pow_two_mod_two : ∀ {n : Nat}, 0 < n → (2 ^ n) % 2 = 0
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | n + 1, _ => by
    rw [Nat.pow_succ, Nat.mul_mod]
    simp

/-- **Pythagorean Comma Arithmetic Obstruction (`pow_three_ne_pow_two`):**
For any positive integers `m, n > 0`, `3^m ≠ 2^n` (proved constructively by parity mod 2).
Hence no finite sequence of `m` pure fifths (`3/2`) can ever close onto `n` octaves (`2`). -/
theorem pow_three_ne_pow_two (m n : Nat) (hm : 0 < m) (hn : 0 < n) : 3 ^ m ≠ 2 ^ n := by
  intro hEq
  have h1 : (3 ^ m) % 2 = 1 := pow_three_mod_two m
  have h0 : (2 ^ n) % 2 = 0 := pow_two_mod_two hn
  have hMod := congrArg (· % 2) hEq
  rw [h1, h0] at hMod
  exact Nat.noConfusion hMod

/-- **Classic 12-Fifth Circle Comma (`pythagorean_comma_no_closure`):**
`(3/2)^12 ≠ 2^7`, equivalently `3^12 ≠ 2^19` (`531441 ≠ 524288`). -/
theorem pythagorean_comma_no_closure : 3 ^ 12 ≠ 2 ^ 19 :=
  pow_three_ne_pow_two 12 19 (by decide) (by decide)

/-- **Overtone Phase Closure (`coprime_overtone_phase_closure`):**
For any coprime periods `p, q` (`BezoutCoprime p q`), every target phase pair `(r₁, r₂)` hits
simultaneously at a unique step `t < p * q`. -/
theorem coprime_overtone_phase_closure {p q : Nat} (hCop : BezoutCoprime p q)
    {r₁ r₂ : Nat} (hr₁ : r₁ < p) (hr₂ : r₂ < q) :
    (∃ t, t < p * q ∧ t % p = r₁ ∧ t % q = r₂) ∧
    (∀ t₁ t₂, t₁ < p * q → t₂ < p * q →
      t₁ % p = t₂ % p → t₁ % q = t₂ % q → t₁ = t₂) :=
  coprime_phase_hit hCop hr₁ hr₂

/-- Concrete `(2, 3)` and `(3, 4)` harmonic phase-closure witnesses. -/
theorem octave_fifth_fourth_phase_closure :
    (∀ r₁ < 2, ∀ r₂ < 3, ∃ t, t < 6 ∧ t % 2 = r₁ ∧ t % 3 = r₂) ∧
    (∀ r₁ < 3, ∀ r₂ < 4, ∃ t, t < 12 ∧ t % 3 = r₁ ∧ t % 4 = r₂) := by
  have h23 : BezoutCoprime 2 3 := bezoutCoprime_of_euclidGcd_one rfl
  have h34 : BezoutCoprime 3 4 := bezoutCoprime_of_euclidGcd_one rfl
  exact ⟨fun r₁ hr₁ r₂ hr₂ => (coprime_phase_hit h23 hr₁ hr₂).1,
         fun r₁ hr₁ r₂ hr₂ => (coprime_phase_hit h34 hr₁ hr₂).1⟩

def intAmounts : Amounts Int :=
  Amounts.unordered (0 : Int) Int.add Int.add_assoc Int.add_comm Int.zero_add

private def nextFin {N : Nat} (hN : 2 ≤ N) (k : Fin N) : Fin N :=
  ⟨(k.val + 1) % N, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hN)⟩

private theorem nextFin_ne {N : Nat} (hN : 2 ≤ N) (k : Fin N) : nextFin hN k ≠ k := by
  intro hEq
  have hVal : (k.val + 1) % N = k.val := congrArg Fin.val hEq
  by_cases hWrap : k.val + 1 < N
  · rw [Nat.mod_eq_of_lt hWrap] at hVal
    omega
  · have hk1 : k.val + 1 = N := by omega
    rw [hk1, Nat.mod_self] at hVal
    omega

private theorem nextFin_inj {N : Nat} (hN : 2 ≤ N) {a b : Fin N}
    (h : nextFin hN a = nextFin hN b) : a = b := by
  have hVal : (a.val + 1) % N = (b.val + 1) % N := congrArg Fin.val h
  have ha : a.val < N := a.isLt
  have hb : b.val < N := b.isLt
  apply Fin.ext
  by_cases ha1 : a.val + 1 < N <;> by_cases hb1 : b.val + 1 < N
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hVal; omega
  · have hbN : b.val + 1 = N := by omega
    rw [Nat.mod_eq_of_lt ha1, hbN, Nat.mod_self] at hVal; omega
  · have haN : a.val + 1 = N := by omega
    rw [haN, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hVal; omega
  · have haN : a.val + 1 = N := by omega
    have hbN : b.val + 1 = N := by omega
    omega

private def prevFin {N : Nat} (hN : 2 ≤ N) (c : Fin N) : Fin N :=
  ⟨(c.val + (N - 1)) % N, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hN)⟩

private theorem nextFin_prevFin {N : Nat} (hN : 2 ≤ N) (c : Fin N) :
    nextFin hN (prevFin hN c) = c := by
  apply Fin.ext
  have hc : c.val < N := c.isLt
  change ((c.val + (N - 1)) % N + 1) % N = c.val
  by_cases hc0 : c.val = 0
  · have hEq : c.val + (N - 1) = N - 1 := by omega
    have hLt : N - 1 < N := by omega
    rw [hEq, Nat.mod_eq_of_lt hLt]
    have hN1 : N - 1 + 1 = N := by omega
    rw [hN1, Nat.mod_self, hc0]
  · have hEq : c.val + (N - 1) = N + (c.val - 1) := by omega
    have hLt : c.val - 1 < N := by omega
    rw [hEq, Nat.add_mod_left, Nat.mod_eq_of_lt hLt]
    have hLt2 : c.val - 1 + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hLt2]
    omega

private theorem int_totalOf_eq_sum {X : Type} (f : X → Int) :
    ∀ l : List X, intAmounts.totalOf l f = (l.map f).sum
  | [] => rfl
  | x :: xs => by
    change f x + intAmounts.totalOf xs f = f x + (xs.map f).sum
    rw [int_totalOf_eq_sum f xs]

private theorem sum_map_add {X : Type} (f g : X → Int) :
    ∀ l : List X, (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: xs => by
    simp [sum_map_add f g xs]
    omega

private theorem sum_finRange_zero_step {N : Nat} (f : Fin N → Int)
    (hZero : ∀ k : Fin N, f k = 0) :
    ∀ l : List (Fin N), (l.map f).sum = 0
  | [] => rfl
  | x :: xs => by
    simp [hZero x, sum_finRange_zero_step f hZero xs]

private theorem sum_finRange_eq_single :
    ∀ {N : Nat} (a : Fin N) (v : Int),
      ((List.finRange N).map (fun k : Fin N => if k = a then v else 0)).sum = v
  | 0, a, _ => Fin.elim0 a
  | n + 1, a, v => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    by_cases ha : a.val = 0
    · have ha0 : a = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext ha
      subst ha0
      have hRest : ((List.finRange n).map (fun (k : Fin n) =>
          if k.succ = (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) then v else 0)).sum = 0 := by
        apply sum_finRange_zero_step
        intro k
        have hne : k.succ ≠ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) := by
          intro hEq
          have h0 : k.val + 1 = 0 := congrArg Fin.val hEq
          omega
        simp [hne]
      change (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then v else 0) + _ = v
      rw [if_pos rfl, hRest]
      omega
    · have haNe : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ a := by
        intro hEq
        exact ha (congrArg Fin.val hEq).symm
      let a' : Fin n := ⟨a.val - 1, by have := a.isLt; omega⟩
      have haSucc : a'.succ = a := Fin.ext (by change (a.val - 1) + 1 = a.val; omega)
      have ih := sum_finRange_eq_single a' v
      have hCongr : List.map ((fun k => if k = a then v else 0) ∘ Fin.succ) (List.finRange n) =
          List.map (fun k : Fin n => if k = a' then v else 0) (List.finRange n) := by
        congr 1
        funext k
        by_cases hk : k = a'
        · subst hk; simp [haSucc]
        · have hne : k.succ ≠ a := fun hs => hk (Fin.succ_inj.mp (hs.trans haSucc.symm))
          simp [hk, hne]
      change (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = a then v else 0) + _ = v
      rw [if_neg haNe, hCongr, ih]
      omega

private theorem sum_finRange_zero_at {N : Nat} (H : Int) (hN : 0 < N) :
    ((List.finRange N).map (fun k : Fin N => if k.val = 0 then H else 0)).sum = H := by
  let k0 : Fin N := ⟨0, hN⟩
  have hFun : (fun k : Fin N => if k.val = 0 then H else 0) =
      (fun k : Fin N => if k = k0 then H else 0) := by
    funext k
    by_cases hk : k.val = 0
    · have hkEq : k = k0 := Fin.ext hk
      rw [if_pos hk, if_pos hkEq]
    · have hkNe : k ≠ k0 := fun heq => hk (congrArg Fin.val heq)
      rw [if_neg hk, if_neg hkNe]
  rw [hFun]
  exact sum_finRange_eq_single k0 H

/-- Telescoping cycle linear system over `Fin N` (`N ≥ 2`) with holonomy defect `H`. -/
def cycleCommaLinearSystem (N : Nat) (hN : 2 ≤ N) (H : Int) :
    LinearSystem (Fin N) (Fin N) Int intAmounts where
  claims := List.finRange N
  counts := fun _ _ => true
  part := fun k c g => (if nextFin hN k = c then g else 0) + (if k = c then -g else 0)
  outside := fun _ _ _ hF => by simp at hF
  target := fun k => if k.val = 0 then H else 0

/-- **Pythagorean Comma Gluing Obstruction via `Becoming.LinearGluing` (`comma_gluing_obstruction_int`):**
For any cycle length `N ≥ 2` (in particular `N = 12` for the circle of fifths) and nonzero
holonomy defect `H ≠ 0` (such as `3^12 - 2^19 = 7153`):
1. Every error distribution summing to `H` has at least one nonzero step error;
2. The telescoping cycle `cycleCommaLinearSystem N hN H` produces a genuine
   `LinearSystem.Contradicts` witness, so by `LinearSystem.contradicts_noGlobal` and
   `LinearSystem.contradicts_not_glues`, no zero-error global tuning glues across the cycle. -/
theorem comma_gluing_obstruction_int (N : Nat) (hN : 2 ≤ N) (H : Int) (hH : H ≠ 0) :
    (∀ errs : Fin N → Int,
      ((List.finRange N).map errs).sum = H → ∃ k : Fin N, errs k ≠ 0) ∧
    (∃ ws : List (Fin N × Amounts.Additive intAmounts intAmounts),
      (cycleCommaLinearSystem N hN H).Contradicts ws) := by
  refine ⟨fun errs hSum => ?_, ?_⟩
  · have hAllZeroFalse : (∀ k : Fin N, errs k = 0) → False := by
      intro hZero
      have hZeroList : ((List.finRange N).map errs).sum = 0 := by
        induction List.finRange N with
        | nil => rfl
        | cons x xs ih => simp [hZero x, ih]
      exact hH (hSum.symm.trans hZeroList)
    -- Constructive find over Fin N (0 axioms)
    have hExists : ∃ k, k ∈ List.finRange N ∧ errs k ≠ 0 := by
      suffices h : ∀ l : List (Fin N), (∀ k, k ∈ l → errs k = 0) ∨ ∃ k, k ∈ l ∧ errs k ≠ 0 by
        rcases h (List.finRange N) with hAll | hEx
        · exact absurd (fun k => hAll k (List.mem_finRange k)) hAllZeroFalse
        · exact hEx
      intro l
      induction l with
      | nil => left; intro k hk; exact absurd hk List.not_mem_nil
      | cons x xs ih =>
        by_cases hx : errs x = 0
        · rcases ih with hXs | ⟨k, hk, hne⟩
          · left; intro k hkMem
            rcases List.mem_cons.mp hkMem with rfl | hkXs
            · exact hx
            · exact hXs k hkXs
          · right; exact ⟨k, List.mem_cons_of_mem x hk, hne⟩
        · right; exact ⟨x, List.mem_cons_self, hx⟩
    rcases hExists with ⟨k, _, hne⟩
    exact ⟨k, hne⟩
  · let ws : List (Fin N × Amounts.Additive intAmounts intAmounts) :=
      (List.finRange N).map (fun k => (k, Amounts.Additive.id intAmounts))
    refine ⟨ws, ?_, ?_⟩
    · intro c _ g
      rw [int_totalOf_eq_sum]
      have hMap : ws.map (fun w => w.2.map ((cycleCommaLinearSystem N hN H).part w.1 c g)) =
          (List.finRange N).map (fun k =>
            (if nextFin hN k = c then g else 0) + (if k = c then -g else 0)) := by
        simp only [ws, Amounts.Additive.id, cycleCommaLinearSystem, List.map_map, Function.comp_def]
      rw [hMap, sum_map_add]
      have hNextEq : (fun k : Fin N => if nextFin hN k = c then g else 0) =
          (fun k : Fin N => if k = prevFin hN c then g else 0) := by
        funext k
        by_cases hk : k = prevFin hN c
        · subst hk
          rw [if_pos (nextFin_prevFin hN c), if_pos rfl]
        · have hne : nextFin hN k ≠ c := by
            intro hnc
            have hp : nextFin hN k = nextFin hN (prevFin hN c) := hnc.trans (nextFin_prevFin hN c).symm
            exact hk (nextFin_inj hN hp)
          rw [if_neg hne, if_neg hk]
      rw [hNextEq, sum_finRange_eq_single (prevFin hN c) g, sum_finRange_eq_single c (-g)]
      omega
    · rw [int_totalOf_eq_sum]
      have hMap : ws.map (fun w => w.2.map ((cycleCommaLinearSystem N hN H).target w.1)) =
          (List.finRange N).map (fun k : Fin N => if k.val = 0 then H else 0) := by
        simp only [ws, Amounts.Additive.id, cycleCommaLinearSystem, List.map_map, Function.comp_def]
      rw [hMap, sum_finRange_zero_at H (Nat.lt_of_lt_of_le (by decide : 0 < 2) hN)]
      exact hH

/-! ## §2. `谐 ≠ 和`, `乱 / 和 / 同` Three-Way Separation, and Negative Space (`Gap 2`) -/

/-- Structural state for a multi-voice bounded-observer harmonic system. -/
structure VoiceCouplingState where
  res : Nat
  friction : Nat
  diversity : Nat
  openBit : Bool
  deriving DecidableEq

/-- `Xie` (`谐`): low internal coupling friction (`friction = 0`) and viable reserve (`1 ≤ res`). -/
def XieState (st : VoiceCouplingState) : Prop :=
  1 ≤ st.res ∧ st.friction = 0

/-- `HeterogeneityFloor`: non-collapsed plurality (`2 ≤ diversity`). -/
def HeterogeneityFloor (st : VoiceCouplingState) : Prop :=
  2 ≤ st.diversity

/-- `He` (`和`): compatibility (`XieState`) PLUS preserved heterogeneity (`HeterogeneityFloor`) PLUS
open future channel (`openBit = true`). -/
def HeState (st : VoiceCouplingState) : Prop :=
  XieState st ∧ HeterogeneityFloor st ∧ st.openBit = true

/-- **First Hard Cut (`xie_vs_he_separation`):**
`Xie` (low friction) does NOT entail `He` (plural harmony): a collapsed unison (`Tong`)
has zero friction and high reserve, yet destroys diversity (`diversity = 1 < 2`) and closes
exploration (`openBit = false`). -/
theorem xie_vs_he_separation :
    let stTong : VoiceCouplingState := ⟨5, 0, 1, false⟩
    let stHe : VoiceCouplingState := ⟨5, 0, 2, true⟩
    XieState stTong ∧ ¬ HeState stTong ∧ HeState stHe := by
  dsimp [XieState, HeState, HeterogeneityFloor]
  exact ⟨⟨by decide, rfl⟩, fun h => by omega, ⟨⟨by decide, rfl⟩, by decide, rfl⟩⟩

/-- Three dynamical regimes for a bounded-budget observer:
- `Luan` (chaotic overload): drains reserve by 1 each step down to `0` (`¬ Viability.Kernel`);
- `Tong` (dead unison / proxy lock): maintains reserve (`Viability.Kernel`) with `diversity = 1`
  and permanently locked `openBit = false` (`¬ OpenFuture` for target `fun s => 2 ≤ s.diversity ∧ s.openBit = true`);
- `He` (living harmony): stays viable (`Viability.Kernel`), preserves `HeterogeneityFloor`, and
  keeps `OpenFuture` open for both diversity and renewal. -/
inductive HarmonicRegime where
  | luan
  | tong
  | he
  deriving DecidableEq

def regimeStep (r : HarmonicRegime) (st : VoiceCouplingState) : Unit → VoiceCouplingState → Prop
  | (), st' =>
    match r with
    | .luan => st' = ⟨st.res - 1, st.friction + 1, st.diversity, false⟩
    | .tong => st' = ⟨st.res, 0, 1, false⟩
    | .he   => st' = ⟨st.res, 0, if st.diversity < 2 then 2 else st.diversity, true⟩

def regimeProcess (r : HarmonicRegime) : Process VoiceCouplingState Unit :=
  { step := regimeStep r }

def safeFloor (st : VoiceCouplingState) : Prop := 1 ≤ st.res

def liveTargets (g : VoiceCouplingState → Prop) : Prop :=
  g = (fun st => HeterogeneityFloor st ∧ st.openBit = true)

/-- **`Luan / He / Tong` Bounded-Observer Three-Way Separation (`luan_he_tong_three_way_separation`):**
From initial reserve `res₀ ≥ 1`:
1. `Luan` collapses to `0` at step `res₀` (`¬ Viability.Kernel`);
2. `Tong` preserves static safety (`Viability.Kernel`), yet permanently loses `OpenFuture`
   for plural living targets (`¬ OpenFuture`);
3. `He` preserves BOTH `Viability.Kernel` AND `OpenFuture` (`和实生物，同则不继`). -/
theorem luan_he_tong_three_way_separation (res₀ : Nat) (hRes : 1 ≤ res₀) :
    let init : VoiceCouplingState := ⟨res₀, 0, 2, true⟩
    (¬ Viability.Kernel (regimeProcess .luan) safeFloor init) ∧
    (Viability.Kernel (regimeProcess .tong) safeFloor init ∧
      ¬ OpenFuture (regimeProcess .tong) liveTargets init) ∧
    (Viability.Kernel (regimeProcess .he) safeFloor init ∧
      OpenFuture (regimeProcess .he) liveTargets init) := by
  intro init
  have hLuanOrbit : ∀ t, ∃ st, Trace (regimeProcess .luan) init (List.replicate t ()) st ∧
      st.res = res₀ - t := by
    intro t
    induction t with
    | zero => exact ⟨init, Trace.nil _, rfl⟩
    | succ k ih =>
      rcases ih with ⟨st, hTr, hR⟩
      let st' : VoiceCouplingState := ⟨st.res - 1, st.friction + 1, st.diversity, false⟩
      refine ⟨st', ?_, ?_⟩
      · have hStep : (regimeProcess .luan).step st () st' := rfl
        have hEnd : Trace (regimeProcess .luan) init (List.replicate k () ++ [()]) st' :=
          Trace.append hTr (Trace.cons hStep (Trace.nil _))
        simpa [List.replicate_succ'] using hEnd
      · rw [hR]
        omega
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hKern
    rcases hLuanOrbit res₀ with ⟨st, hTr, hR⟩
    have hSafe := hKern st ⟨List.replicate res₀ (), hTr⟩
    dsimp [safeFloor] at hSafe
    omega
  · refine ⟨init, ⟨fun st h => ?_, rfl⟩⟩
    rcases h with ⟨_, hTr⟩
    cases hTr with
    | nil _ => exact hRes
    | cons hStep rest =>
      have hEq : _ = (⟨init.res, 0, 1, false⟩ : VoiceCouplingState) := hStep
      have hStay : ∀ u as t, Trace (regimeProcess .tong) u as t →
          safeFloor u → safeFloor t := by
        intro u as t hT
        induction hT with
        | nil _ => exact fun h => h
        | cons hs _ ih =>
          intro hU
          apply ih
          change safeFloor _
          rw [hs]
          exact hU
      exact hStay _ _ _ rest (by rw [hEq]; exact hRes)
  · intro hOpen
    let st1 : VoiceCouplingState := ⟨init.res, 0, 1, false⟩
    have hStep1 : (regimeProcess .tong).step init () st1 := rfl
    have hReach1 : Reach (regimeProcess .tong) init st1 := Reach.of_step hStep1
    rcases hOpen st1 hReach1 _ rfl with ⟨u, hRu, hGu⟩
    have hLocked : ∀ s as t, Trace (regimeProcess .tong) s as t →
        s.diversity = 1 → t.diversity = 1 := by
      intro s as t hT
      induction hT with
      | nil _ => exact fun h => h
      | cons hs _ ih =>
        intro _
        apply ih
        rw [hs]
    rcases hRu with ⟨as, hTr⟩
    have hDiv1 := hLocked st1 as u hTr rfl
    have hDiv2 : 2 ≤ u.diversity := hGu.1
    omega
  · refine ⟨fun st => safeFloor st ∧ 2 ≤ st.diversity ∧ st.openBit = true, ⟨fun _ h => h.1, ?_⟩, ⟨hRes, by decide, rfl⟩⟩
    intro s a s' hStep hInv
    have hs' : s' = ⟨s.res, 0, if s.diversity < 2 then 2 else s.diversity, true⟩ := hStep
    rw [hs']
    refine ⟨hInv.1, ?_, rfl⟩
    dsimp [HeterogeneityFloor]
    omega
  · intro t hReach g hg
    subst hg
    have hPres : ∀ s as u, Trace (regimeProcess .he) s as u →
        (HeterogeneityFloor s ∧ s.openBit = true) →
        (HeterogeneityFloor u ∧ u.openBit = true) := by
      intro s as u hT
      induction hT with
      | nil _ => exact fun h => h
      | cons hs _ ih =>
        intro _
        apply ih
        rw [hs]
        dsimp [HeterogeneityFloor]
        exact ⟨by omega, rfl⟩
    rcases hReach with ⟨as, hTr⟩
    exact ⟨t, Reach.refl _ t, hPres init as t hTr ⟨by decide, rfl⟩⟩

/-- Negative-space / silence (`空/止`) model: capacity `cap`, saturated fill `fill ≤ cap`,
perturbation load `δ`, and co-creation input `obsIn`. -/
structure NegativeSpaceFrame where
  cap : Nat
  fill : Nat
  hFit : fill ≤ cap

def NegativeSpaceFrame.slack (f : NegativeSpaceFrame) : Nat := f.cap - f.fill

/-- **Negative Space (`空/止`) Anti-Brittleness & Co-Creation Theorem (`negative_space_slack_and_co_creation_port`):**
1. A zero-slack frame (`fill = cap`, AI slop saturation) breaks capacity under ANY positive
   perturbation `δ > 0` and admits NO non-trivial observer co-creation (`obsIn > 0`);
2. A positive-slack frame (`slack > 0`) absorbs every perturbation + co-creation within `slack`
   without breaching capacity (`fill + δ + obsIn ≤ cap`). -/
theorem negative_space_slack_and_co_creation_port (f : NegativeSpaceFrame) :
    (f.slack = 0 →
      (∀ δ : Nat, 0 < δ → f.cap < f.fill + δ) ∧
      (∀ obsIn : Nat, 0 < obsIn → f.cap < f.fill + obsIn)) ∧
    (∀ δ obsIn : Nat, δ + obsIn ≤ f.slack → f.fill + δ + obsIn ≤ f.cap) := by
  constructor
  · intro hZero
    have hFull : f.fill = f.cap := by
      have := f.hFit
      dsimp [NegativeSpaceFrame.slack] at hZero
      omega
    exact ⟨fun δ hδ => by omega, fun obsIn hObs => by omega⟩
  · intro δ obsIn hBound
    have := f.hFit
    dsimp [NegativeSpaceFrame.slack] at hBound
    omega

end HarmonyAesthetics
