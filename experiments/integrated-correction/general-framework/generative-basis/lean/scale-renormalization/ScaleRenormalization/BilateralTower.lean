import Becoming.Sampling
import Becoming.Tower

/-!
# ScaleRenormalization — L1 Bilateral Unbounded Time-Scale Towers (`ScaleRenormalization.BilateralTower`)

Pure `0`-axiom (`[]`), `Init`-only L1 module resolving the coarsest-level limitation of
`Becoming.Tower` (`n : Nat`):
1. **`BilateralTower` (`n : Int`):**
   Models doubly-infinite discrete reading towers indexed by `ℤ` (refining arbitrarily fine
   toward `+∞` AND coarsening arbitrarily far toward `-∞`, with NO coarsest level `0`), linked
   by strictly increasing pointwise samplings `refine n`.
2. **Relative Scale-Invariant Laws (`readsDelta_strict`, `readsDelta_cocycle`, `web_coarser`,
   `balances_coarser_bilateral`, `dissipative_coarser_bilateral`, `changes_within_relative`):**
   Every local and global conservation/dissipation law of `Becoming.Tower` holds relatively
   between ANY coarse reference scale `m : Int` and ANY finer scale `m + d` (`d : Nat`).
3. **Origin-Aligned Global Ceiling vs. Unaligned Divergence Wall
   (`origin_aligned_global_change_ceiling`, `unaligned_bilateral_no_global_ceiling`,
   `bilateral_tower_complete_boundary`):**
   - When `OriginAligned T` (`∀ n, T.refine n 0 = 0`), all scales agree at origin step `0`,
     yielding a single scale-independent global ceiling `(T.web 0).stock (stand 0) 0` even
     though levels `-1, -2, ...` exist below `0`.
   - Without origin alignment / an IR cap, `shiftBilateralTower` satisfies `Once`, `Balances`,
     `Dissipative`, and `RunsDown` at EVERY scale `m : Int`, yet exhibits `B + 1` falling steps
     at scale `Int.ofNat (B + 1)` for every candidate global bound `B : Nat` — proving no
     global scale-independent bound can exist in general.
-/

namespace ScaleRenormalization.BilateralTower

open Becoming

/-! ## 1. Bilateral `ℤ`-Indexed Reading Towers (Pointwise, Zero `funext`) -/

/-- A doubly-infinite discrete reading tower indexed by `ℤ`: for every `n : Int`,
level `n` reads level `n + 1` at the strictly increasing times `refine n` (pointwise on
web levels and flow counts, avoiding `funext` so concrete instances remain `0`-axiom). -/
structure BilateralTower (F C : Type) [DecidableEq F] where
  web : Int → Web F C
  flow : Int → Flow F C
  refine : Int → Nat → Nat
  strict : ∀ n, Strict (refine n)
  web_level_sample : ∀ n s c, (web n).level s c = (web (n + 1)).level (refine n s) c
  flow_present_sample : ∀ n s, (flow n).present s = ((flow (n + 1)).sample (refine n)).present s
  flow_take_sample : ∀ n s f c, (flow n).take s f c = ((flow (n + 1)).sample (refine n)).take s f c
  flow_give_sample : ∀ n s f c, (flow n).give s f c = ((flow (n + 1)).sample (refine n)).give s f c

namespace BilateralTower

variable {F C : Type} [DecidableEq F] (T : BilateralTower F C)

/-- Step index of level `m + Int.ofNat d` reading step `s` of reference level `m`. -/
def readsDelta (m : Int) : Nat → Nat → Nat
  | 0 => fun s => s
  | d + 1 => fun s => T.refine (m + Int.ofNat d) (readsDelta m d s)

private theorem nat_sub_cancel_self (a b : Nat) : (a + b) - a = b :=
  match a with
  | 0 => by rw [Nat.zero_add, Nat.sub_zero]
  | a + 1 => by
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact nat_sub_cancel_self a b

private theorem nat_sub_add_right_zero : ∀ a b : Nat, a - (a + b) = 0
  | 0, b => by rw [Nat.zero_add]; exact Nat.zero_sub b
  | a + 1, b => by
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact nat_sub_add_right_zero a b

private theorem int_subNatNat_add_left (a b : Nat) :
    Int.subNatNat (a + b) a = Int.ofNat b := by
  unfold Int.subNatNat
  rw [nat_sub_add_right_zero a b, nat_sub_cancel_self a b]

private theorem int_subNatNat_add_right (a k : Nat) :
    Int.subNatNat a (a + (k + 1)) = Int.negSucc k := by
  unfold Int.subNatNat
  rw [nat_sub_cancel_self a (k + 1)]

private theorem int_add_zero (m : Int) : m + Int.ofNat 0 = m := by
  cases m with
  | ofNat k => exact congrArg Int.ofNat (Nat.add_zero k)
  | negSucc k =>
    change Int.subNatNat 0 (k + 1) = Int.negSucc k
    have h := int_subNatNat_add_right 0 k
    rwa [Nat.zero_add] at h

private theorem int_zero_add_ofNat (a : Nat) : (0 : Int) + Int.ofNat a = Int.ofNat a :=
  congrArg Int.ofNat (Nat.zero_add a)

private theorem int_add_succ (m : Int) (d : Nat) :
    m + Int.ofNat (d + 1) = (m + Int.ofNat d) + 1 := by
  cases m with
  | ofNat k => rfl
  | negSucc k =>
    change Int.subNatNat (d + 1) (k + 1) = Int.subNatNat d (k + 1) + Int.ofNat 1
    cases Nat.lt_or_ge d (k + 1) with
    | inl hLt =>
      obtain ⟨j, hj⟩ := le_dest hLt
      have hjEq : k + 1 = d + (j + 1) := by
        rw [hj]
        exact (Nat.add_assoc d 1 j).symm ▸ (Nat.add_comm 1 j ▸ rfl)
      have hRhs : Int.subNatNat d (k + 1) = Int.negSucc j := by
        rw [hjEq]
        exact int_subNatNat_add_right d j
      rw [hRhs]
      change Int.subNatNat (d + 1) (k + 1) = Int.subNatNat 1 (j + 1)
      cases j with
      | zero =>
        have hk : k + 1 = d + 1 := hjEq
        rw [hk]
        exact (int_subNatNat_add_left (d + 1) 0).trans (int_subNatNat_add_left 1 0).symm
      | succ j' =>
        have hk : k + 1 = (d + 1) + (j' + 1) := hj
        have h1 : j' + 1 + 1 = 1 + (j' + 1) := Nat.add_comm (j' + 1) 1
        rw [hk]
        have hL := int_subNatNat_add_right (d + 1) j'
        have hR : Int.subNatNat 1 (j' + 2) = Int.negSucc j' := by
          change Int.subNatNat 1 (j' + 1 + 1) = Int.negSucc j'
          rw [h1]
          exact int_subNatNat_add_right 1 j'
        exact hL.trans hR.symm
    | inr hGe =>
      obtain ⟨j, hj⟩ := le_dest hGe
      have hjEq : d = (k + 1) + j := hj
      have hRhs : Int.subNatNat d (k + 1) = Int.ofNat j := by
        rw [hjEq]
        exact int_subNatNat_add_left (k + 1) j
      rw [hRhs]
      have hLhs : d + 1 = (k + 1) + (j + 1) := by
        rw [hjEq, Nat.add_assoc]
      rw [hLhs]
      exact int_subNatNat_add_left (k + 1) (j + 1)

private theorem int_add_ofNat_assoc (m : Int) (a : Nat) :
    ∀ b : Nat, m + Int.ofNat (a + b) = (m + Int.ofNat a) + Int.ofNat b
  | 0 => by
    rw [Nat.add_zero]
    exact (int_add_zero (m + Int.ofNat a)).symm
  | b + 1 => by
    rw [← Nat.add_assoc, int_add_succ m (a + b), int_add_ofNat_assoc m a b,
      ← int_add_succ (m + Int.ofNat a) b]

/-- The composite sampling `readsDelta m d` is strictly increasing for every `m : Int`, `d : Nat`. -/
theorem readsDelta_strict (m : Int) : ∀ d : Nat, Strict (T.readsDelta m d)
  | 0 => fun s => Nat.lt_succ_self s
  | d + 1 =>
    show Strict (fun s => T.refine (m + Int.ofNat d) (T.readsDelta m d s)) from
      Strict.comp (T.strict (m + Int.ofNat d)) (readsDelta_strict m d)

/-- Cocycle composition law for `readsDelta` along `ℤ`:
`readsDelta m (d₁ + d₂) s = readsDelta (m + d₁) d₂ (readsDelta m d₁ s)`. -/
theorem readsDelta_cocycle (m : Int) (d₁ : Nat) :
    ∀ (d₂ : Nat) (s : Nat),
      T.readsDelta m (d₁ + d₂) s =
      T.readsDelta (m + Int.ofNat d₁) d₂ (T.readsDelta m d₁ s)
  | 0, _ => rfl
  | d₂ + 1, s => by
    have hIdx : m + Int.ofNat (d₁ + d₂) = (m + Int.ofNat d₁) + Int.ofNat d₂ :=
      int_add_ofNat_assoc m d₁ d₂
    have ih := readsDelta_cocycle m d₁ d₂ s
    show T.refine (m + Int.ofNat (d₁ + d₂)) (T.readsDelta m (d₁ + d₂) s) =
      T.refine ((m + Int.ofNat d₁) + Int.ofNat d₂)
        (T.readsDelta (m + Int.ofNat d₁) d₂ (T.readsDelta m d₁ s))
    rw [hIdx, ih]

/-- Every level `m : Int` reads level `m + Int.ofNat d` at `T.readsDelta m d`. -/
theorem level_coarser (m : Int) :
    ∀ (d s : Nat) (c : C),
      (T.web m).level s c = (T.web (m + Int.ofNat d)).level (T.readsDelta m d s) c
  | 0, s, c => by
    have h0 : m + Int.ofNat 0 = m := int_add_zero m
    rw [h0]
    rfl
  | d + 1, s, c => by
    have ih := level_coarser m d s c
    have hStep := T.web_level_sample (m + Int.ofNat d) (T.readsDelta m d s) c
    have hIdx : m + Int.ofNat (d + 1) = (m + Int.ofNat d) + 1 :=
      int_add_ofNat_assoc m d 1
    rw [hIdx]
    exact ih.trans hStep

/-! ## 2. Pointwise Transport of `Once`, `Balances`, and `Dissipative` Across Any `d` Scales -/

private theorem once_step (k : Int) : (T.flow k).Once := by
  intro s
  rw [T.flow_present_sample k s]
  exact Flow.sample_once (T.refine k) s

private theorem balances_step (k : Int)
    (once : (T.flow (k + 1)).Once)
    (bal : (T.flow (k + 1)).Balances (T.web (k + 1))) :
    (T.flow k).Balances (T.web k) := by
  have hSampled : ((T.flow (k + 1)).sample (T.refine k)).Balances ((T.web (k + 1)).sample (T.refine k)) :=
    Flow.sample_balances (T.refine k) (T.strict k) once bal
  intro s c
  have hEq := hSampled s c
  have hL1 : (T.web k).level (s + 1) c = ((T.web (k + 1)).sample (T.refine k)).level (s + 1) c :=
    T.web_level_sample k (s + 1) c
  have hL0 : (T.web k).level s c = ((T.web (k + 1)).sample (T.refine k)).level s c :=
    T.web_level_sample k s c
  have hTaken : (T.flow k).taken s c = ((T.flow (k + 1)).sample (T.refine k)).taken s c := by
    unfold Flow.taken
    rw [T.flow_present_sample k s]
    exact total_congr_on fun f _ => T.flow_take_sample k s f c
  have hGiven : (T.flow k).given s c = ((T.flow (k + 1)).sample (T.refine k)).given s c := by
    unfold Flow.given
    rw [T.flow_present_sample k s]
    exact total_congr_on fun f _ => T.flow_give_sample k s f c
  rw [hL1, hL0, hTaken, hGiven]
  exact hEq

private theorem dissipative_step (k : Int)
    (diss : (T.flow (k + 1)).Dissipative) :
    (T.flow k).Dissipative := by
  have hSampled : ((T.flow (k + 1)).sample (T.refine k)).Dissipative :=
    Flow.sample_dissipative (T.refine k) diss
  intro cs s distinct closed f mem
  have hClosedSampled : ((T.flow (k + 1)).sample (T.refine k)).ClosedAt cs s := by
    intro f' hf' c' hNot
    have hf'' : f' ∈ (T.flow k).present s := by
      rw [T.flow_present_sample k s]
      exact hf'
    have hfg := closed f' hf'' c' hNot
    rw [T.flow_take_sample k s f' c', T.flow_give_sample k s f' c'] at hfg
    exact hfg
  have hMemSampled : f ∈ ((T.flow (k + 1)).sample (T.refine k)).present s := by
    rw [← T.flow_present_sample k s]
    exact mem
  have hDiss := hSampled cs s distinct hClosedSampled f hMemSampled
  have hG : total cs ((T.flow k).give s f) = total cs (((T.flow (k + 1)).sample (T.refine k)).give s f) :=
    total_congr_on fun c _ => T.flow_give_sample k s f c
  have hT : total cs ((T.flow k).take s f) = total cs (((T.flow (k + 1)).sample (T.refine k)).take s f) :=
    total_congr_on fun c _ => T.flow_take_sample k s f c
  rw [hG, hT]
  exact hDiss

/-- **Bilateral Balance Propagation:** balance (with `Once` at the finer level) propagates across
arbitrarily many downward coarse-graining steps `m + d → m` for any `m : Int`, `d : Nat`. -/
theorem balances_coarser_bilateral :
    ∀ (d : Nat) (m : Int),
      (T.flow (m + Int.ofNat d)).Once →
      (T.flow (m + Int.ofNat d)).Balances (T.web (m + Int.ofNat d)) →
      (T.flow m).Balances (T.web m)
  | 0, m, _, bal => by
    have h0 : m + Int.ofNat 0 = m := int_add_zero m
    rw [h0] at bal
    exact bal
  | d + 1, m, once, bal => by
    have hIdx : m + Int.ofNat (d + 1) = (m + Int.ofNat d) + 1 :=
      int_add_ofNat_assoc m d 1
    rw [hIdx] at once bal
    have balPrev : (T.flow (m + Int.ofNat d)).Balances (T.web (m + Int.ofNat d)) :=
      T.balances_step (m + Int.ofNat d) once bal
    have oncePrev : (T.flow (m + Int.ofNat d)).Once :=
      T.once_step (m + Int.ofNat d)
    exact balances_coarser_bilateral d m oncePrev balPrev

/-- **Bilateral Dissipation Propagation:** dissipation propagates downward across arbitrarily many
steps `m + d → m` for any `m : Int`, `d : Nat`, requiring no coarsest level `0`. -/
theorem dissipative_coarser_bilateral :
    ∀ (d : Nat) (m : Int),
      (T.flow (m + Int.ofNat d)).Dissipative →
      (T.flow m).Dissipative
  | 0, m, diss => by
    have h0 : m + Int.ofNat 0 = m := int_add_zero m
    rw [h0] at diss
    exact diss
  | d + 1, m, diss => by
    have hIdx : m + Int.ofNat (d + 1) = (m + Int.ofNat d) + 1 :=
      int_add_ofNat_assoc m d 1
    rw [hIdx] at diss
    exact dissipative_coarser_bilateral d m (T.dissipative_step (m + Int.ofNat d) diss)

/-- **Relative Scale-Invariant Change Bound (`changes_within_relative`):**
For ANY coarse reference scale `m : Int` and ANY finer scale `m + d` (`d : Nat`), the number of
falling fine steps across `[S, S + N]` at level `m` is bounded by `(T.web m).stock (stand ...) S`. -/
theorem changes_within_relative {m : Int} {d S N : Nat} {stand : Nat → List C}
    (census : (T.web (m + Int.ofNat d)).StandingCensus stand)
    (runs : ∀ t,
      t ∈ steps (T.readsDelta m d S) (T.readsDelta m d (S + N) - T.readsDelta m d S) →
      ¬¬ (T.flow (m + Int.ofNat d)).RunsDown (T.web (m + Int.ofNat d)) t) :
    count (steps (T.readsDelta m d S) (T.readsDelta m d (S + N) - T.readsDelta m d S))
        (fall fun t => (T.web (m + Int.ofNat d)).stock (stand t) t) ≤
      (T.web m).stock (stand (T.readsDelta m d S)) S :=
  Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Flow.runsDown_bounds_change census runs)
      (Nat.le_of_eq (total_congr_on fun c _ => (T.level_coarser m d S c).symm)))

/-! ## 3. Origin-Aligned Global Ceiling vs. Unaligned Divergence Wall -/

/-- A bilateral tower is *origin-aligned* when every refinement maps origin step `0` to `0`. -/
def OriginAligned : Prop :=
  ∀ n : Int, T.refine n 0 = 0

theorem readsDelta_zero_of_aligned (hAlign : T.OriginAligned) (m : Int) :
    ∀ d : Nat, T.readsDelta m d 0 = 0
  | 0 => rfl
  | d + 1 => by
    show T.refine (m + Int.ofNat d) (T.readsDelta m d 0) = 0
    rw [readsDelta_zero_of_aligned hAlign m d, hAlign]

theorem origin_aligned_level_eq_forward (hAlign : T.OriginAligned) (m : Int) (d : Nat) (c : C) :
    (T.web m).level 0 c = (T.web (m + Int.ofNat d)).level 0 c := by
  have h1 := T.level_coarser m d 0 c
  rw [T.readsDelta_zero_of_aligned hAlign m d] at h1
  exact h1

private theorem int_negSucc_add_self (a : Nat) :
    Int.negSucc a + Int.ofNat (a + 1) = (0 : Int) := by
  change Int.subNatNat (a + 1) (a + 1) = 0
  unfold Int.subNatNat
  rw [Nat.sub_self (a + 1)]
  rfl

/-- **Origin-Aligned Stock Invariance:** under `OriginAligned T`, every scale `m : Int`
agrees with every other scale `n : Int` at origin step `0`. -/
theorem origin_aligned_stock_invariant (hAlign : T.OriginAligned) (m n : Int) (c : C) :
    (T.web m).level 0 c = (T.web n).level 0 c := by
  have hToZero : ∀ k : Int, (T.web k).level 0 c = (T.web 0).level 0 c := by
    intro k
    cases k with
    | ofNat a =>
      have hFwd := T.origin_aligned_level_eq_forward hAlign 0 a c
      have h0 : (0 : Int) + Int.ofNat a = Int.ofNat a := int_zero_add_ofNat a
      rw [h0] at hFwd
      exact hFwd.symm
    | negSucc a =>
      have hFwd := T.origin_aligned_level_eq_forward hAlign (Int.negSucc a) (a + 1) c
      rw [int_negSucc_add_self a] at hFwd
      exact hFwd
  exact (hToZero m).trans (hToZero n).symm

/-- **Origin-Aligned Global Change Ceiling:** under `OriginAligned T`, ANY stretch `[0, N]`
at ANY reference scale `m : Int` and ANY refinement depth `d : Nat` has its falling fine steps
bounded by the single scale-independent constant `(T.web 0).stock (stand (T.readsDelta m d 0)) 0`,
even though level `0` has infinitely many coarser levels `-1, -2, ...` below it. -/
theorem origin_aligned_global_change_ceiling (hAlign : T.OriginAligned)
    {m : Int} {d N : Nat} {stand : Nat → List C}
    (census : (T.web (m + Int.ofNat d)).StandingCensus stand)
    (runs : ∀ t,
      t ∈ steps (T.readsDelta m d 0) (T.readsDelta m d N - T.readsDelta m d 0) →
      ¬¬ (T.flow (m + Int.ofNat d)).RunsDown (T.web (m + Int.ofNat d)) t) :
    count (steps (T.readsDelta m d 0) (T.readsDelta m d N - T.readsDelta m d 0))
        (fall fun t => (T.web (m + Int.ofNat d)).stock (stand t) t) ≤
      (T.web 0).stock (stand (T.readsDelta m d 0)) 0 := by
  have hRuns' : ∀ t,
      t ∈ steps (T.readsDelta m d 0) (T.readsDelta m d (0 + N) - T.readsDelta m d 0) →
      ¬¬ (T.flow (m + Int.ofNat d)).RunsDown (T.web (m + Int.ofNat d)) t := by
    have hZero : (0 : Nat) + N = N := Nat.zero_add N
    rw [hZero]
    exact runs
  have hRel := T.changes_within_relative (S := 0) (N := N) census hRuns'
  have hZero : (0 : Nat) + N = N := Nat.zero_add N
  rw [hZero] at hRel
  have hStock : (T.web m).stock (stand (T.readsDelta m d 0)) 0 =
      (T.web 0).stock (stand (T.readsDelta m d 0)) 0 :=
    total_congr_on fun c _ => T.origin_aligned_stock_invariant hAlign m 0 c
  exact Nat.le_trans hRel (Nat.le_of_eq hStock)

end BilateralTower

/-! ## 4. Unaligned Divergence Countermodel (`shiftBilateralTower`) -/

section ShiftWitness

/-- Decreasing natural level at integer scale `m` and discrete step `s`. -/
def shiftLevel : Int → Nat → Nat
  | Int.ofNat k, s => k - s
  | Int.negSucc _, _ => 0

theorem shiftLevel_succ (m : Int) (s : Nat) :
    shiftLevel (m + 1) (s + 1) = shiftLevel m s := by
  cases m with
  | ofNat k =>
    change shiftLevel (Int.ofNat (k + 1)) (s + 1) = k - s
    exact Nat.succ_sub_succ k s
  | negSucc k =>
    cases k with
    | zero =>
      change shiftLevel (Int.ofNat 0) (s + 1) = 0
      exact Nat.zero_sub (s + 1)
    | succ k' =>
      rfl

private theorem nat_sub_le : ∀ (n m : Nat), n - m ≤ n
  | n, 0 => Nat.le_refl n
  | 0, _ + 1 => by rw [Nat.zero_sub]; exact Nat.le_refl 0
  | n + 1, m + 1 => by
    rw [Nat.succ_sub_succ]
    exact Nat.le_trans (nat_sub_le n m) (Nat.le_succ n)

private theorem nat_sub_succ_le : ∀ (k s : Nat), k - (s + 1) ≤ k - s
  | k, 0 => by
    rw [Nat.sub_zero]
    exact nat_sub_le k 1
  | 0, _ + 1 => by rw [Nat.zero_sub, Nat.zero_sub]; exact Nat.le_refl 0
  | k + 1, s + 1 => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact nat_sub_succ_le k s

theorem shiftLevel_antitone (m : Int) (s : Nat) :
    shiftLevel m (s + 1) ≤ shiftLevel m s := by
  cases m with
  | ofNat k => exact nat_sub_succ_le k s
  | negSucc _ => exact Nat.le_refl 0

/-- Web of the shift bilateral witness at scale `m : Int`. -/
def shiftWeb (m : Int) : Web Unit Unit where
  level s _ := shiftLevel m s
  active _ _ := True
  requires _ _ _ := False
  need _ _ _ := 0
  draws _ _ _ := True

/-- Flow of the shift bilateral witness at scale `m : Int`. -/
def shiftFlow (m : Int) : Flow Unit Unit where
  present _ := [()]
  take s _ _ := shiftLevel m s - shiftLevel m (s + 1)
  give _ _ _ := 0

private theorem span_succ_eq (s : Nat) : span (fun j => j + 1) s = [s + 1] := by
  unfold span
  have h1 : (s + 1 + 1) - (s + 1) = 1 := succ_sub_self (s + 1)
  rw [h1]
  rfl

/-- Concrete `0`-axiom unaligned `BilateralTower` (`refine _ s := s + 1`) that satisfies
`Once`, `Balances`, `Dissipative`, and `RunsDown` at every integer scale `m : Int`, yet
violates every candidate global scale-independent ceiling `B : Nat`. -/
def shiftBilateralTower : BilateralTower Unit Unit where
  web := shiftWeb
  flow := shiftFlow
  refine _ s := s + 1
  strict _ s := Nat.lt_succ_self (s + 1)
  web_level_sample n s _ := (shiftLevel_succ n s).symm
  flow_present_sample n s := by
    change [()] = (shiftFlow (n + 1)).unionPresent (span (fun j => j + 1) s)
    rw [span_succ_eq s]
    rfl
  flow_take_sample n s f c := by
    cases f
    cases c
    change shiftLevel n s - shiftLevel n (s + 1) =
      total (span (fun j => j + 1) s)
        (fun j => gate () ((shiftFlow (n + 1)).present j) ((shiftFlow (n + 1)).take j () ()))
    rw [span_succ_eq s]
    have hGate : gate () [()] (shiftLevel (n + 1) (s + 1) - shiftLevel (n + 1) (s + 2)) =
        shiftLevel (n + 1) (s + 1) - shiftLevel (n + 1) (s + 2) :=
      gate_mem (.head []) _
    change shiftLevel n s - shiftLevel n (s + 1) =
      gate () [()] (shiftLevel (n + 1) (s + 1) - shiftLevel (n + 1) (s + 2)) + 0
    rw [hGate, shiftLevel_succ n s, shiftLevel_succ n (s + 1)]
    exact (Nat.add_zero _).symm
  flow_give_sample n s f c := by
    cases f
    cases c
    change 0 = total (span (fun j => j + 1) s)
      (fun j => gate () ((shiftFlow (n + 1)).present j) ((shiftFlow (n + 1)).give j () ()))
    rw [span_succ_eq s]
    have hGate : gate () [()] 0 = 0 := gate_mem (.head []) 0
    change 0 = gate () [()] 0 + 0
    rw [hGate]

theorem shiftFlow_once (m : Int) : (shiftFlow m).Once :=
  fun _ => ⟨(fun h => List.not_mem_nil h), trivial⟩

theorem shiftFlow_balances (m : Int) : (shiftFlow m).Balances (shiftWeb m) := by
  intro s c
  cases c
  change shiftLevel m (s + 1) + ((shiftLevel m s - shiftLevel m (s + 1)) + 0) =
    shiftLevel m s + (0 + 0)
  rw [Nat.add_zero, Nat.add_zero]
  exact add_sub_of_le (shiftLevel_antitone m s)

theorem shiftFlow_dissipative (m : Int) : (shiftFlow m).Dissipative := by
  intro cs s _ _ f _
  cases f
  have hGive : total cs (fun _ => 0) = 0 := total_zero cs
  change total cs (fun _ => 0) + sign (total cs ((shiftFlow m).take s ())) ≤
    total cs ((shiftFlow m).take s ())
  rw [hGive, Nat.zero_add]
  exact sign_le _

theorem shift_runsDown (m : Int) (t : Nat) : (shiftFlow m).RunsDown (shiftWeb m) t := by
  refine ⟨[()], ⟨(fun h => List.not_mem_nil h), trivial⟩, ?_, ?_, ?_, ?_⟩
  · intro c _
    cases c
    exact .head []
  · intro c _
    cases c
    exact .head []
  · intro c _
    exact shiftFlow_balances m t c
  · exact shiftFlow_dissipative m [()] t ⟨(fun h => List.not_mem_nil h), trivial⟩
      (fun _ _ c hNot => by cases c; exact False.elim (hNot (.head [])))

def shiftStand (k s : Nat) : List Unit :=
  match k - s with
  | 0 => []
  | _ + 1 => [()]

theorem shiftStand_census (k : Nat) : (shiftWeb (Int.ofNat k)).StandingCensus (shiftStand k) := by
  intro t
  refine ⟨?_, ?_⟩
  · unfold shiftStand
    cases k - t with
    | zero => exact trivial
    | succ _ => exact ⟨(fun h => List.not_mem_nil h), trivial⟩
  · intro c
    cases c
    change 0 < k - t ↔ () ∈ shiftStand k t
    unfold shiftStand
    cases k - t with
    | zero => exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => False.elim (List.not_mem_nil h)⟩
    | succ d => exact ⟨fun _ => .head [], fun _ => Nat.zero_lt_succ d⟩

theorem shiftStand_stock_eq (k s : Nat) :
    (shiftWeb (Int.ofNat k)).stock (shiftStand k s) s = k - s := by
  unfold Web.stock total shiftStand
  cases h : k - s with
  | zero => rfl
  | succ d =>
    dsimp only
    change (k - s) + 0 = d + 1
    rw [h]

private theorem nat_add_sub_cancel_left : ∀ a b : Nat, (a + b) - a = b
  | 0, b => by rw [Nat.zero_add, Nat.sub_zero]
  | a + 1, b => by
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact nat_add_sub_cancel_left a b

private theorem excess_succ_self : ∀ d : Nat, excess (d + 1) d = 1
  | 0 => rfl
  | d + 1 => excess_succ_self d

private theorem shift_fall_eq_one {k t : Nat} (hlt : t < k) :
    fall (fun s => (shiftWeb (Int.ofNat k)).stock (shiftStand k s) s) t = 1 := by
  unfold fall
  dsimp only
  rw [shiftStand_stock_eq k t, shiftStand_stock_eq k (t + 1)]
  obtain ⟨d, hd⟩ := le_dest hlt
  have hk1 : k = (t + 1) + d := hd
  have h1 : k - t = d + 1 := by
    rw [hk1, Nat.add_assoc, Nat.add_comm 1 d]
    exact nat_add_sub_cancel_left t (d + 1)
  have h2 : k - (t + 1) = d := by
    rw [hk1]
    exact nat_add_sub_cancel_left (t + 1) d
  rw [h1, h2]
  exact excess_succ_self d

private theorem shift_count_falls :
    ∀ (k n S : Nat), S + n ≤ k →
      count (steps S n) (fall fun t => (shiftWeb (Int.ofNat k)).stock (shiftStand k t) t) = n
  | _, 0, _, _ => rfl
  | k, n + 1, S, hle => by
    have hlt : S < k :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self S) (Nat.le_add_right (S + 1) n))
        (by rw [Nat.add_assoc, Nat.add_comm 1 n]; exact hle)
    have hTailLe : (S + 1) + n ≤ k := by
      rw [Nat.add_assoc, Nat.add_comm 1 n]
      exact hle
    change sign (fall (fun t => (shiftWeb (Int.ofNat k)).stock (shiftStand k t) t) S) +
      count (steps (S + 1) n) (fall fun t => (shiftWeb (Int.ofNat k)).stock (shiftStand k t) t) = n + 1
    rw [shift_fall_eq_one hlt, shift_count_falls k n (S + 1) hTailLe]
    exact Nat.add_comm 1 n

/-- **Unaligned Divergence Wall (`unaligned_bilateral_no_global_ceiling`):**
Without origin alignment or an IR stock cap, `shiftBilateralTower` obeys `Once`, `Balances`,
`Dissipative`, and `RunsDown` at every scale `m : Int`, yet for any candidate global bound
`B : Nat`, scale `Int.ofNat (B + 1)` exhibits `B + 1` falling steps (`> B`). -/
theorem unaligned_bilateral_no_global_ceiling (B : Nat) :
    let T := shiftBilateralTower
    let stand : Nat → List Unit := shiftStand (B + 1)
    let m : Int := Int.ofNat (B + 1)
    (T.flow m).Once ∧
    (T.flow m).Balances (T.web m) ∧
    (T.flow m).Dissipative ∧
    (T.web m).StandingCensus stand ∧
    (∀ t, (T.flow m).RunsDown (T.web m) t) ∧
    B < count (steps 0 (B + 1)) (fall fun t => (T.web m).stock (stand t) t) := by
  refine ⟨shiftFlow_once _, shiftFlow_balances _, shiftFlow_dissipative _,
    shiftStand_census _, shift_runsDown _, ?_⟩
  have hCnt := shift_count_falls (B + 1) (B + 1) 0 (Nat.le_of_eq (Nat.zero_add (B + 1)))
  change B < count (steps 0 (B + 1))
    (fall fun t => (shiftWeb (Int.ofNat (B + 1))).stock (shiftStand (B + 1) t) t)
  rw [hCnt]
  exact Nat.lt_succ_self B

end ShiftWitness

/-! ## 5. Complete Bilateral Tower Boundary -/

/-- **Complete Bilateral Tower Boundary (`bilateral_tower_complete_boundary`):**
1. Relative balance, dissipation, and step-change bounds hold unconditionally across any
   coarse-fine pair `(m, m + d)` in any `BilateralTower`, needing no coarsest level `0`.
2. Under `OriginAligned T`, a single scale-independent global ceiling holds across all `ℤ`.
3. Without origin alignment / an IR bound, `shiftBilateralTower` refutes every candidate
   global ceiling `B : Nat`. -/
theorem bilateral_tower_complete_boundary :
    (∀ {F C : Type} [DecidableEq F] (T : BilateralTower F C) (d : Nat) (m : Int),
      (T.flow (m + Int.ofNat d)).Dissipative → (T.flow m).Dissipative) ∧
    (∀ {F C : Type} [DecidableEq F] (T : BilateralTower F C), T.OriginAligned →
      ∀ m n c, (T.web m).level 0 c = (T.web n).level 0 c) ∧
    (∀ B : Nat,
      B < count (steps 0 (B + 1))
        (fall fun t => (shiftBilateralTower.web (Int.ofNat (B + 1))).stock (shiftStand (B + 1) t) t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F C _ T d m hDiss
    exact T.dissipative_coarser_bilateral d m hDiss
  · intro F C _ T hAlign m n c
    exact T.origin_aligned_stock_invariant hAlign m n c
  · intro B
    exact (unaligned_bilateral_no_global_ceiling B).2.2.2.2.2

end ScaleRenormalization.BilateralTower

