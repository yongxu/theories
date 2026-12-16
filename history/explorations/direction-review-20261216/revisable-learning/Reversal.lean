import EventDependency

/-!
Counterexample separating `Reads` from same-site chronological order on `Redistribution.Law`.

Four sites `a, b, q, p` have thresholds `2, 3, 2, 2`, sends
`a ↦ [p, p]`, `b ↦ [q, q, q]`, `q ↦ [p]`, `p ↦ [q]`, and initial stock `(2, 3, 1, 0)`.

1. Every `Trigger` edge strictly increases `rank`, so `Trigger law init` is acyclic (`acyclic`)
   and therefore admits a strict partial order `net : CausalEventNet (Site × Nat)` satisfying
   `Reads law init net.prec` (`exists_reads_net`).
2. Reachable prefixes `[.b, .q]` and `[.a]` witness `Trigger law init (.q, 1) (.p, 0)` and
   `Trigger law init (.p, 0) (.q, 0)`. By `readsIff` and transitivity, every `CausalEventNet`
   satisfying `Reads law init net.prec` forces `net.prec (.q, 1) (.q, 0)` (`reads_net_reverses_q`),
   so no `Reads` strict partial order is compatible with same-site chronology
   (`no_compatible_reads_net`, `no_chronological_reads_net`).
-/

namespace Reversal
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback Redistribution

/-- Four redistribution sites witnessing same-site order reversal under `Reads`. -/
inductive Site where
  | a
  | b
  | q
  | p
  deriving DecidableEq, Repr

/-- Redistribution law: thresholds `2, 3, 2, 2` and sends `a ↦ [p, p]`, `b ↦ [q, q, q]`,
`q ↦ [p]`, `p ↦ [q]`. -/
def law : Law Site where
  threshold
    | .a => 2
    | .b => 3
    | .q => 2
    | .p => 2
  send
    | .a => [.p, .p]
    | .b => [.q, .q, .q]
    | .q => [.p]
    | .p => [.q]
  positive x := by cases x <;> decide
  bounded x := by cases x <;> decide
  other x := by cases x <;> decide

/-- Initial stock `(a, b, q, p) = (2, 3, 1, 0)`. -/
def init : Field Site
  | .a => 2
  | .b => 3
  | .q => 1
  | .p => 0

private theorem stock_nonneg {s t : Field Site} {w : List Site}
    (hs : ∀ x, 0 ≤ s x) (hw : Trace (process law) s w t) : ∀ x, 0 ≤ t x := by
  induction hw with
  | nil => exact hs
  | @cons m _ _ u _ step _ ih =>
    obtain ⟨hready, rfl⟩ := step
    apply ih
    intro x
    unfold fire
    have hm := hs x
    by_cases hxu : x = u
    · subst hxu
      unfold Ready at hready
      simp only [↓reduceIte]
      omega
    · simp only [hxu, ↓reduceIte]
      omega

private theorem received_eq (w : List Site) :
    received law w .a = 0 ∧
    received law w .b = 0 ∧
    received law w .q = 3 * w.count .b + w.count .p ∧
    received law w .p = 2 * w.count .a + w.count .q := by
  induction w with
  | nil => simp [received]
  | cons x xs ih =>
    obtain ⟨ha, hb, hq, hp⟩ := ih
    cases x <;> simp only [received, ha, hb, hq, hp] <;> simp [law] <;> omega

private theorem stock_eq {w : List Site} {t : Field Site}
    (hw : Trace (process law) init w t) :
    t .a = 2 - 2 * (w.count .a : Int) ∧
    t .b = 3 - 3 * (w.count .b : Int) ∧
    t .q = 1 + 3 * (w.count .b : Int) + (w.count .p : Int) - 2 * (w.count .q : Int) ∧
    t .p = 2 * (w.count .a : Int) + (w.count .q : Int) - 2 * (w.count .p : Int) := by
  obtain ⟨ra, rb, rq, rp⟩ := received_eq w
  have ha := account hw .a
  have hb := account hw .b
  have hq := account hw .q
  have hp := account hw .p
  rw [ra] at ha
  rw [rb] at hb
  rw [rq] at hq
  rw [rp] at hp
  simp only [init, law] at ha hb hq hp
  omega

/-- Strict rank witnessing acyclicity of `Trigger law init`. -/
def rank : Site × Nat → Nat
  | (.a, _) => 0
  | (.b, _) => 0
  | (.q, k) => if k = 1 then 1 else 3
  | (.p, _) => 2

theorem trigger_rank_lt {e f : Site × Nat} (h : Trigger law init e f) :
    rank e < rank f := by
  rcases e with ⟨u, i⟩
  rcases f with ⟨v, j⟩
  rcases h with ⟨w, t, hw, hne, hi, hj, hru, hnrv, hrv'⟩
  dsimp only at hne hi hj hru hnrv hrv'
  have hnonneg : ∀ x, 0 ≤ t x := stock_nonneg (fun x => by cases x <;> decide) hw
  have ha0 : 0 ≤ t .a := hnonneg .a
  have hb0 : 0 ≤ t .b := hnonneg .b
  obtain ⟨sta, stb, stq, stp⟩ := stock_eq hw
  cases u <;> cases v
  · exact absurd rfl hne
  · simp [Ready, fire, law] at hnrv hrv'; omega
  · simp [Ready, fire, law] at hnrv hrv'; omega
  · simp [rank]
  · simp [Ready, fire, law] at hnrv hrv'; omega
  · exact absurd rfl hne
  · simp only [rank]; split <;> omega
  · simp [Ready, fire, law] at hnrv hrv'; omega
  · simp [Ready, fire, law] at hnrv hrv'; omega
  · simp [Ready, fire, law] at hnrv hrv'; omega
  · exact absurd rfl hne
  · simp [Ready, fire, law] at hru hnrv hrv'
    have hq1 : i = 1 := by omega
    simp [rank, hq1]
  · simp [Ready, fire, law] at hnrv hrv'; omega
  · simp [Ready, fire, law] at hnrv hrv'; omega
  · simp [Ready, fire, law] at hru hnrv hrv'
    have hqne : j ≠ 1 := by omega
    simp [rank, hqne]
  · exact absurd rfl hne

theorem triggerPath_rank_lt {e f : Site × Nat} (h : TriggerPath law init e f) :
    rank e < rank f := by
  induction h with
  | single hT => exact trigger_rank_lt hT
  | step hT _ ih => exact Nat.lt_trans (trigger_rank_lt hT) ih

theorem acyclic : Acyclic law init :=
  fun _ hloop => Nat.lt_irrefl _ (triggerPath_rank_lt hloop)

theorem exists_reads_net :
    ∃ net : CausalEventNet (Site × Nat), Reads law init net.prec :=
  (exists_net_iff_acyclic law init).mpr acyclic

theorem trigger_q1_p0 : Trigger law init (.q, 1) (.p, 0) := by
  refine ⟨[.b, .q], fire law (fire law init .b) .q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .cons ⟨by simp [Ready, law, init], rfl⟩
      (.cons ⟨by simp [Ready, fire, law, init], rfl⟩ (.nil _))
  · decide
  · decide
  · decide
  · simp [Ready, fire, law, init]
  · simp [Ready, fire, law, init]
  · simp [Ready, fire, law, init]

theorem trigger_p0_q0 : Trigger law init (.p, 0) (.q, 0) := by
  refine ⟨[.a], fire law init .a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .cons ⟨by simp [Ready, law, init], rfl⟩ (.nil _)
  · decide
  · decide
  · decide
  · simp [Ready, fire, law, init]
  · simp [Ready, fire, law, init]
  · simp [Ready, fire, law, init]

theorem triggerPath_q1_q0 : TriggerPath law init (.q, 1) (.q, 0) :=
  .step trigger_q1_p0 (.single trigger_p0_q0)

/-- Every strict partial order reading readiness reverses `(.q, 1)` before `(.q, 0)`. -/
theorem reads_net_reverses_q (net : CausalEventNet (Site × Nat))
    (hR : Reads law init net.prec) :
    net.prec (.q, 1) (.q, 0) :=
  net.precTrans
    ((readsIff law init net.prec).mp hR _ _ trigger_q1_p0)
    ((readsIff law init net.prec).mp hR _ _ trigger_p0_q0)

/-- No `Reads` strict partial order is compatible with same-site chronological order. -/
theorem no_compatible_reads_net :
    ¬ ∃ net : CausalEventNet (Site × Nat),
      Reads law init net.prec ∧
      ∀ x i j, i < j → ¬ net.prec (x, j) (x, i) := by
  rintro ⟨net, hR, hcompat⟩
  exact hcompat .q 0 1 (Nat.zero_lt_one) (reads_net_reverses_q net hR)

/-- In particular, no `Reads` strict partial order contains same-site chronological order. -/
theorem no_chronological_reads_net :
    ¬ ∃ net : CausalEventNet (Site × Nat),
      Reads law init net.prec ∧
      ∀ x i j, i < j → net.prec (x, i) (x, j) := by
  rintro ⟨net, hR, hchron⟩
  exact net.precIrrefl (.q, 1)
    (net.precTrans (reads_net_reverses_q net hR) (hchron .q 0 1 Nat.zero_lt_one))

end Reversal
