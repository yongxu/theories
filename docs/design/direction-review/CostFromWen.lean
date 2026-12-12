import Dao.Alignment.CoGovernance
import WenBridges.ExactSummaryIffFibers

/-!
# One population report written before the execution cost is known

A reader who must answer "strictly better?" has a different contract
from one who only needs a maximizing response. Apply the exported Wen
theorem to the first contract and the original payoffs to the second.
-/

namespace CostFromWen

open Dao.Core.Observation Dao.Analysis.Probability
open Dao.Analysis.ActionValue Dao.Analysis.Blackwell
open Dao.Alignment.CoGovernance Dao.Alignment.CoGovernance.Punishment
open WenBridges.ExactSummaryIffFibers (daoFromWen)

variable {X M : Type}

def offered (p : WellMixedPunishParams) (a b : ℝ) :=
  {c : ℝ // 0 < c ∧ threshold p c ∈ Set.Icc a b}

def strict (p : WellMixedPunishParams) (x : X → ℝ) (a b : ℝ)
    (c : offered p a b) (i : X) := defect p (x i) < enforce p c.val (x i)

noncomputable def send [Fintype M] (q : X → M) : FinKernel X M :=
  fun i => diracDist (q i)

private theorem reaches [Fintype M] (q : X → M) (i : X) (y : M) :
    0 < (send q i).w y ↔ y = q i := by
  classical
  by_cases h : y = q i <;> simp [send, diracDist, h]

private theorem belowTop {a b t z : ℝ} (ha : a ≤ t) (hb : t < b) :
    t < clip a b z ↔ t < z := by
  rw [clip, lt_min_iff, lt_max_iff]
  exact ⟨fun h => h.2.resolve_left ha.not_gt, fun h => ⟨hb, Or.inr h⟩⟩

variable [Fintype X] [Fintype M]

/-- At the upper endpoint the share can tie or strictly win. The
distinction can be lost without reducing the best two-action payoff.
At b = 1 the extra predicate is always false on valid shares. -/
theorem exactIff (p : WellMixedPunishParams) (hk : p.cCoop < p.kPun)
    (x : X → ℝ) (hx : ∀ i, x i ≤ 1) (q : X → M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ExactSummary (strict p x a b) q ↔
      (∀ c, 0 < c → threshold p c ∈ Set.Icc a b → Keeps p x (send q) c) ∧
      ∀ i j, q i = q j → (b < x i ↔ b < x j) := by
  refine (daoFromWen _ _ _ (strict p x a b) q).trans ?_
  constructor
  · intro h
    constructor
    · intro c hc band
      apply (keepsIff p hk x (send q) hc).mpr
      rintro y i j hi hj ⟨lo, up⟩
      have eq := ((reaches q i y).mp hi).symm.trans ((reaches q j y).mp hj)
      have win := (crossing p hk hc (x j)).2.2.2.mpr up
      have win' := (h i j eq ⟨c, hc, band⟩).mpr win
      exact lo.asymm ((crossing p hk hc (x i)).2.2.2.mp win')
    · intro i j eq
      rcases hb.eq_or_lt with rfl | lt
      · exact iff_of_false (hx i).not_gt (hx j).not_gt
      obtain ⟨c, hc, top⟩ := realize p hk (t := b) ⟨ha.trans_lt hab, lt⟩
      let k : offered p a b := ⟨c, hc, by rw [top]; exact ⟨hab.le, le_rfl⟩⟩
      have he := h i j eq k
      have ij := ((crossing p hk hc (x i)).2.2.2.symm.trans he).trans
        (crossing p hk hc (x j)).2.2.2
      rwa [top] at ij
  · rintro ⟨keep, extra⟩ i j eq c
    have same := (bandIff p hk x (send q) ha hab hb).mp keep (q i) i j
      ((reaches q i _).mpr rfl) ((reaches q j _).mpr eq)
    unfold strict
    rw [(crossing p hk c.property.1 (x i)).2.2.2,
      (crossing p hk c.property.1 (x j)).2.2.2]
    rcases c.property.2.2.eq_or_lt with top | lt
    · rw [top]
      exact extra i j eq
    · rw [← belowTop (z := x i) c.property.2.1 lt, same, belowTop c.property.2.1 lt]

/-- With all positive costs available, the exact questions suffice for
every finite decision based on the share, including randomized rules. -/
theorem allLaterIff [Nonempty X] (p : WellMixedPunishParams) (hk : p.cCoop < p.kPun)
    (x : X → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (inj : Function.Injective x)
    (q : X → M) :
    ExactSummary (strict p x 0 1) q ↔ Dominates (send q) (identity X) := by
  rw [exactIff p hk x (fun i => (hx i).2) q le_rfl zero_lt_one le_rfl,
    ← allCostsIff p hk x hx inj]
  constructor
  · rintro ⟨h, _⟩ c hc
    have r := (crossing p hk hc 0).1
    exact h c hc ⟨r.1.le, r.2.le⟩
  · exact fun h => ⟨fun c hc _ => h c hc,
      fun i j _ => iff_of_false (hx i).2.not_gt (hx j).2.not_gt⟩

/-! Use the same two populations and the same message throughout. -/

def rules : WellMixedPunishParams := ⟨3, 1, 1, 2⟩
noncomputable def share : Bool → ℝ
  | false => 2 / 5
  | true => 3 / 5

def sole : Bool → Unit := fun _ => ()

def abbreviated (_ : Unit) (i : Bool) : Prop :=
  rules.cPun * (1 - share i) < rules.kPun * share i

/-- The short comparison is true twice. It drops the cooperation cost. -/
theorem shortAnswer :
    ExactSummary abbreviated sole ∧
    (∀ i, abbreviated () i) ∧
    enforce rules 1 (share false) - defect rules (share false) = -(1 / 5) ∧
    enforce rules 1 (share true) - defect rules (share true) = 1 / 5 := by
  have h : ∀ i, abbreviated () i := by
    intro i
    cases i <;> norm_num [abbreviated, rules, share]
  refine ⟨(daoFromWen _ _ _ abbreviated sole).mpr ?_, h, ?_, ?_⟩
  · exact fun i j _ _ => iff_of_true (h i) (h j)
  · rw [gap]
    norm_num [rules, share]
  · rw [gap]
    norm_num [rules, share]

/-- One message keeps the two-action optimum throughout this range.
At the upper endpoint it cannot distinguish a tie from a strict win. -/
theorem upperTie :
    (∀ c, 0 < c → threshold rules c ∈ Set.Icc (1 / 5) (2 / 5) →
        Keeps rules share (send sole) c) ∧
    ¬ ExactSummary (strict rules share (1 / 5) (2 / 5)) sole := by
  have hk : rules.cCoop < rules.kPun := by norm_num [rules]
  have hx (i) : share i ≤ 1 := by cases i <;> norm_num [share]
  have ha : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have hab : (1 / 5 : ℝ) < 2 / 5 := by norm_num
  have hb : (2 / 5 : ℝ) ≤ 1 := by norm_num
  constructor
  · apply (bandIff rules hk share (send sole) ha hab hb).mpr
    intro _ i j _ _
    cases i <;> cases j <;> norm_num [clip, share, min_def, max_def]
  · intro full
    have same := ((exactIff rules hk share hx sole ha hab hb).mp full).2 false true rfl
    norm_num [share] at same

/-- With the two populations equally likely, the same report now
loses 1/10 of payoff in expectation at cost one. -/
theorem lossAtOne :
    let u := defect rules ∘ share
    let v := enforce rules 1 ∘ share
    (value u v - value (through (send sole) u) (through (send sole) v)) / 2 = 1 / 10 := by
  norm_num [value, through, send, sole, share, Function.comp, diracDist, Fintype.sum_bool,
    defect, enforce, rules, wellMixedPunPayoff, wellMixedDefPayoff, max_def]

/-- Move one tenth of each population from D to C. Keep P's share and
the same one-message report. C is best when freely available. With only
the two sampled roles available, a nonzero loss remains at cost one. -/
theorem twoMenus :
    let z : Bool → ℝ := fun _ => 1 / 10
    let d := fun i => 1 - z i - share i
    (∀ i, 0 < d i ∧ 0 < z i ∧ 0 < share i ∧ d i + z i + share i = 1) ∧
    (∀ c, 0 < c → ∀ i,
      wellMixedDefPayoff rules (z i) (share i) ≤ wellMixedCoopPayoff rules (z i) (share i) ∧
      wellMixedPunPayoff {rules with cPun := c} (d i) (z i) (share i) ≤
        wellMixedCoopPayoff rules (z i) (share i)) ∧
    sampledLoss rules d z share (send sole) 1 / 2 = 9 / 250 := by
  intro z d
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [d, z, share]
  · intro c hc i
    cases i <;> constructor <;>
      norm_num [d, z, share, rules, wellMixedPunPayoff, wellMixedCoopPayoff, wellMixedDefPayoff] <;>
      linarith
  · norm_num [sampledLoss, pairLoss, value, through, Pi.mul_apply, send, sole, d, z, share,
      diracDist, Fintype.sum_bool, wellMixedDefPayoff, wellMixedCoopPayoff,
      wellMixedPunPayoff, rules, max_def]

#print axioms exactIff
#print axioms allLaterIff
#print axioms shortAnswer
#print axioms upperTie
#print axioms lossAtOne
#print axioms twoMenus

end CostFromWen
