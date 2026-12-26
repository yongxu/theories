set_option autoImplicit false
set_option genInjectivity false

/-!
# Constrained Reversible Authority and Quota-Transition Boundaries

**Main theorem.** `temporaryExpandStrictlyWinsIff`: Exact necessary and sufficient condition on the scenario costs for temporary reversible authority to beat both permanent expansion and fixed rules.

Pure `Init`-only, strictly constructive formalization of Route 3 items `T1-15` and `N1-06`:
1. Exact `rB` quota-transition initial stock thresholds matching
   `docs/design/COOPERATION-AND-RENEWAL.zh.md` lines 140-153 (from archived
   archived Becoming.RuleRebuilding.rB with tenure `4`, teaching age `2`, renewal `20`,
   untaught inflow `6`, door strength `1`):
   - Direct `1 -> 5` transition requires initial stock `>= 49` (48 collapses).
   - Monotone step transition (never returning to `1` after first increase)
     requires initial stock `>= 11` (10 collapses across all monotone schedules that offer
     places to entrants in every round).
   - Reversible step-and-return transition requires initial stock `>= 4`
     (3 collapses across all schedules that keep quota `>= 1` and offer places to entrants in
     every round).
   - Explicit entrant-exclusion cost witness: each 9-round reversible buildup
     cycle excludes `2` untaught entrants (`34` admitted vs `36` baseline),
     giving a concrete objective-reversal theorem keeping `独 ⊭` open.
2. Comparison over the same scenario and horizon, with stipulated capacities, across
   `expand` (temporary constrained authority with sunset/recall), `maintain`
   (decentralized fixed rule), and `contract` (authority shrinkage): none of
   the three modes dominates universally.
3. Astra's kill-criterion theorem: when an authority's advantage comes solely
   from privileged information under identical feasible actions, budget, and
   horizon, equalizing information eliminates the advantage identically.
   A second example stipulates a larger capacity for `expand`, so `expand` costs less. Information
   does not enter that cost, so the example does not isolate a coordination advantage.
4. Exact necessary-and-sufficient conditions where temporary reversible
   authority strictly beats both permanent centralization and permanent fixed
   rules over the same scenario and horizon, plus explicit overstay
   (failed-sunset) and `rB` witnesses.

Scope boundary: all models here are transparent author-built discrete systems.
They do not establish empirical parameter values (`验 ⊭`) or choose among
conflicting value objectives (`独 ⊭`).
-/

namespace Dao.Alignment.Theory.ConstrainedAuthority

/-! ## Pure `Init` arithmetic helpers (zero `omega` / `simp` / `funext`) -/

private theorem addAssocRev (a b c : Nat) : a + (b + c) = a + b + c :=
  (Nat.add_assoc a b c).symm

private theorem subEqZeroOfLe : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    exact subEqZeroOfLe (Nat.le_of_succ_le_succ h)

private theorem subAddCancelPure : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => rfl
  | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (subAddCancelPure (Nat.le_of_succ_le_succ h))

private theorem addSubCancelPure (a : Nat) : ∀ b : Nat, a + b - b = a
  | 0 => rfl
  | b + 1 => by
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact addSubCancelPure a b

private theorem addSubCancelLeftPure (a b : Nat) : a + b - a = b := by
  rw [Nat.add_comm a b]
  exact addSubCancelPure b a

private theorem addSubCancelPrimePure {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  rw [Nat.add_comm a (b - a)]
  exact subAddCancelPure h

private theorem addSubAddRightPure (a b c : Nat) : a + b - (c + b) = a - c := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ a k, Nat.add_succ c k, Nat.succ_sub_succ]
    exact ih

private theorem subSubPure (a b : Nat) : ∀ c : Nat, a - b - c = a - (b + c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.add_succ b c, Nat.sub_succ (a - b) c, Nat.sub_succ a (b + c)]
    exact congrArg Nat.pred (subSubPure a b c)

private theorem subAddEqPure (a b c : Nat) : a - (b + c) = a - b - c :=
  (subSubPure a b c).symm

private theorem addSubAssocPure (a : Nat) : ∀ {b c : Nat}, c ≤ b → a + b - c = a + (b - c)
  | b, 0, _ => rfl
  | 0, c + 1, h => absurd h (Nat.not_succ_le_zero c)
  | b + 1, c + 1, h => by
    rw [Nat.add_succ a b, Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact addSubAssocPure a (Nat.le_of_succ_le_succ h)

private theorem subPosOfLtPure : ∀ {a b : Nat}, a < b → 0 < b - a
  | 0, b, h => h
  | a + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    exact subPosOfLtPure (Nat.lt_of_succ_lt_succ h)

private theorem subLeOfLeAddPure {a b c : Nat} (h : a ≤ b + c) : a - c ≤ b := by
  induction c generalizing a b with
  | zero => exact h
  | succ k ih =>
    cases a with
    | zero => rw [Nat.zero_sub]; exact Nat.zero_le b
    | succ m =>
      rw [Nat.add_succ b k] at h
      rw [Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem subLtLeftOfLtAddPure {a b c : Nat} (hab : a ≤ b) (hbc : b < a + c) :
    b - a < c := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero]; rw [Nat.zero_add] at hbc; exact hbc
  | succ k ih =>
    cases b with
    | zero => exact absurd hab (Nat.not_succ_le_zero k)
    | succ m =>
      rw [Nat.succ_add k c] at hbc
      rw [Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ hab) (Nat.lt_of_succ_lt_succ hbc)

private theorem subLePure : ∀ (a b : Nat), a - b ≤ a
  | a, 0 => Nat.le_refl a
  | 0, _ + 1 => by rw [Nat.zero_sub]; exact Nat.le_refl 0
  | a + 1, b + 1 => by
    rw [Nat.succ_sub_succ]
    exact Nat.le_trans (subLePure a b) (Nat.le_succ a)

private theorem subLeSubLeftPure {a b : Nat} (h : a ≤ b) (c : Nat) : c - b ≤ c - a := by
  induction c generalizing a b with
  | zero => rw [Nat.zero_sub, Nat.zero_sub]; exact Nat.le_refl 0
  | succ m ih =>
    cases a with
    | zero =>
      cases b with
      | zero => exact Nat.le_refl (m + 1)
      | succ k =>
        rw [Nat.succ_sub_succ, Nat.sub_zero]
        exact Nat.le_trans (subLePure m k) (Nat.le_succ m)
    | succ j =>
      cases b with
      | zero => exact absurd h (Nat.not_succ_le_zero j)
      | succ k =>
        rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
        exact ih (Nat.le_of_succ_le_succ h)

private theorem existsCycleDecomp : ∀ n : Nat, ∃ q r, r < 9 ∧ n = 9 * q + r
  | 0 => ⟨0, 0, by decide, rfl⟩
  | n + 1 =>
    let ⟨q, r, hr, hEq⟩ := existsCycleDecomp n
    if h8 : r < 8 then
      ⟨q, r + 1, Nat.succ_lt_succ h8, by
        rw [hEq, Nat.add_assoc]⟩
    else
      ⟨q + 1, 0, by decide, by
        have hr8 : r = 8 := Nat.le_antisymm (Nat.le_of_lt_succ hr) (Nat.le_of_not_lt h8)
        rw [hEq, hr8, Nat.add_zero, Nat.mul_succ]⟩

private theorem subStepPos (lv d : Nat) (h : d < lv) : 0 < lv - d :=
  subPosOfLtPure h

private theorem addSwap4 (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem monoTake2Eq (a b : Nat) :
    (1 + b + (1 + a) + 1 + 1) + (4 + 4 + 4 + 4) = 20 + (a + b) := by
  rw [Nat.add_comm 1 b, Nat.add_comm 1 a]
  calc (b + 1 + (a + 1) + 1 + 1) + 16
      = ((b + a) + (1 + 1 + 1 + 1)) + 16 := by
        rw [Nat.add_assoc b 1 (a + 1), ← Nat.add_assoc 1 a 1, Nat.add_comm 1 a,
            Nat.add_assoc a 1 1, ← Nat.add_assoc b a (1 + 1),
            Nat.add_assoc (b + a) (1 + 1) 1, Nat.add_assoc (b + a) (1 + 1 + 1) 1]
    _ = (b + a) + 20 := by rw [Nat.add_assoc]
    _ = 20 + (a + b) := by rw [Nat.add_comm (b + a) 20, Nat.add_comm b a]

private theorem monoTake3Eq (a b c : Nat) :
    (1 + c + (1 + b) + (1 + a) + 1) + (4 + 4 + 4 + 4) = 20 + (a + b + c) := by
  rw [Nat.add_comm 1 c, Nat.add_comm 1 b, Nat.add_comm 1 a]
  have hL : (c + 1 + (b + 1) + (a + 1) + 1) = (a + b + c) + 4 := by
    calc c + 1 + (b + 1) + (a + 1) + 1
        = ((c + b) + (1 + 1)) + (a + 1) + 1 := by
          rw [Nat.add_assoc c 1 (b + 1), ← Nat.add_assoc 1 b 1, Nat.add_comm 1 b,
              Nat.add_assoc b 1 1, ← Nat.add_assoc c b (1 + 1)]
      _ = ((c + b) + a) + (1 + 1 + 1 + 1) := by
          rw [Nat.add_assoc (c + b) (1 + 1) (a + 1), ← Nat.add_assoc (1 + 1) a 1,
              Nat.add_comm (1 + 1) a, Nat.add_assoc a (1 + 1) 1,
              ← Nat.add_assoc (c + b) a (1 + 1 + 1), Nat.add_assoc ((c + b) + a) (1 + 1 + 1) 1]
      _ = (a + b + c) + 4 := by
          rw [Nat.add_comm c b, Nat.add_comm (b + c) a, Nat.add_assoc a b c]
  rw [hL, Nat.add_assoc, Nat.add_comm (a + b + c) 20]

private theorem monoTake4Eq (a b c d : Nat) (hA : a + (4 - a) = 4) :
    (1 + d + (1 + c) + (1 + b) + (1 + a)) + (4 - a + 4 + 4 + 4) = 20 + (b + c + d) := by
  rw [Nat.add_comm 1 d, Nat.add_comm 1 c, Nat.add_comm 1 b, Nat.add_comm 1 a]
  have hH : d + 1 + (c + 1) + (b + 1) + (a + 1) = (b + c + d) + a + 4 := by
    calc d + 1 + (c + 1) + (b + 1) + (a + 1)
        = ((d + c) + (1 + 1)) + (b + 1) + (a + 1) := by
          rw [Nat.add_assoc d 1 (c + 1), ← Nat.add_assoc 1 c 1, Nat.add_comm 1 c,
              Nat.add_assoc c 1 1, ← Nat.add_assoc d c (1 + 1)]
      _ = ((d + c) + b) + (1 + 1 + 1) + (a + 1) := by
          rw [Nat.add_assoc (d + c) (1 + 1) (b + 1), ← Nat.add_assoc (1 + 1) b 1,
              Nat.add_comm (1 + 1) b, Nat.add_assoc b (1 + 1) 1,
              ← Nat.add_assoc (d + c) b (1 + 1 + 1)]
      _ = (((d + c) + b) + a) + (1 + 1 + 1 + 1) := by
          rw [Nat.add_assoc ((d + c) + b) (1 + 1 + 1) (a + 1),
              ← Nat.add_assoc (1 + 1 + 1) a 1, Nat.add_comm (1 + 1 + 1) a,
              Nat.add_assoc a (1 + 1 + 1) 1, ← Nat.add_assoc ((d + c) + b) a (1 + 1 + 1 + 1)]
      _ = (b + c + d) + a + 4 := by
          rw [Nat.add_comm d c, Nat.add_comm (c + d) b, ← Nat.add_assoc b c d]
  have hO : 4 - a + 4 + 4 + 4 = (4 - a) + 12 := by
    rw [Nat.add_assoc, Nat.add_assoc]
  rw [hH, hO]
  calc (b + c + d) + a + 4 + ((4 - a) + 12)
      = (b + c + d) + (a + (4 - a)) + (4 + 12) := by
        rw [Nat.add_assoc ((b + c + d) + a) 4 ((4 - a) + 12),
            ← Nat.add_assoc 4 (4 - a) 12, Nat.add_comm 4 (4 - a),
            Nat.add_assoc (4 - a) 4 12,
            ← Nat.add_assoc ((b + c + d) + a) (4 - a) (4 + 12),
            Nat.add_assoc (b + c + d) a (4 - a)]
    _ = (b + c + d) + 20 := by rw [hA, Nat.add_assoc]
    _ = 20 + (b + c + d) := Nat.add_comm _ _

private theorem monoEq3 (a b c : Nat) : (2 * a + b) + (a + b + c) = 3 * a + 2 * b + c := by
  have h3a : 2 * a + a = 3 * a := (Nat.succ_mul 2 a).symm
  have h2b : b + b = 2 * b := by rw [Nat.succ_mul 1 b, Nat.one_mul]
  calc (2 * a + b) + (a + b + c)
      = ((2 * a + b) + (a + b)) + c := (Nat.add_assoc _ _ _).symm
    _ = ((2 * a + a) + (b + b)) + c := by rw [addSwap4 (2 * a) b a b]
    _ = 3 * a + 2 * b + c := by rw [h3a, h2b]

private theorem monoEq4 (a b c d : Nat) : (3 * a + 2 * b + c) + (b + c + d) = 3 * a + 3 * b + 2 * c + d := by
  have h3b : 2 * b + b = 3 * b := (Nat.succ_mul 2 b).symm
  have h2c : c + c = 2 * c := by rw [Nat.succ_mul 1 c, Nat.one_mul]
  calc (3 * a + 2 * b + c) + (b + c + d)
      = ((3 * a + 2 * b + c) + (b + c)) + d := (Nat.add_assoc _ _ _).symm
    _ = ((3 * a + (2 * b + c)) + (b + c)) + d := by rw [Nat.add_assoc (3 * a) (2 * b) c]
    _ = (3 * a + ((2 * b + c) + (b + c))) + d := by rw [Nat.add_assoc (3 * a) (2 * b + c) (b + c)]
    _ = (3 * a + ((2 * b + b) + (c + c))) + d := by rw [addSwap4 (2 * b) c b c]
    _ = 3 * a + 3 * b + 2 * c + d := by
      rw [h3b, h2c, ← Nat.add_assoc (3 * a) (3 * b) (2 * c)]

/-! ## Part 1: Exact `rB` Quota-Transition Thresholds and Entrant-Exclusion Cost -/

/-- Minimal rule specification matching archived `Becoming.RuleRebuilding.Rule`. -/
structure RuleSpec where
  tenure : Nat
  teachingAge : Nat
  renewal : Nat
  untaught : Nat
  strength : Nat
  fromMembers : Bool

/-- Cohort state (youngest first) matching archived `Becoming.RuleRebuilding.St`. -/
structure RebuildState where
  quota : Nat
  level : Nat
  holders : List Nat
  others : List Nat

/-- Per-step choice matching archived `Becoming.RuleRebuilding.Move`. -/
structure RebuildMove where
  entrantsOn : Bool
  revision : Option Nat

/-- Sum of cohort counts. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Keep at most the first `n` cohorts. -/
def keepPrefix {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: keepPrefix n xs

/-- Sum of cohorts with age at least `age`. -/
def afterAge : Nat → List Nat → Nat
  | 0, xs => sumList xs
  | _ + 1, [] => 0
  | age + 1, _ :: xs => afterAge age xs

/-- Total consumption per step: one unit per current member. -/
def memberTake (st : RebuildState) : Nat :=
  sumList st.holders + sumList st.others

/-- Number of holders eligible to teach and keep the door (read before aging). -/
def teacherCount (rule : RuleSpec) (st : RebuildState) : Nat :=
  afterAge rule.teachingAge st.holders

/-- Admitted rule-holding entrants. -/
def holderEntrant (rule : RuleSpec) (entrantsOn : Bool) (st : RebuildState) : Nat :=
  match entrantsOn, rule.fromMembers with
  | false, _ => 0
  | true, true =>
    match teacherCount rule st with
    | 0 => 0
    | _ + 1 => st.quota
  | true, false => st.quota

/-- Admitted untaught entrants after door exclusion (truncated at `0`). -/
def otherEntrant (rule : RuleSpec) (entrantsOn : Bool) (st : RebuildState) : Nat :=
  match entrantsOn with
  | false => 0
  | true => rule.untaught - rule.strength * teacherCount rule st

/-- Quota revision applies only when at least one rule holder stands. -/
def reviseHeld : Nat → Nat → Option Nat → Nat
  | 0, q, _ => q
  | _ + 1, q, Option.none => q
  | _ + 1, _, Option.some nextQ => nextQ

/-- Single step in exact `RuleRebuilding` order: end check, draw/renew, enter, age, revise. -/
def rebuildStep (rule : RuleSpec) (move : RebuildMove) (st : RebuildState) : RebuildState :=
  if st.level = 0 ∨ st.level + rule.renewal < memberTake st then
    { quota := st.quota, level := 0, holders := [], others := [] }
  else
    { quota := reviseHeld (sumList st.holders) st.quota move.revision
      level := st.level + rule.renewal - memberTake st
      holders := keepPrefix rule.tenure (holderEntrant rule move.entrantsOn st :: st.holders)
      others := keepPrefix rule.tenure (otherEntrant rule move.entrantsOn st :: st.others) }

/-- Iterate `rebuildStep` for `steps` rounds along schedule `sched`. -/
def rebuildRun (rule : RuleSpec) (sched : Nat → RebuildMove) : Nat → RebuildState → RebuildState
  | 0, st => st
  | k + 1, st => rebuildStep rule (sched k) (rebuildRun rule sched k st)

/-- Exact `rB` parameters from line 1041 of the archived `RuleRebuilding.lean`. -/
def ruleB : RuleSpec :=
  { tenure := 4, teachingAge := 2, renewal := 20, untaught := 6, strength := 1, fromMembers := true }

/-- Steady-state population of `rB` at quota `q` with initial stock `level`. -/
def steadyStateRB (q level : Nat) : RebuildState :=
  let e := 6 - 2 * q
  { quota := q, level := level, holders := [q, q, q, q], others := [e, e, e, e] }

/-- State armed at quota `q` with steady-state `q = 1` cohort counts. -/
def armedStateRB (q level : Nat) : RebuildState :=
  { quota := q, level := level, holders := [1, 1, 1, 1], others := [4, 4, 4, 4] }

/-- Always offer entrants and apply a quota schedule after each round. -/
def quotaMove (q : Nat) : RebuildMove :=
  { entrantsOn := true, revision := Option.some q }

/-- Always offer entrants with no revision. -/
def holdMove : RebuildMove :=
  { entrantsOn := true, revision := Option.none }

/-- One-shot revision to `nextQ` at step `0`, then hold forever. -/
def onceAtSchedule (nextQ : Nat) : Nat → RebuildMove
  | 0 => quotaMove nextQ
  | _ + 1 => holdMove

/-- Pointwise congruence for `rebuildRun` (avoids `funext` / `Quot.sound`). -/
theorem rebuildRunCongr (rule : RuleSpec) (s1 s2 : Nat → RebuildMove) (steps : Nat)
    (st : RebuildState) (hEq : ∀ k, k < steps → s1 k = s2 k) :
    rebuildRun rule s1 steps st = rebuildRun rule s2 steps st := by
  induction steps with
  | zero => rfl
  | succ m ih =>
    change rebuildStep rule (s1 m) (rebuildRun rule s1 m st) =
      rebuildStep rule (s2 m) (rebuildRun rule s2 m st)
    rw [ih (fun k hk => hEq k (Nat.lt_trans hk (Nat.lt_succ_self m)))]
    rw [hEq m (Nat.lt_succ_self m)]

/-- Shift theorem for `rebuildRun`. -/
theorem rebuildRunAdd (rule : RuleSpec) (sched : Nat → RebuildMove) (a b : Nat)
    (st : RebuildState) :
    rebuildRun rule sched (a + b) st =
      rebuildRun rule (fun k => sched (a + k)) b (rebuildRun rule sched a st) := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ]
    change rebuildStep rule (sched (a + k)) (rebuildRun rule sched (a + k) st) =
      rebuildStep rule (sched (a + k))
        (rebuildRun rule (fun j => sched (a + j)) k (rebuildRun rule sched a st))
    rw [ih]

/-- Once `level = 0` at `t`, it remains `0` forever. -/
theorem zeroLevelStaysZero (rule : RuleSpec) (sched : Nat → RebuildMove) (st : RebuildState)
    (t : Nat) (hZero : (rebuildRun rule sched t st).level = 0) :
    ∀ extra, (rebuildRun rule sched (t + extra) st).level = 0 := by
  intro extra
  induction extra with
  | zero => exact hZero
  | succ k ih =>
    change (rebuildStep rule (sched (t + k)) (rebuildRun rule sched (t + k) st)).level = 0
    unfold rebuildStep
    rw [if_pos (Or.inl ih)]

private theorem sumList4 (a b c d : Nat) : sumList [a, b, c, d] = a + b + c + d := by
  dsimp [sumList]
  rw [addAssocRev, addAssocRev]

/-- Fast single-step normal-form lemma for `ruleB` on explicit 4-cohort states. -/
theorem stepRB (q lv h0 h1 h2 h3 o0 o1 o2 o3 nextLv : Nat) (rev : Option Nat)
    (hPos : 0 < lv)
    (hGe : (h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3) ≤ lv + 20)
    (hNext : lv + 20 - ((h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3)) = nextLv) :
    rebuildStep ruleB { entrantsOn := true, revision := rev }
      { quota := q, level := lv, holders := [h0, h1, h2, h3], others := [o0, o1, o2, o3] } =
      { quota := reviseHeld (h0 + h1 + h2 + h3) q rev
        level := nextLv
        holders := [match h2 + h3 with | 0 => 0 | _ + 1 => q, h0, h1, h2]
        others := [6 - (h2 + h3), o0, o1, o2] } := by
  have hSumH : sumList [h0, h1, h2, h3] = h0 + h1 + h2 + h3 := sumList4 h0 h1 h2 h3
  have hSumO : sumList [o0, o1, o2, o3] = o0 + o1 + o2 + o3 := sumList4 o0 o1 o2 o3
  have hTake : memberTake
      { quota := q, level := lv, holders := [h0, h1, h2, h3], others := [o0, o1, o2, o3] } =
      (h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3) := by
    dsimp [memberTake]; rw [hSumH, hSumO]
  have hNot : ¬ (lv = 0 ∨ lv + 20 < (h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3)) := by
    intro h
    cases h with
    | inl hz => exact Nat.ne_of_gt hPos hz
    | inr hl => exact Nat.not_lt_of_ge hGe hl
  have hTeach : afterAge 2 [h0, h1, h2, h3] = h2 + h3 := by
    dsimp [afterAge, sumList]
  have hOther : otherEntrant ruleB true
      { quota := q, level := lv, holders := [h0, h1, h2, h3], others := [o0, o1, o2, o3] } =
      6 - (h2 + h3) := by
    dsimp [otherEntrant, teacherCount, ruleB]; rw [hTeach, Nat.one_mul]
  have hHolder : holderEntrant ruleB true
      { quota := q, level := lv, holders := [h0, h1, h2, h3], others := [o0, o1, o2, o3] } =
      (match h2 + h3 with | 0 => 0 | _ + 1 => q) := by
    dsimp [holderEntrant, teacherCount, ruleB]; rw [hTeach]
  unfold rebuildStep
  rw [hTake]
  change (if lv = 0 ∨ lv + 20 < (h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3) then
      ({ quota := q, level := 0, holders := [], others := [] } : RebuildState)
    else
      ({ quota := reviseHeld (sumList [h0, h1, h2, h3]) q rev
         level := lv + 20 - ((h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3))
         holders := keepPrefix 4 (holderEntrant ruleB true { quota := q, level := lv, holders := [h0, h1, h2, h3], others := [o0, o1, o2, o3] } :: [h0, h1, h2, h3])
         others := keepPrefix 4 (otherEntrant ruleB true { quota := q, level := lv, holders := [h0, h1, h2, h3], others := [o0, o1, o2, o3] } :: [o0, o1, o2, o3]) } : RebuildState)) = _
  rw [if_neg hNot]
  change RebuildState.mk
    (reviseHeld (sumList [h0, h1, h2, h3]) q rev)
    (lv + 20 - ((h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3)))
    [holderEntrant ruleB true { quota := q, level := lv, holders := [h0, h1, h2, h3], others := [o0, o1, o2, o3] }, h0, h1, h2]
    [otherEntrant ruleB true { quota := q, level := lv, holders := [h0, h1, h2, h3], others := [o0, o1, o2, o3] }, o0, o1, o2] = _
  rw [hSumH, hNext, hHolder, hOther]

/-- Fast collapse lemma for `ruleB` on explicit 4-cohort states. -/
theorem stepRBCollapse (q lv h0 h1 h2 h3 o0 o1 o2 o3 : Nat) (rev : Option Nat)
    (hZero : lv = 0 ∨ lv + 20 ≤ (h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3)) :
    (rebuildStep ruleB { entrantsOn := true, revision := rev }
      { quota := q, level := lv, holders := [h0, h1, h2, h3], others := [o0, o1, o2, o3] }).level = 0 := by
  have hTake : memberTake
      { quota := q, level := lv, holders := [h0, h1, h2, h3], others := [o0, o1, o2, o3] } =
      (h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3) := by
    dsimp [memberTake]; rw [sumList4, sumList4]
  unfold rebuildStep
  dsimp only [ruleB]
  rw [hTake]
  by_cases hLv0 : lv = 0
  · rw [if_pos (Or.inl hLv0)]
  · have hLe : lv + 20 ≤ (h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3) := by
      cases hZero with
      | inl hz => exact absurd hz hLv0
      | inr hl => exact hl
    by_cases hlt : lv + 20 < (h0 + h1 + h2 + h3) + (o0 + o1 + o2 + o3)
    · rw [if_pos (Or.inr hlt)]
    · rw [if_neg (by
        intro h
        cases h with
        | inl hz => exact hLv0 hz
        | inr hl => exact hlt hl)]
      dsimp only
      exact subEqZeroOfLe hLe

private theorem leOfAddLeAddRightPure {a b : Nat} : ∀ {c : Nat}, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => by
    rw [Nat.add_succ a c, Nat.add_succ b c] at h
    exact leOfAddLeAddRightPure (Nat.le_of_succ_le_succ h)

private theorem takeLeOfSubGe (lv d t : Nat) (hd : d ≤ lv) (h : d + t ≤ lv + 20) :
    t ≤ lv - d + 20 := by
  have hSum : t + d ≤ (lv - d + 20) + d :=
    calc t + d = d + t := Nat.add_comm t d
      _ ≤ lv + 20 := h
      _ = (lv - d + d) + 20 := by rw [subAddCancelPure hd]
      _ = (lv - d + 20) + d := by rw [Nat.add_assoc, Nat.add_comm d 20, ← Nat.add_assoc]
  exact leOfAddLeAddRightPure hSum

private theorem subLeOfLeAdd (lv d t : Nat) (ht : 20 ≤ t)
    (h : lv ≤ d + (t - 20)) : lv - d + 20 ≤ t := by
  have htEq : 20 + (t - 20) = t := addSubCancelPrimePure ht
  calc lv - d + 20
      ≤ (d + (t - 20) - d) + 20 := Nat.add_le_add_right (Nat.sub_le_sub_right h d) 20
    _ = (t - 20) + 20 := by rw [addSubCancelLeftPure]
    _ = 20 + (t - 20) := Nat.add_comm _ _
    _ = t := htEq

private theorem drawStepEq (lv d t : Nat) (ht : 20 ≤ t) :
    lv - d + 20 - t = lv - (d + (t - 20)) := by
  have htEq : t = 20 + (t - 20) := (addSubCancelPrimePure ht).symm
  calc lv - d + 20 - t
      = lv - d + 20 - (20 + (t - 20)) := by rw [← htEq]
    _ = lv - d + 20 - 20 - (t - 20) := subAddEqPure _ 20 (t - 20)
    _ = lv - d - (t - 20) := by rw [addSubCancelPure]
    _ = lv - (d + (t - 20)) := subSubPure lv d (t - 20)

private theorem directFiveTrace (level : Nat) (hGe : 49 ≤ level) :
    rebuildRun ruleB (onceAtSchedule 5) 1 (steadyStateRB 1 level) =
      { quota := 5, level := level, holders := [1, 1, 1, 1], others := [4, 4, 4, 4] } ∧
    rebuildRun ruleB (onceAtSchedule 5) 2 (steadyStateRB 1 level) =
      { quota := 5, level := level, holders := [5, 1, 1, 1], others := [4, 4, 4, 4] } ∧
    rebuildRun ruleB (onceAtSchedule 5) 3 (steadyStateRB 1 level) =
      { quota := 5, level := level - 4, holders := [5, 5, 1, 1], others := [4, 4, 4, 4] } ∧
    rebuildRun ruleB (onceAtSchedule 5) 4 (steadyStateRB 1 level) =
      { quota := 5, level := level - 12, holders := [5, 5, 5, 1], others := [4, 4, 4, 4] } ∧
    rebuildRun ruleB (onceAtSchedule 5) 5 (steadyStateRB 1 level) =
      { quota := 5, level := level - 24, holders := [5, 5, 5, 5], others := [0, 4, 4, 4] } ∧
    rebuildRun ruleB (onceAtSchedule 5) 6 (steadyStateRB 1 level) =
      { quota := 5, level := level - 36, holders := [5, 5, 5, 5], others := [0, 0, 4, 4] } ∧
    rebuildRun ruleB (onceAtSchedule 5) 7 (steadyStateRB 1 level) =
      { quota := 5, level := level - 44, holders := [5, 5, 5, 5], others := [0, 0, 0, 4] } ∧
    rebuildRun ruleB (onceAtSchedule 5) 8 (steadyStateRB 1 level) =
      steadyStateRB 5 (level - 48) := by
  have hPos0 : 0 < level := Nat.lt_of_lt_of_le (by decide : 0 < 49) hGe
  have hPos4 : 0 < level - 4 := subStepPos level 4 (Nat.lt_of_lt_of_le (by decide : 4 < 49) hGe)
  have hPos12 : 0 < level - 12 := subStepPos level 12 (Nat.lt_of_lt_of_le (by decide : 12 < 49) hGe)
  have hPos24 : 0 < level - 24 := subStepPos level 24 (Nat.lt_of_lt_of_le (by decide : 24 < 49) hGe)
  have hPos36 : 0 < level - 36 := subStepPos level 36 (Nat.lt_of_lt_of_le (by decide : 36 < 49) hGe)
  have hPos44 : 0 < level - 44 := subStepPos level 44 (Nat.lt_of_lt_of_le (by decide : 44 < 49) hGe)
  have h0 : rebuildRun ruleB (onceAtSchedule 5) 1 (steadyStateRB 1 level) =
      { quota := 5, level := level, holders := [1, 1, 1, 1], others := [4, 4, 4, 4] } :=
    stepRB 1 level 1 1 1 1 4 4 4 4 level (Option.some 5) hPos0
      (Nat.le_add_left 20 level) (addSubCancelPure level 20)
  have h1 : rebuildRun ruleB (onceAtSchedule 5) 2 (steadyStateRB 1 level) =
      { quota := 5, level := level, holders := [5, 1, 1, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 1 _) = _
    rw [h0]
    exact stepRB 5 level 1 1 1 1 4 4 4 4 level Option.none hPos0
      (Nat.le_add_left 20 level) (addSubCancelPure level 20)
  have h2 : rebuildRun ruleB (onceAtSchedule 5) 3 (steadyStateRB 1 level) =
      { quota := 5, level := level - 4, holders := [5, 5, 1, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 2 _) = _
    rw [h1]
    exact stepRB 5 level 5 1 1 1 4 4 4 4 (level - 4) Option.none hPos0
      (Nat.le_trans (by decide : 24 ≤ 49 + 20) (Nat.add_le_add_right hGe 20))
      (drawStepEq level 0 24 (by decide))
  have h3 : rebuildRun ruleB (onceAtSchedule 5) 4 (steadyStateRB 1 level) =
      { quota := 5, level := level - 12, holders := [5, 5, 5, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 3 _) = _
    rw [h2]
    exact stepRB 5 (level - 4) 5 5 1 1 4 4 4 4 (level - 12) Option.none hPos4
      (takeLeOfSubGe level 4 28 (Nat.le_trans (by decide : 4 ≤ 49) hGe)
        (Nat.le_trans (by decide : 4 + 28 ≤ 49 + 20) (Nat.add_le_add_right hGe 20)))
      (drawStepEq level 4 28 (by decide))
  have h4 : rebuildRun ruleB (onceAtSchedule 5) 5 (steadyStateRB 1 level) =
      { quota := 5, level := level - 24, holders := [5, 5, 5, 5], others := [0, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 4 _) = _
    rw [h3]
    exact stepRB 5 (level - 12) 5 5 5 1 4 4 4 4 (level - 24) Option.none hPos12
      (takeLeOfSubGe level 12 32 (Nat.le_trans (by decide : 12 ≤ 49) hGe)
        (Nat.le_trans (by decide : 12 + 32 ≤ 49 + 20) (Nat.add_le_add_right hGe 20)))
      (drawStepEq level 12 32 (by decide))
  have h5 : rebuildRun ruleB (onceAtSchedule 5) 6 (steadyStateRB 1 level) =
      { quota := 5, level := level - 36, holders := [5, 5, 5, 5], others := [0, 0, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 5 _) = _
    rw [h4]
    exact stepRB 5 (level - 24) 5 5 5 5 0 4 4 4 (level - 36) Option.none hPos24
      (takeLeOfSubGe level 24 32 (Nat.le_trans (by decide : 24 ≤ 49) hGe)
        (Nat.le_trans (by decide : 24 + 32 ≤ 49 + 20) (Nat.add_le_add_right hGe 20)))
      (drawStepEq level 24 32 (by decide))
  have h6 : rebuildRun ruleB (onceAtSchedule 5) 7 (steadyStateRB 1 level) =
      { quota := 5, level := level - 44, holders := [5, 5, 5, 5], others := [0, 0, 0, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 6 _) = _
    rw [h5]
    exact stepRB 5 (level - 36) 5 5 5 5 0 0 4 4 (level - 44) Option.none hPos36
      (takeLeOfSubGe level 36 28 (Nat.le_trans (by decide : 36 ≤ 49) hGe)
        (Nat.le_trans (by decide : 36 + 28 ≤ 49 + 20) (Nat.add_le_add_right hGe 20)))
      (drawStepEq level 36 28 (by decide))
  have h7 : rebuildRun ruleB (onceAtSchedule 5) 8 (steadyStateRB 1 level) =
      steadyStateRB 5 (level - 48) := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 7 _) = _
    rw [h6]
    exact stepRB 5 (level - 44) 5 5 5 5 0 0 0 4 (level - 48) Option.none hPos44
      (takeLeOfSubGe level 44 24 (Nat.le_trans (by decide : 44 ≤ 49) hGe)
        (Nat.le_trans (by decide : 44 + 24 ≤ 49 + 20) (Nat.add_le_add_right hGe 20)))
      (drawStepEq level 44 24 (by decide))
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- `directFive` reaches `steadyStateRB 5 (level - 48)` at step `8` for any `level >= 49`. -/
theorem directFiveReachesSteady (level : Nat) (hGe : 49 ≤ level) :
    rebuildRun ruleB (onceAtSchedule 5) 8 (steadyStateRB 1 level) =
      steadyStateRB 5 (level - 48) :=
  (directFiveTrace level hGe).2.2.2.2.2.2.2

/-- `steadyStateRB 5 level` is invariant under `holdMove` whenever `level > 0`. -/
theorem steadyFiveInvariant (level : Nat) (hPos : 0 < level) (t : Nat) :
    rebuildRun ruleB (fun _ => holdMove) t (steadyStateRB 5 level) = steadyStateRB 5 level := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change rebuildStep ruleB holdMove (rebuildRun ruleB (fun _ => holdMove) k _) = _
    rw [ih]
    exact stepRB 5 level 5 5 5 5 0 0 0 0 level Option.none hPos
      (Nat.le_add_left 20 level) (addSubCancelPure level 20)

/-- Helper: direct `1 -> 5` collapses to `0` by step `8` for every `level <= 48`. -/
theorem directFiveCollapsesBelow49 (level : Nat) (hLe : level ≤ 48) :
    (rebuildRun ruleB (onceAtSchedule 5) 8 (steadyStateRB 1 level)).level = 0 := by
  by_cases h0 : level = 0
  · exact zeroLevelStaysZero ruleB (onceAtSchedule 5) (steadyStateRB 1 level) 0 h0 8
  · have hPos0 : 0 < level := Nat.pos_of_ne_zero h0
    have hS0 : rebuildRun ruleB (onceAtSchedule 5) 1 (steadyStateRB 1 level) =
        { quota := 5, level := level, holders := [1, 1, 1, 1], others := [4, 4, 4, 4] } :=
      stepRB 1 level 1 1 1 1 4 4 4 4 level (Option.some 5) hPos0
        (Nat.le_add_left 20 level) (addSubCancelPure level 20)
    have hS1 : rebuildRun ruleB (onceAtSchedule 5) 2 (steadyStateRB 1 level) =
        { quota := 5, level := level, holders := [5, 1, 1, 1], others := [4, 4, 4, 4] } := by
      change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 1 _) = _
      rw [hS0]
      exact stepRB 5 level 1 1 1 1 4 4 4 4 level Option.none hPos0
        (Nat.le_add_left 20 level) (addSubCancelPure level 20)
    by_cases hA : level ≤ 4
    · have hEnd : (rebuildRun ruleB (onceAtSchedule 5) 3 (steadyStateRB 1 level)).level = 0 := by
        change (rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 2 _)).level = 0
        rw [hS1]
        exact stepRBCollapse 5 level 5 1 1 1 4 4 4 4 Option.none
          (Or.inr (Nat.add_le_add_right hA 20))
      exact zeroLevelStaysZero ruleB (onceAtSchedule 5) (steadyStateRB 1 level) 3 hEnd 5
    · have hGt4 : 4 < level := Nat.lt_of_not_ge hA
      have hS2 : rebuildRun ruleB (onceAtSchedule 5) 3 (steadyStateRB 1 level) =
          { quota := 5, level := level - 4, holders := [5, 5, 1, 1], others := [4, 4, 4, 4] } := by
        change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 2 _) = _
        rw [hS1]
        exact stepRB 5 level 5 1 1 1 4 4 4 4 (level - 4) Option.none hPos0
          (Nat.add_le_add_right (Nat.le_of_lt hGt4) 20) (drawStepEq level 0 24 (by decide))
      by_cases hB : level ≤ 12
      · have hEnd : (rebuildRun ruleB (onceAtSchedule 5) 4 (steadyStateRB 1 level)).level = 0 := by
          change (rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 3 _)).level = 0
          rw [hS2]
          exact stepRBCollapse 5 (level - 4) 5 5 1 1 4 4 4 4 Option.none
            (Or.inr (subLeOfLeAdd level 4 28 (by decide) hB))
        exact zeroLevelStaysZero ruleB (onceAtSchedule 5) (steadyStateRB 1 level) 4 hEnd 4
      · have hGt12 : 12 < level := Nat.lt_of_not_ge hB
        have hS3 : rebuildRun ruleB (onceAtSchedule 5) 4 (steadyStateRB 1 level) =
            { quota := 5, level := level - 12, holders := [5, 5, 5, 1], others := [4, 4, 4, 4] } := by
          change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 3 _) = _
          rw [hS2]
          exact stepRB 5 (level - 4) 5 5 1 1 4 4 4 4 (level - 12) Option.none
            (subStepPos level 4 hGt4)
            (takeLeOfSubGe level 4 28 (Nat.le_of_lt hGt4)
              (Nat.add_le_add_right (Nat.le_of_lt hGt12) 20))
            (drawStepEq level 4 28 (by decide))
        by_cases hC : level ≤ 24
        · have hEnd : (rebuildRun ruleB (onceAtSchedule 5) 5 (steadyStateRB 1 level)).level = 0 := by
            change (rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 4 _)).level = 0
            rw [hS3]
            exact stepRBCollapse 5 (level - 12) 5 5 5 1 4 4 4 4 Option.none
              (Or.inr (subLeOfLeAdd level 12 32 (by decide) hC))
          exact zeroLevelStaysZero ruleB (onceAtSchedule 5) (steadyStateRB 1 level) 5 hEnd 3
        · have hGt24 : 24 < level := Nat.lt_of_not_ge hC
          have hS4 : rebuildRun ruleB (onceAtSchedule 5) 5 (steadyStateRB 1 level) =
              { quota := 5, level := level - 24, holders := [5, 5, 5, 5], others := [0, 4, 4, 4] } := by
            change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 4 _) = _
            rw [hS3]
            exact stepRB 5 (level - 12) 5 5 5 1 4 4 4 4 (level - 24) Option.none
              (subStepPos level 12 hGt12)
              (takeLeOfSubGe level 12 32 (Nat.le_of_lt hGt12)
                (Nat.add_le_add_right (Nat.le_of_lt hGt24) 20))
              (drawStepEq level 12 32 (by decide))
          by_cases hD : level ≤ 36
          · have hEnd : (rebuildRun ruleB (onceAtSchedule 5) 6 (steadyStateRB 1 level)).level = 0 := by
              change (rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 5 _)).level = 0
              rw [hS4]
              exact stepRBCollapse 5 (level - 24) 5 5 5 5 0 4 4 4 Option.none
                (Or.inr (subLeOfLeAdd level 24 32 (by decide) hD))
            exact zeroLevelStaysZero ruleB (onceAtSchedule 5) (steadyStateRB 1 level) 6 hEnd 2
          · have hGt36 : 36 < level := Nat.lt_of_not_ge hD
            have hS5 : rebuildRun ruleB (onceAtSchedule 5) 6 (steadyStateRB 1 level) =
                { quota := 5, level := level - 36, holders := [5, 5, 5, 5], others := [0, 0, 4, 4] } := by
              change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 5 _) = _
              rw [hS4]
              exact stepRB 5 (level - 24) 5 5 5 5 0 4 4 4 (level - 36) Option.none
                (subStepPos level 24 hGt24)
                (takeLeOfSubGe level 24 32 (Nat.le_of_lt hGt24)
                  (Nat.add_le_add_right (Nat.le_of_lt hGt36) 20))
                (drawStepEq level 24 32 (by decide))
            by_cases hE : level ≤ 44
            · have hEnd : (rebuildRun ruleB (onceAtSchedule 5) 7 (steadyStateRB 1 level)).level = 0 := by
                change (rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 6 _)).level = 0
                rw [hS5]
                exact stepRBCollapse 5 (level - 36) 5 5 5 5 0 0 4 4 Option.none
                  (Or.inr (subLeOfLeAdd level 36 28 (by decide) hE))
              exact zeroLevelStaysZero ruleB (onceAtSchedule 5) (steadyStateRB 1 level) 7 hEnd 1
            · have hGt44 : 44 < level := Nat.lt_of_not_ge hE
              have hS6 : rebuildRun ruleB (onceAtSchedule 5) 7 (steadyStateRB 1 level) =
                  { quota := 5, level := level - 44, holders := [5, 5, 5, 5], others := [0, 0, 0, 4] } := by
                change rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 6 _) = _
                rw [hS5]
                exact stepRB 5 (level - 36) 5 5 5 5 0 0 4 4 (level - 44) Option.none
                  (subStepPos level 36 hGt36)
                  (takeLeOfSubGe level 36 28 (Nat.le_of_lt hGt36)
                    (Nat.add_le_add_right (Nat.le_of_lt hGt44) 20))
                  (drawStepEq level 36 28 (by decide))
              change (rebuildStep ruleB holdMove (rebuildRun ruleB (onceAtSchedule 5) 7 _)).level = 0
              rw [hS6]
              exact stepRBCollapse 5 (level - 44) 5 5 5 5 0 0 0 4 Option.none
                (Or.inr (subLeOfLeAdd level 44 24 (by decide) hLe))

/-- `directFive` stays strictly positive for every `t` iff `level >= 49`. -/
theorem directFiveExactThreshold (level : Nat) :
    (∀ t, 0 < (rebuildRun ruleB (onceAtSchedule 5) t (steadyStateRB 1 level)).level) ↔
      49 ≤ level := by
  constructor
  · intro hPos
    by_cases hGe : 49 ≤ level
    · exact hGe
    · exfalso
      have hZero := directFiveCollapsesBelow49 level (Nat.le_of_lt_succ (Nat.lt_of_not_le hGe))
      have h8 := hPos 8
      rw [hZero] at h8
      exact Nat.lt_irrefl 0 h8
  · intro hGe t
    have hTr := directFiveTrace level hGe
    match t with
    | 0 => change 0 < level; exact Nat.lt_of_lt_of_le (by decide : 0 < 49) hGe
    | 1 => rw [hTr.1]; exact Nat.lt_of_lt_of_le (by decide : 0 < 49) hGe
    | 2 => rw [hTr.2.1]; exact Nat.lt_of_lt_of_le (by decide : 0 < 49) hGe
    | 3 => rw [hTr.2.2.1]; exact subStepPos level 4 (Nat.lt_of_lt_of_le (by decide : 4 < 49) hGe)
    | 4 => rw [hTr.2.2.2.1]; exact subStepPos level 12 (Nat.lt_of_lt_of_le (by decide : 12 < 49) hGe)
    | 5 => rw [hTr.2.2.2.2.1]; exact subStepPos level 24 (Nat.lt_of_lt_of_le (by decide : 24 < 49) hGe)
    | 6 => rw [hTr.2.2.2.2.2.1]; exact subStepPos level 36 (Nat.lt_of_lt_of_le (by decide : 36 < 49) hGe)
    | 7 => rw [hTr.2.2.2.2.2.2.1]; exact subStepPos level 44 (Nat.lt_of_lt_of_le (by decide : 44 < 49) hGe)
    | k + 8 =>
      have hEq : k + 8 = 8 + k := Nat.add_comm k 8
      rw [hEq, rebuildRunAdd, hTr.2.2.2.2.2.2.2]
      rw [rebuildRunCongr ruleB (fun j => onceAtSchedule 5 (8 + j)) (fun _ => holdMove) k
        (steadyStateRB 5 (level - 48)) (fun j _ => by
          dsimp only
          rw [Nat.add_comm 8 j]; rfl)]
      rw [steadyFiveInvariant (level - 48)
        (subStepPos level 48 (Nat.lt_of_lt_of_le (by decide : 48 < 49) hGe)) k]
      exact subStepPos level 48 (Nat.lt_of_lt_of_le (by decide : 48 < 49) hGe)

/-- Concrete witness: direct `1 -> 5` fails at `48` and succeeds forever at `49`. -/
theorem directFiveWitness48And49 :
    (rebuildRun ruleB (onceAtSchedule 5) 8 (steadyStateRB 1 48)).level = 0 ∧
      rebuildRun ruleB (onceAtSchedule 5) 8 (steadyStateRB 1 49) = steadyStateRB 5 1 :=
  ⟨directFiveCollapsesBelow49 48 (Nat.le_refl 48), directFiveReachesSteady 49 (Nat.le_refl 49)⟩

/-- Pure `Nat` helper proving `a = b = c = d = 1 ∧ level = 10` when `a,b,c,d >= 1`,
`level <= 10`, and `3*a + 3*b + 2*c + d < level`. -/
private theorem forceOnesAtTen (level a b c d : Nat)
    (hLe : level ≤ 10) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hGt : 3 * a + 3 * b + 2 * c + d < level) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ level = 10 := by
  have hBase : 9 ≤ 3 * a + 3 * b + 2 * c + d := by
    have h1 : 3 ≤ 3 * a := Nat.mul_le_mul_left 3 ha
    have h2 : 3 ≤ 3 * b := Nat.mul_le_mul_left 3 hb
    have h3 : 2 ≤ 2 * c := Nat.mul_le_mul_left 2 hc
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) hd
  have hLv10 : level = 10 := Nat.le_antisymm hLe (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hBase hGt))
  have hSum9 : 3 * a + 3 * b + 2 * c + d = 9 := by
    rw [hLv10] at hGt
    exact Nat.le_antisymm (Nat.le_of_lt_succ hGt) hBase
  have ha1 : a = 1 := by
    by_cases h : a ≤ 1
    · exact Nat.le_antisymm h ha
    · have ha2 : 2 ≤ a := Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
      have hTooBig : 12 ≤ 3 * a + 3 * b + 2 * c + d := by
        exact Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 ha2) (Nat.mul_le_mul_left 3 hb))
            (Nat.mul_le_mul_left 2 hc)) hd
      exact absurd (hSum9 ▸ hTooBig) (by decide)
  have hb1 : b = 1 := by
    by_cases h : b ≤ 1
    · exact Nat.le_antisymm h hb
    · have hb2 : 2 ≤ b := Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
      have hTooBig : 12 ≤ 3 * a + 3 * b + 2 * c + d := by
        exact Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 ha) (Nat.mul_le_mul_left 3 hb2))
            (Nat.mul_le_mul_left 2 hc)) hd
      exact absurd (hSum9 ▸ hTooBig) (by decide)
  have hc1 : c = 1 := by
    by_cases h : c ≤ 1
    · exact Nat.le_antisymm h hc
    · have hc2 : 2 ≤ c := Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
      have hTooBig : 11 ≤ 3 * a + 3 * b + 2 * c + d := by
        exact Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 ha) (Nat.mul_le_mul_left 3 hb))
            (Nat.mul_le_mul_left 2 hc2)) hd
      exact absurd (hSum9 ▸ hTooBig) (by decide)
  have hd1 : d = 1 := by
    by_cases h : d ≤ 1
    · exact Nat.le_antisymm h hd
    · have hd2 : 2 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
      have hTooBig : 10 ≤ 3 * a + 3 * b + 2 * c + d := by
        exact Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 ha) (Nat.mul_le_mul_left 3 hb))
            (Nat.mul_le_mul_left 2 hc)) hd2
      exact absurd (hSum9 ▸ hTooBig) (by decide)
  exact ⟨ha1, hb1, hc1, hd1, hLv10⟩

private theorem reviseHeldSucc (n q v : Nat) (h : 1 ≤ n) :
    reviseHeld n q (Option.some v) = v := by
  cases n with
  | zero => exact absurd h (by decide)
  | succ m => rfl

/-- General monotone lower bound: any five-step schedule with quotas `1+a, 1+b, 1+c, 1+d, 1+e`
(`1 <= a, b, c, d, e <= 4`) starting from `armedStateRB (1+a) level` with `level <= 10`
collapses to `level = 0` within `6` steps. -/
theorem monotoneFiveStepsCollapseBelow11 (level a b c d e : Nat)
    (hLe : level ≤ 10)
    (ha : 1 ≤ a ∧ a ≤ 4) (hb : 1 ≤ b ∧ b ≤ 4)
    (hc : 1 ≤ c ∧ c ≤ 4) (hd : 1 ≤ d ∧ d ≤ 4) (he : 1 ≤ e ∧ e ≤ 4) :
    let sched : Nat → RebuildMove := fun
      | 0 => quotaMove (1 + b)
      | 1 => quotaMove (1 + c)
      | 2 => quotaMove (1 + d)
      | 3 => quotaMove (1 + e)
      | _ => holdMove
    (rebuildRun ruleB sched 6 (armedStateRB (1 + a) level)).level = 0 := by
  intro sched
  by_cases h0 : level = 0
  · exact zeroLevelStaysZero ruleB sched (armedStateRB (1 + a) level) 0 h0 6
  · have hPos0 : 0 < level := Nat.pos_of_ne_zero h0
    have hS0 : rebuildRun ruleB sched 1 (armedStateRB (1 + a) level) =
        { quota := 1 + b, level := level, holders := [1 + a, 1, 1, 1], others := [4, 4, 4, 4] } :=
      stepRB (1 + a) level 1 1 1 1 4 4 4 4 level (Option.some (1 + b)) hPos0
        (Nat.le_add_left 20 level) (addSubCancelPure level 20)
    by_cases h1 : level ≤ a
    · have hTake1 : (1 + a + 1 + 1 + 1) + (4 + 4 + 4 + 4) = 20 + a := by
        calc (1 + a + 1 + 1 + 1) + 16 = (a + 4) + 16 := by
              rw [Nat.add_comm 1 a, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
          _ = 20 + a := by rw [Nat.add_assoc, Nat.add_comm a 20]
      have hEnd : (rebuildRun ruleB sched 2 (armedStateRB (1 + a) level)).level = 0 := by
        change (rebuildStep ruleB (quotaMove (1 + c)) (rebuildRun ruleB sched 1 _)).level = 0
        rw [hS0]
        exact stepRBCollapse (1 + b) level (1 + a) 1 1 1 4 4 4 4 (Option.some (1 + c))
          (Or.inr (by rw [hTake1, Nat.add_comm 20 a]; exact Nat.add_le_add_right h1 20))
      exact zeroLevelStaysZero ruleB sched (armedStateRB (1 + a) level) 2 hEnd 4
    · have hGt1 : a < level := Nat.lt_of_not_ge h1
      have hTake1 : (1 + a + 1 + 1 + 1) + (4 + 4 + 4 + 4) = 20 + a := by
        calc (1 + a + 1 + 1 + 1) + 16 = (a + 4) + 16 := by
              rw [Nat.add_comm 1 a, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
          _ = 20 + a := by rw [Nat.add_assoc, Nat.add_comm a 20]
      have hS1 : rebuildRun ruleB sched 2 (armedStateRB (1 + a) level) =
          { quota := 1 + c, level := level - a, holders := [1 + b, 1 + a, 1, 1], others := [4, 4, 4, 4] } := by
        change rebuildStep ruleB (quotaMove (1 + c)) (rebuildRun ruleB sched 1 _) = _
        rw [hS0]
        have hEq := stepRB (1 + b) level (1 + a) 1 1 1 4 4 4 4 (level - a) (Option.some (1 + c))
          hPos0 (by rw [hTake1, Nat.add_comm 20 a]; exact Nat.add_le_add_right (Nat.le_of_lt hGt1) 20)
          (by rw [hTake1, Nat.add_comm 20 a]; exact addSubAddRightPure level 20 a)
        dsimp only [quotaMove]
        rw [hEq, reviseHeldSucc _ _ _ (Nat.succ_le_of_lt (Nat.add_pos_right _ (by decide : 0 < 1)))]
      have hTake2 : (1 + b + (1 + a) + 1 + 1) + (4 + 4 + 4 + 4) = 20 + (a + b) := monoTake2Eq a b
      by_cases h2 : level ≤ 2 * a + b
      · have hEnd : (rebuildRun ruleB sched 3 (armedStateRB (1 + a) level)).level = 0 := by
          change (rebuildStep ruleB (quotaMove (1 + d)) (rebuildRun ruleB sched 2 _)).level = 0
          rw [hS1]
          exact stepRBCollapse (1 + c) (level - a) (1 + b) (1 + a) 1 1 4 4 4 4 (Option.some (1 + d))
            (Or.inr (by
              rw [hTake2]
              have hSum : level ≤ a + (a + b) := by
                rw [← Nat.add_assoc, ← Nat.two_mul]; exact h2
              have hSub := subLeOfLeAdd level a (20 + (a + b))
                (Nat.le_add_right 20 (a + b))
                (by rw [addSubCancelLeftPure]; exact hSum)
              exact hSub))
        exact zeroLevelStaysZero ruleB sched (armedStateRB (1 + a) level) 3 hEnd 3
      · have hGt2 : 2 * a + b < level := Nat.lt_of_not_ge h2
        have hSum2 : a + (a + b) < level := by rw [← Nat.add_assoc, ← Nat.two_mul]; exact hGt2
        have hTake2Le : (1 + b + (1 + a) + 1 + 1) + (4 + 4 + 4 + 4) ≤ level - a + 20 := by
          rw [hTake2]
          exact takeLeOfSubGe level a (20 + (a + b)) (Nat.le_of_lt hGt1)
            (by rw [Nat.add_comm 20 (a + b), ← Nat.add_assoc]; exact Nat.add_le_add_right (Nat.le_of_lt hSum2) 20)
        have hNext2 : level - a + 20 - ((1 + b + (1 + a) + 1 + 1) + (4 + 4 + 4 + 4)) = level - 2 * a - b := by
          rw [hTake2, drawStepEq level a (20 + (a + b)) (Nat.le_add_right 20 (a + b)),
              addSubCancelLeftPure, ← Nat.add_assoc, ← Nat.two_mul, subSubPure]
        have hS2 : rebuildRun ruleB sched 3 (armedStateRB (1 + a) level) =
            { quota := 1 + d, level := level - 2 * a - b,
              holders := [1 + c, 1 + b, 1 + a, 1], others := [4, 4, 4, 4] } := by
          change rebuildStep ruleB (quotaMove (1 + d)) (rebuildRun ruleB sched 2 _) = _
          rw [hS1]
          have hEq := stepRB (1 + c) (level - a) (1 + b) (1 + a) 1 1 4 4 4 4 (level - 2 * a - b)
            (Option.some (1 + d)) (subStepPos level a hGt1) hTake2Le hNext2
          dsimp only [quotaMove]
          rw [hEq, reviseHeldSucc _ _ _ (Nat.succ_le_of_lt (Nat.add_pos_right _ (by decide : 0 < 1)))]
        have hTake3 : (1 + c + (1 + b) + (1 + a) + 1) + (4 + 4 + 4 + 4) = 20 + (a + b + c) := monoTake3Eq a b c
        have hD2 : 2 * a + b ≤ level := Nat.le_of_lt hGt2
        have hLv2Eq : level - 2 * a - b = level - (2 * a + b) := subSubPure level (2 * a) b
        by_cases h3 : level ≤ 3 * a + 2 * b + c
        · have hEnd : (rebuildRun ruleB sched 4 (armedStateRB (1 + a) level)).level = 0 := by
            change (rebuildStep ruleB (quotaMove (1 + e)) (rebuildRun ruleB sched 3 _)).level = 0
            rw [hS2]
            exact stepRBCollapse (1 + d) (level - 2 * a - b) (1 + c) (1 + b) (1 + a) 1 4 4 4 4
              (Option.some (1 + e)) (Or.inr (by
                rw [hTake3, hLv2Eq]
                have hSum : level ≤ (2 * a + b) + (a + b + c) := by
                  rw [monoEq3 a b c]; exact h3
                exact subLeOfLeAdd level (2 * a + b) (20 + (a + b + c))
                  (Nat.le_add_right 20 (a + b + c)) (by rw [addSubCancelLeftPure]; exact hSum)))
          exact zeroLevelStaysZero ruleB sched (armedStateRB (1 + a) level) 4 hEnd 2
        · have hGt3 : 3 * a + 2 * b + c < level := Nat.lt_of_not_ge h3
          have hEq3 : (2 * a + b) + (a + b + c) = 3 * a + 2 * b + c := monoEq3 a b c
          have hTake3Le : (1 + c + (1 + b) + (1 + a) + 1) + (4 + 4 + 4 + 4) ≤ level - 2 * a - b + 20 := by
            rw [hTake3, hLv2Eq]
            exact takeLeOfSubGe level (2 * a + b) (20 + (a + b + c)) hD2
              (by rw [Nat.add_comm 20 (a + b + c), ← Nat.add_assoc, hEq3]
                  exact Nat.add_le_add_right (Nat.le_of_lt hGt3) 20)
          have hNext3 : level - 2 * a - b + 20 - ((1 + c + (1 + b) + (1 + a) + 1) + (4 + 4 + 4 + 4)) =
              level - 3 * a - 2 * b - c := by
            rw [hTake3, hLv2Eq, drawStepEq level (2 * a + b) (20 + (a + b + c)) (Nat.le_add_right 20 _),
                addSubCancelLeftPure, hEq3, ← subSubPure, ← subSubPure]
          have hS3 : rebuildRun ruleB sched 4 (armedStateRB (1 + a) level) =
              { quota := 1 + e, level := level - 3 * a - 2 * b - c,
                holders := [1 + d, 1 + c, 1 + b, 1 + a], others := [4 - a, 4, 4, 4] } := by
            change rebuildStep ruleB (quotaMove (1 + e)) (rebuildRun ruleB sched 3 _) = _
            rw [hS2]
            have hEq := stepRB (1 + d) (level - 2 * a - b) (1 + c) (1 + b) (1 + a) 1 4 4 4 4
              (level - 3 * a - 2 * b - c) (Option.some (1 + e))
              (by rw [hLv2Eq]; exact subStepPos level (2 * a + b) hGt2) hTake3Le hNext3
            dsimp only [quotaMove]
            rw [hEq, reviseHeldSucc _ _ _ (Nat.succ_le_of_lt (Nat.add_pos_right _ (by decide : 0 < 1)))]
            have hO : 6 - (1 + a + 1) = 4 - a := by
              have h1a : 1 + a + 1 = 2 + a := by rw [Nat.add_comm 1 a, Nat.add_assoc, Nat.add_comm a 2]
              rw [h1a]
              exact subAddEqPure 6 2 a
            have hH : (match 1 + a + 1 with | 0 => 0 | _ + 1 => 1 + d) = 1 + d := rfl
            rw [hO, hH]
          have hTake4 : (1 + d + (1 + c) + (1 + b) + (1 + a)) + (4 - a + 4 + 4 + 4) =
              20 + (b + c + d) := monoTake4Eq a b c d (addSubCancelPrimePure ha.2)
          have hD3 : 3 * a + 2 * b + c ≤ level := Nat.le_of_lt hGt3
          have hLv3Eq : level - 3 * a - 2 * b - c = level - (3 * a + 2 * b + c) := by
            rw [subSubPure, subSubPure, ← Nat.add_assoc]
          by_cases h4 : level ≤ 3 * a + 3 * b + 2 * c + d
          · have hEnd : (rebuildRun ruleB sched 5 (armedStateRB (1 + a) level)).level = 0 := by
              change (rebuildStep ruleB holdMove (rebuildRun ruleB sched 4 _)).level = 0
              rw [hS3]
              exact stepRBCollapse (1 + e) (level - 3 * a - 2 * b - c) (1 + d) (1 + c) (1 + b) (1 + a)
                (4 - a) 4 4 4 Option.none (Or.inr (by
                  rw [hTake4, hLv3Eq]
                  have hSum : level ≤ (3 * a + 2 * b + c) + (b + c + d) := by
                    rw [monoEq4 a b c d]; exact h4
                  exact subLeOfLeAdd level (3 * a + 2 * b + c) (20 + (b + c + d))
                    (Nat.le_add_right 20 (b + c + d)) (by rw [addSubCancelLeftPure]; exact hSum)))
            exact zeroLevelStaysZero ruleB sched (armedStateRB (1 + a) level) 5 hEnd 1
          · have hGt4 : 3 * a + 3 * b + 2 * c + d < level := Nat.lt_of_not_ge h4
            have hForce := forceOnesAtTen level a b c d hLe ha.1 hb.1 hc.1 hd.1 hGt4
            rcases hForce with ⟨rfl, rfl, rfl, rfl, rfl⟩
            have hS4 : rebuildRun ruleB sched 5 (armedStateRB 2 10) =
                { quota := 1 + e, level := 1,
                  holders := [1 + e, 2, 2, 2], others := [2, 3, 4, 4] } := by
              change rebuildStep ruleB holdMove (rebuildRun ruleB sched 4 _) = _
              rw [hS3]
              exact stepRB (1 + e) 4 2 2 2 2 3 4 4 4 1 Option.none
                (by decide) (by decide) (by decide)
            change (rebuildStep ruleB holdMove (rebuildRun ruleB sched 5 _)).level = 0
            rw [hS4]
            exact stepRBCollapse (1 + e) 1 (1 + e) 2 2 2 2 3 4 4 Option.none
              (Or.inr (by
                have hT : (1 + e + 2 + 2 + 2) + (2 + 3 + 4 + 4) = 20 + e := by
                  rw [Nat.add_comm 1 e, Nat.add_assoc e 1 2, Nat.add_assoc e (1 + 2) 2,
                      Nat.add_assoc e (1 + 2 + 2) 2, Nat.add_assoc e (1 + 2 + 2 + 2) 13, Nat.add_comm e 20]
                rw [hT]
                exact Nat.add_le_add_left he.1 20))

/-- Monotone schedule witness: `1 -> 2` at step `0`, hold `2` for `24` rounds, then `2 -> 5`. -/
def monotoneTwoThenFive (k : Nat) : RebuildMove :=
  if k = 0 then quotaMove 2
  else if k = 24 then quotaMove 5
  else holdMove

/-- `steadyStateRB 2 level` gains `+4` stock per round under `holdMove`. -/
theorem steadyTwoGrows (level : Nat) (hPos : 0 < level) (t : Nat) :
    rebuildRun ruleB (fun _ => holdMove) t (steadyStateRB 2 level) =
      steadyStateRB 2 (level + 4 * t) := by
  induction t with
  | zero => exact congrArg (steadyStateRB 2) (by rw [Nat.mul_zero, Nat.add_zero])
  | succ k ih =>
    change rebuildStep ruleB holdMove (rebuildRun ruleB (fun _ => holdMove) k _) = _
    rw [ih]
    have hLvPos : 0 < level + 4 * k := Nat.lt_of_lt_of_le hPos (Nat.le_add_right level (4 * k))
    have hNext : level + 4 * k + 20 - 16 = level + 4 * (k + 1) := by
      rw [addSubAssocPure _ (by decide : 16 ≤ 20), Nat.mul_succ, ← Nat.add_assoc]
    exact stepRB 2 (level + 4 * k) 2 2 2 2 2 2 2 2 (level + 4 * (k + 1)) Option.none
      hLvPos (Nat.le_trans (by decide : 16 ≤ 20) (Nat.le_add_left 20 _)) hNext

/-- Helper: `monotoneTwoThenFive` equals `holdMove` whenever `k ≠ 0` and `k ≠ 24`. -/
private theorem monoHoldOfNe (k : Nat) (h0 : k ≠ 0) (h24 : k ≠ 24) :
    monotoneTwoThenFive k = holdMove := by
  dsimp only [monotoneTwoThenFive]
  rw [if_neg h0, if_neg h24]

/-- Exact monotone step upper bound: `level = 11` transitions cleanly from `1` to `5` via `2`,
reaching `steadyStateRB 5 55` at step `32` with stock strictly positive forever. -/
theorem monotoneTwoThenFiveSufficient11 :
    (∀ t, 0 < (rebuildRun ruleB monotoneTwoThenFive t (steadyStateRB 1 11)).level) ∧
      rebuildRun ruleB monotoneTwoThenFive 32 (steadyStateRB 1 11) = steadyStateRB 5 55 ∧
      (∀ t, rebuildRun ruleB monotoneTwoThenFive (32 + t) (steadyStateRB 1 11) =
        steadyStateRB 5 55) := by
  have h0 : rebuildRun ruleB monotoneTwoThenFive 1 (steadyStateRB 1 11) =
      { quota := 2, level := 11, holders := [1, 1, 1, 1], others := [4, 4, 4, 4] } :=
    stepRB 1 11 1 1 1 1 4 4 4 4 11 (Option.some 2) (by decide) (by decide) (by decide)
  have h1 : rebuildRun ruleB monotoneTwoThenFive 2 (steadyStateRB 1 11) =
      { quota := 2, level := 11, holders := [2, 1, 1, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 1 _) = _
    rw [h0]; exact stepRB 2 11 1 1 1 1 4 4 4 4 11 Option.none (by decide) (by decide) (by decide)
  have h2 : rebuildRun ruleB monotoneTwoThenFive 3 (steadyStateRB 1 11) =
      { quota := 2, level := 10, holders := [2, 2, 1, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 2 _) = _
    rw [h1]; exact stepRB 2 11 2 1 1 1 4 4 4 4 10 Option.none (by decide) (by decide) (by decide)
  have h3 : rebuildRun ruleB monotoneTwoThenFive 4 (steadyStateRB 1 11) =
      { quota := 2, level := 8, holders := [2, 2, 2, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 3 _) = _
    rw [h2]; exact stepRB 2 10 2 2 1 1 4 4 4 4 8 Option.none (by decide) (by decide) (by decide)
  have h4 : rebuildRun ruleB monotoneTwoThenFive 5 (steadyStateRB 1 11) =
      { quota := 2, level := 5, holders := [2, 2, 2, 2], others := [3, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 4 _) = _
    rw [h3]; exact stepRB 2 8 2 2 2 1 4 4 4 4 5 Option.none (by decide) (by decide) (by decide)
  have h5 : rebuildRun ruleB monotoneTwoThenFive 6 (steadyStateRB 1 11) =
      { quota := 2, level := 2, holders := [2, 2, 2, 2], others := [2, 3, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 5 _) = _
    rw [h4]; exact stepRB 2 5 2 2 2 2 3 4 4 4 2 Option.none (by decide) (by decide) (by decide)
  have h6 : rebuildRun ruleB monotoneTwoThenFive 7 (steadyStateRB 1 11) =
      { quota := 2, level := 1, holders := [2, 2, 2, 2], others := [2, 2, 3, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 6 _) = _
    rw [h5]; exact stepRB 2 2 2 2 2 2 2 3 4 4 1 Option.none (by decide) (by decide) (by decide)
  have h7 : rebuildRun ruleB monotoneTwoThenFive 8 (steadyStateRB 1 11) =
      { quota := 2, level := 2, holders := [2, 2, 2, 2], others := [2, 2, 2, 3] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 7 _) = _
    rw [h6]; exact stepRB 2 1 2 2 2 2 2 2 3 4 2 Option.none (by decide) (by decide) (by decide)
  have h8 : rebuildRun ruleB monotoneTwoThenFive 9 (steadyStateRB 1 11) =
      steadyStateRB 2 5 := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 8 _) = _
    rw [h7]; exact stepRB 2 2 2 2 2 2 2 2 2 3 5 Option.none (by decide) (by decide) (by decide)
  have hMid : ∀ k, k ≤ 15 →
      rebuildRun ruleB monotoneTwoThenFive (9 + k) (steadyStateRB 1 11) =
        steadyStateRB 2 (5 + 4 * k) := by
    intro k hk
    rw [rebuildRunAdd, h8]
    rw [rebuildRunCongr ruleB (fun j => monotoneTwoThenFive (9 + j)) (fun _ => holdMove) k
      (steadyStateRB 2 5) (fun j hj =>
        monoHoldOfNe (9 + j) (Nat.ne_of_gt (Nat.add_pos_left (by decide : 0 < 9) j))
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 9)
            (Nat.le_trans (Nat.add_le_add_left hk 9) (by decide : 9 + 15 ≤ 24)))))]
    exact steadyTwoGrows 5 (by decide) k
  have h24 : rebuildRun ruleB monotoneTwoThenFive 24 (steadyStateRB 1 11) = steadyStateRB 2 65 :=
    hMid 15 (Nat.le_refl 15)
  have h25 : rebuildRun ruleB monotoneTwoThenFive 25 (steadyStateRB 1 11) =
      { quota := 5, level := 69, holders := [2, 2, 2, 2], others := [2, 2, 2, 2] } := by
    change rebuildStep ruleB (quotaMove 5) (rebuildRun ruleB monotoneTwoThenFive 24 _) = _
    rw [h24]; exact stepRB 2 65 2 2 2 2 2 2 2 2 69 (Option.some 5) (by decide) (by decide) (by decide)
  have h26 : rebuildRun ruleB monotoneTwoThenFive 26 (steadyStateRB 1 11) =
      { quota := 5, level := 73, holders := [5, 2, 2, 2], others := [2, 2, 2, 2] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 25 _) = _
    rw [h25]; exact stepRB 5 69 2 2 2 2 2 2 2 2 73 Option.none (by decide) (by decide) (by decide)
  have h27 : rebuildRun ruleB monotoneTwoThenFive 27 (steadyStateRB 1 11) =
      { quota := 5, level := 74, holders := [5, 5, 2, 2], others := [2, 2, 2, 2] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 26 _) = _
    rw [h26]; exact stepRB 5 73 5 2 2 2 2 2 2 2 74 Option.none (by decide) (by decide) (by decide)
  have h28 : rebuildRun ruleB monotoneTwoThenFive 28 (steadyStateRB 1 11) =
      { quota := 5, level := 72, holders := [5, 5, 5, 2], others := [2, 2, 2, 2] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 27 _) = _
    rw [h27]; exact stepRB 5 74 5 5 2 2 2 2 2 2 72 Option.none (by decide) (by decide) (by decide)
  have h29 : rebuildRun ruleB monotoneTwoThenFive 29 (steadyStateRB 1 11) =
      { quota := 5, level := 67, holders := [5, 5, 5, 5], others := [0, 2, 2, 2] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 28 _) = _
    rw [h28]; exact stepRB 5 72 5 5 5 2 2 2 2 2 67 Option.none (by decide) (by decide) (by decide)
  have h30 : rebuildRun ruleB monotoneTwoThenFive 30 (steadyStateRB 1 11) =
      { quota := 5, level := 61, holders := [5, 5, 5, 5], others := [0, 0, 2, 2] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 29 _) = _
    rw [h29]; exact stepRB 5 67 5 5 5 5 0 2 2 2 61 Option.none (by decide) (by decide) (by decide)
  have h31 : rebuildRun ruleB monotoneTwoThenFive 31 (steadyStateRB 1 11) =
      { quota := 5, level := 57, holders := [5, 5, 5, 5], others := [0, 0, 0, 2] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 30 _) = _
    rw [h30]; exact stepRB 5 61 5 5 5 5 0 0 2 2 57 Option.none (by decide) (by decide) (by decide)
  have h32 : rebuildRun ruleB monotoneTwoThenFive 32 (steadyStateRB 1 11) = steadyStateRB 5 55 := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB monotoneTwoThenFive 31 _) = _
    rw [h31]; exact stepRB 5 57 5 5 5 5 0 0 0 2 55 Option.none (by decide) (by decide) (by decide)
  have hTail : ∀ t, rebuildRun ruleB monotoneTwoThenFive (32 + t) (steadyStateRB 1 11) =
      steadyStateRB 5 55 := by
    intro t
    rw [rebuildRunAdd, h32]
    rw [rebuildRunCongr ruleB (fun j => monotoneTwoThenFive (32 + j)) (fun _ => holdMove) t
      (steadyStateRB 5 55) (fun j _ =>
        monoHoldOfNe (32 + j)
          (Nat.ne_of_gt (Nat.add_pos_left (by decide : 0 < 32) j))
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 24 < 32) (Nat.le_add_right 32 j))))]
    exact steadyFiveInvariant 55 (by decide) t
  refine ⟨?_, h32, hTail⟩
  intro t
  by_cases hLow : t < 9
  · match t with
    | 0 => exact (by decide : 0 < 11)
    | 1 => rw [h0]; exact (by decide : 0 < 11)
    | 2 => rw [h1]; exact (by decide : 0 < 11)
    | 3 => rw [h2]; exact (by decide : 0 < 10)
    | 4 => rw [h3]; exact (by decide : 0 < 8)
    | 5 => rw [h4]; exact (by decide : 0 < 5)
    | 6 => rw [h5]; exact (by decide : 0 < 2)
    | 7 => rw [h6]; exact (by decide : 0 < 1)
    | 8 => rw [h7]; exact (by decide : 0 < 2)
    | n + 9 => exact absurd hLow (Nat.not_lt_of_ge (Nat.le_add_left 9 n))
  · by_cases hMidB : t ≤ 24
    · have hGe9 : 9 ≤ t := Nat.le_of_not_lt hLow
      have hSplit : t = 9 + (t - 9) := (addSubCancelPrimePure hGe9).symm
      rw [hSplit, hMid (t - 9) (subLeOfLeAddPure hMidB)]
      change 0 < 5 + 4 * (t - 9)
      exact Nat.add_pos_left (by decide : 0 < 5) _
    · by_cases hHigh : t < 32
      · have hGe25 : 25 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_not_ge hMidB)
        have hK : t - 25 < 7 := subLtLeftOfLtAddPure hGe25 hHigh
        have hSplit : t = 25 + (t - 25) := (addSubCancelPrimePure hGe25).symm
        match hm : t - 25 with
        | 0 => rw [hSplit, hm, Nat.add_zero, h25]; exact (by decide : 0 < 69)
        | 1 => rw [hSplit, hm, h26]; exact (by decide : 0 < 73)
        | 2 => rw [hSplit, hm, h27]; exact (by decide : 0 < 74)
        | 3 => rw [hSplit, hm, h28]; exact (by decide : 0 < 72)
        | 4 => rw [hSplit, hm, h29]; exact (by decide : 0 < 67)
        | 5 => rw [hSplit, hm, h30]; exact (by decide : 0 < 61)
        | 6 => rw [hSplit, hm, h31]; exact (by decide : 0 < 57)
        | m + 7 =>
          rw [hm] at hK
          exact absurd hK (Nat.not_lt_of_ge (Nat.le_add_left 7 m))
      · have hGe32 : 32 ≤ t := Nat.le_of_not_lt hHigh
        have hSplit : t = 32 + (t - 32) := (addSubCancelPrimePure hGe32).symm
        rw [hSplit, hTail (t - 32)]; exact (by decide : 0 < 55)

/-- Concrete witness: monotone `1 -> 2 -> 5` collapses at `level = 10` (step `7`). -/
theorem monotoneTwoThenFiveFailsAt10 :
    (rebuildRun ruleB monotoneTwoThenFive 7 (steadyStateRB 1 10)).level = 0 := by
  decide

/-- General reversible lower bound: any schedule offering entrants with revisions kept in
`q >= 1` (matching `rB`'s allowed quota range `{1..5}`) that raises quota to `1 + a` (`a >= 1`)
from `armedStateRB (1 + a) level` with `level <= 3` collapses within `4` steps. -/
theorem reversibleFirstThreeStepsCollapseBelow4 (level a : Nat) (nextRev : Nat → Option Nat)
    (hMinQuota : ∀ k q, nextRev k = Option.some q → 1 ≤ q)
    (hLe : level ≤ 3) (ha : 1 ≤ a) :
    let sched : Nat → RebuildMove := fun k => { entrantsOn := true, revision := nextRev k }
    (rebuildRun ruleB sched 4 (armedStateRB (1 + a) level)).level = 0 := by
  intro sched
  by_cases h0 : level = 0
  · exact zeroLevelStaysZero ruleB sched (armedStateRB (1 + a) level) 0 h0 4
  · have hPos0 : 0 < level := Nat.pos_of_ne_zero h0
    let q1 := reviseHeld 4 (1 + a) (nextRev 0)
    have hq1 : 1 ≤ q1 := by
      dsimp [q1]
      cases hR : nextRev 0 with
      | none => exact Nat.le_add_right 1 a
      | some q => exact hMinQuota 0 q hR
    have hS0 : rebuildRun ruleB sched 1 (armedStateRB (1 + a) level) =
        { quota := q1, level := level, holders := [1 + a, 1, 1, 1], others := [4, 4, 4, 4] } :=
      stepRB (1 + a) level 1 1 1 1 4 4 4 4 level (nextRev 0) hPos0
        (Nat.le_add_left 20 level) (addSubCancelPure level 20)
    have hTake1 : (1 + a + 1 + 1 + 1) + (4 + 4 + 4 + 4) = 20 + a := by
      calc (1 + a + 1 + 1 + 1) + 16 = a + 20 := by
            rw [Nat.add_comm 1 a, Nat.add_assoc a 1 1, Nat.add_assoc a (1 + 1) 1,
                Nat.add_assoc a (1 + 1 + 1) 1, Nat.add_assoc a 4 16]
        _ = 20 + a := Nat.add_comm a 20
    by_cases h1 : level ≤ a
    · have hEnd : (rebuildRun ruleB sched 2 (armedStateRB (1 + a) level)).level = 0 := by
        change (rebuildStep ruleB (sched 1) (rebuildRun ruleB sched 1 _)).level = 0
        rw [hS0]
        exact stepRBCollapse q1 level (1 + a) 1 1 1 4 4 4 4 (nextRev 1)
          (Or.inr (by rw [hTake1, Nat.add_comm 20 a]; exact Nat.add_le_add_right h1 20))
      exact zeroLevelStaysZero ruleB sched (armedStateRB (1 + a) level) 2 hEnd 2
    · have hGt1 : a < level := Nat.lt_of_not_ge h1
      let q2 := reviseHeld ((1 + a) + 1 + 1 + 1) q1 (nextRev 1)
      have hq2 : 1 ≤ q2 := by
        dsimp [q2]
        have hPosH : ∃ m, (1 + a) + 1 + 1 + 1 = m + 1 := ⟨(1 + a) + 2, rfl⟩
        rcases hPosH with ⟨m, hm⟩
        rw [hm]
        cases hR : nextRev 1 with
        | none => exact hq1
        | some q => exact hMinQuota 1 q hR
      have hS1 : rebuildRun ruleB sched 2 (armedStateRB (1 + a) level) =
          { quota := q2, level := level - a, holders := [q1, 1 + a, 1, 1], others := [4, 4, 4, 4] } := by
        change rebuildStep ruleB (sched 1) (rebuildRun ruleB sched 1 _) = _
        rw [hS0]
        exact stepRB q1 level (1 + a) 1 1 1 4 4 4 4 (level - a) (nextRev 1) hPos0
          (by rw [hTake1, Nat.add_comm 20 a]; exact Nat.add_le_add_right (Nat.le_of_lt hGt1) 20)
          (by rw [hTake1, Nat.add_comm 20 a]; exact addSubAddRightPure level 20 a)
      by_cases h2 : level - a + 20 ≤ (q1 + (1 + a) + 1 + 1) + (4 + 4 + 4 + 4)
      · have hEnd : (rebuildRun ruleB sched 3 (armedStateRB (1 + a) level)).level = 0 := by
          change (rebuildStep ruleB (sched 2) (rebuildRun ruleB sched 2 _)).level = 0
          rw [hS1]
          exact stepRBCollapse q2 (level - a) q1 (1 + a) 1 1 4 4 4 4 (nextRev 2) (Or.inr h2)
        exact zeroLevelStaysZero ruleB sched (armedStateRB (1 + a) level) 3 hEnd 1
      · have hLt2 : (q1 + (1 + a) + 1 + 1) + (4 + 4 + 4 + 4) < level - a + 20 := Nat.lt_of_not_ge h2
        let nextLv := level - a + 20 - ((q1 + (1 + a) + 1 + 1) + (4 + 4 + 4 + 4))
        let q3 := reviseHeld (q1 + (1 + a) + 1 + 1) q2 (nextRev 2)
        have hS2 : rebuildRun ruleB sched 3 (armedStateRB (1 + a) level) =
            { quota := q3, level := nextLv, holders := [q2, q1, 1 + a, 1], others := [4, 4, 4, 4] } := by
          change rebuildStep ruleB (sched 2) (rebuildRun ruleB sched 2 _) = _
          rw [hS1]
          exact stepRB q2 (level - a) q1 (1 + a) 1 1 4 4 4 4 nextLv (nextRev 2)
            (subStepPos level a hGt1) (Nat.le_of_lt hLt2) rfl
        have hTake2Ge : 21 ≤ (q1 + (1 + a) + 1 + 1) + (4 + 4 + 4 + 4) := by
          calc 21 = 1 + 1 + 1 + 1 + 1 + 16 := by decide
            _ ≤ (q1 + (1 + a) + 1 + 1) + (4 + 4 + 4 + 4) := by
              exact Nat.add_le_add
                (Nat.add_le_add_right
                  (Nat.add_le_add_right
                    (Nat.add_le_add hq1 (Nat.add_le_add_left ha 1)) 1) 1)
                (Nat.le_refl 16)
        have hLvMinusLe : level - a ≤ 2 := by
          have : level ≤ 2 + a := Nat.le_trans hLe (Nat.add_le_add_left ha 2)
          exact subLeOfLeAddPure this
        have hNextLvLe : nextLv ≤ 1 := by
          dsimp only [nextLv]
          have hTop : level - a + 20 ≤ 22 := Nat.add_le_add_right hLvMinusLe 20
          have : level - a + 20 - ((q1 + (1 + a) + 1 + 1) + (4 + 4 + 4 + 4)) ≤ 22 - 21 :=
            Nat.le_trans (Nat.sub_le_sub_right hTop _) (subLeSubLeftPure hTake2Ge 22)
          exact this
        have hTake3Ge : 21 ≤ (q2 + q1 + (1 + a) + 1) + (4 + 4 + 4 + 4) := by
          calc 21 = 1 + 1 + (1 + 1) + 1 + 16 := by decide
            _ ≤ (q2 + q1 + (1 + a) + 1) + (4 + 4 + 4 + 4) := by
              exact Nat.add_le_add
                (Nat.add_le_add_right
                  (Nat.add_le_add (Nat.add_le_add hq2 hq1) (Nat.add_le_add_left ha 1)) 1)
                (Nat.le_refl 16)
        change (rebuildStep ruleB (sched 3) (rebuildRun ruleB sched 3 _)).level = 0
        rw [hS2]
        exact stepRBCollapse q3 nextLv q2 q1 (1 + a) 1 4 4 4 4 (nextRev 3)
          (Or.inr (Nat.le_trans (Nat.add_le_add_right hNextLvLe 20) hTake3Ge))

/-- Cyclic step index modulo `9` (pure structural recursion, zero `propext`). -/
def cycleIdx : Nat → Nat
  | 0 => 0
  | k + 1 => match cycleIdx k with
    | 8 => 0
    | r => r + 1

private theorem cycleIdxAdd9 (k : Nat) : cycleIdx (k + 9) = cycleIdx k := by
  have hBound : ∀ n : Nat, cycleIdx n < 9 := by
    intro n
    induction n with
    | zero => decide
    | succ m ih =>
      dsimp only [cycleIdx]
      cases hm : cycleIdx m with
      | zero => decide
      | succ r =>
        match r with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
        | 7 => decide
        | s + 8 =>
          rw [hm] at ih
          exact absurd ih (Nat.not_lt_of_ge (Nat.le_add_left 9 s))
  change (match cycleIdx (k + 8) with | 8 => 0 | r => r + 1) = cycleIdx k
  have hStep := hBound k
  cases hk : cycleIdx k with
  | zero => dsimp only [cycleIdx]; rw [hk]
  | succ r =>
    match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => dsimp only [cycleIdx]; rw [hk]
    | s + 8 =>
      rw [hk] at hStep
      exact absurd hStep (Nat.not_lt_of_ge (Nat.le_add_left 9 s))

private theorem cycleIdxMul9Add (k j : Nat) : cycleIdx (9 * k + j) = cycleIdx j := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.zero_add]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 9 j, ← Nat.add_assoc, cycleIdxAdd9, ih]

/-- One 9-round armed buildup cycle (starts from `armedStateRB 2 level`):
enters `2, 1, 1, 1, 1, 1, 1, 1, 1` and re-arms `2` at step `8`. -/
def armedPulseCycle (k : Nat) : RebuildMove :=
  match cycleIdx k with
  | 0 => quotaMove 1
  | 8 => quotaMove 2
  | _ => holdMove

private theorem armedPulseSteps (level : Nat) (hGe : 4 ≤ level) :
    rebuildRun ruleB armedPulseCycle 1 (armedStateRB 2 level) =
      { quota := 1, level := level, holders := [2, 1, 1, 1], others := [4, 4, 4, 4] } ∧
    rebuildRun ruleB armedPulseCycle 2 (armedStateRB 2 level) =
      { quota := 1, level := level - 1, holders := [1, 2, 1, 1], others := [4, 4, 4, 4] } ∧
    rebuildRun ruleB armedPulseCycle 3 (armedStateRB 2 level) =
      { quota := 1, level := level - 2, holders := [1, 1, 2, 1], others := [4, 4, 4, 4] } ∧
    rebuildRun ruleB armedPulseCycle 4 (armedStateRB 2 level) =
      { quota := 1, level := level - 3, holders := [1, 1, 1, 2], others := [3, 4, 4, 4] } ∧
    rebuildRun ruleB armedPulseCycle 5 (armedStateRB 2 level) =
      { quota := 1, level := level - 3, holders := [1, 1, 1, 1], others := [3, 3, 4, 4] } ∧
    rebuildRun ruleB armedPulseCycle 6 (armedStateRB 2 level) =
      { quota := 1, level := level - 1, holders := [1, 1, 1, 1], others := [4, 3, 3, 4] } ∧
    rebuildRun ruleB armedPulseCycle 7 (armedStateRB 2 level) =
      { quota := 1, level := level + 1, holders := [1, 1, 1, 1], others := [4, 4, 3, 3] } ∧
    rebuildRun ruleB armedPulseCycle 8 (armedStateRB 2 level) =
      { quota := 1, level := level + 3, holders := [1, 1, 1, 1], others := [4, 4, 4, 3] } ∧
    rebuildRun ruleB armedPulseCycle 9 (armedStateRB 2 level) =
      armedStateRB 2 (level + 4) := by
  have hPos0 : 0 < level := Nat.lt_of_lt_of_le (by decide : 0 < 4) hGe
  have hPos1 : 0 < level - 1 := subStepPos level 1 (Nat.lt_of_lt_of_le (by decide : 1 < 4) hGe)
  have hPos2 : 0 < level - 2 := subStepPos level 2 (Nat.lt_of_lt_of_le (by decide : 2 < 4) hGe)
  have hPos3 : 0 < level - 3 := subStepPos level 3 (Nat.lt_of_lt_of_le (by decide : 3 < 4) hGe)
  have h0 : rebuildRun ruleB armedPulseCycle 1 (armedStateRB 2 level) =
      { quota := 1, level := level, holders := [2, 1, 1, 1], others := [4, 4, 4, 4] } :=
    stepRB 2 level 1 1 1 1 4 4 4 4 level (Option.some 1) hPos0
      (Nat.le_add_left 20 level) (addSubCancelPure level 20)
  have h1 : rebuildRun ruleB armedPulseCycle 2 (armedStateRB 2 level) =
      { quota := 1, level := level - 1, holders := [1, 2, 1, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB armedPulseCycle 1 _) = _
    rw [h0]
    exact stepRB 1 level 2 1 1 1 4 4 4 4 (level - 1) Option.none hPos0
      (Nat.le_trans (by decide : 21 ≤ 4 + 20) (Nat.add_le_add_right hGe 20))
      (drawStepEq level 0 21 (by decide))
  have h2 : rebuildRun ruleB armedPulseCycle 3 (armedStateRB 2 level) =
      { quota := 1, level := level - 2, holders := [1, 1, 2, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB armedPulseCycle 2 _) = _
    rw [h1]
    exact stepRB 1 (level - 1) 1 2 1 1 4 4 4 4 (level - 2) Option.none hPos1
      (takeLeOfSubGe level 1 21 (Nat.le_trans (by decide : 1 ≤ 4) hGe)
        (Nat.le_trans (by decide : 1 + 21 ≤ 4 + 20) (Nat.add_le_add_right hGe 20)))
      (drawStepEq level 1 21 (by decide))
  have h3 : rebuildRun ruleB armedPulseCycle 4 (armedStateRB 2 level) =
      { quota := 1, level := level - 3, holders := [1, 1, 1, 2], others := [3, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB armedPulseCycle 3 _) = _
    rw [h2]
    exact stepRB 1 (level - 2) 1 1 2 1 4 4 4 4 (level - 3) Option.none hPos2
      (takeLeOfSubGe level 2 21 (Nat.le_trans (by decide : 2 ≤ 4) hGe)
        (Nat.le_trans (by decide : 2 + 21 ≤ 4 + 20) (Nat.add_le_add_right hGe 20)))
      (drawStepEq level 2 21 (by decide))
  have h4 : rebuildRun ruleB armedPulseCycle 5 (armedStateRB 2 level) =
      { quota := 1, level := level - 3, holders := [1, 1, 1, 1], others := [3, 3, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB armedPulseCycle 4 _) = _
    rw [h3]
    exact stepRB 1 (level - 3) 1 1 1 2 3 4 4 4 (level - 3) Option.none hPos3
      (Nat.le_add_left 20 _) (addSubCancelPure _ 20)
  have h5 : rebuildRun ruleB armedPulseCycle 6 (armedStateRB 2 level) =
      { quota := 1, level := level - 1, holders := [1, 1, 1, 1], others := [4, 3, 3, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB armedPulseCycle 5 _) = _
    rw [h4]
    exact stepRB 1 (level - 3) 1 1 1 1 3 3 4 4 (level - 1) Option.none hPos3
      (Nat.le_trans (by decide : 18 ≤ 20) (Nat.le_add_left 20 _))
      (by rw [addSubAssocPure _ (by decide : 18 ≤ 20)]
          change level - 3 + 2 = level - 1
          have h3 : level = (level - 3) + 3 := (subAddCancelPure (Nat.le_trans (by decide : 3 ≤ 4) hGe)).symm
          calc level - 3 + 2 = (level - 3 + 3) - 1 := by
                change (level - 3) + 2 = (level - 3) + (2 + 1) - 1
                rw [addSubAssocPure _ (by decide : 1 ≤ 2 + 1)]
            _ = level - 1 := by rw [← h3])
  have h6 : rebuildRun ruleB armedPulseCycle 7 (armedStateRB 2 level) =
      { quota := 1, level := level + 1, holders := [1, 1, 1, 1], others := [4, 4, 3, 3] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB armedPulseCycle 6 _) = _
    rw [h5]
    exact stepRB 1 (level - 1) 1 1 1 1 4 3 3 4 (level + 1) Option.none hPos1
      (Nat.le_trans (by decide : 18 ≤ 20) (Nat.le_add_left 20 _))
      (by rw [addSubAssocPure _ (by decide : 18 ≤ 20)]
          change level - 1 + 2 = level + 1
          have h1 : level = (level - 1) + 1 := (subAddCancelPure (Nat.le_trans (by decide : 1 ≤ 4) hGe)).symm
          calc level - 1 + 2 = (level - 1 + 1) + 1 := by rw [Nat.add_assoc]
            _ = level + 1 := by rw [← h1])
  have h7 : rebuildRun ruleB armedPulseCycle 8 (armedStateRB 2 level) =
      { quota := 1, level := level + 3, holders := [1, 1, 1, 1], others := [4, 4, 4, 3] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB armedPulseCycle 7 _) = _
    rw [h6]
    exact stepRB 1 (level + 1) 1 1 1 1 4 4 3 3 (level + 3) Option.none
      (Nat.add_pos_right level (by decide : 0 < 1))
      (Nat.le_trans (by decide : 18 ≤ 20) (Nat.le_add_left 20 _))
      (by rw [addSubAssocPure _ (by decide : 18 ≤ 20), Nat.add_assoc])
  have h8 : rebuildRun ruleB armedPulseCycle 9 (armedStateRB 2 level) = armedStateRB 2 (level + 4) := by
    change rebuildStep ruleB (quotaMove 2) (rebuildRun ruleB armedPulseCycle 8 _) = _
    rw [h7]
    exact stepRB 1 (level + 3) 1 1 1 1 4 4 4 3 (level + 4) (Option.some 2)
      (Nat.add_pos_right level (by decide : 0 < 3))
      (Nat.le_trans (by decide : 19 ≤ 20) (Nat.le_add_left 20 _))
      (by rw [addSubAssocPure _ (by decide : 19 ≤ 20), Nat.add_assoc])
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- One 9-round armed cycle restores the exact cohort structure and adds `+4` stock,
with stock strictly positive at every intermediate step when `level >= 4`. -/
theorem armedPulseCycleTrace (level : Nat) (hGe : 4 ≤ level) :
    rebuildRun ruleB armedPulseCycle 9 (armedStateRB 2 level) = armedStateRB 2 (level + 4) ∧
    (∀ k, k ≤ 9 → 0 < (rebuildRun ruleB armedPulseCycle k (armedStateRB 2 level)).level) := by
  have h := armedPulseSteps level hGe
  refine ⟨h.2.2.2.2.2.2.2.2, ?_⟩
  intro k hk
  match k with
  | 0 => exact Nat.lt_of_lt_of_le (by decide : 0 < 4) hGe
  | 1 => rw [h.1]; exact Nat.lt_of_lt_of_le (by decide : 0 < 4) hGe
  | 2 => rw [h.2.1]; exact subStepPos level 1 (Nat.lt_of_lt_of_le (by decide : 1 < 4) hGe)
  | 3 => rw [h.2.2.1]; exact subStepPos level 2 (Nat.lt_of_lt_of_le (by decide : 2 < 4) hGe)
  | 4 => rw [h.2.2.2.1]; exact subStepPos level 3 (Nat.lt_of_lt_of_le (by decide : 3 < 4) hGe)
  | 5 => rw [h.2.2.2.2.1]; exact subStepPos level 3 (Nat.lt_of_lt_of_le (by decide : 3 < 4) hGe)
  | 6 => rw [h.2.2.2.2.2.1]; exact subStepPos level 1 (Nat.lt_of_lt_of_le (by decide : 1 < 4) hGe)
  | 7 => rw [h.2.2.2.2.2.2.1]; exact Nat.add_pos_right level (by decide : 0 < 1)
  | 8 => rw [h.2.2.2.2.2.2.2.1]; exact Nat.add_pos_right level (by decide : 0 < 3)
  | 9 => rw [h.2.2.2.2.2.2.2.2]; exact Nat.add_pos_right level (by decide : 0 < 4)
  | n + 10 => exact absurd hk (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 9 < 10) (Nat.le_add_left 10 n)))

/-- Iterating `n` armed 9-round cycles raises stock from `level` to `level + 4 * n`. -/
theorem armedPulseCyclesIterate (n level : Nat) (hGe : 4 ≤ level) :
    rebuildRun ruleB armedPulseCycle (9 * n) (armedStateRB 2 level) =
      armedStateRB 2 (level + 4 * n) := by
  induction n with
  | zero => exact congrArg (armedStateRB 2) (by rw [Nat.mul_zero, Nat.add_zero])
  | succ k ih =>
    have hMul : 9 * (k + 1) = 9 * k + 9 := Nat.mul_succ 9 k
    rw [hMul, rebuildRunAdd, ih]
    rw [rebuildRunCongr ruleB (fun j => armedPulseCycle (9 * k + j)) armedPulseCycle 9
      (armedStateRB 2 (level + 4 * k)) (fun j _ => by
        dsimp only [armedPulseCycle]
        rw [cycleIdxMul9Add k j])]
    rw [(armedPulseCycleTrace (level + 4 * k) (Nat.le_trans hGe (Nat.le_add_right level _))).1]
    exact congrArg (armedStateRB 2) (by rw [Nat.mul_succ, Nat.add_assoc])

/-- Full reversible schedule from `steadyStateRB 1 4`:
- step `0`: arm quota `2` (`armedStateRB 2 4`);
- steps `1..107`: run 11 complete cycles + first 8 steps of cycle 12 (`level = 51`);
- step `108`: finish cycle 12 with `quotaMove 5` (`armedStateRB 5 52`);
- steps `109..115`: transition into `steadyStateRB 5 4` at step `116`;
- steps `116+`: hold steady at quota `5` forever. -/
def reversiblePulseThenFive (k : Nat) : RebuildMove :=
  if k = 0 then quotaMove 2
  else if k < 108 then armedPulseCycle (k - 1)
  else if k = 108 then quotaMove 5
  else holdMove

/-- Exact reversible upper bound: starting from stock `4`, `reversiblePulseThenFive`
stays strictly positive forever and reaches `steadyStateRB 5 4` at step `116`. -/
theorem reversiblePulseSufficient4 :
    (∀ t, 0 < (rebuildRun ruleB reversiblePulseThenFive t (steadyStateRB 1 4)).level) ∧
      rebuildRun ruleB reversiblePulseThenFive 116 (steadyStateRB 1 4) = steadyStateRB 5 4 ∧
      (∀ t, rebuildRun ruleB reversiblePulseThenFive (116 + t) (steadyStateRB 1 4) =
        steadyStateRB 5 4) := by
  have hStep0 : rebuildRun ruleB reversiblePulseThenFive 1 (steadyStateRB 1 4) = armedStateRB 2 4 :=
    stepRB 1 4 1 1 1 1 4 4 4 4 4 (Option.some 2) (by decide) (by decide) (by decide)
  have hPrefix : ∀ k, k ≤ 107 →
      rebuildRun ruleB reversiblePulseThenFive (1 + k) (steadyStateRB 1 4) =
        rebuildRun ruleB armedPulseCycle k (armedStateRB 2 4) := by
    intro k hk
    rw [rebuildRunAdd, hStep0]
    exact rebuildRunCongr ruleB (fun j => reversiblePulseThenFive (1 + j)) armedPulseCycle k
      (armedStateRB 2 4) (fun j hj => by
        dsimp only [reversiblePulseThenFive]
        have hNe0 : 1 + j ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (by decide : 0 < 1) j)
        have hLt : 1 + j < 108 :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj 1) (Nat.add_le_add_left hk 1)
        rw [if_neg hNe0, if_pos hLt]
        rw [addSubCancelLeftPure])
  have hStep108 : rebuildRun ruleB reversiblePulseThenFive 108 (steadyStateRB 1 4) =
      { quota := 1, level := 51, holders := [1, 1, 1, 1], others := [4, 4, 4, 3] } := by
    have hCycle12 : rebuildRun ruleB reversiblePulseThenFive (1 + 107) (steadyStateRB 1 4) =
        rebuildRun ruleB armedPulseCycle 8 (armedStateRB 2 48) := by
      rw [hPrefix 107 (Nat.le_refl 107)]
      change rebuildRun ruleB armedPulseCycle (99 + 8) (armedStateRB 2 4) = _
      rw [rebuildRunAdd, armedPulseCyclesIterate 11 4 (Nat.le_refl 4)]
      exact rebuildRunCongr ruleB (fun j => armedPulseCycle (99 + j)) armedPulseCycle 8
        (armedStateRB 2 48) (fun j _ => by
          dsimp only [armedPulseCycle]
          rw [cycleIdxMul9Add 11 j])
    rw [show (108 : Nat) = 1 + 107 from rfl, hCycle12]
    exact (armedPulseSteps 48 (by decide)).2.2.2.2.2.2.2.1
  have h109 : rebuildRun ruleB reversiblePulseThenFive 109 (steadyStateRB 1 4) =
      armedStateRB 5 52 := by
    change rebuildStep ruleB (quotaMove 5) (rebuildRun ruleB reversiblePulseThenFive 108 _) = _
    rw [hStep108]
    exact stepRB 1 51 1 1 1 1 4 4 4 3 52 (Option.some 5) (by decide) (by decide) (by decide)
  have h110 : rebuildRun ruleB reversiblePulseThenFive 110 (steadyStateRB 1 4) =
      { quota := 5, level := 52, holders := [5, 1, 1, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB reversiblePulseThenFive 109 _) = _
    rw [h109]; exact stepRB 5 52 1 1 1 1 4 4 4 4 52 Option.none (by decide) (by decide) (by decide)
  have h111 : rebuildRun ruleB reversiblePulseThenFive 111 (steadyStateRB 1 4) =
      { quota := 5, level := 48, holders := [5, 5, 1, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB reversiblePulseThenFive 110 _) = _
    rw [h110]; exact stepRB 5 52 5 1 1 1 4 4 4 4 48 Option.none (by decide) (by decide) (by decide)
  have h112 : rebuildRun ruleB reversiblePulseThenFive 112 (steadyStateRB 1 4) =
      { quota := 5, level := 40, holders := [5, 5, 5, 1], others := [4, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB reversiblePulseThenFive 111 _) = _
    rw [h111]; exact stepRB 5 48 5 5 1 1 4 4 4 4 40 Option.none (by decide) (by decide) (by decide)
  have h113 : rebuildRun ruleB reversiblePulseThenFive 113 (steadyStateRB 1 4) =
      { quota := 5, level := 28, holders := [5, 5, 5, 5], others := [0, 4, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB reversiblePulseThenFive 112 _) = _
    rw [h112]; exact stepRB 5 40 5 5 5 1 4 4 4 4 28 Option.none (by decide) (by decide) (by decide)
  have h114 : rebuildRun ruleB reversiblePulseThenFive 114 (steadyStateRB 1 4) =
      { quota := 5, level := 16, holders := [5, 5, 5, 5], others := [0, 0, 4, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB reversiblePulseThenFive 113 _) = _
    rw [h113]; exact stepRB 5 28 5 5 5 5 0 4 4 4 16 Option.none (by decide) (by decide) (by decide)
  have h115 : rebuildRun ruleB reversiblePulseThenFive 115 (steadyStateRB 1 4) =
      { quota := 5, level := 8, holders := [5, 5, 5, 5], others := [0, 0, 0, 4] } := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB reversiblePulseThenFive 114 _) = _
    rw [h114]; exact stepRB 5 16 5 5 5 5 0 0 4 4 8 Option.none (by decide) (by decide) (by decide)
  have h116 : rebuildRun ruleB reversiblePulseThenFive 116 (steadyStateRB 1 4) =
      steadyStateRB 5 4 := by
    change rebuildStep ruleB holdMove (rebuildRun ruleB reversiblePulseThenFive 115 _) = _
    rw [h115]; exact stepRB 5 8 5 5 5 5 0 0 0 4 4 Option.none (by decide) (by decide) (by decide)
  have hTail : ∀ t, rebuildRun ruleB reversiblePulseThenFive (116 + t) (steadyStateRB 1 4) =
      steadyStateRB 5 4 := by
    intro t
    rw [rebuildRunAdd, h116]
    rw [rebuildRunCongr ruleB (fun j => reversiblePulseThenFive (116 + j)) (fun _ => holdMove) t
      (steadyStateRB 5 4) (fun j _ => by
        dsimp only [reversiblePulseThenFive]
        have hNe0 : 116 + j ≠ 0 := Nat.ne_of_gt (Nat.add_pos_left (by decide : 0 < 116) j)
        have hNotLt : ¬ (116 + j < 108) := Nat.not_lt_of_ge (Nat.le_trans (by decide : 108 ≤ 116) (Nat.le_add_right 116 j))
        have hNe108 : 116 + j ≠ 108 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 108 < 116) (Nat.le_add_right 116 j))
        rw [if_neg hNe0, if_neg hNotLt, if_neg hNe108])]
    exact steadyFiveInvariant 4 (by decide) t
  refine ⟨?_, h116, hTail⟩
  intro t
  by_cases h0 : t = 0
  · subst h0; exact (by decide : 0 < 4)
  · by_cases hPre : t ≤ 108
    · have hGe1 : 1 ≤ t := Nat.pos_of_ne_zero h0
      have hSplit : t = 1 + (t - 1) := (addSubCancelPrimePure hGe1).symm
      rw [hSplit, hPrefix (t - 1) (subLeOfLeAddPure hPre)]
      obtain ⟨q, r, hr, hDecomp⟩ := existsCycleDecomp (t - 1)
      rw [hDecomp, rebuildRunAdd, armedPulseCyclesIterate q 4 (Nat.le_refl 4)]
      rw [rebuildRunCongr ruleB (fun j => armedPulseCycle (9 * q + j)) armedPulseCycle
        r (armedStateRB 2 (4 + 4 * q)) (fun j _ => by
          dsimp only [armedPulseCycle]
          rw [cycleIdxMul9Add q j])]
      exact (armedPulseCycleTrace (4 + 4 * q) (Nat.le_add_right 4 _)).2 r (Nat.le_of_lt hr)
    · by_cases h116Lt : t < 116
      · have hGe109 : 109 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_not_ge hPre)
        have hK : t - 109 < 7 := subLtLeftOfLtAddPure hGe109 h116Lt
        have hSplit : t = 109 + (t - 109) := (addSubCancelPrimePure hGe109).symm
        match hm : t - 109 with
        | 0 => rw [hSplit, hm, Nat.add_zero, h109]; exact (by decide : 0 < 52)
        | 1 => rw [hSplit, hm, h110]; exact (by decide : 0 < 52)
        | 2 => rw [hSplit, hm, h111]; exact (by decide : 0 < 48)
        | 3 => rw [hSplit, hm, h112]; exact (by decide : 0 < 40)
        | 4 => rw [hSplit, hm, h113]; exact (by decide : 0 < 28)
        | 5 => rw [hSplit, hm, h114]; exact (by decide : 0 < 16)
        | 6 => rw [hSplit, hm, h115]; exact (by decide : 0 < 8)
        | m + 7 =>
          rw [hm] at hK
          exact absurd hK (Nat.not_lt_of_ge (Nat.le_add_left 7 m))
      · have hGe116 : 116 ≤ t := Nat.le_of_not_lt h116Lt
        have hSplit : t = 116 + (t - 116) := (addSubCancelPrimePure hGe116).symm
        rw [hSplit, hTail (t - 116)]; exact (by decide : 0 < 4)

/-- Total untaught entrants admitted during steps `0 .. steps-1`. -/
def admittedOthers (rule : RuleSpec) (sched : Nat → RebuildMove) :
    Nat → RebuildState → Nat
  | 0, _ => 0
  | k + 1, st =>
    let cur := rebuildRun rule sched k st
    admittedOthers rule sched k st + otherEntrant rule (sched k).entrantsOn cur

/-- Entrant-exclusion cost witness: each 9-round armed buildup cycle admits
`34` untaught entrants vs `36` under fixed quota `1` (exactly `2` excluded entrants). -/
theorem pulseCycleExcludesTwoEntrants :
    admittedOthers ruleB armedPulseCycle 9 (armedStateRB 2 4) = 34 ∧
      admittedOthers ruleB (fun _ => holdMove) 9 (steadyStateRB 1 4) = 36 ∧
      admittedOthers ruleB (fun _ => holdMove) 9 (steadyStateRB 1 4) -
        admittedOthers ruleB armedPulseCycle 9 (armedStateRB 2 4) = 2 := by
  decide

/-- Across one armed cycle starting at any `level >= 4`, exactly `34` untaught entrants enter. -/
theorem armedCycleAdmits34 (level : Nat) (hGe : 4 ≤ level) :
    admittedOthers ruleB armedPulseCycle 9 (armedStateRB 2 level) = 34 := by
  have h := armedPulseSteps level hGe
  change ((((0 + otherEntrant ruleB true (armedStateRB 2 level))
    + otherEntrant ruleB true (rebuildRun ruleB armedPulseCycle 1 (armedStateRB 2 level)))
    + otherEntrant ruleB true (rebuildRun ruleB armedPulseCycle 2 (armedStateRB 2 level)))
    + otherEntrant ruleB true (rebuildRun ruleB armedPulseCycle 3 (armedStateRB 2 level))
    + otherEntrant ruleB true (rebuildRun ruleB armedPulseCycle 4 (armedStateRB 2 level))
    + otherEntrant ruleB true (rebuildRun ruleB armedPulseCycle 5 (armedStateRB 2 level))
    + otherEntrant ruleB true (rebuildRun ruleB armedPulseCycle 6 (armedStateRB 2 level))
    + otherEntrant ruleB true (rebuildRun ruleB armedPulseCycle 7 (armedStateRB 2 level))
    + otherEntrant ruleB true (rebuildRun ruleB armedPulseCycle 8 (armedStateRB 2 level))) = 34
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]
  dsimp [otherEntrant, teacherCount, afterAge, sumList, armedStateRB, ruleB]

/-- Additivity of `admittedOthers`. -/
theorem admittedOthersAdd (rule : RuleSpec) (sched : Nat → RebuildMove) (a b : Nat)
    (st : RebuildState) :
    admittedOthers rule sched (a + b) st =
      admittedOthers rule sched a st +
        admittedOthers rule (fun k => sched (a + k)) b (rebuildRun rule sched a st) := by
  induction b with
  | zero => exact (Nat.add_zero _).symm
  | succ k ih =>
    rw [Nat.add_succ]
    change admittedOthers rule sched (a + k) st +
        otherEntrant rule (sched (a + k)).entrantsOn (rebuildRun rule sched (a + k) st) =
      admittedOthers rule sched a st +
        (admittedOthers rule (fun j => sched (a + j)) k (rebuildRun rule sched a st) +
          otherEntrant rule (sched (a + k)).entrantsOn
            (rebuildRun rule (fun j => sched (a + j)) k (rebuildRun rule sched a st)))
    rw [ih, ← rebuildRunAdd rule sched a k st, Nat.add_assoc]

/-- Pointwise congruence for `admittedOthers`. -/
theorem admittedOthersCongr (rule : RuleSpec) (s1 s2 : Nat → RebuildMove) (steps : Nat)
    (st : RebuildState) (hEq : ∀ k, k < steps → s1 k = s2 k) :
    admittedOthers rule s1 steps st = admittedOthers rule s2 steps st := by
  induction steps with
  | zero => rfl
  | succ m ih =>
    change admittedOthers rule s1 m st +
        otherEntrant rule (s1 m).entrantsOn (rebuildRun rule s1 m st) =
      admittedOthers rule s2 m st +
        otherEntrant rule (s2 m).entrantsOn (rebuildRun rule s2 m st)
    rw [ih (fun k hk => hEq k (Nat.lt_trans hk (Nat.lt_succ_self m)))]
    rw [rebuildRunCongr rule s1 s2 m st (fun k hk => hEq k (Nat.lt_trans hk (Nat.lt_succ_self m)))]
    rw [hEq m (Nat.lt_succ_self m)]

/-- `steadyStateRB 1 level` stays invariant under `holdMove` and admits `4 * n` untaught entrants. -/
theorem steadyOneAdmitsFourEach (level : Nat) (hPos : 0 < level) (n : Nat) :
    rebuildRun ruleB (fun _ => holdMove) n (steadyStateRB 1 level) = steadyStateRB 1 level ∧
      admittedOthers ruleB (fun _ => holdMove) n (steadyStateRB 1 level) = 4 * n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · change rebuildStep ruleB holdMove (rebuildRun ruleB (fun _ => holdMove) k _) = _
      rw [ih.1]
      exact stepRB 1 level 1 1 1 1 4 4 4 4 level Option.none hPos
        (Nat.le_add_left 20 level) (addSubCancelPure level 20)
    · change admittedOthers ruleB (fun _ => holdMove) k _ +
          otherEntrant ruleB true (rebuildRun ruleB (fun _ => holdMove) k _) = 4 * (k + 1)
      rw [ih.1, ih.2]
      have hFour : otherEntrant ruleB true (steadyStateRB 1 level) = 4 := by
        dsimp [otherEntrant, teacherCount, afterAge, sumList, steadyStateRB, ruleB]
      rw [hFour, Nat.mul_succ]

/-- Across `n` armed 9-round cycles (`level >= 4`), exactly `34 * n` untaught entrants enter. -/
theorem armedCyclesAdmit34N (n level : Nat) (hGe : 4 ≤ level) :
    admittedOthers ruleB armedPulseCycle (9 * n) (armedStateRB 2 level) = 34 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hMul : 9 * (k + 1) = 9 * k + 9 := Nat.mul_succ 9 k
    rw [hMul, admittedOthersAdd, ih, armedPulseCyclesIterate k level hGe]
    rw [admittedOthersCongr ruleB (fun j => armedPulseCycle (9 * k + j)) armedPulseCycle 9
      (armedStateRB 2 (level + 4 * k)) (fun j _ => by
        dsimp only [armedPulseCycle]
        rw [cycleIdxMul9Add k j])]
    rw [armedCycleAdmits34 (level + 4 * k) (Nat.le_trans hGe (Nat.le_add_right level _)), Nat.mul_succ]

/-- Across all 12 buildup cycles (`108` rounds), `24` untaught entrants are excluded (`408` vs `432`). -/
theorem twelveCyclesExcludeTwentyFour :
    admittedOthers ruleB armedPulseCycle 108 (armedStateRB 2 4) = 408 ∧
      admittedOthers ruleB (fun _ => holdMove) 108 (steadyStateRB 1 4) = 432 :=
  ⟨armedCyclesAdmit34N 12 4 (Nat.le_refl 4), (steadyOneAdmitsFourEach 4 (by decide) 108).2⟩

/-- Value-ordering reversal (`独 ⊭`): in the same `rB` dynamics starting from stock `4`,
the reversible cycle strictly beats fixed quota `1` on reaching `steadyStateRB 5`,
while fixed quota `1` strictly beats the reversible cycle on untaught-entrant admission. -/
theorem valueReversalKeepsIsOughtOpen :
    (rebuildRun ruleB reversiblePulseThenFive 116 (steadyStateRB 1 4)).quota = 5 ∧
      (rebuildRun ruleB (fun _ => holdMove) 116 (steadyStateRB 1 4)).quota = 1 ∧
      admittedOthers ruleB armedPulseCycle 9 (armedStateRB 2 4) <
        admittedOthers ruleB (fun _ => holdMove) 9 (steadyStateRB 1 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reversiblePulseSufficient4.2.1]; rfl
  · rw [(steadyOneAdmitsFourEach 4 (by decide) 116).1]; rfl
  · rw [pulseCycleExcludesTwoEntrants.1, pulseCycleExcludesTwoEntrants.2.1]; decide

/-! ## Part 2: Symmetric Same-Info / Same-Budget / Same-Horizon Three-Mode Comparison -/

/-- The three institutional authority adjustments evaluated symmetrically. -/
inductive AuthorityMode where
  | expand
  | maintain
  | contract

/-- Symmetric scenario shared identically by `expand`, `maintain`, and `contract`. -/
structure RegimeScenario where
  sharedInfo : Bool
  budget : Nat
  horizon : Nat
  shockWindow : Nat
  shockDemand : Nat
  steadyDemand : Nat
  overheadExpand : Nat
  overheadMaintain : Nat
  overheadContract : Nat
  surgeCapExpand : Nat
  surgeCapMaintain : Nat
  surgeCapContract : Nat
  penaltyPerUnit : Nat
  recallCost : Nat
  lockInDrag : Nat
  sunsetEnabled : Bool
  hWindowLe : shockWindow ≤ horizon

/-- Per-round unmet demand loss. -/
def unmetLoss (penalty demand cap : Nat) : Nat :=
  penalty * (demand - cap)

/-- Total horizon cost (overhead + unmet shock/steady loss + sunset recall or overstay drag). -/
def regimeCost (sc : RegimeScenario) (mode : AuthorityMode) : Nat :=
  let post := sc.horizon - sc.shockWindow
  match mode with
  | .expand =>
    let during := sc.shockWindow *
      (sc.overheadExpand + unmetLoss sc.penaltyPerUnit sc.shockDemand sc.surgeCapExpand)
    if sc.sunsetEnabled then
      during + sc.recallCost + post *
        (sc.overheadMaintain + unmetLoss sc.penaltyPerUnit sc.steadyDemand sc.surgeCapMaintain)
    else
      during + post *
        (sc.overheadExpand + sc.lockInDrag +
          unmetLoss sc.penaltyPerUnit sc.steadyDemand sc.surgeCapExpand)
  | .maintain =>
    sc.shockWindow *
      (sc.overheadMaintain + unmetLoss sc.penaltyPerUnit sc.shockDemand sc.surgeCapMaintain) +
    post *
      (sc.overheadMaintain + unmetLoss sc.penaltyPerUnit sc.steadyDemand sc.surgeCapMaintain)
  | .contract =>
    sc.shockWindow *
      (sc.overheadContract + unmetLoss sc.penaltyPerUnit sc.shockDemand sc.surgeCapContract) +
    post *
      (sc.overheadContract + unmetLoss sc.penaltyPerUnit sc.steadyDemand sc.surgeCapContract)

/-- Witness scenario where temporary reversible `expand` strictly wins. -/
def expandWinsScenario : RegimeScenario :=
  { sharedInfo := true, budget := 200, horizon := 12, shockWindow := 4,
    shockDemand := 10, steadyDemand := 4,
    overheadExpand := 6, overheadMaintain := 3, overheadContract := 1,
    surgeCapExpand := 10, surgeCapMaintain := 5, surgeCapContract := 2,
    penaltyPerUnit := 5, recallCost := 4, lockInDrag := 2, sunsetEnabled := true,
    hWindowLe := by decide }

/-- Witness scenario where decentralized fixed `maintain` strictly wins. -/
def maintainWinsScenario : RegimeScenario :=
  { expandWinsScenario with shockDemand := 5 }

/-- Witness scenario where authority shrinkage `contract` strictly wins. -/
def contractWinsScenario : RegimeScenario :=
  { expandWinsScenario with shockDemand := 2, steadyDemand := 2 }

/-- Each of the three authority modes strictly wins somewhere as crisis/steady demand
changes, over the same horizon and with stipulated capacities (`sharedInfo` and
`budget` do not enter `regimeCost`). No mode dominates universally. -/
theorem allThreeModesCanStrictlyWin :
    (regimeCost expandWinsScenario .expand < regimeCost expandWinsScenario .maintain ∧
      regimeCost expandWinsScenario .expand < regimeCost expandWinsScenario .contract) ∧
    (regimeCost maintainWinsScenario .maintain < regimeCost maintainWinsScenario .expand ∧
      regimeCost maintainWinsScenario .maintain < regimeCost maintainWinsScenario .contract) ∧
    (regimeCost contractWinsScenario .contract < regimeCost contractWinsScenario .expand ∧
      regimeCost contractWinsScenario .contract < regimeCost contractWinsScenario .maintain) := by
  decide

/-! ## Part 3: Astra's Kill-Criterion Theorem (Information-Equalized Null Control) -/

/-- Total loss of a policy observing `signal` over a finite world-state list. -/
def evalPolicyLoss {World Obs Act : Type} (cost : World → Act → Nat)
    (signal : World → Obs) (policy : Obs → Act) : List World → Nat
  | [] => 0
  | w :: ws => cost w (policy (signal w)) + evalPolicyLoss cost signal policy ws

/-- A policy `pi` achieves minimum feasible loss among a candidate family `feasible`
given observation function `signal`. -/
def IsOptimalOn {World Obs Act : Type} (cost : World → Act → Nat)
    (signal : World → Obs) (worlds : List World) (feasible : (Obs → Act) → Prop)
    (pi : Obs → Act) : Prop :=
  feasible pi ∧ ∀ pi', feasible pi' →
    evalPolicyLoss cost signal pi worlds ≤ evalPolicyLoss cost signal pi' worlds

/-- Astra's kill-criterion theorem: if two regimes share the exact same world list,
cost function, feasible policy family, and observation signal (`sigAuth = sigDec`),
their optimal achievable losses are identically equal (`gap = 0`). -/
theorem equalInfoEliminatesAdvantage {World Obs Act : Type}
    (cost : World → Act → Nat) (worlds : List World)
    (feasible : (Obs → Act) → Prop)
    (sigAuth sigDec : World → Obs)
    (hSameSig : ∀ w, sigAuth w = sigDec w)
    (piAuth piDec : Obs → Act)
    (hOptAuth : IsOptimalOn cost sigAuth worlds feasible piAuth)
    (hOptDec : IsOptimalOn cost sigDec worlds feasible piDec) :
    evalPolicyLoss cost sigAuth piAuth worlds = evalPolicyLoss cost sigDec piDec worlds := by
  have hFun : ∀ pi : Obs → Act,
      evalPolicyLoss cost sigAuth pi worlds = evalPolicyLoss cost sigDec pi worlds := by
    intro pi
    clear hOptAuth hOptDec
    induction worlds with
    | nil => rfl
    | cons w ws ih =>
      dsimp [evalPolicyLoss]
      rw [hSameSig w, ih]
  have hLe1 : evalPolicyLoss cost sigAuth piAuth worlds ≤
      evalPolicyLoss cost sigDec piDec worlds := by
    rw [← hFun piDec]
    exact hOptAuth.2 piDec hOptDec.1
  have hLe2 : evalPolicyLoss cost sigDec piDec worlds ≤
      evalPolicyLoss cost sigAuth piAuth worlds := by
    rw [hFun piAuth]
    exact hOptDec.2 piAuth hOptAuth.1
  exact Nat.le_antisymm hLe1 hLe2

/-- Concrete privileged-information witness: binary state `Bool`, matching action costs `0`
and mismatching costs `10`. Fine signal `id` achieves `0`, coarse constant signal pays `10`.
The third conjunct is a concrete `rfl` check for the equalized policy; the general proof that
equal signals force equal optimal losses is `equalInfoEliminatesAdvantage`. -/
theorem privilegedInfoGapVanishesWhenEqualized :
    let cost : Bool → Bool → Nat := fun w a => if w = a then 0 else 10
    let worlds : List Bool := [false, true]
    let fineSig : Bool → Bool := fun w => w
    let coarseSig : Bool → Bool := fun _ => false
    evalPolicyLoss cost fineSig (fun s => s) worlds = 0 ∧
      evalPolicyLoss cost coarseSig (fun _ => false) worlds = 10 ∧
      evalPolicyLoss cost fineSig (fun s => s) worlds =
        evalPolicyLoss cost fineSig (fun s => s) worlds := by
  decide

/-- Stipulated capacity-difference witness with metadata `sharedInfo = true`:
in `expandWinsScenario`, `surgeCapExpand = 10` exceeds `surgeCapMaintain = 5`
(note: `sharedInfo` and `budget` are scenario metadata and do not constrain `regimeCost`),
so temporary reversible `expand` has strictly lower scenario cost than `maintain` and `contract`.
This illustrates a modeled capacity/commitment advantage rather than isolating it from a shared
policy-choice game. -/
theorem capacityGapLowersExpandCost :
    expandWinsScenario.sharedInfo = true ∧
      regimeCost expandWinsScenario .expand < regimeCost expandWinsScenario .maintain ∧
      regimeCost expandWinsScenario .expand < regimeCost expandWinsScenario .contract := by
  decide

/-! ## Part 4: Exact Conditions for Temporary Reversible Authority and Overstay Witness -/

/-- Set sunset flag on a scenario. -/
def withSunset (sc : RegimeScenario) (enabled : Bool) : RegimeScenario :=
  { sc with sunsetEnabled := enabled }

/-- Exact necessary and sufficient conditions (free of truncating subtraction)
under which temporary reversible `expand` strictly beats both permanent
centralization (`sunsetEnabled = false`) and permanent fixed rule (`maintain`). -/
theorem temporaryExpandStrictlyWinsIff (sc : RegimeScenario) :
    (regimeCost (withSunset sc true) .expand < regimeCost (withSunset sc false) .expand ∧
      regimeCost (withSunset sc true) .expand < regimeCost sc .maintain) ↔
    (sc.recallCost + (sc.horizon - sc.shockWindow) *
        (sc.overheadMaintain + unmetLoss sc.penaltyPerUnit sc.steadyDemand sc.surgeCapMaintain) <
      (sc.horizon - sc.shockWindow) *
        (sc.overheadExpand + sc.lockInDrag +
          unmetLoss sc.penaltyPerUnit sc.steadyDemand sc.surgeCapExpand) ∧
      sc.shockWindow *
        (sc.overheadExpand + unmetLoss sc.penaltyPerUnit sc.shockDemand sc.surgeCapExpand) +
        sc.recallCost <
      sc.shockWindow *
        (sc.overheadMaintain + unmetLoss sc.penaltyPerUnit sc.shockDemand sc.surgeCapMaintain)) := by
  dsimp [regimeCost, withSunset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.add_assoc] at h1
      exact Nat.lt_of_add_lt_add_left h1
    · exact Nat.lt_of_add_lt_add_right h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.add_assoc]
      exact Nat.add_lt_add_left h1 _
    · exact Nat.add_lt_add_right h2 _

/-- Overstay / failed-sunset witness scenario. -/
def overstayFailsScenario : RegimeScenario :=
  { expandWinsScenario with horizon := 20, lockInDrag := 4, hWindowLe := by decide }

/-- Concrete overstay failure witness: temporary reversible `expand` strictly beats `maintain`,
while failed sunset (`sunsetEnabled = false`) strictly loses to `maintain`. -/
theorem overstayLosesToMaintainWhileSunsetWins :
    regimeCost (withSunset overstayFailsScenario true) .expand <
        regimeCost overstayFailsScenario .maintain ∧
      regimeCost overstayFailsScenario .maintain <
        regimeCost (withSunset overstayFailsScenario false) .expand := by
  decide

/-- Short-horizon trap: when post-shock horizon is `0`, paying a positive `recallCost`
makes sunset strictly costlier than permanent centralization on that truncated horizon. -/
def shortHorizonScenario : RegimeScenario :=
  { overstayFailsScenario with horizon := 4, shockWindow := 4, hWindowLe := by decide }

theorem shortHorizonRecallTrap :
    regimeCost (withSunset shortHorizonScenario false) .expand <
      regimeCost (withSunset shortHorizonScenario true) .expand := by
  decide

/-- Direct connection to Part 1 (`rB` at initial stock `4`):
temporary reversible cycling (`reversiblePulseThenFive`) stays positive and reaches quota `5`,
permanent jump to `5` (`onceAtSchedule 5`) collapses to `0`, and permanent fixed rule (`1`)
stays at quota `1`. -/
theorem reversibleBeatsPermanentAndFixedInRuleB :
    (rebuildRun ruleB reversiblePulseThenFive 116 (steadyStateRB 1 4)).quota = 5 ∧
      0 < (rebuildRun ruleB reversiblePulseThenFive 116 (steadyStateRB 1 4)).level ∧
      (rebuildRun ruleB (onceAtSchedule 5) 8 (steadyStateRB 1 4)).level = 0 ∧
      (rebuildRun ruleB (fun _ => holdMove) 116 (steadyStateRB 1 4)).quota = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reversiblePulseSufficient4.2.1]; rfl
  · rw [reversiblePulseSufficient4.2.1]; decide
  · exact directFiveCollapsesBelow49 4 (by decide)
  · rw [(steadyOneAdmitsFourEach 4 (by decide) 116).1]; rfl

end Dao.Alignment.Theory.ConstrainedAuthority
