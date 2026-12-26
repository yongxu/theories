import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.FiniteResponse

set_option genInjectivity false
set_option autoImplicit false

/-!
# How often must an explanation of successive choices change?

**Main theorem.** `exactChanges`: When pointwise feasibility holds and interval feasibility is decidable, the minimum number of evaluation changes equals the maximum size of an incompatible interval packing.

Time runs from 0 through n. The admissible evaluations form a type V fixed
before interpreting the record. At each time, `fits t v` says that v would
explain that choice given the alternatives and information available then.
Every switch is permitted and costs one. There are no further restrictions
on which evaluations can follow each other.

Two certificates can be checked independently. An explanation counts actual
changes of evaluation. A packing counts intervals on which no one evaluation
works. They can share an observation, never a gap between observations.
With decidable interval feasibility and individually possible choices, the
smallest change count and largest packing size coincide. This is a retrospective
bound within a specified family. It does not identify the agent's motives.
-/

namespace Dao.Alignment.Theory.ChangingEnds

open Dao.Core.Kernel.Arithmetic (upto memUpto)
open Dao.Core.Kernel.FiniteResponse (findOrRefute)

universe u
variable {V : Type u} {fits : Nat → V → Prop} {b n k m : Nat} {v : V}

/-- The same evaluation fits every observation on the closed interval. -/
def Throughout (fits : Nat → V → Prop) (b n : Nat) (v : V) : Prop :=
  ∀ i, b ≤ i → i ≤ n → fits i v

def Fixed (fits : Nat → V → Prop) (b n : Nat) : Prop :=
  ∃ v, Throughout fits b n v

/-- An explanation through n with exactly k changes, ending at v. -/
inductive Explains (fits : Nat → V → Prop) : Nat → Nat → V → Prop where
  | start {v : V} : fits 0 v → Explains fits 0 0 v
  | keep {n k : Nat} {v : V} : Explains fits n k v → fits (n + 1) v →
      Explains fits (n + 1) k v
  | change {n k : Nat} {v w : V} : Explains fits n k v → fits (n + 1) w → v ≠ w →
      Explains fits (n + 1) (k + 1) w

/-- All earlier conflicts end by b. The last conflict occupies the gaps
between b and e, and may leave unused observations after e. -/
inductive Packing (fits : Nat → V → Prop) : Nat → Nat → Prop where
  | empty {n : Nat} : Packing fits n 0
  | add {b e n k : Nat} : Packing fits b k → b < e → e ≤ n → ¬ Fixed fits b e →
      Packing fits n (k + 1)

private theorem Packing.extend (p : Packing fits b k) (h : b ≤ n) : Packing fits n k := by
  cases p with
  | empty => exact .empty
  | add earlier sep stop bad => exact .add earlier sep (Nat.le_trans stop h) bad

private theorem appendFit (h : Throughout fits b n v) (now : fits (n + 1) v) :
    Throughout fits b (n + 1) v := by
  intro i lo hi
  cases Nat.eq_or_lt_of_le hi with
  | inl eq => exact eq.symm ▸ now
  | inr lt => exact h i lo (Nat.le_of_lt_succ lt)

theorem unchangedIff : Explains fits n 0 v ↔ Throughout fits 0 n v := by
  constructor
  · intro p
    generalize hk : 0 = k at p
    induction p with
    | start first =>
      intro i _ hi
      exact (Nat.eq_zero_of_le_zero hi).symm ▸ first
    | keep _ now ih => exact appendFit (ih hk) now
    | change => cases hk
  · intro all
    induction n with
    | zero => exact .start (all 0 (Nat.zero_le _) (Nat.le_refl _))
    | succ n ih =>
      exact .keep (ih fun i l h => all i l (Nat.le_succ_of_le h))
        (all _ (Nat.zero_le _) (Nat.le_refl _))

/-- The induction extends even over later observations consistent with v.
At a switch, a last conflict cannot start in this extension. Delete it
and use the bound on all conflicts ending before the switch. -/
private theorem boundAfter (p : Explains fits n k v) :
    ∀ {last m}, Packing fits last m →
      (∀ i, n < i → i ≤ last → fits i v) → m ≤ k := by
  induction p with
  | @start v first =>
    intro last m pack later
    cases pack with
    | empty => exact Nat.zero_le _
    | add _ _ stop bad =>
      apply False.elim
      apply bad
      refine ⟨v, fun i _ hi => ?_⟩
      cases i with
      | zero => exact first
      | succ i => exact later _ (Nat.zero_lt_succ _) (Nat.le_trans hi stop)
  | keep _ now ih =>
    intro last m pack later
    apply ih pack
    intro i lo hi
    cases Nat.eq_or_lt_of_le lo with
    | inl eq => exact eq ▸ now
    | inr lt => exact later i lt hi
  | @change n _ _ w _ now _ ih =>
    intro last m pack later
    cases pack with
    | empty => exact Nat.zero_le _
    | @add b _ _ _ earlier _ stop bad =>
      cases Nat.lt_or_ge b (n + 1) with
      | inl lt =>
        exact Nat.succ_le_succ (ih earlier fun _ lo hi =>
          False.elim (Nat.not_lt_of_ge (Nat.le_trans hi (Nat.le_of_lt_succ lt)) lo))
      | inr ge =>
        apply False.elim
        apply bad
        refine ⟨w, fun i lo hi => ?_⟩
        cases Nat.eq_or_lt_of_le (Nat.le_trans ge lo) with
        | inl eq => exact eq ▸ now
        | inr lt => exact later i lt (Nat.le_trans hi stop)

/-- This direction requires neither decidability nor a search procedure. -/
theorem packingBound (pack : Packing fits n m) (p : Explains fits n k v) : m ≤ k :=
  boundAfter p pack fun _ lo hi => False.elim (Nat.not_lt_of_ge hi lo)

/-- A complete list of admissible evaluations and decidable individual
fits suffice to check interval feasibility. No equality test on V is used. -/
def finiteTest (fits : Nat → V → Prop) [∀ i v, Decidable (fits i v)]
    (menu : List V) (complete : ∀ v, v ∈ menu) (b e : Nat) : Decidable (Fixed fits b e) :=
  letI : ∀ v, Decidable (Throughout fits b e v) := fun v =>
    match findOrRefute (fun i => b ≤ i ∧ i ≤ e ∧ ¬ fits i v) (upto (e + 1)) with
    | .inl ⟨i, _, lo, hi, reject⟩ => .isFalse fun all => reject (all i lo hi)
    | .inr miss => .isTrue fun i lo hi =>
      if h : fits i v then h
      else False.elim (miss.down i (memUpto (Nat.lt_succ_of_le hi)) ⟨lo, hi, h⟩)
  match findOrRefute (Throughout fits b e) menu with
  | .inl hit => .isTrue ⟨hit.val, hit.property.2⟩
  | .inr miss => .isFalse fun ⟨v, all⟩ => miss.down v (complete v) all

/-- Keep all possible final evaluations of the current block. A failed
extension forces a switch from *every* one of them, and supplies the next
conflict. Its last observation starts the next block. -/
private def greedy (n : Nat) (possible : ∀ i, i ≤ n → ∃ v, fits i v)
    (test : ∀ b e, b < e → e ≤ n → Decidable (Fixed fits b e)) :
    { p : Nat × Nat // let (b, k) := p
      b ≤ n ∧ Packing fits b k ∧ Fixed fits b n ∧
      ∀ v, Throughout fits b n v → Explains fits n k v } :=
  match n with
  | 0 => ⟨(0, 0), by
    obtain ⟨v, first⟩ := possible 0 (Nat.zero_le _)
    exact ⟨Nat.zero_le _, .empty, ⟨v, unchangedIff.mp (.start first)⟩,
      fun _ all => unchangedIff.mpr all⟩⟩
  | n + 1 =>
    let prev := greedy n (fun i h => possible i (Nat.le_succ_of_le h))
      (fun a e lt h => test a e lt (Nat.le_succ_of_le h))
    let b := prev.val.1
    let k := prev.val.2
    have le : b ≤ n := prev.property.1
    match test b (n + 1) (Nat.lt_succ_of_le le) (Nat.le_refl _) with
    | .isTrue ok => ⟨(b, k), by
      obtain ⟨_, pack, _, realize⟩ := prev.property
      refine ⟨Nat.le_succ_of_le le, pack, ok, fun w all => ?_⟩
      exact .keep (realize w fun i l h => all i l (Nat.le_succ_of_le h))
        (all _ (Nat.le_succ_of_le le) (Nat.le_refl _))⟩
    | .isFalse bad => ⟨(n + 1, k + 1), by
      obtain ⟨_, pack, ⟨v, old⟩, realize⟩ := prev.property
      obtain ⟨w, now⟩ := possible (n + 1) (Nat.le_refl _)
      refine ⟨Nat.le_refl _, .add pack (Nat.lt_succ_of_le le) (Nat.le_refl _) bad,
        ⟨w, fun i l h => (Nat.le_antisymm l h) ▸ now⟩, fun z all => ?_⟩
      have last := all _ (Nat.le_refl _) (Nat.le_refl _)
      exact .change (realize v old) last fun eq => bad ⟨v, appendFit old (eq.symm ▸ last)⟩⟩

/-- Compute the number and certify both directions. Only the interval
tests are needed at run time. -/
def minimumChanges (n : Nat) (possible : ∀ i, i ≤ n → ∃ v, fits i v)
    (test : ∀ b e, b < e → e ≤ n → Decidable (Fixed fits b e)) :
    { k : Nat // (∃ v, Explains fits n k v) ∧ Packing fits n k } :=
  let result := greedy n possible test
  ⟨result.val.2, by
    obtain ⟨le, pack, ⟨v, final⟩, realize⟩ := result.property
    exact ⟨⟨v, realize v final⟩, pack.extend le⟩⟩

/-- The least number of changes equals the most conflicts with disjoint
gaps. If even one observation is impossible, repair of the model is due
before this count has an interpretation. -/
theorem exactChanges (n : Nat) (possible : ∀ i, i ≤ n → ∃ v, fits i v)
    (test : ∀ b e, b < e → e ≤ n → Decidable (Fixed fits b e)) :
    ∃ k, (∃ v, Explains fits n k v) ∧ Packing fits n k ∧
      (∀ m v, Explains fits n m v → k ≤ m) ∧ (∀ m, Packing fits n m → m ≤ k) := by
  obtain ⟨k, ⟨v, p⟩, q⟩ := minimumChanges n possible test
  exact ⟨k, ⟨v, p⟩, q, fun _ _ => packingBound q, fun _ r => packingBound r p⟩

/-! ## Choices among known alternatives

An application owes evidence for implementation, the menu, its perception,
and a common identification of outcomes across observations. Even with these
in place, strict maximization is an assumption. A tie with a variable tie
breaker need not reveal a strict preference.
-/

structure Choice (X : Type u) where
  picked : X
  enacted : X
  feasible : X → Prop
  perceived : X → Prop

variable {X : Type u}

def Choice.valid (c : Choice X) : Prop :=
  c.picked = c.enacted ∧ c.feasible c.picked ∧ ∀ x, c.feasible x ↔ c.perceived x

/-- `preferred x y` compares the chosen outcome x to the alternative y. -/
def Choice.rationalized (c : Choice X) (preferred : X → X → Prop) : Prop :=
  c.valid ∧ ∀ x, c.perceived x → x ≠ c.picked → preferred c.picked x

def strict (record : Nat → Choice X) (i : Nat) (score : X → Nat) : Prop :=
  (record i).rationalized (fun x y => score y < score x)

/-- With arbitrary tie breaking, even a constant evaluation explains
any such record of correctly perceived and implemented choices. -/
theorem tiesAllowConstant (record : Nat → Choice X)
    (valid : ∀ i, i ≤ n → (record i).valid) :
    Explains (fun i (s : X → Nat) =>
      (record i).rationalized (fun x y => s y ≤ s x)) n 0 (fun _ => 0) := by
  apply unchangedIff.mpr
  intro i _ hi
  exact ⟨valid i hi, fun _ _ _ => Nat.le_refl _⟩

namespace Workshop

/-- A hypothetical workshop has time for one of two available jobs.
These job names are treated as the entire outcomes in the first model. -/
inductive Job where
  | ship | inspect | repair

open Job

private def pair (x y : Job) : Choice Job :=
  ⟨x, x, fun z => z = x ∨ z = y, fun z => z = x ∨ z = y⟩

/-- Five observations. The first job of each pair was carried out. -/
def record : Nat → Choice Job
  | 0 | 3 => pair ship inspect
  | 1 | 4 => pair inspect repair
  | _ => pair repair ship

private theorem pairFits {x y : Job} {s : Job → Nat} (h : s y < s x) :
    (pair x y).rationalized (fun a b => s b < s a) := by
  refine ⟨⟨rfl, .inl rfl, fun _ => Iff.rfl⟩, fun z hz ne => ?_⟩
  cases hz with
  | inl eq => exact False.elim (ne eq)
  | inr eq => exact eq.symm ▸ h

private theorem cycle {s : Job → Nat} (a : strict record 0 s)
    (b : strict record 1 s) (c : strict record 2 s) : False :=
  have ab : s inspect < s ship := a.2 inspect (.inr rfl) (fun h => by cases h)
  have bc : s repair < s inspect := b.2 repair (.inr rfl) (fun h => by cases h)
  have ca : s ship < s repair := c.2 ship (.inr rfl) (fun h => by cases h)
  Nat.lt_irrefl _ (Nat.lt_trans ca (Nat.lt_trans bc ab))

/-- The conflicts [0,2] and [2,4] share only observation 2. The proof
ranges over all natural scores on jobs, including ones with ties. -/
theorem twoConflicts : Packing (strict record) 4 2 := by
  have first : ¬ Fixed (strict record) 0 2 := by
    rintro ⟨s, h⟩
    exact cycle (h 0 (by decide) (by decide)) (h 1 (by decide) (by decide))
      (h 2 (by decide) (by decide))
  have second : ¬ Fixed (strict record) 2 4 := by
    rintro ⟨s, h⟩
    exact cycle (h 3 (by decide) (by decide)) (h 4 (by decide) (by decide))
      (h 2 (by decide) (by decide))
  exact .add (.add .empty (by decide) (Nat.le_refl _) first)
    (by decide) (Nat.le_refl _) second

/-- A single conditional rule. A defect report raises the priority of repair.
Its timing is a possible additional fact, not inferred from the job record. -/
def priority (defect : Bool) : Job → Nat
  | ship => 2
  | inspect => 1
  | repair => if defect then 3 else 0

def report : Nat → Bool
  | 2 | 3 => true
  | _ => false

private theorem shipFirst (d : Bool) : strict record 0 (priority d) :=
  pairFits (x := ship) (y := inspect) (s := priority d) (Nat.le_refl 2)

private theorem inspectFirst : strict record 1 (priority false) :=
  pairFits (x := inspect) (y := repair) (s := priority false) (by decide)

private theorem repairFirst : strict record 2 (priority true) :=
  pairFits (x := repair) (y := ship) (s := priority true) (by decide)

/-- Exactly two changes suffice among job scores. The very same five
choices admit zero changes among rules that also see the defect report. -/
theorem twoChangesOrOneRule :
    (∀ k s, Explains (strict record) 4 k s → 2 ≤ k) ∧
    Explains (strict record) 4 2 (priority false) ∧
    Explains (fun i (rule : Bool → Job → Nat) => strict record i (rule (report i)))
      4 0 priority := by
  have diff : priority false ≠ priority true :=
    fun h => Nat.noConfusion (show 0 = 3 from congrFun h repair)
  refine ⟨fun _ _ => packingBound twoConflicts, ?_, ?_⟩
  · exact .change (.keep (.change (.keep (.start (shipFirst false)) inspectFirst)
      repairFirst diff) (shipFirst true)) inspectFirst (Ne.symm diff)
  · exact .keep (.keep (.keep (.keep (.start (shipFirst false)) inspectFirst)
      repairFirst) (shipFirst true)) inspectFirst

/-- Hypothetical sixth observation. Verify that no defect was reported
and that repair again beat shipping on the same menu as at index 2.
At indices 0, 1 and 5 the report is now the same. This excludes all
fixed strict scores using only that report. Other context may be missing. -/
theorem sixthExcludesReportRule (jobs : Nat → Choice Job) (seen : Nat → Bool)
    (firstFive : ∀ i, i < 5 → jobs i = record i ∧ seen i = report i)
    (again : jobs 5 = record 2) (quiet : seen 5 = false) :
    ¬ Fixed (fun i (rule : Bool → Job → Nat) => strict jobs i (rule (seen i))) 0 5 := by
  rintro ⟨rule, all⟩
  have row (i j : Nat) (hi : i ≤ 5) (same : jobs i = record j)
      (noReport : seen i = false) : strict record j (rule false) := by
    unfold strict
    rw [← same, ← noReport]
    exact all i (Nat.zero_le _) hi
  obtain ⟨a, ha⟩ := firstFive 0 (by decide)
  obtain ⟨b, hb⟩ := firstFive 1 (by decide)
  exact cycle (row 0 0 (by decide) a ha) (row 1 1 (by decide) b hb)
    (row 5 2 (by decide) again quiet)

end Workshop
end Dao.Alignment.Theory.ChangingEnds
