import Becoming.Learning
import Becoming.FreeMass
import Becoming.FreeEnergyCounting
import Becoming.CoreHelpers

/-!
# Online mistakes of a Boolean majority

AI-written (row PL, 29 November 2026).

Each listed rule starts with one vote. After a label, multiply its weight by `a` for a
hit and `b` for a miss. Predict before seeing the label, breaking ties toward `true`.

* At multipliers `(1, 0)`, each side counts the rules on that side after
  `Narrowing.learn` (`survivor_votes`). Specializing `weighted_total_bound` gives
  Littlestone's halving bound (1988, `halving`). Every mistake leaves at most half the candidates. A listed rule fitting
  the record survives by `Narrowing.actual_retained`, so the vote makes at most
  `log₂ |H|` mistakes (`realizable_halving`). Told beside this is first-in-order
  elimination. Its mistake bound is linear in the place `j` of a candidate that
  accords (`Learning.index_le_of_accords`).
* On independent draws from one natural weighting, `survivors_first_moment` counts
  the surviving rules exactly. Sum the survivor count used by `halving` over records,
  interchange the two finite sums, and apply `SurvivingDraws.mass_all` to each rule.
  For the bad sublist, a record with any survivor has count ≥ 1. Applying that bound
  to the first moment gives `SurvivingDraws.bad_survives_le`. For a singleton the
  count is the event indicator itself (`SurvivingDraws.single_survives`).
* For natural multipliers `b ≤ a`, the total weight grows by at most a factor of `a` on
  a hit. On a miss, twice the new weight is at most `a + b` times the old weight.
  `weighted_total_bound` composes these inequalities and `weighted_expert_bound` compares
  the vote with every listed rule (Littlestone–Warmuth, 1994, with β = b/a for a > 0).
  The proof uses `FreeEnergyCounting.rearrange` and
  `Typicality.weight_pow`. Giving a missed singleton twice its previous weight violates
  the comparison (`reversed_multipliers`).
* A cube lists one rule for each word in `Typicality.courses k`. Opposing the vote on
  each fresh coordinate produces a realizable record with exactly `k` mistakes
  (`cube_tight`). Told beside `Learning.diagonal`, `opposed_coordinates` rebuilds
  its label-opposing construction on an explicit sequence of fresh questions.
  Every labeling of the first `k` coordinates occurs in the cube (`cube_shatters`).
  At `k = 2m`, `cube_shattering_wall` pairs the online witness with the batch bound
  from `FreeMass.shattering_wall`. For `m > 0`, after `m` independent uniform draws,
  any learner with independent private coins of positive total weight has a target
  in the same cube with mean risk at least 1/4 and risk at least 1/8 with probability
  at least 1/7.
* `Learning.diagonal_misses` gives a mistake at every step. The better constant makes
  at most `T/2` mistakes, and regret against it is at least `T/2` (`two_constant_wall`).
  This wall is proved for deterministic hard-label predictors. On the same diagonal,
  `ProbabilisticLearning.Hedge.diagonal_escape` bounds Hedge's mixed regret against
  each constant expert by `√(T·log 2/2)` at the tuned learning rate.
  `ProbabilisticLearning.Hedge.expected_regret_le` bounds expected regret when the
  round's losses are fixed before the learner's private draw.
* The halving vote over the two constants starts its own diagonal with `false, true`.
  At that point both rules have been eliminated and the realizable inequality fails
  (`exhausted_after_two`). On the same course the vote misses at every horizon and
  the class is empty exactly from round two onward (`halving_diagonal_wall`).
  `Learning.prefixOf` lists the latest label first. `unitRecord` restores arrival order,
  `voteMarks_snoc` and `learn_snoc` append the next observation, and `prefix_voteMisses`
  identifies the mistake counts in both orders.
* Told beside `constants_partition`, `CausalConeDownstream.mistakes_sum_eq_time` counts
  the same partition of the rounds between the two constants. Its dual wall,
  `CausalConeDownstream.buffered_flip_universal_impossibility`, uses the worse side
  to show that one of two indistinguishable worlds exhausts its buffer by time `2h + 1`.
-/

namespace Becoming
namespace VotedElimination

open Narrowing (Rule Observation)
open Typicality (ones zeros weight)
open SurvivingDraws (draws drawWeight record)

variable {Q : Type}

/-- One Boolean for each round, true when this rule predicted its label. -/
def marks (h : Rule Q) (e : List (Observation Q)) : List Bool :=
  e.map fun o => h o.1 == o.2

def ruleWeight (a b : Nat) (e : List (Observation Q)) (h : Rule Q) : Nat :=
  weight a b (marks h e)

/-- The weighted number of rules predicting the indicated label. -/
def ballots (H : List (Rule Q)) (w : Rule Q → Nat) (q : Q) (v : Bool) : Nat :=
  total H fun h => bif h q == v then w h else 0

def vote (H : List (Rule Q)) (w : Rule Q → Nat) (q : Q) : Bool :=
  Nat.ble (ballots H w q false) (ballots H w q true)

/-- Both lists are in arrival order. Each forecast sees only the preceding labels. -/
def voteMarks (H : List (Rule Q)) (a b : Nat) (past : List (Observation Q)) :
    List (Observation Q) → List Bool
  | [] => []
  | o :: es => (vote H (ruleWeight a b past) o.1 == o.2) ::
      voteMarks H a b (past ++ [o]) es

def voteMisses (H : List (Rule Q)) (e : List (Observation Q)) : Nat :=
  zeros (voteMarks H 1 0 [] e)

-- Move beside Typicality.weight when that module is next opened.
theorem weight_cons (a b : Nat) (x : Bool) (xs : List Bool) :
    weight a b (x :: xs) = (bif x then a else b) * weight a b xs := by
  cases x <;> rfl

theorem ruleWeight_snoc (a b : Nat) (o : Observation Q) (h : Rule Q) :
    ∀ past, ruleWeight a b (past ++ [o]) h =
      (bif h o.1 == o.2 then a else b) * ruleWeight a b past h
  | [] => weight_cons a b _ []
  | p :: ps => by
    change weight a b ((h p.1 == p.2) :: marks h (ps ++ [o])) =
      _ * weight a b ((h p.1 == p.2) :: marks h ps)
    rw [weight_cons, weight_cons, ← mul_turn]
    exact congrArg (_ * ·) (ruleWeight_snoc a b o h ps)

theorem split_weight (H : List (Rule Q)) (w : Rule Q → Nat) (q : Q) (v : Bool) (a b : Nat) :
    total H (fun h => (bif h q == v then a else b) * w h) =
      a * ballots H w q v + b * ballots H w q (!v) := by
  unfold ballots
  rw [← total_mul, ← total_mul, ← total_add]
  apply total_congr
  intro h
  cases v <;> cases h q <;> first | rfl | exact (Nat.zero_add _).symm

theorem ballots_sum (H : List (Rule Q)) (w : Rule Q → Nat) (q : Q) (v : Bool) :
    ballots H w q v + ballots H w q (!v) = total H w := by
  rw [← Nat.one_mul (ballots H w q v), ← Nat.one_mul (ballots H w q (!v)), ← split_weight]
  exact total_congr (fun h => by cases h q == v <;> exact Nat.one_mul _) H

theorem minority_of_miss (H : List (Rule Q)) (w : Rule Q → Nat) (q : Q) (v : Bool)
    (miss : (vote H w q == v) = false) : ballots H w q v ≤ ballots H w q (!v) := by
  cases hv : vote H w q <;> cases v
  · rw [hv] at miss; contradiction
  · exact Nat.le_of_lt ((CoreHelpers.natBle_false_iff _ _).mp hv)
  · exact (CoreHelpers.natBle_true_iff _ _).mp hv
  · rw [hv] at miss; contradiction

theorem twice_updated_le {a b r s : Nat} (ba : b ≤ a) (rs : r ≤ s) :
    2 * (a * r + b * s) ≤ (a + b) * (r + s) := by
  calc
    _ = (a * r + b * s) + (b * s + a * r) := by
      rw [Naturals.two_mul, Nat.add_comm (b * s) (a * r)]
    _ ≤ (a * r + b * s) + (b * r + a * s) :=
      Nat.add_le_add_left (FreeEnergyCounting.rearrange ba rs) _
    _ = (a * r + b * r) + (b * s + a * s) := Nat.add_add_add_comm _ _ _ _
    _ = _ := by rw [Nat.add_comm (b * s), ← add_mul_split, ← add_mul_split, Nat.mul_add]

theorem round_bound (H : List (Rule Q)) {a b : Nat} (ba : b ≤ a)
    (past : List (Observation Q)) (o : Observation Q) :
    let hit := vote H (ruleWeight a b past) o.1 == o.2
    (bif hit then 1 else 2) * total H (ruleWeight a b (past ++ [o])) ≤
      (bif hit then a else a + b) * total H (ruleWeight a b past) := by
  dsimp only
  let w := ruleWeight a b past
  rw [total_congr (ruleWeight_snoc a b o · past), split_weight,
      ← ballots_sum H w o.1 o.2]
  cases hit : vote H w o.1 == o.2 with
  | false => exact twice_updated_le ba (minority_of_miss H w o.1 o.2 hit)
  | true =>
    change 1 * (_ + _) ≤ a * (_ + _)
    rw [Nat.one_mul, Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ba) _

/-- Total weight after the remaining rounds, allowing any initial record. -/
theorem weighted_total_bound (H : List (Rule Q)) {a b : Nat} (ba : b ≤ a)
    (past e : List (Observation Q)) :
    let v := voteMarks H a b past e
    2 ^ zeros v * total H (ruleWeight a b (past ++ e)) ≤
      total H (ruleWeight a b past) * weight a (a + b) v := by
  induction e generalizing past with
  | nil =>
    change 1 * total H (ruleWeight a b (past ++ [])) ≤ total H (ruleWeight a b past) * 1
    rw [ListTests.append_nil, Nat.one_mul, Nat.mul_one]
    exact Nat.le_refl _
  | cons o es ih =>
    let hit := vote H (ruleWeight a b past) o.1 == o.2
    let tail := voteMarks H a b (past ++ [o]) es
    let k := bif hit then 1 else 2
    let m := bif hit then a else a + b
    have power : 2 ^ zeros (hit :: tail) = k * 2 ^ zeros tail := by
      dsimp only [k]
      cases hit
      · exact Nat.mul_comm _ 2
      · exact (Nat.one_mul _).symm
    have later := ih (past ++ [o])
    have now := round_bound H ba past o
    change 2 ^ zeros (hit :: tail) * _ ≤ _ * weight a (a + b) (hit :: tail)
    rw [ListTests.append_assoc past [o] es] at later
    rw [power, mul_assoc_nat]
    exact Nat.le_trans (Nat.mul_le_mul_left k later) <|
      calc k * (_ * weight a (a + b) tail)
          = (k * total H (ruleWeight a b (past ++ [o]))) * weight a (a + b) tail :=
            (mul_assoc_nat _ _ _).symm
        _ ≤ (m * total H (ruleWeight a b past)) * weight a (a + b) tail :=
            Nat.mul_le_mul_right _ now
        _ = _ := (mul_assoc_nat _ _ _).trans ((mul_turn _ _ _).trans
            (congrArg (_ * ·) (weight_cons a (a + b) hit tail).symm))

theorem weighted_expert_bound (H : List (Rule Q)) {a b : Nat} (ba : b ≤ a)
    (e : List (Observation Q)) {h : Rule Q} (listed : h ∈ H) :
    let v := voteMarks H a b [] e
    2 ^ zeros v * (a ^ ones (marks h e) * b ^ zeros (marks h e)) ≤
      H.length * (a ^ ones v * (a + b) ^ zeros v) := by
  dsimp only
  have bound := weighted_total_bound H ba [] e
  change _ ≤ total H (fun _ => 1) * weight a (a + b) (voteMarks H a b [] e) at bound
  rw [total_ones, Typicality.weight_pow] at bound
  rw [← Typicality.weight_pow]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (le_total_of_mem (q := ruleWeight a b e) listed)) bound

/-- Doubling a wrong singleton makes the two sides of the expert bound four and three. -/
theorem reversed_multipliers :
    let h : Rule Unit := fun _ => false
    let e : List (Observation Unit) := [((), true)]
    let v := voteMarks [h] 1 2 [] e
    [h].length * (1 ^ ones v * (1 + 2) ^ zeros v) <
      2 ^ zeros v * (1 ^ ones (marks h e) * 2 ^ zeros (marks h e)) := Nat.lt_succ_self 3

/-- With multipliers one and zero, a weighted sum is the sum over the learned list. -/
theorem survivor_total (f : Rule Q → Nat) (e : List (Observation Q)) (H : List (Rule Q)) :
    total H (fun h => ruleWeight 1 0 e h * f h) = total (Narrowing.learn H e) f := by
  induction e generalizing H with
  | nil => exact total_congr (fun h => Nat.one_mul (f h)) H
  | cons o es ih =>
    change _ = total (Narrowing.learn (Narrowing.revise H o) es) f
    rw [← ih (Narrowing.revise H o)]
    induction H with
    | nil => rfl
    | cons h hs tail =>
      let p := fun g : Rule Q => g o.1 == o.2
      change _ + total hs _ = total ((h :: hs).filter p) _
      cases agrees : p h with
      | true =>
        rw [Narrowing.filter_cons_true hs agrees]
        apply Naturals.add_congr _ tail
        change weight 1 0 (p h :: marks h es) * f h = _
        rw [agrees]
        exact congrArg (· * f h) (Nat.one_mul _)
      | false =>
        rw [Narrowing.filter_cons_false hs agrees]
        change weight 1 0 (p h :: marks h es) * f h + _ = _
        rw [agrees]
        change 0 * ruleWeight 1 0 es h * f h + _ = _
        rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
        exact tail

theorem survivor_count (H : List (Rule Q)) (e : List (Observation Q)) :
    total H (ruleWeight 1 0 e) = (Narrowing.learn H e).length :=
  (total_congr (fun h => (Nat.mul_one (ruleWeight 1 0 e h)).symm) H).trans
    ((survivor_total (fun _ => 1) e H).trans (total_ones _))

/-- Count survivors over independent records, with each listed rule counted once per occurrence. -/
theorem survivors_first_moment (B : List (Rule Q)) (f : Rule Q) (w : Q → Nat)
    (xs : List Q) (m : Nat) :
    total (draws xs m) (fun c => drawWeight w c * (Narrowing.learn B (record f c)).length) =
      total B (fun h => mass xs w (fun x => h x == f x) ^ m) := by
  let fits := fun (h : Rule Q) (c : List (Q × Unit)) => c.all (fun p => h p.1 == f p.1)
  have indicator (h : Rule Q) (c : List (Q × Unit)) :
      ruleWeight 1 0 (record f c) h = (fits h c).toNat := by
    induction c with
    | nil => rfl
    | cons p c ih =>
      change weight 1 0 ((h p.1 == f p.1) :: marks h (record f c)) =
        ((h p.1 == f p.1) && fits h c).toNat
      cases h p.1 == f p.1 with
      | false => exact Nat.zero_mul _
      | true => exact (Nat.one_mul _).trans ih
  calc
    _ = total (draws xs m) (fun c => total B (fun h => drawWeight w c * (fits h c).toNat)) := by
      apply total_congr _ _
      intro c
      rw [← survivor_count, ← total_mul]
      exact total_congr (fun h => congrArg (drawWeight w c * ·) (indicator h c)) B
    _ = total B (fun h => total (draws xs m) (fun c => drawWeight w c * (fits h c).toNat)) :=
      total_swap _ B (draws xs m)
    _ = _ := total_congr (fun h => (SurvivingDraws.sum_indicator _ _ (fits h)).trans
      (SurvivingDraws.mass_all w xs (fun x => h x == f x) m)) B

theorem survivor_votes (H : List (Rule Q)) (e : List (Observation Q)) (q : Q) (v : Bool) :
    ballots H (ruleWeight 1 0 e) q v = (Narrowing.revise (Narrowing.learn H e) (q, v)).length := by
  let f := fun h : Rule Q => bif h q == v then 1 else 0
  have indicator (h : Rule Q) :
      (bif h q == v then ruleWeight 1 0 e h else 0) = ruleWeight 1 0 e h * f h := by
    unfold f
    cases h q == v <;> first | rfl | exact (Nat.mul_one _).symm
  calc _ = total (Narrowing.learn H e) f :=
         (total_congr indicator H).trans (survivor_total f e H)
       _ = _ := by
         rw [← total_ones]
         refine Eq.trans ?_ (survivor_total (fun _ => 1) [(q, v)] (Narrowing.learn H e))
         apply total_congr
         intro h
         change (bif h q == v then 1 else 0) = weight 1 0 ((h q == v) :: []) * 1
         cases h q == v <;> rfl

theorem halving (H : List (Rule Q)) (e : List (Observation Q)) :
    2 ^ voteMisses H e * (Narrowing.learn H e).length ≤ H.length := by
  have bound := weighted_total_bound H (a := 1) (b := 0) (Nat.zero_le 1) [] e
  change 2 ^ voteMisses H e * total H (ruleWeight 1 0 e) ≤
      total H (fun _ => 1) * weight 1 1 (voteMarks H 1 0 [] e) at bound
  rw [survivor_count, total_ones, Typicality.weight_pow, Nat.one_pow, Nat.one_pow, Nat.mul_one] at bound
  exact bound

theorem realizable_halving (H : List (Rule Q)) (e : List (Observation Q)) {h : Rule Q}
    (listed : h ∈ H) (fits : Narrowing.Fits h e) : 2 ^ voteMisses H e ≤ H.length := by
  have positive := length_pos_of_mem (Narrowing.actual_retained h H e listed fits)
  exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
    (Nat.mul_le_mul_left _ positive)) (halving H e)

/-! ## Tightness on fresh coordinates -/

/-- The first bit answers question zero, the second answers question one, and so on. -/
def cube (k : Nat) : List (Rule Nat) := (Typicality.courses k).map (Law.memberAt false)

def coordinates (i : Nat) : List Bool → List (Observation Nat)
  | [] => []
  | b :: bs => (i, b) :: coordinates (i + 1) bs

theorem fits_coordinates (h : Rule Nat) (i : Nat) (bs : List Bool)
    (same : ∀ j, h (i + j) = Law.memberAt false bs j) : Narrowing.Fits h (coordinates i bs) := by
  induction bs generalizing i with
  | nil => exact fun _ m => nomatch m
  | cons b bs ih =>
    intro o mem
    cases mem with
    | head => exact same 0
    | tail _ inside =>
      apply ih (i + 1) _ o inside
      intro j
      rw [Nat.succ_add]
      exact same (j + 1)

theorem opposed_coordinates (H : List (Rule Nat)) (i k : Nat) (past : List (Observation Nat)) :
    ∃ bs, bs.length = k ∧ zeros (voteMarks H 1 0 past (coordinates i bs)) = k := by
  induction k generalizing i past with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    let v := vote H (ruleWeight 1 0 past) i
    obtain ⟨bs, len, misses⟩ := ih (i + 1) (past ++ [(i, !v)])
    refine ⟨(!v) :: bs, congrArg Nat.succ len, ?_⟩
    change zeros ((v == !v) :: voteMarks H 1 0 (past ++ [(i, !v)]) (coordinates (i + 1) bs)) = _
    have opposite : (v == !v) = false := by cases v <;> rfl
    rw [opposite]
    exact congrArg Nat.succ misses

theorem cube_tight (k : Nat) :
    (cube k).length = 2 ^ k ∧ ∃ bs, bs.length = k ∧
      voteMisses (cube k) (coordinates 0 bs) = k ∧
      ∃ h ∈ cube k, Narrowing.Fits h (coordinates 0 bs) := by
  obtain ⟨bs, len, misses⟩ := opposed_coordinates (cube k) 0 k []
  exact ⟨(length_map _ _).trans (Typicality.courses_length k), bs, len, misses,
    Law.memberAt false bs, ListTests.mem_map_of (Typicality.mem_courses_iff.mpr len),
    fits_coordinates _ 0 bs (fun j => congrArg (Law.memberAt false bs) (Nat.zero_add j))⟩

/-- The standard range lists the project's ascending unit steps from zero. -/
theorem range_eq_steps (n : Nat) : List.range n = steps 0 n := by
  have fromIndex (i k : Nat) : List.range' i k = steps i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => exact congrArg (i :: ·) (ih (i + 1))
  exact List.range_eq_range'.trans (fromIndex 0 n)

/-- Read the prescribed labels in coordinate order to obtain a member of the cube. -/
theorem cube_shatters (k : Nat) (h : Nat → Bool) :
    ∃ f ∈ cube k, ∀ x ∈ List.range k, f x = h x := by
  have read (i n : Nat) : ∀ j, j < n →
      Law.memberAt false ((steps i n).map h) j = h (i + j) := by
    induction n generalizing i with
    | zero => exact fun j lt => absurd lt (Nat.not_lt_zero j)
    | succ n ih =>
      intro j lt
      cases j with
      | zero => rfl
      | succ j => exact (ih (i + 1) j (Nat.lt_of_succ_lt_succ lt)).trans (congrArg h (Nat.succ_add i j))
  let bs := (steps 0 k).map h
  have listed : bs ∈ Typicality.courses k :=
    Typicality.mem_courses_iff.mpr ((length_map h _).trans (steps_length 0 k))
  refine ⟨Law.memberAt false bs, ListTests.mem_map_of listed, ?_⟩
  intro x mem
  rw [range_eq_steps] at mem
  have within := steps_within mem
  rw [Nat.zero_add] at within
  exact (read 0 k x within).trans (congrArg h (Nat.zero_add x))

/-- One cube supports both the realizable online mistake example and the batch risk bounds. -/
theorem cube_shattering_wall {R : Type} (m : Nat) (coins : List R) (v : R → Nat)
    (coin_pos : 0 < total coins v) (learn : R → List (Nat × Bool) → Nat → Bool) :
    let k := 2 * m
    let xs := List.range k
    (∃ bs, bs.length = k ∧ voteMisses (cube k) (coordinates 0 bs) = k ∧
      ∃ h ∈ cube k, Narrowing.Fits h (coordinates 0 bs)) ∧
    ∃ f ∈ cube k,
      let rows := FreeMass.trials xs m coins
      let risk := fun z : List (Nat × Unit) × R => FreeMass.missCount xs (learn z.2) f z.1
      let W := xs.length ^ m * total coins v
      0 < W ∧ xs.length * W ≤ 4 * SurvivingDraws.weightedSum rows (fun z => v z.2) risk ∧
        W ≤ 7 * mass rows (fun z => v z.2) (fun z => decide (xs.length ≤ 8 * risk z)) :=
  ⟨(cube_tight _).2, FreeMass.shattering_wall _ (by rw [range_eq_steps]; exact steps_distinct 0 _)
    m (by rw [range_eq_steps, steps_length]) _ (cube_shatters _) coins v coin_pos learn⟩

theorem exhausted_after_two :
    let H : List (Rule Unit) := [fun _ => false, fun _ => true]
    let e : List (Observation Unit) := [((), false), ((), true)]
    voteMisses H e = 2 ∧ Narrowing.learn H e = [] ∧ ¬ 2 ^ voteMisses H e ≤ H.length :=
  ⟨rfl, rfl, Nat.not_le_of_gt (Nat.le_succ 3)⟩

/-! ## Hard predictions against two constant experts -/

/-- Count the false entries in the predictor's correctness record before the horizon. -/
def predictionMisses (p : List Bool → Bool) (d : Nat → Bool) (T : Nat) : Nat :=
  zeros (Learning.prefixOf (fun t => p (Learning.prefixOf d t) == d t) T)

/-- A second proof of `CausalConeDownstream.mistakes_sum_eq_time`, kept to avoid importing
its CausalAbstraction/OplaxHistory chain. -/
theorem constants_partition (d : Nat → Bool) (T : Nat) :
    predictionMisses (fun _ => false) d T + predictionMisses (fun _ => true) d T = T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    change zeros ((false == d t) :: _) + zeros ((true == d t) :: _) = t + 1
    cases d t with
    | false => exact congrArg Nat.succ ih
    | true => exact (Nat.succ_add _ _).trans (congrArg Nat.succ ih)

theorem two_constant_wall (p : List Bool → Bool) :
    let d := Learning.diagonal (fun s => some (p s)) Bool.not false
    ∀ T, predictionMisses p d T = T ∧
      ∃ v : Bool, 2 * predictionMisses (fun _ => v) d T ≤ T ∧
        T ≤ 2 * (predictionMisses p d T - predictionMisses (fun _ => v) d T) := by
  intro d
  have moves (v : Bool) : (!v) ≠ v := by cases v <;> intro h <;> contradiction
  have allWrong (T : Nat) : predictionMisses p d T = T := by
    induction T with
    | zero => rfl
    | succ t ih =>
      obtain ⟨v, claim, missed⟩ := Learning.diagonal_misses (fun s => some (p s)) moves false
        (t := t) (w := p (Learning.prefixOf d t)) rfl
      have wrong : p (Learning.prefixOf d t) ≠ d t := (Option.some.inj claim) ▸ missed
      change zeros ((p (Learning.prefixOf d t) == d t) :: _) = _
      rw [ListTests.beq_false_iff.mpr wrong]
      exact congrArg Nat.succ ih
  intro T
  have both := constants_partition d T
  refine ⟨allWrong T, ?_⟩
  let f := predictionMisses (fun _ => false) d T
  let t := predictionMisses (fun _ => true) d T
  have bounds {small large : Nat} (le : small ≤ large) (sum : small + large = T) :
      2 * small ≤ T ∧ T ≤ 2 * (predictionMisses p d T - small) := by
    rw [allWrong T, ← sum, Naturals.add_sub_cancel_left, Naturals.two_mul small, Naturals.two_mul large]
    exact ⟨Nat.add_le_add_left le small, Nat.add_le_add_right le large⟩
  cases Nat.le_total f t with
  | inl le => exact ⟨false, bounds le both⟩
  | inr le => exact ⟨true, bounds le ((Nat.add_comm t f).trans both)⟩

/-- Read a latest-first label prefix back as observations in arrival order. -/
def unitRecord : List Bool → List (Observation Unit)
  | [] => []
  | v :: earlier => unitRecord earlier ++ [((), v)]

def halvingPredictor (H : List (Rule Unit)) (latestFirst : List Bool) : Bool :=
  vote H (ruleWeight 1 0 (unitRecord latestFirst)) ()

theorem voteMarks_snoc (H : List (Rule Q)) (a b : Nat) (past e : List (Observation Q))
    (o : Observation Q) :
    voteMarks H a b past (e ++ [o]) = voteMarks H a b past e ++
      [vote H (ruleWeight a b (past ++ e)) o.1 == o.2] := by
  induction e generalizing past with
  | nil => rw [ListTests.append_nil]; rfl
  | cons x xs ih =>
    have tail := ih (past ++ [x])
    rw [ListTests.append_assoc past [x] xs] at tail
    exact congrArg ((vote H (ruleWeight a b past) x.1 == x.2) :: ·) tail

/-- The latest-first predictor and the arrival-order vote count the same mistakes. -/
theorem prefix_voteMisses (H : List (Rule Unit)) (d : Nat → Bool) (T : Nat) :
    voteMisses H (unitRecord (Learning.prefixOf d T)) = predictionMisses (halvingPredictor H) d T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    let past := unitRecord (Learning.prefixOf d t)
    let hit := halvingPredictor H (Learning.prefixOf d t) == d t
    change zeros (voteMarks H 1 0 [] (past ++ [((), d t)])) = zeros (hit :: _)
    rw [voteMarks_snoc, ConditionalWeights.zeros_append]
    change voteMisses H past + zeros [hit] = zeros (hit :: _)
    rw [ih]
    cases hit <;> rfl

-- Move beside Narrowing.learn when that module is next opened.
theorem learn_snoc (H : List (Rule Q)) (e : List (Observation Q)) (o : Observation Q) :
    Narrowing.learn H (e ++ [o]) = Narrowing.revise (Narrowing.learn H e) o := by
  induction e generalizing H with
  | nil => rfl
  | cons x xs ih => exact ih (Narrowing.revise H x)

/-- The two-constant halving vote misses forever on its own diagonal, even after exhaustion. -/
theorem halving_diagonal_wall :
    let H : List (Rule Unit) := [fun _ => false, fun _ => true]
    let d := Learning.diagonal (fun s => some (halvingPredictor H s)) Bool.not false
    ∀ T, let e := unitRecord (Learning.prefixOf d T)
      voteMisses H e = T ∧ (Narrowing.learn H e = [] ↔ 2 ≤ T) ∧
      ∃ v : Bool, 2 * predictionMisses (fun _ => v) d T ≤ T := by
  intro H d T e
  obtain ⟨misses, v, better, _⟩ := two_constant_wall (halvingPredictor H) T
  refine ⟨(prefix_voteMisses H d T).trans misses, ?_, v, better⟩
  have empty (k : Nat) : Narrowing.learn H (unitRecord (Learning.prefixOf d (k + 2))) = [] := by
    induction k with
    | zero => exact exhausted_after_two.2.1
    | succ k ih =>
      change Narrowing.learn H (unitRecord (Learning.prefixOf d (k + 2)) ++ [((), d (k + 2))]) = []
      rw [learn_snoc, ih]
      rfl
  change Narrowing.learn H (unitRecord (Learning.prefixOf d T)) = [] ↔ 2 ≤ T
  cases T with
  | zero => exact ⟨(fun h => nomatch h), fun h => absurd h (Nat.not_succ_le_zero 1)⟩
  | succ t =>
    cases t with
    | zero => exact ⟨(fun h => nomatch h), fun h => absurd h (Nat.not_succ_le_self 1)⟩
    | succ k => exact ⟨fun _ => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)), fun _ => empty k⟩

end VotedElimination
end Becoming
