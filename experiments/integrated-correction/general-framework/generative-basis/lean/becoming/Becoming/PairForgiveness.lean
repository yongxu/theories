import Becoming.PairSelection
import Becoming.ConditionalWeights

/-!
# Mutual giving after a breach

Each player answers the partner's last action and may pardon a withholding. An error suppresses
the intended gift. Each round uses two error bits of weights p:q and two pardon bits of weights
g:h. Multiplying these weights within and across rounds makes the draws independent.

Two pardons and no errors restore mutual giving from every start. From mutual withholding this
is the only one-round route. It weighs U = (q*g)^2 of B = ((p+q)*(g+h))^2. When B is positive,
U/B bounds the endpoint share from below at every positive time and is positive exactly when
q > 0 and g > 0. The same condition decides positivity of U (`restoring_weight_pos`)
and of the endpoint mass bound U·Bⁿ for every n (`endpoint_floor_pos`). Courses missing mutual giving at every round through n weigh at most (B-U)^n.
These counts use the product, independent-course and inclusion theorems of ConditionalWeights
and Weighted by proof.

On positive-weight rounds at g = 0, the step agrees with PairSelection.answering on the projected
last actions (recognition). Mutual withholding then persists. At q = 0 both gifts fail on every
supported round. Coupling each pardon to its own error also traps the pair despite positive
marginals, and an all-error course can miss any finite deadline.
PairChance.burst_absorbs and PairChance.absorbed_share describe a related trapping mechanism
by reading. The generous tit-for-tat reading covers the response rule under one-way errors.
Payoffs, strategic stability, two-way noise and exploitation lie outside this model.
-/

namespace Becoming
namespace PairForgiveness

open ConditionalWeights

abbrev Actions := Bool × Bool
abbrev Round := Actions × Actions
def CC : Actions := (true, true)
def DD : Actions := (false, false)

def step (s err pardon : Actions) : Actions :=
  ((s.2 || pardon.1) && !err.1, (s.1 || pardon.2) && !err.2)

theorem dd_return_iff : ∀ i j u v : Bool,
    step DD (i,j) (u,v) = CC ↔ (i,j) = DD ∧ (u,v) = CC := by decide

theorem clean_pardons_restore : ∀ a b : Bool, step (a,b) DD CC = CC := by decide

def lastActions (x : PairSelection.State) : Actions := (x.2.1.1, x.2.2.1)

open WindowedWaiting.Pair in
theorem answering_step (x : PairSelection.State) (e : PairSelection.Errors) :
    step (lastActions x) (e (x.1 + 1) first, e (x.1 + 1) second) DD =
      lastActions (PairSelection.step PairSelection.answering PairSelection.answering e x) := by
  unfold step lastActions DD PairSelection.step PairSelection.answering
  rw [Bool.or_false, Bool.or_false]

theorem strict_step (s err : Actions) : step s err DD = CC ↔ s = CC ∧ err = DD := by
  obtain ⟨a,b⟩ := s
  obtain ⟨i,j⟩ := err
  cases a <;> cases b <;> cases i <;> cases j <;> decide

/-- With no errors or pardons, mutual giving persists and a mixed pair swaps places. -/
theorem clean_strict (s : Actions) : step s DD DD = (s.2, s.1) := by
  obtain ⟨a,b⟩ := s
  cases a <;> cases b <;> rfl

/-- Each two-bit course reads the players in first, second order. -/
def tapes : List Actions :=
  (Typicality.courses 2).map fun xs => (xs.headD false, xs.tail.headD false)
def tapeWeight (p q : Nat) (t : Actions) := Typicality.weight p q [t.1, t.2]
def roundWeight (p q g h : Nat) (r : Round) := tapeWeight p q r.1 * tapeWeight g h r.2
abbrev rounds := openSteps tapes tapes
abbrev paths := Becoming.courses tapes tapes

def B (p q g h : Nat) := ((p + q) * (g + h)) ^ 2
def U (q g : Nat) := (q * g) ^ 2
def H (g h : Nat) (b : Bool) := if b then g + h else g

/-- Rounds in a path are read from first to last. -/
def finish (s : Actions) : List Round → Actions
  | [] => s
  | r :: rs => finish (step s r.1 r.2) rs

/-- A path of precisely n rounds, with mutual giving absent after each of them. -/
def avoids (s : Actions) (n : Nat) (rs : List Round) : Bool :=
  Nat.rec (motive := fun _ => Actions → List Round → Bool) (fun _ xs => xs.isEmpty)
    (fun _ rest t xs => match xs with
      | [] => false
      | r :: tail => let next := step t r.1 r.2; !(next.1 && next.2) && rest next tail) n s rs

def count (p q g h n : Nat) (event : List Round → Bool) :=
  mass (paths n) (independentWeight (roundWeight p q g h) DD) event

def W (p q g h n : Nat) := count p q g h n fun _ => true
def C (p q g h : Nat) (s : Actions) (n : Nat) :=
  count p q g h n fun rs => decide (finish s rs = CC)
def A (p q g h : Nat) (s : Actions) (n : Nat) := count p q g h n (avoids s n)

theorem round_whole (p q g h : Nat) : mass rounds (roundWeight p q g h) (fun _ => true) =
    B p q g h := by
  apply (mass_product (tapeWeight p q) (tapeWeight g h) (fun _ => true) (fun _ => true)
    tapes tapes).trans
  exact (congr (congrArg (· * ·) (whole_typical p q 2)) (whole_typical g h 2)).trans
    (Naturals.mul_pow_eq _ _ 2).symm

theorem whole (p q g h n : Nat) : W p q g h n = B p q g h ^ n :=
  (whole_courses (roundWeight p q g h) tapes tapes n DD).trans
    (congrArg (· ^ n) (round_whole p q g h))

def ready (s f : Actions) := (s.2 || f.1) && (s.1 || f.2)
def clean (e : Actions) := !e.1 && !e.2

theorem round_joint (p q g h : Nat) (s : Actions) :
    mass rounds (roundWeight p q g h) (fun r => decide (step s r.1 r.2 = CC)) =
      q ^ 2 * H g h s.1 * H g h s.2 := by
  have split (e f : Actions) : decide (step s e f = CC) = (clean e && ready s f) := by
    obtain ⟨a,b⟩ := s; obtain ⟨i,j⟩ := e; obtain ⟨u,v⟩ := f
    cases a <;> cases b <;> cases i <;> cases j <;> cases u <;> cases v <;> rfl
  apply (mass_congr (w' := roundWeight p q g h) (e' := fun r => clean r.1 && ready s r.2)
    (fun r => congrArg (fun b => if b = true then roundWeight p q g h r else 0)
      (split r.1 r.2)) rounds).trans
  apply (mass_product _ _ clean (ready s) tapes tapes).trans
  have ce : mass tapes (tapeWeight p q) clean = q ^ 2 := by
    change 0 + (0 + (0 + (q * (q * 1) + 0))) = (1 * q) * q
    rw [Nat.mul_one, Nat.one_mul, Nat.add_zero, Nat.zero_add, Nat.zero_add, Nat.zero_add]
  have rf : mass tapes (tapeWeight g h) (ready s) = H g h s.1 * H g h s.2 := by
    obtain ⟨a,b⟩ := s
    cases a <;> cases b
    · change g * (g * 1) + (0 + (0 + (0 + 0))) = g * g
      rw [Nat.mul_one, Nat.add_zero]
    · change g * (g * 1) + (h * (g * 1) + (0 + (0 + 0))) = g * (g + h)
      rw [Nat.mul_one, Nat.add_zero, Nat.mul_comm h g, Nat.mul_add]
    · change g * (g * 1) + (0 + (g * (h * 1) + (0 + 0))) = (g + h) * g
      rw [Nat.mul_one, Nat.mul_one, Nat.add_zero, Nat.zero_add, Nat.mul_comm g h, add_mul_split]
    · exact (whole_typical g h 2).trans (congrArg (· * (g + h)) (Nat.one_mul _))
  rw [ce, rf, mul_assoc_nat]

/-- Split an endpoint count according to its first round. -/
theorem endpoint_succ (p q g h : Nat) (s : Actions) (n : Nat) :
    C p q g h s (n+1) = mass rounds
      (fun r => roundWeight p q g h r * C p q g h (step s r.1 r.2) n) (fun _ => true) := by
  unfold C count
  apply (mass_joinMap _ _ _ rounds).trans
  apply mass_congr
  intro r
  apply (mass_map _ _ _ (paths n)).trans
  apply Eq.trans _ (mass_mul_left (roundWeight p q g h r) _ _ (paths n))
  apply mass_congr
  intro rs
  cases rs <;> rfl

theorem one_round (p q g h : Nat) (s : Actions) :
    C p q g h s 1 = q ^ 2 * H g h s.1 * H g h s.2 := by
  rw [endpoint_succ]
  apply Eq.trans _ (round_joint p q g h s)
  apply mass_congr
  intro r
  change roundWeight p q g h r * ((if decide (step s r.1 r.2 = CC) = true then 1 else 0) + 0) = _
  cases decide (step s r.1 r.2 = CC) <;> first | rfl | exact Nat.mul_one _

theorem endpoint_floor (p q g h : Nat) : ∀ (s : Actions) (n : Nat),
    U q g * B p q g h ^ n ≤ C p q g h s (n+1)
  | s, 0 => by
    rw [one_round, Nat.pow_zero, Nat.mul_one]
    have le (b : Bool) : g ≤ H g h b := by cases b <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _
    rw [U, Naturals.mul_pow_eq, mul_assoc_nat (q^2) (H g h s.1)]
    exact Nat.mul_le_mul_left _ (by
      change (1 * g) * g ≤ _
      rw [Nat.one_mul]
      exact Nat.mul_le_mul (le _) (le _))
  | s, n+1 => by
    rw [endpoint_succ p q g h s (n+1)]
    let k := U q g * B p q g h ^ n
    have lower := mass_le_of_entries (w := fun r => roundWeight p q g h r * k)
      (w' := fun r => roundWeight p q g h r * C p q g h (step s r.1 r.2) (n+1))
      (e := fun _ => true) (e' := fun _ => true)
      (fun r => Nat.mul_le_mul_left _ (endpoint_floor p q g h (step s r.1 r.2) n)) rounds
    rw [mass_mul_right, round_whole, Nat.mul_comm (B p q g h) k] at lower
    exact (mul_assoc_nat _ _ _ ▸ lower : U q g * (B p q g h ^ n * B p q g h) ≤ _)

/-- The restoring round has weight precisely when both clean delivery and pardon do. -/
theorem restoring_weight_pos (q g : Nat) : 0 < U q g ↔ 0 < q ∧ 0 < g :=
  Iff.intro (fun pos => by
    cases q with
    | zero => rw [U, Nat.zero_mul] at pos; exact False.elim (Nat.lt_irrefl 0 pos)
    | succ q =>
      cases g with
      | zero => exact False.elim (Nat.lt_irrefl 0 pos)
      | succ g => exact ⟨Nat.succ_pos _, Nat.succ_pos _⟩)
    (fun ⟨cleanPos, pardonPos⟩ => Nat.pow_pos (Nat.mul_pos cleanPos pardonPos))

/-- Positivity of the lower bound in `endpoint_floor` at every positive horizon. -/
theorem endpoint_floor_pos (p q g h n : Nat) :
    0 < U q g * B p q g h ^ n ↔ 0 < q ∧ 0 < g :=
  Iff.intro (fun pos => (restoring_weight_pos q g).mp (by
    rcases Nat.eq_zero_or_pos (U q g) with zero | positive
    · rw [zero, Nat.zero_mul] at pos
      exact False.elim (Nat.lt_irrefl 0 pos)
    · exact positive))
    (fun both => by
      have totalPos : 0 < B p q g h := Nat.pow_pos (Nat.mul_pos
        (Nat.lt_of_lt_of_le both.1 (Nat.le_add_left q p))
        (Nat.lt_of_lt_of_le both.2 (Nat.le_add_right g h)))
      exact Nat.mul_pos ((restoring_weight_pos q g).mpr both) (Nat.pow_pos totalPos))

def missed (r : Round) := !decide (step DD r.1 r.2 = CC)

theorem miss_return (p q g h : Nat) (s : Actions) (n : Nat) :
    A p q g h s n ≤ (B p q g h - U q g) ^ n := by
  have includes : ∀ (s : Actions) (n : Nat) (rs : List Round), avoids s n rs = true →
      meetsEach (List.replicate n missed) rs = true := by
    intro t k; induction k generalizing t with
    | zero => intro rs; cases rs <;> exact fun h => h
    | succ k ih =>
      intro rs; cases rs with
      | nil => exact fun h => nomatch h
      | cons r rs =>
        intro m
        obtain ⟨first, rest⟩ := ListTests.and_true_iff.mp m
        have absent : missed r = true := by
          by_cases hit : step DD r.1 r.2 = CC
          · obtain ⟨he, hf⟩ := (dd_return_iff r.1.1 r.1.2 r.2.1 r.2.2).mp hit
            have restores : step t r.1 r.2 = CC :=
              (congr (congrArg (step t) he) hf).trans (clean_pardons_restore t.1 t.2)
            rw [restores] at first
            exact nomatch first
          · exact congrArg Bool.not (decide_eq_false hit)
        exact ListTests.and_true_iff.mpr ⟨absent, ih _ _ rest⟩
  have forced : mass rounds (roundWeight p q g h) (fun r => decide (step DD r.1 r.2 = CC)) = U q g := by
    rw [round_joint]
    change q^2 * g * g = (q*g)^2
    rw [Naturals.mul_pow_eq, mul_assoc_nat]
    exact congrArg (q^2 * ·) (congrArg (· * g) (Nat.one_mul g)).symm
  have part := mass_split (fun r => decide (step DD r.1 r.2 = CC))
    (roundWeight p q g h) (fun _ => true) rounds
  change _ = mass rounds _ (fun r => decide (step DD r.1 r.2 = CC)) + mass rounds _ missed at part
  rw [round_whole, forced] at part
  have noForce : mass rounds (roundWeight p q g h) missed = B p q g h - U q g := by
    rw [part, Naturals.add_sub_cancel_left]
  have product := mass_meetsEach (roundWeight p q g h) tapes tapes (List.replicate n missed) DD
  rw [GrammarLaws.length_replicate] at product
  apply Nat.le_trans (mass_mono _ (domain := paths n) (fun rs _ => includes s n rs))
  apply Nat.le_of_eq (product.trans _)
  clear product
  induction n with
  | zero => rfl
  | succ n ih => exact (congr (congrArg (· * ·) noForce) ih).trans (Nat.mul_comm _ _)

theorem strict_joint (p q g h : Nat) (hg : g = 0) (s : Actions) (n : Nat) :
    C p q g h s n = if s = CC then (q*h) ^ (2*n) else 0 := by
  subst g
  induction n generalizing s with
  | zero => obtain ⟨a,b⟩ := s; cases a <;> cases b <;> rfl
  | succ n ih =>
    rw [endpoint_succ]
    let k := (q*h) ^ (2*n)
    have same := mass_congr (w := fun r : Round => roundWeight p q 0 h r *
        C p q 0 h (step s r.1 r.2) n) (e := fun _ => true)
      (w' := fun r => roundWeight p q 0 h r * k) (e' := fun r => decide (step s r.1 r.2 = CC))
      (fun r => by
        change roundWeight p q 0 h r * C p q 0 h (step s r.1 r.2) n =
          if decide (step s r.1 r.2 = CC) = true then roundWeight p q 0 h r * k else 0
        rw [ih]
        by_cases hit : step s r.1 r.2 = CC
        · rw [if_pos hit, decide_eq_true hit]; rfl
        · rw [if_neg hit, decide_eq_false hit]; rfl) rounds
    rw [same, mass_mul_right, round_joint]
    obtain ⟨a,b⟩ := s
    cases a <;> cases b
    · exact Nat.zero_mul _
    · change 0 * (0+h) * k = 0
      rw [Nat.zero_mul, Nat.zero_mul]
    · exact Nat.zero_mul _
    change q ^ 2 * (0+h) * (0+h) * k = (q*h) ^ (2*(n+1))
    rw [Nat.zero_add, mul_assoc_nat (q^2), Nat.mul_succ, Naturals.pow_add, Nat.mul_comm _ k,
      Naturals.mul_pow_eq q h 2]
    exact congrArg (k * ·) (congrArg (q^2 * ·) (congrArg (· * h) (Nat.one_mul h)).symm)

/-- Every positive-weight round at zero pardon weight carries two refusals to pardon. -/
theorem zero_pardon (p q h : Nat) (r : Round) (pos : 0 < roundWeight p q 0 h r) : r.2 = DD := by
  obtain ⟨e,a,b⟩ := r
  cases a <;> cases b <;> first | rfl | skip
  all_goals
    change 0 < tapeWeight p q e * _ at pos
    simp only [tapeWeight, Typicality.weight, Nat.zero_mul, Nat.mul_zero] at pos
    exact False.elim (Nat.lt_irrefl 0 pos)

open WindowedWaiting.Pair in
theorem zero_pardon_answering (p q h : Nat) (x : PairSelection.State) (e : PairSelection.Errors)
    (f : Actions) (pos : 0 < roundWeight p q 0 h ((e (x.1+1) first, e (x.1+1) second), f)) :
    step (lastActions x) (e (x.1+1) first, e (x.1+1) second) f =
      lastActions (PairSelection.step PairSelection.answering PairSelection.answering e x) := by
  exact (congrArg (step (lastActions x) _) (zero_pardon _ _ _ _ pos)).trans (answering_step x e)

theorem zero_pardon_trap (p q h : Nat) (r : Round) (pos : 0 < roundWeight p q 0 h r) :
    step DD r.1 r.2 = DD := by
  rw [zero_pardon _ _ _ _ pos]
  rfl

theorem zero_clean (p g h : Nat) (r : Round) (s : Actions) (pos : 0 < roundWeight p 0 g h r) :
    step s r.1 r.2 = DD := by
  obtain ⟨⟨i,j⟩,f⟩ := r
  cases i <;> cases j
  all_goals first
    | exact False.elim (Nat.lt_irrefl 0 (by
        simpa only [roundWeight, tapeWeight, Typicality.weight, Nat.zero_mul, Nat.mul_zero] using pos))
    | obtain ⟨a,b⟩ := s; obtain ⟨u,v⟩ := f; cases a <;> cases b <;> cases u <;> cases v <;> rfl

/-- Each coupled round reads the same pair of bits as its errors and its pardons. -/
theorem coupled_trap (es : List Actions) : finish DD (es.map fun e => (e,e)) = DD := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    cases i <;> cases j <;> exact ih

theorem coupled_marginals :
    mass tapes (tapeWeight 1 1) Prod.fst = 2 ∧ mass tapes (tapeWeight 1 1) Prod.snd = 2 ∧
      mass tapes (tapeWeight 1 1) (fun _ => true) = 4 := by decide

theorem all_error_misses (n : Nat) : avoids DD n (List.replicate n (CC, CC)) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

set_option maxRecDepth 4096 in
theorem frozen_counts :
    W 1 1 1 1 2 = 256 ∧ C 1 1 1 1 DD 2 = 25 ∧ A 1 1 1 1 DD 2 = 219 := by decide

end PairForgiveness
end Becoming
