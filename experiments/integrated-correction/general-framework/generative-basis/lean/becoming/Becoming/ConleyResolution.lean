import Becoming.ConleySplit
import Becoming.Kernel.Enriched

/-!
# ConleyResolution: the split at a resolution, with its components told apart

`ConleySplit.reach_split` gives, on listed configurations, a reading that never rises along a
step and falls exactly on the steps that cannot be undone; its register says that no reading
there separates the sets of configurations that reach each other. This module adds that
separation, and puts the split at a resolution `ε` of a distance, as chains.

* **Separation.** Take a process on listed configurations, with decided equality and decided
  steps. `reachCode` reads a configuration `x` as the sum, over the places `i` of the list whose
  configuration `x` reaches, of `2 ^ i` (`bits`, read from the head). It never rises along a
  step, falls along a step exactly where the step cannot be undone, and takes equal values at two
  configurations exactly when each reaches the other (`reach_separate`). Equal values give equal
  reached sets because a number has one binary reading (`bits_agree`); reached sets that include
  `y` and `x` then give the two reaches. Along a step the code falls exactly where the count of
  `reach_split` falls (`code_falls_iff_count_falls`, by proof term through `reach_split`). The
  count alone does not separate: on `Merge3` the two fixed configurations reach one each
  (`Witness.count_merges`), while their codes are `1` and `4`. The code is below
  `2 ^ all.length` (`reachCode_lt_pow`), the counterpart of `reach_split`'s bound.
* **Calibration of separation.** A reading into `Nat` whose equal values mean mutual reach
  decides mutual reach, `(Reach P x y ∧ Reach P y x) ∨ ¬ (…)`, with no list and no decision
  (`separating_decides_mutual`): equality on `Nat` is decided. On listed configurations, with no
  decided equality and no decided steps, a separating reading exists exactly when mutual reach
  has a decision, `Nonempty (∀ x y, Decidable (…))` (`separating_iff_decided_mutual`, the case of
  `separating_iff_decided` for any equivalence). This stands beside `ConleySplit`'s calibration
  (`split_needs_wem`, `zero_level_decides`): the decision suffices and its `Prop` form is
  necessary; whether the `Prop` form suffices is not settled here (`Becoming.ConleyListed` shows
  that, taken over all listed types of a universe at once, separating every equivalence decided
  in `Prop` is equivalent to two-valued unique choice on listed types,
  `separation_iff_bool_choice`; that choice principle therefore suffices for mutual reach, and
  whether it holds without `Classical.choice` is not settled). `reach_separate` meets the
  decision through decided equality and decided steps (`reachB_iff`).
* **Chains at a resolution.** For a law `T`, a distance `d : S → S → V` into an ordered scale `M`
  and a resolution `ε`, the chain process steps from `x` to any `y` with `d (T x) y ≤ ε`
  (`chainProcess`). No law of the distance is assumed in the definitions; the theorems name what
  they use, and a `QuasiDist` meets it (`quasi_returns_chain_returns`,
  `quasi_exact_law_separate`). With the comparison decided, the split with separation
  holds at every `ε` (`chain_separate`, the case of `reach_separate`).
* **Coarser sees more.** If `ε ≤ ε'`, every chain step at `ε` is one at `ε'`, so reach and return
  at `ε` give reach and return at `ε'` (`chain_reach_mono`, `chain_returns_mono`): only the
  transitivity of the scale's order is used. Every step of the law is a chain step at every `ε`
  with `0 ≤ ε` (`law_step_chain`): this uses `d x x = 0` and `0 ≤ ε`. So a configuration that
  returns under `T` returns at every such `ε` (`returns_chain_returns`). The triangle law of a
  `QuasiDist` is not used anywhere in this module. `0 ≤ ε` is needed: on a scale whose zero is not
  least, a step of the law need not be a chain step (`Witness.zero_le_needed`).
* **Exact below the least distance.** Where `d x y ≤ ε` only when `x = y`, and `0 ≤ ε`, a chain
  step at `ε` is a step of the law (`chain_step_iff_law`), reach is reach under `T`, and the
  chain readings are the law's: the count is `ConleySplit.law_split`'s
  (`exact_law_split`, by proof term through `law_split`) and the code never rises along `T`, falls
  exactly where `x` does not return under `T`, and separates the law's components
  (`exact_law_separate`, through `reach_separate` at `Law.process T`).
* **Witness.** On three points `a, b, c` at places `0, 1, 2` of a line, under `a ↦ b ↦ c ↦ c`:
  at `ε = 1` the configuration `a` returns and `b`, `c` are one component; at `ε = 0` `a` does not
  return and `b`, `c` are apart (`Witness.coarse_returns`, `Witness.fine_not_returns`, codes
  `(7, 6, 6)` and `(7, 6, 4)`). The line is exact at `0` (`Witness.line_exact`), and the exact
  theorems are tested there (`Witness.exact_at_zero`).

*A reading, marked as one:* an observer who tells configurations apart only up to `ε` sees a
chain that comes back within `ε` exactly as it sees a return; returning gives returning within
`ε` (`returns_chain_returns`), and the witness shows the converse fails at a coarse `ε`. Whether
an actual observer meets these premises is not claimed.

**Not proved here.** The chain-recurrent set is usually defined as the intersection over `ε > 0`
of the configurations that return by `ε`-chains (with `< ε`); that passage `ε → 0` is not taken
here (`Becoming.ConleyListed` takes it on listed configurations, with strict chains, a decided
total preorder on the scale with a positive value, `d x x = 0` and `d x y ≤ 0 → x = y`:
`listed_complete`). Conley's theorem, that on
a compact metric space a complete Lyapunov function exists
(never rising, falling strictly off the chain-recurrent set, and separating its chain
components), is not proved. Nor are attractor–repeller pairs and the Morse decomposition.
The finite, computable route this module follows is that of Kalies, Mischaikow and VanderVorst
(2005, "An algorithmic approach to chain recurrence"); cited from memory, unverified against the
text. Chains here use `≤ ε`; the usual definition uses `< ε`. On `Nat`, `< ε + 1` is `≤ ε`; on
other scales the two are not compared here.
-/

namespace Becoming

open Generative
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched

universe u v w

namespace ConleyResolution

open ConleySplit

/-! ## One binary reading per number -/

section Bits

variable {α : Type u}

/-- The binary reading of a test on a list: the place `i` from the head counts `2 ^ i` where the
test holds. -/
def bits (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: l => cond (p x) 1 0 + (bits p l + bits p l)

/-- One more, added on the left, is one more of the sum. -/
theorem succ_add_eq : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (succ_add_eq a b)

/-- One more is not zero, by `Nat.noConfusion` (the core's `Nat.succ_ne_zero` brings `propext`
in this toolchain). -/
theorem succ_ne_zero' (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

/-- An even number is not odd. -/
theorem double_ne_odd : ∀ a b : Nat, a + a ≠ b + b + 1
  | 0, b, h => succ_ne_zero' (b + b) h.symm
  | a + 1, 0, h => succ_ne_zero' (a + a)
      ((succ_add_eq a a).symm.trans (Nat.succ.inj h))
  | a + 1, b + 1, h => double_ne_odd a b (Nat.succ.inj
      ((succ_add_eq a a).symm.trans ((Nat.succ.inj h).trans
        (congrArg Nat.succ (succ_add_eq b b)))))

/-- Equal doubles have equal halves. -/
theorem half_eq {a b : Nat} (h : a + a = b + b) : a = b :=
  match Nat.lt_or_ge a b with
  | .inl lt => absurd (Eq.mp (congrArg (· < b + b) h) (Nat.add_lt_add lt lt)) (Nat.lt_irrefl _)
  | .inr ge => match Nat.lt_or_ge b a with
    | .inl lt => absurd (Eq.mp (congrArg (b + b < ·) h) (Nat.add_lt_add lt lt))
        (Nat.lt_irrefl _)
    | .inr le => Nat.le_antisymm le ge

/-- A bit and a double determine each other. -/
theorem bit_split : ∀ (b c : Bool) {m n : Nat}, cond b 1 0 + (m + m) = cond c 1 0 + (n + n) →
    b = c ∧ m = n
  | false, false, _, _, h => ⟨rfl, half_eq ((Nat.zero_add _).symm.trans (h.trans (Nat.zero_add _)))⟩
  | true, true, _, _, h => ⟨rfl, half_eq (Nat.succ.inj ((Nat.add_comm _ 1).trans (h.trans (Nat.add_comm 1 _))))⟩
  | false, true, m, n, h => absurd ((Nat.zero_add _).symm.trans (h.trans (Nat.add_comm 1 _)))
      (double_ne_odd m n)
  | true, false, m, n, h => absurd ((Nat.zero_add _).symm.trans (h.symm.trans (Nat.add_comm 1 _)))
      (double_ne_odd n m)

/-- **One binary reading.** Two tests with the same binary reading on a list agree on its
members. -/
theorem bits_agree {p q : α → Bool} :
    ∀ {l : List α}, bits p l = bits q l → ∀ z, z ∈ l → p z = q z
  | _ :: _, h, _, .head _ => (bit_split _ _ h).1
  | _ :: _, h, z, .tail _ m => bits_agree (bit_split _ _ h).2 z m

/-- A test that holds wherever another does reads at least as much. -/
theorem bits_le {p q : α → Bool} (le : ∀ x, p x = true → q x = true) :
    ∀ l : List α, bits p l ≤ bits q l
  | [] => Nat.le_refl 0
  | x :: l => Nat.add_le_add (Continuity.cond_le_cond (le x))
      (Nat.add_le_add (bits_le le l) (bits_le le l))

/-- A missing bit over no more below reads less. -/
theorem bit_lt : ∀ {b c : Bool} {s t : Nat}, b = false → c = true → s ≤ t →
    cond b 1 0 + (s + s) < cond c 1 0 + (t + t)
  | false, true, _, t, _, _, le => Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add le le) 0)
      (Nat.add_lt_add_right (Nat.zero_lt_one) (t + t))
  | true, _, _, _, missing, _, _ => Bool.noConfusion missing
  | false, false, _, _, _, counted, _ => Bool.noConfusion counted

/-- A test that holds wherever another does, and also at a member where the other does not,
reads more. -/
theorem bits_lt {p q : α → Bool} (le : ∀ x, p x = true → q x = true) {a : α}
    (missing : p a = false) (counted : q a = true) : ∀ {l : List α}, a ∈ l → bits p l < bits q l
  | _ :: l, .head _ => bit_lt missing counted (bits_le le l)
  | x :: _, .tail _ m => Nat.lt_of_le_of_lt (Nat.add_le_add_right (Continuity.cond_le_cond (le x)) _)
      (Nat.add_lt_add_left (Nat.add_lt_add (bits_lt le missing counted m)
        (bits_lt le missing counted m)) _)

/-- Tests that agree everywhere read the same (`bits_le` both ways). -/
theorem bits_congr {p q : α → Bool} (same : ∀ x, p x = q x) (l : List α) : bits p l = bits q l :=
  Nat.le_antisymm (bits_le (fun z h => (same z).symm.trans h) l)
    (bits_le (fun z h => (same z).trans h) l)

/-- Tests that agree everywhere count the same (`Continuity.count_le_of_imp` both ways). -/
theorem count_congr {p q : α → Bool} (same : ∀ x, p x = q x) (l : List α) :
    «计» p l = «计» q l :=
  Nat.le_antisymm (Continuity.count_le_of_imp (fun z h => (same z).symm.trans h) l)
    (Continuity.count_le_of_imp (fun z h => (same z).trans h) l)

/-- A bit is at most one. -/
theorem cond_le_one : ∀ b : Bool, cond b 1 0 ≤ 1
  | true => Nat.le_refl 1
  | false => Nat.zero_le 1

/-- **The bound.** The binary reading of a list is below two to the power of its length. -/
theorem bits_lt_pow (p : α → Bool) : ∀ l : List α, bits p l < 2 ^ l.length
  | [] => Nat.lt_succ_self 0
  | x :: l =>
    have ih : bits p l + 1 ≤ 2 ^ l.length := bits_lt_pow p l
    have h1 : cond (p x) 1 0 + (bits p l + bits p l) ≤ 1 + (bits p l + bits p l) :=
      Nat.add_le_add_right (cond_le_one (p x)) _
    have h2 : 1 + (bits p l + bits p l) < (bits p l + 1) + (bits p l + 1) :=
      Eq.mpr (congrArg (· < (bits p l + 1) + (bits p l + 1)) (Nat.add_comm 1 _))
        (Eq.mpr (congrArg (bits p l + bits p l + 1 < ·) (succ_add_eq (bits p l) (bits p l + 1)))
          (Nat.lt_succ_self _))
    have h3 : (bits p l + 1) + (bits p l + 1) ≤ 2 ^ l.length + 2 ^ l.length := Nat.add_le_add ih ih
    have h4 : 2 ^ l.length + 2 ^ l.length = 2 ^ (l.length + 1) :=
      congrArg (· + 2 ^ l.length) (Nat.zero_add (2 ^ l.length)).symm
    Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 (Nat.le_trans h3 (Nat.le_of_eq h4)))

end Bits

/-! ## Separation -/

section Separation

variable {S : Type u} {A : Type v} [DecidableEq S] {P : Process S A} {all : List S}
  {edge : S → S → Bool}

/-- The binary reading of what `x` reaches: the sum of `2 ^ i` over the places `i` of the list
whose configuration `x` reaches. -/
def reachCode (all : List S) (edge : S → S → Bool) (x : S) : Nat :=
  bits (reachB all edge x) all

/-- **The bound.** The code is below `2 ^ all.length`: the counterpart of `reach_split`'s bound
clause (`bits_lt_pow`). -/
theorem reachCode_lt_pow (x : S) : reachCode all edge x < 2 ^ all.length :=
  bits_lt_pow (reachB all edge x) all

/-- Along a course the code never rises: what `y` reaches, `x` reaches. -/
theorem reachCode_le (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) {x y : S} (onward : Reach P x y) :
    reachCode all edge y ≤ reachCode all edge x :=
  bits_le (fun _ there => (reachB_iff every decides).mpr
    (onward.trans ((reachB_iff every decides).mp there))) all

/-- **The code is equal exactly where each reaches the other.** Equal codes give the same reached
listed configurations (`bits_agree`); `y` reaches `y` and `x` reaches `x`, so each reaches the
other. Back, the code is level on what reaches each other (`level_where_undone`). -/
theorem reachCode_eq_iff (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) {x y : S} :
    reachCode all edge x = reachCode all edge y ↔ Reach P x y ∧ Reach P y x :=
  have reads : ∀ {u w : S}, reachB all edge u w = true ↔ Reach P u w := reachB_iff every decides
  ⟨fun same =>
    have agree := bits_agree same
    ⟨reads.mp ((agree y (every y)).trans (reads.mpr (Reach.refl P y))),
     reads.mp ((agree x (every x)).symm.trans (reads.mpr (Reach.refl P x)))⟩,
   fun ⟨onward, back⟩ => (level_where_undone (P := P) (V := reachCode all edge)
     (fun _ _ _ step => reachCode_le every decides (Reach.of_step step)) onward back).symm⟩

/-- **Along a step the code falls exactly where the step cannot be undone.** Where `x` reaches
`y`, the code of `y` is below that of `x` exactly where `y` does not reach `x`: then `x` is
reached from `x` and not from `y` (`bits_lt`); where it does, the code is level
(`level_where_undone`). The same argument as `reach_along` gives for the count. -/
theorem reachCode_along (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) {x y : S} (onward : Reach P x y) :
    reachCode all edge y < reachCode all edge x ↔ ¬ Reach P y x :=
  ⟨fun lt back => Nat.lt_irrefl _ (Eq.mp (congrArg (· < reachCode all edge x)
      (level_where_undone (P := P) (V := reachCode all edge)
        (fun _ _ _ step => reachCode_le every decides (Reach.of_step step)) onward back)) lt),
   fun away => bits_lt (p := reachB all edge y) (q := reachB all edge x)
      (fun _ h => (reachB_iff every decides).mpr (onward.trans ((reachB_iff every decides).mp h)))
      (ListTests.false_of_not_true (fun h => away ((reachB_iff every decides).mp h)))
      ((reachB_iff every decides).mpr (Reach.refl P x)) (every x)⟩

/-- **The split with separation.** Take a process on listed configurations, with decided equality
and steps decided by `edge`. The code of what a configuration reaches (`reachCode`) never rises
along a step, falls along a step from `x` to `y` exactly where the step cannot be undone
(`¬ Reach P y x`), and is equal at two configurations exactly when each reaches the other. The
first two clauses are those of `reach_split` for the count; the third is what the count lacks
(`Witness.count_merges`). -/
theorem reach_separate (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) :
    (∀ x a y, P.step x a y → reachCode all edge y ≤ reachCode all edge x) ∧
    (∀ x a y, P.step x a y → (reachCode all edge y < reachCode all edge x ↔ ¬ Reach P y x)) ∧
    ∀ x y, (reachCode all edge x = reachCode all edge y ↔ Reach P x y ∧ Reach P y x) :=
  ⟨fun _ _ _ step => reachCode_le every decides (Reach.of_step step),
   fun _ _ _ step => reachCode_along every decides (Reach.of_step step),
   fun _ _ => reachCode_eq_iff every decides⟩

/-- **The code falls exactly where the count falls.** Along a step, the code of `reach_separate`
falls exactly where the count of `ConleySplit.reach_split` falls: both fall exactly where the step
cannot be undone. By proof term through `reach_split`. -/
theorem code_falls_iff_count_falls (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y) {x y : S} {a : A}
    (step : P.step x a y) :
    reachCode all edge y < reachCode all edge x ↔ reachCount all edge y < reachCount all edge x :=
  (reachCode_along every decides (Reach.of_step step)).trans
    ((reach_split every decides).2.2 x a y step).symm

/-- Two decided steps with the same reach read reach the same (`reachB`). -/
theorem reachB_eq {B : Type w} {Q : Process S B} {edge' : S → S → Bool} (every : ∀ x, x ∈ all)
    (decides : ∀ x y, edge x y = true ↔ ∃ a, P.step x a y)
    (decides' : ∀ x y, edge' x y = true ↔ ∃ b, Q.step x b y)
    (same : ∀ x z, Reach P x z ↔ Reach Q x z) (x z : S) :
    reachB all edge x z = reachB all edge' x z :=
  match h : reachB all edge x z, h' : reachB all edge' x z with
  | true, true => rfl
  | false, false => rfl
  | true, false => absurd ((reachB_iff every decides').mpr
      ((same x z).mp ((reachB_iff every decides).mp h))) (fun t => Bool.noConfusion (t.symm.trans h'))
  | false, true => absurd ((reachB_iff every decides).mpr
      ((same x z).mpr ((reachB_iff every decides').mp h'))) (fun t => Bool.noConfusion (t.symm.trans h))

end Separation

/-! ## Calibration: a separating reading is a decision of mutual reach -/

section Calibration

variable {S : Type u}

/-- **A separating reading decides.** If a reading into `Nat` has equal values exactly where `R`
holds, then `R x y ∨ ¬ R x y`: equality on `Nat` is decided (`Nat.decEq`). No list is used. -/
theorem separating_decides {R : S → S → Prop} {V : S → Nat} (sep : ∀ x y, V x = V y ↔ R x y)
    (x y : S) : R x y ∨ ¬ R x y :=
  match Nat.decEq (V x) (V y) with
  | isTrue same => .inl ((sep x y).mp same)
  | isFalse apart => .inr (fun r => apart ((sep x y).mpr r))

/-- The decision a separating reading gives, as data. -/
def separatingDecidable {R : S → S → Prop} {V : S → Nat} (sep : ∀ x y, V x = V y ↔ R x y) :
    ∀ x y, Decidable (R x y) :=
  fun x y => decidable_of_iff (V x = V y) (sep x y)

/-- Two decided propositions that hold together decide alike. -/
theorem decide_congr' {p q : Prop} :
    ∀ (dp : Decidable p) (dq : Decidable q), (p ↔ q) → @decide p dp = @decide q dq
  | isTrue _, isTrue _, _ => rfl
  | isFalse _, isFalse _, _ => rfl
  | isTrue hp, isFalse hq, e => absurd (e.mp hp) hq
  | isFalse hp, isTrue hq, e => absurd (e.mpr hq) hp

/-- The binary reading of a decided relation from `x`: `2 ^ i` at each place `i` of the list
whose configuration is related to `x`. -/
def classCode (R : S → S → Prop) (dec : ∀ x y, Decidable (R x y)) (all : List S) (x : S) : Nat :=
  bits (fun z => @decide (R x z) (dec x z)) all

/-- **A decided equivalence on a listed type has a separating reading** (`classCode`). Equal
readings agree at `y` (`bits_agree`), where `y` is related to itself; related configurations are
related to the same ones (`bits_congr`). No decided equality is used. -/
theorem classCode_separates {R : S → S → Prop} (dec : ∀ x y, Decidable (R x y))
    (refl : ∀ x, R x x) (symm : ∀ {x y}, R x y → R y x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    {all : List S} (every : ∀ x, x ∈ all) (x y : S) :
    classCode R dec all x = classCode R dec all y ↔ R x y :=
  ⟨fun same => (@ListTests.decide_true_iff _ (dec x y)).mp
      ((bits_agree same y (every y)).trans ((@ListTests.decide_true_iff _ (dec y y)).mpr (refl y))),
   fun related => bits_congr (p := fun z => @decide (R x z) (dec x z))
      (q := fun z => @decide (R y z) (dec y z))
      (fun z => decide_congr' (dec x z) (dec y z)
        ⟨fun h => trans (symm related) h, fun h => trans related h⟩) all⟩

/-- **A separating reading exists exactly where the equivalence is decided as data**, on a listed type.
From the reading to the decision is `separatingDecidable`; back, the reading is `classCode`. The
list is used only backward; no decided equality is used. -/
theorem separating_iff_decided {R : S → S → Prop} (refl : ∀ x, R x x)
    (symm : ∀ {x y}, R x y → R y x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    {all : List S} (every : ∀ x, x ∈ all) :
    (∃ V : S → Nat, ∀ x y, V x = V y ↔ R x y) ↔ Nonempty (∀ x y, Decidable (R x y)) :=
  ⟨fun ⟨_, sep⟩ => ⟨separatingDecidable sep⟩,
   fun ⟨dec⟩ => ⟨classCode R dec all, classCode_separates dec refl symm trans every⟩⟩

variable {A : Type v} {P : Process S A}

/-- **A reading that separates mutual reach decides it** (with no list and no decision): the case
of `separating_decides`. Beside `ConleySplit.split_needs_wem` and `zero_level_decides`. -/
theorem separating_decides_mutual {V : S → Nat}
    (sep : ∀ x y, V x = V y ↔ Reach P x y ∧ Reach P y x) (x y : S) :
    (Reach P x y ∧ Reach P y x) ∨ ¬ (Reach P x y ∧ Reach P y x) :=
  separating_decides sep x y

/-- **On listed configurations a reading separating mutual reach exists exactly where mutual reach
is decided**, with no decided equality and no decided steps: the case of `separating_iff_decided`
at mutual reach. `reach_separate` meets the decision through decided equality and decided steps. -/
theorem separating_iff_decided_mutual {all : List S} (every : ∀ x, x ∈ all) :
    (∃ V : S → Nat, ∀ x y, V x = V y ↔ Reach P x y ∧ Reach P y x) ↔
      Nonempty (∀ x y, Decidable (Reach P x y ∧ Reach P y x)) :=
  separating_iff_decided (R := fun x y => Reach P x y ∧ Reach P y x)
    (fun x => ⟨Reach.refl P x, Reach.refl P x⟩) (fun ⟨onward, back⟩ => ⟨back, onward⟩)
    (fun ⟨xy, yx⟩ ⟨yz, zy⟩ => ⟨xy.trans yz, zy.trans yx⟩) every

end Calibration

/-! ## Chains at a resolution -/

section Chains

variable {V : Type w} (M : OrderedScale V) {S : Type u} (T : S → S) (d : S → S → V)

/-- The chain process at resolution `ε`: from `x`, step to any `y` within `ε` of `T x`,
`d (T x) y ≤ ε`. No law of the distance `d` is assumed. -/
def chainProcess (ε : V) : Process S Unit := ⟨fun x _ y => M.le (d (T x) y) ε⟩

/-- The chain steps, decided by a decision `leB` of the scale's order. -/
def chainEdge (leB : V → V → Bool) (ε : V) (x y : S) : Bool := leB (d (T x) y) ε

theorem chainEdge_decides {leB : V → V → Bool} (decidesLe : ∀ a b, leB a b = true ↔ M.le a b)
    (ε : V) (x y : S) : chainEdge T d leB ε x y = true ↔ ∃ a, (chainProcess M T d ε).step x a y :=
  ⟨fun h => ⟨(), (decidesLe _ _).mp h⟩, fun ⟨_, h⟩ => (decidesLe _ _).mpr h⟩

variable {M T d}

/-- **The split with separation at every resolution.** Let every configuration be listed, equality
be decided and the scale's order be decided by `leB`. At every `ε`, the code of what a
configuration reaches by `ε`-chains never rises along a chain step, falls along one exactly where
it cannot be undone by a chain, and is equal exactly where each reaches the other by chains. The
case of `reach_separate` at `chainProcess M T d ε`; no law of `d` is used. -/
theorem chain_separate [DecidableEq S] {all : List S} (every : ∀ x, x ∈ all)
    {leB : V → V → Bool} (decidesLe : ∀ a b, leB a b = true ↔ M.le a b) (ε : V) :
    (∀ x a y, (chainProcess M T d ε).step x a y →
      reachCode all (chainEdge T d leB ε) y ≤ reachCode all (chainEdge T d leB ε) x) ∧
    (∀ x a y, (chainProcess M T d ε).step x a y →
      (reachCode all (chainEdge T d leB ε) y < reachCode all (chainEdge T d leB ε) x ↔
        ¬ Reach (chainProcess M T d ε) y x)) ∧
    ∀ x y, (reachCode all (chainEdge T d leB ε) x = reachCode all (chainEdge T d leB ε) y ↔
      Reach (chainProcess M T d ε) x y ∧ Reach (chainProcess M T d ε) y x) :=
  reach_separate every (chainEdge_decides M T d decidesLe ε)

/-! ### Coarser sees more -/

/-- **A chain step at `ε` is one at every coarser `ε'`.** Only the transitivity of the scale's
order is used. -/
theorem chain_step_mono {ε ε' : V} (coarser : M.le ε ε') {x y : S} {a : Unit}
    (step : (chainProcess M T d ε).step x a y) : (chainProcess M T d ε').step x a y :=
  M.le_trans step coarser

/-- **Reach at `ε` gives reach at every coarser `ε'`** (`Reach.map` at the identity). -/
theorem chain_reach_mono {ε ε' : V} (coarser : M.le ε ε') {x y : S} :
    Reach (chainProcess M T d ε) x y → Reach (chainProcess M T d ε') x y :=
  Reach.map (f := id) (fun _ _ _ step => chain_step_mono coarser step)

/-- **What returns at `ε` returns at every coarser `ε'`**: the configurations that return by
chains shrink as the resolution is made finer. -/
theorem chain_returns_mono {ε ε' : V} (coarser : M.le ε ε') {x : S} :
    Branching.Returns (chainProcess M T d ε) x → Branching.Returns (chainProcess M T d ε') x
  | ⟨a, y, step, back⟩ => ⟨a, y, chain_step_mono coarser step, chain_reach_mono coarser back⟩

/-- **Every step of the law is a chain step at every `ε` with `0 ≤ ε`.** This uses only
`d x x = 0` (`QuasiDist.refl` for a `QuasiDist`) and `0 ≤ ε`; `Witness.zero_le_needed` shows the
second is needed. -/
theorem law_step_chain (refl : ∀ x, d x x = M.zero) {ε : V} (zero_le : M.le M.zero ε) {x y : S}
    {a : Unit} (step : (Law.process T).step x a y) : (chainProcess M T d ε).step x a y :=
  Eq.subst (motive := fun w => M.le (d (T x) w) ε) (Eq.symm step)
    (Eq.mpr (congrArg (fun r => M.le r ε) (refl (T x))) zero_le)

/-- Reach under the law gives reach by chains at every `ε` with `0 ≤ ε`, where `d x x = 0`. -/
theorem law_reach_chain (refl : ∀ x, d x x = M.zero) {ε : V} (zero_le : M.le M.zero ε)
    {x y : S} : Reach (Law.process T) x y → Reach (chainProcess M T d ε) x y :=
  Reach.map (f := id) (fun _ _ _ step => law_step_chain refl zero_le step)

/-- **What returns under the law returns at every resolution `ε` with `0 ≤ ε`.** *A reading,
marked as one:* an observer at resolution `ε` cannot tell a chain that comes back within `ε`
from a return; the witness `Witness.coarse_returns` with `Witness.fine_not_returns` shows that
coming back within `ε` need not be returning. -/
theorem returns_chain_returns (refl : ∀ x, d x x = M.zero) {ε : V} (zero_le : M.le M.zero ε)
    {x : S} (returns : Law.Returns T x) : Branching.Returns (chainProcess M T d ε) x :=
  ⟨(), T x, law_step_chain refl zero_le (rfl : T x = T x),
   law_reach_chain refl zero_le ((law_returns_iff_reach T x).mp returns)⟩

/-- `returns_chain_returns` for a `QuasiDist`, whose triangle law is not used. -/
theorem quasi_returns_chain_returns (D : QuasiDist M S) {ε : V} (zero_le : M.le M.zero ε)
    {x : S} (returns : Law.Returns T x) : Branching.Returns (chainProcess M T D.d ε) x :=
  returns_chain_returns D.refl zero_le returns

/-! ### Exact below the least distance -/

/-- **Below the least distance a chain step is a step of the law.** Where `d x y ≤ ε` only when
`x = y`, `d x x = 0` and `0 ≤ ε`, the chain step from `x` to `y` at `ε` is `y = T x`. -/
theorem chain_step_iff_law (refl : ∀ x, d x x = M.zero) {ε : V}
    (exact : ∀ x y, M.le (d x y) ε → x = y) (zero_le : M.le M.zero ε) {x y : S} {a : Unit} :
    (chainProcess M T d ε).step x a y ↔ (Law.process T).step x a y :=
  ⟨fun step => Eq.symm (exact (T x) y step), law_step_chain refl zero_le⟩

/-- Below the least distance, reach by chains is reach under the law. -/
theorem chain_reach_iff_law (refl : ∀ x, d x x = M.zero) {ε : V}
    (exact : ∀ x y, M.le (d x y) ε → x = y) (zero_le : M.le M.zero ε) (x y : S) :
    Reach (chainProcess M T d ε) x y ↔ Reach (Law.process T) x y :=
  ⟨Reach.map (f := id) (fun _ _ _ step => (chain_step_iff_law refl exact zero_le).mp step),
   law_reach_chain refl zero_le⟩

variable [DecidableEq S] {all : List S} {leB : V → V → Bool}

/-- **Below the least distance the chain count is the law's split.** Where `d x y ≤ ε` only when
`x = y`, `d x x = 0` and `0 ≤ ε`, the number of listed configurations reached by `ε`-chains is the number
reached under `T` (`count_congr`, `reachB_eq`). So it never rises along `T` and falls exactly where
the configuration does not return under `T`: `ConleySplit.law_split`, by proof term. -/
theorem exact_law_split (every : ∀ x, x ∈ all) (decidesLe : ∀ a b, leB a b = true ↔ M.le a b)
    (refl : ∀ x, d x x = M.zero) {ε : V} (exact : ∀ x y, M.le (d x y) ε → x = y)
    (zero_le : M.le M.zero ε) :
    (∀ x, reachCount all (chainEdge T d leB ε) (T x) ≤ reachCount all (chainEdge T d leB ε) x) ∧
    ∀ x, (reachCount all (chainEdge T d leB ε) (T x) < reachCount all (chainEdge T d leB ε) x ↔
      ¬ Law.Returns T x) :=
  have same : ∀ z, reachCount all (chainEdge T d leB ε) z = reachCount all (lawEdge T) z :=
    fun z => count_congr (reachB_eq every (chainEdge_decides M T d decidesLe ε) (lawEdge_decides T)
      (chain_reach_iff_law refl exact zero_le) z) all
  ⟨fun x => Eq.mpr (congr (congrArg (· ≤ ·) (same (T x))) (same x)) ((law_split every).1 x),
   fun x => (Iff.of_eq (congr (congrArg (· < ·) (same (T x))) (same x))).trans ((law_split every).2 x)⟩

/-- **Below the least distance the chain code separates the law's components.** Under the
premises of `exact_law_split`, the code of what is reached by `ε`-chains is the code of what is
reached under `T`. So it never rises along `T`, falls exactly where the configuration does not
return under `T`, and is equal exactly where each reaches the other under `T`: the case of
`reach_separate` at `Law.process T`, with `law_returns_iff_reach`. -/
theorem exact_law_separate (every : ∀ x, x ∈ all) (decidesLe : ∀ a b, leB a b = true ↔ M.le a b)
    (refl : ∀ x, d x x = M.zero) {ε : V} (exact : ∀ x y, M.le (d x y) ε → x = y)
    (zero_le : M.le M.zero ε) :
    (∀ x, reachCode all (chainEdge T d leB ε) (T x) ≤ reachCode all (chainEdge T d leB ε) x) ∧
    (∀ x, (reachCode all (chainEdge T d leB ε) (T x) < reachCode all (chainEdge T d leB ε) x ↔
      ¬ Law.Returns T x)) ∧
    ∀ x y, (reachCode all (chainEdge T d leB ε) x = reachCode all (chainEdge T d leB ε) y ↔
      Reach (Law.process T) x y ∧ Reach (Law.process T) y x) :=
  have same : ∀ z, reachCode all (chainEdge T d leB ε) z = reachCode all (lawEdge T) z :=
    fun z => bits_congr (reachB_eq every (chainEdge_decides M T d decidesLe ε) (lawEdge_decides T)
      (chain_reach_iff_law refl exact zero_le) z) all
  match reach_separate (P := Law.process T) every (lawEdge_decides T) with
  | ⟨mono, strict, apart⟩ =>
    ⟨fun x => Eq.mpr (congr (congrArg (· ≤ ·) (same (T x))) (same x)) (mono x () (T x) rfl),
     fun x => (Iff.of_eq (congr (congrArg (· < ·) (same (T x))) (same x))).trans
       ((strict x () (T x) rfl).trans
         ⟨fun away returns => away ((law_returns_iff_reach T x).mp returns),
          fun never back => never ((law_returns_iff_reach T x).mpr back)⟩),
     fun x y => (Iff.of_eq (congr (congrArg (· = ·) (same x)) (same y))).trans (apart x y)⟩

/-- `exact_law_separate` for a `QuasiDist`, whose triangle law is not used. -/
theorem quasi_exact_law_separate (D : QuasiDist M S) (every : ∀ x, x ∈ all)
    (decidesLe : ∀ a b, leB a b = true ↔ M.le a b) {ε : V}
    (exact : ∀ x y, M.le (D.d x y) ε → x = y) (zero_le : M.le M.zero ε) :
    (∀ x, reachCode all (chainEdge T D.d leB ε) (T x) ≤ reachCode all (chainEdge T D.d leB ε) x) ∧
    (∀ x, (reachCode all (chainEdge T D.d leB ε) (T x) < reachCode all (chainEdge T D.d leB ε) x ↔
      ¬ Law.Returns T x)) ∧
    ∀ x y, (reachCode all (chainEdge T D.d leB ε) x = reachCode all (chainEdge T D.d leB ε) y ↔
      Reach (Law.process T) x y ∧ Reach (Law.process T) y x) :=
  exact_law_separate every decidesLe D.refl exact zero_le

end Chains

/-! ## Witness: three points on a line -/

namespace Witness

open ConleySplit.Merge3 (C)

/-- The distance between places `0, 1, 2` of a line, for `a, b, c`. -/
def dist : C → C → Nat
  | .a, .a => 0
  | .a, .b => 1
  | .a, .c => 2
  | .b, .a => 1
  | .b, .b => 0
  | .b, .c => 1
  | .c, .a => 2
  | .c, .b => 1
  | .c, .c => 0

/-- The line distance is a `QuasiDist` on the natural-number scale. -/
def line : QuasiDist natOrderedScale C where
  d := dist
  refl := fun x => match x with
    | .a => rfl
    | .b => rfl
    | .c => rfl
  tri := by
    intro x y z
    cases x <;> cases y <;> cases z <;> exact Nat.le_of_ble_eq_true rfl

/-- `a ↦ b ↦ c ↦ c`. -/
def next : C → C
  | .a => .b
  | .b => .c
  | .c => .c

theorem decidesLe (m n : Nat) : Nat.ble m n = true ↔ natOrderedScale.le m n :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-- **At the coarse resolution `1`, `a` returns**: `next a = b` is within `1` of `a`. -/
theorem coarse_returns : Branching.Returns (chainProcess natOrderedScale next line.d 1) .a :=
  ⟨(), .a, Nat.le_refl 1, Reach.refl _ _⟩

/-- **At the fine resolution `0`, `a` does not return** (decided by `branchReturnsB_iff`). -/
theorem fine_not_returns : ¬ Branching.Returns (chainProcess natOrderedScale next line.d 0) .a :=
  fun r => absurd ((branchReturnsB_iff Merge3.every (chainEdge_decides natOrderedScale next line.d decidesLe 0)).mpr r)
    (by decide)

/-- **Nor under the law.** If `a` returned under `next`, it would return by chains at `0`
(`quasi_returns_chain_returns`), against `fine_not_returns`. -/
theorem law_not_returns : ¬ Law.Returns next .a :=
  fun r => fine_not_returns (quasi_returns_chain_returns line (Nat.le_refl 0) r)

/-- **The line is exact at `0`**: distinct places are at least `1` apart. -/
theorem line_exact : ∀ x y : C, dist x y ≤ 0 → x = y := by
  intro x y h
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

/-- **The exact theorems, tested.** At `ε = 0`, where the line is exact (`line_exact`), the chain
count and the chain code both fall along `next` at `a`, because `a` does not return under `next`
(`exact_law_split`, `quasi_exact_law_separate`, with `law_not_returns`). -/
theorem exact_at_zero :
    reachCount Merge3.all (chainEdge next line.d Nat.ble 0) (next .a) <
        reachCount Merge3.all (chainEdge next line.d Nat.ble 0) .a ∧
      reachCode Merge3.all (chainEdge next line.d Nat.ble 0) (next .a) <
        reachCode Merge3.all (chainEdge next line.d Nat.ble 0) .a :=
  ⟨((exact_law_split Merge3.every decidesLe line.refl line_exact (Nat.le_refl 0)).2 .a).mpr
      law_not_returns,
   ((quasi_exact_law_separate line Merge3.every decidesLe line_exact (Nat.le_refl 0)).2.1 .a).mpr
      law_not_returns⟩

/-- The natural numbers with their order reversed: an ordered scale whose zero is not least. -/
def reversedScale : OrderedScale Nat where
  zero := 0
  add := Nat.add
  le := fun a b => b ≤ a
  le_refl := Nat.le_refl
  le_trans := fun h1 h2 => Nat.le_trans h2 h1
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_le_add := fun h1 h2 => Nat.add_le_add h1 h2

/-- **`0 ≤ ε` is needed in `law_step_chain`.** On `reversedScale`, with the line distance (where
`dist x x = 0`), zero is not below `1`, and the law's step from `a` to `b` is not a chain step at
`1`. -/
theorem zero_le_needed :
    (∀ x, dist x x = reversedScale.zero) ∧ ¬ reversedScale.le reversedScale.zero 1 ∧
      (Law.process next).step .a () .b ∧ ¬ (chainProcess reversedScale next dist 1).step .a () .b :=
  ⟨line.refl, (by decide : ¬ (1 : Nat) ≤ 0), rfl, (by decide : ¬ (1 : Nat) ≤ 0)⟩

/-- The codes at `1` are `(7, 6, 6)`: `b` and `c` are one component. At `0` they are
`(7, 6, 4)`: every configuration is its own component. -/
theorem codes :
    (reachCode Merge3.all (chainEdge next line.d Nat.ble 1) .a = 7 ∧
      reachCode Merge3.all (chainEdge next line.d Nat.ble 1) .b = 6 ∧
      reachCode Merge3.all (chainEdge next line.d Nat.ble 1) .c = 6) ∧
    (reachCode Merge3.all (chainEdge next line.d Nat.ble 0) .a = 7 ∧
      reachCode Merge3.all (chainEdge next line.d Nat.ble 0) .b = 6 ∧
      reachCode Merge3.all (chainEdge next line.d Nat.ble 0) .c = 4) := by decide

/-- At `1`, `b` and `c` reach each other by chains; at `0` they do not (`chain_separate`). -/
theorem merge_at_coarse :
    (Reach (chainProcess natOrderedScale next line.d 1) .b .c ∧ Reach (chainProcess natOrderedScale next line.d 1) .c .b) ∧
      ¬ (Reach (chainProcess natOrderedScale next line.d 0) .b .c ∧ Reach (chainProcess natOrderedScale next line.d 0) .c .b) :=
  ⟨((chain_separate Merge3.every decidesLe 1).2.2 .b .c).mp (codes.1.2.1.trans codes.1.2.2.symm),
   fun both => absurd (((chain_separate Merge3.every decidesLe 0).2.2 .b .c).mpr both)
     (fun h => (by decide : (6 : Nat) ≠ 4) (codes.2.2.1.symm.trans (h.trans codes.2.2.2)))⟩

/-- **The count does not separate.** Under `Merge3.next` (`a ↦ a`, `b ↦ a`, `c ↦ c`) the two
fixed configurations `a` and `c` each reach one listed configuration, so `reach_split`'s count is
`1` at both; their codes are `1` and `4`, and `b`'s is `3`. -/
theorem count_merges :
    reachCount Merge3.all (lawEdge Merge3.next) .a = reachCount Merge3.all (lawEdge Merge3.next) .c ∧
      reachCode Merge3.all (lawEdge Merge3.next) .a = 1 ∧
      reachCode Merge3.all (lawEdge Merge3.next) .b = 3 ∧
      reachCode Merge3.all (lawEdge Merge3.next) .c = 4 := by decide

end Witness

end ConleyResolution

end Becoming
