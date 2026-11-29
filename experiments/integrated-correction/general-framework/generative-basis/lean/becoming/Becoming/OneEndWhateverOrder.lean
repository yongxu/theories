import Becoming.OrderNormal
import Becoming.PlaceTransitionNets

/-!
# One end whatever the order

Newman's lemma: if rewriting is well founded and each one-step fork can rejoin,
any two finite paths from one start can rejoin. With decidable steps and a complete
finite list of possible successors at each state, every start has a unique irreducible
end. A strictly decreasing natural rank bounds the time any schedule needs to reach it.

On the WT Indian reading (§§B.15, E), Pāṇini's Aṣṭādhyāyī 1.4.2 and the Kāśikāvṛtti
ad loc. address competing rules by prescribing precedence. The split into distinct
irreducibles models the conflict where selecting one outcome requires a choice. In the
four-form example where the branches rejoin, either first rule yields the same outcome.
For the six stock `Triple` words, the independent block 201 → 120 rejoins the fork left by descending adjacent swaps.
In `rearranges_iff_same_normal_form`, endpoint uniqueness gives the → direction from exchanges to equal normal forms.
For the ← direction, stock `Rearranges.trans` and `Rearranges.symm` compose and reverse the witnessed exchange paths.
For the triangle with one sink, both legal firings commute whenever both are enabled.
The endpoint law applies at every marking, including the (2,2) example in the question
raised by the dynamics crosswalk (§ Self-organized criticality) and chapter 08 §8.
-/

namespace Becoming
namespace OneEndWhateverOrder

universe u
variable {X : Type u} {R : X → X → Prop}

/-- No step leaves this state. -/
def Irreducible (R : X → X → Prop) (x : X) : Prop := ∀ y, ¬ R x y

/-- Either branch of a single fork can reach one common state, in zero or more steps. -/
def LocallyJoinable (R : X → X → Prop) : Prop :=
  ∀ {x y z}, R x y → R x z → ∃ w, WithinClosure R y w ∧ WithinClosure R z w

/-- Newman's lemma. Well-founded steps and joinability of one-step forks give
joinability of every pair of finite paths from a common start. -/
theorem paths_join_of_joinable_forks (terminates : WellFounded (fun y x => R x y))
    (joins : LocallyJoinable R) {x y z : X} (xy : WithinClosure R x y)
    (xz : WithinClosure R x z) : ∃ w, WithinClosure R y w ∧ WithinClosure R z w := by
  -- Prove confluence throughout the descendants of the induction point.
  suffices all : ∀ root s : X, WithinClosure R root s → ∀ a b, WithinClosure R s a →
      WithinClosure R s b → ∃ w, WithinClosure R a w ∧ WithinClosure R b w from
    all x x (.refl x) y z xy xz
  intro root
  induction root using terminates.induction with
  | h root ih =>
    intro s rs a b sa sb
    rcases «所闭当且仅当同一或及».mp rs with rfl | tailPath
    · rcases «所闭当且仅当同一或及».mp sa with rfl | sa'
      · exact ⟨b, sb, .refl b⟩
      rcases «所闭当且仅当同一或及».mp sb with rfl | sb'
      · exact ⟨a, .refl a, sa⟩
      obtain ⟨p, sp, pa⟩ := «及当且仅当一步而所闭».mp sa'
      obtain ⟨q, sq, qb⟩ := «及当且仅当一步而所闭».mp sb'
      obtain ⟨c, pc, qc⟩ := joins sp sq
      obtain ⟨d, ad, cd⟩ := ih p sp p (.refl p) a c pa pc
      obtain ⟨e, be, ce⟩ := ih q sq q (.refl q) b c qb qc
      obtain ⟨w, dw, ew⟩ := ih p sp c pc d e cd ce
      exact ⟨w, ad.trans dw, be.trans ew⟩
    · obtain ⟨p, rp, ps⟩ := «及当且仅当一步而所闭».mp tailPath
      exact ih p rp s ps a b sa sb

private theorem terminating_of_rank (rank : X → Nat)
    (lowers : ∀ {x y}, R x y → rank y < rank x) : WellFounded (fun y x => R x y) :=
  Subrelation.wf (fun {_ _} step => lowers step) (measure rank).wf

private theorem reached_from_irreducible {x y : X} (stop : Irreducible R x)
    (path : WithinClosure R x y) : y = x :=
  path (fun t => t = x) (fun _ _ same step => (stop _ (same ▸ step)).elim) rfl

/-- Finite successor search in a well-founded system reaches an irreducible state. -/
theorem reaches_irreducible (choices : X → List X) (covers : ∀ {x y}, R x y → y ∈ choices x)
    [DecidableRel R] (terminates : WellFounded (fun y x => R x y)) (x : X) :
    ∃ z, WithinClosure R x z ∧ Irreducible R z := by
  induction x using terminates.induction with
  | h s ih =>
    cases h : (choices s).find? (fun y => decide (R s y)) with
    | none =>
      exact ⟨s, .refl s, fun y step => Bool.noConfusion
        ((decide_eq_true step).symm.trans (ListTests.find_none_iff.mp h y (covers step)))⟩
    | some t =>
      have step := of_decide_eq_true (ListTests.find_some (p := fun y : X => decide (R s y)) h)
      obtain ⟨z, tz, stop⟩ := ih t step
      exact ⟨z, (WithinClosure.of_rel step).trans tz, stop⟩

/-- A fork can rejoin exactly when the branches admit a common final outcome.
This equivalence assumes termination and successor search, even if other forks diverge. -/
theorem joinable_iff_common_end (choices : X → List X) (covers : ∀ {x y}, R x y → y ∈ choices x)
    [DecidableRel R] (terminates : WellFounded (fun y x => R x y)) (a b : X) :
    (∃ w, WithinClosure R a w ∧ WithinClosure R b w) ↔
      ∃ z, WithinClosure R a z ∧ WithinClosure R b z ∧ Irreducible R z := by
  constructor
  · rintro ⟨w, aw, bw⟩
    obtain ⟨z, wz, stop⟩ := reaches_irreducible choices covers terminates w
    exact ⟨z, aw.trans wz, bw.trans wz, stop⟩
  · rintro ⟨z, az, bz, _⟩
    exact ⟨z, az, bz⟩

/-- Each start has a reachable irreducible end, and every maximal finite derivation
ends there. `[DecidableRel R]` decides steps globally for every pair. Search scans each state's candidate list. -/
theorem one_end_of_joinable_forks (choices : X → List X) (covers : ∀ {x y}, R x y → y ∈ choices x)
    [DecidableRel R] (terminates : WellFounded (fun y x => R x y)) (joins : LocallyJoinable R) (x : X) :
    ∃ z, WithinClosure R x z ∧ Irreducible R z ∧
      ∀ y, WithinClosure R x y → Irreducible R y → y = z := by
  obtain ⟨z, xz, stop⟩ := reaches_irreducible choices covers terminates x
  refine ⟨z, xz, stop, ?_⟩
  intro y xy stopY
  obtain ⟨w, yw, zw⟩ := paths_join_of_joinable_forks terminates joins xy xz
  exact (reached_from_irreducible stopY yw).symm.trans (reached_from_irreducible stop zw)

/-- A schedule makes a legal move at every tick with an available step. A stopped
schedule repeats its last state. This permits choices that depend on the whole past. -/
def TakesAvailable (R : X → X → Prop) (course : Nat → X) : Prop :=
  ∀ n, R (course n) (course (n + 1)) ∨
    (Irreducible R (course n) ∧ course (n + 1) = course n)

/-- Every schedule from the start occupies its unique end at every time at least
the starting rank. -/
theorem schedules_agree_by_rank (choices : X → List X) (covers : ∀ {x y}, R x y → y ∈ choices x)
    [DecidableRel R] (rank : X → Nat) (lowers : ∀ {x y}, R x y → rank y < rank x)
    (joins : LocallyJoinable R) (x : X) :
    ∃ z, WithinClosure R x z ∧ Irreducible R z ∧ ∀ course : Nat → X,
      course 0 = x → TakesAvailable R course → ∀ n, rank x ≤ n → course n = z := by
  obtain ⟨z, xz, stop, unique⟩ := one_end_of_joinable_forks choices covers (terminating_of_rank rank @lowers) joins x
  refine ⟨z, xz, stop, ?_⟩
  intro course start follows n deadline
  subst x
  have track (k : Nat) : WithinClosure R (course 0) (course k) ∧
      (Irreducible R (course k) ∨ rank (course k) + k ≤ rank (course 0)) := by
    induction k with
    | zero => exact ⟨.refl _, .inr (Nat.le_refl _)⟩
    | succ k ih =>
      obtain ⟨path, budget⟩ := ih
      rcases follows k with step | ⟨halt, same⟩
      · refine ⟨path.trans (.of_rel step), ?_⟩
        rcases budget with halt | le
        · exact (halt _ step).elim
        · exact .inr (calc
            rank (course (k+1)) + (k+1) = (rank (course (k+1))).succ + k :=
              (Nat.succ_add (rank (course (k+1))) k).symm
            _ ≤ rank (course k) + k := Nat.add_le_add_right (lowers step) k
            _ ≤ rank (course 0) := le)
      · exact same.symm ▸ ⟨path, Or.inl halt⟩
  obtain ⟨path, halt | budget⟩ := track n
  · exact unique _ path halt
  · have zero : rank (course n) ≤ 0 := le_of_add_le_add_right n
          (show rank (course n) + n ≤ 0 + n from (Nat.zero_add n).symm ▸ Nat.le_trans budget deadline)
    exact unique _ path fun _ step => Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (lowers step) zero)

section ExchangeCatalogue

variable {n S m : Nat} {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool}
variable {π σ : Fin n → Nat → Nat}

/-- A block of allowed adjacent exchanges reaches an earlier entry in the catalogue. -/
def EarlierRearrangement (joined : Nat → Nat → Prop) (S m : Nat) (π σ : Fin n → Nat → Nat)
    (x y : Fin n) : Prop :=
  y.val < x.val ∧ Rearranges joined S m (π x) (σ x) (π y)

/-- With symmetric joining and decided apartness, a fork of descending exchange blocks
rejoins at the earlier target in at most one more block per branch. The terminal entry
has the least catalogue index in its exchange class. The catalogue may omit the
lexicographic normal form. The proof uses the stock normal-form criterion to decide equivalence. -/
theorem one_end_of_earlier_rearrangements
    (symm : ∀ a b, joined a b → joined b a) (decides : DecidesApart joined S m apart)
    (reindex : ∀ x, Reindexes S m (π x) (σ x))
    (states : List (Fin n)) (covers : ∀ x, x ∈ states) (start : Fin n) :
    ∃ z, WithinClosure (EarlierRearrangement joined S m π σ) start z ∧
      Irreducible (EarlierRearrangement joined S m π σ) z ∧
      Rearranges joined S m (π start) (σ start) (π z) ∧
      (∀ j, Rearranges joined S m (π start) (σ start) (π j) → z.val ≤ j.val) ∧
      ∀ y, WithinClosure (EarlierRearrangement joined S m π σ) start y →
        Irreducible (EarlierRearrangement joined S m π σ) y → y = z := by
  let word (x : Fin n) := normalForm apart S m (π x) (σ x)
  have same (x y : Fin n) : Rearranges joined S m (π x) (σ x) (π y) ↔
      ∀ i, S ≤ i → i < S + m → word x i = word y i :=
    normalForm_iff symm decides (reindex x) (reindex y)
  letI : DecidableRel (EarlierRearrangement joined S m π σ) := fun x y =>
    letI : Decidable (Rearranges joined S m (π x) (σ x) (π y)) :=
      decidable_of_iff (agreeFrom (word x) (word y) S m = true)
        ((agreeFrom_iff S m).trans (same x y).symm)
    inferInstanceAs (Decidable (y.val < x.val ∧ Rearranges joined S m (π x) (σ x) (π y)))
  have joins : LocallyJoinable (EarlierRearrangement joined S m π σ) := by
    intro x y z xy xz
    have wy := (same x y).mp xy.2
    have wz := (same x z).mp xz.2
    rcases Nat.lt_trichotomy y.val z.val with lt | eq | gt
    · exact ⟨y, .refl y, .of_rel ⟨lt, (same z y).mpr fun i hi hi' =>
        (wz i hi hi').symm.trans (wy i hi hi')⟩⟩
    · cases Fin.ext eq
      exact ⟨y, .refl y, .refl y⟩
    · exact ⟨z, .of_rel ⟨gt, (same y z).mpr fun i hi hi' =>
        (wy i hi hi').symm.trans (wz i hi hi')⟩, .refl z⟩
  obtain ⟨z, path, stop, unique⟩ := one_end_of_joinable_forks (R := EarlierRearrangement joined S m π σ)
    (fun _ => states) (fun {_ y} _ => covers y) (terminating_of_rank Fin.val (fun {_ _} h => h.1)) joins start
  have words : ∀ i, S ≤ i → i < S + m → word start i = word z i :=
    path (fun y => ∀ i, S ≤ i → i < S + m → word start i = word y i)
      (fun x y prev step i hi hi' => (prev i hi hi').trans ((same x y).mp step.2 i hi hi'))
      (fun _ _ _ => rfl)
  refine ⟨z, path, stop, (same start z).mpr words, ?_, unique⟩
  intro j equivalent
  apply Nat.le_of_not_lt
  intro earlier
  exact stop j ⟨earlier, (same z j).mpr fun i hi hi' =>
    (words i hi hi').symm.trans ((same start j).mp equivalent i hi hi')⟩

end ExchangeCatalogue

-- Give the four example positions directly, without modular numeral conversion.
local instance : OfNat (Fin 4) 0 := ⟨⟨0, by decide⟩⟩
local instance : OfNat (Fin 4) 1 := ⟨⟨1, by decide⟩⟩
local instance : OfNat (Fin 4) 2 := ⟨⟨2, by decide⟩⟩
local instance : OfNat (Fin 4) 3 := ⟨⟨3, by decide⟩⟩

namespace CompetingRules

/-- A form can be rewritten to its predecessor. At form 3 a competing rule can
also produce form 0 directly. -/
abbrev Step (x y : Fin 4) : Prop := y.val + 1 = x.val ∨ (x = 3 ∧ y = 0)

/-- The two rules at form 3 lead to 2 and 0. Every maximal derivation from 3
ends at 0, so precedence makes no difference to the outcome. The contrasting
conflict in Pāṇini, Aṣṭādhyāyī 1.4.2 (Kāśikāvṛtti ad loc., WT Indian reading §§B.15, E)
is represented by the unjoinable fork in `Walls.decreasing_fork_has_two_ends`. -/
theorem both_rules_end_at_zero :
    Step 3 2 ∧ Step 3 0 ∧ Irreducible Step 0 ∧
      ∀ y, WithinClosure Step 3 y → Irreducible Step y → y = 0 := by
  have down (a b : Fin 4) (h : Step a b) : b.val < a.val :=
    (by decide : ∀ a b : Fin 4, Step a b → b.val < a.val) a b h
  have toZero (x : Fin 4) : WithinClosure Step x 0 := by
    have cases4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    rcases cases4 x with rfl | rfl | rfl | rfl
    · exact .refl 0
    · exact .of_rel (by decide)
    · exact (WithinClosure.of_rel (rel := Step) (g := 1) (by decide)).trans (.of_rel (by decide))
    · exact .of_rel (by decide)
  have joins : LocallyJoinable Step := fun {_ y z} _ _ => ⟨0, toZero y, toZero z⟩
  have listed : ∀ a : Fin 4, a ∈ ([0,1,2,3] : List (Fin 4)) := by
    letI (a : Fin 4) : Decidable (a ∈ ([0,1,2,3] : List (Fin 4))) := decideMem a _
    decide
  obtain ⟨_, _, _, unique⟩ := one_end_of_joinable_forks (fun _ => _) (fun {x y} _ => listed y)
    (terminating_of_rank Fin.val (fun {a b} => down a b)) joins 3
  have stop : ∀ y, ¬ Step 0 y := by decide
  exact ⟨by decide, by decide, stop, fun y path halt =>
    (unique y path halt).trans (unique 0 (toZero 3) stop).symm⟩

end CompetingRules

namespace ThreeExchanges

/-- The six chronological words for the stock `Triple`, whose events 0 and 2 are joined. -/
inductive Word where
  | w012 | w021 | w102 | w120 | w201 | w210
  deriving DecidableEq
open Word

private def fromIdentity : Word → List Nat
  | w012 => [] | w021 => [1] | w102 => [0]
  | w120 => [0,1] | w201 => [1,0] | w210 => [1,0,1]

def pos (x : Word) := place (fromIdentity x)
def inv (x : Word) := origin (fromIdentity x)

private theorem three {i : Nat} (h : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  match i, h with
  | 0, _ => .inl rfl | 1, _ => .inr (.inl rfl) | 2, _ => .inr (.inr rfl)
  | k+3, hk => (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk).elim

private def adjacentAt (x y : Word) (t : Nat) : Bool :=
  decide (inv x (t+1) < inv x t) && Triple.apart (inv x t) (inv x (t+1)) &&
    (swapAt t (pos x 0) == pos y 0) && (swapAt t (pos x 1) == pos y 1) &&
    (swapAt t (pos x 2) == pos y 2)

abbrev AdjacentDescent (x y : Word) := (adjacentAt x y 0 || adjacentAt x y 1) = true

/-- In the stock `Triple`, orienting single independent swaps by decreasing the word
leaves two distinct irreducible orders after the two available swaps at 210. -/
theorem adjacent_descent_has_two_ends :
    AdjacentDescent w210 w120 ∧ AdjacentDescent w210 w201 ∧
    Irreducible AdjacentDescent w120 ∧ Irreducible AdjacentDescent w201 ∧ w120 ≠ w201 :=
  ⟨rfl, rfl, fun y => by cases y <;> decide, fun y => by cases y <;> decide, by decide⟩

private def wordRow (y : Word) (a012 a021 a102 a120 a201 a210 : List Nat) : List Nat :=
  match y with
  | w012 => a012
  | w021 => a021
  | w102 => a102
  | w120 => a120
  | w201 => a201
  | w210 => a210

/-- The entry in row x, column y lists the independent swaps taking x to y.
At 201 the rotation moves its 1 across 0 and 2. All five blocks lower the
word lexicographically, including this block whose first adjacent swap raises it. -/
def block (x y : Word) : List Nat := wordRow x
  []                           -- 012
  (wordRow y [1] [] [] []    []  []) -- 021 → 012
  (wordRow y [0] [] [] []    []  []) -- 102 → 012
  []                           -- 120
  (wordRow y []  [] [] [1,0] []  []) -- 201 → 120
  (wordRow y []  [] [] [0]   [1] []) -- 210 → 120 or 201

abbrev Step (x y : Word) := (block x y).isEmpty = false

/-- Each oriented move has a witness in the stock relation, namely its listed block
of independent adjacent swaps inside the three positions. -/
theorem step_rearranges {x y : Word} (h : Step x y) :
    Rearranges Triple.joined 0 3 (pos x) (inv x) (pos y) := by
  refine ⟨block x y, ?_, ?_, ?_⟩
  · cases x <;> cases y <;> dsimp only [block, wordRow, EachStep] <;> decide
  · cases x <;> cases y <;> dsimp only [block, wordRow, Commutes, Triple.joined] <;> decide
  · intro i _ hi
    rcases three hi with rfl | rfl | rfl <;> cases x <;> cases y <;>
      first | rfl | exact Bool.noConfusion h

private def rank : Word → Nat
  | w012 => 0 | w021 => 1 | w102 => 2 | w120 => 3 | w201 => 4 | w210 => 5

private def form (x : Word) := normalForm Triple.apart 0 3 (pos x) (inv x)

private def stockEnd (x : Word) : Word :=
  match form x 0 with
  | 0 => if form x 1 = 1 then w012 else w021
  | 1 => if form x 1 = 0 then w102 else w201
  | _ + 2 => if form x 1 = 0 then w120 else w210

private theorem form_at (x : Word) {i : Nat} (hi : i < 3) : form x i = pos (stockEnd x) i := by
  rcases three hi with rfl | rfl | rfl <;> cases x <;> rfl

private theorem reaches_stock_end (x : Word) : WithinClosure Step x (stockEnd x) := by
  cases x <;> first | exact .refl _ | exact .of_rel rfl

private theorem stock_end_stops (x : Word) : Irreducible Step (stockEnd x) := by
  intro y
  cases x <;> cases y <;> decide

private theorem joins : LocallyJoinable Step := by
  intro x y z xy xz
  cases x <;> cases y <;> first | exact Bool.noConfusion xy | (
    cases z <;> first | exact Bool.noConfusion xz | exact ⟨_, .refl _, .refl _⟩ |
      exact ⟨_, .refl _, .of_rel rfl⟩ | exact ⟨_, .of_rel rfl, .refl _⟩)

private theorem ends_agree_on_path {x y : Word} (path : WithinClosure Step x y) :
    stockEnd x = stockEnd y := by
  let choices (_ : Word) : List Word := [w012,w021,w102,w120,w201,w210]
  have covers {a b : Word} (_ : Step a b) : b ∈ choices a := by
    letI (v : Word) (vs : List Word) : Decidable (v ∈ vs) := decideMem v vs
    cases b <;> decide
  have down {a b : Word} (h : Step a b) : rank b < rank a := by
    cases a <;> cases b <;> first | exact Bool.noConfusion h | decide
  obtain ⟨_, _, _, unique⟩ :=
    one_end_of_joinable_forks choices covers (terminating_of_rank rank down) joins x
  exact (unique _ (reaches_stock_end x) (stock_end_stops x)).trans
    (unique _ (path.trans (reaches_stock_end y)) (stock_end_stops y)).symm

private def hub : Word → Word
  | w012 | w021 | w102 => w012
  | w120 | w201 | w210 => w210

private theorem ends_agree_at_hub (x : Word) : stockEnd x = stockEnd (hub x) := by
  have connected : WithinClosure Step x (hub x) ∨ WithinClosure Step (hub x) x := by
    cases x <;> first | exact .inl (.refl _) | exact .inl (.of_rel rfl) | exact .inr (.of_rel rfl)
  exact connected.elim ends_agree_on_path (fun h => (ends_agree_on_path h).symm)

/-- An instance of `normalForm_agree` for all six arrangements of the stock `Triple`.
Preserving the order of its joined pair puts the two inputs in one connected component
of the oriented moves. Uniqueness of their irreducible end identifies the computed forms. -/
theorem normal_forms_agree_of_orients (x y : Word) (h : Orients Triple.joined 0 3 (pos x) (pos y))
    {i : Nat} (hi : i < 3) :
    normalForm Triple.apart 0 3 (pos x) (inv x) i = normalForm Triple.apart 0 3 (pos y) (inv y) i := by
  have same : hub x = hub y := by
    cases x <;> cases y <;> first | rfl |
      exact absurd (h 0 2 (by decide) (by decide) (by decide) (by decide) rfl (by decide)) (by decide) |
      exact absurd (h 2 0 (by decide) (by decide) (by decide) (by decide) rfl (by decide)) (by decide)
  have endEq := (ends_agree_at_hub x).trans ((congrArg stockEnd same).trans (ends_agree_at_hub y).symm)
  exact (form_at x hi).trans ((congrArg (fun w => pos w i) endEq).trans (form_at y hi).symm)

/-- For the six arrangements of the stock Triple, independent exchanges connect two words
exactly when their stock normal forms agree on the three positions. -/
theorem rearranges_iff_same_normal_form (x y : Word) :
    Rearranges Triple.joined 0 3 (pos x) (inv x) (pos y) ↔
      ∀ i, 0 ≤ i → i < 3 →
        normalForm Triple.apart 0 3 (pos x) (inv x) i =
        normalForm Triple.apart 0 3 (pos y) (inv y) i := by
  have ri (a : Word) : Reindexes 0 3 (pos a) (inv a) := by
    apply reindexes_of_within
    cases a <;> dsimp only [fromIdentity, EachStep] <;> decide
  have reaches (a : Word) : Rearranges Triple.joined 0 3 (pos a) (inv a) (pos (stockEnd a)) :=
    reaches_stock_end a (fun w => Rearranges Triple.joined 0 3 (pos a) (inv a) (pos w))
      (fun b c ab bc => Rearranges.trans Triple.symm (ri a) (ri b) (ri c) ab (step_rearranges bc))
      ((rearranges_iff Triple.symm (ri a) (ri a)).mpr (Orients.refl _))
  constructor
  · exact fun re i _ hi => normal_forms_agree_of_orients x y (re.orients (ri x)) hi
  · intro same
    change ∀ i, 0 ≤ i → i < 3 → form x i = form y i at same
    have ends : stockEnd x = stockEnd y := by
      unfold stockEnd
      rw [same 0 (by decide) (by decide), same 1 (by decide) (by decide)]
    have back := Rearranges.symm Triple.symm (ri y) (ri (stockEnd y)) (reaches y)
    exact Rearranges.trans Triple.symm (ri x) (ri (stockEnd y)) (ri y)
      (ends ▸ reaches x) back

end ThreeExchanges

/-- In the undirected triangle with one sink, a live vertex pays one chip to its
neighbour and one to the sink. Only the two live counts need to be stored. -/
def triangleNet : Net Bool Bool :=
  ⟨fun vertex place => if vertex = place then 2 else 0,
   fun vertex place => if vertex = place then 0 else 1⟩

/-- All legal singleton firings. The two inequalities are the enabling test at
the two live places of the net; the sink never fires. -/
def triangleFirings (q : Nat × Nat) : List (Nat × Nat) :=
  let chips : Bool → Nat := fun p => if p then q.2 else q.1
  [false, true].filterMap fun f =>
    if triangleNet.consumes [f] false ≤ q.1 ∧ triangleNet.consumes [f] true ≤ q.2 then
      some (triangleNet.fire [f] chips false, triangleNet.fire [f] chips true)
    else none

/-- The four reachable markings from (2,2), computed on this sink triangle.
Chapter 08 §8 credits Björner, Lovász and Shor (1991) for the wider chip-firing question. -/
theorem triangle_firings_from_two_two :
    triangleFirings (2, 2) = [(0, 3), (3, 0)] ∧
    triangleFirings (0, 3) = [(1, 1)] ∧ triangleFirings (3, 0) = [(1, 1)] ∧
    triangleFirings (1, 1) = [] := by decide

abbrev TriangleStep (x y : Nat × Nat) := y ∈ triangleFirings x

private def guardedCons {α : Type} (p : Prop) [Decidable p] (a : α) (xs : List α) :=
  match (if p then some a else none) with
  | none => xs
  | some b => b :: xs

private theorem mem_guardedCons {α : Type} {p : Prop} [Decidable p] {a z : α} {xs : List α} :
    z ∈ guardedCons p a xs ↔ (p ∧ z = a) ∨ z ∈ xs := by
  unfold guardedCons
  by_cases h : p
  · rw [if_pos h]
    exact ListTests.mem_cons_iff.trans ⟨fun k => k.elim (fun e => .inl ⟨h,e⟩) .inr,
      fun k => k.elim (fun v => .inl v.2) .inr⟩
  · rw [if_neg h]
    exact ⟨Or.inr, fun k => k.elim (fun v => (h v.1).elim) id⟩

private theorem triangle_step_iff (l r : Nat) (q : Nat × Nat) :
    TriangleStep (l,r) q ↔ (2 ≤ l ∧ q = (l-2,r+1)) ∨ (2 ≤ r ∧ q = (l+1,r-2)) := by
  change q ∈ guardedCons (2 ≤ l ∧ 0 ≤ r) (l-2,r+1)
    (guardedCons (0 ≤ l ∧ 2 ≤ r) (l+1,r-2) []) ↔ _
  constructor
  · intro m
    rcases mem_guardedCons.mp m with ⟨h,e⟩ | rest
    · exact .inl ⟨h.1,e⟩
    · rcases mem_guardedCons.mp rest with ⟨h,e⟩ | nil
      · exact .inr ⟨h.2,e⟩
      · exact (ListTests.not_mem_nil nil).elim
  · rintro (⟨h,e⟩ | ⟨h,e⟩)
    · exact mem_guardedCons.mpr (.inl ⟨⟨h,Nat.zero_le _⟩,e⟩)
    · exact mem_guardedCons.mpr (.inr (mem_guardedCons.mpr (.inl ⟨⟨Nat.zero_le _,h⟩,e⟩)))

/-- Each legal firing sends exactly one live chip to the sink. -/
theorem triangle_firing_loses_one {x y} (step : TriangleStep x y) :
    y.1 + y.2 + 1 = x.1 + x.2 := by
  obtain ⟨l,r⟩ := x
  rcases (triangle_step_iff l r y).mp step with ⟨hl,rfl⟩ | ⟨hr,rfl⟩
  · obtain ⟨a,rfl⟩ := exists_add_of_le hl
    exact Nat.add_right_comm a r 2
  · obtain ⟨b,rfl⟩ := exists_add_of_le hr
    exact congrArg Nat.succ (Nat.succ_add l b)

/-- If both vertices can fire, firing the other one next gives (l−1,r−1) in either order. -/
theorem triangle_opposite_firings {l r : Nat} (hl : 2 ≤ l) (hr : 2 ≤ r) :
    TriangleStep (l-2,r+1) (l-1,r-1) ∧ TriangleStep (l+1,r-2) (l-1,r-1) := by
  obtain ⟨a,rfl⟩ := exists_add_of_le hl
  obtain ⟨b,rfl⟩ := exists_add_of_le hr
  exact ⟨(triangle_step_iff _ _ _).mpr (.inr ⟨Nat.le_trans hr (Nat.le_succ _),rfl⟩),
         (triangle_step_iff _ _ _).mpr (.inl ⟨Nat.le_trans hl (Nat.le_succ _),rfl⟩)⟩

/-- At every marking of the sink triangle, all one-firing forks rejoin. -/
theorem triangle_forks_join : LocallyJoinable TriangleStep := by
  intro x y z hy hz
  obtain ⟨l,r⟩ := x
  rcases (triangle_step_iff l r y).mp hy with ⟨hl,rfl⟩ | ⟨hr,rfl⟩
  · rcases (triangle_step_iff l r z).mp hz with ⟨_,rfl⟩ | ⟨hr,rfl⟩
    · exact ⟨_, .refl _, .refl _⟩
    · have d := triangle_opposite_firings hl hr
      exact ⟨_, .of_rel d.1, .of_rel d.2⟩
  · rcases (triangle_step_iff l r z).mp hz with ⟨hl,rfl⟩ | ⟨_,rfl⟩
    · have d := triangle_opposite_firings hl hr
      exact ⟨_, .of_rel d.2, .of_rel d.1⟩
    · exact ⟨_, .refl _, .refl _⟩

/-- Every initial marking of this triangle has a unique reachable stable marking. -/
theorem triangle_has_one_end (x : Nat × Nat) :
    ∃ z, WithinClosure TriangleStep x z ∧ Irreducible TriangleStep z ∧
      ∀ y, WithinClosure TriangleStep x y → Irreducible TriangleStep y → y = z := by
  letI : DecidableRel TriangleStep := fun a b => decideMem b (triangleFirings a)
  exact one_end_of_joinable_forks triangleFirings (fun step => step)
    (terminating_of_rank (fun q => q.1 + q.2) (fun step => Nat.le_of_eq (triangle_firing_loses_one step)))
    triangle_forks_join x

/-- From (2,2), the general endpoint law identifies (1,1) as the unique stable outcome. -/
theorem triangle_irreducible_end_iff (q : Nat × Nat) :
    WithinClosure TriangleStep (2,2) q ∧ Irreducible TriangleStep q ↔ q = (1,1) := by
  obtain ⟨_, _, _, unique⟩ := triangle_has_one_end (2,2)
  obtain ⟨first, left, _, last⟩ := triangle_firings_from_two_two
  have endpoint : WithinClosure TriangleStep (2,2) (1,1) ∧ Irreducible TriangleStep (1,1) := by
    have step₁ : (0,3) ∈ triangleFirings (2,2) := first.symm ▸ List.Mem.head _
    have step₂ : (1,1) ∈ triangleFirings (0,3) := left.symm ▸ List.Mem.head _
    exact ⟨(WithinClosure.of_rel (rel := TriangleStep) step₁).trans (.of_rel step₂),
      fun y => show ¬ y ∈ triangleFirings (1,1) from last.symm ▸ ListTests.not_mem_nil⟩
  exact ⟨fun ⟨path, stop⟩ => (unique q path stop).trans (unique _ endpoint.1 endpoint.2).symm,
    fun eq => eq.symm ▸ endpoint⟩

namespace Walls

/-- At the root, either of two different sinks may be chosen immediately. -/
abbrev splitStep (x y : Fin 4) : Prop := x = 0 ∧ (y = 2 ∨ y = 3)

/-- A strictly decreasing rank permits two terminal results when the fork fails to rejoin.
This models the need to prescribe one outcome in the vipratiṣedha reading of Pāṇini,
Aṣṭādhyāyī 1.4.2, and the Kāśikāvṛtti ad loc. (WT Indian reading §B.15). -/
theorem decreasing_fork_has_two_ends :
    (∀ x y, splitStep x y → (if y = 0 then 1 else 0) < (if x = 0 then 1 else 0)) ∧
    ¬ LocallyJoinable splitStep ∧
    WithinClosure splitStep 0 2 ∧ WithinClosure splitStep 0 3 ∧
    Irreducible splitStep 2 ∧ Irreducible splitStep 3 ∧ (2 : Fin 4) ≠ 3 := by
  have left : splitStep 0 2 := by decide
  have right : splitStep 0 3 := by decide
  have stop₂ : ∀ y, ¬ splitStep 2 y := by decide
  have stop₃ : ∀ y, ¬ splitStep 3 y := by decide
  have apart : (2 : Fin 4) ≠ 3 := by decide
  refine ⟨by decide, ?_, .of_rel left, .of_rel right, stop₂, stop₃, apart⟩
  intro joins
  obtain ⟨_, a, b⟩ := joins left right
  exact apart ((reached_from_irreducible stop₂ a).symm.trans (reached_from_irreducible stop₃ b))

/-- The cycle 0 → 1 → 0 has separate exits 0 → 2 and 1 → 3. -/
abbrev cycleStep (x y : Fin 4) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ (y = 0 ∨ y = 3))

/-- Every one-step fork rejoins, yet the cycle can repeat and its two exits lead to different sinks. -/
theorem locally_joinable_cycle_has_two_ends :
    LocallyJoinable cycleStep ∧ cycleStep 0 1 ∧ cycleStep 1 0 ∧
    (¬ ∃ rank : Fin 4 → Nat, ∀ x y, cycleStep x y → rank y < rank x) ∧
    WithinClosure cycleStep 0 2 ∧ WithinClosure cycleStep 0 3 ∧
    Irreducible cycleStep 2 ∧ Irreducible cycleStep 3 ∧ (2 : Fin 4) ≠ 3 := by
  have f : cycleStep 0 1 := by decide
  have b : cycleStep 1 0 := by decide
  have exit₂ : cycleStep 0 2 := by decide
  have exit₃ : cycleStep 1 3 := by decide
  have path₂ := (WithinClosure.of_rel b).trans (WithinClosure.of_rel exit₂)
  have path₃ := (WithinClosure.of_rel f).trans (WithinClosure.of_rel exit₃)
  have forks : ∀ x y z, cycleStep x y → cycleStep x z →
      y = z ∨ (y = 1 ∧ z = 2) ∨ (y = 2 ∧ z = 1) ∨
      (y = 0 ∧ z = 3) ∨ (y = 3 ∧ z = 0) := by decide
  refine ⟨?_, f, b, ?_, .of_rel exit₂, path₃, ?_, ?_, by decide⟩
  · intro x y z hy hz
    rcases forks x y z hy hz with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, .refl _, .refl _⟩
    · exact ⟨_, path₂, .refl _⟩
    · exact ⟨_, .refl _, path₂⟩
    · exact ⟨_, path₃, .refl _⟩
    · exact ⟨_, .refl _, path₃⟩
  · exact fun ⟨_, drops⟩ => Nat.lt_asymm (drops 0 1 f) (drops 1 0 b)
  · exact (by decide : ∀ y, ¬ cycleStep 2 y)
  · exact (by decide : ∀ y, ¬ cycleStep 3 y)

end Walls

end OneEndWhateverOrder
end Becoming
