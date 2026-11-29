/-!
# Arrow's theorem for weak orders

For a finite nonempty electorate, suppose equality of alternatives is decidable and three
distinct alternatives are given. Every profile of decidable complete transitive weak orders
has a social order of the same kind. If unanimous strict preferences prevail (Pareto) and each
social comparison depends only on the voters' comparisons of that pair (IIA), one voter prevails
on every pair they rank strictly. A lexicographic rule meets both conditions and lets the second
voter settle a pair tied by the first (`lex_laws`, `lex_tie`).

The proof contracts a decisive coalition. Insert a third alternative into each ballot to extend
one victory on a polarized pair to arbitrary pairs, including profiles with indifferent voters.
A three-bloc profile then splits a decisive coalition into two parts, one of which is decisive.
Splitting off the last voter of a prefix gives the finite descent.

Two alternatives admit majority even with ties. Three alternatives also admit majority on the
ballots ABC and BAC. Constant indifference loses Pareto, Borda loses IIA, and projecting to one
voter meets both. In the neighbouring `JudgingTogether.majority_cycle`, strict pairwise
majorities cycle, so the social comparison fails transitivity. The usual infinite-electorate
counterexample requires a free ultrafilter, whose existence lies outside the zero-axiom core.

The kernel's `Becoming.Kernel.Enriched.total_refutes_crossed_relations`, `monotone_scalar_collapse`
and `monotone_aggregator_clone_dominates` are sibling results about context preservation or clone
dominance. Arrow compares profiles agreeing on one pair. Their proofs are separate.
-/

namespace Becoming.ArrowAggregation

structure WO (A : Type) where
  ge : A → A → Prop
  dec : DecidableRel ge
  total : ∀ x y, ge x y ∨ ge y x
  trans : ∀ {x y z}, ge x y → ge y z → ge x z

attribute [instance] WO.dec

variable {A V B : Type}

/-- Higher natural scores rank first. -/
def ranked (s : A → Nat) : WO A where
  ge x y := s y ≤ s x
  dec _ _ := inferInstance
  total x y := Nat.le_total (s y) (s x)
  trans h k := Nat.le_trans k h

def view (r : WO A) (x y : A) : Ordering :=
  if r.ge y x then (if r.ge x y then .eq else .lt) else .gt

def Strict (r : WO A) (x y : A) := ¬ r.ge y x

theorem view_gt (r : WO A) (x y : A) : view r x y = .gt ↔ Strict r x y := by
  unfold view Strict
  by_cases h : r.ge y x
  · rw [if_pos h]
    split <;> exact ⟨(fun e => nomatch e), fun f => False.elim (f h)⟩
  · rw [if_neg h]
    exact ⟨fun _ => h, fun _ => rfl⟩

theorem view_lt (r : WO A) (x y : A) : view r x y = .lt ↔ Strict r y x := by
  unfold view Strict
  by_cases h : r.ge y x
  · rw [if_pos h]
    split
    next k => exact ⟨(fun e => nomatch e), fun f => False.elim (f k)⟩
    next k => exact ⟨fun _ => k, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨(fun e => nomatch e), fun f => (r.total x y).elim (fun k => (f k).elim)
      (fun k => (h k).elim)⟩

theorem weak_strict (r : WO A) {x y z} (h : r.ge x y) (k : Strict r y z) :
    Strict r x z := fun back => k (r.trans back h)

theorem strict_trans (r : WO A) {x y z} (h : Strict r x y) (k : Strict r y z) :
    Strict r x z := weak_strict r ((r.total x y).resolve_right h) k

abbrev Profile (V A : Type) := V → WO A
abbrev Rule (V A : Type) := Profile V A → WO A

/-- A ballot encoding also lets the same conditions be stated on a restricted domain. -/
def ParetoOn (read : B → WO A) (F : (V → B) → WO A) :=
  ∀ P x y, (∀ v, Strict (read (P v)) x y) → Strict (F P) x y

def IIAOn (read : B → WO A) (F : (V → B) → WO A) :=
  ∀ P Q x y, (∀ v, view (read (P v)) x y = view (read (Q v)) x y) →
    view (F P) x y = view (F Q) x y

def DictatesOn (read : B → WO A) (F : (V → B) → WO A) (v : V) :=
  ∀ P x y, Strict (read (P v)) x y → Strict (F P) x y

abbrev Pareto (F : Rule V A) := ParetoOn id F
abbrev IIA (F : Rule V A) := IIAOn id F
abbrev Dictates (F : Rule V A) := DictatesOn id F

def PairwiseDistinct (x y z : A) := x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- The two named alternatives get their own scores; all others get the middle entry. -/
def chart [DecidableEq A] (x z : A) (l m r : Nat) : WO A :=
  ranked fun t => if t = x then l else if t = z then r else m

inductive Place where | a | b | c deriving DecidableEq
open Place

def scores (l m r : Nat) : Place → Nat
  | .a => l | .b => m | .c => r

structure ChartAt (s : WO A) (x y z : A) (t : WO Place) : Prop where
  ac : view s x z = view t a c
  ab : view s x y = view t a b
  bc : view s y z = view t b c

theorem chart_at [DecidableEq A] {x y z : A} (d : PairwiseDistinct x y z) (l m r : Nat) :
    ChartAt (chart x z l m r) x y z (ranked (scores l m r)) := by
  obtain ⟨xy, xz, yz⟩ := d
  let s (t : A) := if t = x then l else if t = z then r else m
  let cmp (v w : Nat) : Ordering := if v ≤ w then (if w ≤ v then .eq else .lt) else .gt
  have sx : s x = l := if_pos rfl
  have sy : s y = m := (if_neg (Ne.symm xy)).trans (if_neg yz)
  have sz : s z = r := (if_neg (Ne.symm xz)).trans (if_pos rfl)
  constructor
  · change cmp (s x) (s z) = cmp l r; rw [sx, sz]
  · change cmp (s x) (s y) = cmp l m; rw [sx, sy]
  · change cmp (s y) (s z) = cmp m r; rw [sy, sz]

/-- Place the new alternative between the endpoints for supporters, at an extreme for others. -/
def levels (o : Ordering) (middle : Nat) : Place → Nat :=
  match o with
  | .gt => scores 3 middle 1
  | .eq => scores 1 middle 1
  | .lt => scores 1 middle 3

def insertAt [DecidableEq A] (x z : A) (o : Ordering) (m : Nat) : WO A :=
  chart x z (levels o m a) m (levels o m c)

theorem insert_at [DecidableEq A] {x y z : A} (d : PairwiseDistinct x y z)
    (o : Ordering) (m : Nat) :
    ChartAt (insertAt x z o m) x y z (ranked (levels o m)) := by
  cases o <;> apply chart_at d

theorem level_facts (o : Ordering) (m : Nat) :
    view (ranked (levels o m)) a c = o ∧
    (o = .gt → m = 2 → view (ranked (levels o m)) a b = .gt ∧
      view (ranked (levels o m)) b c = .gt) ∧
    (m = 4 → view (ranked (levels o m)) a b = .lt ∧ view (ranked (levels o m)) b c = .gt) ∧
    (m = 0 → view (ranked (levels o m)) a b = .gt ∧ view (ranked (levels o m)) b c = .lt) := by
  cases o <;> refine ⟨rfl, ?_, ?_, ?_⟩
  all_goals intros; first | contradiction | subst_vars; decide

/-- A polarized win specifies both sides' strict comparisons. A decisive coalition can face any
combination of agreement, dissent and indifference outside itself. -/
def Polar (F : Rule V A) (S : V → Bool) (x y : A) :=
  ∀ P, (∀ v, view (P v) x y = (if S v then .gt else .lt)) → Strict (F P) x y

def Forces (F : Rule V A) (S : V → Bool) (x y : A) :=
  ∀ P, (∀ v, S v = true → Strict (P v) x y) → Strict (F P) x y

theorem forces_polar {F : Rule V A} {S x y} (h : Forces F S x y) : Polar F S x y :=
  fun P votes => h P fun v hv => (view_gt _ _ _).mp (by rw [votes v, hv]; rfl)

section Expansion
variable [DecidableEq A] {F : Rule V A} (u : Pareto F) (iia : IIA F) {S : V → Bool}

include u iia in
/-- Insert y between x and z on supporters' ballots. Elsewhere place y first for a win on xy,
last for a win on yz. The original xz comparison (including a tie) survives on every ballot. -/
theorem extend_pair {x y z : A} (d : PairwiseDistinct x y z)
    (won : Polar F S x y ∨ Polar F S y z) : Forces F S x z := by
  intro P votes
  let Q (outside : Nat) (v : V) :=
    insertAt x z (view (P v) x z) (if S v then 2 else outside)
  have facts (n : Nat) (v : V) := insert_at d (view (P v) x z) (if S v then 2 else n)
  have agree (n : Nat) (v : V) : view (Q n v) x z = view (P v) x z :=
    (facts n v).ac.trans (level_facts _ _).1
  have inside (n : Nat) (v : V) (hv : S v = true) :
      view (Q n v) x y = .gt ∧ view (Q n v) y z = .gt := by
    have h := (level_facts _ _).2.1 ((view_gt _ _ _).mpr (votes v hv))
      (show (if S v then 2 else n) = 2 by rw [hv]; rfl)
    exact ⟨(facts n v).ab.trans h.1, (facts n v).bc.trans h.2⟩
  have transfer (n : Nat) (h : Strict (F (Q n)) x z) : Strict (F P) x z :=
    (view_gt _ _ _).mp ((iia (Q n) P x z (agree n)).symm.trans ((view_gt _ _ _).mpr h))
  cases won with
  | inl xy =>
    have both (v : V) : view (Q 4 v) x y = (if S v then .gt else .lt) ∧
        view (Q 4 v) y z = .gt := by
      cases hv : S v with
      | true => exact inside 4 v hv
      | false =>
        have h := (level_facts (view (P v) x z) _).2.2.1
          (show (if S v then 2 else 4) = 4 by rw [hv]; rfl)
        exact ⟨(facts 4 v).ab.trans h.1, (facts 4 v).bc.trans h.2⟩
    exact transfer 4 (strict_trans _ (xy _ fun v => (both v).1)
      (u _ y z fun v => (view_gt _ _ _).mp (both v).2))
  | inr yz =>
    have both (v : V) : view (Q 0 v) x y = .gt ∧
        view (Q 0 v) y z = (if S v then .gt else .lt) := by
      cases hv : S v with
      | true => exact inside 0 v hv
      | false =>
        have h := (level_facts (view (P v) x z) _).2.2.2
          (show (if S v then 2 else 0) = 0 by rw [hv]; rfl)
        exact ⟨(facts 0 v).ab.trans h.1, (facts 0 v).bc.trans h.2⟩
    exact transfer 0 (strict_trans _ (u _ x y fun v => (view_gt _ _ _).mp (both v).1)
      (yz _ fun v => (both v).2))

theorem third {a b c : A} (d : PairwiseDistinct a b c) (x y : A) :
    ∃ z, x ≠ z ∧ y ≠ z := by
  obtain ⟨ab, ac, bc⟩ := d
  by_cases xa : x = a <;> by_cases ya : y = a
  · subst_vars; exact ⟨b, ab, ab⟩
  · subst x; by_cases yb : y = b
    · subst y; exact ⟨c, ac, bc⟩
    · exact ⟨b, ab, yb⟩
  · subst y; by_cases xb : x = b
    · subst x; exact ⟨c, bc, ac⟩
    · exact ⟨b, xb, ab⟩
  · exact ⟨a, xa, ya⟩

def Decisive (F : Rule V A) (S : V → Bool) := ∀ x y, x ≠ y → Forces F S x y

include u iia in
theorem decisive_of_polar {a b c x y : A} (d : PairwiseDistinct a b c)
    (xy : x ≠ y) (win : Polar F S x y) : Decisive F S := by
  have step {p q r : A} (h : PairwiseDistinct p q r)
      (w : Polar F S p q ∨ Polar F S q r) := forces_polar (extend_pair u iia h w)
  have row (t : A) (xt : x ≠ t) : Polar F S x t := by
    by_cases h : y = t
    · exact h ▸ win
    · exact step ⟨xy, xt, h⟩ (.inl win)
  have allPairs (p q : A) (pq : p ≠ q) : Polar F S p q := by
    by_cases xp : x = p
    · subst p; exact row q pq
    by_cases xq : x = q
    · subst q
      obtain ⟨t, xt, pt⟩ := third d x p
      have w := step ⟨Ne.symm xp, pt, xt⟩ (.inr (row t xt))
      exact step ⟨pt, pq, Ne.symm xt⟩ (.inl w)
    · exact step ⟨Ne.symm xp, pq, xq⟩ (.inr (row q xq))
  intro p q pq
  obtain ⟨t, pt, qt⟩ := third d p q
  exact extend_pair u iia ⟨pt, pq, Ne.symm qt⟩ (.inl (allPairs p t pt))

end Expansion

/-! ## Contraction of a decisive coalition -/

def blocView : Place → Place → Nat
  | .a => scores 2 1 0  -- A > B > C
  | .b => scores 0 2 1  -- B > C > A
  | .c => scores 1 0 2  -- C > A > B

def inBloc (k t : Place) := decide (t = k)

theorem polar_of_profile {F : Rule V A} (iia : IIA F) {S : V → Bool} {x y : A}
    (P : Profile V A) (h : ∀ v, view (P v) x y = (if S v then .gt else .lt))
    (win : Strict (F P) x y) : Polar F S x y := by
  intro Q agree
  exact (view_gt _ _ _).mp ((iia Q P x y (fun v => (agree v).trans (h v).symm)).trans
    ((view_gt _ _ _).mpr win))

theorem split_blocs [DecidableEq A] {F : Rule V A} (u : Pareto F) (iia : IIA F)
    {x y z : A} (d : PairwiseDistinct x y z) (bloc : V → Place)
    (prevails : Forces F (fun v => decide (bloc v ≠ c)) y z) :
    Decisive F (fun v => inBloc a (bloc v)) ∨ Decisive F (fun v => inBloc b (bloc v)) := by
  let P (v : V) := chart x z (blocView (bloc v) a) (blocView (bloc v) b) (blocView (bloc v) c)
  have seats (v : V) : ChartAt (P v) x y z (ranked (blocView (bloc v))) := by
    unfold P; cases bloc v <;> apply chart_at d
  have yz := prevails P fun v hv => (view_gt _ _ _).mp (by
    rw [(seats v).bc]
    have hn : bloc v ≠ c := of_decide_eq_true hv
    cases hb : bloc v <;> first | rfl | exact (hn hb).elim)
  by_cases h : (F P).ge x y
  · apply Or.inl
    apply decisive_of_polar u iia d d.2.1
    apply polar_of_profile iia P _ (weak_strict _ h yz)
    intro v; rw [(seats v).ac]; cases bloc v <;> rfl
  · apply Or.inr
    apply decisive_of_polar u iia d (Ne.symm d.1)
    apply polar_of_profile iia P _ h
    intro v
    have spec := (seats v).ab
    cases hb : bloc v with
    | a | c =>
      rw [hb] at spec
      exact (view_lt _ _ _).mpr ((view_gt _ _ _).mp spec)
    | b =>
      rw [hb] at spec
      exact (view_gt _ _ _).mpr ((view_lt _ _ _).mp spec)

theorem arrow [DecidableEq A] (x y z : A) (d : PairwiseDistinct x y z)
    (m : Nat) (F : Rule (Fin (m+1)) A) (u : Pareto F) (iia : IIA F) :
    ∃ v, Dictates F v := by
  let C (k : Nat) (v : Fin (m+1)) := decide (v.val ≤ k)
  have descend (k : Nat) : k ≤ m → Decisive F (C k) → ∃ v, Dictates F v := by
    induction k with
    | zero =>
      intro _ win
      let first : Fin (m+1) := ⟨0, Nat.zero_lt_succ m⟩
      refine ⟨first, fun P p q vote => ?_⟩
      have pq : p ≠ q := by intro e; subst q; exact vote (((P first).total p p).elim id id)
      apply win p q pq P
      intro v hv
      have e : v = first := Fin.ext (Nat.eq_zero_of_le_zero (of_decide_eq_true hv))
      exact e ▸ vote
    | succ k ih =>
      intro km win
      let bloc (v : Fin (m+1)) := if v.val ≤ k then a else if v.val = k+1 then b else c
      have on (v : Fin (m+1)) (hv : C (k+1) v = true) : decide (bloc v ≠ c) = true := by
        apply decide_eq_true
        unfold bloc
        cases Nat.lt_or_eq_of_le (of_decide_eq_true hv : v.val ≤ k+1) with
        | inl h => rw [if_pos (Nat.le_of_lt_succ h)]; decide
        | inr h => rw [h, if_neg (Nat.not_succ_le_self k), if_pos rfl]; decide
      have split := split_blocs u iia d bloc (fun P votes =>
        win y z d.2.2 P fun v hv => votes v (on v hv))
      cases split with
      | inl left =>
        apply ih (Nat.le_trans (Nat.le_succ k) km)
        intro p q pq P votes
        apply left p q pq P
        intro v hv
        by_cases h : v.val ≤ k
        · exact votes v (decide_eq_true h)
        · change inBloc a (if v.val ≤ k then a else if v.val = k+1 then b else c) = true at hv
          rw [if_neg h] at hv
          split at hv <;> contradiction
      | inr right =>
        let last : Fin (m+1) := ⟨k+1, Nat.lt_succ_of_le km⟩
        refine ⟨last, fun P p q vote => ?_⟩
        have pq : p ≠ q := by intro e; subst q; exact vote (((P last).total p p).elim id id)
        apply right p q pq P
        intro v hv
        change inBloc b (if v.val ≤ k then a else if v.val = k+1 then b else c) = true at hv
        split at hv
        · contradiction
        · split at hv
          next h => exact (Fin.ext h : v = last) ▸ vote
          next => contradiction
  exact descend m (Nat.le_refl _) fun p q _ P votes =>
    u P p q fun v => votes v (decide_eq_true (Nat.le_of_lt_succ v.isLt))


/-! ## The five boundaries -/

instance strictDec (r : WO A) (x y : A) : Decidable (Strict r x y) :=
  inferInstanceAs (Decidable (¬ r.ge y x))

theorem view_self (r : WO A) (x : A) : view r x x = .eq := by
  have h := ((r.total x x).elim id id)
  unfold view; rw [if_pos h, if_pos h]

theorem view_swap (r : WO A) (x y : A) : view r y x = (view r x y).swap := by
  unfold view
  by_cases xy : r.ge x y <;> by_cases yx : r.ge y x
  · rw [if_pos xy, if_pos yx, if_pos yx, if_pos xy]; rfl
  · rw [if_pos xy, if_neg yx, if_neg yx]; rfl
  · rw [if_neg xy, if_pos yx, if_neg xy]; rfl
  · exact ((r.total x y).elim xy yx).elim

def binary (o : Ordering) : WO Bool :=
  ranked fun t => if t then levels o 0 c else levels o 0 a

theorem binary_view (o : Ordering) : view (binary o) false true = o := by cases o <;> rfl

/-- Two for a strict vote, one for indifference, zero for a strict vote the other way. The sum
exceeds three exactly when more voters strictly favour the first alternative than the second. -/
def voteWeight : Ordering → Nat
  | .lt => 0 | .eq => 1 | .gt => 2

def majorityView (x y z : Ordering) : Ordering :=
  let total := voteWeight x + voteWeight y + voteWeight z
  if 3 < total then .gt else if total < 3 then .lt else .eq

def majorityTwo (P : Profile Place Bool) : WO Bool :=
  binary (majorityView (view (P a) false true) (view (P b) false true) (view (P c) false true))

theorem majorityTwo_view (P : Profile Place Bool) (x y : Bool) : view (majorityTwo P) x y =
    majorityView (view (P a) x y) (view (P b) x y) (view (P c) x y) := by
  cases x <;> cases y
  · rw [view_self, view_self, view_self, view_self]; rfl
  · exact binary_view _
  · rw [view_swap (majorityTwo P) false true, view_swap (P a) false true, view_swap (P b) false true,
      view_swap (P c) false true, show view (majorityTwo P) false true = _ from binary_view _]
    cases view (P a) false true <;> cases view (P b) false true <;>
      cases view (P c) false true <;> rfl
  · rw [view_self, view_self, view_self, view_self]; rfl

def minority (v w : Place) := decide (w = v)

theorem two_alternatives_majority : Pareto majorityTwo ∧ IIA majorityTwo ∧
    ∀ v, ¬ Dictates majorityTwo v := by
  refine ⟨?_, ?_, ?_⟩
  · intro P x y h
    change ∀ v, Strict (P v) x y at h
    apply (view_gt _ _ _).mp
    rw [majorityTwo_view, (view_gt _ _ _).mpr (h a), (view_gt _ _ _).mpr (h b),
      (view_gt _ _ _).mpr (h c)]; rfl
  · intro P Q x y h
    change ∀ v, view (P v) x y = view (Q v) x y at h
    rw [majorityTwo_view, majorityTwo_view, h a, h b, h c]
  · intro v h
    let P (w : Place) := binary (if minority v w then .gt else .lt)
    have vote : Strict (P v) false true := by cases v <;> decide
    have loses : ¬ Strict (majorityTwo P) false true := by cases v <;> decide
    exact loses (h P false true vote)

def abcBallot (abc : Bool) : WO Place :=
  ranked (if abc then scores 2 1 0 else scores 1 2 0)

/-- With at most two different reports, equal first reports win, and a split leaves the third
report decisive. -/
def pick [DecidableEq B] (x y z : B) := if x = y then x else z

def majorityABC (P : Place → Bool) := abcBallot (pick (P a) (P b) (P c))

theorem read_pick (f : Bool → Ordering) (x y z : Bool) :
    f (pick x y z) = pick (f x) (f y) (f z) := by
  cases x <;> cases y <;> cases z <;>
    change f _ = (if _ then _ else _) <;> dsimp [pick] <;>
    split <;> first | rfl | contradiction | assumption | symm; assumption

theorem restricted_majority : ParetoOn abcBallot majorityABC ∧ IIAOn abcBallot majorityABC ∧
    ∀ v, ¬ DictatesOn abcBallot majorityABC v := by
  refine ⟨?_, ?_, ?_⟩
  · intro P x y h
    unfold majorityABC pick
    split <;> first | exact h a | exact h c
  · intro P Q x y h
    unfold majorityABC
    let f (v : Bool) := view (abcBallot v) x y
    change f (pick _ _ _) = f (pick _ _ _)
    rw [read_pick f (P a) (P b) (P c), read_pick f (Q a) (Q b) (Q c)]
    change pick (f (P a)) (f (P b)) (f (P c)) = _
    rw [show f (P a) = f (Q a) from h a, show f (P b) = f (Q b) from h b,
      show f (P c) = f (Q c) from h c]
  · intro v h
    have vote : Strict (abcBallot (minority v v)) a b := by cases v <;> decide
    have loses : ¬ Strict (majorityABC (minority v)) a b := by cases v <;> decide
    exact loses (h (minority v) a b vote)

def indifferent : Rule V A := fun _ => ranked fun _ => 0

theorem indifference_wall : IIA (indifferent : Rule Place Place) ∧
    ¬ Pareto (indifferent : Rule Place Place) ∧ ∀ v, ¬ Dictates (indifferent : Rule Place Place) v := by
  have vote : Strict (abcBallot true) a b := by decide
  refine ⟨fun _ _ _ _ _ => rfl, fun h => ?_, fun v h => ?_⟩
  · exact h (fun _ => abcBallot true) a b (fun _ => vote) (Nat.le_refl _)
  · exact h (fun _ => abcBallot true) a b vote (Nat.le_refl _)

def projection (v : V) : Rule V A := fun P => P v

theorem projection_laws (v : V) : Pareto (projection (A := A) v) ∧ IIA (projection (A := A) v) ∧
    Dictates (projection (A := A) v) v :=
  ⟨fun _ _ _ votes => votes v, fun _ _ _ _ agree => agree v, fun _ _ _ vote => vote⟩

/-- Use the second ballot exactly at ties on the first. -/
def lexRule (P : Profile Bool A) : WO A where
  ge x y := (P false).ge x y ∧ ((P false).ge y x → (P true).ge x y)
  dec _ _ := inferInstance
  total x y := by
    by_cases xy : (P false).ge x y <;> by_cases yx : (P false).ge y x
    · exact ((P true).total x y).elim (fun h => .inl ⟨xy, fun _ => h⟩) (fun h => .inr ⟨yx, fun _ => h⟩)
    · exact .inl ⟨xy, fun h => (yx h).elim⟩
    · exact .inr ⟨yx, fun h => (xy h).elim⟩
    · exact (((P false).total x y).elim xy yx).elim
  trans h k := ⟨(P false).trans h.1 k.1, fun back =>
    (P true).trans (h.2 ((P false).trans k.1 back)) (k.2 ((P false).trans back h.1))⟩

theorem lex_view (P : Profile Bool A) (x y : A) : view (lexRule P) x y =
    (if view (P false) x y = .eq then view (P true) x y else view (P false) x y) := by
  let cmp (p q : Prop) [Decidable p] [Decidable q] : Ordering :=
    if q then (if p then .eq else .lt) else .gt
  have table (p q s t : Prop) [dp : Decidable p] [dq : Decidable q] [ds : Decidable s]
      [dt : Decidable t] : cmp (p ∧ (q → s)) (q ∧ (p → t)) =
        (if cmp p q = .eq then cmp s t else cmp p q) := by
    cases dp <;> cases dq <;> cases ds <;> cases dt <;> rfl
  exact table ((P false).ge x y) ((P false).ge y x) ((P true).ge x y) ((P true).ge y x)

theorem lex_laws : Pareto (lexRule (A := A)) ∧ IIA (lexRule (A := A)) ∧
    Dictates (lexRule (A := A)) false := by
  have first : Dictates (lexRule (A := A)) false := fun _ _ _ vote back => vote back.1
  refine ⟨fun P x y h => first P x y (h false), ?_, first⟩
  intro P Q x y agree
  rw [lex_view P, lex_view Q, show view (P false) x y = view (Q false) x y from agree false,
    show view (P true) x y = view (Q true) x y from agree true]

theorem lex_tie (o : Ordering) : view (lexRule (fun v =>
    if v then ranked (levels o 2) else ranked (fun _ => 0))) a c = o := by cases o <;> rfl

/-- Borda with averaged scores at ties. Doubling the points counts two for each strict win
and one for each tie with another alternative. Including the comparison with oneself adds
the same one point to every alternative. -/
def bordaPoints (r : WO Place) (x : Place) :=
  voteWeight (view r x a) + voteWeight (view r x b) + voteWeight (view r x c)

def borda (P : Profile Bool Place) : WO Place :=
  ranked fun x => bordaPoints (P false) x + bordaPoints (P true) x

def beforeBorda (v : Bool) := ranked (if v then scores 0 2 1 else scores 2 1 0)
def afterBorda (v : Bool) := ranked (if v then scores 1 2 0 else scores 2 0 1)

theorem borda_reversal :
    (∀ v, view (beforeBorda v) a b = view (afterBorda v) a b) ∧
    view (borda beforeBorda) a b = .lt ∧ view (borda afterBorda) a b = .gt :=
  ⟨fun v => by cases v <;> decide, by decide, by decide⟩

theorem weight_mono (r : WO A) {x y : A} (h : r.ge x y) (t : A) :
    voteWeight (view r y t) ≤ voteWeight (view r x t) := by
  cases vy : view r y t with
  | lt => exact Nat.zero_le _
  | gt =>
    rw [(view_gt _ _ _).mpr (weak_strict r h ((view_gt _ _ _).mp vy))]
    exact Nat.le_refl _
  | eq =>
    cases vx : view r x t with
    | eq | gt => decide
    | lt =>
      have ty : Strict r t y := fun yt => (view_lt _ _ _).mp vx (r.trans h yt)
      have back := (view_lt _ _ _).mpr ty
      rw [vy] at back; contradiction

theorem borda_points_strict (r : WO Place) {x y : Place} (h : Strict r x y) :
    bordaPoints r y < bordaPoints r x := by
  have mono := weight_mono r ((r.total x y).resolve_right h)
  have gain : voteWeight (view r y y) < voteWeight (view r x y) := by
    rw [view_self, (view_gt _ _ _).mpr h]; decide
  cases y with
  | a => exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le gain (mono b)) (mono c)
  | b => exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (mono a) gain) (mono c)
  | c => exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add (mono a) (mono b)) gain

theorem borda_wall : Pareto borda ∧ ¬ IIA borda ∧ ∀ v, ¬ Dictates borda v := by
  refine ⟨?_, ?_, ?_⟩
  · intro P x y h
    exact Nat.not_le_of_gt (Nat.add_lt_add_of_lt_of_le (borda_points_strict _ (h false))
      (Nat.le_of_lt (borda_points_strict _ (h true))))
  · intro iia
    have e := iia beforeBorda afterBorda a b borda_reversal.1
    rw [borda_reversal.2.1, borda_reversal.2.2] at e
    contradiction
  · intro v h
    cases v with
    | false => exact h beforeBorda a b (by decide) (by decide)
    | true => exact h afterBorda b a (by decide) (by decide)

/-! Concrete comparisons from the independent enumeration. -/
example : majorityView .gt .eq .lt = .eq ∧ majorityView .lt .gt .gt = .gt := by decide
example : Dictates (projection (A := Place) (V := Place) b) b := (projection_laws b).2.2

end Becoming.ArrowAggregation
