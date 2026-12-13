import VariationWarrant
import ReturnConditions
import LocalDependence

/-!
A change of comparison domain induced by an old event, with the same
messages and the same next actions. The independent coordinates used in
the reporting theorem need not be the visible positions after formation.
-/

namespace Recovery.PreparedCheck

open Generative SystemIndividuation VariationWarrant Dao.Core.LocalDependence

abbrev Point := Bool × Bool

/-- One pulse separates every pair of different continuation languages. -/
theorem sameWords (s t : Point) :
    (∀ w, Feasible process s w ↔ Feasible process t w) ↔ s.1 = t.1 := by
  constructor
  · intro same
    have test (x : Point) : Feasible process x [.pulse] ↔ x.1 = true :=
      ⟨fun ⟨_, tr⟩ => (trace_singleton_iff.mp tr).1,
       fun h => ⟨x, trace_singleton_iff.mpr ⟨h, rfl⟩⟩⟩
    have one := (test s).symm.trans ((same [.pulse]).trans (test t))
    cases a : s.1 with
    | true => exact (one.mp a).symm
    | false =>
      cases b : t.1 with
      | false => rfl
      | true => exact a.symm.trans (one.mpr b)
  · exact FormationProfileGap.same_left_same_feasible s t

universe u v
variable {Q : Position → Type u} (msg : ∀ i, Bool → Q i)

def Alike (s t : Point) : Prop :=
  ∀ i, msg i (jointRead s i) = msg i (jointRead t i)

def Answers (D : Point → Prop) : Prop :=
  ∀ s t, D s → D t → Alike msg s t →
    ∀ w, Feasible process s w ↔ Feasible process t w

/-- Apply the product theorem to the independent inputs. Show coverage and
preservation of message equality separately for each reachable domain. -/
theorem byInputs {I : Type} [DecidableEq I] (i : I) {A : I → Type v}
    (report : ∀ j, Bool → A j) {D : Point → Prop} (make : (I → Bool) → Point)
    (inside : ∀ x, D (make x)) (onto : ∀ s, D s → ∃ x, make x = s)
    (left : ∀ x, (make x).1 = x i)
    (reads : ∀ x y, Alike msg (make x) (make y) ↔ ∀ j, report j (x j) = report j (y j)) :
    Answers msg D ↔ report i false ≠ report i true := by
  let F (x : I → Bool) (_ : Unit) := x i
  let target (_ : Unit) := true
  have loc : Local F := fun _ => ⟨[i], fun _ _ h => h i List.mem_cons_self⟩
  have law := sufficientIff (target := target) report loc
  have equiv : Answers msg D ↔ Sufficient report F target := by
    constructor
    · intro ans x y agree
      have bit := (sameWords _ _).mp (ans _ _ (inside x) (inside y) ((reads x y).mpr agree))
      rw [left, left] at bit
      exact ⟨fun r _ => bit.symm.trans (r ()), fun r _ => bit.trans (r ())⟩
    · intro enough s t hs ht same
      obtain ⟨x, rfl⟩ := onto s hs
      obtain ⟨y, rfl⟩ := onto t ht
      have eq := enough x y ((reads x y).mp same)
      apply (sameWords _ _).mpr
      rw [left, left]
      cases a : x i with
      | true => exact (eq.mp (fun _ => a) ()).symm
      | false =>
        cases b : y i with
        | false => rfl
        | true => exact a.symm.trans (eq.mpr (fun _ => b) ())
  refine (equiv.trans law).trans ⟨fun h => h i ?_, ?_⟩
  · refine ⟨fun _ => true, fun j => if j = i then false else true,
      fun j ne => (if_neg ne).symm, fun _ => rfl, (), ?_⟩
    change (if i = i then false else true) ≠ true
    rw [if_pos rfl]
    decide
  · rintro kept j ⟨x, y, off, ok, k, bad⟩
    by_cases h : i = j
    · subst j; exact kept
    · exact absurd ((off i h).symm.trans (ok k)) bad

theorem freeIff :
    Answers msg (fun _ => True) ↔ msg .left false ≠ msg .left true := by
  apply byInputs msg .left msg (fun x => (x .left, x .right)) (fun _ => trivial)
    (fun s _ => ⟨jointRead s, rfl⟩) (fun _ => rfl)
  intro x y
  exact ⟨fun same j => by cases j <;> exact same _, fun same j => by cases j <;> exact same _⟩

/-- The two visible sites now report one independently variable bit. -/
theorem preparedIff (seed : Point) :
    Answers msg (Prepared seed) ↔
      (msg .left false, msg .right false) ≠ (msg .left true, msg .right true) := by
  refine byInputs msg () (fun _ b => (msg .left b, msg .right b))
    (fun x => (x (), x ())) (fun x => ⟨_, preparation_trace seed (x ())⟩) ?_ (fun _ => rfl) ?_
  · intro s hs
    exact ⟨fun _ => s.1, Prod.ext rfl (every_prepared_endpoint_is_diagonal hs)⟩
  · intro x y
    constructor
    · exact fun eq _ => Prod.ext (eq .left) (eq .right)
    · intro eq j
      cases j with
      | left => exact congrArg Prod.fst (eq ())
      | right => exact congrArg Prod.snd (eq ())

/-- Post-formation, restricting the single-site test to attainable endpoints
cannot witness even a single lost distinction. -/
theorem isolated (seed : Point) (i : Position) :
    ¬ IsolatedContrast (Prepared seed) jointRead response i := by
  rintro ⟨s, t, hs, ht, off, ne⟩
  exact no_isolated_contrast_on_diagonal i
    ⟨s, t, every_prepared_endpoint_is_diagonal hs, every_prepared_endpoint_is_diagonal ht, off, ne⟩

theorem blind (seed : Point) : ¬ Answers (fun _ _ => ()) (Prepared seed) :=
  fun h => (preparedIff _ seed).mp h rfl

/-- Even the actual test on arbitrary continuations has no failure at
attainable endpoints differing at most at one visible site. -/
theorem oneVisible (seed : Point) (i : Position) {s t : Point}
    (hs : Prepared seed s) (ht : Prepared seed t)
    (off : ∀ j, j ≠ i → jointRead s j = jointRead t j) :
    ∀ w, Feasible process s w ↔ Feasible process t w := by
  apply (sameWords s t).mpr
  by_cases eq : s.1 = t.1
  · exact eq
  · exact False.elim (isolated seed i ⟨s, t, hs, ht, off, eq⟩)

def KnowsReturns (D : Point → Prop) : Prop :=
  ∀ s t, D s → D t → Alike msg s t →
    ∀ w, ReturnConditions.Returns process s w ↔ ReturnConditions.Returns process t w

/-- On the full product a different query already needs both reports.
Correlating returns to the same pair exactly when its two bits agree. -/
theorem returnsFreeIff :
    KnowsReturns msg (fun _ => True) ↔ ∀ i, msg i false ≠ msg i true := by
  let F (x : Position → Bool) (_ : Unit) := x .left == x .right
  let target (_ : Unit) := true
  have loc : Local F := by
    intro j
    refine ⟨[.left, .right], ?_⟩
    intro x y agree
    unfold F
    rw [agree .left List.mem_cons_self, agree .right (.tail _ List.mem_cons_self)]
  have self (x : Position → Bool) :
      Returns F target x ↔ ReturnConditions.Returns process (x .left, x .right) [.correlate] := by
    refine Iff.trans ?_ (ReturnConditions.correlate_return_iff_diagonal _).symm
    exact ⟨fun h => eq_of_beq (h ()), fun eq _ => beq_iff_eq.mpr eq⟩
  constructor
  · intro know i
    have keep : Sufficient msg F target := by
      intro x y same
      have alike : Alike msg (x .left, x .right) (y .left, y .right) := by
        intro j
        cases j <;> exact same _
      exact (self x).trans ((know _ _ trivial trivial alike [.correlate]).trans (self y).symm)
    apply (sufficientIff msg loc).mp keep i
    refine ⟨fun _ => true, fun j => if j = i then false else true,
      fun j ne => (if_neg ne).symm, fun _ => rfl, (), ?_⟩
    cases i <;> decide
  · intro keep s t _ _ same
    have recover (i : Position) : jointRead s i = jointRead t i := by
      have eq := same i
      generalize jointRead s i = x, jointRead t i = y at eq ⊢
      cases x <;> cases y
      · rfl
      · exact absurd eq (keep i)
      · exact absurd eq.symm (keep i)
      · rfl
    exact (ReturnConditions.same_returns_iff_same_state s t).mpr
      (Prod.ext (recover .left) (recover .right))

/-- After formation, the old endpoint theorem identifies exactly when
answers about feasibility also decide all the return questions. -/
theorem returnsPrepared (seed : Point) :
    KnowsReturns msg (Prepared seed) ↔ Answers msg (Prepared seed) := by
  constructor
  · intro know s t hs ht same
    have st := (ReturnConditions.same_returns_iff_same_state s t).mp (know s t hs ht same)
    exact (sameWords s t).mpr (congrArg Prod.fst st)
  · intro ans s t hs ht same
    have bit := (sameWords s t).mp (ans s t hs ht same)
    have eq := diagonal_left_identifies_state (every_prepared_endpoint_is_diagonal hs)
      (every_prepared_endpoint_is_diagonal ht) (fun j h => by cases h; exact bit)
    exact (ReturnConditions.same_returns_iff_same_state s t).mpr eq

end Recovery.PreparedCheck

#print axioms Recovery.PreparedCheck.sameWords
#print axioms Recovery.PreparedCheck.byInputs
#print axioms Recovery.PreparedCheck.freeIff
#print axioms Recovery.PreparedCheck.preparedIff
#print axioms Recovery.PreparedCheck.isolated
#print axioms Recovery.PreparedCheck.blind
#print axioms Recovery.PreparedCheck.oneVisible
#print axioms Recovery.PreparedCheck.returnsFreeIff
#print axioms Recovery.PreparedCheck.returnsPrepared
