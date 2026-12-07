import Becoming.Gluing

/-!
# How many reports preserve all the local answers?

Given finitely many contexts with single Boolean answers on their respective domains,
`k` total reports suffice exactly when contexts that disagree on a shared question
can be given different colours from a palette of size `k`. Questions may go unanswered
by every context. One question per edge realizes every finite simple undirected graph.
One report recovers the finite Boolean instance of `Contextual.glues_iff_agree`
without a coverage premise. With two reports, `Gluing.Cycle.met_iff_even` forces
every closed walk of conflicts to have even length.
For a complete list of conflict pairs, `ParitySystem.noGlobal_iff` equates two-report
failure with an odd selection counting every context evenly.

* Samantabhadra, Āptamīmāṃsā 14–16, 103–108 (Gajādhara Lal Jain ed., 1914),
  distinguishes affirmative and negative predications in different respects. The pot
  example indexes the respect by the context and asks one unqualified question.
* Wŏnhyo, Ten Approaches to the Harmonization of Doctrinal Disputes, “Existence and
  Emptiness” §2.2 (A. Charles Muller ed.), distinguishes being inseparable from emptiness
  from being separate from it. Here the two predicates index two questions.
* The five-cycle and the three Boolean inequalities are mathematical examples proposed
  in the WT Indian reading, §E. The latter uses Specker's three openings (1960).
-/

namespace Becoming
namespace StandpointReports

variable {Q : Type u} {n k : Nat}

/-- A missing answer places no demand on a report. -/
abbrev Answers (n : Nat) (Q : Type u) := Fin n → Q → Option Bool

def Conflict (a : Answers n Q) (i j : Fin n) : Prop :=
  ∃ q x y, a i q = some x ∧ a j q = some y ∧ x ≠ y

def Proper (adj : Fin n → Fin n → Prop) (colour : Fin n → Fin k) : Prop :=
  ∀ i j, adj i j → colour i ≠ colour j

def Reporting (a : Answers n Q) (k : Nat) : Prop :=
  ∃ (colour : Fin n → Fin k) (report : Fin k → Q → Bool),
    ∀ i q b, a i q = some b → report (colour i) q = b

/-- The context covers exactly the questions on which it gives an answer. -/
def contextual (a : Answers n Q) : Contextual Unit (Fin n) Q Bool where
  within i q := (a i q).isSome = true
  shows _ i q := (a i q).getD false

/-- Finite Boolean answer conflict is `Contextual.Conflict` on `contextual a`. -/
theorem conflict_iff_contextual (a : Answers n Q) (i j : Fin n) :
    Conflict a i j ↔ (contextual a).Conflict () i j := by
  constructor
  · intro ⟨q, x, y, hx, hy, diff⟩
    refine ⟨q, show (a i q).isSome = true by rw [hx]; rfl,
      show (a j q).isSome = true by rw [hy]; rfl, ?_⟩
    show (a i q).getD false ≠ (a j q).getD false
    rw [hx, hy]
    exact diff
  · intro ⟨q, wi, wj, neq⟩
    change (a i q).isSome = true at wi
    change (a j q).isSome = true at wj
    change (a i q).getD false ≠ (a j q).getD false at neq
    cases hx : a i q with
    | none => rw [hx] at wi; contradiction
    | some x =>
      cases hy : a j q with
      | none => rw [hy] at wj; contradiction
      | some y =>
        refine ⟨q, x, y, hx, hy, ?_⟩
        rw [hx, hy] at neq
        exact neq

/-- A context gives at most one answer to a question and cannot conflict with itself
(`Contextual.conflict_irrefl`). -/
theorem conflict_irrefl (a : Answers n Q) (i : Fin n) : ¬ Conflict a i i :=
  fun h => (contextual a).conflict_irrefl () i ((conflict_iff_contextual a i i).mp h)

/-- Two different answers to a shared question witness conflict in either order
(`Contextual.conflict_symm`). -/
theorem conflict_symm {a : Answers n Q} {i j : Fin n} : Conflict a i j → Conflict a j i :=
  fun h => (conflict_iff_contextual a j i).mpr
    ((contextual a).conflict_symm ((conflict_iff_contextual a i j).mp h))

/-- Finite proper colouring on `Conflict a` is `Contextual.Proper` on `contextual a`. -/
theorem proper_iff_contextual (a : Answers n Q) (colour : Fin n → Fin k) :
    Proper (Conflict a) colour ↔ (contextual a).Proper () colour :=
  ⟨fun h i j hij => h i j ((conflict_iff_contextual a i j).mpr hij),
   fun h i j hij => h i j ((conflict_iff_contextual a i j).mp hij)⟩

/-- A colour answers yes exactly when one of its contexts answers yes. -/
def colourReport (a : Answers n Q) (colour : Fin n → Fin k) (c : Fin k) (q : Q) : Bool :=
  if ∀ j, colour j = c → a j q ≠ some true then false else true

/-- A proper colouring combines every context's answers within its assigned report. -/
theorem colourReport_fits {a : Answers n Q} {colour : Fin n → Fin k}
    (proper : Proper (Conflict a) colour) (i : Fin n) (q : Q) (b : Bool)
    (ans : a i q = some b) : colourReport a colour (colour i) q = b := by
  unfold colourReport
  cases b with
  | false =>
    apply if_pos
    intro j same yes
    exact proper i j ⟨q, false, true, ans, yes, Bool.false_ne_true⟩ same.symm
  | true => exact if_neg (fun no => no i rfl ans)

/-- Finite `k`-report realization on `Answers n Q` is `Contextual.Reports (Fin k)` on
`contextual a`. -/
theorem reporting_iff_contextual_reports (a : Answers n Q) (k : Nat) :
    Reporting a k ↔ (contextual a).Reports (Fin k) () := by
  constructor
  · intro ⟨colour, report, fits⟩
    refine ⟨colour, report, ?_⟩
    intro i q wi
    change (a i q).isSome = true at wi
    change report (colour i) q = (a i q).getD false
    cases hq : a i q with
    | none => rw [hq] at wi; contradiction
    | some b => exact fits i q b hq
  · intro ⟨colour, report, fits⟩
    refine ⟨colour, report, ?_⟩
    intro i q b hq
    have wi : (contextual a).within i q := by show (a i q).isSome = true; rw [hq]; rfl
    have h := fits i q wi
    change report (colour i) q = (a i q).getD false at h
    rw [hq] at h
    exact h

/-- Reports preserve every local answer exactly when the conflict graph admits their colours
(forward direction via `Contextual.Reports.proper` and `proper_iff_contextual`). -/
theorem reporting_iff_colourable (a : Answers n Q) (k : Nat) :
    Reporting a k ↔ ∃ colour : Fin n → Fin k, Proper (Conflict a) colour :=
  ⟨fun r =>
     match ((reporting_iff_contextual_reports a k).mp r).proper with
     | ⟨colour, hProp⟩ => ⟨colour, (proper_iff_contextual a colour).mpr hProp⟩,
   fun ⟨colour, proper⟩ => ⟨colour, colourReport a colour, colourReport_fits proper⟩⟩

/-- Any family of n contexts fits n reports by extending each context's own answers. -/
theorem reporting_by_context (a : Answers n Q) : Reporting a n := by
  refine ⟨id, fun i q => (a i q).getD false, ?_⟩
  intro i q b h
  exact congrArg (fun o : Option Bool => o.getD false) h

private theorem reports_fin1_iff_unit (a : Answers n Q) :
    (contextual a).Reports (Fin 1) () ↔ (contextual a).Reports Unit () := by
  constructor
  · intro ⟨colour, report, fits⟩
    refine ⟨fun _ => (), fun _ => report ⟨0, Nat.zero_lt_one⟩, ?_⟩
    intro i q wi
    have h0 : colour i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_of_val_eq (Fin.val_eq_zero _)
    exact h0 ▸ fits i q wi
  · intro ⟨_, report, fits⟩
    exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => report (), fits⟩

/-- One report reproduces all answers exactly when a context-free reading glues them. -/
theorem one_reporting_iff_glues (a : Answers n Q) :
    Reporting a 1 ↔ (contextual a).Glues () :=
  (reporting_iff_contextual_reports a 1).trans
    ((reports_fin1_iff_unit a).trans ((contextual a).one_reports_iff_glues ()))

/-- For finitely many contexts given by Boolean answers, one-colour reporting derives
the stock gluing equivalence without the coverage premise (via `Contextual.Glues.agree` and
`Contextual.proper_unit_iff_agree`). -/
theorem glues_iff_agree_of_answers (a : Answers n Q) :
    (contextual a).Glues () ↔ (contextual a).Agree () :=
  ⟨Contextual.Glues.agree, fun agree =>
    have hProp : (contextual a).Proper () (fun _ => ()) :=
      ((contextual a).proper_unit_iff_agree ()).mpr agree
    have hPropFin : Proper (Conflict a) (fun _ : Fin n => (⟨0, Nat.zero_lt_one⟩ : Fin 1)) :=
      (proper_iff_contextual a _).mpr fun i j hConf _ => hProp i j hConf rfl
    (one_reporting_iff_glues a).mp ((reporting_iff_colourable a 1).mpr ⟨_, hPropFin⟩)⟩

/-- One report suffices exactly when the contexts agree wherever their domains overlap.
Questions outside every domain are allowed. -/
theorem one_reporting_iff_agree (a : Answers n Q) :
    Reporting a 1 ↔ (contextual a).Agree () :=
  (one_reporting_iff_glues a).trans (glues_iff_agree_of_answers a)

/-! ## One question per edge -/

/-- The smaller endpoint comes first, so each edge indexes just one question. -/
abbrev Edge (adj : Fin n → Fin n → Prop) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ adj e.1 e.2}

def edgeAnswers (adj : Fin n → Fin n → Prop) : Answers n (Edge adj) :=
  fun i e => if i = e.val.1 then some false else if i = e.val.2 then some true else none

/-- Opposite endpoint answers realize exactly the edges of the given finite simple graph. -/
theorem edgeAnswers_conflict_iff (adj : Fin n → Fin n → Prop)
    (sym : ∀ i j, adj i j → adj j i) (irrefl : ∀ i, ¬ adj i i) (i j : Fin n) :
    Conflict (edgeAnswers adj) i j ↔ adj i j := by
  constructor
  · intro ⟨e, x, y, hx, hy, diff⟩
    unfold edgeAnswers at hx hy
    split at hx <;> (try split at hx) <;> split at hy <;> (try split at hy) <;>
      cases hx <;> cases hy <;> first
      | exact (diff rfl).elim
      | subst i; subst j; exact e.property.2
      | subst i; subst j; exact sym _ _ e.property.2
  · intro joined
    have ne : i ≠ j := by intro eq; cases eq; exact irrefl i joined
    cases Nat.lt_trichotomy i.val j.val with
    | inl lt =>
      let e : Edge adj := ⟨(i, j), lt, joined⟩
      exact ⟨e, false, true, if_pos rfl, (if_neg ne.symm).trans (if_pos rfl), Bool.false_ne_true⟩
    | inr rest =>
      cases rest with
      | inl eq => exact (ne (Fin.eq_of_val_eq eq)).elim
      | inr gt =>
        let e : Edge adj := ⟨(j, i), gt, sym i j joined⟩
        exact ⟨e, true, false, (if_neg ne).trans (if_pos rfl), if_pos rfl, Bool.noConfusion⟩

/-! ## Two reports and parity -/

/-- Two reports suffice exactly when a Boolean assignment has odd parity on every conflict pair. -/
theorem two_reporting_iff_differ (a : Answers n Q) :
    Reporting a 2 ↔ ∃ bit : Fin n → Bool, ∀ i j, Conflict a i j → addParity (bit i) (bit j) = true := by
  apply (reporting_iff_colourable a 2).trans
  constructor
  · intro ⟨colour, proper⟩
    have flip : ∀ x y : Fin 2, x ≠ y →
        addParity (decide (x.val = 1)) (decide (y.val = 1)) = true := by decide
    exact ⟨fun i => decide ((colour i).val = 1), fun i j h => flip _ _ (proper i j h)⟩
  · intro ⟨bit, differs⟩
    let index (b : Bool) : Fin 2 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have flip : ∀ x y : Bool, addParity x y = true → index x ≠ index y := by
      dsimp only [index]
      decide
    exact ⟨fun i => index (bit i), fun i j h => flip _ _ (differs i j h)⟩

/-- An ordered pair of conflicting contexts. -/
abbrev ConflictPair (a : Answers n Q) := {ij : Fin n × Fin n // Conflict a ij.1 ij.2}

/-- One Boolean variable per context and one odd parity equation per conflict pair. -/
def conflictParity (a : Answers n Q) : ParitySystem (ConflictPair a) Nat :=
  ⟨Gluing.Cycle.down n, fun e t => addParity (Nat.beq t e.val.1.val) (Nat.beq t e.val.2.val),
    fun _ => true⟩

/-- A conflict equation is met exactly when the two endpoint values have odd parity. -/
theorem conflictParity_support_iff (a : Answers n Q) (e : ConflictPair a) (v : Nat → Bool) :
    (conflictParity a).support e v ↔ addParity (v e.val.1.val) (v e.val.2.val) = true := by
  cases n with
  | zero => exact Fin.elim0 e.val.1
  | succ m =>
    have pair := Gluing.Cycle.value_pair m v e.val.1.isLt e.val.2.isLt
    exact ⟨fun h => pair.symm.trans h, fun h => pair.trans h⟩

/-- Two reports fit exactly when one assignment satisfies the conflict parity system. -/
theorem two_reporting_iff_parity (a : Answers n Q) :
    Reporting a 2 ↔ ∃ v : Nat → Bool, ∀ e, (conflictParity a).support e v := by
  apply (two_reporting_iff_differ a).trans
  constructor
  · intro ⟨bit, differs⟩
    let v (t : Nat) := if h : t < n then bit ⟨t, h⟩ else false
    have readAt (i : Fin n) : v i.val = bit i := dif_pos i.isLt
    refine ⟨v, fun e => (conflictParity_support_iff a e v).mpr ?_⟩
    rw [readAt e.val.1, readAt e.val.2]
    exact differs _ _ e.property
  · intro ⟨v, fits⟩
    exact ⟨fun i => v i.val, fun i j h => (conflictParity_support_iff a ⟨(i, j), h⟩ v).mp (fits _)⟩

/-- Given a complete list of conflict pairs, two reports fail exactly when a list of
conflict equations counts every context evenly but requires odd total parity. -/
theorem no_two_reports_iff_contradiction (a : Answers n Q) (pairs : List (ConflictPair a))
    (every : ∀ e, e ∈ pairs) : ¬ Reporting a 2 ↔ ∃ es, (conflictParity a).Contradicts es := by
  have distinct (m : Nat) : Distinct (Gluing.Cycle.down m) := by
    induction m with
    | zero => trivial
    | succ m ih => exact ⟨fun mem => Nat.lt_irrefl m (Gluing.Cycle.lt_of_mem_down mem), ih⟩
  exact (not_congr (two_reporting_iff_parity a)).trans ((conflictParity a).noGlobal_iff (distinct n) every)

/-- If two reports fit, a walk of `last` successive conflicts followed by a closing conflict
has an even number of conflicts (`last + 1`), including when it revisits a context. -/
theorem closed_conflict_walk_even {a : Answers n Q} (two : Reporting a 2)
    (walk : Nat → Fin n) (last : Nat) (step : ∀ i, i < last → Conflict a (walk i) (walk (i+1)))
    (close : Conflict a (walk last) (walk 0)) :
    Gluing.Cycle.polarity last (fun _ => true) true = false := by
  obtain ⟨bit, differs⟩ := (two_reporting_iff_differ a).mp two
  let v := fun i => bit (walk i)
  apply (Gluing.Cycle.met_iff_even last (fun _ => true) true).mp
  refine ⟨v, ?_⟩
  intro edge mem
  cases edge with
  | none =>
    exact (Gluing.Cycle.value_pair last v (Nat.lt_succ_self last) (Nat.zero_lt_succ last)).trans
      (differs _ _ close)
  | some i =>
    cases mem with
    | tail _ mapped =>
      obtain ⟨j, below, same⟩ := preimage_of_mem_map mapped
      cases same
      have lt := Gluing.Cycle.lt_of_mem_down below
      exact (Gluing.Cycle.value_pair last v (Nat.lt_succ_of_lt lt) (Nat.succ_lt_succ lt)).trans
        (differs _ _ (step _ lt))

/-! ## A five-cycle -/

abbrev CycleEdge (i j : Fin 5) : Prop :=
  (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

/-- The conflict graph of the edge questions in the WT Indian reading §E's example
is the five-cycle. Precisely consecutive vertices, including the last and first, conflict. -/
theorem cycle_conflict_iff (i j : Fin 5) :
    Conflict (edgeAnswers CycleEdge) i j ↔ CycleEdge i j :=
  edgeAnswers_conflict_iff CycleEdge (fun _ _ h => h.symm) (by decide) i j

/-- Omitting any vertex of the WT Indian reading §E's five-cycle leaves a path. Alternating
along that path gives two reports for every subfamily avoiding the omitted vertex. -/
theorem cycle_two_reports_of_omission (family : Fin n → Fin 5) (missing : Fin 5)
    (miss : ∀ i, family i ≠ missing) : Reporting (fun i => edgeAnswers CycleEdge (family i)) 2 := by
  let parity (v i : Fin 5) : Fin 2 := ⟨((i.val + 5 - v.val) % 5) % 2, Nat.mod_lt _ (by decide)⟩
  have alternates : ∀ v i j, i ≠ v → j ≠ v → CycleEdge i j → parity v i ≠ parity v j := by
    dsimp only [parity]
    decide
  apply (reporting_iff_colourable _ 2).mpr
  exact ⟨fun i => parity missing (family i), fun i j h =>
    alternates missing _ _ (miss i) (miss j) ((cycle_conflict_iff _ _).mp h)⟩

/-- Three reports suffice for the five-cycle of the WT Indian reading §E.
Two would give a closed walk with five differ relations, contrary to the cycle parity law. -/
theorem cycle_needs_three :
    Reporting (edgeAnswers CycleEdge) 3 ∧ ¬ Reporting (edgeAnswers CycleEdge) 2 := by
  constructor
  · let colour (i : Fin 5) : Fin 3 :=
      if i.val = 4 then ⟨2, by decide⟩
      else if i.val = 1 ∨ i.val = 3 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have proper : ∀ i j, CycleEdge i j → colour i ≠ colour j := by
      dsimp only [colour]
      decide
    exact (reporting_iff_colourable _ 3).mpr
      ⟨colour, fun i j h => proper i j ((cycle_conflict_iff i j).mp h)⟩
  · intro two
    let walk (i : Nat) : Fin 5 := ⟨i % 5, Nat.mod_lt _ (by decide)⟩
    have step : ∀ i : Fin 4, CycleEdge (walk i.val) (walk (i.val + 1)) := by
      dsimp only [walk]
      decide
    have close : CycleEdge (walk 4) (walk 0) := by dsimp only [walk]; decide
    exact Bool.noConfusion (closed_conflict_walk_even two walk 4
      (fun i lt => (cycle_conflict_iff _ _).mpr (step ⟨i, lt⟩)) ((cycle_conflict_iff _ _).mpr close))

/-- The five-cycle of the WT Indian reading §E admits an odd selection of conflicts
counting each vertex evenly. List the five edges in both directions and apply the
parity obstruction theorem to the failure of two reports. -/
theorem cycle_has_parity_contradiction :
    ∃ es, (conflictParity (edgeAnswers CycleEdge)).Contradicts es := by
  let pairs : List (ConflictPair (edgeAnswers CycleEdge)) := (List.finRange 5).flatMap fun i =>
    let j : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
    [⟨(i, j), (cycle_conflict_iff i j).mpr (.inl rfl)⟩,
     ⟨(j, i), (cycle_conflict_iff j i).mpr (.inr rfl)⟩]
  have covers : ∀ i j : Fin 5, CycleEdge i j →
      pairs.any (fun e => decide (e.val = (i, j))) = true := by
    dsimp only [pairs]
    decide
  apply (no_two_reports_iff_contradiction _ pairs ?_).mp cycle_needs_three.2
  intro e
  obtain ⟨p, mem, found⟩ := ListTests.any_true_iff.mp
    (covers e.val.1 e.val.2 ((cycle_conflict_iff _ _).mp e.property))
  exact (Subtype.ext (of_decide_eq_true found) : p = e) ▸ mem

/-! ## Respect as a context, and respect as part of the question -/

def potAnswers (i : Fin 2) (_ : Unit) : Option Bool := some (decide (i.val = 0))

/-- In the pot example motivated by Āptamīmāṃsā 14–16, 103–108, own form and
another form answer the bare question “is the pot?” oppositely. -/
theorem pot_needs_two : Reporting potAnswers 2 ∧ ¬ Reporting potAnswers 1 := by
  constructor
  · exact reporting_by_context potAnswers
  · intro one
    have agree := (one_reporting_iff_agree potAnswers).mp one
    exact Bool.noConfusion (agree ⟨0, by decide⟩ ⟨1, by decide⟩ () rfl rfl)

def beingAnswers (i : Fin 2) (inseparable : Bool) : Option Bool :=
  if decide (i.val = 0) = inseparable then some inseparable else none

/-- In Ten Approaches §2.2, Wŏnhyo explains how one party affirms being inseparable from
emptiness and the other denies being separate from it. One report fits the two predicates. -/
theorem distinguished_predicates_share_report : Reporting beingAnswers 1 := by
  let home (q : Bool) : Fin 2 := if q then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have covers : ∀ q, (contextual beingAnswers).within (home q) q := by
    intro q; cases q <;> rfl
  apply (one_reporting_iff_glues beingAnswers).mpr
  apply ((contextual beingAnswers).glues_iff_agree home covers ()).mpr
  change ∀ (i j : Fin 2) (q : Bool), (beingAnswers i q).isSome = true →
    (beingAnswers j q).isSome = true → (beingAnswers i q).getD false = (beingAnswers j q).getD false
  decide

/-- Each of the three Boolean inequalities in the WT Indian reading §E (Specker's
three openings, 1960) depends only on its own two boxes. Each pair of openings admits
a common assignment. All three together admit none. -/
theorem pairwise_possible_without_joint :
    Local Specker.within Specker.support ∧
    (∀ i j, ∃ v, Specker.support i v ∧ Specker.support j v) ∧ NoGlobal Specker.support := by
  refine ⟨Specker.local_, ?_, Specker.noGlobal⟩
  intro i j
  cases i <;> cases j <;> first
    | exact ⟨Specker.marks .a, by unfold Specker.support; decide, by unfold Specker.support; decide⟩
    | exact ⟨Specker.marks .b, by unfold Specker.support; decide, by unfold Specker.support; decide⟩
    | exact ⟨Specker.marks .c, by unfold Specker.support; decide, by unfold Specker.support; decide⟩

end StandpointReports
end Becoming
