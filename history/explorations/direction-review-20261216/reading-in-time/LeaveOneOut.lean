import MissingEvidence
import ReadAfter
import BothMayObject

/-! Both parties may write before the remaining paid contacts. One
terminal report can be absent. A single downstream call is available;
the two parties are not both allowed to execute that call on their own. -/
set_option autoImplicit false
namespace InTime.WhoActs
open Division InTime.Missing Composite JointDecision.Attempts
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {i j : I}
  {G : Type*} [Group G] [DecidableEq G] {d : Two G} {h : Past}

/-- Data held by two sites just before the first post-request contact. -/
def writeBoth (v : Values I) (i j : I) (q : Bool × Bool) :=
  adjust (adjust v i (request q.1)) j (request q.2)

theorem written (ne : i ≠ j) (v : Values I) (q : Bool × Bool) :
    writeBoth v i j q i + writeBoth v i j q j = v i + v j + request q.1 + request q.2 := by
  simp [writeBoth, adjust, spike, ne, ne.symm]
  ring

def reports (s : Stock I K) (v : Values I) (i j : I) (L : Division.Plan I)
    (q : Bool × Bool) (right : Bool) :=
  exchange s (writeBoth v i j q) L (if right then j else i)

def oneLeft (l : Bool → Prop) := ¬ l false ∨ ¬ l true

def mandate (d : Two G) (h : Past) (q : Bool × Bool)
    (reply : Option (JointDecision.Attempts.Plan G)) :=
  if q.1 || q.2 then reply = none ∨ ∃ t, reply = some t ∧ keepExit d h t
  else ∃ t, reply = some t ∧ restore d h t

def actFrom {X : Type*} (g : ℤ) (a b : X) (z : ℤ) :=
  let t := readAfter g z
  if t = -1 then some a else if t = 1 then some b else none

def onSurvivor {X : Type*} (g : ℤ) (a b : X) (inbox : Bool → Option ℤ) :=
  match inbox false with
  | some z => actFrom g a b z
  | none => (inbox true).bind (actFrom g a b)

/-- The same local reader works for either survivor, any split,
any length and any switch pattern containing both directions. -/
theorem fromEither (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 10 ≤ gain (s i) (s j)) (v : Values I) (L : Division.Plan I)
    (inside : internalTo i j L) (both : (i,j) ∈ L ∧ (j,i) ∈ L)
    {a b : JointDecision.Attempts.Plan G}
    (targets : (v i + v j = -1 ∧ restore d h a) ∨ (v i + v j = 1 ∧ restore d h b))
    (q : Bool × Bool) (r : Bool) :
    mandate d h q (actFrom (gain (s i) (s j)) a b (reports s v i j L q r)) := by
  have ok : fits (gain (s i) (s j)) (writeBoth v i j q i + writeBoth v i j q j) := by
    rw [written ne]
    obtain ⟨x,y⟩ := q
    have sign := targets.imp And.left And.left
    cases x <;> cases y <;> simp only [fits, request, Bool.false_eq_true, if_true, if_false] <;> omega
  obtain ⟨_, left, right⟩ := readAtEither ne opp (by omega) _ _ inside both ok
  have dec : readAfter (gain (s i) (s j)) (reports s v i j L q r) =
      v i + v j + request q.1 + request q.2 := by
    rw [← written ne v q]
    cases r
    · exact left
    · exact right
  unfold actFrom
  rw [dec]
  obtain ⟨x,y⟩ := q
  rcases targets with ⟨t, done⟩ | ⟨t, done⟩ <;> rw [t] <;>
    cases x <;> cases y <;> first | exact ⟨_, rfl, done⟩ | exact .inl rfl

/-- If k has not received, varying the other site's reading cannot
change k. The response rows here evolve independently of the readings. -/
theorem noInput (s : Stock I K) (L : Division.Plan I)
    (inside : internalTo i j L) (noneIn : (j,i) ∉ L)
    (v w : Values I) (same : v i = w i) :
    exchange s v L i = exchange s w L i := by
  induction L generalizing s v w with
  | nil => exact same
  | cons p L ih =>
    have eq := (inside p (.head _)).resolve_right (fun e => noneIn (e ▸ List.mem_cons_self))
    subst p
    rw [exchange, exchange]
    exact ih _ (fun a h => inside a (List.mem_cons_of_mem _ h))
      (fun h => noneIn (List.mem_cons_of_mem _ h)) _ _ (by simp [pass,same])

private theorem incompatibleActs (d : Two G) (h : Past) {q : Bool × Bool}
    (stop : (q.1 || q.2) = true) {p : Option (JointDecision.Attempts.Plan G)}
    (yes : mandate d h (false,false) p) (no : mandate d h q p) : False := by
  obtain ⟨a, rfl, result⟩ := (show ∃ t, p = some t ∧ restore d h t from yes)
  rw [mandate, if_pos stop] at no
  rcases no with bad | ⟨b, e, stay⟩
  · contradiction
  · exact changesScene result (Option.some.inj e ▸ stay)

/-- This direction rules out even arbitrary joint postprocessing keyed
to a particular split and history. It suffices to hide the other site. -/
theorem mustReturn (ne : i ≠ j) (s : Stock I K) (v : Values I)
    (L : Division.Plan I) (inside : internalTo i j L)
    (win : possible (reports s v i j L) oneLeft (mandate d h)) :
    (i,j) ∈ L ∧ (j,i) ∈ L := by
  classical
  obtain ⟨reader, good⟩ := win
  have conflict (r : Bool) (q : Bool × Bool) (stop : (q.1 || q.2) = true)
      (agree : reports s v i j L (false,false) r = reports s v i j L q r) : False := by
    let hide := fun a => a ≠ r
    have live : oneLeft hide := by cases r <;> simp [oneLeft, hide]
    have eq : erase hide (reports s v i j L (false,false)) = erase hide (reports s v i j L q) :=
      Missing.same.mpr ⟨rfl, fun k visible => by
        have : k = r := Classical.byContradiction visible
        rwa [this]⟩
    have yes := good (false,false) _ live
    rw [eq] at yes
    exact incompatibleActs d h stop yes (good q _ live)
  constructor
  · by_contra no
    apply conflict true (true,false) rfl
    apply noInput (i := j) (j := i) s L (fun a e => (inside a e).symm) no
    simp [writeBoth, adjust, spike, ne.symm]
  · by_contra no
    apply conflict false (false,true) rfl
    apply noInput s L inside no
    simp [writeBoth, adjust, spike, ne]

theorem roundTripIff (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 10 ≤ gain (s i) (s j)) (v : Values I) (L : Division.Plan I)
    (inside : internalTo i j L) {a b : JointDecision.Attempts.Plan G}
    (targets : (v i + v j = -1 ∧ restore d h a) ∨ (v i + v j = 1 ∧ restore d h b)) :
    possible (reports s v i j L) oneLeft (mandate d h) ↔ (i,j) ∈ L ∧ (j,i) ∈ L := by
  classical
  refine ⟨mustReturn ne s v L inside, fun both => ⟨onSurvivor (gain (s i) (s j)) a b, ?_⟩⟩
  intro q l live
  have each := fromEither ne opp big v L inside both targets q
  by_cases off : l false
  · have yes := live.resolve_left (not_not.mpr off)
    simpa [onSurvivor, Missing.erase, off, yes] using each true
  · simpa [onSurvivor, Missing.erase, off] using each false

end InTime.WhoActs
