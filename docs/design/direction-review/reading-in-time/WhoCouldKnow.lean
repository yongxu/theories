import ContactEvidence
import LostCombination

/-! Start with which joint continuations really disappear. For one
minimal lost combination, derive exactly which contact schedules could
preserve the evidence across every allowed terminal erasure. -/
set_option autoImplicit false
namespace InTime.Spread
open Missing JointDecision Intrinsic Intrinsic.System Possibility

variable {I : Type} {E S : Type*} [DecidableEq I]
  {D : System S} {a : E → S} {x y : S}
  {v : I → E → Prop} {allowed : (I → Prop) → Prop}

/-- All the local memories, initial readings, contact operations and
the final joint decision may be designed. Only the opportunities,
initial access and permitted erasures are fixed. -/
def achievable (v : I → E → Prop) (pairs : List (I × I))
    (allowed : (I → Prop) → Prop) (issue : (E → Prop) → Prop) :=
  ∃ (V : Type) (input : (E → Prop) → I → V) (L : List (Contact I V)),
    respects v input ∧ orderOf L = pairs ∧
    possible (fun q => run L (input q)) allowed (fun q answer => answer ↔ issue q)

def survives (pairs : List (I × I)) (v : I → E → Prop) (allowed : (I → Prop) → Prop) :=
  ∀ e l, allowed l → ∃ i, ¬ l i ∧ toDate pairs v i e

/-- Absence of an expected report is different from a report certifying
that a demand is absent. -/
def unanimous (z : I → Option Bool) := ∀ i, z i ≠ some false

omit [DecidableEq I] in
theorem certified {q : E → Prop} {l : I → Prop} :
    unanimous (erase l (allHere v q)) ↔ ∀ i, ¬ l i → ∀ e, v i e → q e := by
  classical
  constructor
  · intro ok i live
    apply (here v q i).mp
    have h := ok i
    simpa [erase, live] using h
  · intro all i
    by_cases h : l i
    · simp [erase,h]
    · simp [erase,h,(here v q i).mpr (all i h)]

theorem essential {issue : (E → Prop) → Prop} {pairs : List (I × I)}
    (can : achievable v pairs allowed issue) (e : E)
    (sensitive : ∃ p q : E → Prop, issue p ∧ ¬ issue q ∧ ∀ d, d ≠ e → (p d ↔ q d))
    (l : I → Prop) (valid : allowed l) :
    ∃ i, ¬ l i ∧ toDate pairs v i e := by
  classical
  obtain ⟨_, input, L, localInput, rfl, decideOn, correct⟩ := can
  obtain ⟨p, q, yes, no, other⟩ := sensitive
  by_contra! missing
  have equal : erase l (run L (input p)) = erase l (run L (input q)) := by
    refine same.mpr ⟨rfl, fun i live => stillLocal L localInput p q i ?_⟩
    intro d seen
    exact other d (by rintro rfl; exact missing i live seen)
  have affirm := (correct p l valid).mpr yes
  rw [equal] at affirm
  exact no ((correct q l valid).mp affirm)

theorem oneBit (h : Critical D a x y) {pairs : List (I × I)}
    (enough : survives pairs v allowed) (q : E → Prop) (l : I → Prop) (valid : allowed l) :
    unanimous (erase l (run (pairs.map compareAt) (allHere v q))) ↔ loss D a x y q := by
  rw [gathered, certified, h.lossIff]
  constructor
  · intro all e
    obtain ⟨i, live, sees⟩ := enough e l valid
    exact all i live e sees
  · exact fun all _ _ e _ => all e

/-- Finite or infinite request families. No conjunctive objective is
assumed for a general question. Here it follows from minimal loss. -/
theorem opportunityIff (h : Critical D a x y) (pairs : List (I × I)) :
    achievable v pairs allowed (loss D a x y) ↔ survives pairs v allowed := by
  constructor
  · intro can e
    apply essential can e
    refine ⟨fun _ => True, fun d => d ≠ e, (h.lossIff _).mpr (fun _ => trivial),
      fun bad => (h.lossIff _).mp bad e rfl, fun d diff => ?_⟩
    exact iff_of_true trivial diff
  · intro enough
    refine ⟨Bool, allHere v, pairs.map compareAt, localBit v, ?_, unanimous, oneBit h enough⟩
    simp [orderOf, List.map_map, Function.comp_def, compareAt]

/-- A change from x to y which fails to preserve joint possibilities
already supplies a nonempty family to test. The experiment still needs
a choice of sites, observation rights, opportunities and losses. -/
theorem fromChange (laws : D.Laws) (lost : ¬ Keeps D x y) :
    ∃ xs : List D.Event, xs ≠ [] ∧
      let source := restrictTo (fun e : D.Event => e.val) xs
      Critical D source x y ∧
      ∀ (access : I → {e // e ∈ xs} → Prop) (pairs : List (I × I)) (masks : (I → Prop) → Prop),
        achievable access pairs masks (loss D source x y) ↔ survives pairs access masks := by
  obtain ⟨xs, ne, key⟩ := (JointDecision.intrinsic laws).mp lost
  exact ⟨xs, ne, key, fun _ pairs _ => opportunityIff key pairs⟩

end InTime.Spread
