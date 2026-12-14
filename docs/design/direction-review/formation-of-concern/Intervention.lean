import Crossing

set_option autoImplicit false

namespace Concern.Reaction
universe u v w z
variable {A : Type u} {B : Type v} {U : Type w} {D : Type z}

/-- An unmeasured tilt toward one port may change arbitrarily between
    histories. Its direction of effect is common to both presentations.
    The predictions may use every answer to every finite old experiment,
    and may depend arbitrarily on the routing of the consequences. -/
structure Drift (m : Apparatus A B U D) (L : Type) where
  le : L → L → Prop
  total : ∀ i j, le i j ∨ le j i
  level : Trace A B → L
  predictsLeft : (Bool → List U → D) → L → Bool → Prop
  mono : ∀ msgs i j route, le i j →
    predictsLeft msgs i route → predictsLeft msgs j route

variable {m : Apparatus A B U D} {L : Type}

def Drift.fits (model : Drift m L) (run : Trace A B → Bool → Pulses) :=
  ∀ h route,
    (Left (run h route) → model.predictsLeft (answers m h) (model.level h) route) ∧
    (Right (run h route) → ¬ model.predictsLeft (answers m h) (model.level h) route)

/-- Both routings matter. A single one could always be explained by
    moving the hidden bias toward the winning port. -/
theorem crossing_refutes {run : Trace A B → Bool → Pulses} {p q : Trace A B}
    (cross : Cross run p q) (same : Same p q) (tests : SeparateTests m)
    (model : Drift m L) : ¬ model.fits run := by
  intro fit
  have messages : answers m p = answers m q :=
    funext fun side => funext (trace_control tests same side)
  rcases model.total (model.level p) (model.level q) with pq | qp
  · have h := (fit p true).1 cross.1.1
    rw [messages] at h
    exact (fit q true).2 cross.2.1 (model.mono _ _ _ _ pq h)
  · have h := (fit q false).1 cross.2.2
    rw [← messages] at h
    exact (fit p false).2 cross.1.2 (model.mono _ _ _ _ qp h)

/-- A concrete family of old interventions. Replace each component by
    an arbitrary function of itself. Independently query either list, with
    all repetitions retained and order ignored. -/
def separateLab (A : Type u) (B : Type v) :
    Apparatus A B ((A → A) × (B → B)) ((List A → Prop) × (List B → Prop)) where
  step f h := h.map (fun (i,j) => (f.1 i, f.2 j))
  report h _ := (List.Perm (h.map Prod.fst),List.Perm (h.map Prod.snd))

private theorem perm_view {X : Type u} {h k : List X} (eq : h.Perm k) :
    List.Perm h = List.Perm k :=
  funext fun _ => propext ⟨fun a => eq.symm.trans a, fun b => eq.trans b⟩

theorem lab_ok : SeparateTests (separateLab A B) := by
  constructor
  · intro h k same side
    simp only [separateLab,perm_view same.1,perm_view same.2]
  · intro h k same f
    have l := same.1.map f.1
    have r := same.2.map f.2
    simp only [List.map_map] at l r
    simp only [Same,separateLab,List.map_map]
    exact ⟨l,r⟩

variable [DecidableEq A] [DecidableEq B]

theorem no_drift (a c : A) (b d : B) (ac : a ≠ c) (bd : b ≠ d)
    (n : Nat) (z : Pulses) (band : -(2 * (n : Int)) < diff z ∧ diff z < 2 * (n : Int))
    (tests : SeparateTests m) (model : Drift m L) :
    ¬ model.fits (present a b d z) := by
  have crossed := (cross_iff a c b d ac bd n z).2 band
  obtain ⟨hp,hq⟩ := fork a c b d n
  have common := And.intro (hp.same.1.symm.trans hq.same.1) (hp.same.2.symm.trans hq.same.2)
  exact crossing_refutes crossed common tests model

/-- Erase the first feature during recall, leaving all the second
    features and both physical pathways available for inspection. -/
def mask (t : Trace A B) : Trace Unit B := t.map fun p => ((),p.2)

omit [DecidableEq A] in
theorem masked_equal {p q : Trace A B} (same : Same p q) (b d : B) (z : Pulses)
    (route : Bool) :
    diff (present () b d z (mask p) route) = diff (present () b d z (mask q) route) := by
  have eq := same.2.map (fun j => ((),j))
  simp only [List.map_map] at eq
  unfold present
  rw [diff_mix,diff_mix]
  cases route <;> exact congrArg (diff z + ·) (pool_perm _ eq)

omit [DecidableEq A] in
theorem mask_stack (a c : A) (b d : B) (bd : b ≠ d) (j : Nat) (h : Trace A B) :
    diff (evoke () b d (mask (stack a c b d j h))) =
       diff (evoke () b d (mask h)) ∧
    diff (evoke () b d (mask (stack a c d b j h))) =
       diff (evoke () b d (mask h)) := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    unfold evoke mask at *
    simp only [stack,List.map_cons,pool,diff_mix] at *
    simp [matchPair,diff,bd,Ne.symm bd] at *
    omega

omit [DecidableEq A] in
/-- Under the same deletion the second feature is still available. Even
    at untested rearrangements the contested difference vanishes. -/
theorem mask_neutral (a c : A) (b d : B) (bd : b ≠ d) (n : Nat) (z : Pulses)
    {h : Trace A B} (same : Same h (source a c b d n)) (route : Bool) :
    diff (present () b d z (mask h) route) = diff z := by
  rw [masked_equal same b d z route]
  have zero : diff (evoke () b d (mask (source a c b d n))) = 0 := by
    unfold source square
    rw [(mask_stack a c b d bd n _).1,(mask_stack a c b d bd n _).2,
        (mask_stack a c b d bd 1 _).1,(mask_stack a c b d bd 1 _).2]
    rfl
  unfold present
  rw [diff_mix,reroute () b d]
  cases route <;> simp [diff,swap] at * <;> omega

end Concern.Reaction
