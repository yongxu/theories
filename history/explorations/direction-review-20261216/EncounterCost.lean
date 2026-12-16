import EncounterStart

/-!
# The cost of finding out whether a reference exists

Plans can adapt to both four-site windows, wait, hit either or both lines,
and light an arbitrary integer on either line. There is no bound on the depth
of a finite plan. Only writes are counted. Even the lower bound asks for just
two one-bit tests on each line, not restoration of an invisible state.
-/

namespace EncounterCost

open Dao.Core.LocalRegeneration hiding run
open EncounterTrace EncounterRenewal EncounterStart

def Good (m : Bool) (s : State) := register s = false ∧ register (hit s) = m

def Keeps (here : Bool) (z : Result) :=
  Good here z.state.1 ∧ Good (!here) z.state.2

private theorem fitsGood {m : Bool} {s : State} (h : Fits m s) : Good m s := by
  obtain ⟨p,h⟩ := h
  constructor
  · unfold register right
    rw [h 1,h 2]
    cases m <;> cases p <;> rfl
  · have k : Same (hit s) (used m (!p)) := by
      apply (h.remove [1,2]).step.trans
      cases m
      · exact (strikes p).1
      · exact (strikes p).2.1
    exact (oneWrite k).1

theorem sufficient {m : Bool} {z : Result} (h : Leaves m z) : Keeps m z :=
  ⟨fitsGood h.2.1,fitsGood h.2.2⟩

private def Lost (m : Bool) (s : State) : Prop :=
  (∃ p, Same s (twice p)) ∨ (m = false ∧ Fits true s)

private theorem touched {s : State} {m : Bool} (h : Fits m s) : Lost m (hit s) := by
  obtain ⟨p,h⟩ := h
  cases m
  · exact .inr ⟨rfl, !p, (h.remove [1,2]).step.trans (strikes p).1⟩
  · exact .inl ⟨!p, (h.remove [1,2]).step.trans (strikes p).2.1⟩

private theorem stable {s : State} {m : Bool} (h : Lost m s) (a : Bool) :
    Lost m (move s a) := by
  rcases h with ⟨p,h⟩ | ⟨eq,p,h⟩
  · left
    refine ⟨!p,?_⟩
    cases a
    · exact h.step.trans (cycles p).2.2
    · exact (h.remove [1,2]).step.trans (strikes p).2.2
  · cases a
    · exact .inr ⟨eq,!p,h.step.trans (cycles p).2.1⟩
    · exact .inl ⟨!p,(h.remove [1,2]).step.trans (strikes p).2.1⟩

private theorem incompatible {s : State} {m : Bool} (h : Lost m s) (ok : Good m s) :
    False := by
  rcases h with ⟨p,h⟩ | ⟨rfl,k⟩
  · exact Bool.noConfusion (ok.1.symm.trans (oneWrite (m := true) (p := p) h).1)
  · exact Bool.noConfusion (ok.2.symm.trans (fitsGood k).2)

private theorem required (k : Plan) (i m : Bool) (x : Pair) (bad : Lost m (side x i))
    (good : Good m (side (run k x).state i)) : i ∈ (run k x).bill := by
  induction k generalizing x with
  | done => exact False.elim (incompatible bad good)
  | look f ih => exact ih (eyes x) x bad good
  | advance l r _ ih =>
    apply ih (turn x l r) _ good
    cases i
    · exact stable bad l
    · exact stable bad r
  | light b j _ ih =>
    by_cases eq : i = b
    · cases eq
      exact .head _
    · apply List.Mem.tail _ (ih (put x b j) _ good)
      cases i <;> cases b <;> first | exact bad | exact False.elim (eq rfl)

private theorem waitOne {m p : Bool} {s : State} (h : Same s (base m p)) :
    Same (step s) (base m (!p)) := by
  apply h.step.trans
  cases m
  · exact (cycles p).1
  · exact (cycles p).2.1

/-- The plans can write arbitrarily on the incoming line. Until they touch
or write on the other line, the two runs still agree on every observation.
Touching the other line creates a debt there. A write already pays the bound. -/
private theorem other (k : Plan) (m : Bool) (s u v : State) (p : Bool)
    (hu : Same u (base m p)) (hv : Same v (base (!m) p))
    (ok : Keeps (!m) (run k (s,u))) (alt : Keeps m (run k (s,v))) :
    true ∈ (run k (s,u)).bill := by
  induction k generalizing s u v p with
  | done =>
    have clash : (!m) = m := ok.1.2.symm.trans alt.1.2
    cases m <;> exact Bool.noConfusion clash
  | look f ih =>
    have e : eyes (s,v) = eyes (s,u) := by
      unfold eyes
      change (central s, central v) = (central s, central u)
      rw [hu.central,hv.central]
      cases m <;> cases p <;> rfl
    rw [run,e] at alt
    exact ih (eyes (s,u)) s u v p hu hv ok alt
  | light b i k ih =>
    cases b
    · exact .tail _ (ih (addAt s i) u v p hu hv ok alt)
    · exact .head _
  | advance l r k ih =>
    cases r
    · exact ih (move s l) (step u) (step v) (!p) (waitOne hu) (waitOne hv) ok alt
    · have debt := touched (m := m) (s := u) ⟨p,hu⟩
      have g := ok.2
      have e : (!(!m)) = m := by cases m <;> rfl
      rw [e] at g
      exact required k true m (turn (s,u) l true) debt g

/-- The incoming line is fresh in both cases. The other line may already
be marked. The same controller must work for both, including identical phases. -/
def arrive (p q m : Bool) : Pair := turn (fresh p, base m q) true false

theorem bothPay (k : Plan) (p q : Bool)
    (init : Keeps true (run k (arrive p q false)))
    (later : Keeps false (run k (arrive p q true))) :
    true ∈ (run k (arrive p q false)).bill ∧
    false ∈ (run k (arrive p q true)).bill ∧ true ∈ (run k (arrive p q true)).bill := by
  have f : Same (step (fresh q)) (base false (!q)) := (cycles q).1
  have u : Same (step (once q)) (base true (!q)) := (cycles q).2.1
  refine ⟨other k false (hit (fresh p)) _ _ (!q) f u init later,?_,
    other k true (hit (fresh p)) _ _ (!q) u f later init⟩
  exact required k false false (arrive p q true)
    (touched (s := fresh p) (m := false) ⟨p,fun _ => rfl⟩) later.1

theorem returningPays (k : Plan) (p q : Bool)
    (ok : Keeps true (run k (turn (once p,fresh q) true false))) :
    false ∈ (run k (turn (once p,fresh q) true false)).bill :=
  required k false true _ (touched (s := once p) (m := true) ⟨p,fun _ => rfl⟩) ok.1

#print axioms sufficient
#print axioms bothPay
#print axioms returningPays

end EncounterCost
