import Renew

namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I]

/-- Exhibit a single infinite history. Later we quantify over *all*
effective reactions, including histories which backtrack. -/
structure Turn (I K : Type) where
  stock : Stock I K
  sender : I
  receiver : I
  third : I

namespace Turn

def valid (p : Turn I K) := Hub p.stock p.sender ∧ p.receiver ≠ p.sender ∧
  p.third ≠ p.sender ∧ p.third ≠ p.receiver
def advance (p : Turn I K) : Turn I K :=
  ⟨step p.stock p.sender p.receiver,p.receiver,p.third,p.sender⟩

theorem next {p : Turn I K} (h : p.valid) : p.advance.valid :=
  ⟨h.1.moves h.2.1,h.2.2.2,h.2.1.symm,h.2.2.1.symm⟩

def atTurn (p : Turn I K) (n : Nat) := advance^[n] p

theorem iterate {p : Turn I K} (h : p.valid) (n : Nat) : (p.atTurn n).valid := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [atTurn,Function.iterate_succ_apply']
    exact next ih

/-- Each sender actually runs out in the paid substep. The next
oriented use was impossible immediately before the current event. -/
theorem ongoing {p : Turn I K} (h : p.valid) (n : Nat) :
    let z := p.atTurn n
    let q := p.atTurn (n+1)
    React z.stock z.sender z.receiver q.stock ∧ q.stock ≠ z.stock ∧
      pay z.stock z.sender z.receiver z.sender = (fun _ => 0) ∧
      New z.stock q.stock q.sender q.receiver ∧
      React q.stock q.sender q.receiver (p.atTurn (n+2)).stock := by
  have z := iterate h n
  have w := iterate h (n+1)
  have last := w.1.fire w.2.1
  rw [show p.atTurn (n+2) = (p.atTurn (n+1)).advance by
    rw [atTurn,Function.iterate_succ_apply']; rfl]
  refine ⟨?_,?_,spent (z.1.link _ z.2.1),?_,last⟩
  all_goals rw [show p.atTurn (n+1) = (p.atTurn n).advance by
    rw [atTurn,Function.iterate_succ_apply']; rfl]
  · exact z.1.fire z.2.1
  · exact (z.1.changes (z.1.forward z.2.1)).mpr rfl
  · exact (z.1.fresh z.2.1).mpr ⟨rfl,z.2.2.2,z.2.2.1⟩

end Turn

/-- The proof does not need the displayed rotation. It applies also to
every other reachable history built by effective reactions. -/
theorem always_an_opening {s t : Stock I K} {m i j : I}
    (three : ∀ i j : I, i ≠ j → ∃ a, a ≠ i ∧ a ≠ j)
    (h : Hub s m) (e : React s i j t) (diff : t ≠ s) :
    Hub t j ∧ ∃ a, New s t j a ∧
      (∀ (v : Values I) (x : ℤ), exchange t (adjust v j x) [(j,a)] a =
        exchange t v [(j,a)] a + x) := by
  obtain ⟨rfl,ne,rfl⟩ := h.effective.mp ⟨e,diff⟩
  obtain ⟨a,l,r⟩ := three i j ne.symm
  exact ⟨h.moves ne,a,(h.fresh ne).mpr ⟨rfl,r,l⟩,
    fun v x => (h.delivers ne l r v x).2.2⟩

end Division.Return

namespace Division.Demo
open Division.Return

def startTurn : Turn I K := ⟨line,m,b,a⟩

theorem reaches : Grown startTurn.stock ∧ startTurn.valid := by
  refine ⟨origin,⟨?_,?_,?_,?_⟩,by decide,by decide,by decide⟩
  · change 1 < -gain (line m) (line m)
    rw [length_two]; decide
  · rintro (_|(_|⟨⟩)) ne
    · simp [startTurn,size,gain,three,line,Fintype.sum_option]
    · exact False.elim (ne rfl)
    · simp [startTurn,size,gain,three,line,Fintype.sum_option]
  · rintro (_|(_|⟨⟩)) ne
    · change gain (line m) (line a) = 1
      rw [swap,line,am]; decide
    · exact False.elim (ne rfl)
    · exact unit_mb
  · rintro (_|(_|⟨⟩)) (_|(_|⟨⟩)) l r d <;>
      first | exact False.elim (l rfl) | exact False.elim (r rfl) |
        exact False.elim (d rfl) | simp [startTurn,gain,line,three,Fintype.sum_option]

theorem only_new (n : Nat) (i j : I) :
    let z := startTurn.atTurn n
    let q := startTurn.atTurn (n+1)
    New z.stock q.stock i j ↔ i = q.sender ∧ j = q.receiver := by
  have h := Turn.iterate reaches.2 n
  rw [show startTurn.atTurn (n+1) = (startTurn.atTurn n).advance by
    rw [Turn.atTurn,Function.iterate_succ_apply']; rfl]
  change New (startTurn.atTurn n).stock (step _ _ _) i j ↔ _
  rw [h.1.fresh h.2.1]
  have all (a b c j : I) (p : b ≠ a) (q : c ≠ a) (r : c ≠ b) :
      j ≠ b ∧ j ≠ a ↔ j = c := by
    revert a b c j
    simp [I,Option.forall]
  rw [all _ _ _ _ h.2.1 h.2.2.1 h.2.2.2]
  rfl

end Division.Demo
