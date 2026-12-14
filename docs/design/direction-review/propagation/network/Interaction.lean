import Programs

/-! Total depth, including the observation window. Between control
steps an external tester may inspect and reset the whole shallow
array, remember any past answers and select the next switch. -/
namespace Relay.TrackPlan
noncomputable section
variable {G C : Type*} [AddCommGroup G] {D H : TrackPlan G}

abbrev View (G : Type*) (k : ℕ) := {i : Site G // i.2.1 ≤ k} → Bool

def see (k : ℕ) (x : State G) : View G k := fun i => x i.val

def Agree (r : ℕ) (x y : State G) := ∀ i : Site G, i.2.1 ≤ r → x i = y i

def overwrite {k : ℕ} (v : View G k) (x : State G) : State G :=
  fun i => if h : i.2.1 ≤ k then v ⟨i,h⟩ else x i

abbrev Policy (G C : Type*) (k : ℕ) := C → View G k → C × View G k × Key

def session (D : TrackPlan G) {k : ℕ} (choose : Policy G C k) :
    ℕ → C → State G → C × View G k
  | 0,c,x => (c,see k x)
  | n+1,c,x =>
    let r := choose c (see k x)
    session D choose n r.1 (D.act r.2.2 (overwrite r.2.1 x))

omit [AddCommGroup G] in
theorem Agree.seen {x y : State G} {k r : ℕ} (p : Agree r x y) (le : k ≤ r) :
    see k x = see k y := funext fun i => p i.val (i.property.trans le)

omit [AddCommGroup G] in
theorem Agree.replace {x y : State G} {k r : ℕ} (p : Agree r x y) (v : View G k) :
    Agree r (overwrite v x) (overwrite v y) := by
  intro i h
  unfold overwrite
  split
  · rfl
  · exact p i h

variable {N : ℕ}

theorem Indistinguishable.advance (p : D.Indistinguishable H N) {r : ℕ} (h : r+1 ≤ N)
    (d : Key) {x y : State G} (a : Agree (r+1) x y) : Agree r (D.act d x) (H.act d y) := by
  intro i le
  have q : D.act d y i = H.act d y i := p [d] i y (by simp; omega)
  exact (a _ ((D.level d i).trans (by omega))).trans q

theorem Indistinguishable.adaptive (p : D.Indistinguishable H N) {k : ℕ}
    (choose : Policy G C k) (n : ℕ) (c : C) {x y : State G} (budget : k+n ≤ N)
    (same : Agree (k+n) x y) :
    D.session choose n c x = H.session choose n c y := by
  induction n generalizing c x y with
  | zero => simp only [session,same.seen (show k ≤ k+0 from le_rfl)]
  | succ n ih =>
    have views := same.seen (show k ≤ k+(n+1) by omega)
    rw [session,session,views]
    exact ih _ (by omega) (p.advance budget _ (same.replace _))

end
end Relay.TrackPlan
