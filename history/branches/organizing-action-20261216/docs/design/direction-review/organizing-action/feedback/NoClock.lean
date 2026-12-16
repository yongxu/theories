import NewPartners

/-! No message on silence. Even the fact that a beat passed is
unavailable. The end is still supplied by the handoff to the next job. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback
namespace PulsesOnly

variable {S : Type}

def listen (step : S → Bool → S) (x : S) : Option Bool → S
  | some b => step x b
  | none => x

def Works (step : S → Bool → S) (out : S → Bool) (x : S) :=
  ∀ h d, size h ≤ 1 → out ((reports h d).foldl (listen step) x) = wire d

theorem required {step : S → Bool → S} {out : S → Bool} {x : S}
    (ok : Works step out x) (z : Int) (low : z.natAbs ≤ 1) (b : Bool) :
    out ((smallLog z b).foldl (listen step) x) = b := by
  obtain ⟨h,p⟩ := realize z
  obtain ⟨d,_,u⟩ := realizable 0 b
  have l : size h ≤ 1 := by rw [size,p]; exact low
  have e := ok h d l
  rw [short_report _ _ l,u,p] at e
  exact e

/-- A negative pulse must sometimes change the future response while
leaving the present route untouched. The two histories can be told
apart by a common suffix of at most two active pulses. -/
theorem hidden {step : S → Bool → S} {out : S → Bool} {x : S}
    (initial : out x = false) (ok : Works step out x) :
    ∃ t, (t = x ∨ t = step x true) ∧ out t = out (step t false) ∧
      (out (step t true) ≠ out (step (step t false) true) ∨
       out (step (step t true) false) ≠ out (step (step (step t false) true) false)) := by
  have a : out (step x false) = false := required ok 0 (by decide) false
  have b : out (step x true) = true := required ok 0 (by decide) true
  have c : out (step (step x true) true) = true := required ok 1 (by decide) true
  have d : out (step (step (step x true) false) true) = false := required ok 1 (by decide) false
  have e : out (step (step (step x false) true) false) = true := by simpa [smallLog,listen] using required ok (-1) (by decide) true
  cases test : out (step (step x true) false)
  · exact ⟨x,.inl rfl,initial.trans a.symm,.inr (by rw [test,e]; decide)⟩
  · exact ⟨step x true,.inr rfl,b.trans test.symm,.inl (by rw [c,d]; decide)⟩

/-- Three pairwise different reachable states, including two with
the same present route. -/
theorem at_least_three {step : S → Bool → S} {out : S → Bool} {x : S}
    (initial : out x = false) (ok : Works step out x) :
    ∃ t, (t = x ∨ t = step x true) ∧ out t = out (step t false) ∧
      t ≠ step t false ∧ out (step x (!out t)) ≠ out t := by
  obtain ⟨t,r,u,v⟩ := hidden initial ok
  refine ⟨t,r,u,?_,?_⟩
  · intro eq
    generalize f : step t false = a at v
    rw [← eq.trans f] at v
    simp at v
  · have test (b : Bool) : out (step x b) = b := required ok 0 (by decide) b
    rw [test]; simp

/-- For append-only histories a change like this must take at least
two recorded events on one pulse, even if the learner can inspect
its entire private history. -/
theorem cost (record : H → Bool → H)
    (ok : Works (fun m b => (record m b).foldl add m) wire []) :
    ∃ m, (m = [] ∨ m = (record [] true).foldl add []) ∧ 2 ≤ (record m false).length := by
  obtain ⟨m,reach,same,diff,_⟩ := at_least_three (by rfl) ok
  refine ⟨m,reach,?_⟩
  have nz : (record m false).length ≠ 0 := by
    intro z
    have nil := List.eq_nil_of_length_eq_zero z
    exact diff (by rw [nil]; rfl)
  rw [wire,wire,length_after,Bool.eq_iff_iff] at same
  simp only [decide_eq_true_eq] at same
  omega

/-- Three states, represented by the current internal trace's port.
The externally used route is crossed in either live state. -/
def update : Option Bool → Bool → Option Bool
  | none, b => if b then some false else none
  | some false, b => if b then some false else some true
  | some true, _ => none

theorem enough : Works update Option.isSome none := by
  intro h d low
  rw [short_report h d low,smallLog]
  split
  · cases wire d <;> rfl
  · split <;> cases wire d <;> rfl

/-- A realization by the old physical events. In the second live
state, spend the active unit. A change from one live state to the
other spends and then receives one pulse. -/
def pulse (m : H) (b : Bool) : H :=
  match port m with
  | none => if b then inject m (single true) else m
  | some false => if b then m else inject (spend m) (single false)
  | some true => spend m

theorem bounded (m : H) (b : Bool) :
    (pulse m b).length ≤ m.length + 2 := by
  unfold pulse
  split <;> try split
  all_goals simp [spend,inject,add]

theorem physical : Works pulse wire [] := by
  intro h d low
  rw [short_report h d low,smallLog]
  split
  · cases wire d <;> rfl
  · split <;> cases wire d <;> rfl

theorem available {w : Work} (q : Window w) (i : Nat) :
    q.transfers i (fun xs => xs.foldl (listen pulse) []) ↔ size q.desk.ear ≤ i+1 := by
  refine ⟨q.required i _,fun low => ?_⟩
  rw [Window.transfer_eq]
  intro d
  apply physical
  change size (drain q.desk.ear (q.early i)) ≤ 1
  rw [drain_size,Window.early]; omega

end PulsesOnly
end Organizing.Ports.Drafts.Feedback
