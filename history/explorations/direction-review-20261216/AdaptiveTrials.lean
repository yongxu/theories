import ProbeReport

/-!
# What is the value of choosing the second experiment?

Each preparation has the same mechanism, starts from the same state,
and returns one running bit at a chosen time. The deadline is the
largest time in either preparation. Elapsed time if run in series
and the cost of resetting an apparatus are separate questions.
-/

namespace AdaptiveTrials

open WornPaths Restart GapProbe ProbeReport

abbrev Probe := Nat × Nat

def get (c : Four) : Method → Bool
  | .reverse => c.1
  | .delay => c.2.1
  | .hold => c.2.2.1
  | .pass => c.2.2.2

def ask (u : Device) (x : Probe) (m : Method) := seen u x.1 m x.2
def Tests (u : Device) (x : Probe) (y : Bool → Probe) :=
  ∃ decode : Bool → Bool → Method,
    ∀ m, decode (ask u x m) (ask u (y (ask u x m)) m) = m

def Allowed (T : Nat) (x : Probe) := 0 < x.1 ∧ x.2 ≤ T
def Adaptive (u : Device) (T : Nat) :=
  ∃ x y, Allowed T x ∧ (∀ b, Allowed T (y b)) ∧ Tests u x y
def Fixed (u : Device) (T : Nat) :=
  ∃ x y, Allowed T x ∧ Allowed T y ∧ Tests u x (fun _ => y)

variable {u : Device} {T : Nat}

private theorem lookup (u : Device) (x : Probe) (m : Method) :
    ask u x m = get (column u x.1 x.2) m := by cases m <;> rfl

theorem twoAdaptive (h : Ready u false) :
    Tests u (2,5) (fun b => if b then (4,5) else (3,5)) := by
  let decode (x y : Bool) : Method :=
    if x then (if y then .delay else .reverse) else (if y then .hold else .pass)
  obtain ⟨a,b,c,_⟩ := probes h
  refine ⟨decode,fun m => ?_⟩
  have k (z : Bool) :
      ask u (if z then (4,5) else (3,5)) m =
        get (if z then column u 4 5 else column u 3 5) m := by
    cases z <;> exact lookup _ _ _
  rw [k,lookup]
  change decode (get (column u 2 5) m) (get (if get (column u 2 5) m then
    column u 4 5 else column u 3 5) m) = _
  rw [a,b,c]
  cases m <;> rfl

theorem twoFixed (h : Ready u false) :
    Tests u (2,5) (fun _ => (5,9)) := by
  let decode (x y : Bool) : Method :=
    if x then (if y then .reverse else .delay) else (if y then .hold else .pass)
  obtain ⟨a,_,_,d⟩ := probes h
  refine ⟨decode,fun m => ?_⟩
  rw [lookup,lookup]
  change decode (get (column u 2 5) m) (get (column u 5 9) m) = _
  rw [a,d]
  cases m <;> rfl

private theorem notThree (f : Bool → Method) (a b c : Bool)
    (x : f a = .reverse) (y : f b = .delay) (z : f c = .hold) : False := by
  cases a <;> cases b <;> cases c <;>
    first | exact Method.noConfusion (x.symm.trans y)
          | exact Method.noConfusion (x.symm.trans z)
          | exact Method.noConfusion (y.symm.trans z)

theorem oneImpossible (u : Device) (x : Probe) :
    ¬ ∃ decode : Bool → Method, ∀ m, decode (ask u x m) = m := by
  rintro ⟨f,k⟩
  exact notThree f _ _ _ (k _) (k _) (k _)

theorem adaptiveIff (h : Ready u false) (T : Nat) :
    Adaptive u T ↔ 5 ≤ T := by
  constructor
  · rintro ⟨x,y,a,_,ok⟩
    by_cases le : 5 ≤ T
    · exact le
    · have constant (m : Method) : ask u x m = decide (x.2 = 0 ∨ x.2 = 4) :=
        noInfo h a.1 m (Nat.lt_of_le_of_lt a.2 (by omega))
      obtain ⟨d,k⟩ := ok
      apply False.elim
      apply oneImpossible u (y (decide (x.2 = 0 ∨ x.2 = 4)))
      refine ⟨d (decide (x.2 = 0 ∨ x.2 = 4)),fun m => ?_⟩
      have e := k m
      rw [constant m] at e
      exact e
  · intro le
    exact ⟨_,_,⟨by decide,le⟩,fun b => by cases b <;> exact ⟨by decide,le⟩,twoAdaptive h⟩

def Separate (a b : Four) :=
  let r := (get a .reverse,get b .reverse)
  let d := (get a .delay,get b .delay)
  let h := (get a .hold,get b .hold)
  let p := (get a .pass,get b .pass)
  r ≠ d ∧ r ≠ h ∧ r ≠ p ∧ d ≠ h ∧ d ≠ p ∧ h ≠ p

theorem overlap {a b : Four} (x : Early a) (y : Early b) : ¬ Separate a b := by
  unfold Separate
  rcases x with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases y with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem needed {x y : Probe} (ok : Tests u x (fun _ => y)) :
    Separate (column u x.1 x.2) (column u y.1 y.2) := by
  obtain ⟨d,k⟩ := ok
  have no (m n : Method) (different : m ≠ n) :
      (get (column u x.1 x.2) m,get (column u y.1 y.2) m) ≠
      (get (column u x.1 x.2) n,get (column u y.1 y.2) n) := by
    rw [← lookup,← lookup,← lookup,← lookup]
    intro e
    have a := k m
    rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2] at a
    exact different (a.symm.trans (k n))
  exact ⟨no _ _ (by decide),no _ _ (by decide),no _ _ (by decide),no _ _ (by decide),
    no _ _ (by decide),no _ _ (by decide)⟩

theorem fixedIff (h : Ready u false) (T : Nat) :
    Fixed u T ↔ 9 ≤ T := by
  constructor
  · rintro ⟨x,y,a,b,k⟩
    by_cases le : 9 ≤ T
    · exact le
    · have bound : T ≤ 8 := by omega
      exact False.elim (overlap (early h a.1 (Nat.le_trans a.2 bound))
        (early h b.1 (Nat.le_trans b.2 bound)) (needed k))
  · intro le
    exact ⟨_,_,⟨by decide,by change 5 ≤ T; omega⟩,⟨by decide,le⟩,twoFixed h⟩

#print axioms twoAdaptive
#print axioms twoFixed
#print axioms oneImpossible
#print axioms adaptiveIff
#print axioms overlap
#print axioms needed
#print axioms fixedIff

end AdaptiveTrials
