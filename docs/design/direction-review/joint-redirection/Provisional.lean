import LocalTiming

/-! Necessity distinguishes reachable local states, not just
abstract messages. Tests may use a later contact and either value
of a request that has not been heard. -/
set_option autoImplicit false
namespace InTime.Arrivals.Review.Late.Online
open Meeting
variable {X Y Z : Type} {m : Circuit X Y Z} {emit : Z → Option Bool}

def passed (m : Circuit X Y Z) (o x : Bool) := (m.near (m.first o) (m.middle x)).2

def atMiddle (m : Circuit X Y Z) : Bool × Option Bool → Y
  | (x,none) => m.middle x
  | (x,some o) => passed m o x

def atLast (m : Circuit X Y Z) : Bool × Bool → Z
  | (false,b) => m.last b
  | (true,b) => m.here b true true [front,back]

variable (h : timely m emit)
include h

theorem after (o x b : Bool) :
    emit (m.far (passed m o x) (m.last b)).2 = some (answer o x b) :=
  exactTime h o x b [front,back]

theorem before (x b : Bool) : emit (m.far (m.middle x) (m.last b)).2 = none :=
  exactTime h false x b [back]

theorem distinguish {o x v y : Bool} (eq : passed m o x = passed m v y) :
    o = v ∧ x = y := by
  apply Prod.mk.inj
  apply separates
  intro b
  have e := after h o x b
  rw [eq,after h] at e
  rw [← correct,← correct,Option.some.inj e]

theorem differentPhase (x o y : Bool) : m.middle x ≠ passed m o y := by
  intro eq
  have bad := before h x true
  rw [eq,after h] at bad
  contradiction

theorem distinctMiddle : Function.Injective (atMiddle m) := by
  rintro ⟨x,_|o⟩ ⟨y,_|v⟩ eq
  · change m.middle x = m.middle y at eq
    have e : passed m true x = passed m true y := by rw [passed,passed,eq]
    rw [(distinguish h e).2]
  · exact (differentPhase h x v y eq).elim
  · exact (differentPhase h y o x eq.symm).elim
  · obtain ⟨rfl,rfl⟩ := distinguish h (show passed m o x = passed m v y from eq)
    rfl

theorem distinctFirst : Function.Injective m.first := by
  intro o v eq
  have e : passed m o true = passed m v true := by rw [passed,passed,eq]
  exact (distinguish h e).1

theorem pending (b : Bool) : emit (m.last b) = none := exactTime h false false b []

theorem done (b : Bool) : emit (atLast m (true,b)) = some b := by
  change emit (m.here b true true [front,back]) = _
  rw [exactTime h]
  cases b <;> rfl

theorem distinctLast : Function.Injective (atLast m) := by
  rintro ⟨_|_,b⟩ ⟨_|_,c⟩ eq
  · change m.last b = m.last c at eq
    have e := after h true true b
    rw [eq,after h] at e
    cases b <;> cases c <;> first | rfl | contradiction
  · have e := done h c
    rw [← eq] at e
    have clash := (pending h b).symm.trans e
    contradiction
  · have e := done h b
    rw [eq] at e
    have clash := (pending h c).symm.trans e
    contradiction
  · have e := done h b
    rw [eq,done h] at e
    rw [Option.some.inj e]

theorem minimum [Fintype X] [Fintype Y] [Fintype Z] :
    2 ≤ Fintype.card X ∧ 6 ≤ Fintype.card Y ∧ 4 ≤ Fintype.card Z := by
  refine ⟨?_,?_,?_⟩
  · simpa using Fintype.card_le_of_injective _ (distinctFirst h)
  · simpa using Fintype.card_le_of_injective _ (distinctMiddle h)
  · simpa using Fintype.card_le_of_injective _ (distinctLast h)

end InTime.Arrivals.Review.Late.Online

/-! Remove the demand for safe commitment. A provisional answer
may be wrong until the first input could have arrived. A reader
who wants to ACT on this answer would still need a trigger. -/
namespace InTime.Arrivals.Review.Late.Online
open Meeting
variable {X Y Z : Type}

def provisional (m : Circuit X Y Z) (emit : Z → Bool) :=
  ∀ o x b L, reached L → emit (m.here o x b L) = answer o x b

/-- If x is true, transform b at most once. The first site can
pass the inversion once, then resets. The middle site can use
it once, then resets. If x is false, b is irrelevant, so a wrong
guess can be overwritten as often as needed. -/
def guess : Circuit Bool (Bool × Bool) Bool where
  first := id
  middle x := (x,false)
  last := id
  near o y := if y.1 then (true,true,y.2 || !o) else (o,false,!o)
  far y z := if y.1 then ((true,false),if y.2 then !z else z) else (y,y.2)

def usingLast (o b : Bool) (p : Bool × Bool) :=
  (if p.1 then true else o,(true,p.1 && !p.2 && !o),
    if p.2 then answer o true b else b)

theorem depending (o b : Bool) (p : Bool × Bool) (valid : p.2 = true → p.1 = true)
    (e : Meeting) : guess.tick (usingLast o b p) e = usingLast o b (flag p e) := by
  obtain ⟨_|_,_|_⟩ := p <;> cases e <;> cases o <;> cases b <;>
    first | rfl | exact (Bool.false_ne_true (valid rfl)).elim

theorem transform (o b : Bool) (L : List Meeting) :
    guess.now o true b L = usingLast o b (path L) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L t ih =>
    simp only [Circuit.now,path,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih]
    exact depending _ _ _ (pathIff L).2.2.2 t

theorem overwrite (o b : Bool) (L : List Meeting) :
    let s := guess.now o false b L
    s.1 = o ∧ s.2.1 = (false,(path L).1 && !o) ∧
    ((path L).2 = true → s.2.2 = !o) := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl,fun e => (Bool.false_ne_true e).elim⟩
  | append_singleton L t ih =>
    obtain ⟨e,f,g⟩ := ih
    have next : guess.now o false b (L ++ [t]) = guess.tick (guess.now o false b L) t :=
      by simp [Circuit.now,List.foldl_append]
    have right : path (L ++ [t]) = flag (path L) t := by simp [path,List.foldl_append]
    simp only [next,right]
    cases t
    · exact ⟨by simp only [Circuit.tick,e,f];rfl,
        by simp only [Circuit.tick,e,f];rfl,g⟩
    refine ⟨e,?_,?_⟩
    · simp only [Circuit.tick,f];rfl
    intro h
    change (path L).1 = true at h
    simp only [Circuit.tick,f,h];rfl

theorem guesses : provisional guess id := by
  intro o x b L good
  have h := (pathIff L).2.2.1.mp good
  cases x
  · change (guess.now o false b L).2.2 = _
    rw [(overwrite o b L).2.2 h]
    cases o <;> rfl
  simp [Circuit.here,transform,usingLast,h]

theorem less {m : Circuit X Y Z} {emit : Z → Bool} [Fintype X] [Fintype Y] [Fintype Z]
    (h : provisional m emit) :
    2 ≤ Fintype.card X ∧ 4 ≤ Fintype.card Y ∧ 2 ≤ Fintype.card Z := by
  have e (o x b : Bool) : emit (m.far (passed m o x) (m.last b)).2 = answer o x b :=
    h o x b [front,back] ((pathIff _).2.2.1.mpr rfl)
  have inj : Function.Injective (fun a : Bool × Bool => passed m a.1 a.2) := by
    rintro ⟨o,x⟩ ⟨v,y⟩ equal
    apply separates
    intro b
    change passed m o x = passed m v y at equal
    rw [← correct,← correct,← e,← e,equal]
  have first : Function.Injective m.first := by
    intro o v same
    have eq : (o,true) = (v,true) := inj (by simp [passed,same])
    exact (Prod.mk.inj eq).1
  have last : Function.Injective m.last := by
    intro b c same
    have eq := e true true b
    rw [same,e] at eq
    cases b <;> cases c <;> first | rfl | contradiction
  refine ⟨?_,?_,?_⟩
  · simpa using Fintype.card_le_of_injective _ first
  · simpa using Fintype.card_le_of_injective _ inj
  · simpa using Fintype.card_le_of_injective _ last

/-- No other readout of this very memory could supply the missing
commitment signal. -/
theorem noTrigger : ¬∃ output, timely guess output := by
  rintro ⟨_,h⟩
  have bad := (minimum h).2.2
  simp at bad

end InTime.Arrivals.Review.Late.Online
