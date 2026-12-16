import StrategyFrontier

/-!
# What does it cost to specialize one branch to a later question?

Forget the specific dynamics. Four equiprobable origins are divided
into two classes of size two. Two binary questions may use feedback.
Assume noiseless transcripts still distinguish all origins and no
single permitted test directly answers the class question, even up
to relabeling. The second question must separate the two origins in
the selected branch. Does it separate the other two as well?
-/

namespace BranchChoices

open GapProbe ProbeReport AdaptiveTrials NoisyTrials TwoQuestions AgreementLimit
open Method

/-- A single test giving the class answer up to exchanging its signs. -/
def direct (a : Four) :=
  get a reverse = get a pass ∧ get a delay = get a hold ∧ get a reverse ≠ get a delay

def raw (p : Plan) (m : Method) : Word :=
  (get p.first m,get (p.second (get p.first m)) m)

def full (p : Plan) := Function.Injective (raw p)
def indirect (p : Plan) := ¬ direct p.first ∧ ∀ x, ¬ direct (p.second x)
def mixed (a : Four) :=
  get a reverse ≠ get a pass ∧ get a delay ≠ get a hold

def memberOf (a : Four) (pos x : Bool) :=
  if get a (fst pos) = x then fst pos else snd pos

def answer (p : Plan) (x pos : Bool) := get (p.second x) (memberOf p.first pos x)
def other (p : Plan) (x pos : Bool) := get (p.second x) (memberOf p.first pos (!x))

def cost (p : Plan) (x : Bool) : Nat := if other p x true = other p x false then 1 else 0
def specialized (p : Plan) := cost p true + cost p false

theorem rangeThree (p : Plan) :
    specialized p = 0 ∨ specialized p = 1 ∨ specialized p = 2 := by
  unfold specialized cost
  split <;> split <;> decide

theorem notDirect {a : Four} (h : near a) : ¬ direct a := by
  rintro ⟨l,r,d⟩
  change get a reverse = get a hold ∨ get a hold = get a pass at h
  rcases h with k|k
  · exact d (k.trans r.symm)
  · exact d (l.trans (k.symm.trans r.symm))

private theorem three (a b c : Word) (e : a.1 = b.1) (f : a.1 = c.1)
    (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) : False := by
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  rcases c with ⟨z,k⟩
  revert x y z i j k
  decide

variable {p : Plan}

theorem halves (h : full p) (n : ¬ direct p.first) : mixed p.first := by
  have avoid (x y z : Method) (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
      (e : get p.first x = get p.first y) : get p.first x ≠ get p.first z :=
    fun f => three (raw p x) (raw p y) (raw p z) e f
      (fun k => a (h k)) (fun k => b (h k)) (fun k => c (h k))
  have both (a b c : Bool) (x : a ≠ b) (y : a ≠ c) : b = c := by
    revert a b c
    decide
  constructor
  · intro e
    have l := avoid reverse pass delay (by decide) (by decide) (by decide) e
    have r := avoid reverse pass hold (by decide) (by decide) (by decide) e
    exact n ⟨e,both _ _ _ l r,l⟩
  · intro e
    have l := avoid delay hold reverse (by decide) (by decide) (by decide) e
    have r := avoid delay hold pass (by decide) (by decide) (by decide) e
    exact n ⟨both _ _ _ l r,e,Ne.symm l⟩

private theorem diff {a : Four} (m : mixed a) (pos : Bool) :
    get a (fst pos) ≠ get a (snd pos) := by
  cases pos
  · exact m.2
  · exact m.1

theorem selected {a : Four} (m : mixed a) (pos x : Bool) :
    get a (memberOf a pos x) = x := by
  have e := diff m pos
  unfold memberOf
  split
  · assumption
  · next f =>
    have both (i j k : Bool) (u : i ≠ j) (v : i ≠ k) : j = k := by revert i j k; decide
    exact both _ _ _ e f

theorem differs (f : full p) (m : mixed p.first) (x : Bool) :
    answer p x true ≠ answer p x false := by
  intro e
  have k : raw p (memberOf p.first true x) = raw p (memberOf p.first false x) := by
    unfold raw
    rw [selected m,selected m]
    exact Prod.ext rfl e
  have bad := f k
  unfold memberOf at bad
  split at bad <;> split at bad <;> exact Method.noConfusion bad

private theorem sameSide {a b : Four} {pos x : Bool}
    (e : get b (memberOf a pos x) = get b (memberOf a pos (!x))) :
    get b (fst pos) = get b (snd pos) := by
  unfold memberOf at e
  cases h : get a (fst pos) <;> cases x <;> simp [h] at e <;> first | exact e | exact e.symm

theorem excludes {x : Bool} (n : ¬ direct (p.second x)) (d : answer p x true ≠ answer p x false) :
    answer p x true ≠ other p x true ∨ answer p x false ≠ other p x false := by
  by_contra! z
  have y := sameSide z.1
  have r := sameSide z.2
  apply n
  refine ⟨y,r,fun e => d ?_⟩
  change get (p.second x) (fst true) = get (p.second x) (fst false) at e
  unfold answer memberOf
  split <;> split <;> simp only [← y,← r,e]

theorem preset {a b : Four} (f : full (fixed a b)) (i : indirect (fixed a b)) :
    specialized (fixed a b) = 0 := by
  have m := halves f i.1
  have t (x : Bool) : cost (fixed a b) x = 0 :=
    if_neg (show other (fixed a b) x true ≠ other (fixed a b) x false from
      differs f m (!x))
  unfold specialized
  rw [t,t]

theorem names (f : full p) (q : ℝ) :
    ∃ d, accuracy q p d = (1-q)^2 := by
  have encode (w : Word) : raw late (usingFixed w) = w := by
    rcases w with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  have inj : Function.Injective (fun w => raw p (usingFixed w)) :=
    fun _ _ e => (encode _).symm.trans ((congrArg (raw late) (f e)).trans (encode _))
  have onto := Finite.injective_iff_surjective.mp inj
  obtain ⟨g,r⟩ := Function.surjective_iff_hasRightInverse.mp onto
  refine ⟨fun w => usingFixed (g w),?_⟩
  have each (w : Word) : mass q p (usingFixed (g w)) w = (1-q)^2 := by
    have e : raw p (usingFixed (g w)) = w := r w
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    simp only [raw] at a b
    rw [a] at b
    simp [mass,bit,a,b,sq]
  unfold accuracy
  simp [each,Word]

#print axioms rangeThree
#print axioms halves
#print axioms differs
#print axioms excludes
#print axioms preset
#print axioms names

end BranchChoices
