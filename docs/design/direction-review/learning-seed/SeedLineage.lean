import SeedCoupling
import SeedGenerations
import SeedProduct

/-!
An unbounded family produced by the general, irreversible learner.
Regularity is used in the proof, not in the learner. Each new learner
knows a bound, but neither the exact period nor the starting phase.
The simpler first-light reader is a comparison with a stronger prior.
-/
namespace Seed.Coupling

open Counter

variable {f : Source} {k i : Nat}

theorem atPhase (r d n : Nat) : walk r (d+n) n = d := by
  induction n with
  | zero => rfl
  | succ n h => exact h

theorem equalPhase (h : Realizes f k) {x y : List Unit}
    (e : walk k k x.length = walk k k y.length) : Same (answers f) x y := by
  intro u
  unfold answers
  rw [len,len,h _,h _]
  unfold clock
  rw [walkAdd,walkAdd,e]

private theorem startsOver (h : Realizes f k) {x : List Unit}
    (bright : walk k k x.length = 0) : Same (answers f) (x ++ [()]) [] := by
  apply equalPhase h
  rw [len]
  change walk k k (x.length+1) = k
  rw [stepTime,bright]
  rfl

theorem canReturn (h : Realizes f k) (s : List Unit) : Reach (answers f) s [] := by
  let d := walk k k s.length
  have bright : walk k k (s ++ wait d).length = 0 := by
    rw [len,waitLength,walkAdd]
    exact flash _ _
  exact (Reach.via _ s (wait d)).trans
    ((Reach.via _ _ [()]).trans (startsOver h bright).reach)

/-- Two successive dark phases suffice. Either endpoint can reach both phases. -/
theorem renewable (h : Realizes f k) (b : 2 ≤ k) (s : List Unit) :
    Opportunity (answers f) s := by
  apply Opportunity.before _ (canReturn h s)
  obtain ⟨m,e⟩ := Nat.le.dest b
  let x := wait m
  let y := x ++ [()]
  have p : walk k k x.length = 2 := by
    unfold x
    rw [waitLength]
    exact e ▸ atPhase k 2 m
  have r : walk k k y.length = 1 := by
    unfold y
    rw [len]
    change walk k k (x.length+1) = 1
    rw [stepTime,p]
    rfl
  have q : walk k k (y ++ [()]).length = 0 := by
    rw [len]
    change walk k k (y.length+1) = 0
    rw [stepTime,r]
    rfl
  refine ⟨x,y,(),⟨⟨Reach.via _ [] x,Reach.via _ [] y,?_,?_⟩,
    Reach.refl _ y,(canReturn h _).follow x⟩⟩
  · unfold answers
    rw [h _, h _]
    unfold clock
    rw [p,r]
    rfl
  · change f y.length ≠ f (y ++ [()]).length
    rw [h _,h _]
    unfold clock
    rw [r,q]
    exact Bool.false_ne_true

/-- An online reader receives the tick index and one light value. -/
def readTick (n : Nat) (value : Bool) : Option Nat := if value then some n else none

def Heard (f : Source) (i : Nat) : Prop :=
  (∀ j, j < i → readTick j (f j) = none) ∧ readTick i (f i) = some i

/-- No prior period bound enters the reader. Only the specified family and
initial phase justify interpreting the received count as a period minus one. -/
theorem learnedCount (h : Realizes f k) : Heard f i ↔ i = k := by
  have trace : Heard f k := by
    constructor
    · intro j small
      rw [h j]
      unfold clock
      rw [dark _ small]
      rfl
    · rw [h k]
      unfold clock
      rw [flash]
      rfl
  constructor
  · intro r
    apply Nat.le_antisymm (Nat.le_of_not_lt _) (Nat.le_of_not_lt _)
    · intro lt
      have bad := (trace.2.symm.trans (r.1 k lt))
      cases bad
    · intro lt
      have bad := r.2.symm.trans (trace.1 i lt)
      cases bad
  · rintro rfl
    exact trace

def together : Wiring Unit Bool :=
  ⟨fun _ _ a => (some a,some a),fun l r => l && r⟩
def triggered : Wiring Unit Bool :=
  ⟨fun l _ a => (some a,if l then some a else none),fun l r => l && r⟩

theorem togetherLaw (g : List Unit → Bool) (x : List Unit) : together.join g x = g x := by
  have paths : together.state g x = (x,x) := by
    induction x using snocInduct with
    | start => rfl
    | step s a ih =>
      unfold Wiring.state at *
      rw [fold,ih]
      rfl
  unfold Wiring.join
  rw [paths]
  change (g x && g x) = g x
  cases g x <;> rfl

theorem triggeredLaw (g : Source) (x : List Unit) :
    triggered.join (answers g) x = coupled g x.length := by
  have paths : (triggered.state (answers g) x).1.length = x.length ∧
      (triggered.state (answers g) x).2.length = signals g x.length := by
    induction x using snocInduct with
    | start => exact ⟨rfl,rfl⟩
    | step s a ih =>
      have next : triggered.state (answers g) (s ++ [a]) =
          triggered.step (answers g) (triggered.state (answers g) s) a := fold ..
      rw [next,len]
      let t := triggered.state (answers g) s
      have l : t.1.length = s.length := ih.1
      have r : t.2.length = signals g s.length := ih.2
      change (t.1 ++ [a]).length = s.length+1 ∧
        (accept t.2 (if g t.1.length then some a else none)).length = signals g (s.length+1)
      rw [len,l,signals]
      cases g s.length with
      | false => exact ⟨rfl,r⟩
      | true =>
        change _ ∧ (t.2 ++ [a]).length = signals g s.length+1
        rw [len,r]
        exact ⟨rfl,rfl⟩
  unfold Wiring.join answers
  change (g (triggered.state (answers g) x).1.length &&
    g (triggered.state (answers g) x).2.length) = _
  rw [paths.1,paths.2]
  rfl

/-- Thus the clock construction actually gives independent preparation
and recoverability of both phases, although only one common light is visible. -/
theorem phasePair (h : Realizes f k) :
    triggered.independent (answers f) ∧ triggered.faithful (answers f) := by
  apply (triggered.fullIff unary (upper h)).mp
  have exactSize {g : List Unit → Bool} {n : Nat} (hi : Cap g (n+1)) (lo : ¬ Cap g n) :
      index unary n g = n+1 :=
    Nat.le_antisymm ((measured unary hi _).mp hi)
      (Nat.lt_of_not_ge (fun small => lo ((measured unary hi n).mpr small)))
  have same : ∀ x, triggered.join (answers f) x = answers (coupled f) x := triggeredLaw f
  rw [exactSize (upper h) (lower h),
    exactSize (triggered.bound unary (upper h))
      (fun c => lower (joined h) ((capCongr same).mp c))]
  exact squareSize k

/-- The devices may start at any phase. This predicate is not inspected
by the learner. -/
def Cyclic (g : List Unit → Bool) (k : Nat) :=
  ∃ p, ∀ w, g w = answers (clock k) (p ++ w)

variable {g r : List Unit → Bool}

theorem regular (k : Nat) : Cyclic (answers (clock k)) k := ⟨[],fun _ => rfl⟩

theorem Cyclic.after (q : Cyclic g k) (s : List Unit) : Cyclic (fromWord g s) k := by
  obtain ⟨p,h⟩ := q
  refine ⟨p ++ s,fun w => ?_⟩
  rw [assoc]
  exact h _

theorem Cyclic.congruent (q : Cyclic g k) (same : ∀ x, r x = g x) : Cyclic r k := by
  obtain ⟨p,h⟩ := q
  exact ⟨p,fun w => (same w).trans (h w)⟩

theorem Cyclic.exact (q : Cyclic g k) : Cap g (k+1) ∧ ¬ Cap g k := by
  obtain ⟨p,h⟩ := q
  have law : Realizes (clock k) k := fun _ => rfl
  refine ⟨((upper law).after p).agreeWith h,?_⟩
  intro small
  obtain ⟨v,e⟩ := canReturn law p
  apply lower law
  apply (small.after v).agreeWith
  intro w
  have t := e w
  rw [assoc] at t
  exact t.symm.trans (h _).symm

theorem Cyclic.live (q : Cyclic g k) (b : 2 ≤ k) (p : List Unit) : Opportunity g p := by
  obtain ⟨v,h⟩ := q
  have law : Realizes (clock k) k := fun _ => rfl
  exact (renewable law b (v ++ p)).after.transport (fun x => (h x).symm)

/-- No resetting to a favoured phase. The paired process starts from the
actual phase left by learning. -/
theorem Cyclic.advance (q : Cyclic g k) : Cyclic (triggered.join g) (top k) := by
  obtain ⟨p,h⟩ := q
  let d := walk k k p.length
  let phase (t : Nat) := lamp (walk k d t)
  have same (w : List Unit) : g w = answers phase w := by
    rw [h]
    unfold answers clock
    rw [len,walkAdd]
  have b : d ≤ k := walkBound (Nat.le_refl _) (Nat.le_refl _) _
  have le : place k d d ≤ top k := Nat.add_le_add (Nat.mul_le_mul_left _ b) b
  obtain ⟨u,e⟩ := Nat.le.dest le
  have atU : walk (top k) (top k) u = place k d d := by
    have a := atPhase (top k) (place k d d) u
    rw [e] at a
    exact a
  refine ⟨wait u,fun w => ?_⟩
  rw [triggered.sameSource same,triggeredLaw]
  unfold answers clock
  rw [len,waitLength,walkAdd,atU]
  exact coupledAt (f := phase) (fun _ => rfl) _

theorem Cyclic.eligible (q : Cyclic g k) (b : 2 ≤ k) : Eligible g triggered := by
  have gt := growth (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) b)
  exact ⟨⟨_,q.exact.1,fun small => q.advance.exact.2 (small.larger gt)⟩,
    q.advance.live (Nat.le_trans b (Nat.le_of_lt gt)) []⟩

/-- Even with an overestimate of the period, selection uses the learned
book at the present phase. No phase or period oracle enters the selector. -/
theorem selectedTrigger {b : Book Unit Bool} {m : Nat} (q : Cyclic g k)
    (large : 2 ≤ k) (bound : k ≤ m) (fit : Fits m g b) :
    b.select unary m [together,triggered] = some triggered ∧
    b.select unary m [together] = none := by
  have cap := q.exact.1.larger (Nat.succ_le_succ bound)
  have no : ¬ b.prefer unary m together = true := by
    intro yes
    obtain ⟨n,old,ne⟩ := ((preferIff unary cap fit together).mp yes).1
    exact ne (old.agreeWith (togetherLaw _))
  have yes := (preferIff unary cap fit triggered).mpr (q.eligible large)
  unfold Book.select
  rw [search,if_neg no,search,if_pos yes,search,if_neg no]
  exact ⟨rfl,rfl⟩

def rank (k : Nat) : Nat → Nat
  | 0 => k
  | n+1 => top (rank k n)

theorem diverges (b : 2 ≤ k) (n : Nat) : k+n ≤ rank k n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have positive : 0 < k := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) b
    exact Nat.le_trans (Nat.succ_le_succ ih)
      (growth (Nat.lt_of_lt_of_le positive (Nat.le_trans (Nat.le_add_right k n) ih)))

private theorem monotoneTop {a b : Nat} (e : a ≤ b) : top a ≤ top b :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ e) e) e

variable {d : Device Unit Bool}

/-- The *actual* choice, or refusal when the trigger is not available. -/
theorem replacement (values : Alphabet Bool) (q : Cyclic d.law k)
    (large : 2 ≤ k) (bound : k ≤ d.depth) :
    (∃ c, d.replace unary values [together,triggered] = some c ∧
      Cyclic c.law (top k) ∧ top k ≤ c.depth) ∧ d.replace unary values [together] = none := by
  let t := d.study unary values
  have cap := q.exact.1.larger (Nat.succ_le_succ bound)
  have learnedHere : Fits d.depth (fromWord d.law t.1) t.2 := learned unary values cap
  have phase := q.after t.1
  obtain ⟨yes,no⟩ := selectedTrigger phase large bound learnedHere
  unfold Device.replace
  dsimp only
  change t.2.select unary d.depth [together,triggered] = some triggered at yes
  change t.2.select unary d.depth [together] = none at no
  unfold t at yes no
  rw [yes,no]
  exact ⟨⟨_,rfl,phase.advance.congruent (built unary (cap.after t.1) learnedHere triggered),
    monotoneTop bound⟩,rfl⟩

/-- The proof-side rank is not an input to the process. The next source
is built with the actual output of select and the book of the reached state. -/
theorem iterated (values : Alphabet Bool) (q : Cyclic d.law k)
    (large : 2 ≤ k) (bound : k ≤ d.depth) (n : Nat) :
    ∃ c, generationsOf unary values (fun _ => [together,triggered]) d n = some c ∧
      Cyclic c.law (rank k n) ∧ rank k n ≤ c.depth := by
  induction n with
  | zero => exact ⟨d,rfl,q,bound⟩
  | succ n ih =>
    obtain ⟨p,e,a,b⟩ := ih
    have enough := Nat.le_trans large (Nat.le_trans (Nat.le_add_right _ _) (diverges large n))
    obtain ⟨c,r,next,hi⟩ := (replacement values a enough b).1
    refine ⟨c,?_,next,hi⟩
    rw [generationsOf,e]
    exact r

/-- Every generation in the *one recursively executed chain* exists.
The exact index grows without bound. At the endpoint of each generation's
fresh one-trajectory education, the same trials can be passed on indefinitely.
Removing one resource (the trigger) stops this very chain. -/
theorem lineage (values : Alphabet Bool) (q : Cyclic d.law k)
    (large : 2 ≤ k) (bound : k ≤ d.depth) (n : Nat) :
    ∃ c, generationsOf unary values (fun _ => [together,triggered]) d n = some c ∧
      Cap c.law (rank k n+1) ∧ ¬ Cap c.law (rank k n) ∧ ¬ Cap c.law (k+n) ∧
      (∀ m, Works c.depth c.law (c.study unary values).1 (c.study unary values).2 m) ∧
      c.replace unary values [together] = none := by
  obtain ⟨c,e,phase,b⟩ := iterated values q large bound n
  have big := diverges large n
  have enough := Nat.le_trans large (Nat.le_trans (Nat.le_add_right _ _) big)
  have cap := phase.exact.1.larger (Nat.succ_le_succ b)
  exact ⟨c,e,phase.exact.1,phase.exact.2,fun h => phase.exact.2 (h.larger big),
    survivesLearning unary values cap (phase.live enough),(replacement values phase enough b).2⟩

/-- A lower bound on the total distinguishable configurations of any
implementation, even if its memory is distributed across agents and their
environment. A bound on the number of states is not a bound on code length. -/
theorem spaceNeeded {S : Type} (values : Alphabet Bool) (q : Cyclic d.law k)
    (large : 2 ≤ k) (bound : k ≤ d.depth) (n : Nat) {c : Device Unit Bool}
    (arrived : generationsOf unary values (fun _ => [together,triggered]) d n = some c)
    (step : S → Unit → S) (see : S → Bool) (start : S) (pool : List S)
    (covers : ∀ w : List Unit, w.foldl step start ∈ pool)
    (correct : ∀ w : List Unit, see (w.foldl step start) = c.law w) :
    rank k n+1 ≤ pool.length := by
  obtain ⟨u,e,_,small,_⟩ := lineage values q large bound n
  rw [arrived] at e
  cases e
  have cap : Cap c.law pool.length := by
    apply capBy c.law (fun w => w.foldl step start) pool covers
    intro x y eq v
    change x.foldl step start = y.foldl step start at eq
    rw [← correct,← correct,fold,fold,eq]
  exact Nat.lt_of_not_ge (fun le => small (cap.larger le))

end Seed.Coupling
