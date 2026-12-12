import Dao.Core.LocalRegeneration

/-!
# How far away can an arbitrary drive keep changing this site?

Here zero is the site under observation. A trace may have infinite
support and arbitrary updates outside a fixed set. Count a change
when the central values TWO ticks apart differ. No boundary values
are prescribed. Every update below uses the original four-neighbour step.
-/

namespace LocalPeriod

open Dao.Core.LocalRegeneration

/-- Nine update equations. In particular, −4 and 4 can be set freely. -/
def watch : List Int := [-5,-3,-2,-1,0,1,2,3,5]
def valid (s t : State) : Bool := watch.all fun i => t i == step s i

private inductive Two (a b c d : Bool) : Prop where
  | ab : a = true → b = true → Two a b c d
  | ac : a = true → c = true → Two a b c d
  | ad : a = true → d = true → Two a b c d
  | bc : b = true → c = true → Two a b c d
  | bd : b = true → d = true → Two a b c d
  | cd : c = true → d = true → Two a b c d

private theorem threshold (a b c d : Bool) : fire a b c d = true ↔ Two a b c d := by
  constructor
  · intro lit
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | exact .ab rfl rfl | exact .ac rfl rfl | exact .ad rfl rfl
            | exact .bc rfl rfl | exact .bd rfl rfl | exact .cd rfl rfl
            | exact Bool.noConfusion (show false = true from lit)
  · intro h
    cases h with
    | ab p q => rw [p,q]; cases c <;> cases d <;> rfl
    | ac p q => rw [p,q]; cases b <;> cases d <;> rfl
    | ad p q => rw [p,q]; cases b <;> cases c <;> rfl
    | bc p q => rw [p,q]; cases a <;> cases d <;> rfl
    | bd p q => rw [p,q]; cases a <;> cases c <;> rfl
    | cd p q => rw [p,q]; cases a <;> cases b <;> rfl

private theorem picked {f : Int → Bool} {i : Int} {xs : List Int}
    (m : i ∈ xs) (a : xs.all f = true) : f i = true := by
  have both (p q : Bool) : (p && q) = true → p = true ∧ q = true := by
    cases p <;> cases q <;> decide
  induction m with
  | head => exact (both _ _ a).1
  | tail _ _ ih => exact ih (both _ _ a).2

private theorem atSite {s t : State} (h : valid s t = true)
    (i : Int) (m : i ∈ watch := by repeat first | exact List.Mem.head _ | apply List.Mem.tail) :
    t i = true ↔ Two (s (i-2)) (s (i-1)) (s (i+1)) (s (i+2)) := by
  have read (p q : Bool) : (p == q) = true → p = q := by
    cases p <;> cases q <;> decide
  have a := picked (f := fun j => t j == step s j) m h
  rw [read _ _ a]
  exact threshold _ _ _ _

/-- A light at odd distance one or three gives a two-tick local return. -/
def partner (s : State) : Prop :=
  s (-3) = true ∨ s (-1) = true ∨ s 1 = true ∨ s 3 = true

instance (s : State) : Decidable (partner s) := by
  unfold partner
  infer_instance

def held (s : State) := s 0 = true ∧ partner s

-- On the intermediate tick, one odd and one even neighbour are on.
private inductive Bridge (s : State) : Prop where
  | left : s (-2) = true → s (-1) = true → Bridge s
  | across : s (-2) = true → s 1 = true → Bridge s
  | back : s (-1) = true → s 2 = true → Bridge s
  | right : s 1 = true → s 2 = true → Bridge s

variable {s t u : State}

private theorem spread (h : valid s t = true) : held s → Bridge t := by
  have a := (atSite h (-2)).mpr
  have b := (atSite h (-1)).mpr
  have c := (atSite h 1).mpr
  have d := (atSite h 2).mpr
  rintro ⟨z,l|l|r|r⟩
  · exact .left (a (.bd l z)) (b (.ac l z))
  · exact .across (a (.cd l z)) (c (.ab l z))
  · exact .back (b (.cd z r)) (d (.ab z r))
  · exact .right (c (.bd z r)) (d (.ac z r))

private theorem together (h : valid t u = true) : Bridge t → held u := by
  have c := (atSite h 0).mpr
  intro p
  cases p with
  | left a b =>
    exact ⟨c (.ab a b),.inl ((atSite h (-3)).mpr (.cd a b))⟩
  | across a b =>
    exact ⟨c (.ac a b),.inr (.inl ((atSite h (-1)).mpr (.bd a b)))⟩
  | back a b =>
    exact ⟨c (.bd a b),.inr (.inr (.inl ((atSite h 1).mpr (.ac a b))))⟩
  | right a b =>
    exact ⟨c (.cd a b),.inr (.inr (.inr ((atSite h 3).mpr (.ab a b))))⟩

theorem returns (h : valid s t = true) (k : valid t u = true) (p : held s) :
    held u := together k (spread h p)

private theorem reverse {a b c d : Bool} (h : Two a b c d) : Two d c b a := by
  cases h with
  | ab x y => exact .cd y x
  | ac x y => exact .bd y x
  | ad x y => exact .ad y x
  | bc x y => exact .bc y x
  | bd x y => exact .ac y x
  | cd x y => exact .ab y x

private theorem inner {a b c d : Bool} (h : Two a b c d) (z : c = false) :
    b = true ∨ d = true := by
  have no (p : c = true) : False := Bool.noConfusion (z.symm.trans p)
  cases h with
  | ab _ y => exact .inl y
  | ac _ y => exact (no y).elim
  | ad _ y => exact .inr y
  | bc x _ | bd x _ => exact .inl x
  | cd _ y => exact .inr y

private theorem far {a b c d : Bool} (h : Two a b c d) (z : c = false) (u : d = false) :
    a = true ∧ b = true := by
  cases h with
  | ab x y => exact ⟨x,y⟩
  | ac _ y | bc _ y => exact Bool.noConfusion (z.symm.trans y)
  | ad _ y | bd _ y | cd _ y => exact Bool.noConfusion (u.symm.trans y)

-- If the two votes reaching the centre are both odd, they had to
-- draw from disjoint pairs of its neighbours on the preceding tick.
private theorem odd (h : valid s t = true) (k : valid t u = true)
    (z : s 0 = false) (a : t (-1) = true) (b : t 1 = true) : partner u := by
  have l := inner ((atSite h (-1)).mp a) z
  have r := inner (reverse ((atSite h 1).mp b)) z
  have mid : t 0 = true := by
    apply (atSite h 0).mpr
    rcases l with x|x <;> rcases r with y|y
    · exact .ad x y
    · exact .ab x y
    · exact .cd x y
    · exact .bc y x
  exact .inr (.inl ((atSite k (-1)).mpr (.cd mid b)))

-- For two even votes, either the middle is on, or a neighbouring
-- pair at distance three and four forces the update at distance five.
private theorem even (h : valid s t = true) (k : valid t u = true)
    (z : s 0 = false) (a : t (-2) = true) (b : t 2 = true) : partner u := by
  cases l : s (-1) with
  | false =>
    obtain ⟨v,w⟩ := far ((atSite h (-2)).mp a) l z
    rw [show (-2 : Int) - 2 = -5 + 1 by decide] at v
    rw [show (-2 : Int) - 1 = -5 + 2 by decide] at w
    have f := (atSite h (-5)).mpr (.cd v w)
    exact .inl ((atSite k (-3)).mpr (.ac f a))
  | true =>
    cases r : s 1 with
    | false =>
      obtain ⟨v,w⟩ := far (reverse ((atSite h 2).mp b)) r z
      have f := (atSite h 5).mpr (.ab w v)
      exact .inr (.inr (.inr ((atSite k 3).mpr (.bd b f))))
    | true =>
      have m := (atSite h 0).mpr (.bc l r)
      exact .inr (.inl ((atSite k (-1)).mpr (.bc a m)))

/-- The first rise on either parity creates its own two-tick support. -/
theorem rise (h : valid s t = true) (k : valid t u = true)
    (z : s 0 = false) (p : u 0 = true) : held u := by
  cases (atSite k 0).mp p with
  | ab a b => exact together k (.left a b)
  | ac a b => exact together k (.across a b)
  | ad a b => exact ⟨p,even h k z a b⟩
  | bc a b => exact ⟨p,odd h k z a b⟩
  | bd a b => exact together k (.back a b)
  | cd a b => exact together k (.right a b)

private theorem consecutive (h : valid s t = true) (a : s 0 = true) (b : t 0 = true) :
    partner t := by
  have fromTwo (p : s (-2) = true) : partner t :=
    .inr (.inl ((atSite h (-1)).mpr (.bc p a)))
  have fromOne (p : s (-1) = true) : partner t :=
    .inr (.inr (.inl ((atSite h 1).mpr (.ab p a))))
  cases (atSite h 0).mp b with
  | ab v _ | ac v _ | ad v _ => exact fromTwo v
  | bc v _ | bd v _ => exact fromOne v
  | cd v _ => exact .inr (.inl ((atSite h (-1)).mpr (.cd a v)))

#print axioms returns
#print axioms rise

/-- A dark site can still rise once on its parity. An unsupported
light can go out before that rise. A supported light is settled. -/
def remaining (s : State) : Nat :=
  if s 0 then (if partner s then 0 else 2) else 1

def changed (s u : State) : Nat := if s 0 == u 0 then 0 else 1
def fault (s t : State) : Nat := if valid s t then 0 else 1

private theorem clean (h : valid s t = true) (k : valid t u = true) :
    changed s u + remaining u ≤ remaining s := by
  unfold changed remaining
  cases a : s 0 with
  | false =>
    cases b : u 0 with
    | false => exact Nat.le.refl
    | true => rw [if_pos (rise h k a b).2]; exact Nat.le.refl
  | true =>
    by_cases c : partner s
    · obtain ⟨b,d⟩ := returns h k ⟨a,c⟩
      rw [b,if_pos c,if_pos d]; exact Nat.le.refl
    · rw [if_neg c]
      cases b : u 0 with
      | false => exact Nat.le.refl
      | true =>
        by_cases d : partner u
        · rw [if_pos d]; exact Nat.zero_le _
        · rw [if_neg d]; exact Nat.le.refl

private theorem disturbed (s u : State) :
    changed s u + remaining u ≤ remaining s + 2 := by
  unfold changed remaining
  by_cases r : partner s <;> by_cases p : partner u <;>
    first | rw [if_pos r,if_pos p] | rw [if_pos r,if_neg p]
          | rw [if_neg r,if_pos p] | rw [if_neg r,if_neg p]
  all_goals cases s 0 <;> cases u 0 <;> decide

private theorem cost (s t u : State) :
    changed s u + remaining u ≤ remaining s + 2 * fault s t + 2 * fault t u := by
  unfold fault
  have a := disturbed s u
  cases h : valid s t <;> cases k : valid t u
  · exact Nat.le_trans a (Nat.le_add_right _ 2)
  · exact a
  · exact a
  · exact clean h k

private theorem opening (s t : State) :
    remaining s + remaining t + 2 * fault s t ≤ 3 + 4 * fault s t := by
  unfold remaining fault
  cases h : valid s t <;> cases a : s 0 <;> cases b : t 0
  all_goals try rw [if_pos (consecutive h a b)]
  all_goals
    by_cases p : partner s <;> by_cases q : partner t
    all_goals try rw [if_pos p]
    all_goals try rw [if_neg p]
    all_goals try rw [if_pos q]
    all_goals try rw [if_neg q]
    all_goals decide

abbrev History := Nat → State

def changes (x : History) : Nat → Nat
  | 0 => 0
  | n+1 => changes x n + changed (x n) (x (n+2))

def faults (x : History) : Nat → Nat
  | 0 => 0
  | n+1 => faults x n + fault (x n) (x (n+1))

private theorem addStep {a b c d e p q r : Nat}
    (h : a + p + q + 2*d ≤ 3 + 4*b) (k : c + r ≤ p + 2*d + 2*e) :
    a+c+q+r+2*e ≤ 3 + 4*(b+e) := by
  calc
    a+c+q+r+2*e = a+q+(c+r)+2*e := by
      rw [Nat.add_right_comm a c q, Nat.add_assoc (a+q) c r]
    _ ≤ a+q+(p+2*d+2*e)+2*e := Nat.add_le_add_right (Nat.add_le_add_left k _) _
    _ = a+p+q+2*d+4*e := by
      have double : 2*e = e+e := by
        rw [Nat.succ_mul 1, Nat.succ_mul 0, Nat.zero_mul, Nat.zero_add]
      have four : 4*e = 2*e + 2*e := by
        rw [Nat.succ_mul 3, Nat.succ_mul 2, Nat.add_assoc, double]
      rw [← Nat.add_assoc (a+q) (p+2*d) _, ← Nat.add_assoc (a+q) p _,
          Nat.add_right_comm a q p, Nat.add_assoc _ (2*e) (2*e), four]
    _ ≤ 3 + 4*b + 4*e := Nat.add_le_add_right h _
    _ = 3 + 4*(b+e) := by rw [Nat.mul_add,Nat.add_assoc]

-- Keep the last transition in the account: it can spoil another
-- comparison on the next tick, even if there is no further fault.
theorem balance (x : History) (n : Nat) :
    changes x n + remaining (x n) + remaining (x (n+1)) + 2 * fault (x n) (x (n+1))
      ≤ 3 + 4 * faults x (n+1) := by
  induction n with
  | zero =>
    change 0 + remaining (x 0) + remaining (x 1) + 2 * fault (x 0) (x 1)
      ≤ 3 + 4 * (0 + fault (x 0) (x 1))
    rw [Nat.zero_add,Nat.zero_add]
    exact opening _ _
  | succ n ih =>
    have a := cost (x n) (x (n+1)) (x (n+2))
    rw [changes,faults]
    exact addStep ih a

/-- n comparisons need n+2 frames and n+1 transitions. An arbitrarily
large set of errors on one tick still counts at most once. -/
theorem bound (x : History) (n : Nat) :
    changes x n ≤ 3 + 4 * faults x (n+1) := by
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (balance x n)

#print axioms balance
#print axioms bound

/-- There is no assumption at distance four or beyond five. The
hypothesis is on update equations, not on the values in the window. -/
theorem three (x : History) (h : ∀ t, valid (x t) (x (t+1)) = true) (n : Nat) :
    changes x n ≤ 3 := by
  have none (k : Nat) : faults x k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [faults,ih,fault,h]; rfl
  have q := bound x n
  rw [none] at q
  exact q

private theorem allAt {a b : State} (h : ∀ j, b j = step a j) : valid a b = true := by
  have aux (l : List Int) : (l.all fun i => b i == step a i) = true := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change ((b j == step a j) && l.all (fun i => b i == step a i)) = true
      rw [ih,h]
      cases step a j <;> rfl
  exact aux watch

/-- Recenter using the two unit displacements of the line. -/
def offset (i : Int) : Int → Int
  | .ofNat n => Nat.repeat (· + 1) n i
  | .negSucc n => Nat.repeat (· - 1) (n+1) i

def around (i : Int) (s : State) : State := fun j => s (offset i j)

private theorem takeBack (n k : Nat) :
    (Int.ofNat (n+k) - Int.ofNat k) = Int.ofNat n := by
  cases k with
  | zero => rfl
  | succ k =>
    exact (Dao.Core.Arithmetic.subNatNatOfGe (Nat.le_add_left (k+1) n)).trans
      (congrArg Int.ofNat (Dao.Core.Arithmetic.addSubCancel _ _))

private theorem rightLeft (i : Int) : i + 1 - 1 = i := by
  cases i with
  | ofNat n => exact takeBack n 1
  | negSucc n => cases n <;> rfl

private theorem leftRight (i : Int) : i - 1 + 1 = i := by
  cases i with
  | ofNat n => cases n with
    | zero => rfl
    | succ m =>
      change (Int.ofNat (m+1) - Int.ofNat 1) + 1 = Int.ofNat (m+1)
      rw [takeBack]; rfl
  | negSucc n => rfl

private theorem unitL (i j : Int) : offset i (j-1) = offset i j - 1 := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n from takeBack n 1]
      exact (rightLeft (offset i (.ofNat n))).symm
  | negSucc n => rfl

private theorem unitR (i j : Int) : offset i (j+1) = offset i j + 1 := by
  cases j with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact (leftRight i).symm
    | succ n => exact (leftRight (offset i (.negSucc n))).symm

private theorem twoL (i : Int) : i - 2 = i - 1 - 1 := by
  cases i with
  | ofNat n => cases n with
    | zero => rfl
    | succ m => cases m with
      | zero => rfl
      | succ k =>
        rw [show Int.ofNat (k+2) - 2 = Int.ofNat k from takeBack k 2,
          show Int.ofNat (k+2) - 1 = Int.ofNat (k+1) from takeBack (k+1) 1]
        exact (takeBack k 1).symm
  | negSucc n => rfl

private theorem twoR (i : Int) : i + 2 = i + 1 + 1 := by
  cases i with
  | ofNat n => rfl
  | negSucc n => cases n with
    | zero => rfl
    | succ m => cases m <;> rfl

theorem recenter (s : State) (i j : Int) :
    around i (step s) j = step (around i s) j := by
  unfold around
  unfold step
  dsimp only
  rw [twoL (offset i j),twoL j,twoR (offset i j),twoR j,
    unitL,unitL,unitR,unitR,unitR]

theorem unforced (s : State) (i : Int) (n : Nat) :
    changes (fun t => around i (evolve s t)) n ≤ 3 := by
  apply three
  intro t
  apply allAt
  intro j
  exact recenter (evolve s t) i j

#print axioms three
#print axioms unforced

/-! Two different uses of the same five phases. In the first, every
site through radius four follows the law forever. In the second, a
single faulty tick per round reaches the upper bound. -/

inductive Phase where
  | first | second | third | fourth | fifth

open Phase

def next : Phase → Phase
  | first => second
  | second => third
  | third => fourth
  | fourth => fifth
  | fifth => first

def phase : Nat → Phase
  | 0 => first
  | n+1 => next (phase n)

private theorem lap (k : Nat) : phase (5*k) = first := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    change next (next (next (next (next (phase (5*k)))))) = first
    rw [ih]; rfl

def ring : Phase → State
  | first => sites [-6,-5,5,6]
  | second => sites [-6,-5,-4,4,5,6]
  | third => sites [-4,-3,3,4]
  | fourth => sites [-2,2]
  | fifth => sites [0]

def pulse (t : Nat) := ring (phase t)
def checkFour (a b : State) := [-4,-3,-2,-1,0,1,2,3,4].all fun i => b i == step a i

/-- All nine equations, from −4 to 4 inclusive, on each transition. -/
theorem innerLaw (t : Nat) : checkFour (pulse t) (pulse (t+1)) = true := by
  change checkFour (ring (phase t)) (ring (next (phase t))) = true
  cases phase t <;> decide +kernel

theorem fivePeriod (t : Nat) : pulse (t+5) = pulse t := by
  change ring (next (next (next (next (next (phase t)))))) = ring (phase t)
  cases phase t <;> rfl

theorem continues (k : Nat) :
    pulse (5*k+4) 0 = true ∧ pulse (5*k+6) 0 = false := by
  change ring (next (next (next (next (phase (5*k)))))) 0 = true ∧
    ring (next (next (next (next (next (next (phase (5*k)))))))) 0 = false
  rw [lap]
  exact ⟨rfl,rfl⟩

#print axioms innerLaw
#print axioms fivePeriod
#print axioms continues

/-! Sharpness for every number of faulty ticks. Follow the unforced
orbit through tick four. Restart it on the fifth transition. -/

def seed : State := sites [0,4,5,6]
def picture : Phase → State
  | first => seed
  | second => evolve seed 1
  | third => evolve seed 2
  | fourth => evolve seed 3
  | fifth => evolve seed 4

def reset (t : Nat) := picture (phase t)

private def centralChange : Phase → Nat
  | fourth => 0
  | first | second | third | fifth => 1

private def restart : Phase → Nat
  | fifth => 1
  | first | second | third | fourth => 0

private def bright : Phase → Bool
  | second | third => false
  | first | fourth | fifth => true

private theorem centre (p : Phase) : picture p 0 = bright p := by
  cases p <;> decide +kernel

private theorem ordinary (a : State) : fault a (step a) = 0 := by
  unfold fault
  rw [allAt (a := a) (b := step a) (fun _ => rfl)]
  rfl

private theorem lastFault : fault (picture fifth) (picture first) = 1 := by
  unfold fault
  cases h : valid (picture fifth) (picture first) with
  | false => rfl
  | true =>
    have e := picked (f := fun j => picture first j == step (picture fifth) j)
      (i := 1) (xs := watch) (by repeat first | exact List.Mem.head _ | apply List.Mem.tail) h
    have a : step (picture fifth) 1 = true := by decide +kernel
    change (false == step (picture fifth) 1) = true at e
    rw [a] at e
    exact Bool.noConfusion (show false = true from e)

private theorem cstep (n : Nat) :
    changes reset (n+1) = changes reset n + centralChange (phase n) := by
  rw [changes]
  apply congrArg (changes reset n + ·)
  change changed (picture (phase n)) (picture (next (next (phase n)))) = _
  unfold changed
  rw [centre,centre]
  cases phase n <;> rfl

private theorem fstep (n : Nat) :
    faults reset (n+1) = faults reset n + restart (phase n) := by
  rw [faults]
  apply congrArg (faults reset n + ·)
  change fault (picture (phase n)) (picture (next (phase n))) = _
  cases phase n
  · exact ordinary seed
  · exact ordinary (evolve seed 1)
  · exact ordinary (evolve seed 2)
  · exact ordinary (evolve seed 3)
  · exact lastFault

private theorem phaseAt (k m : Nat) : phase (5*k+m) = phase m := by
  induction m with
  | zero => exact lap k
  | succ m ih => exact congrArg next ih

theorem sharp (k : Nat) :
    changes reset (5*k+3) = 3+4*k ∧ faults reset (5*k+4) = k := by
  induction k with
  | zero =>
    constructor
    · rw [cstep,cstep,cstep]; rfl
    · rw [fstep,fstep,fstep,fstep]; rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    constructor
    · change changes reset (5*k+8) = _
      rw [cstep,cstep,cstep,cstep,cstep,ih.1]
      rw [phaseAt,phaseAt,phaseAt,phaseAt,phaseAt]
      rw [← Nat.add_assoc 3 (4*k) 4]
      rfl
    · change faults reset (5*k+9) = _
      rw [fstep,fstep,fstep,fstep,fstep,ih.2]
      rw [phaseAt,phaseAt,phaseAt,phaseAt,phaseAt]
      rfl

#print axioms sharp

/-- The constant three is attained even without a single restart. -/
theorem once : changes (evolve seed) 3 = 3 := by
  exact (sharp 0).1

#print axioms once

/-- Infinitely many two-step changes require arbitrarily many faulty
ticks *inside this one fixed neighbourhood*, regardless of what happens
elsewhere. The hypothesis refers to the actual centre, not a clock. -/
theorem necessary (x : History)
    (h : ∀ N, ∃ n, N ≤ n ∧ x n 0 ≠ x (n+2) 0) (K : Nat) :
    ∃ n, K < faults x n := by
  have later {m n : Nat} (le : m ≤ n) : changes x m ≤ changes x n := by
    induction le with
    | refl => exact Nat.le.refl
    | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  have many (k : Nat) : ∃ n, k ≤ changes x n := by
    induction k with
    | zero => exact ⟨0,Nat.le.refl⟩
    | succ k ih =>
      obtain ⟨n,u⟩ := ih
      obtain ⟨m,v,d⟩ := h n
      have cost : changed (x m) (x (m+2)) = 1 := by
        unfold changed
        cases a : x m 0 <;> cases b : x (m+2) 0 <;>
          first | rfl | exact (d (a.trans b.symm)).elim
      refine ⟨m+1,?_⟩
      rw [changes,cost]
      exact Nat.succ_le_succ (Nat.le_trans u (later v))
  obtain ⟨n,q⟩ := many (3+4*K+1)
  refine ⟨n+1,Nat.lt_of_not_ge (fun low => ?_)⟩
  exact Nat.not_succ_le_self _ (Nat.le_trans q (Nat.le_trans (bound x n)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 low) 3)))

#print axioms necessary

end LocalPeriod
