import SeedLineage

/-!
Can one dispense with a supplied period bound? A light is useful as a
landmark when different occurrences leave the same residual behaviour.
No such assumption is made about the much more frequent dark reading.
What is needed from outside is that condition, plus two visible events.
-/
namespace Seed.Interval
open Counter Coupling

abbrev Signal := List Unit → Bool
variable {f g : Signal} {d k n : Nat}

/-- Testing a first occurrence, including the current reading. -/
def first (f : Signal) : Nat → Bool
  | 0 => f []
  | n+1 => !f [] && first (fromWord f [()]) n

def Marked (f : Signal) :=
  ∀ x y, f x = true → f y = true → Same f x y

def Pattern (f : Signal) (k : Nat) := ∀ w, f w = pulse 0 k w

theorem Marked.later (q : Marked f) (s : List Unit) : Marked (fromWord f s) :=
  fun x y l r => (fromSame f s x y).mpr (q _ _ l r)

theorem first_eq (e : ∀ w, f w = g w) (n : Nat) : first f n = first g n := by
  induction n generalizing f g with
  | zero => exact e []
  | succ n ih =>
    rw [first,first,e [],ih (f := fromWord f [()]) (g := fromWord g [()]) (fun w => e ([()] ++ w))]

theorem firstPulse (k d : Nat) : first (pulse d k) d = true := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

theorem Pattern.next (q : Pattern f k) :
    f [] = true ∧ first (fromWord f [()]) k = true :=
  ⟨q [],(first_eq (g := pulse k k) (fun w => q ([()] ++ w)) k).trans (firstPulse k k)⟩

theorem Pattern.cyclic (q : Pattern f k) : Cyclic f k := by
  refine ⟨wait k,fun w => ?_⟩
  rw [q w]
  unfold answers clock pulse
  rw [len,waitLength,walkAdd,flash]

theorem Pattern.marked (q : Pattern f k) : Marked f := by
  have zero {x : List Unit} (h : f x = true) : walk k 0 x.length = 0 := by
    rw [q x] at h
    unfold pulse at h
    cases e : walk k 0 x.length with
    | zero => rfl
    | succ d => rw [e] at h; cases h
  intro x y l r u
  rw [q _,q _]
  unfold pulse
  rw [len,len,walkAdd,walkAdd,zero l,zero r]

/-- Starting at a marked occurrence, *one observed return* fixes the
complete future. The number k counts the dark readings between flashes. -/
theorem identify (mark : Marked f) (on : f [] = true)
    (seen : first (fromWord f [()]) k = true) : Pattern f k := by
  have next (x : List Unit) (lit : f x = true) :
      first (fromWord f (x ++ [()])) k = true :=
    (first_eq (g := fromWord f [()]) ((mark x [] lit on).after [()]) k).trans seen
  have aux (w : List Unit) (p : List Unit) (d : Nat) (e : first (fromWord f p) d = true) :
      f (p ++ w) = pulse d k w := by
    induction w generalizing p d with
    | nil =>
      rw [appNil]
      cases d with
      | zero =>
        change f (p ++ []) = true at e
        rw [appNil] at e
        exact e
      | succ n =>
        rw [first] at e
        unfold fromWord at e
        rw [appNil] at e
        cases z : f p with
        | false => rfl
        | true => rw [z] at e; cases e
    | cons a w ih =>
      cases a
      rw [← show p ++ [()] ++ w = p ++ (() :: w) from assoc ..]
      cases d with
      | zero =>
        change f (p ++ []) = true at e
        rw [appNil] at e
        exact ih (p ++ [()]) k (next p e)
      | succ d =>
        rw [first] at e
        have rest : first (fromWord f (p ++ [()])) d = true := by
          have a : first (fromWord (fromWord f p) [()]) d = true := by
            cases t : fromWord f p [] <;> rw [t] at e
            · exact e
            · cases e
          exact (first_eq (f := fromWord f (p ++ [()])) (g := fromWord (fromWord f p) [()])
            (fun v => congrArg f (assoc p [()] v)) d).trans a
        exact ih (p ++ [()]) d rest
  exact fun w => aux w [] 0 on

theorem precedes (h : first f d = true) {i : Nat} (e : i < d) : f (wait i) = false := by
  induction d generalizing f i with
  | zero => cases e
  | succ d ih =>
    rw [first] at h
    cases x : f [] with
    | true => rw [x] at h; cases h
    | false =>
      rw [x] at h
      cases i with
      | zero => exact x
      | succ i => exact ih (f := fromWord f [()]) h (Nat.lt_of_succ_lt_succ e)

theorem atMark (h : first f d = true) : f (wait d) = true := by
  induction d generalizing f with
  | zero => exact h
  | succ d ih =>
    rw [first] at h
    cases x : f [] <;> rw [x] at h
    · exact ih (f := fromWord f [()]) h
    · cases h

theorem within (g : Signal) (n : Nat) :
    (∃ i, i ≤ n ∧ first g i = true) ∨ (∀ w, w.length ≤ n → g w = false) := by
  induction n generalizing g with
  | zero =>
    cases x : g [] with
    | true => exact .inl ⟨0,Nat.le_refl _,x⟩
    | false =>
      right
      intro w b
      cases w with
      | nil => exact x
      | cons a w => cases b
  | succ n ih =>
    cases x : g [] with
    | true => exact .inl ⟨0,Nat.zero_le _,x⟩
    | false =>
      rcases ih (fromWord g [()]) with ⟨i,b,e⟩ | no
      · left
        refine ⟨i+1,Nat.succ_le_succ b,?_⟩
        rw [first,x]; exact e
      · right
        intro w b
        cases w with
        | nil => exact x
        | cons a w => cases a; exact no _ (Nat.le_of_succ_le_succ b)

/-- If a light never returns, there are at most two distinguishable
positions, the start and all nonempty histories. -/
theorem silent (no : ∀ w, fromWord f [()] w = false) : Cap f 2 := by
  let code : List Unit → Bool := fun w => w.isEmpty
  apply capBy f code [true,false]
  · intro w
    cases code w with
    | true => exact .head _
    | false => exact .tail _ (.head _)
  intro x y e u
  cases x with
  | nil =>
    cases y with
    | nil => rfl
    | cons _ _ => cases e
  | cons a x =>
    cases y with
    | nil => cases e
    | cons b y =>
      cases a; cases b
      exact (no (x ++ u)).trans (no (y ++ u)).symm

/-- At a marked start, reaching an upper bound N ≥ 3 is equivalent to
the very next flash being N steps later. No assumed clock model. -/
theorem full (mark : Marked f) (on : f [] = true) (large : 2 ≤ n) (cap : Cap f (n+1)) :
    first (fromWord f [()]) n = true ↔ ¬ Cap f n := by
  constructor
  · exact fun seen => (identify mark on seen).cyclic.exact.2
  · intro high
    rcases within (fromWord f [()]) n with ⟨i,b,e⟩ | dark
    · rcases Nat.eq_or_lt_of_le b with rfl | small
      · exact e
      · exact False.elim (high ((identify mark on e).cyclic.exact.1.larger small))
    · have never (x : List Unit) : fromWord f [()] x = false := by
        obtain ⟨y,b,q⟩ := reaches unary (cap.after [()]) x
        exact q.now.trans (dark y b)
      exact False.elim (high ((silent never).larger large))

/-- The first sighting, by itself, is consistent with any interval. -/
theorem oneNotEnough (k : Nat) :
    Pattern (pulse 0 k) k ∧ Pattern (pulse 0 (k+1)) (k+1) ∧
    pulse 0 k [] = pulse 0 (k+1) [] ∧
    pulse 0 k (wait (k+1)) ≠ pulse 0 (k+1) (wait (k+1)) := by
  refine ⟨fun _ => rfl,fun _ => rfl,rfl,?_⟩
  unfold pulse
  rw [waitLength]
  change lamp (walk k k k) ≠ lamp (walk (k+1) (k+1) k)
  rw [flash,dark _ (Nat.lt_succ_self _)]
  exact fun e => Bool.false_ne_true e.symm

end Seed.Interval
