import SeedCapacity
import SeedLearner

/-!
Two countdowns agree until depth 2k. Consequently even an adaptive learner
must sometimes pay this *depth*. Dropping the bound gives convergence without
a sound finite stopping rule, even on a source that always answers false.
-/
namespace Seed

namespace Counter

def tick (reset : Nat) : Nat → Nat
  | 0 => reset
  | d+1 => d

def walk (r d : Nat) : Nat → Nat
  | 0 => d
  | n+1 => walk r (tick r d) n

def lamp : Nat → Bool
  | 0 => true
  | _+1 => false

def pulse (k r : Nat) (w : List Unit) := lamp (walk r k w.length)

theorem walkAdd (r d n m : Nat) :
    walk r d (n+m) = walk r (walk r d n) m := by
  induction n generalizing d with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    exact ih (tick r d)

theorem walkBound {d r k : Nat} (h : d ≤ k) (b : r ≤ k) (n : Nat) :
    walk r d n ≤ k := by
  induction n generalizing d with
  | zero => exact h
  | succ n ih =>
    apply ih
    cases d with
    | zero => exact b
    | succ _ => exact Nat.le_of_succ_le h

private def below : Nat → List Nat
  | 0 => [0]
  | k+1 => (k+1) :: below k

private theorem size (k : Nat) : (below k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem inside {d k : Nat} (h : d ≤ k) : d ∈ below k := by
  induction k with
  | zero =>
    have e := Nat.eq_zero_of_le_zero h
    rw [e]
    exact .head _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | b
    · exact .head _
    · exact .tail _ (ih (Nat.le_of_lt_succ b))

theorem limited {k r : Nat} (b : r ≤ k) : Cap (pulse k r) (k+1) := by
  rw [← size]
  refine capBy _ (fun x => walk r k x.length) (below k)
    (fun x => inside (walkBound (Nat.le_refl _) b x.length)) ?_
  intro x y eq u
  change walk r k x.length = walk r k y.length at eq
  unfold pulse
  rw [len, len, walkAdd, walkAdd, eq]

theorem flash (r d : Nat) : walk r d d = 0 := by
  induction d with
  | zero => rfl
  | succ _ ih => exact ih

theorem dark (r : Nat) {d n : Nat} (h : n < d) : lamp (walk r d n) = false := by
  induction n generalizing d with
  | zero => cases d with
    | zero => cases h
    | succ _ => rfl
  | succ n ih =>
    cases d with
    | zero => cases h
    | succ d => exact ih (Nat.lt_of_succ_lt_succ h)

private theorem next (r d n : Nat) :
    walk r d (d+1+n) = walk r r n := by
  rw [Nat.succ_add, ← Nat.add_succ, walkAdd, flash]
  rfl

theorem early (m : Nat) (w : List Unit) (h : w.length < (m+1)+(m+1)) :
    pulse (m+1) (m+1) w = pulse (m+1) m w := by
  unfold pulse
  rcases Nat.lt_or_ge (m+1) w.length with more | before
  · obtain ⟨t,e⟩ := Nat.le.dest more
    rw [← e, Nat.succ_add] at h
    have b := Nat.lt_of_succ_lt_succ (Nat.lt_of_add_lt_add_left h)
    rw [← e, next, next, dark _ (Nat.lt_succ_of_lt b), dark _ b]
  · rcases Nat.eq_or_lt_of_le before with atK | earlier
    · rw [atK, flash, flash]
    · rw [dark _ earlier, dark _ earlier]

def wait : Nat → List Unit
  | 0 => []
  | n+1 => () :: wait n

theorem waitLength (n : Nat) : (wait n).length = n := by
  induction n with
  | zero => rfl
  | succ _ h => exact congrArg Nat.succ h

theorem late (m : Nat) (w : List Unit) (h : w.length = (m+1)+(m+1)) :
    pulse (m+1) (m+1) w ≠ pulse (m+1) m w := by
  unfold pulse
  have e : (m+1)+(m+1) = m+1+1+m := (Nat.succ_add (m+1) m).symm
  rw [h, e, next, next, dark _ (Nat.lt_succ_self m), flash]
  exact Bool.false_ne_true

/-- An explicit pair for every positive k. Unary operations already suffice. -/
theorem sharp (k : Nat) (pos : 0 < k) :
    ∃ f g : List Unit → Bool, Cap f (k+1) ∧ Cap g (k+1) ∧
      (∀ w, w.length < k+k → f w = g w) ∧
      (∃ w, w.length = k+k ∧ f w ≠ g w) := by
  cases k with
  | zero => cases pos
  | succ m =>
    exact ⟨_, _, limited (Nat.le_refl _), limited (Nat.le_succ m), early m,
      wait _, waitLength _, late m _ (waitLength _)⟩

def quiet (_ : List Unit) := false

theorem quietCap : Cap quiet 1 :=
  capBy _ (fun _ => ()) [()] (fun _ => .head _) (fun _ _ _ _ => rfl)

theorem delayed (n : Nat) :
    ∃ g : List Unit → Bool, Cap g (n+2) ∧ (∀ w, w.length ≤ n → quiet w = g w) ∧
      quiet (wait (n+1)) ≠ g (wait (n+1)) := by
  refine ⟨pulse (n+1) 0, limited (Nat.zero_le _), fun _ b =>
    (dark _ (Nat.lt_succ_of_le b)).symm, ?_⟩
  unfold pulse
  rw [waitLength, flash]
  exact Bool.false_ne_true

end Counter

/-- A learner may choose each new experiment after seeing all prior answers,
and may run forever. A finite derivation records a depth ceiling on this run. -/
abbrev Strategy (A O : Type) :=
  List (List A × O) → Sum (List A) (List A → O)

inductive Issues {A O : Type} (P : Strategy A O) (f : List A → O) (d : Nat)
    (p : List A → O) : List (List A × O) → Prop where
  | done {log} (stop : P log = .inr p) : Issues P f d p log
  | ask {log w} (next : P log = .inl w) (small : w.length ≤ d)
      (rest : Issues P f d p ((w, f w) :: log)) : Issues P f d p log

theorem replay {A O : Type} {P : Strategy A O} {f g p : List A → O} {log d}
    (iss : Issues P f d p log) (agree : ∀ w, w.length ≤ d → f w = g w) :
    Issues P g d p log := by
  induction iss with
  | done stop => exact .done stop
  | @ask log w next small _ ih =>
    rw [agree w small] at ih
    exact .ask next small ih

def SoundOn {A O : Type} (P : Strategy A O) (C : (List A → O) → Prop) :=
  ∀ f, C f → ∀ d p, Issues P f d p [] → ∀ w, p w = f w

/-- At least one source forces a depth-2k trial before *any* sound
deterministic adaptive strategy can issue a globally correct rule. -/
theorem adaptiveLower (P : Strategy Unit Bool) {k : Nat} (pos : 0 < k)
    (ok : SoundOn P (fun f => Cap f (k+1))) :
    ∃ f, Cap f (k+1) ∧ ∀ d p, Issues P f d p [] → k+k ≤ d := by
  obtain ⟨f,g,cf,cg,early,w,_,late⟩ := Counter.sharp k pos
  refine ⟨f, cf, ?_⟩
  intro d p iss
  apply Nat.le_of_not_lt
  intro h
  have also := replay (g := g) iss (fun t b => early t (Nat.lt_of_le_of_lt b h))
  exact late ((ok _ cf _ _ iss w).symm.trans (ok _ cg _ _ also w))

def FiniteBehaviour {A O : Type} (f : List A → O) := ∃ k, Cap f (k+1)

/-- The obstruction persists even if every possible world is finite-state. -/
theorem noStop (P : Strategy Unit Bool) (ok : SoundOn P FiniteBehaviour)
    (d : Nat) (p : List Unit → Bool) : ¬ Issues P Counter.quiet d p [] := by
  intro iss
  obtain ⟨g,cg,h,late⟩ := Counter.delayed d
  have also := replay iss h
  exact late ((ok _ ⟨0, Counter.quietCap⟩ _ _ iss _).symm.trans
    (ok _ ⟨d+1,cg⟩ _ _ also _))

/-- Without a known common bound we can still keep revising. Eventually every
new hypothesis is correct on *all* words. The onset need not be detectable. -/
theorem eventuallyRight {A O : Type} [DecidableEq A] [DecidableEq O]
    (abc : Alphabet A) {f : List A → O} (finite : FiniteBehaviour f) :
    ∃ n, ∀ k, n ≤ k → ∀ w, (record abc k f).predict abc k w = f w := by
  obtain ⟨n, h⟩ := finite
  exact ⟨n, fun _ b => predict abc (h.larger (Nat.succ_le_succ b)) (recorded abc _ f)⟩

end Seed
