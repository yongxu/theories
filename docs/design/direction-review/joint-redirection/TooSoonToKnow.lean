import OnlyOnTheRight

/-! To act by round two the left objector must speak at zero,
before it can distinguish whether the old sender objected. It
therefore cancels the old objection in a second, feasible past.
The centre has the same whole trace and would restore in both. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open SharedDecision AtTheReceiver JointDecision.Raw.Four
open Division.Return.CommonField Division.Demo Composite JointDecision.Attempts
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {n : ℕ} {ρ : Release} {strict : Bool} {send : Timing} {read : Decision G n}

def votesIn (old : Bool) := if old then only a else noneRaised Places

theorem centreRecord (fr : d.Free) (ne : p ≠ q) (old : Bool)
    (sent : old = true → send (rightOnly d p q old) (only a) a = 0) :
    let r := rightOnly d p q old
    let seq := fun k => Division.Return.CommonField.run r.rows r.data
      (send r (votesIn old)) (notes (votesIn old)) k m
    seq 0 = 0 ∧ ∀ k, seq (k+1) + 2 * seq k = -1 := by
  intro r seq
  have zero : r.data m = 0 := (rightValue fr ne old).2.1
  have silent : votesIn old m ≠ true := by cases old <;> decide
  constructor
  · simp [seq,Division.Return.CommonField.run,entry,notes,WhoActs.request,silent,zero]
  intro k
  have enough : reaches (send r (votesIn old)) m (votesIn old) (k+1) := by
    intro j yes
    cases old
    · simp [votesIn,noneRaised] at yes
    have eq : j = a := by simpa [votesIn,only] using yes
    subst j
    change send _ (only a) a + distance middleHere a m ≤ k+1
    rw [sent rfl,show distance middleHere a m = 1 by decide];omega
  have sum : (∑ j, r.data j) + ∑ j, notes (votesIn old) j = -1 := by
    have val := rightValue fr ne old
    have a' : r.data none = 0 := val.1
    have b' : r.data (some (some ())) = (if old then -4 else -1) := val.2.2.1
    have m' : r.data (some none) = 0 := zero
    cases old <;> simp [Fintype.sum_option,notes,votesIn,noneRaised,only,WhoActs.request,a,a',b',m']
  apply Eq.trans _ sum
  exact settle true _ _ _ m silent k (by simp [firstRead,middleHere]) enough

private theorem matchSeq {a b : ℕ → ℤ}
    (l : a 0 = 0 ∧ ∀ k, a (k+1) + 2 * a k = -1)
    (r : b 0 = 0 ∧ ∀ k, b (k+1) + 2 * b k = -1) (k : ℕ) : a k = b k := by
  induction k with
  | zero => exact l.1.trans r.1.symm
  | succ k ih =>
    have x := l.2 k
    have y := r.2 k
    omega

private theorem noTime (t n : ℕ) (le : t + 2 ≤ n) (short : ¬3 ≤ n) : t = 0 := by omega

private theorem forced (fr : d.Free) (ne : p ≠ q) (legal : admissible ρ send) (ok : twoPanels strict d p q ρ send read)
    (short : ¬3 ≤ n) : send (rightOnly d p q true) (only a) a = 0 := by
  let r := rightOnly d p q false
  let s := rightOnly d p q true
  have atOnce : send r (only a) a = 0 := by
    have limit := mustArrive ok b a (by decide)
    change send r (only a) a + distance middleHere a b ≤ n at limit
    rw [show distance middleHere a b = 2 by decide] at limit
    exact noTime _ _ limit short
  have data : r.data a = s.data a :=
    (rightValue fr ne false).1.trans (rightValue fr ne true).1.symm
  exact (legal.2 r s a rfl data).mp atOnce

private theorem sameCentre (fr : d.Free) (ne : p ≠ q)
    (sent : send (rightOnly d p q true) (only a) a = 0) :
    see send ρ n (rightOnly d p q true) (only a) m =
    see send ρ n (rightOnly d p q false) (noneRaised Places) m := by
  have left := centreRecord (send := send) fr ne false (by simp)
  have right := centreRecord (send := send) fr ne true (fun _ => sent)
  let seq (old : Bool) := fun k =>
    let r := rightOnly d p q old
    Division.Return.CommonField.run r.rows r.data (send r (votesIn old)) (notes (votesIn old)) k m
  have path := matchSeq (a := seq true) (b := seq false) right left
  apply Prod.ext
  · simp [see,only,a,m,noneRaised]
  funext k
  exact path k.val

theorem threeNeeded (fr : d.Free) (ne : p ≠ q)
    (legal : admissible ρ send) (ok : twoPanels strict d p q ρ send read) : 3 ≤ n := by
  by_contra short
  let r := rightOnly d p q false
  let s := rightOnly d p q true
  have same := sameCentre (n := n) (ρ := ρ) fr ne (forced fr ne legal ok short)
  have first := ok true (only a) m
  have agree : read m (s.rows m) (see send ρ n s (only a) m) =
      read m (r.rows m) (see send ρ n r (noneRaised Places) m) :=
    congrArg (read m (s.rows m)) same
  have stop := (congrArg (acceptable strict d (which p q true) (refused true (only a)))
    agree).mp first
  have start := ok false (noneRaised Places) m
  exact (twoDemands stop (.inl rfl) start (by simp [refused,noneRaised])).2 rfl

theorem flexibleTiming (fr : d.Free) (ne : p ≠ q) :
    (∃ send : Timing, admissible ρ send ∧ ∃ read : Decision G n,
      timelyChoice strict d p q ρ send read) ↔ 3 ≤ n ∧ inReach ρ n := by
  constructor
  · rintro ⟨send,legal,read,ok⟩
    have sample := includesRight ok
    exact ⟨threeNeeded fr ne legal sample,availability legal sample⟩
  intro time
  exact ⟨here ρ,localWrite ρ,_,byItself fr ne time⟩

/-- Only the issuer of a veto uses the private test. With the
lower bound on quiet allocations, the final rule does not see a
position, a response to a probe, or the local release time. -/
def sharedRead (d : Two G) (p q : Past) (ρ : Release) (send : Timing)
    (f : View n → Option (Plan G)) :=
  ∀ way e old w v u,
    JointDecision.Field.inherits (changed d p q way e w (if old then 3 else 0)) middle v →
    JointDecision.Field.inherits v none u → ∀ votes i,
      let r := family (lastStock way) middle u
      (¬refused old votes → lowerBound r.data) →
      acceptable true d (which p q e) (refused old votes) (f (see send ρ n r votes i))

theorem noRoleAtDecision (fr : d.Free) (ne : p ≠ q) :
    (∃ send : Timing, admissible ρ send ∧ ∃ f : View n → Option (Plan G),
      sharedRead d p q ρ send f) ↔ 3 ≤ n ∧ inReach ρ n := by
  constructor
  · rintro ⟨send,legal,f,ok⟩
    have sample : twoPanels true d p q ρ send (fun _ _ => f) := by
      intro old votes i
      exact ok true true old 0 _ _ (JointDecision.Field.anyShare _ _ 0)
        (JointDecision.Field.anyShare _ _ 0) votes i (fun _ => (rightValue fr ne old).2.2.2)
    exact ⟨threeNeeded fr ne legal sample,availability legal sample⟩
  intro time
  refine ⟨here ρ,localWrite ρ,screen d p q,?_⟩
  intro way e old w v u x y votes i r bound
  rw [atHand time way u votes i]
  exact restrictedReadings fr ne ((enough ρ n).mpr time) way e old w x y votes i bound

end
end InTime.LastCrossing
