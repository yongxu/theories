import TimingAtHand

/-! The lower bound uses just one route, one original past, zero
background, and allocations that give everything to the right.
The only private changes needed are single objections. -/
set_option autoImplicit false
namespace InTime.LastCrossing
open SharedDecision AtTheReceiver JointDecision.Raw.Four JointDecision.Field
open Division.Return.CommonField Division.Demo Composite JointDecision.Attempts
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {n : ℕ} {ρ : Release} {strict : Bool} {send : Timing} {read : Decision G n}

def rightOnly (d : Two G) (p q : Past) (old : Bool) : Panel :=
  let w := changed d p q true true 0 (if old then 3 else 0)
  family (lastStock true) middle (portion (portion w middle 0) none 0)

theorem rightValue (fr : d.Free) (ne : p ≠ q) (old : Bool) :
    let r := rightOnly d p q old
    r.data a = 0 ∧ r.data m = 0 ∧ r.data b = (if old then -4 else -1) ∧
      lowerBound r.data := by
  have val : (changed d p q true true 0 (if old then 3 else 0)) middle =
      (if old then -4 else -1) := by rw [signed fr ne];cases old <;> decide
  intro r
  have data : r.data a = 0 ∧ r.data m = 0 ∧ r.data b = (if old then -4 else -1) := by
    simp [r,rightOnly,SharedDecision.family,place,a,m,b,portion,val]
  refine ⟨data.1,data.2.1,data.2.2,?_⟩
  have sum : ∑ i, r.data i = (if old then -4 else -1) :=
    (SharedDecision.total (anyShare _ middle 0) (anyShare _ none 0) (lastStock true)).trans val
  intro i
  rw [sum]
  rcases i with _|(_|⟨⟨⟩⟩)
  · change _ ≤ r.data a;rw [data.1];omega
  · change _ ≤ r.data m;rw [data.2.1];omega
  change _ ≤ r.data b;rw [data.2.2];omega

def twoPanels (strict : Bool) (d : Two G) (p q : Past) (ρ : Release)
    (send : Timing) (read : Decision G n) :=
  ∀ old votes i, let r := rightOnly d p q old
    acceptable strict d (which p q true) (refused old votes)
      (read i (r.rows i) (see send ρ n r votes i))

theorem includesRight (ok : timelyChoice strict d p q ρ send read) :
    twoPanels strict d p q ρ send read :=
  fun old => ok true true old 0 _ _ (anyShare _ _ 0) (anyShare _ _ 0)

theorem noWrites (r : Panel) (τ σ : Release) (k : ℕ) :
    Division.Return.CommonField.run r.rows r.data τ (notes (noneRaised Places)) k =
    Division.Return.CommonField.run r.rows r.data σ (notes (noneRaised Places)) k := by
  have off (t : Release) (j : ℕ) (i : Places) :
      entry t (notes (noneRaised Places)) j i = 0 := by
    simp [entry,notes,noneRaised,WhoActs.request]
  induction k with
  | zero => simp only [Division.Return.CommonField.run,off]
  | succ k ih => simp only [Division.Return.CommonField.run,off,ih]

theorem mustArrive (ok : twoPanels strict d p q ρ send read) (i j : Places) (ji : j ≠ i) :
    let r := rightOnly d p q false
    send r (only j) j + distance middleHere j i ≤ n := by
  intro r
  by_contra late
  have hub : Division.Return.Hub r.rows middleHere := shape (goneAtD true) _
  have same : see send ρ n r (only j) i = see send ρ n r (noneRaised Places) i := by
    apply Prod.ext
    · simp [see,only,noneRaised,Ne.symm ji]
    funext k
    have hit := notHere (a := j) (τ := send r (only j)) (v := r.data)
      (z := notes (only j)) (w := notes (noneRaised Places)) hub
      (by intro b bj;simp [notes,only,noneRaised,bj]) k.val i (by omega)
    exact hit.trans (congrFun (noWrites r _ _ k.val) i)
  have both := ok false (only j) i
  dsimp only at both
  rw [same] at both
  exact (twoDemands both (.inr ⟨j,by simp [only]⟩)
    (ok false (noneRaised Places) i) (by simp [refused,noneRaised])).2 rfl

theorem availability (legal : admissible ρ send) (ok : twoPanels strict d p q ρ send read) :
    inReach ρ n := by
  have other (i j : Places) (ji : j ≠ i) : ρ j + distance middleHere j i ≤ n :=
    (Nat.add_le_add_right (legal.1 _ _ _) _).trans (mustArrive ok i j ji)
  intro i j
  by_cases ji : j = i
  · subst j
    have diff : ∃ k : Places, i ≠ k := by
      by_cases ia : i = a
      · exact ⟨b,by rw [ia];decide⟩
      exact ⟨a,ia⟩
    obtain ⟨k,h⟩ := diff
    have lim := other k i h
    simp [distance];omega
  exact other i j ji

end
end InTime.LastCrossing
