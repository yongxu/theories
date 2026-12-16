import TheSameReply

/- The exact counterfactual test for the executable first decision.
   Its choice set is always the list of actual replies. The comparison
   can consult either that list or the larger set of physical options. -/
set_option autoImplicit false
namespace Concern.Account.Episode

def inspect (allOptions : Bool) : Scope :=
  if allOptions then .all else .replies

variable (p : Params) (s : Nat) (taken allOptions : Bool)

def pool : List End :=
  let eligible := Mode.noLesson :: modes p
  if allOptions then eligible.flatMap (paths p)
  else eligible.map (replies p s taken)

def judges := onList (proceeds s) damage (weight p taken) (pool p s taken allOptions)

theorem usingReplies (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) :
    route p s (inspect allOptions) taken =
    choose p.reverse (judges p s taken allOptions)
      (replies p s taken .noLesson) ((modes p).map (replies p s taken)) := by
  cases allOptions <;> simp only [route,inspect,Bool.false_eq_true,if_false,if_true,
    sameReply p s taken odd] <;> rfl

theorem membership (available : p.fee ≤ 8) (x : End) :
    x ∈ pool p s taken allOptions ↔
      if allOptions then pooled (can p) x else responses (replies p s taken) x := by
  cases allOptions
  · simp only [pool,Bool.false_eq_true,if_false,responses,List.mem_map,
      allOffered p available,true_and]
  · simp only [pool,if_true,pooled,List.mem_flatMap,listed,allOffered p available,true_and]

theorem legitimate (available : p.fee ≤ 8) (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1)
    (y : End) (hy : y ∈ pool p s taken allOptions) : pooled (can p) y := by
  rw [membership p s taken allOptions available y] at hy
  split at hy
  · exact hy
  obtain ⟨m,rfl⟩ := hy
  exact ⟨m,(fulfills p s taken odd m).1⟩

theorem ceiling {x y : End} (pos : 0 < weight p taken x) : weight p taken y ≤ weight p taken x := by
  unfold weight at pos ⊢
  split at pos <;> split <;> omega

/-- Test a specific alternative in a finite list, without evaluating
    the revised choice or the opponent's earlier intervention. -/
def cheaper (x : End) :=
  avoidable (proceeds s) (atRate damage (weight p taken x))
    (· ∈ pool p s taken allOptions) x

theorem decision_iff (available : p.fee ≤ 8) (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) :
    route p s (inspect allOptions) taken = route p s .dated taken ↔
      ¬ cheaper p s taken allOptions (route p s .dated taken) := by
  obtain ⟨i,actual,ok⟩ := originally p s taken available odd
  rw [usingReplies p s taken allOptions odd]
  have value (y : End) : judges p s taken allOptions y =
      basedOnHarm (proceeds s) damage (weight p taken) (· ∈ pool p s taken allOptions) y :=
    onList_eq ..
  constructor
  · intro eq
    rw [actual]
    apply (retains_iff ok (legitimate p s taken allOptions available odd)
      (fun h _ _ => ceiling p taken h)).mp
    intro j
    rw [← value,← value,← actual,← eq]
    apply (maximizes _ _ _ _).2
    exact List.mem_map.mpr ⟨j,allOffered p available j,rfl⟩
  · intro no
    apply preserveChoice (f := proceeds s)
    · intro y _
      rw [value]
      exact (limits (proceeds s) (atRate damage (weight p taken y))
        (· ∈ pool p s taken allOptions) y).2
    · change judges p s taken allOptions (route p s .dated taken) = _
      rw [value]
      unfold basedOnHarm standing
      unfold cheaper at no
      rw [if_neg no]
      rfl

theorem zeroProceeds : proceeds 0 = amount := by
  funext e
  simp [proceeds]

theorem unmodified (available : p.fee ≤ 8) (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) :
    route p 0 (inspect allOptions) = original p := by
  funext captured
  have old : route p 0 .dated captured = original p captured := by
    have localEq : branch p 0 .dated captured = learned p captured := by
      funext m
      simp only [branch,zeroProceeds]
      rfl
    simp only [route,localEq,zeroProceeds]
    rfl
  rw [← old]
  apply (decision_iff p 0 captured allOptions available odd).mpr
  rw [old]
  obtain ⟨m,winner,ok,_⟩ := bothAccounts p captured available odd
  rw [winner]
  rintro ⟨y,hy,lower,cheap⟩
  rw [zeroProceeds] at cheap
  have avoid : avoidable amount (atRate damage (weight p captured (learned p captured m)))
      (pooled (can p)) (learned p captured m) :=
    ⟨y,legitimate p 0 captured allOptions available odd y hy,lower,cheap⟩
  have self := ok.1 m
  have localAvoid := (noNewWitness _ _ _ _ (coverage p captured) self).mp avoid
  have bestLocal := (later_iff _ _ self).mp (ok.2.1 m)
  apply untouched _ _ bestLocal
  obtain ⟨z,hz,less,saving⟩ := localAvoid
  refine ⟨z,hz,?_,?_⟩
  all_goals
    rw [← amountLoss p captured]
    unfold priced
    rw [← oneMode p captured m _ _ self hz]
  · exact less
  · exact saving

/-- Endogenous prior interference also agrees. -/
theorem includingOther (available : p.fee ≤ 8) (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) :
    let other := route p 0 (inspect allOptions)
    sabotage p other = sabotage p (original p) ∧ other (sabotage p other) = played p := by
  rw [unmodified p allOptions available odd]
  exact ⟨rfl,rfl⟩

/-- Net ties with different cash can break both comparisons.
    Filter and interference cost 5, harm priced at 4. -/
def tied (rev : Bool) : Params := ⟨5,1,8,10,rev⟩

theorem reversedTie :
    played (tied false) = unfiltered ∧
    played (tied true) = ⟨.shared,.withdraw,.noTrade,false,false,9⟩ ∧
    (∀ allOptions rev : Bool, let p := tied rev
       let other := route p 0 (inspect allOptions)
       sabotage p other = false ∧ other false = unfiltered) := by
  refine ⟨by decide,by decide,?_⟩
  intro allOptions rev
  cases allOptions <;> cases rev <;> decide

#print axioms reversedTie
#print axioms decision_iff
#print axioms unmodified
#print axioms includingOther
end Concern.Account.Episode
