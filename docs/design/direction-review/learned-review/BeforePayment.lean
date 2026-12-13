import GeneralInquiry
import Settlement

/-! From the offline PC1 payment test to a single decision based on
    the current record. No future bill is handed to the payer. -/
namespace BeforePayment

open PaidConcepts PaidConcepts.Settlement GeneralInquiry

structure Terms where
  cap : Nat
  total : Nat
  upper : Nat
  bound : upper ≤ total

structure Tape where
  first : List Bill
  middle : List Bill
  last : List Bill
  initial : Int

variable (p : Terms)

def limit (w : Tape) : Nat :=
  upfront p.cap p.upper w.middle (finish p.cap w.first w.initial)

def works (w : Tape) (x : Nat) : Prop :=
  x ≤ p.upper ∧ plan p.cap w.first w.middle w.last w.initial x (p.total-x)

theorem offline (w : Tape) : (∃ x, works p w x) ↔ works p w (limit p w) := by
  constructor
  · intro ok
    have hi : limit p w ≤ p.upper := by unfold limit upfront; split <;> omega
    exact ⟨hi,(canPostpone _ _ _ _ _ _ _ p.bound).mp ok⟩
  · exact fun h => ⟨_,h⟩

/-- Once x works, every larger prepayment up to this tape's middle
    limit also works. Clipping the account after each batch is retained. -/
theorem raise (w : Tape) {x : Nat} (ok : works p w x) :
    x ≤ limit p w ∧ ∀ y, x ≤ y → y ≤ limit p w → works p w y := by
  let a := finish p.cap w.first w.initial
  obtain ⟨hx,hf,hm,hl⟩ := ok
  obtain ⟨le,afford⟩ := greatest p.cap p.upper x w.middle a hx hm
  refine ⟨le,?_⟩
  intro y xy ylimit
  have top : limit p w ≤ p.upper := by unfold limit upfront; split <;> omega
  have yt := Nat.le_trans ylimit top
  change funded p.cap w.middle (a - limit p w) at afford
  have more : a - (limit p w : Int) ≤ a - y := by omega
  have bound := p.bound
  have later := limited p.cap w.middle (a-x) (a-y) ((y:Int)-x) (by omega) (by omega)
  have better : finish p.cap w.middle (a-x) - ((p.total-x : Nat) : Int) ≤
      finish p.cap w.middle (a-y) - ((p.total-y : Nat) : Int) := by omega
  refine ⟨yt,hf,⟨Int.le_trans afford.1 more,?_⟩,⟨Int.le_trans hl.1 better,?_⟩⟩
  · exact cheaper _ 0 0 (by decide) _ _ _ more afford.2
  · exact cheaper _ 0 0 (by decide) _ _ _ better hl.2

private theorem least {B : Tape → Prop} (inh : ∃ w, B w) :
    ∃ v, B v ∧ ∀ w, B w → limit p v ≤ limit p w := by
  suffices aux : ∀ n : Nat, (∃ w, B w ∧ limit p w = n) →
      ∃ v, B v ∧ ∀ w, B w → limit p v ≤ limit p w by
    obtain ⟨w,h⟩ := inh
    exact aux _ ⟨w,h,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨v,hv,e⟩
    by_cases prev : ∃ w, B w ∧ limit p w < n
    · obtain ⟨w,b,lt⟩ := prev
      exact ih _ lt ⟨w,b,rfl⟩
    · exact ⟨v,hv,fun w h => e ▸ Nat.le_of_not_lt (fun lt => prev ⟨w,h,lt⟩)⟩

/-- The quantifier includes w = v. The least of the offline limits
    is simultaneously affordable on every tape in the observation class. -/
theorem inAdvance {M : Type} (B : Tape → Prop) (record : Tape → M) :
    Shared B record (works p) ↔
      ∀ w v, B w → B v → record w = record v → ∃ x, works p w x ∧ works p v x := by
  constructor
  · rintro ⟨choose,h⟩ w v bw bv same
    exact ⟨choose (record w),h w bw,by rw [same]; exact h v bv⟩
  · intro pairs
    rw [sharedIff]
    intro m
    by_cases seen : ∃ w, B w ∧ record w = m
    · obtain ⟨v,⟨bv,mv⟩,small⟩ := least p seen
      refine ⟨limit p v,?_⟩
      intro w bw mw
      obtain ⟨x,hx,hv⟩ := pairs w v bw bv (mw.trans mv.symm)
      exact (raise p w hx).2 _ (raise p v hv).1 (small w ⟨bw,mw⟩)
    · exact ⟨0,fun w bw mw => False.elim (seen ⟨w,bw,mw⟩)⟩

/-- Same cash and total, no past bills. In the tight first future
    the first floor requires deferring all four. In the other future,
    a full store clips the inflow and at least two must be prepaid. -/
def terms : Terms := ⟨5,4,2,by decide⟩
def tight : Tape := ⟨[],[⟨5,by decide,0,false,false⟩],[⟨1,by decide,0,false,false⟩],5⟩
def clipped : Tape := ⟨[],[⟨1,by decide,4,false,false⟩],[⟨3,by decide,0,false,false⟩],5⟩

theorem opposition (x : Nat) :
    (works terms tight x ↔ x = 0) ∧ (works terms clipped x ↔ x = 2) := by
  simp [works, terms, tight, clipped, plan, funded, finish, survives, Bill.toll]
  omega

theorem differentChoices :
    (∀ w, w = tight ∨ w = clipped → works terms w (limit terms w)) ∧
    ¬ Shared (fun w => w = tight ∨ w = clipped)
        (fun w => (w.first,w.initial)) (works terms) := by
  constructor
  · rintro w (rfl|rfl)
    · exact (offline _ _).mp ⟨0,(opposition 0).1.mpr rfl⟩
    · exact (offline _ _).mp ⟨2,(opposition 2).2.mpr rfl⟩
  · intro shared
    obtain ⟨x,h,k⟩ := (inAdvance _ _ _).mp shared tight clipped (.inl rfl) (.inr rfl) rfl
    exact absurd (((opposition x).1.mp h).symm.trans ((opposition x).2.mp k)) (by decide)

/-- A finite list of candidate futures for one *given* record. Computing
    this list from the actual world is a separate inference problem. -/
def candidate : List Tape → Nat
  | [] => p.upper
  | w :: ws => min (limit p w) (candidate ws)

theorem candidateIff (ws : List Tape) (x : Nat) :
    x ≤ candidate p ws ↔ x ≤ p.upper ∧ ∀ w ∈ ws, x ≤ limit p w := by
  induction ws with
  | nil => simp [candidate]
  | cons w ws ih =>
    simp only [candidate, Nat.le_min, ih, List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

def testAll (ws : List Tape) : Bool :=
  let x := candidate p ws
  ws.all fun w => testPlan p.cap w.first w.middle w.last w.initial x (p.total-x)

theorem complete (ws : List Tape) :
    testAll p ws = true ↔ ∃ x, x ≤ p.upper ∧ ∀ w ∈ ws, works p w x := by
  obtain ⟨bound,all⟩ := (candidateIff p ws _).mp (Nat.le_refl _)
  simp only [testAll, List.all_eq_true, checkPlan]
  constructor
  · exact fun h => ⟨_,bound,fun w hw => ⟨bound,h w hw⟩⟩
  · rintro ⟨x,hx,ok⟩ w hw
    have lo := (candidateIff p ws x).mpr ⟨hx,fun v hv => (raise p v (ok v hv)).1⟩
    exact ((raise p w (ok w hw)).2 _ lo (all w hw)).2

theorem runExample :
    testAll terms [tight] = true ∧ testAll terms [clipped] = true ∧
    testAll terms [tight,clipped] = false := by decide

#print axioms candidateIff
#print axioms complete
#print axioms runExample
#print axioms offline
#print axioms raise
#print axioms inAdvance
#print axioms opposition
#print axioms differentChoices
end BeforePayment
