import TheUnaskedQuestion

/-! Give the later party only one summary. It has to select
both choices and, once named, any promised use. A proof by
existence for each separate pair of deliveries would not suffice. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open DihedralGroup Composite Finset JointDecision.Attempts JointDecision.Attempts.Futures

structure Response where
  take : Bool → Plan M
  use : Uses → Plan M

def doesTheWork (own : Bool) (r : Terms) (sendNow : Plan M) (p : Response) :=
  let s := finish (startWith true) 3 sendNow
  let t := finish (startWith false) 3 sendNow
  termsPossible r →
    action s t p.take (timeAsked r) ∧
    (own = true → decidesWhen s t p.take (timeAsked r)) ∧
    ∀ g : Uses, demanded r g →
      g.val ⊆ finish s 2 (p.use g) ∧ g.val ⊆ finish t 2 (p.use g)

def enoughMessages (own : Bool) (sendNow : Terms → Plan M) (V : Type) :=
  ∃ (msg : Terms → V) (react : V → Response),
    ∀ r, doesTheWork own r (sendNow r) (react (msg r))

noncomputable def prepareLocally (r : Terms) : Plan M :=
  localSend (usePositive r) (deadline r)

theorem handles {own : Bool} {r : Terms} {p : Plan M} {work : Response}
    (ok : doesTheWork own r p work) : accepted r ⟨p,work.take⟩ := by
  intro h
  obtain ⟨act,_,use⟩ := ok h
  exact ⟨act,fun i ask g mem => ⟨_,use g ⟨i,ask,mem⟩⟩⟩

theorem stopsHere {r : Terms} {p : Plan M} {work : Response}
    (ok : doesTheWork true r p work) : onTime r ⟨p,work.take⟩ :=
  fun h => ⟨handles ok h,(ok h).2.1 rfl⟩

theorem chooseUses (m : Term) (g : Uses) :
    ∃ p, ∀ r : Terms, ¬r m → demanded r g →
      g.val ⊆ finish (firstStock (offer m)) 2 p ∧ g.val ⊆ finish (secondStock (offer m)) 2 p := by
  by_cases h : ∃ r : Terms, ¬r m ∧ demanded r g
  · obtain ⟨r,miss,i,req,mem⟩ := h
    obtain ⟨p,x,y⟩ := (supplies miss).2 i req g mem
    exact ⟨p,fun _ _ _ => ⟨x,y⟩⟩
  exact ⟨.stop,fun r miss dem => (h ⟨r,miss,dem⟩).elim⟩

theorem fullThree : ∃ sendNow, enoughMessages true sendNow Term := by
  choose usage hu using chooseUses
  obtain ⟨⟨m,ok⟩,_⟩ := attain
  let f := fun r => reads (offer (m r))
  refine ⟨fun r => (offer (f r)).give,f,fun s => ⟨(offer s).take,usage s⟩,?_⟩
  intro r active
  have miss : ¬r (f r) := reveals (ok _ active)
  have h := allStop _ _ miss active
  exact ⟨h.1.1,fun _ => h.2,fun g => hu _ g r miss⟩

theorem atLeastThree {V : Type} [Fintype V] {give : Terms → Plan M}
    (ok : enoughMessages true give V) : 3 ≤ Fintype.card V := by
  obtain ⟨msg,react,h⟩ := ok
  exact needsThree msg give (fun v => (react v).take) (fun r => stopsHere (h r))

theorem atLeastTwo {V : Type} [Fintype V] {give : Terms → Plan M}
    (ok : enoughMessages false give V) : 2 ≤ Fintype.card V := by
  obtain ⟨msg,react,h⟩ := ok
  have inj : Function.Injective (fun i => msg (urgent i)) := by
    intro i j e
    have ne : msg (urgent true) ≠ msg (urgent false) := by
      intro k
      apply mustInform (handles (h _)) (handles (h _))
      dsimp only;rw [k]
    cases i <;> cases j <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

theorem withCut : enoughMessages false prepareLocally Bool := by
  choose use exec using singleBit
  refine ⟨usePositive,fun d => ⟨localTake d false,use d⟩,?_⟩
  intro r active
  exact ⟨(automatic r active).1,(fun h => nomatch h),fun g => exec _ g r active rfl⟩

theorem withoutCut : enoughMessages true prepareLocally (Bool × Bool) := by
  choose use exec using singleBit
  refine ⟨fun r => (usePositive r,deadline r),fun d => ⟨localTake d.1 d.2,use d.1⟩,?_⟩
  intro r active
  refine ⟨(chooseAsNeeded r active).1,fun _ choice => ?_,fun g => exec _ g r active rfl⟩
  dsimp only [prepareLocally,timeAsked,stops]
  cases usePositive r <;> cases deadline r <;> cases choice <;> decide


/-- Every positive request always has two attempts. Clipping all
of these plans needs no further information about the input. -/
def cap : ℕ → Plan M → Plan M
  | 0,_ => .stop
  | _+1,.stop => .stop
  | n+1,.ask x y p q => .ask x y (cap n p) (cap n q)

theorem capSame (n : ℕ) (s : State M) (p : Plan M) :
    path s n (cap n p) = path s n p ∧ stops s n (cap n p) := by
  induction n generalizing s p with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases p with
    | stop => exact ⟨rfl,rfl⟩
    | ask x y a b =>
      have h := ih (step s x y) a
      have k := ih (step s x y) b
      unfold stops at h k ⊢
      by_cases on : enabled s x y <;> simp [cap,path,on,h.2,k.2,h.1,k.1]

end InTime.Arrivals.Remainder
