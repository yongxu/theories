import OneAbleActor

/-! A fixed policy before releases and final losses. They may be
correlated, but neither the realized timetable nor the loss pattern
is included in the local observations. -/
set_option autoImplicit false
namespace InTime.SharedDecision
open Division.Return.CommonField JointDecision.Attempts Composite
open JointDecision.Raw.Four AtTheReceiver WhoActs

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}
    {n : ℕ} {τ : Release} {allowed : (Places → Prop) → Prop}

theorem zeroPast {I K : Type} [Fintype I] [Fintype K] {r : Situation I K}
    (zero : ∀ i, r.data i = 0) (τ : I → ℕ) {n : ℕ} (i : I) (on : τ i ≤ n) :
    localView r τ n (noneRaised I) i = (some false,fun _ => 0) := by
  apply Prod.ext
  · simp [localView,noneRaised,on]
  funext k
  have quiet (t : ℕ) (j : I) :
      Division.Return.CommonField.run r.rows r.data τ (notes (noneRaised I)) t j = 0 := by
    induction t generalizing j with
    | zero => simp [Division.Return.CommonField.run,entry,notes,noneRaised,request,zero]
    | succ t ih =>
      simp [Division.Return.CommonField.run,Division.Return.CommonField.sampled,ih,
        entry,notes,noneRaised,request]
  exact quiet k.val _

def covers (group : Places → Prop) (τ : Release) (n : ℕ) (l : Places → Prop) :=
  ∃ i, ¬l i ∧ group i ∧ informed middleHere τ n i ∧ ∀ j, ¬l j → j ≠ i → ¬group j

def fixedGroup (possible : Release → (Places → Prop) → Prop) (n : ℕ) :=
  ∃ group : Places → Prop, ∀ τ l, possible τ l → covers group τ n l

theorem volunteers (fr : d.Free) (ne : p ≠ q) {f : Rule Places G n}
    (ok : anySurvivors d p q τ allowed f) (l : Places → Prop) (loss : allowed l) :
    covers (fun i => f i (some false,fun _ => 0) ≠ none) τ n l := by
  obtain ⟨v,u,x,y,z⟩ := noDistinction fr ne
  let r := family (lastStock false) middle u
  have works := ok false p (.inl rfl) 0 v u x y
  obtain ⟨i,a,alive,go,can,off⟩ := unopposed (works (noneRaised Places) l loss)
  have knows : informed middleHere τ n i := by
    by_contra late
    obtain ⟨w,stop,e⟩ := blindBefore (r := r) (shape (goneAtD false) u) τ n i late
    exact mustChange stop (works w l loss) alive can ((congrArg (f i) e).trans go)
  have allQuiet (j : Places) :
      localView r τ n (noneRaised Places) j = (some false,fun _ => 0) := by
    have bound := knows j
    exact zeroPast z τ j (by omega)
  refine ⟨i,alive,?_,knows,fun j live ji picked => ?_⟩
  · change f i (some false,fun _ => 0) ≠ none
    rw [← allQuiet i]
    exact fun no => by cases go.symm.trans no
  apply picked
  rw [← allQuiet j]
  exact off j live ji

theorem volunteersAct (fr : d.Free) (ne : p ≠ q) {group : Places → Prop} [DecidablePred group]
    (one : ∀ l, allowed l → covers group τ n l) :
    anySurvivors (n := n) d p q τ allowed (fun i view => if group i then readHere d p q 2 view else none) := by
  intro way h past w v u x y votes l loss
  let r := family (lastStock way) middle u
  obtain ⟨i,live,yes,knows,rest⟩ := one l loss
  have good := informedActs fr (shape (goneAtD way) _) (fromDivision way u).1
    (originalTotal fr ne past way w x y) votes knows
  rw [(fromDivision way u).2] at good
  cases e : readHere d p q 2 (localView r τ n votes i) with
  | none =>
    refine .inl ⟨(congrArg (valid d h votes) e).mp good,fun j present => ?_⟩
    by_cases ji : j = i
    · subst j
      simp only [if_pos yes];exact e
    simp only [if_neg (rest j present ji)]
  | some a =>
    refine .inr ⟨i,a,live,?_,(congrArg (valid d h votes) e).mp good,fun j present ji => ?_⟩
    · simp only [if_pos yes];exact e
    simp only [if_neg (rest j present ji)]

/-- An attainable, entirely quiet past forces one set of volunteers
on every timetable where a decision must be made. -/
theorem beforeRelease (fr : d.Free) (ne : p ≠ q) (n : ℕ)
    (possible : Release → (Places → Prop) → Prop) :
    (∃ f : Rule Places G n, ∀ τ, anySurvivors d p q τ (possible τ) f) ↔
      fixedGroup possible n := by
  classical
  constructor
  · rintro ⟨f,ok⟩
    exact ⟨_,fun τ => volunteers fr ne (ok τ)⟩
  rintro ⟨group,one⟩
  exact ⟨_,fun τ => volunteersAct fr ne (group := group) (one τ)⟩

end InTime.SharedDecision
