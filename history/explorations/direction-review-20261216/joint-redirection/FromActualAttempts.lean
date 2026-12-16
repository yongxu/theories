import TwoDivisionsHere

/-! Uniform over which attempt succeeded, the hidden background,
both allocations, and every pattern of private objections. -/
set_option autoImplicit false
namespace InTime.SharedDecision
open JointDecision.Attempts JointDecision.Raw.Four JointDecision.Field
open Composite AtTheReceiver Division.Return.Inward
noncomputable section

abbrev Places := Division.Demo.I
abbrev middleHere := Division.Demo.m
abbrev Shares := Division.Values (Option (Option J))
abbrev Schedule := ℕ → Places × Places
abbrev Release := Places → ℕ

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q h : Past}
    {s : Schedule} {τ : Release} {n : ℕ} {way : Bool}

def handlesAll (d : Two G) (p q : Past) (way : Bool) (s : Schedule) (τ : Release)
    (f : Rule Places G n) :=
  ∀ h, h = p ∨ h = q → ∀ w v u, inherits (lastValues d p q h way w) middle v →
    inherits v none u →
    respects d h (decides f (family (lastStock way) middle u) s τ)

def anonymous (f : Rule Places G n) := ∀ i j, f i = f j

theorem needed {f : Rule Places G n} (ok : handlesAll d p q way s τ f) :
    timely s middleHere τ n :=
  required (shape (goneAtD way) _)
    (ok p (.inl rfl) 0 _ _ (anyShare _ middle 0) (anyShare _ none 0))

theorem works (fr : d.Free) (ne : p ≠ q) (ok : timely s middleHere τ n) :
    handlesAll d p q true s τ (act Places d p q n) := by
  intro h past w v u left right
  apply enough fr (shape (goneAtD true) _) _ ok
  have sum := total left right (lastStock true)
  rcases past with rfl|rfl
  · exact .inl ⟨sum.trans (firstTotal fr ne true w),rfl⟩
  · exact .inr ⟨sum.trans (secondTotal fr ne true w),rfl⟩

theorem forwardIff (fr : d.Free) (ne : p ≠ q) :
    (∃ f : Rule Places G n, handlesAll d p q true s τ f) ↔ timely s middleHere τ n :=
  ⟨fun ⟨_,ok⟩ => needed ok,fun ok => ⟨_,works fr ne ok⟩⟩

/-- The second orientation has a zero total in the first case.
Giving both children zero of zero is a legal allocation. -/
theorem noDistinction (fr : d.Free) (ne : p ≠ q) :
    ∃ v u, inherits (lastValues d p q p false 0) middle v ∧ inherits v none u ∧
      ∀ i, (family (lastStock false) middle u).data i = 0 := by
  refine ⟨_,_,anyShare _ _ 0,anyShare _ _ 0,?_⟩
  have eq : lastValues d p q p false 0 middle = 0 := firstTotal fr ne false 0
  rintro (_|(_|⟨⟨⟩⟩)) <;> simp [family,place,portion,eq]

theorem allZero {I K : Type} [Fintype K] [DecidableEq I] {r : Situation I K}
    (zero : ∀ i, r.data i = 0) (s : ℕ → I × I) (τ : I → ℕ) (n : ℕ) :
    Division.Return.Inward.run r s τ (notes (noneRaised I)) n = r := by
  have empty (k : ℕ) : addHere r τ (notes (noneRaised I)) k = r := by
    simp [addHere,notes,noneRaised,WhoActs.request]
  induction n with
  | zero => exact empty 0
  | succ n ih =>
    rw [Division.Return.Inward.run,ih,quietOffer]
    · exact empty _
    · intro on
      exact ((Division.Return.Amount.test ..).mp on).1 (zero _)

theorem reverseFails (fr : d.Free) (ne : p ≠ q) {f : Rule Places G n}
    (same : anonymous f) : ¬handlesAll d p q false s τ f := by
  intro ok
  obtain ⟨v,u,x,y,zero⟩ := noDistinction fr ne
  have byNow := (needed ok).all
  let r := family (lastStock false) middle u
  have reading (i : Places) : view r s τ n (noneRaised Places) i =
      (some false,fun _ => 0) := by
    apply Prod.ext
    · simp [view,noneRaised,byNow]
    funext a
    exact (congrArg (fun t => t.data i) (allZero zero s τ a.val)).trans (zero i)
  obtain ⟨i,t,taken,_,rest⟩ := (ok p (.inl rfl) 0 v u x y).1
  obtain ⟨j,ji⟩ : ∃ j : Places, j ≠ i := by
    by_cases eq : Division.Demo.a = i
    · exact ⟨Division.Demo.b,by rw [← eq];decide⟩
    exact ⟨_,eq⟩
  have no := rest j ji
  change f i (view r s τ n (noneRaised Places) i) = some t at taken
  change f j (view r s τ n (noneRaised Places) j) = none at no
  rw [reading i] at taken
  rw [reading j,same j i,taken] at no
  contradiction

theorem uniformIff (fr : d.Free) (ne : p ≠ q) :
    (∃ f : Rule Places G n, anonymous f ∧ handlesAll d p q way s τ f) ↔
      way = true ∧ timely s middleHere τ n := by
  constructor
  · rintro ⟨f,a,ok⟩
    exact ⟨Bool.eq_true_of_not_eq_false (by rintro rfl;exact reverseFails fr ne a ok),needed ok⟩
  · rintro ⟨rfl,ok⟩
    exact ⟨_,fun _ _ => rfl,works fr ne ok⟩

end
end InTime.SharedDecision
