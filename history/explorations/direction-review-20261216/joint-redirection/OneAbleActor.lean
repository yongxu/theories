import AllThatMatters

/-! A mask-independent rule for all private decisions and all possible
final losses. Adapt Missing.selection to places whose local data can
carry every objection. The lower bound even fixes the starting values. -/
set_option autoImplicit false
namespace InTime.SharedDecision
open Division.Return.CommonField JointDecision.Attempts Composite
open JointDecision.Raw.Four JointDecision.Field AtTheReceiver
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
    {τ : I → ℕ} {n : ℕ} {m : I}
    {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q h : Past}
    {allowed : (I → Prop) → Prop} {r : Situation I K}

def oneAmongTimely (m : I) (τ : I → ℕ) (n : ℕ) (allowed : (I → Prop) → Prop) :=
  Missing.selection (without allowed (informed m τ n))

theorem necessary (hub : Division.Return.Hub r.rows m)
    (ok : Missing.independent (localView r τ n) allowed (valid d h)) :
    oneAmongTimely m τ n allowed :=
  requiredGroup (blindBefore hub τ n) ok

/-- Degree is fixed at design time. Eligibility and the designated
group, if needed, depend on public timing and possible losses only. -/
theorem sufficient (fr : d.Free) (p q : Past) (degree : ℤ)
    (ok : oneAmongTimely m τ n allowed) :
    ∃ f : Rule I G n, ∀ (r : Situation I K) h, Division.Return.Hub r.rows m →
      regular r.rows m → Division.Return.size (r.rows m) = degree →
      inherited r p q h → ∀ votes l, allowed l →
        Missing.served (valid d h votes) l (fun i => f i (localView r τ n votes i)) := by
  classical
  obtain ⟨group,one⟩ := ok
  refine ⟨fun i view => if group i ∧ informed m τ n i then readHere d p q degree view
    else none,?_⟩
  intro state past hub reg target source votes l loss
  subst degree
  exact groupActs one (fun w _ => informedActs fr hub reg source w) votes l loss

noncomputable section
theorem fromDivision (way : Bool) (u : Shares) :
    let r := family (lastStock way) middle u
    regular r.rows middleHere ∧ Division.Return.size (r.rows middleHere) = 2 := by
  intro r
  have eq : Division.Return.size (r.rows middleHere) = 2 := by
    simp [r,family,middleHere,Division.Demo.m,Division.Return.size,Division.gain,
      Fintype.sum_option,place,WhoActs.splitAt,Division.divide]
  exact ⟨by rw [regular,eq];decide,eq⟩

theorem originalTotal (fr : d.Free) (ne : p ≠ q) (past : h = p ∨ h = q)
    (way : Bool) (w : H → ℤ) {v : Division.Values (Option J)} {u : Shares}
    (first : inherits (lastValues d p q h way w) middle v) (second : inherits v none u) :
    inherited (family (lastStock way) middle u) p q h := by
  have sum := total first second (lastStock way)
  rcases past with rfl|rfl
  · refine .inl ⟨?_,rfl⟩
    rw [sum,firstTotal fr ne];cases way <;> simp
  exact .inr ⟨sum.trans (secondTotal fr ne way w),rfl⟩

def anySurvivors (d : Two G) (p q : Past) (τ : Release)
    (allowed : (Places → Prop) → Prop) (f : Rule Places G n) :=
  ∀ way h, h = p ∨ h = q → ∀ w v u,
    inherits (lastValues d p q h way w) middle v → inherits v none u →
      ∀ votes l, allowed l →
        Missing.served (valid d h votes) l (fun i =>
          f i (localView (family (lastStock way) middle u) τ n votes i))

/-- Same actor rules for both orientations, both hits, all hidden
backgrounds, allocations, objections and final loss patterns. -/
theorem afterAttempts (fr : d.Free) (ne : p ≠ q) (τ : Release) (n : ℕ)
    (allowed : (Places → Prop) → Prop) :
    (∃ f : Rule Places G n, anySurvivors d p q τ allowed f) ↔
    oneAmongTimely middleHere τ n allowed := by
  constructor
  · rintro ⟨f,ok⟩
    have one := ok true p (.inl rfl) 0 _ _ (anyShare _ _ 0) (anyShare _ _ 0)
    exact necessary (d := d) (h := p) (r := family (lastStock true) middle _)
      (shape (goneAtD true) _) ⟨f,one⟩
  intro ok
  obtain ⟨f,all⟩ := sufficient (K := Option (Option H)) fr p q 2 ok
  refine ⟨f,fun way h past w v u x y => ?_⟩
  exact all _ h (shape (goneAtD way) _) (fromDivision way u).1 (fromDivision way u).2
    (originalTotal fr ne past way w x y)

end
end InTime.SharedDecision
