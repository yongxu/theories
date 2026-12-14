import JointDecision

/-!
An objection need not settle a decision. It may open access to a new
measurement, but waiting may also destroy an opportunity. Which disputes
can be resolved when an apparently excessive pause can be harmless?
The second decision is made from O alone. O must include any surviving
local memory to be used. A total rule must answer even unused reports.
-/
set_option autoImplicit false
namespace JointDecision.Inquiry

universe u v w z l a
variable {I : Type u} {H : Type v} {M : Type w} {T : Type z}
  {O : Type l} {A : Type a}

def required (base : H → T → Prop) (h : H) := ∃ t, ¬ base h t

def canWait (see : I → H → M) (gate : H → T → Team I → Prop)
    (base : H → T → Prop) (tell : H → T → O → Prop)
    (works : H → T → O → A → Prop) :=
  ∃ vote : I → M → Prop, ∃ decide : O → A, ∀ h t,
    let stop := gate h t (fun i => vote i (see i h))
    (¬ stop → base h t) ∧
    (stop → (∃ o, tell h t o) ∧ ∀ o, tell h t o → works h t o (decide o))

def called (see : I → H → M) (gate : H → T → Team I → Prop)
    (base : H → T → Prop) (teams : H → Team I) (h : H) (t : T) :=
  gate h t (fun i => mix see (required base) teams i (see i h))

/-- The obligatory stops may also force other stops. At each later
observation there must be one action serving *all* the cases it still
could be. Cases with no stop must still pass the default test. -/
theorem resolve {see : I → H → M} {gate : H → T → Team I → Prop}
    {base : H → T → Prop} {tell : H → T → O → Prop}
    {works : H → T → O → A → Prop} (mono : ∀ h t, Increasing (gate h t)) :
    canWait see gate base tell works ↔
    ∃ teams : H → Team I,
      (∀ h t, ¬ base h t → gate h t (teams h)) ∧
      (∀ h t, called see gate base teams h t → ∃ o, tell h t o) ∧
      (∀ o, ∃ a, ∀ h t, called see gate base teams h t → tell h t o → works h t o a) := by
  constructor
  · rintro ⟨vote,decide,ok⟩
    let teams := fun h i => vote i (see i h)
    have keep (h : H) (t : T) (stop : called see gate base teams h t) :
        gate h t (teams h) := by
      apply mono h t _ stop
      rintro i ⟨p,_,yes,eq⟩
      change vote i (see i h)
      rw [← eq]
      exact yes
    exact ⟨teams, fun h t bad => Classical.byContradiction fun no => bad ((ok h t).1 no),
      fun h t stop => ((ok h t).2 (keep h t stop)).1,
      fun o => ⟨decide o, fun h t stop => ((ok h t).2 (keep h t stop)).2 o⟩⟩
  · rintro ⟨teams,mandatory,live,common⟩
    refine ⟨mix see (required base) teams, fun o => (common o).choose, fun h t => ⟨?_,?_⟩⟩
    · intro no
      exact Classical.byContradiction fun bad => no
        (mono h t (fun _ yes => ⟨h,⟨t,bad⟩,yes,rfl⟩) (mandatory h t bad))
    · exact fun stop => ⟨live h t stop,fun o => (common o).choose_spec h t stop⟩

/-- In this specialization every pause in a negative case fails.
The earlier exact condition is recovered. -/
theorem rigid (see : I → H → M) (gate : H → T → Team I → Prop) (issue : H → Prop) :
    canWait see gate (fun h _ => ¬ issue h) (fun _ _ (_ : Unit) => True)
      (fun h _ _ (_ : Unit) => issue h) ↔ ∃ vote, Exact see gate issue vote := by
  constructor
  · rintro ⟨vote,_,ok⟩
    exact ⟨vote,fun h t => ⟨fun stop => ((ok h t).2 stop).2 () trivial,
      fun yes => Classical.byContradiction fun no => (ok h t).1 no yes⟩⟩
  · rintro ⟨vote,ok⟩
    exact ⟨vote,fun _ => (),fun h t => ⟨fun no yes => no ((ok h t).mpr yes),
      fun stop => ⟨⟨(),trivial⟩,fun _ _ => (ok h t).mp stop⟩⟩⟩

end JointDecision.Inquiry
