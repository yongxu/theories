/-!
Can local responses jointly change a decision exactly when a specified
consequence would follow? The available records may overlap. Different
origins may act on different evidence. Schedules, means of execution,
eligibility and the affected parties need not be the same across cases.
-/
set_option autoImplicit false

namespace JointDecision

universe u v w z
variable {I : Type u} {H : Type v} {M : Type w} {T : Type z}

abbrev Team (I : Type u) := I → Prop

def Increasing (gate : Team I → Prop) :=
  ∀ ⦃a b⦄, (∀ i, a i → b i) → gate a → gate b

/-- An action must actually occur in every allowed contingency in a positive
case, and in none in a negative case. H can include the initial situation
and all circumstances up to the decision. T is hidden at decision time. -/
def Exact (see : I → H → M) (gate : H → T → Team I → Prop) (issue : H → Prop)
    (vote : I → M → Prop) :=
  ∀ h t, gate h t (fun i => vote i (see i h)) ↔ issue h

/-- Each endorsement as a whole must be sound. This extra condition is
not appropriate for a message that only asserts a local fact. -/
def Sound (see : I → H → M) (issue : H → Prop) (vote : I → M → Prop) :=
  ∀ i h, vote i (see i h) → issue h

def knows (see : I → H → M) (issue : H → Prop) (i : I) (m : M) :=
  ∀ h, see i h = m → issue h

/-- Recombine endorsements forced by different positive cases. -/
def mix (see : I → H → M) (issue : H → Prop) (teams : H → Team I) (i : I) (m : M) :=
  ∃ h, issue h ∧ teams h i ∧ see i h = m

variable {see : I → H → M} {gate : H → T → Team I → Prop} {issue : H → Prop}

/-- Local policies have been eliminated. Even if each positive case has
a winning team, endorsements from *different* cases can fire in a case
in which intervention is forbidden. -/
theorem compatible (mono : ∀ h t, Increasing (gate h t)) :
    (∃ vote, Exact see gate issue vote) ↔
      ∃ teams : H → Team I,
        (∀ h, issue h → ∀ t, gate h t (teams h)) ∧
        ∀ h, ¬ issue h → ∀ t, ¬ gate h t (fun i => mix see issue teams i (see i h)) := by
  constructor
  · rintro ⟨vote, ok⟩
    refine ⟨fun h i => vote i (see i h), fun h yes t => (ok h t).mpr yes, ?_⟩
    intro h no t can
    apply no
    apply (ok h t).mp
    refine mono h t ?_ can
    rintro i ⟨p, _, v, same⟩
    exact same ▸ v
  · rintro ⟨teams, win, block⟩
    refine ⟨mix see issue teams, fun h t => ⟨?_, ?_⟩⟩
    · exact fun can => Classical.byContradiction fun no => block h no t can
    · intro yes
      exact mono h t (fun _ v => ⟨h, yes, v, rfl⟩) (win h yes t)

/-- No hidden non-emptiness or positive threshold assumption. -/
theorem personal (mono : ∀ h t, Increasing (gate h t)) :
    (∃ vote, Sound see issue vote ∧ Exact see gate issue vote) ↔
      (∀ h, issue h → ∀ t, gate h t (fun i => knows see issue i (see i h))) ∧
      ∀ h, ¬ issue h → ∀ t, ¬ gate h t (fun _ => False) := by
  constructor
  · rintro ⟨vote, sound, ok⟩
    constructor
    · intro h yes t
      refine mono h t ?_ ((ok h t).mpr yes)
      intro i v k same
      exact sound i k (same.symm ▸ v)
    · exact fun h no t bad => no ((ok h t).mp (mono h t (fun _ f => f.elim) bad))
  · rintro ⟨act, quiet⟩
    refine ⟨knows see issue, fun _ h k => k h rfl, fun h t => ⟨?_, fun yes => act h yes t⟩⟩
    intro hit
    exact Classical.byContradiction fun no =>
      quiet h no t (mono h t (fun _ k => no (k h rfl)) hit)

section Demand

variable {E : Type v}

/-- A location sees the presence and absence of exactly its visible demands. -/
def read (V : I → E → Prop) (i : I) (r : E → Prop) (e : E) := V i e ∧ r e

def full (r : E → Prop) := ∀ e, r e

/-- The same group must survive every allowed disruption. For each
individual demand, those in the group blind to its absence must fail
to trigger the decision in *every* disruption. -/
def Covers (V : I → E → Prop) (g : T → Team I → Prop) (C : Team I) :=
  (∀ t, g t C) ∧ ∀ e t, ¬ g t (fun i => C i ∧ ¬ V i e)

variable {V : I → E → Prop} {g : T → Team I → Prop}

theorem blind (i : I) {e : E} (miss : ¬ V i e) :
    read V i (fun _ => True) = read V i (fun d => d ≠ e) := by
  funext d
  exact propext ⟨fun h => ⟨h.1, fun eq => miss (eq ▸ h.1)⟩, fun h => ⟨h.1, trivial⟩⟩

def submit (V : I → E → Prop) (C : Team I) (i : I) (m : E → Prop) :=
  C i ∧ ∀ e, V i e → m e

/-- The hardest comparisons are between the full profile and one
deletion. This also constructs a protocol using only local ANDs. -/
theorem implements (mono : ∀ t, Increasing (g t)) {C : Team I} (c : Covers V g C) :
    Exact (read V) (fun _ => g) full (submit V C) := by
  intro r t
  constructor
  · intro passed e
    apply Classical.byContradiction
    intro missing
    apply c.2 e t
    exact mono t (fun _ h => ⟨h.1, fun seen => missing (h.2 e seen).2⟩) passed
  · intro all
    exact mono t (fun _ h => ⟨h, fun e seen => ⟨seen, all e⟩⟩) (c.1 t)

theorem coverIff (mono : ∀ t, Increasing (g t)) :
    (∃ vote, Exact (read V) (fun _ => g) full vote) ↔ ∃ C, Covers V g C := by
  refine ⟨?_, fun ⟨_, c⟩ => ⟨_, implements mono c⟩⟩
  rintro ⟨vote, ok⟩
  refine ⟨fun i => vote i (read V i (fun _ => True)),
    fun t => (ok _ t).mpr (fun _ => trivial), ?_⟩
  intro e t yes
  have passAll := (ok (fun d => d ≠ e) t).mp
  apply passAll _ e rfl
  refine mono t ?_ yes
  intro i h
  rw [← blind i h.2]
  exact h.1

theorem personalIff (mono : ∀ t, Increasing (g t)) [Nonempty E] :
    (∃ vote, Sound (read V) full vote ∧ Exact (read V) (fun _ => g) full vote) ↔
      (∀ t, g t (fun i => ∀ e, V i e)) ∧ ∀ t, ¬ g t (fun _ => False) := by
  rw [personal (fun _ => mono)]
  constructor
  · rintro ⟨yes, no⟩
    obtain ⟨e⟩ := ‹Nonempty E›
    refine ⟨fun t => mono t ?_ (yes _ (fun _ => trivial) t),
      no (fun _ => False) (fun f => f e)⟩
    intro i know d
    exact Classical.byContradiction fun miss =>
      know (fun x => x ≠ d) (blind i miss).symm d rfl
  · rintro ⟨win, quiet⟩
    refine ⟨?_, fun _ _ => quiet⟩
    intro r all t
    refine mono t ?_ (win t)
    intro i sees s same e
    have h : read V i r e := ⟨sees e, all e⟩
    rw [← same] at h
    exact h.2

end Demand
end JointDecision
