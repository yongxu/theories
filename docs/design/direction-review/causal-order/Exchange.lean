import OrderBasis

set_option autoImplicit false

namespace Intrinsic

universe u

namespace System

/-- Symmetry of having a common reachable upper bound. -/
theorem Bounded.symm {S : Type u} {D : System S} {x y : S}
    (hb : D.Bounded x y) : D.Bounded y x :=
  let ⟨z, hxz, hyz⟩ := hb
  ⟨z, hyz, hxz⟩

/-- Incompatibility persists along any further reachability extension (without assuming `Laws`). -/
theorem not_bounded_of_reach {S : Type u} {D : System S} {y z z' : S}
    (hnb : ¬ D.Bounded y z) (hzz' : D.Reach z z') : ¬ D.Bounded y z' :=
  fun ⟨w, hyw, hz'w⟩ => hnb ⟨w, hyw, hzz'.trans hz'w⟩

/-- Weak local confluence: every one-step fork admits some common reachable upper bound.
In general, `ForkBounded` alone does not suffice for confluence without termination; under
`D.Laws`, `Laws.square_iff` upgrades it to `Diamond`. -/
def ForkBounded {S : Type u} (D : System S) : Prop :=
  ∀ ⦃x y z⦄, D.step x y → D.step x z → D.Bounded y z

/-- Strong diamond property: distinct one-step transitions from the same state close in one step. -/
def Diamond {S : Type u} (D : System S) : Prop :=
  ∀ ⦃x y z⦄, D.step x y → D.step x z → y ≠ z → ∃ u, D.step y u ∧ D.step z u

/-- Global directedness trivially implies weak local confluence. -/
theorem Directed.forkBounded {S : Type u} {D : System S} (hdir : D.Directed) :
    D.ForkBounded :=
  fun {_ y z} _ _ => hdir y z

/-- Strip lemma for `Diamond`: a one-step transition commutes past any finite reachable path into
at most one step, without assuming `Laws` or termination. -/
theorem Diamond.strip {S : Type u} {D : System S} (hd : D.Diamond)
    {x y z : S} (hxy : D.step x y) (hxz : D.Reach x z) :
    ∃ u, D.Reach y u ∧ (z = u ∨ D.step z u) := by
  induction hxz with
  | refl =>
    exact ⟨y, Reach.refl y, Or.inr hxy⟩
  | @tail a b _ hab ih =>
    rcases ih with ⟨v, hyv, rfl | hav⟩
    · exact ⟨b, Reach.tail hyv hab, Or.inl rfl⟩
    · by_cases hvb : v = b
      · subst hvb
        exact ⟨v, hyv, Or.inl rfl⟩
      · rcases hd hav hab hvb with ⟨u, hvu, hbu⟩
        exact ⟨u, Reach.tail hyv hvu, Or.inr hbu⟩

/-- Strong diamond yields confluence for arbitrary co-initial finite paths without termination. -/
theorem Diamond.confluent {S : Type u} {D : System S} (hd : D.Diamond)
    {x y z : S} (hxy : D.Reach x y) (hxz : D.Reach x z) :
    D.Bounded y z := by
  induction hxy generalizing z with
  | refl =>
    exact ⟨z, hxz, Reach.refl z⟩
  | tail _ hab ih =>
    rcases ih hxz with ⟨v, hav, hzv⟩
    rcases hd.strip hab hav with ⟨u, hbu, rfl | hvu⟩
    · exact ⟨v, hbu, hzv⟩
    · exact ⟨u, hbu, Reach.tail hzv hvu⟩

namespace Laws

/-- Joins are unique by antisymmetry. -/
theorem join_unique {S : Type u} {D : System S} (h : D.Laws)
    {x y u v : S} (hu : D.Join x y u) (hv : D.Join x y v) : u = v :=
  h.antisymm (hu.2.2 v hv.1 hv.2.1) (hv.2.2 u hu.1 hu.2.1)

/-- Transporting an unabsorbed step `x → y` past `x ≤ z` along a given join `u = y ∨ z`
yields a one-step transition `z → u`. -/
theorem transport_step {S : Type u} {D : System S} (h : D.Laws)
    {x y z u : S} (hxy : D.step x y) (hxz : D.Reach x z) (hnyz : ¬ D.Reach y z)
    (hju : D.Join y z u) : D.step z u := by
  apply Cover.step
  refine ⟨hju.2.1, fun hEq => hnyz (hEq.symm ▸ hju.1), fun v hzv hvu => ?_⟩
  rcases h.refine hju hvu with ⟨a, b, hay, hbz, habv⟩
  by_cases hax : D.Reach a x
  · exact Or.inl (h.antisymm (habv.2.2 z (hax.trans hxz) hbz) hzv)
  · have hyv : D.Reach y v := (h.join_of_step hax hay hxy).2.2 v habv.1 (hxz.trans hzv)
    exact Or.inr (h.antisymm hvu (hju.2.2 v hyv hzv))

/-- For `x → y`, `x ≤ z`, and `y ≰ z`, `y` and `z` have a common upper bound iff `z` admits
a one-step transition to their (unique) join `u = y ∨ z`. -/
theorem transport_iff {S : Type u} {D : System S} (h : D.Laws)
    {x y z : S} (hxy : D.step x y) (hxz : D.Reach x z) (hnyz : ¬ D.Reach y z) :
    D.Bounded y z ↔ ∃ u, D.Join y z u ∧ D.step z u := by
  constructor
  · intro hb
    rcases h.joins hb with ⟨u, hju⟩
    exact ⟨u, hju, h.transport_step hxy hxz hnyz hju⟩
  · rintro ⟨u, hju, _⟩
    exact ⟨u, hju.1, hju.2.1⟩

/-- Distinct one-step successors of the same state are incomparable under `D.Reach`. -/
theorem fork_not_reach {S : Type u} {D : System S} (h : D.Laws)
    {x y z : S} (hxy : D.step x y) (hxz : D.step x z) (hne : y ≠ z) :
    ¬ D.Reach y z := by
  intro hyz
  rcases (h.atomic hxz).2.2 y (Reach.ofStep hxy) hyz with rfl | hEq
  · exact (h.atomic hxy).2.1 rfl
  · exact hne hEq

/-- Every one-step closing corner of a distinct one-step fork is the join `y ∨ z`. -/
theorem square_join {S : Type u} {D : System S} (h : D.Laws)
    {x y z u : S} (hxy : D.step x y) (hxz : D.step x z) (hne : y ≠ z)
    (hyu : D.step y u) (hzu : D.step z u) : D.Join y z u :=
  h.join_of_step (h.fork_not_reach hxy hxz hne) (Reach.ofStep hyu) hzu

/-- A distinct one-step fork has at most one one-step closing corner. -/
theorem square_unique {S : Type u} {D : System S} (h : D.Laws)
    {x y z u v : S} (hxy : D.step x y) (hxz : D.step x z) (hne : y ≠ z)
    (hyu : D.step y u) (hzu : D.step z u)
    (hyv : D.step y v) (hzv : D.step z v) : u = v :=
  h.join_unique (h.square_join hxy hxz hne hyu hzu) (h.square_join hxy hxz hne hyv hzv)

/-- Distinct one-step transitions from the same state have some common reachable successor
(at arbitrary distance) iff they close in a one-step square (whose corner is `y ∨ z`). -/
theorem square_iff {S : Type u} {D : System S} (h : D.Laws)
    {x y z : S} (hxy : D.step x y) (hxz : D.step x z) (hne : y ≠ z) :
    D.Bounded y z ↔ ∃ u, D.step y u ∧ D.step z u := by
  constructor
  · intro hb
    rcases h.joins hb with ⟨u, hju⟩
    have hzu : D.step z u :=
      h.transport_step hxy (Reach.ofStep hxz) (h.fork_not_reach hxy hxz hne) hju
    have hyu : D.step y u :=
      h.transport_step hxz (Reach.ofStep hxy) (h.fork_not_reach hxz hxy hne.symm) hju.symm
    exact ⟨u, hyu, hzu⟩
  · rintro ⟨u, hyu, hzu⟩
    exact ⟨u, Reach.ofStep hyu, Reach.ofStep hzu⟩

/-- Under `D.Laws`, weak local confluence (`ForkBounded`) upgrades to strong `Diamond`. -/
theorem diamond_of_forkBounded {S : Type u} {D : System S} (h : D.Laws)
    (hfb : D.ForkBounded) : D.Diamond :=
  fun {_ _ _} hxy hxz hne => (h.square_iff hxy hxz hne).mp (hfb hxy hxz)

/-- Under `D.Laws`, strong `Diamond` implies global directedness via confluence from `D.root`. -/
theorem directed_of_diamond {S : Type u} {D : System S} (h : D.Laws)
    (hd : D.Diamond) : D.Directed :=
  fun x y => hd.confluent (h.rooted x) (h.rooted y)

/-- Under `D.Laws` (without assuming `Directed` or termination), global directedness is
equivalent to weak local confluence `ForkBounded`. -/
theorem directed_iff_forkBounded {S : Type u} {D : System S} (h : D.Laws) :
    D.Directed ↔ D.ForkBounded :=
  ⟨Directed.forkBounded, fun hfb => h.directed_of_diamond (h.diamond_of_forkBounded hfb)⟩

/-- Under `D.Laws` (without assuming `Directed` or termination), global directedness is
equivalent to the strong one-step diamond property `Diamond`. -/
theorem directed_iff_diamond {S : Type u} {D : System S} (h : D.Laws) :
    D.Directed ↔ D.Diamond :=
  ⟨fun hdir => h.diamond_of_forkBounded hdir.forkBounded, h.directed_of_diamond⟩

end Laws

end System

end Intrinsic
