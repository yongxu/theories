import Reachable

set_option autoImplicit false

namespace Intrinsic.System

universe u

/-- Raw history-recording system pairing each state with the reversed list of prior states.
`List` is introduced here solely as an explicit contrast recording full pasts, not as a
premise for general state-space presentations. -/
def raw {S : Type u} (D : System S) : System (S × List S) where
  root := (D.root, [])
  step a b := D.step a.1 b.1 ∧ b.2 = a.1 :: a.2

/-- Reachable history states of `D` (excluding unreachable records). -/
abbrev History {S : Type u} (D : System S) : Type u :=
  (raw D).Active

/-- Reachable history tree of `D`, obtained by splitting states by their full past. -/
def history {S : Type u} (D : System S) : System D.History :=
  (raw D).active

/-- Projection of a reachable history to its current endpoint state in `D`. -/
def endpoint {S : Type u} {D : System S} (h : D.History) : S :=
  h.val.1

/-- Every one-step transition in `D.history` projects to a one-step transition in `D`. -/
theorem history_step_proj {S : Type u} {D : System S} {h k : D.History}
    (hs : D.history.step h k) : D.step (endpoint h) (endpoint k) :=
  hs.1

/-- Every actual one-step transition from `endpoint h` lifts uniquely along `h`. -/
theorem history_step_lift_unique {S : Type u} {D : System S} (h : D.History) {t : S}
    (ht : D.step (endpoint h) t) :
    ∃ k : D.History, D.history.step h k ∧ endpoint k = t ∧
      ∀ k' : D.History, D.history.step h k' → endpoint k' = t → k' = k := by
  refine ⟨⟨(t, endpoint h :: h.val.2), Reach.tail h.property ⟨ht, rfl⟩⟩, ⟨ht, rfl⟩, rfl, ?_⟩
  intro k' hk' hend
  exact Subtype.ext (Prod.ext hend hk'.2)

/-- Reachability in `D` from `endpoint h` coincides with reachability in `D.history` from `h`,
without termination, boundedness, or structural assumptions on `D`. -/
theorem history_reach_iff {S : Type u} (D : System S) (h : D.History) (t : S) :
    D.Reach (endpoint h) t ↔ ∃ k : D.History, D.history.Reach h k ∧ endpoint k = t := by
  constructor
  · intro hreach
    induction hreach with
    | refl => exact ⟨h, Reach.refl h, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨k, hhk, rfl⟩
      rcases history_step_lift_unique k hstep with ⟨k', hkk', hend, _⟩
      exact ⟨k', Reach.tail hhk hkk', hend⟩
  · rintro ⟨k, hhk, rfl⟩
    induction hhk with
    | refl => exact Reach.refl (endpoint h)
    | tail _ hstep ih => exact Reach.tail ih (history_step_proj hstep)

/-- Every state in `D.history` has at most one direct predecessor. -/
theorem history_step_pred_unique {S : Type u} {D : System S} {h₁ h₂ k : D.History}
    (h1 : D.history.step h₁ k) (h2 : D.history.step h₂ k) : h₁ = h₂ := by
  have ⟨hhead, htail⟩ := List.cons.inj (h1.2.symm.trans h2.2)
  exact Subtype.ext (Prod.ext hhead htail)

/-- Any rooted system with a step-incremented `Nat` rank and unique direct predecessors
satisfies the intrinsic order laws. The rank serves only to verify tree-like subdivisions
such as `D.history`, and is not added to `Laws` or to `D`. -/
theorem laws_of_rank_unique_pred {α : Type u} (T : System α)
    (hroot : ∀ x, T.Reach T.root x)
    (rank : α → Nat)
    (hrank : ∀ {x y}, T.step x y → rank y = rank x + 1)
    (hpred : ∀ {x₁ x₂ y}, T.step x₁ y → T.step x₂ y → x₁ = x₂) :
    T.Laws := by
  have hle : ∀ {x y}, T.Reach x y → rank x ≤ rank y := by
    intro x y hxy
    induction hxy with
    | refl => exact Nat.le_refl _
    | tail _ hstep ih =>
      have := hrank hstep
      omega
  have hantisymm : ∀ {x y}, T.Reach x y → T.Reach y x → x = y := by
    intro x y hxy hyx
    cases hxy with
    | refl => rfl
    | tail hxz hzy =>
      have h1 := hle hxz
      have h2 := hrank hzy
      have h3 := hle hyx
      omega
  have hcomp : ∀ z, ∀ {x y}, T.Reach x z → T.Reach y z → T.Reach x y ∨ T.Reach y x := by
    intro z
    induction hroot z with
    | refl =>
      intro x y hxz _
      exact Or.inl (hantisymm hxz (hroot x) ▸ hroot y)
    | tail _ huz ih =>
      intro x y hxz hyz
      cases hxz with
      | refl => exact Or.inr hyz
      | tail hxa haz =>
        cases hpred haz huz
        cases hyz with
        | refl => exact Or.inl (Reach.tail hxa huz)
        | tail hyb hbz =>
          cases hpred hbz huz
          exact ih hxa hyb
  refine
    { rooted := hroot
      antisymm := hantisymm
      joins := ?_
      refine := ?_
      atomic := ?_ }
  · intro x y ⟨z, hxz, hyz⟩
    rcases hcomp z hxz hyz with hxy | hyx
    · exact ⟨y, hxy, Reach.refl y, fun _ _ hyu => hyu⟩
    · exact ⟨x, Reach.refl x, hyx, fun _ hxu _ => hxu⟩
  · intro x y z w hj hwz
    rcases hcomp z hj.1 hj.2.1 with hxy | hyx
    · exact ⟨T.root, w, hroot x, hwz.trans (hj.2.2 y hxy (Reach.refl y)),
        hroot w, Reach.refl w, fun _ _ hwu => hwu⟩
    · exact ⟨w, T.root, hwz.trans (hj.2.2 x (Reach.refl x) hyx), hroot y,
        Reach.refl w, hroot w, fun _ hwu _ => hwu⟩
  · intro x y hxy
    refine ⟨Reach.ofStep hxy, ?_, ?_⟩
    · intro hEq
      have := hrank hxy
      rw [hEq] at this
      omega
    · intro z hxz hzy
      cases hxz with
      | refl => exact Or.inl rfl
      | tail hxa haz =>
        cases hzy with
        | refl => exact Or.inr rfl
        | tail hzb hby =>
          have h1 := hle hxa
          have h2 := hrank haz
          have h3 := hle hzb
          have h4 := hrank hby
          have h5 := hrank hxy
          omega

/-- Every transition system `D` yields a history tree satisfying the intrinsic order laws,
without assuming acyclicity, boundedness, or any law on `D`. -/
theorem history_laws {S : Type u} (D : System S) : D.history.Laws :=
  laws_of_rank_unique_pred D.history (active_rooted (raw D))
    (fun h => h.val.2.length)
    (fun h => by dsimp only; rw [h.2, List.length_cons])
    (fun h1 h2 => history_step_pred_unique h1 h2)

/-- Every transition system `D` admits a finite-configuration presentation after splitting states
by full past into `D.history` (not necessarily full). -/
theorem history_presentation_exists {S : Type u} (D : System S) :
    ∃ E : Type u, Nonempty (Presentation D.history E) :=
  (laws_iff_presentation D.history).mp D.history_laws

/-- For the full-past history tree `D.history`, a full (conflict-free) presentation exists iff
`D` is deterministic on its reachable states. This equivalence is specific to this full-history
subdivision and makes no claim about other subdivisions. -/
theorem history_full_iff {S : Type u} (D : System S) :
    (∃ (E : Type u) (P : Presentation D.history E), P.Full) ↔
      (∀ ⦃x y z⦄, D.Reach D.root x → D.step x y → D.step x z → y = z) := by
  rw [← laws_diamond_iff_full D.history]
  constructor
  · rintro ⟨_, hdiam⟩ x y z hrx hxy hxz
    rcases (D.history_reach_iff D.history.root x).mp hrx with ⟨h, _, rfl⟩
    rcases history_step_lift_unique h hxy with ⟨ky, hky, rfl, _⟩
    rcases history_step_lift_unique h hxz with ⟨kz, hkz, rfl, _⟩
    by_cases hEq : ky = kz
    · exact congrArg endpoint hEq
    · rcases hdiam hky hkz hEq with ⟨u, hkyu, hkzu⟩
      exact absurd (history_step_pred_unique hkyu hkzu) hEq
  · intro hdet
    refine ⟨D.history_laws, fun {h k₁ k₂} h1 h2 hne => ?_⟩
    have hrh : D.Reach D.root (endpoint h) :=
      (D.history_reach_iff D.history.root (endpoint h)).mpr ⟨h, active_rooted (raw D) h, rfl⟩
    have hend : endpoint k₁ = endpoint k₂ :=
      hdet hrh (history_step_proj h1) (history_step_proj h2)
    rcases history_step_lift_unique h (history_step_proj h1) with ⟨k, _, _, huniq⟩
    exact absurd ((huniq k₁ h1 rfl).trans (huniq k₂ h2 hend.symm).symm) hne

end Intrinsic.System
