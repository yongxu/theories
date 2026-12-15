import PledgeGoals
import MenuCriterion

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I : Type u} {D : System S} {A : Type} {H : Presentation D I} {C : A → I → Prop}

/-- Counter update incrementing on every routed message (including replays). -/
def raiseCount (_ : PUnit.{u+1}) (n : ULift.{u} Nat) : ULift.{u} Nat := ⟨n.down + 1⟩

/-- Routed updates under `raiseCount` never decrease the counter. -/
private theorem push_le (d : Node I A) (v : ULift.{u} Nat) :
    v.down ≤ (pushAt same raiseCount d v).down := by
  cases d with
  | past _ =>
    simp only [pushAt, same, raiseCount]
    exact Nat.le_succ v.down
  | claim _ =>
    simp only [pushAt, same]
    exact Nat.le_refl v.down
  | deliver _ =>
    simp only [pushAt, same]
    exact Nat.le_refl v.down

/-- Inductive helper for `paths_fit` over `driven` reachability. -/
private theorem paths_fit_aux (cap : Nat → A) :
    ∀ {z : Cut H C × ULift.{u} Nat},
      (driven (model H C) (fixedMenus choose) same raiseCount ⟨0⟩ (fun w => cap w.down)).Reach
        ((world H C).root, ⟨0⟩) z →
      Pending z.1 →
      ∃ x, z.1 = waiting H C x ∧ ∃ p : D.Path D.root x, p.length ≤ z.2.down := by
  intro z hr
  induction hr with
  | refl =>
    intro _
    exact ⟨D.root, root_waiting H C, .nil D.root, Nat.le_refl 0⟩
  | tail _ hstep ih =>
    intro hz'
    rcases hstep with ⟨d, hadd, _, hpush⟩ | ⟨d, _, hx, hpush⟩
    · cases d with
      | past i =>
        rcases ih (fun a ha => hz' a ((hadd.seen (.claim a)).mpr (Or.inl ha))) with
          ⟨x, hwx, p, hp⟩
        rw [hwx] at hadd
        rcases past_wait hadd with ⟨y, hxy, hwy⟩
        refine ⟨y, hwy, p.append (.cons hxy.1 (.nil y)), ?_⟩
        rw [hpush]
        simp only [pushAt, same, raiseCount]
        rw [Path.length_append]
        exact Nat.add_le_add_right hp 1
      | claim a =>
        exact False.elim (hz' a hadd.2.2)
      | deliver a =>
        exact False.elim (hz' a ((hadd.seen (.claim a)).mpr (Or.inl (deliver_requires hadd))))
    · rw [hx] at hz'
      rcases ih hz' with ⟨x, hwx, p, hp⟩
      refine ⟨x, hx.trans hwx, p, ?_⟩
      rw [hpush]
      exact Nat.le_trans hp (push_le d _)

/-- While a reachable cut is still `Pending`, its underlying physical state is reached from
`D.root` by a path of length at most the current message counter. -/
theorem paths_fit (cap : Nat → A)
    {z : Cut H C} {v : ULift.{u} Nat}
    (reach : Running (model H C) choose same raiseCount ⟨0⟩ (fun w => cap w.down) z v)
    (hz : Pending z) : ∃ x, z = waiting H C x ∧ ∃ p : D.Path D.root x, p.length ≤ v.down :=
  paths_fit_aux cap reach hz

/-- Selecting `cap n` from the message counter `n` serves `openNow` whenever each `cap n`
covers all historical events visible within path length `n`. -/
theorem counting
    (cap : Nat → A) (covers : ∀ n i, Short H n i → C (cap n) i) :
    Serves (model H C) (openNow H C) (fixedMenus choose) same raiseCount ⟨0⟩ (fun w => cap w.down) :=
  { free := by
      intro _ _ d _ hfree
      cases d with
      | past _ => trivial
      | claim _ => exact False.elim hfree
      | deliver _ => exact False.elim hfree
    safe := by
      intro z hz d y hadd hsup
      cases d with
      | past _ => trivial
      | deliver _ => trivial
      | claim a =>
        have hpend : Pending z.1 := claim_requires hadd
        rcases paths_fit_aux cap hz hpend with ⟨x, hwx, p, hp⟩
        rw [hwx] at hadd
        have hy : y = committed H C x a := same_add hadd (claim_step H C x a)
        rw [hy]
        change Available (model H C) (.deliver a) (committed H C x a)
        apply delivery_iff.mpr
        intro i hi
        have ha : a = cap z.2.down := hsup
        rw [ha]
        exact covers z.2.down i ⟨x, p, hp, hi⟩
    progress := by
      intro z _
      by_cases hpend : Pending z.1
      · rcases waiting_of_pending hpend with ⟨x, hwx⟩
        refine Sure.more ?_ ?_
        · refine ⟨(committed H C x (cap z.2.down),
              z.2),
            .claim (cap z.2.down), ?_, rfl, False.elim,
            Burst.same (model H C) same raiseCount (committed H C x (cap z.2.down)) _⟩
          rw [hwx]
          exact claim_step H C x (cap z.2.down)
        · rintro w ⟨d, hadd, _, hno, _⟩
          cases d with
          | past _ => exact False.elim (hno trivial)
          | claim a => exact Sure.hit (fun hpw => hpw a hadd.2.2)
          | deliver a => exact False.elim (hpend a (deliver_requires hadd))
      · exact Sure.hit hpend }

/-- Stage-wise coverage `ByStage H C` suffices for `openNow` to be servable via `choose`
under the coarsest receipt routing `same`. -/
theorem can_open (h : ByStage H C) :
    CanServe (model H C) (openNow H C) choose same :=
  ⟨ULift.{u} Nat, raiseCount, ⟨0⟩, fun w => Classical.choose (h w.down),
    counting (fun n => Classical.choose (h n)) (fun n => Classical.choose_spec (h n))⟩

end Intrinsic.Repair.Receipt.Pledge
