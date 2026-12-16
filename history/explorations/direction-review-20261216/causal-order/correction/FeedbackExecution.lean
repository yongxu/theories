import LocalFeedback

/-!
# FeedbackExecution: Operational Execution of Local-Feedback Controllers

Executes a local-feedback controller directly from the stored past message record `r`, without
precomputing or passing `v`:
- `Action` computes a candidate event `e`'s message from `heard I r e`, tests admission against
  the currently stored visible messages `notice C r e`, and appends `e`'s message to `r`.
- `running` packages these operational steps as a transition system on `S × (E → M → Prop)`.
- `action_iff`, `running_iff`, and `running_root_iff` show exact correspondence with `gated H b`
  paired with the exact past message record `record H v`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S} {H : Presentation D E}

/-- Operational one-step feedback transition: authorize `e` from the stored record `r` alone
using `heard I r e` and `notice C r e`, then append `e`'s newly computed message to `r`. -/
def Action (I : Feed H) (C : E → E → Prop) (up : (M → Prop) → M)
    (test : M → (M → Prop) → Prop) (free : E → Prop) (x : S) (r : E → M → Prop)
    (e : E) (y : S) (s : E → M → Prop) : Prop :=
  AddsOne H e x y ∧ (free e ∨ test (up (heard I r e)) (notice C r e)) ∧
    ∀ d m, s d m ↔ r d m ∨ (d = e ∧ up (heard I r e) = m)

/-- Operational transition system pairing physical states with stored past message records
under local-feedback control. -/
def running (I : Feed H) (C : E → E → Prop) (up : (M → Prop) → M)
    (test : M → (M → Prop) → Prop) (free : E → Prop) : System (S × (E → M → Prop)) where
  root := (D.root, fun _ _ => False)
  step := fun a b => ∃ e, Action I C up test free a.1 a.2 e b.1 b.2

variable {I : Feed H} {C : E → E → Prop} {up : (M → Prop) → M} {test : M → (M → Prop) → Prop}
  {free : E → Prop} {b : S → E → Prop} {v : E → M}

/-- One operational feedback action from `(x, record H v x)` coincides with a `gated H b` event
step and the updated record `record H v y`. -/
theorem action_iff (hv : Signals I up v)
    (hb : ∀ x e, b x e ↔ free e ∨ test (v e) (notice C (record H v x) e))
    (x : S) (e : E) (y : S) (s : E → M → Prop) :
    Action I C up test free x (record H v x) e y s ↔
      AddsOne H e x y ∧ b x e ∧ s = record H v y := by
  constructor
  · rintro ⟨a, hok, hs⟩
    have hupd : up (heard I (record H v x) e) = v e := update_heard_eq hv a
    rw [hupd] at hok hs
    exact ⟨a, (hb x e).mpr hok, (record_step_iff a s).mp hs⟩
  · rintro ⟨a, hbx, rfl⟩
    have hupd : up (heard I (record H v x) e) = v e := update_heard_eq hv a
    refine ⟨a, ?_, ?_⟩
    · rw [hupd]
      exact (hb x e).mp hbx
    · intro d m
      rw [hupd]
      exact (record_step_iff a (record H v y)).mpr rfl d m

/-- Reachability in the operational feedback system from `(x, record H v x)` coincides with
reachability in `gated H b` paired with the exact past message record. -/
theorem running_iff (hv : Signals I up v)
    (hb : ∀ x e, b x e ↔ free e ∨ test (v e) (notice C (record H v x) e))
    (x y : S) (s : E → M → Prop) :
    (running I C up test free).Reach (x, record H v x) (y, s) ↔
      (gated H b).Reach x y ∧ s = record H v y := by
  constructor
  · have hfwd : ∀ t : S × (E → M → Prop),
        (running I C up test free).Reach (x, record H v x) t →
        (gated H b).Reach x t.1 ∧ t.2 = record H v t.1 := by
      intro t hreach
      induction hreach with
      | refl =>
        exact ⟨Reach.refl x, rfl⟩
      | tail _ hstep ih =>
        rcases ih with ⟨hxu, hu⟩
        rcases hstep with ⟨e, hact⟩
        rw [hu] at hact
        rcases (action_iff hv hb _ e _ _).mp hact with ⟨hadd, hbe, hw⟩
        exact ⟨Reach.tail hxu ⟨e, hadd, hbe⟩, hw⟩
    exact hfwd (y, s)
  · rintro ⟨hxy, rfl⟩
    induction hxy with
    | refl =>
      exact Reach.refl (x, record H v x)
    | tail _ hstep ih =>
      rcases hstep with ⟨e, hadd, hbe⟩
      exact Reach.tail ih ⟨e, (action_iff hv hb _ e _ _).mpr ⟨hadd, hbe, rfl⟩⟩

/-- Reachability from the empty root record coincides with reachability in `gated H b` from
`D.root` paired with `record H v y`. -/
theorem running_root_iff (hv : Signals I up v)
    (hb : ∀ x e, b x e ↔ free e ∨ test (v e) (notice C (record H v x) e))
    (y : S) (s : E → M → Prop) :
    (running I C up test free).Reach (running I C up test free).root (y, s) ↔
      (gated H b).Reach D.root y ∧ s = record H v y := by
  have hroot : (running I C up test free).root = (D.root, record H v D.root) :=
    congrArg (Prod.mk D.root) (root_record H v).symm
  rw [hroot]
  exact running_iff hv hb D.root y s

end Intrinsic.Repair
