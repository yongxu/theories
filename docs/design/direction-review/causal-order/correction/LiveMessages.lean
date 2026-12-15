import AnonymousMessages
import RequestWindow

/-!
# LiveMessages: Operational Execution from Stored Past Messages

Shows that offline anonymous-feed derivations (`Signals I update v`) never supply
actors with future information:
- `signals_exist` constructs a causal signal assignment by well-founded recursion on `H.net.prec`.
- `signals_agree` shows that two feeds agreeing on all seen events produce identical signals there.
- `live` executes directly from the stored past message record `r : E → M → Prop` without
  precomputing or injecting `v`, appending each newly fired event's message on the fly.
- `live_step_iff`, `live_reach_iff`, and `root_record` prove exact correspondence with `restrict H b`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S} {H : Presentation D E}

/-- Every anonymous feed and update rule admits a causal signal assignment by well-founded recursion. -/
theorem signals_exist (I : Feed H) (update : (M → Prop) → M) :
    ∃ v, Signals I update v := by
  let F : ∀ e, (∀ d, H.net.prec d e → M) → M :=
    fun e prev => update (fun m => ∃ d, ∃ hd : I.input d e, prev d (I.earlier hd) = m)
  let v : E → M := (prec_wf H).fix (C := fun _ => M) F
  refine ⟨v, fun e => ?_⟩
  have hfix : v e = F e (fun d _ => v d) :=
    WellFounded.fix_eq (C := fun _ => M) (prec_wf H) F e
  rw [hfix]
  apply congrArg update
  funext m
  apply propext
  constructor
  · rintro ⟨d, hd, hEq⟩
    exact ⟨d, hd, hEq⟩
  · rintro ⟨d, hd, hEq⟩
    exact ⟨d, hd, hEq⟩

variable {I J : Feed H} {update : (M → Prop) → M} {v w : E → M} {x y : S} {e : E}

/-- Two feeds with identical direct inputs on the seen past of `x` yield identical signals there. -/
theorem signals_agree (hv : Signals I update v) (hw : Signals J update w)
    (same : ∀ f, H.seen x f → ∀ d, I.input d f ↔ J.input d f) :
    ∀ f, H.seen x f → v f = w f := by
  intro f
  refine (prec_wf H).induction (C := fun f => H.seen x f → v f = w f) f ?_
  intro g ih hxg
  rw [hv g, hw g]
  apply congrArg update
  funext m
  apply propext
  constructor
  · rintro ⟨d, hdg, rfl⟩
    have hprec : H.net.prec d g := I.earlier hdg
    have hxd : H.seen x d := H.down x hprec hxg
    exact ⟨d, (same g hxg d).mp hdg, (ih d hprec hxd).symm⟩
  · rintro ⟨d, hdg, rfl⟩
    have hprec : H.net.prec d g := J.earlier hdg
    have hxd : H.seen x d := H.down x hprec hxg
    exact ⟨d, (same g hxg d).mpr hdg, ih d hprec hxd⟩

/-- Stored message record containing the messages of all events already seen at state `x`. -/
def record (H : Presentation D E) (v : E → M) (x : S) (d : E) (m : M) : Prop :=
  H.seen x d ∧ v d = m

/-- Set of messages currently stored in `r` that arrive at `e` along direct inputs of `I`. -/
def heard (I : Feed H) (r : E → M → Prop) (e : E) (m : M) : Prop :=
  ∃ d, I.input d e ∧ r d m

/-- At a one-step occurrence of `e`, the stored record at `x` already supplies `e`'s full inbox. -/
theorem heard_at (I : Feed H) (v : E → M) (a : AddsOne H e x y) :
    heard I (record H v x) e = inbox I v e := by
  funext m
  apply propext
  constructor
  · rintro ⟨d, hde, _, hvd⟩
    exact ⟨d, hde, hvd⟩
  · rintro ⟨d, hde, hvd⟩
    exact ⟨d, hde, a.ready.2 d (I.earlier hde), hvd⟩

/-- Operational one-step transition: authorize a fresh event `e` from the stored record `r` alone,
and append `e`'s newly computed message to obtain the next record `s`. -/
def LiveStep (I : Feed H) (update : (M → Prop) → M) (grant : M → Prop) (free : E → Prop)
    (x : S) (r : E → M → Prop) (y : S) (s : E → M → Prop) : Prop :=
  ∃ e, AddsOne H e x y ∧
    (free e ∨ grant (update (heard I r e))) ∧
    ∀ d m, s d m ↔ r d m ∨ (d = e ∧ update (heard I r e) = m)

theorem update_heard_eq (hv : Signals I update v) (a : AddsOne H e x y) :
    update (heard I (record H v x) e) = v e := by
  rw [heard_at I v a, ← hv e]

theorem record_step_iff (a : AddsOne H e x y) (s : E → M → Prop) :
    (∀ d m, s d m ↔ record H v x d m ∨ (d = e ∧ v e = m)) ↔ s = record H v y := by
  constructor
  · intro hs
    funext d m
    apply propext
    rw [hs d m]
    constructor
    · rintro (⟨hxd, hvd⟩ | ⟨rfl, rfl⟩)
      · exact ⟨(a.seen d).mpr (Or.inl hxd), hvd⟩
      · exact ⟨a.2.2, rfl⟩
    · rintro ⟨hyd, rfl⟩
      rcases (a.seen d).mp hyd with hxd | rfl
      · exact Or.inl ⟨hxd, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · rintro rfl d m
    constructor
    · rintro ⟨hyd, rfl⟩
      rcases (a.seen d).mp hyd with hxd | rfl
      · exact Or.inl ⟨hxd, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨hxd, hvd⟩ | ⟨rfl, rfl⟩)
      · exact ⟨(a.seen d).mpr (Or.inl hxd), hvd⟩
      · exact ⟨a.2.2, rfl⟩

/-- One operational step from `(x, record H v x)` coincides with a `restrict H b` step and the
updated record `record H v y`. -/
theorem live_step_iff (hv : Signals I update v) {grant : M → Prop} {free b : E → Prop}
    (perm : ∀ e, b e ↔ free e ∨ grant (v e)) (x y : S) (s : E → M → Prop) :
    LiveStep I update grant free x (record H v x) y s ↔
      (restrict H b).step x y ∧ s = record H v y := by
  constructor
  · rintro ⟨e, a, hok, hs⟩
    have hupd : update (heard I (record H v x) e) = v e := update_heard_eq hv a
    rw [hupd] at hok hs
    refine ⟨⟨a.1, fun f hyf hnxf => ?_⟩, (record_step_iff a s).mp hs⟩
    have hfe : f = e := ((a.seen f).mp hyf).resolve_left hnxf
    rw [hfe]
    exact (perm e).mpr hok
  · rintro ⟨⟨hstep, hallow⟩, rfl⟩
    rcases (H.step_iff x y).mp hstep with ⟨e, hnxe, hseen⟩
    have a : AddsOne H e x y := ⟨hstep, hnxe, (hseen e).mpr (Or.inr rfl)⟩
    have hupd : update (heard I (record H v x) e) = v e := update_heard_eq hv a
    refine ⟨e, a, ?_, ?_⟩
    · rw [hupd]
      exact (perm e).mp (hallow e a.2.2 hnxe)
    · intro d m
      rw [hupd]
      exact (record_step_iff a (record H v y)).mpr rfl d m

/-- Operational transition system pairing physical states with stored past message records. -/
def live (I : Feed H) (update : (M → Prop) → M) (grant : M → Prop) (free : E → Prop) :
    System (S × (E → M → Prop)) where
  root := (D.root, fun _ _ => False)
  step := fun x y => LiveStep I update grant free x.1 x.2 y.1 y.2

/-- Reachability in the live message-passing system coincides with reachability in `restrict H b`
paired with the exact past message record. -/
theorem live_reach_iff (hv : Signals I update v) {grant : M → Prop} {free b : E → Prop}
    (perm : ∀ e, b e ↔ free e ∨ grant (v e)) (x y : S) (s : E → M → Prop) :
    (live I update grant free).Reach (x, record H v x) (y, s) ↔
      (restrict H b).Reach x y ∧ s = record H v y := by
  constructor
  · have hfwd : ∀ t : S × (E → M → Prop),
        (live I update grant free).Reach (x, record H v x) t →
        (restrict H b).Reach x t.1 ∧ t.2 = record H v t.1 := by
      intro t hreach
      induction hreach with
      | refl =>
        exact ⟨Reach.refl x, rfl⟩
      | tail _ hstep ih =>
        rcases ih with ⟨hxu, hu⟩
        change LiveStep I update grant free _ _ _ _ at hstep
        rw [hu] at hstep
        rcases (live_step_iff hv perm _ _ _).mp hstep with ⟨huw, hw⟩
        exact ⟨Reach.tail hxu huw, hw⟩
    exact hfwd (y, s)
  · rintro ⟨hxy, rfl⟩
    induction hxy with
    | refl =>
      exact Reach.refl (x, record H v x)
    | tail _ hstep ih =>
      exact Reach.tail ih ((live_step_iff hv perm _ _ _).mpr ⟨hstep, rfl⟩)

/-- At `D.root`, no events have been seen, so `record H v D.root` is the empty record. -/
theorem root_record (H : Presentation D E) (v : E → M) :
    record H v D.root = fun _ _ => False := by
  funext d m
  apply propext
  exact ⟨fun h => H.empty d h.1, False.elim⟩

end Intrinsic.Repair
