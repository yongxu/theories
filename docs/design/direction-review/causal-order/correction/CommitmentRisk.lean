import ExposedChoice

/-!
# CommitmentRisk: Gate-Free Characterization of Exposed Commitments

Eliminates quantification over the unknown controller `gate` from `Exposed`:
- `Risk` characterizes commitments `c` that can become `¬good` at some `Prior` state reachable
  from an initially `good` commitment before any `repair`.
- `exposed_iff` shows that under `Exclusive H act` and uniqueness of `good`, any free-admitting
  reactive controller for `aftercare` exposes precisely the commitments in `Risk`.
- `joint_stronger_iff` lifts `strengthen_iff` to `Joint` controllers with the gate-independent
  obligation `∀ c, Risk H act repair good c → Q c`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E} {act repair : E → Prop}
  {good fixed gate : S → E → Prop} {Q : E → Prop}

/-- Commitment `c` is physically at risk: it can occur and later fail `good` at some `Prior`
state reachable from an initially `good` commitment before any `repair`. -/
def Risk (H : Presentation D E) (act repair : E → Prop) (good : S → E → Prop) (c : E) : Prop :=
  act c ∧ ∃ x, Prior H act repair good (fun _ _ => True) x ∧ H.seen x c ∧ ¬good x c

/-- Under `Exclusive H act` and unique `good` choices, any reactive `aftercare` controller that
admits all non-`(act ∨ repair)` events exposes `c` iff `Risk H act repair good c`. -/
theorem exposed_iff {c : E} (run : Reacts H (aftercare H act repair good fixed) gate)
    (free : ∀ y d, ¬(act d ∨ repair d) → gate y d) (ex : Exclusive H act)
    (unique : ∀ z d e, good z d → good z e → d = e) :
    Exposed H act good gate c ↔ Risk H act repair good c := by
  constructor
  · have root_empty : ∀ e, ¬H.seen D.root e := H.empty
    have inv : ∀ {x : S}, (gated H gate).Reach D.root x →
        Prior H act repair good (fun _ _ => True) x ∨
          ∃ d, Risk H act repair good d ∧ H.seen x d := by
      intro x hx
      induction hx with
      | refl =>
        exact Or.inl (prior_of_empty (fun e hre _ => root_empty e hre)
          (fun e hre _ => root_empty e hre))
      | @tail y z hy hstep ih =>
        rcases hstep with ⟨e, hadd, hge⟩
        rcases ih with hpr | ⟨d, hrisk, hyd⟩
        · by_cases hrep : repair e
          · have hex : ∃ d, act d ∧ H.seen y d ∧ ¬good y d :=
              Classical.byContradiction fun hno =>
                (run.safe y hy e z hadd hge).2 hrep fun d hd hyd =>
                  Or.inl (Classical.byContradiction fun hng => hno ⟨d, hd, hyd, hng⟩)
            rcases hex with ⟨d, hd, hyd, hng⟩
            exact Or.inr ⟨d, ⟨hd, y, hpr, hyd, hng⟩, (hadd.seen d).mpr (Or.inl hyd)⟩
          · refine Or.inl ⟨?_, ?_⟩
            · intro d hzd
              rcases (hadd.seen d).mp hzd with hyd | rfl
              · exact hpr.1 d hyd
              · exact hrep
            · intro d hd hzd
              rcases (hadd.seen d).mp hzd with hyd | rfl
              · rcases hpr.2 d hd hyd with ⟨u, t, hadd', hgood', _, hty⟩
                exact ⟨u, t, hadd', hgood', True.intro, Reach.tail hty hadd.1⟩
              · exact ⟨y, z, hadd, (run.safe y hy _ z hadd hge).1 hd, True.intro, Reach.refl z⟩
        · exact Or.inr ⟨d, hrisk, (hadd.seen d).mpr (Or.inl hyd)⟩
    rintro ⟨hc, x, hx, hxc, hng⟩
    rcases inv hx with hpr | ⟨d, hrisk, hxd⟩
    · exact ⟨hc, x, hpr, hxc, hng⟩
    · exact ex x d c hrisk.1 hc hxd hxc ▸ hrisk
  · rintro ⟨hc, x, hpr, hxc, hng⟩
    exact ⟨hc, x,
      hpr.reachable ex free fun y d hnoFix ho hgood _ =>
        (aftercare_at_offer run free ex unique ho hnoFix).mpr hgood,
      hxc, hng⟩

/-- Strengthening `fixed` by an event-level obligation `Q` under a `Joint` controller is
equivalent to requiring `Q` on every commitment in `Risk`. -/
theorem joint_stronger_iff {I : Feed H} {C : E → E → Prop}
    (ex : Exclusive H act) (once : Exclusive H repair)
    (steady : NoRelabel H act repair good)
    (unique : ∀ z d e, good z d → good z e → d = e) :
    Joint I C act repair good (fun x c => fixed x c ∧ Q c) gate ↔
    Joint I C act repair good fixed gate ∧ ∀ c, Risk H act repair good c → Q c := by
  constructor
  · intro hj
    rcases (strengthen_iff ex once steady).mp hj.2 with ⟨hreact, hq⟩
    have hj0 : Joint I C act repair good fixed gate := ⟨hj.1, hreact⟩
    have hfree : ∀ y d, ¬(act d ∨ repair d) → gate y d :=
      fun y d h => hj0.free y d (fun ha => h (Or.inl ha)) (fun hr => h (Or.inr hr))
    exact ⟨hj0, fun c hrisk => hq c ((exposed_iff hreact hfree ex unique).mpr hrisk)⟩
  · rintro ⟨hj0, hq⟩
    have hfree : ∀ y d, ¬(act d ∨ repair d) → gate y d :=
      fun y d h => hj0.free y d (fun ha => h (Or.inl ha)) (fun hr => h (Or.inr hr))
    exact ⟨hj0.1,
      (strengthen_iff ex once steady).mpr
        ⟨hj0.2, fun c hexp => hq c ((exposed_iff hj0.2 hfree ex unique).mp hexp)⟩⟩

end Intrinsic.Repair
