import OneRecovery
import FirstResponse

/-!
# UncertainRecovery: Single-Shot Recovery under Uncertain Readings and Fixed Anonymous Feeds

Generalizes the closed-form criterion for single-shot exclusive recovery (`OneRecovery`) to any
pointwise-total admissible reading relation `R : S → E → O → Prop` (including delayed or noisy
readings, without supplying a hidden reading function `read`):
- `Protected H repair G R x d` states that every offered `repair` event `f` at `y` sharing an
  admissible reading with `(x, d)` is `Lasting` for `outcome H G`.
- `protected_iff` shows that a robust rule for `recovery repair G` exists under `R` iff every
  unspent state where `G` fails offers some `Protected` repair event.
- `FixedRecovery` and `fixed_recovery_iff` specialize `protected_iff` to the single-reading
  relation `fun _ d o => I.view d = o` via `anonymous_iff`, characterizing static anonymous-feed
  single-shot recovery without assuming `G` holds permanently.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S}

/-- An offered repair `(x, d)` is protected under `R` iff every offered repair `(y, f)` that can
produce a common reading with `(x, d)` is `Lasting` for `outcome H G`. -/
def Protected (H : Presentation D E) (repair : E → Prop) (G : S → Prop)
    (R : S → E → O → Prop) (x : S) (d : E) : Prop :=
  ∀ y f, Offer H repair y f → (∃ o, R x d o ∧ R y f o) → Lasting H (outcome H G) y f

/-- Closed-form criterion for robust single-shot recovery under a pointwise-total reading relation
`R`: a robust rule exists iff every unspent state where `G` fails offers a `Protected` repair. -/
theorem protected_iff (H : Presentation D E) {repair : E → Prop} (G : S → Prop)
    (R : S → E → O → Prop) (total : ∀ x d, ∃ o, R x d o) (ex : Exclusive H repair) :
    (∃ rule, Robust H (recovery repair G) R rule) ↔
      ∀ x, Unspent H repair x → ¬G x → ∃ d, Offer H repair x d ∧ Protected H repair G R x d := by
  constructor
  · rintro ⟨rule, ok⟩ x hun hng
    let K := recovery repair G
    let b := mayOpen K R rule
    have hfree : ∀ z c, ¬repair c → b z c := fun _ _ hnr => Or.inl hnr
    have hdur : Sound H repair (outcome H G) b ∧ Honored H repair (outcome H G) b :=
      ((recovery_iff ex hfree).mp (ok.upper total)).1
    have hlast : ∀ y f, Offer H repair y f → b y f → Lasting H (outcome H G) y f :=
      (durable_iff ex hfree).mp hdur
    have hx : (gated H b).Reach D.root x := reach_of_no_act hfree hun
    rcases ok.move total hx hng with ⟨d, z, hadd, hno, hmust⟩
    have hd : repair d := Classical.byContradiction hno
    refine ⟨d, ⟨hd, z, hadd⟩, fun y f hof hcom => ?_⟩
    rcases hcom with ⟨o, hRxd, hRyf⟩
    have hro : rule o := by
      rcases hmust with hnr | hall
      · exact False.elim (hnr hd)
      · exact hall o hRxd
    exact hlast y f hof (Or.inr ⟨o, hRyf, hro⟩)
  · intro hprot
    let rule : O → Prop := fun o =>
      ∀ y f, Offer H repair y f → R y f o → Lasting H (outcome H G) y f
    refine ⟨rule, fun p hp => ?_⟩
    have hfree : ∀ z c, ¬repair c → decideOn (recovery repair G) rule p z c :=
      fun _ _ hnr => Or.inl hnr
    refine (recovery_iff ex hfree).mpr ⟨(durable_iff ex hfree).mpr ?_, ?_⟩
    · intro y f hof hdec
      rcases hdec with hnr | hro
      · exact False.elim (hnr hof.1)
      · exact hro y f hof (hp y f)
    · intro x hun hng
      rcases hprot x hun hng with ⟨d, hod, hpd⟩
      refine ⟨d, hod, Or.inr fun y f hof hRyf => ?_⟩
      exact hpd y f hof ⟨p x d, hp x d, hRyf⟩

variable {H : Presentation D E}

/-- Single-shot recovery realized by a static anonymous-feed gate over `I`. -/
def FixedRecovery (I : Feed H) (repair : E → Prop) (G : S → Prop) : Prop :=
  ∃ b, Anonymous I (fun d => ¬repair d) b ∧ Reacts H (recovery repair G) (fun _ => b)

/-- Closed-form criterion for static anonymous-feed single-shot recovery, obtained from
`protected_iff` on the state-independent reading relation `I.view d = o` via `anonymous_iff`. -/
theorem fixed_recovery_iff (I : Feed H) {repair : E → Prop} (G : S → Prop)
    (ex : Exclusive H repair) :
    FixedRecovery I repair G ↔
      ∀ x, Unspent H repair x → ¬G x →
        ∃ d, Offer H repair x d ∧
          ∀ y f, Offer H repair y f → I.view f = I.view d → Lasting H (outcome H G) y f := by
  let R : S → E → Report.{u} → Prop := fun _ d o => I.view d = o
  have htot : ∀ x d, ∃ o, R x d o := fun _ d => ⟨I.view d, rfl⟩
  have hrob : FixedRecovery I repair G ↔ ∃ rule, Robust H (recovery repair G) R rule := by
    constructor
    · rintro ⟨b, hanon, hreact⟩
      rcases anonymous_iff.mp hanon with ⟨rule, hrule⟩
      refine ⟨rule, fun p hp => ?_⟩
      have heq : decideOn (recovery repair G) rule p = fun _ => b := by
        funext x e
        apply propext
        have hpe : I.view e = p x e := hp x e
        change (¬repair e ∨ rule (p x e)) ↔ b e
        rw [← hpe]
        exact (hrule e).symm
      exact heq ▸ hreact
    · rintro ⟨rule, hok⟩
      exact ⟨fun e => ¬repair e ∨ rule (I.view e),
        anonymous_iff.mpr ⟨rule, fun _ => Iff.rfl⟩,
        hok (fun _ e => I.view e) (fun _ _ => rfl)⟩
  rw [hrob, protected_iff H G R htot ex]
  constructor
  · intro h x hun hng
    rcases h x hun hng with ⟨d, hod, hpd⟩
    exact ⟨d, hod, fun y f hof hview => hpd y f hof ⟨I.view d, rfl, hview⟩⟩
  · intro h x hun hng
    rcases h x hun hng with ⟨d, hod, hsafe⟩
    exact ⟨d, hod, fun y f hof ⟨_, hdo, hfo⟩ => hsafe y f hof (hfo.trans hdo.symm)⟩

end Intrinsic.Repair
