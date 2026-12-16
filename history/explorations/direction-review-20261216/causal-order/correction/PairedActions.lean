import ExclusiveChoice

/-!
# PairedActions: Anonymous Local Feedback Between Two Mutually Exclusive Actions

Given two physically exclusive candidate actions `a` and `b`, an external state fact `alarm x`
determines which action is wanted at state `x` (`a` when `¬alarm x`, `b` when `alarm x`).
The controller receives no action labels, timestamps, or alarm flags—only the anonymous causal
feed `I` and stored signals visible along `C`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Membership in the pair of candidate actions `{a, b}`. -/
def EitherAct (a b d : E) : Prop := d = a ∨ d = b

/-- External specification of which candidate action is wanted at state `x`:
`a` when `¬alarm x`, and `b` when `alarm x`. -/
def wanted (a b : E) (alarm : S → Prop) (x : S) (d : E) : Prop :=
  (d = a ∧ ¬alarm x) ∨ (d = b ∧ alarm x)

/-- Anonymous local-feedback controller that leaves all other events free and reacts to the
exclusive-choice task between `a` and `b` according to `alarm`. -/
def Follows (I : Feed H) (C : E → E → Prop) (a b : E) (alarm : S → Prop)
    (gate : S → E → Prop) : Prop :=
  Feedback I C (fun d => ¬EitherAct a b d) gate ∧
    Reacts H (choiceTask H (EitherAct a b) (wanted a b alarm)) gate

theorem wanted_unique {a b d f : E} {alarm : S → Prop} {x : S}
    (hd : wanted a b alarm x d) (hf : wanted a b alarm x f) : d = f := by
  rcases hd with ⟨hda, hna⟩ | ⟨hdb, ha⟩
  · rcases hf with ⟨hfa, _⟩ | ⟨_, ha⟩
    · exact hda.trans hfa.symm
    · exact False.elim (hna ha)
  · rcases hf with ⟨_, hna⟩ | ⟨hfb, _⟩
    · exact False.elim (hna ha)
    · exact hdb.trans hfb.symm

variable {I : Feed H} {C : E → E → Prop} {a b d : E} {x : S} {alarm : S → Prop}
  {gate : S → E → Prop}

/-- Any event outside `{a, b}` is always admitted by a `Follows` controller. -/
theorem Follows.free (run : Follows I C a b alarm gate) (x : S) (e : E)
    (h : ¬EitherAct a b e) : gate x e := by
  rcases feedback_iff.mp run.1 with ⟨_, hrule⟩
  exact (hrule x e).mpr (Or.inl h)

/-- At any offered candidate in `{a, b}`, the gate admits `d` iff `d` is wanted at `x`. -/
theorem Follows.at_offer (run : Follows I C a b alarm gate) (ex : Exclusive H (EitherAct a b))
    (o : Offer H (EitherAct a b) x d) : gate x d ↔ wanted a b alarm x d := by
  have hsel : Selects H (EitherAct a b) (wanted a b alarm) gate :=
    (choice_iff ex (fun z e h => run.free z e h)).mp run.2
  constructor
  · exact hsel.1 x d o
  · intro hw
    rcases hsel.2 x ⟨d, o, hw⟩ with ⟨f, of, hgf⟩
    have hwf : wanted a b alarm x f := hsel.1 x f of hgf
    exact wanted_unique hwf hw ▸ hgf

/-- When `a ≠ b` and `a` is physically available at `x`, `a` is admitted iff `¬alarm x`. -/
theorem Follows.first (run : Follows I C a b alarm gate) (ex : Exclusive H (EitherAct a b))
    (ne : a ≠ b) (h : Available H a x) : gate x a ↔ ¬alarm x := by
  have hiff : gate x a ↔ wanted a b alarm x a :=
    run.at_offer ex ⟨Or.inl rfl, h⟩
  rw [hiff]
  constructor
  · rintro (⟨_, hna⟩ | ⟨hab, _⟩)
    · exact hna
    · exact False.elim (ne hab)
  · intro hna
    exact Or.inl ⟨rfl, hna⟩

/-- When `a ≠ b` and `b` is physically available at `x`, `b` is admitted iff `alarm x`. -/
theorem Follows.second (run : Follows I C a b alarm gate) (ex : Exclusive H (EitherAct a b))
    (ne : a ≠ b) (h : Available H b x) : gate x b ↔ alarm x := by
  have hiff : gate x b ↔ wanted a b alarm x b :=
    run.at_offer ex ⟨Or.inr rfl, h⟩
  rw [hiff]
  constructor
  · rintro (⟨hba, _⟩ | ⟨_, ha⟩)
    · exact False.elim (ne hba.symm)
    · exact ha
  · intro ha
    exact Or.inr ⟨rfl, ha⟩

/-- Existence of an anonymous local-feedback controller following `alarm` holds iff no two
offered candidates with identical local observations disagree on `wanted`. -/
theorem follows_iff (I : Feed H) (C : E → E → Prop) (alarm : S → Prop)
    (ex : Exclusive H (EitherAct a b)) :
    (∃ gate, Follows I C a b alarm gate) ↔
      ∀ x y d f, Offer H (EitherAct a b) x d → Offer H (EitherAct a b) y f →
        observation I C x d = observation I C y f →
        (wanted a b alarm x d ↔ wanted a b alarm y f) := by
  constructor
  · rintro ⟨gate, run⟩ x y d f ox oy hobs
    rcases feedback_iff.mp run.1 with ⟨rule, hrule⟩
    rw [← run.at_offer ex ox, ← run.at_offer ex oy, hrule x d, hrule y f, hobs]
    constructor
    · rintro (hn | hr)
      · exact False.elim (hn ox.1)
      · exact Or.inr hr
    · rintro (hn | hr)
      · exact False.elim (hn oy.1)
      · exact Or.inr hr
  · intro h
    refine (feedback_choice_iff I C (wanted a b alarm) ex).mpr ?_
    rintro x ⟨d, ox, hwd⟩
    exact ⟨d, ox, fun y f oy hobs => (h x y d f ox oy hobs.symm).mp hwd⟩

/-- When `a` and `b` carry distinct canonical views under `I`, following `alarm` is realizable
iff for each candidate action, equal visible signal sets along `C` force the same `alarm` truth
value. -/
theorem follows_iff_of_distinct (C : E → E → Prop) (alarm : S → Prop)
    (ex : Exclusive H (EitherAct a b)) (sep : I.view a ≠ I.view b) :
    (∃ gate, Follows I C a b alarm gate) ↔
      ∀ d, EitherAct a b d → ∀ x y, Available H d x → Available H d y →
        notice C (record H I.view x) d = notice C (record H I.view y) d →
        (alarm x ↔ alarm y) := by
  have ne : a ≠ b := fun hab => sep (congrArg I.view hab)
  constructor
  · rintro ⟨gate, run⟩ d hd x y hx hy hnot
    have hgate : gate x d ↔ gate y d := by
      rcases feedback_iff.mp run.1 with ⟨rule, hrule⟩
      have hobs : observation I C x d = observation I C y d :=
        congrArg (Prod.mk (I.view d)) hnot
      rw [hrule x d, hrule y d, hobs]
    rcases hd with rfl | rfl
    · rw [run.first ex ne hx, run.first ex ne hy] at hgate
      constructor
      · intro hax
        exact Classical.byContradiction fun hnay => hgate.mpr hnay hax
      · intro hay
        exact Classical.byContradiction fun hnax => hgate.mp hnax hay
    · rw [run.second ex ne hx, run.second ex ne hy] at hgate
      exact hgate
  · intro h
    refine (follows_iff I C alarm ex).mpr ?_
    intro x y d f ox oy hobs
    have hview : I.view d = I.view f := congrArg Prod.fst hobs
    have hnot : notice C (record H I.view x) d = notice C (record H I.view y) f :=
      congrArg Prod.snd hobs
    have hdf : d = f := by
      rcases ox.1 with rfl | rfl <;> rcases oy.1 with rfl | rfl
      · rfl
      · exact False.elim (sep hview)
      · exact False.elim (sep hview.symm)
      · rfl
    subst hdf
    have halarm : alarm x ↔ alarm y := h d ox.1 x y ox.2 oy.2 hnot
    exact ⟨fun hwx => hwx.imp (fun h1 => ⟨h1.1, fun hay => h1.2 (halarm.mpr hay)⟩)
        (fun h2 => ⟨h2.1, halarm.mp h2.2⟩),
      fun hwy => hwy.imp (fun h1 => ⟨h1.1, fun hax => h1.2 (halarm.mp hax)⟩)
        (fun h2 => ⟨h2.1, halarm.mpr h2.2⟩)⟩

end Intrinsic.Repair
