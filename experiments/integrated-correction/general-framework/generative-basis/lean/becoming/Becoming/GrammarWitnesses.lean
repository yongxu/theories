import Becoming.Grammar

/-!
# Grammar Toy Witnesses (`Becoming.GrammarWitnesses`)

Extracted from `Becoming.Grammar` (`Flame`, `«以核为判据则火无续»`, `«火薪相须»`,
`«火之见证不择类»`, `TwoFlames`, `«两火以薪定理»`, `«两火同火不足以定理»`,
`«两火火薪相须»`) so `Becoming.Grammar` remains free of concrete toy witnesses.
-/

namespace Becoming

/-! ## Why continuation is not defined through the core -/

/-- Three moments of a flame and its ash. -/
inductive Flame | f₀ | f₁ | f₂ | ash

namespace Flame

/-- Each moment is a condition of the next. -/
def step : «际» Flame
  | f₀, y => Flame.casesOn (motive := fun _ => Prop) y False True False False
  | f₁, y => Flame.casesOn (motive := fun _ => Prop) y False False True False
  | f₂, y => Flame.casesOn (motive := fun _ => Prop) y False False False True
  | ash, _ => False

/-- Whether a moment burns. -/
def burns : Flame → Bool
  | f₀ => true
  | f₁ => true
  | f₂ => true
  | ash => false

/-- The class "flame or not". -/
def alike : «际» Flame := fun x y => burns x = burns y

theorem alike_class : «类» alike := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- No symmetric constant relation inside `alike` relates `f₁` to `f₂`. -/
theorem not_core_f₁ {S : «际» Flame} (hSE : «则» S alike) (hs : «则» S («逆» S))
    (hc : «有常» step S) (h : S f₁ f₂) : False := by
  match («有常之逐点» step S).mp hc f₂ f₁ (hs _ _ h) ash trivial with
  | ⟨v, hr, hv⟩ =>
    cases v with
    | f₂ => exact Bool.noConfusion (hSE _ _ hv)
    | f₀ => exact False.elim hr
    | f₁ => exact False.elim hr
    | ash => exact False.elim hr

/-- Nor `f₀` to `f₁`. -/
theorem not_core_f₀ {S : «际» Flame} (hSE : «则» S alike) (hs : «则» S («逆» S))
    (hc : «有常» step S) (h : S f₀ f₁) : False := by
  match («有常之逐点» step S).mp hc f₀ f₁ h f₁ trivial with
  | ⟨v, hr, hv⟩ =>
    cases v with
    | f₂ => exact not_core_f₁ hSE hs hc hv
    | f₀ => exact False.elim hr
    | f₁ => exact False.elim hr
    | ash => exact False.elim hr

end Flame

/-- **Continuation is not defined through the core.** In a flame of three moments that ends in ash,
the moments continue one another under the class "flame or not", yet no two consecutive
moments lie in one class of its core: the core's futures differ by how long is left. Taking the
core as the criterion, the flame would have no continuation at all. -/
theorem «以核为判据则火无续» :
    «续» Flame.step Flame.alike Flame.f₀ Flame.f₁ ∧ «续» Flame.step Flame.alike Flame.f₁ Flame.f₂ ∧
      ∀ x y, ¬ «续» Flame.step («核» Flame.step Flame.alike) x y := by
  refine ⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩, ?_⟩
  intro x y ⟨hr, S, hSE, hs, hc, h⟩
  cases x <;> cases y
  all_goals first
    | exact False.elim hr
    | exact Flame.not_core_f₀ hSE hs hc h
    | exact Flame.not_core_f₁ hSE hs hc h
    | exact Bool.noConfusion (hSE _ _ h)

namespace Flame

/-- The fuel left: two, one, none, and the ash with none to burn. -/
def fuel : Flame → Nat
  | f₀ => 2
  | f₁ => 1
  | f₂ => 0
  | ash => 0

/-- The class "same fuel left". -/
def sameFuel : «际» Flame := fun x y => fuel x = fuel y

/-- Flame or not and the same fuel left: the moments of the flame are apart, and only the ash is
alike with itself. -/
theorem joint_eq {x y : Flame} (h : «合» alike sameFuel x y) : x = y := by
  cases x <;> cases y
  all_goals first
    | rfl
    | exact Bool.noConfusion h.1
    | exact Nat.noConfusion h.2
    | exact Nat.noConfusion (Nat.succ.inj h.2)

end Flame

/-- **Fire and fuel need each other (火薪相须).** In the four-moment flame, "flame or not" and "the
same fuel left" each suffice for the other's regularity, and neither is constant (a line under each
ends): they need each other through the core. The leaning goes both ways; the witness fixes no
direction. On these four moments the joint class is identity, so what each suffices for is identity's
core; `«两火火薪相须»` is the case where the joint class relates two distinct occurrences. -/
theorem «火薪相须» : «相须核» Flame.step Flame.alike Flame.sameFuel := by
  refine ⟨fun x y h => ?_, fun x y h => ?_, ?_, ?_⟩
  · have e : x = y := Flame.joint_eq h
    subst e
    exact ⟨«静», fun a b q => by cases q; exact rfl, fun a b q => q.symm, «静有常» _, rfl⟩
  · have e : x = y := Flame.joint_eq ⟨h.2, h.1⟩
    subst e
    exact ⟨«静», fun a b q => by cases q; exact rfl, fun a b q => q.symm, «静有常» _, rfl⟩
  · exact «有亡之续则不有常» (x := Flame.f₁) (y := Flame.f₂) ⟨trivial, rfl⟩
      (fun ⟨z, hr, _⟩ => by cases z <;> first | exact False.elim hr | exact Bool.noConfusion ‹_›)
  · exact «有亡之续则不有常» (x := Flame.f₂) (y := Flame.ash) ⟨trivial, rfl⟩
      (fun ⟨z, hr, _⟩ => by cases z <;> exact False.elim hr)

/-- **The four-moment witness picks no class (火之见证不择类).** Every class that, with "flame or
not", tells the four moments apart suffices for the flame's regularity, fuel or any other. So the
witness shows that the core of "flame or not" is not its criterion of continuation and that a finer
description fixes the course; it does not show which description that is. -/
theorem «火之见证不择类» {E₂ : «际» Flame} (apart : «则» («合» Flame.alike E₂) «静») :
    «足以定核» Flame.step Flame.alike E₂ := fun x y h => by
  have e : x = y := apart x y h
  subst e
  exact ⟨«静», fun a b q => by cases q; exact rfl, fun a b q => q.symm, «静有常» _, rfl⟩

/-- Two flames burning side by side, each through the four moments (the `Bool` says which flame). -/
abbrev TwoFlames : Type := Bool × Flame

namespace TwoFlames

/-- Each flame goes on through its own moments. -/
def step : «际» TwoFlames := fun x y => x.1 = y.1 ∧ Flame.step x.2 y.2

/-- Flame or not. -/
def alike : «际» TwoFlames := fun x y => Flame.alike x.2 y.2

/-- The same fuel left. -/
def sameFuel : «际» TwoFlames := fun x y => Flame.sameFuel x.2 y.2

/-- The same flame. -/
def sameFlame : «际» TwoFlames := fun x y => x.1 = y.1

end TwoFlames

/-- **In two flames the fuel left suffices, and not by telling everything apart (两火以薪定理).** With
two flames side by side, "flame or not" together with "the same fuel left" relates the two flames
at one moment, which are two occurrences; still what is alike under both lies in the core of "flame
or not": the fuel left fixes the course. -/
theorem «两火以薪定理» :
    «足以定核» TwoFlames.step TwoFlames.alike TwoFlames.sameFuel ∧
      «合» TwoFlames.alike TwoFlames.sameFuel (true, Flame.f₀) (false, Flame.f₀) ∧
      (true, Flame.f₀) ≠ ((false, Flame.f₀) : TwoFlames) := by
  refine ⟨fun x y h => ?_, ⟨rfl, rfl⟩, fun e => Bool.noConfusion (congrArg Prod.fst e)⟩
  refine ⟨fun u v => u.2 = v.2, fun u v q => congrArg Flame.burns q, fun u v q => q.symm, ?_,
    Flame.joint_eq (x := x.2) (y := y.2) h⟩
  apply («有常之逐点» TwoFlames.step (fun u v : TwoFlames => u.2 = v.2)).mpr
  intro u u' q v hr
  exact ⟨(u'.1, v.2), ⟨rfl, q ▸ hr.2⟩, rfl⟩

/-- **Sameness of flame does not suffice (两火同火不足以定理).** "Flame or not" together with "the same
flame" relates a flame's first two moments, whose futures differ by how long is left: what is
alike under both need not lie in the core of "flame or not". -/
theorem «两火同火不足以定理» : ¬ «足以定核» TwoFlames.step TwoFlames.alike TwoFlames.sameFlame := by
  intro h
  match h (true, Flame.f₀) (true, Flame.f₁) ⟨rfl, rfl⟩ with
  | ⟨S, hSE, hs, hc, hS⟩ =>
    have hc' : «有常» Flame.step (fun a b => S (true, a) (true, b)) := by
      apply («有常之逐点» Flame.step _).mpr
      intro a a' q v hr
      match («有常之逐点» TwoFlames.step S).mp hc (true, a) (true, a') q (true, v) ⟨rfl, hr⟩ with
      | ⟨⟨b, m⟩, ⟨hb, hm⟩, hw⟩ =>
        cases hb
        exact ⟨m, hm, hw⟩
    exact Flame.not_core_f₀ (S := fun a b => S (true, a) (true, b))
      (fun a b q => hSE (true, a) (true, b) q) (fun a b q => hs (true, a) (true, b) q) hc' hS

/-- **Fire and fuel need each other in two flames, where their joint class is no identity
(两火火薪相须).** On two flames the joint class of "flame or not" and "the same fuel left" relates the
same moment of the two flames, which are distinct occurrences, and each still suffices for the
other's regularity, neither being constant. So `«火薪相须»` does not rest on the joint class's being
identity. -/
theorem «两火火薪相须» :
    «相须核» TwoFlames.step TwoFlames.alike TwoFlames.sameFuel ∧
      «合» TwoFlames.alike TwoFlames.sameFuel (true, Flame.f₀) (false, Flame.f₀) ∧
      (true, Flame.f₀) ≠ ((false, Flame.f₀) : TwoFlames) := by
  have hc : «有常» TwoFlames.step («合» TwoFlames.alike TwoFlames.sameFuel) := by
    apply («有常之逐点» TwoFlames.step _).mpr
    intro u u' q v hr
    have e : u.2 = u'.2 := Flame.joint_eq (x := u.2) (y := u'.2) q
    exact ⟨(u'.1, v.2), ⟨rfl, e ▸ hr.2⟩, ⟨rfl, rfl⟩⟩
  have h₁ : «类» TwoFlames.alike := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  have h₂ : «类» TwoFlames.sameFuel := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  match «合有常则足以定核» TwoFlames.step h₁ h₂ hc with
  | ⟨a, b⟩ =>
    refine ⟨⟨a, b, ?_, ?_⟩, ⟨rfl, rfl⟩, fun e => Bool.noConfusion (congrArg Prod.fst e)⟩
    · exact «有亡之续则不有常» (x := (true, Flame.f₁)) (y := (true, Flame.f₂)) ⟨⟨rfl, trivial⟩, rfl⟩
        (fun ⟨⟨c, z⟩, ⟨_, hr⟩, same⟩ => by
          cases z <;> first | exact False.elim hr | exact Bool.noConfusion same)
    · exact «有亡之续则不有常» (x := (true, Flame.f₂)) (y := (true, Flame.ash)) ⟨⟨rfl, trivial⟩, rfl⟩
        (fun ⟨⟨c, z⟩, ⟨_, hr⟩, _⟩ => by cases z <;> exact False.elim hr)

end Becoming
