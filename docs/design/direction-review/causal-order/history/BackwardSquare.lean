import SquareEvents

set_option autoImplicit false

namespace Intrinsic.System.Laws

universe u

variable {S : Type u} {D : System S} (law : D.Laws)
include law

/-- Under `law : D.Laws`, for any source `x`, targets `y₁, y₂`, and intrinsic event `e`,
two one-step transitions `x → y₁` and `x → y₂` that both freshly add `e` reach the same
target state `y₁ = y₂`. -/
theorem step_target_eq_of_fresh {x y₁ y₂ : S} {e : D.Event}
    (h₁ : D.step x y₁) (h₂ : D.step x y₂)
    (he₁ : D.Fresh x y₁ e) (he₂ : D.Fresh x y₂ e) :
    y₁ = y₂ :=
  law.presentation.ext fun f =>
    (law.present_target_iff_of_fresh h₁ he₁ f).trans
      (law.present_target_iff_of_fresh h₂ he₂ f).symm

/-- Under `law : D.Laws`, for any target `y` and distinct immediate predecessors `b ≠ c`,
the intrinsic events freshly added by `b → y` and `c → y` are distinct. -/
theorem fresh_ne_of_ne_pred {b c y : S} {eb ec : D.Event}
    (hb : D.step b y) (hc : D.step c y) (hne : b ≠ c)
    (heb : D.Fresh b y eb) (hec : D.Fresh c y ec) :
    eb ≠ ec := by
  rintro rfl
  apply hne
  refine law.presentation.ext fun f => ⟨fun hbf => ?_, fun hcf => ?_⟩
  · have hyf : D.Present y f :=
      (law.present_target_iff_of_fresh hb heb f).mpr (Or.inl hbf)
    exact ((law.present_target_iff_of_fresh hc hec f).mp hyf).resolve_right
      fun hEq => heb.1 (hEq ▸ hbf)
  · have hyf : D.Present y f :=
      (law.present_target_iff_of_fresh hc hec f).mpr (Or.inl hcf)
    exact ((law.present_target_iff_of_fresh hb heb f).mp hyf).resolve_right
      fun hEq => hec.1 (hEq ▸ hcf)

/-- Backward square lemma: under `law : D.Laws`, for any state `y` and any two distinct
immediate predecessors `b ≠ c` with `D.step b y` and `D.step c y`, there exists a common
immediate predecessor `a` with `D.step a b` and `D.step a c`. -/
theorem predecessor_square {b c y : S}
    (hb : D.step b y) (hc : D.step c y) (hne : b ≠ c) :
    ∃ a, D.step a b ∧ D.step a c := by
  rcases law.step_exists_fresh hb with ⟨eb, heb⟩
  rcases law.step_exists_fresh hc with ⟨ec, hec⟩
  have hneE : eb ≠ ec := law.fresh_ne_of_ne_pred hb hc hne heb hec
  let U : D.Event → Prop := fun f => D.Present b f ∧ D.Present c f
  have hUsub : ∀ f, U f → D.Present y f := fun f hf =>
    hf.1.trans (Reach.ofStep hb)
  have hUdown : Down law.presentation.net U := fun _ _ hpq hq =>
    ⟨law.presentation.down b hpq hq.1, law.presentation.down c hpq hq.2⟩
  rcases law.presentation.realize y U hUsub hUdown with ⟨a, ha⟩
  have hbec : D.Present b ec :=
    ((law.present_target_iff_of_fresh hb heb ec).mp hec.2).resolve_right hneE.symm
  have hceb : D.Present c eb :=
    ((law.present_target_iff_of_fresh hc hec eb).mp heb.2).resolve_right hneE
  refine ⟨a, (law.step_iff_adds a b).mpr ?_, (law.step_iff_adds a c).mpr ?_⟩
  · refine ⟨ec, fun haec => hec.1 ((ha ec).mp haec).2, fun f => ⟨fun hbf => ?_, ?_⟩⟩
    · have hyf : D.Present y f := hbf.trans (Reach.ofStep hb)
      rcases (law.present_target_iff_of_fresh hc hec f).mp hyf with hcf | rfl
      · exact Or.inl ((ha f).mpr ⟨hbf, hcf⟩)
      · exact Or.inr rfl
    · rintro (haf | rfl)
      · exact ((ha f).mp haf).1
      · exact hbec
  · refine ⟨eb, fun haeb => heb.1 ((ha eb).mp haeb).1, fun f => ⟨fun hcf => ?_, ?_⟩⟩
    · have hyf : D.Present y f := hcf.trans (Reach.ofStep hc)
      rcases (law.present_target_iff_of_fresh hb heb f).mp hyf with hbf | rfl
      · exact Or.inl ((ha f).mpr ⟨hbf, hcf⟩)
      · exact Or.inr rfl
    · rintro (haf | rfl)
      · exact ((ha f).mp haf).2
      · exact hceb

/-- Two-middle lemma: under `law : D.Laws`, if `b ≠ c` are two distinct intermediate states
in a two-step interval `a → b → y` and `a → c → y`, then any intermediate state `d` with
`D.step a d` and `D.step d y` must equal `b` or `c`. -/
theorem two_middles {a b c d y : S}
    (hab : D.step a b) (hby : D.step b y)
    (hac : D.step a c) (hcy : D.step c y) (hne : b ≠ c)
    (had : D.step a d) (hdy : D.step d y) :
    d = b ∨ d = c := by
  rcases law.step_exists_fresh hab with ⟨e₁, hab₁⟩
  rcases law.step_exists_fresh hby with ⟨e₂, hby₂⟩
  rcases law.step_exists_fresh hac with ⟨ec, hac_c⟩
  rcases law.step_exists_fresh had with ⟨ed, had_d⟩
  have hbetween : ∀ {f : D.Event}, ¬ D.Present a f → D.Present y f → f = e₁ ∨ f = e₂ := by
    intro f hnaf hyf
    rcases (law.present_target_iff_of_fresh hby hby₂ f).mp hyf with hbf | rfl
    · exact Or.inl (((law.present_target_iff_of_fresh hab hab₁ f).mp hbf).resolve_left hnaf)
    · exact Or.inr rfl
  have hec_mem : ec = e₁ ∨ ec = e₂ :=
    hbetween hac_c.1 (hac_c.2.trans (Reach.ofStep hcy))
  have hec_eq : ec = e₂ := hec_mem.resolve_left fun hEq =>
    hne (law.step_target_eq_of_fresh hab hac hab₁ (hEq ▸ hac_c))
  have hed_mem : ed = e₁ ∨ ed = e₂ :=
    hbetween had_d.1 (had_d.2.trans (Reach.ofStep hdy))
  rcases hed_mem with rfl | rfl
  · exact Or.inl (law.step_target_eq_of_fresh had hab had_d hab₁)
  · exact Or.inr (law.step_target_eq_of_fresh had hac had_d (hec_eq ▸ hac_c))

end Intrinsic.System.Laws
