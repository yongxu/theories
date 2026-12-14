import Interpolate

/-! The readings need only certify one difference on a finite
set of transverse unit inputs, with some strictly positive tolerance.
There is no bound on how many directions an apparatus may affect. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

open Dao.Core.Continuation

def FiniteTest (side : V → Prop) (Moves : End V → Prop) :=
  ∃ ask : End V → Prop,
    (∀ P Q R S, Moves P → Moves Q → Moves R → Moves S →
      (∀ x, R (P x) = Q (R x)) → (ask (S.comp P) ↔ ask (S.comp Q))) ∧
    ∃ (P : End V) (F : Finset V) (δ : ℝ), Moves P ∧ 0 < δ ∧
      (∀ x ∈ F, side x ∧ ‖x‖ = 1) ∧
      ∀ Q, Moves Q → (∀ x ∈ F, ‖Q x - P x‖ < δ) → ¬(ask Q ↔ ask LinearMap.id)

def CanTell (g : Metric V) (e : V) := FiniteTest (fun x => g.dot e x = 0)

def FreeEnd (g : Metric V) (e : V) (P : End V) := ∃ f : g.Frame e, f.atTime 1 = P

theorem Reach.free (r : g.Reach e P) : g.FreeEnd e P := by
  obtain ⟨f,_,_,_,p⟩ := r
  exact ⟨f,p⟩

theorem CanTell.necessary {Moves : End V → Prop} (k : g.CanTell e Moves) (ne : e ≠ 0)
    (contains : ∀ P, g.Reach e P → Moves P)
    (valid : ∀ P, Moves P → g.FreeEnd e P) : g.Three := by
  obtain ⟨ask,u,P,F,δ,t,d,_,w⟩ := k
  have blind : g.Forgets e ask := by
    intro p q i j r a m
    exact one_more.mpr (fun S s =>
      u p q r S (contains _ i) (contains _ j) (contains _ a) (contains _ s) m)
  obtain ⟨f,h⟩ := valid P t
  obtain ⟨Q,q,m⟩ := interpolate f F
  rw [h] at m
  have diff := w Q (contains Q q) (by intro x i; simpa [m x i] using d)
  exact remembers_three ⟨e,ask,ne,blind,Q,q,diff⟩

theorem FreeEnd.finite [FiniteDimensional ℝ V] (k : g.FreeEnd e P) : g.Reach e P := by
  obtain ⟨f,h⟩ := k
  exact ⟨f,⊤,inferInstance,fun _ _ => Submodule.mem_top,h⟩

theorem Basis3.can_tell (p : g.Basis3 e a b) {Moves : End V → Prop}
    (contains : ∀ P, g.Reach e P → Moves P)
    (valid : ∀ P, Moves P → g.FreeEnd e P) : g.CanTell e Moves := by
  classical
  have tri : g.Three := ⟨e,a,b,p⟩
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by rw [tri.rank]; decide)
  let ask := fun T : End V => T a = a
  have unit : ‖a‖ = 1 := by
    have v := p.aa
    rw [g.square] at v
    nlinarith [norm_nonneg a]
  refine ⟨ask,?_,g.pair a b,{a},1,contains _ p.moves.1.reach,zero_lt_one,
    by simpa using And.intro p.ea unit,?_⟩
  · intro P Q R S i j k m z
    exact one_more.mp
      (p.forgets ask (valid _ i).finite (valid _ j).finite (valid _ k).finite z)
      S (valid _ m).finite
  · intro Q _ r v
    have eq : Q a = a := v.mpr rfl
    have l := r a (Finset.mem_singleton_self a)
    have neg : g.pair a b a = -a := by
      rw [pair,LinearMap.comp_apply,g.reversed p.aa,map_neg,
        g.fixed ((g.sym _ _).trans p.ab : g.dot b a = 0)]
    rw [eq,neg,sub_neg_eq_add,← two_smul ℝ,norm_smul,unit] at l
    norm_num at l

end
end Radar.Metric
