import Decision

/-! Exact memory versus a fixed experimental tolerance. The worst
future error is the chord length, even when the final reading is
scalar. Every tolerance permits a finite code with no accumulation
in the length of the suffix. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

open Dao.Core.Observation Dao.Core.Continuation Set

variable {g} {e a b : V} {P Q : End V}

theorem reading_error (aa : g.dot a a = 1) {W : End V} (w : g.Reach e W) (x y : V) :
    |g.dot a (W x) - g.dot a (W y)| ≤ ‖x-y‖ := by
  rw [abs_le]
  have d := g.cauchy_unit aa (W (x-y))
  have c := g.cauchy_unit aa (W (y-x))
  rw [w.turn.length,map_sub,map_sub] at d c
  rw [norm_sub_rev] at c
  constructor <;> linarith

theorem Basis3.worst (p : g.Basis3 e a b) (r : g.Reach e P) (s : g.Reach e Q) :
    IsGreatest {d | ∃ W, g.Reach e W ∧
      d = |g.reading a (W.comp P) - g.reading a (W.comp Q)|} ‖P a-Q a‖ := by
  constructor
  · by_cases z : P = Q
    · exact ⟨_,Turn.still.reach,by simp [z]⟩
    obtain ⟨W,t,x,y⟩ := p.separate r s z
    refine ⟨W,t,?_⟩
    rw [x,y,show ‖P a-Q a‖/2 - -‖P a-Q a‖/2 = ‖P a-Q a‖ by ring,abs_of_nonneg (norm_nonneg _)]
  · rintro _ ⟨W,w,rfl⟩
    exact reading_error p.aa w _ _

/-- Distinct real parameters give distinct directions in an open
semicircle. The archive cannot identify any two. -/
theorem Basis3.many (p : g.Basis3 e a b) :
    ∃ f : ℝ → End V, (∀ t, g.Reach e (f t)) ∧ Function.Injective f := by
  let z (t : ℝ) := a + t • b
  have one (t : ℝ) : g.dot a (z t) = 1 := by simp [z,p.aa,p.ab]
  have side (t : ℝ) : g.dot b (z t) = t := by simp [z,g.sym b a,p.ab,p.bb]
  have ze (t : ℝ) : g.dot (z t) e = 0 := by simp [z,g.sym a e,g.sym b e,p.ea,p.eb]
  have ne (t : ℝ) : z t ≠ 0 := by intro eq; have k := one t; simp [eq] at k
  choose f moves h using fun t => p.align (ze t) (ne t)
  refine ⟨f,moves,?_⟩
  intro t s eq
  have same : ‖z s‖ • z t = ‖z t‖ • z s := by
    obtain ⟨k,_,left,_⟩ := (moves t).turn.undo
    have d : f t (‖z s‖ • z t) = f t (‖z t‖ • z s) := by
      rw [map_smul,map_smul,h t,eq,h s,smul_comm]
    exact (left _).symm.trans ((congrArg k d).trans (left _))
  have len := congrArg (fun x => g.dot a x) same
  have scaled := congrArg (fun x => g.dot b x) same
  simp only [map_smul,smul_eq_mul,one,mul_one] at len
  simp only [map_smul,smul_eq_mul,side,len] at scaled
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (ne t)) scaled

theorem Basis3.unbounded (p : g.Basis3 e a b) {C : Type*} (q : End V → C)
    (ok : ∀ X Y, g.Reach e X → g.Reach e Y → q X = q Y → g.Agrees e (g.positive a) X Y) :
    ∃ t : ℝ → C, Function.Injective t := by
  obtain ⟨f,r,inj⟩ := p.many
  exact ⟨q ∘ f,fun {x y} d => inj ((p.exact (r x) (r y)).mp (ok _ _ (r x) (r y) d))⟩

theorem Basis3.no_finite_code (p : g.Basis3 e a b) {C : Type*} [Finite C] (q : End V → C) :
    ¬ExactSummary (after (g.follow e) (fun _ : Unit => g.positive a)) q := by
  intro h
  obtain ⟨t,inj⟩ := p.unbounded q fun X Y _ _ => (exactSummaryIffSame _ _ _).mp h X Y
  letI : Finite ℝ := Finite.of_injective t inj
  exact _root_.not_finite ℝ

theorem Basis3.approximate (p : g.Basis3 e a b) {ε : ℝ} (pos : 0 < ε) :
    ∃ (C : Set V) (_ : C.Finite) (encode : g.Action e → C),
      ∀ (P : g.Action e) W, g.Reach e W →
        |g.reading a (W.comp P.val) - g.dot a (W (encode P).val)| < ε := by
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos
    (by rw [Three.rank (show g.Three from ⟨_,_,_,p⟩)]; decide)
  obtain ⟨T,_,finite,net⟩ := (isCompact_sphere (0 : V) 1).finite_cover_balls pos
  have cover (P : g.Action e) : ∃ v : T, ‖P.val a - v.val‖ < ε := by
    have h : P.val a ∈ Metric.sphere (0:V) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,P.property.turn.length]
      have d := p.aa
      rw [g.square] at d
      nlinarith [norm_nonneg a]
    obtain ⟨y,k⟩ := mem_iUnion.mp (net h)
    obtain ⟨hy,close⟩ := mem_iUnion.mp k
    exact ⟨⟨y,hy⟩,by rw [Metric.mem_ball,dist_eq_norm] at close; exact close⟩
  choose encode tight using cover
  exact ⟨T,finite,encode,fun P W w => (reading_error p.aa w _ _).trans_lt (tight P)⟩

end
end Radar.Metric
