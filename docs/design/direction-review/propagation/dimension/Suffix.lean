import Memory

/-! Use the same Boolean question, arbitrary finite words, and
reachable code representatives. Pin down the exact tolerance needed
by any proposed code, including the equality case. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

def score (e a : V) (P : g.Action e) (w : List (g.Action e)) : ℝ :=
  g.reading a (w.foldl (g.follow e) P.val)

def Resolves {C : Type*} (e a : V) (q : g.Action e → C) (ε : ℝ) :=
  ∃ decode : C → List (g.Action e) → Prop, ∀ P w, ε ≤ |g.score e a P w| →
    (decode (q P) w ↔ 0 < g.score e a P w)

variable {g} {e a b : V}

theorem word_effect (w : List (g.Action e)) :
    ∃ W, g.Reach e W ∧ ∀ P, w.foldl (g.follow e) P = W.comp P := by
  induction w with
  | nil => exact ⟨_,Turn.still.reach,fun _ => rfl⟩
  | cons u w ih =>
    obtain ⟨W,p,h⟩ := ih
    exact ⟨_,(p.turn.product u.property.turn).reach,fun P => h (u.val.comp P)⟩

theorem Basis3.suffix_bound (p : g.Basis3 e a b) (P Q : g.Action e)
    (w : List (g.Action e)) : |g.score e a P w - g.score e a Q w| ≤ ‖P.val a-Q.val a‖ := by
  obtain ⟨W,r,h⟩ := word_effect w
  rw [score,score,h,h]
  exact (p.worst P.property Q.property).2 ⟨W,r,rfl⟩

/-- For ε > 0 labels on opposite sides of the forbidden band must
differ. At chord 2ε the extremal word attains both endpoints. -/
theorem Basis3.margin_iff (p : g.Basis3 e a b) {C : Type*} (q : g.Action e → C)
    {ε : ℝ} (pos : 0 < ε) :
    g.Resolves e a q ε ↔ ∀ P Q, q P = q Q → ‖P.val a-Q.val a‖ < 2*ε := by
  constructor
  · rintro ⟨decode,ok⟩ P Q same
    by_contra! h
    have ne : P.val ≠ Q.val := by
      intro eq
      rw [eq,sub_self,norm_zero] at h
      linarith
    obtain ⟨W,r,k,l⟩ := p.separate P.property Q.property ne
    let w : List (g.Action e) := [⟨W,r⟩]
    have hi : ε ≤ g.score e a P w := by
      change ε ≤ g.reading a (W.comp P.val)
      rw [k]; linarith
    have lo : g.score e a Q w ≤ -ε := by
      change g.reading a (W.comp Q.val) ≤ -ε
      rw [l]; linarith
    have one := (ok P w (hi.trans (le_abs_self _))).mpr (pos.trans_le hi)
    rw [same] at one
    have two := (ok Q w (by linarith [neg_le_abs (g.score e a Q w)])).mp one
    linarith
  · intro small
    refine ⟨fun c w => ∃ P, q P = c ∧ ε ≤ g.score e a P w,fun P w gap => ⟨?_,?_⟩⟩
    · rintro ⟨Q,d,big⟩
      by_contra! h
      rw [abs_of_nonpos h] at gap
      have less := (le_abs_self _).trans_lt ((p.suffix_bound Q P w).trans_lt (small Q P d))
      linarith
    · intro h
      exact ⟨P,rfl,by rwa [abs_of_pos h] at gap⟩

theorem Basis3.finite_archive (p : g.Basis3 e a b) {ε : ℝ} (pos : 0 < ε) :
    ∃ (C : Set V) (_ : C.Finite) (code : g.Action e → C) (read : C → g.Action e),
      ∀ P w, |g.score e a P w - g.score e a (read (code P)) w| < ε ∧
        (ε ≤ |g.score e a P w| →
          (0 < g.score e a (read (code P)) w ↔ 0 < g.score e a P w)) := by
  classical
  obtain ⟨C,fin,q,close⟩ := p.approximate (half_pos pos)
  let read (c : C) : g.Action e :=
    if h : ∃ P, q P = c then h.choose else ⟨_,Turn.still.reach⟩
  have back (P : g.Action e) : q (read (q P)) = q P := by
    have h : ∃ R, q R = q P := ⟨_,rfl⟩
    simp only [read,dif_pos h,h.choose_spec]
  refine ⟨C,fin,q,read,fun P w => ?_⟩
  let Q := read (q P)
  have bound : |g.score e a P w - g.score e a Q w| < ε := by
    obtain ⟨W,r,h⟩ := word_effect w
    have u := close P W r
    have v := close Q W r
    rw [show q Q = q P from back P] at v
    rw [abs_lt] at u v
    rw [score,score,h,h,abs_lt]
    constructor <;> linarith
  refine ⟨bound,fun gap => ?_⟩
  rw [abs_lt] at bound
  change 0 < g.score e a Q w ↔ _
  rcases le_or_gt 0 (g.score e a P w) with h|h
  · rw [abs_of_nonneg h] at gap
    constructor <;> intro <;> linarith
  · rw [abs_of_neg h] at gap
    constructor <;> intro <;> linarith

end
end Radar.Metric
