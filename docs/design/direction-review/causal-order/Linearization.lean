import Paths
import Presentation

set_option autoImplicit false

namespace Intrinsic.System

universe u v

namespace Presentation

variable {S : Type u} {E : Type v} {D : System S}

/-- Step-by-step readout of the actual freshly added events along a finite path `p : D.Path x t`. -/
def Reads (P : Presentation D E) : ∀ {x t : S}, D.Path x t → List E → Prop
  | _, _, .nil _, [] => True
  | x, _, .cons (z := z) _ tail, e :: r => ¬ P.seen x e ∧ P.seen z e ∧ Reads P tail r
  | _, _, .nil _, _ :: _ => False
  | _, _, .cons _ _, [] => False

/-- Every finite path in `D` reads out some list of freshly added events. -/
theorem exists_reads (P : Presentation D E) {x t : S} (p : D.Path x t) :
    ∃ w : List E, P.Reads p w := by
  induction p with
  | nil _ => exact ⟨[], trivial⟩
  | cons hs _ ih =>
    rcases (P.step_iff _ _).mp hs with ⟨e, hnxe, hz⟩
    rcases ih with ⟨r, hr⟩
    exact ⟨e :: r, hnxe, (hz e).mpr (Or.inr rfl), hr⟩

/-- The list of freshly added events read out along a finite path is unique. -/
theorem reads_unique (P : Presentation D E) {x t : S} {p : D.Path x t} {v w : List E}
    (hv : P.Reads p v) (hw : P.Reads p w) : v = w := by
  induction p generalizing v w with
  | nil _ =>
    cases v with
    | nil =>
      cases w with
      | nil => rfl
      | cons _ _ => exact False.elim hw
    | cons _ _ => exact False.elim hv
  | cons hs _ ih =>
    cases v with
    | nil => exact False.elim hv
    | cons e₁ r₁ =>
      cases w with
      | nil => exact False.elim hw
      | cons e₂ r₂ =>
        rcases hv with ⟨hn₁, hz₁, hr₁⟩
        rcases hw with ⟨hn₂, hz₂, hr₂⟩
        have he : e₁ = e₂ :=
          (((P.seen_step_iff hs hn₁ hz₁ e₂).mp hz₂).resolve_left hn₂).symm
        rw [he, ih hr₁ hr₂]

/-- Every finite path in `D` reads out a unique list of freshly added events. -/
theorem exists_unique_reads (P : Presentation D E) {x t : S} (p : D.Path x t) :
    ∃ w : List E, P.Reads p w ∧ ∀ v : List E, P.Reads p v → v = w :=
  let ⟨w, hw⟩ := P.exists_reads p
  ⟨w, hw, fun _ hv => P.reads_unique hv hw⟩

private theorem reads_forward (P : Presentation D E) :
    ∀ {x t : S} {p : D.Path x t} {w : List E}, P.Reads p w →
      D.Reach x t ∧ w.Nodup ∧
      (∀ e, e ∈ w ↔ P.seen t e ∧ ¬ P.seen x e) ∧
      w.Pairwise (fun e f => ¬ P.net.prec f e)
  | x, _, .nil _, [], _ =>
      ⟨Reach.refl x, List.nodup_nil,
        fun _ => ⟨(fun h => nomatch h), fun ⟨h1, h2⟩ => False.elim (h2 h1)⟩,
        List.Pairwise.nil⟩
  | _, _, .nil _, _ :: _, hp => False.elim hp
  | _, _, .cons _ _, [], hp => False.elim hp
  | x, t, .cons (z := z) hxz _, e :: r, hp => by
      rcases hp with ⟨hnxe, hze, hr⟩
      rcases reads_forward P hr with ⟨hzt, hr_nodup, hr_mem, hr_pw⟩
      have hz_iff := P.seen_step_iff hxz hnxe hze
      refine ⟨(Reach.ofStep hxz).trans hzt, ?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun he => ((hr_mem e).mp he).2 hze, hr_nodup⟩
      · intro f
        constructor
        · intro hf
          rcases List.mem_cons.mp hf with rfl | hfr
          · exact ⟨(P.reach_iff z t).mp hzt _ hze, hnxe⟩
          · rcases (hr_mem f).mp hfr with ⟨htf, hnzf⟩
            exact ⟨htf, fun hxf => hnzf ((hz_iff f).mpr (Or.inl hxf))⟩
        · rintro ⟨htf, hnxf⟩
          by_cases hfe : f = e
          · exact List.mem_cons.mpr (Or.inl hfe)
          · refine List.mem_cons.mpr (Or.inr ((hr_mem f).mpr ⟨htf, fun hzf => ?_⟩))
            exact ((hz_iff f).mp hzf).elim hnxf hfe
      · refine List.pairwise_cons.mpr ⟨fun f hfr hfe => ?_, hr_pw⟩
        exact ((hr_mem f).mp hfr).2 (P.down z hfe hze)

private theorem reads_backward (P : Presentation D E) {t : S} :
    ∀ (w : List E) {x : S},
      D.Reach x t →
      w.Nodup →
      (∀ e, e ∈ w ↔ P.seen t e ∧ ¬ P.seen x e) →
      w.Pairwise (fun e f => ¬ P.net.prec f e) →
      ∃ p : D.Path x t, P.Reads p w
  | [], x, hxt, _, hmem, _ => by
      have hEq : x = t := P.ext fun e =>
        ⟨(P.reach_iff x t).mp hxt e, fun hte =>
          Classical.byContradiction fun hnxe => nomatch (hmem e).mpr ⟨hte, hnxe⟩⟩
      subst hEq
      exact ⟨.nil x, trivial⟩
  | e :: r, x, hxt, hnodup, hmem, hpw => by
      rcases List.nodup_cons.mp hnodup with ⟨her, hr_nodup⟩
      rcases List.pairwise_cons.mp hpw with ⟨he_pw, hr_pw⟩
      rcases (hmem e).mp (List.mem_cons.mpr (Or.inl rfl)) with ⟨hte, hnxe⟩
      have hsub : ∀ f, P.seen x f → P.seen t f := (P.reach_iff x t).mp hxt
      have hready : Ready P.net (P.seen x) e := by
        refine ⟨hnxe, fun p hpe => Classical.byContradiction fun hnxp => ?_⟩
        have htp : P.seen t p := P.down t hpe hte
        rcases List.mem_cons.mp ((hmem p).mpr ⟨htp, hnxp⟩) with rfl | hpr
        · exact P.net.precIrrefl p hpe
        · exact he_pw p hpr hpe
      rcases P.advance_within hsub hte hready with ⟨z, hxz, hz⟩
      have hze : P.seen z e := (hz e).mpr (Or.inr rfl)
      have hzt : D.Reach z t := (P.reach_iff z t).mpr fun f hzf =>
        ((hz f).mp hzf).elim (hsub f) (fun hEq => hEq ▸ hte)
      have hr_mem : ∀ f, f ∈ r ↔ P.seen t f ∧ ¬ P.seen z f := by
        intro f
        constructor
        · intro hfr
          rcases (hmem f).mp (List.mem_cons.mpr (Or.inr hfr)) with ⟨htf, hnxf⟩
          exact ⟨htf, fun hzf => ((hz f).mp hzf).elim hnxf fun hfe => her (hfe ▸ hfr)⟩
        · rintro ⟨htf, hnzf⟩
          have hnxf : ¬ P.seen x f := fun hxf => hnzf ((hz f).mpr (Or.inl hxf))
          have hfe : f ≠ e := fun hEq => hnzf ((hz f).mpr (Or.inr hEq))
          exact (List.mem_cons.mp ((hmem f).mpr ⟨htf, hnxf⟩)).resolve_left hfe
      rcases reads_backward P r hzt hr_nodup hr_mem hr_pw with ⟨tail, htail⟩
      exact ⟨.cons hxz tail, hnxe, hze, htail⟩

/-- An event list `w` is read out by some actual path from `x` to `t` iff `x ≤ t`, `w` has no
duplicates, `w` lists exactly the events present at `t` but not at `x`, and no causal predecessor
appears after its successor in `w`. -/
theorem linearization_iff (P : Presentation D E) {x t : S} (w : List E) :
    (∃ p : D.Path x t, P.Reads p w) ↔
      D.Reach x t ∧ w.Nodup ∧
      (∀ e, e ∈ w ↔ P.seen t e ∧ ¬ P.seen x e) ∧
      w.Pairwise (fun e f => ¬ P.net.prec f e) :=
  ⟨fun ⟨_, hp⟩ => reads_forward P hp,
   fun ⟨hxt, hnodup, hmem, hpw⟩ => reads_backward P w hxt hnodup hmem hpw⟩

/-- Two actual paths from the same start state reach the same endpoint iff their readouts
contain the same events. -/
theorem eq_end_iff_mem_reads (P : Presentation D E) {x y z : S}
    {p : D.Path x y} {q : D.Path x z} {v w : List E}
    (hp : P.Reads p v) (hq : P.Reads q w) :
    y = z ↔ ∀ e, e ∈ v ↔ e ∈ w := by
  rcases (P.linearization_iff v).mp ⟨p, hp⟩ with ⟨hxy, _, hv, _⟩
  rcases (P.linearization_iff w).mp ⟨q, hq⟩ with ⟨hxz, _, hw, _⟩
  constructor
  · rintro rfl e
    rw [hv e, hw e]
  · intro hvw
    refine P.ext fun e => ?_
    by_cases hxe : P.seen x e
    · exact ⟨fun _ => (P.reach_iff x z).mp hxz e hxe, fun _ => (P.reach_iff x y).mp hxy e hxe⟩
    · exact ⟨fun hye => ((hw e).mp ((hvw e).mp ((hv e).mpr ⟨hye, hxe⟩))).1,
        fun hze => ((hv e).mp ((hvw e).mpr ((hw e).mpr ⟨hze, hxe⟩))).1⟩

end Presentation

end Intrinsic.System
