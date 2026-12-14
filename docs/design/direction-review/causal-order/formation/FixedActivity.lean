import GainOpening
import IndependentSupply

/-!
# FixedActivity: Fixed-Run Adjacent Activity Openings vs. Fresh-Run Unstartability

Separates holding realized values fixed across an adjacent cut (`FixedActivity`) from allowing a
fresh legal run on the earlier cut (`ActivityBeyond R a (fun _ => False)`). Note that the newly
added node `n` may simply be an independent zero-input origin, so opening alone does not imply
that `n` arises from interaction among previously realized facts:

- `FixedActivity R a` asserts the existence of a well-founded diagram `D`, a prerequisite-closed
  set `C` with a maximal node `n` and nonempty earlier cut `C \ {n}`, and a single fixed legal
  `R`-run `x` on `C` such that `a` can use values present in `x` on `C` yet cannot use values
  present in `x` on `C \ {n}` under any wiring. Here the proposed run `x` is held fixed inside the
  cut `C`, rather than re-solved on `C \ {n}`.
- `fixedActivity_of_interval` extracts a `FixedActivity R a` witness from any nonempty interval
  `A ⊆ B` along a fixed run `x` on `B` where `a` rises from unusable on `A` to usable on `B`,
  assuming `HasFiniteUse R a` for `a` alone.
- `ActivityBeyond.fixedActivity` shows that fresh-run pre-occurrence unstartability always yields
  a fixed-run witness, and `activityBeyond_iff_fixedActivity` shows that the two notions coincide
  under `Determinate R`.
- `fixedActivity_iff_rejected_seed` characterizes `FixedActivity R a` (under `HasFiniteUse R a`
  only—no finiteness is required on any other activity) as `Enabled (Possible R) a` together with
  some zero-input value `v` (`FewInputValue R 0 v`) whose constant tuple is rejected by `a`.
  This equivalence is purely existential over witnessing diagrams and runs: it does not guarantee
  that a given prior diagram can reach `a` or possesses permission to execute `a`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V M : Type u} {P : S → Type u} {R : Law P V} {a : S}

/-- Along a single fixed legal `R`-run `x` on a prerequisite-closed set `C` with maximal node `n`
and nonempty earlier cut `C \ {n}`, activity `a` can use values present in `x` on `C` yet cannot
use values present in `x` on `C \ {n}` under any wiring. -/
def FixedActivity (R : Law P V) (a : S) : Prop :=
  ∃ (N : Type u) (D : Diagram P N) (C : N → Prop) (n : N) (x : N → V),
    WellFounded D.Earlier ∧ D.Closed C ∧ Last D C n ∧ (∃ p, C p ∧ p ≠ n) ∧
    D.RunsOn R C x ∧ CanUseValues R a (Present x C) ∧
    ¬ CanUseValues R a (Present x (fun m => C m ∧ m ≠ n))

/-- Any nonempty closed interval `A ⊆ B` along a fixed legal run `x` on `B` where `a` rises from
unusable on `A` to usable on `B` yields an adjacent fixed-run opening `FixedActivity R a`,
requiring `HasFiniteUse R a` only for `a`. -/
theorem fixedActivity_of_interval {D : Diagram P M} (hw : WellFounded D.Earlier)
    {A B : M → Prop} (hA : D.Closed A) (hB : D.Closed B) (hAB : ∀ m, A m → B m)
    (hp : ∃ m, A m) (hf : HasFiniteUse R a) {x : M → V} (hx : D.RunsOn R B x)
    (hno : ¬ CanUseValues R a (Present x A)) (hyes : CanUseValues R a (Present x B)) :
    FixedActivity R a := by
  rcases exists_first_rise hw hA hB hAB (hf.fixed_basis hw hx A) hno hyes with
    ⟨C, n, hCB, hfg, hlast, hna⟩
  rcases hp with ⟨p, hpA⟩
  exact ⟨M, D, C, n, x, hw, hfg.closed, hlast,
    ⟨p, hfg.above p hpA, fun hEq => by cases hEq; exact hna hpA⟩,
    fun m hm => hx m (hCB m hm),
    hfg.holds,
    (hfg.without_last hlast hna).2.2⟩

/-- Fresh-run pre-occurrence unstartability `ActivityBeyond R a X` implies `FixedActivity R a`
by evaluating on a witnessing run `x` of the full diagram. -/
theorem ActivityBeyond.fixedActivity {X : V → Prop} (h : ActivityBeyond R a X) :
    FixedActivity R a := by
  rcases h with ⟨N, U, n, p, s, hw, ho, hno⟩
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨hmax, hpn, _, hfeas⟩
  rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, hok⟩
  refine ⟨N, U, fun _ => True, n, x, hw, fun _ _ _ => True.intro,
    ⟨True.intro, fun m _ => hmax m⟩, ⟨p, True.intro, hpn⟩, fun m _ => hx m,
    (canUseValues_present_iff R a x (fun _ => True)).mpr ⟨s, fun _ => True.intro, hok⟩, ?_⟩
  intro hcan
  rcases (canUseValues_present_iff R a x (fun m => True ∧ m ≠ n)).mp hcan with ⟨t, ht, htw⟩
  exact hno x (fun m _ => hx m) (fun i => x (t i))
    (fun i => Or.inr ⟨t i, (ht i).2, rfl⟩) htw

/-- Under a determinate law `R`, fresh-run unstartability without free values coincides with
fixed-run adjacent unstartability `FixedActivity R a`. -/
theorem activityBeyond_iff_fixedActivity (hd : Determinate R) :
    ActivityBeyond R a (fun _ => False) ↔ FixedActivity R a := by
  constructor
  · exact ActivityBeyond.fixedActivity
  · rintro ⟨N, D, C, n, x, hw, hC, hlast, hp, hx, hyes, hno⟩
    refine activityBeyond_of_last hw hC hlast hp ⟨x, hx, hyes⟩ fun y hy hcan => ?_
    have heq : ∀ m, C m ∧ m ≠ n → y m = x m :=
      runsOn_unique_of_determinate hw hd (closed_without_last hC hlast) hy (fun m hm => hx m hm.1)
    refine hno (hcan.mono fun v hv => ?_)
    cases hv with
    | inl hfalse => exact False.elim hfalse
    | inr hpres =>
      rcases hpres with ⟨m, hm, rfl⟩
      exact ⟨m, hm, (heq m hm).symm⟩

/-- Existential characterization of `FixedActivity R a` under `HasFiniteUse R a` alone (without
requiring finiteness on any other activity): `a` is enabled by `Possible R` and rejects the
constant tuple of some zero-input value `v`. This characterizes existence of *some* witnessing run
and cut, and does not imply that a given prior diagram can reach `a` or has permission to run `a`. -/
theorem fixedActivity_iff_rejected_seed (R : Law P V) (a : S) (hf : HasFiniteUse R a) :
    FixedActivity R a ↔ Enabled (Possible R) a ∧
      ∃ v, FewInputValue R 0 v ∧ ¬ ∃ w, R a (fun _ => v) w := by
  constructor
  · rintro ⟨N, D, C, n, x, hw, hC, hlast, ⟨p, hpC, hpn⟩, hx, hyes, hno⟩
    have hena : Enabled (Possible R) a :=
      (canUseValues_iff_enabled R a).mp
        (hyes.mono fun _ hv => present_reachable hw hC hx hv)
    have hC' : D.Closed (fun m => C m ∧ m ≠ n) := closed_without_last hC hlast
    have hleaf : ∃ q, (C q ∧ q ≠ n) ∧ (P (D.op q) → False) := by
      refine hw.induction
        (C := fun m => C m ∧ m ≠ n → ∃ q, (C q ∧ q ≠ n) ∧ (P (D.op q) → False))
        p ?_ ⟨hpC, hpn⟩
      intro m ih hm
      by_cases hne : Nonempty (P (D.op m))
      · let i := Classical.choice hne
        exact ih (D.src m i) ⟨i, rfl⟩ (hC' m hm i)
      · exact ⟨m, hm, fun i => hne ⟨i⟩⟩
    rcases hleaf with ⟨q, hq, hportless⟩
    refine ⟨hena, x q, ?_, fun hok => hno ?_⟩
    · exact (fewInputValue_zero_iff R (x q)).mpr
        ⟨D.op q, fun i => x (D.src q i), hportless, hx q hq.1⟩
    · exact (canUseValues_present_iff R a x (fun m => C m ∧ m ≠ n)).mpr
        ⟨fun _ => q, fun _ => hq, hok⟩
  · rintro ⟨hena, v, hfew, hrej⟩
    rcases (fewInputValue_zero_iff R v).mp hfew with ⟨d, g, hd, hR⟩
    have hg : g = fun i => False.elim (hd i) := funext fun i => False.elim (hd i)
    rw [hg] at hR
    let o : Certificate R := originCert hd hR
    have hA : (catalogue o).Closed (fun c => c = o) := by
      intro c hc i
      cases hc
      exact False.elim (hd i)
    have hB : (catalogue o).Closed (fun _ : Certificate R => True) := fun _ _ _ => True.intro
    have hx : (catalogue o).RunsOn R (fun _ : Certificate R => True) (fun c : Certificate R => c.1) :=
      fun c _ => catalogue_runs o c
    have hno : ¬ CanUseValues R a (Present (fun c : Certificate R => c.1) (fun c => c = o)) := by
      intro hcan
      rcases (canUseValues_present_iff R a (fun c : Certificate R => c.1) (fun c => c = o)).mp hcan with
        ⟨s, hs, hok⟩
      have harg : (fun i => (s i).1) = (fun _ => v) :=
        funext fun i => congrArg Sigma.fst (hs i)
      rw [harg] at hok
      exact hrej hok
    exact fixedActivity_of_interval (catalogue_wf o) hA hB (fun _ _ => True.intro)
      ⟨o, rfl⟩ hf hx hno (catalogue_canUse hena)

end Intrinsic.Formation
