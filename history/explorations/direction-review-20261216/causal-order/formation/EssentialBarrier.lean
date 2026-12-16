import Barrier

/-!
# EssentialBarrier: Equivalence Between Essential Openings Beyond `X` and Proper Barriers

This module generalizes the equivalence between essential openings and proper barriers on
the universal certificate diagram `catalogue o` to an arbitrary predicate `X : V → Prop`
of extra freely supplied replacement values:

- **Role of `X`:** `X v` marks values `v` that may be freely supplied as candidate
  replacements on the uniformly redirected port mask `W`, alongside values `y q` produced
  by any single earlier node `q ≠ n` in `U \ {n}`. Supplying `v` from `X` does *not*
  replace or relax the background wiring `b` on ports outside `W`, nor does it drop any
  formation constraint of `R` on `U \ {n}`. Downstream, instantiating `X` with values
  producible from zero-input (or uniform-input) origins excludes the illusion where a
  delayed zero-input node masquerades as an irreplaceable arrival.
- **`EssentialBeyond.properBarrierBeyond`:** lifts a witnessing run of an essential opening
  beyond `X` into `catalogue (f p)` via `lift_to_catalogue`; the image `Y` of `U \ {n}` is
  downward-closed and satisfies `BarrierStep`, hence lies inside `Barrier o a W fb`, while
  `f n` is excluded by testing `barrier_iff` against the canonical run `Sigma.fst`, and
  every valid run `z` on `Barrier o a W fb` restricts to a valid run on `Y` (and hence on
  `U \ {n}`), blocking every value in `X`.
- **`ProperBarrierBeyond.essentialBeyond`:** given a proper barrier `K := Barrier o a W b`
  that also blocks every value in `X` on all `R`-runs of `K`, applies `barrier_boundary`
  to obtain a first external certificate `c ∉ K` with all prerequisites in `K` and a
  realizing assignment `z` on `B := K ∪ {c}`, restricts `catalogue o` to `B`, and shows
  that `c` opens `a` while every valid run `y` of `U \ {n}` lifts to a valid run `g` on `K`
  blocking both `X` and every earlier node `q ≠ c` in `B`.
- **Specializing `X = fun _ => False`:** recovers `Essential.properBarrier`,
  `ProperBarrier.essential`, and `essential_iff_properBarrier` directly as corollaries via
  `essential_iff_beyond_empty`.
- **Scope:** for any formation law `R : Law P V` over arbitrary `S : Type u` and
  `P : S → Type u` (without finiteness, countability, determinacy, totality, or external
  history/observer assumptions), this universal catalogue reduction still quantifies over
  joint valid runs (`RunsOn`) rather than a single fixed history; it does *not* by itself
  claim fixed-history recoverability, finite reachability, or an effective decision
  procedure.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V : Type u} {P : S → Type u}

/-- Some opening `(U, n, p, a, fillInputs W b n)` with nonempty `n`-port mask `W` and
`n`-avoiding background wiring `b`, where under every valid `R`-run `y` of the earlier cut
`U \ {n}`, neither any extra freely supplied value `v` satisfying `X v` nor the value `y q`
of any single earlier node `q ≠ n` can make `a` accept on the `W`-masked ports while
keeping the background wiring `b` and past diagram constraints intact. -/
def EssentialBeyond (R : Law P V) (X : V → Prop) : Prop :=
  ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (W : P a → Prop) (b : P a → M),
    WellFounded U.Earlier ∧ (∃ i, W i) ∧ (∀ i, b i ≠ n) ∧
    OpensAfter U R n p a (fillInputs W b n) ∧
    ∀ y : M → V, U.RunsOn R (fun m => m ≠ n) y →
      ∀ v, (X v ∨ ∃ q, q ≠ n ∧ y q = v) → ¬ Accepts R a W (fun i => y (b i)) v

/-- A proper barrier `Barrier o a W b` on `catalogue o` whose valid `R`-runs additionally
prevent `a` from accepting any extra freely supplied value `v` satisfying `X v` on the
`W`-masked ports under the preserved background wiring `b`. -/
def ProperBarrierBeyond (R : Law P V) (X : V → Prop) : Prop :=
  ∃ (o : Certificate R) (a : S) (W : P a → Prop) (b : P a → Certificate R),
    (∃ i, W i) ∧ (∃ c, Barrier o a W b c) ∧ (∃ c, ¬ Barrier o a W b c) ∧
      ∀ z : Certificate R → V, (catalogue o).RunsOn R (Barrier o a W b) z →
        ∀ v, X v → ¬ Accepts R a W (fun i => z (b i)) v

/-- Shrinking the extra freely supplied value pool `X` preserves `EssentialBeyond`. -/
theorem EssentialBeyond.antitone {R : Law P V} {X Y : V → Prop}
    (h : EssentialBeyond R X) (hsub : ∀ v, Y v → X v) : EssentialBeyond R Y := by
  rcases h with ⟨M, U, n, p, a, W, b, hw, hW, hb, hopens, hno⟩
  refine ⟨M, U, n, p, a, W, b, hw, hW, hb, hopens, fun y hy v hv => ?_⟩
  cases hv with
  | inl hvY => exact hno y hy v (Or.inl (hsub v hvY))
  | inr hvq => exact hno y hy v (Or.inr hvq)

/-- Any essential opening beyond `X` is in particular an `Essential` opening (forgetting
the extra exclusion of `X` and retaining uniform single-node irreplaceability). -/
theorem EssentialBeyond.essential {R : Law P V} {X : V → Prop}
    (h : EssentialBeyond R X) : Essential R := by
  rcases h with ⟨M, U, n, p, a, W, b, hw, _, hb, hopens, hno⟩
  refine ⟨M, U, n, p, a, fillInputs W b n, hw, hopens, fun q hqn hprior => ?_⟩
  rcases hprior with ⟨y, hy, w, hw'⟩
  have harg : (fun i => y (Diagram.redirect (fillInputs W b n) n q i)) =
      fillInputs W (fun i => y (b i)) (y q) :=
    (congrArg (fun (u : P a → M) i => y (u i)) (redirect_fillInputs W b hb q)).trans
      (fillInputs_map W b q y)
  rw [harg] at hw'
  exact hno y hy (y q) (Or.inr ⟨q, hqn, rfl⟩) ⟨w, hw'⟩

/-- With no extra freely supplied values (`X = fun _ => False`), `EssentialBeyond R X`
coincides with `Essential R`. -/
theorem essential_iff_beyond_empty (R : Law P V) :
    Essential R ↔ EssentialBeyond R (fun _ => False) := by
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, hopens, hno⟩
    rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨_, hpn, hsi, _⟩
    rcases split_wiring s hpn hsi with ⟨W, b, hW, hb, hs⟩
    rw [hs] at hopens hno
    refine ⟨M, U, n, p, a, W, b, hw, hW, hb, hopens, ?_⟩
    rintro y hy v (hv | ⟨q, hqn, hqv⟩)
    · exact False.elim hv
    · rintro ⟨w, hw'⟩
      rw [← hqv] at hw'
      have harg : (fun i => y (Diagram.redirect (fillInputs W b n) n q i)) =
          fillInputs W (fun i => y (b i)) (y q) :=
        (congrArg (fun (u : P a → M) i => y (u i)) (redirect_fillInputs W b hb q)).trans
          (fillInputs_map W b q y)
      rw [← harg] at hw'
      exact hno q hqn ⟨y, hy, w, hw'⟩
  · exact EssentialBeyond.essential

/-- Any essential opening beyond `X` under `R` induces a `ProperBarrierBeyond R X` on the
universal certificate diagram `catalogue (f p)`. -/
theorem EssentialBeyond.properBarrierBeyond {R : Law P V} {X : V → Prop}
    (h : EssentialBeyond R X) : ProperBarrierBeyond R X := by
  rcases h with ⟨M, U, n, p, a, W, b, hw, hW, hb, hopens, hno⟩
  let s : P a → M := fillInputs W b n
  rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨hmax, hpn, _, hfeas⟩
  rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, w₀, hw₀⟩
  rcases lift_to_catalogue U hw hx with ⟨f, hfx, hf⟩
  let o : Certificate R := f p
  have hfo : U.Runs (catalogue o).incidence f := hf o
  let fb : P a → Certificate R := fun i => f (b i)
  let Y : Certificate R → Prop := fun c => ∃ m, m ≠ n ∧ f m = c
  have hruns : ∀ z : Certificate R → V, (catalogue o).RunsOn R Y z →
      U.RunsOn R (fun m => m ≠ n) (fun m => z (f m)) := by
    intro z hz m hmn
    have hfm :
        (⟨U.op m, fun k => f (U.src m k)⟩ : Σ t, P t → Certificate R) =
          ⟨(catalogue o).op (f m), (catalogue o).src (f m)⟩ :=
      hfo m
    exact (congrArg (fun u : Σ t, P t → Certificate R =>
        R u.1 (fun j => z (u.2 j)) (z (f m))) hfm).mpr
      (hz (f m) ⟨m, hmn, rfl⟩)
  have hY : ∀ d, Y d → BarrierStep o a W fb Y d := by
    rintro _ ⟨q, hqn, rfl⟩
    refine ⟨fun i => ⟨b i, hb i, rfl⟩, ?_, ?_⟩
    · have hfq :
          (⟨U.op q, fun k => f (U.src q k)⟩ : Σ t, P t → Certificate R) =
            ⟨(catalogue o).op (f q), (catalogue o).src (f q)⟩ :=
        hfo q
      let Q : (Σ t, P t → Certificate R) → Prop := fun u => ∀ j : P u.1, Y (u.2 j)
      have hQ : Q ⟨U.op q, fun k => f (U.src q k)⟩ := fun k =>
        ⟨U.src q k, fun hEq => hmax q ⟨k, hEq⟩, rfl⟩
      exact (congrArg Q hfq).mp hQ
    · intro z hz _ hacc
      exact hno (fun m => z (f m)) (hruns z hz) (z (f q)) (Or.inr ⟨q, hqn, rfl⟩) hacc
  refine ⟨o, a, W, fb, hW, ⟨f p, Y, hY, p, hpn, rfl⟩, ⟨f n, fun hbn => ?_⟩, ?_⟩
  · rcases (barrier_iff o a W fb (f n)).mp hbn with ⟨_, _, hblock⟩
    have harg : (fun i => x (s i)) = fillInputs W (fun i => (fb i).1) (f n).1 :=
      (funext fun i => (hfx (s i)).symm).trans
        (fillInputs_map W b n (fun m => (f m).1))
    rw [harg] at hw₀
    exact hblock Sigma.fst (fun d _ => catalogue_runs o d) (catalogue_runs o (f n)) ⟨w₀, hw₀⟩
  · intro z hzK v hvX hacc
    have hzY : (catalogue o).RunsOn R Y z := fun d hd => hzK d ⟨Y, hY, hd⟩
    exact hno (fun m => z (f m)) (hruns z hzY) v (Or.inl hvX) hacc

/-- Any `ProperBarrierBeyond R X` yields an essential opening beyond `X` under `R` on a
downward-closed restriction of `catalogue o`. -/
theorem ProperBarrierBeyond.essentialBeyond {R : Law P V} {X : V → Prop}
    (h : ProperBarrierBeyond R X) : EssentialBeyond R X := by
  rcases h with ⟨o, a, W, b, hW, hin, hout, hExtra⟩
  let K : Certificate R → Prop := Barrier o a W b
  let T : Diagram P (Certificate R) := catalogue o
  rcases barrier_boundary hin hout with ⟨hbK, c, hcNotK, hcSrc, z, hzRuns, hzAcc⟩
  rcases hin with ⟨p₀, hp₀K⟩
  let B : Certificate R → Prop := fun d => K d ∨ d = c
  have hBclosed : T.Closed B := by
    intro d hdB
    cases hdB with
    | inl hdK =>
      intro j
      exact Or.inl (barrier_closed o a W b d hdK j)
    | inr hEq =>
      cases hEq
      intro j
      exact Or.inl (hcSrc j)
  let n : {d : Certificate R // B d} := ⟨c, Or.inr rfl⟩
  let p : {d : Certificate R // B d} := ⟨p₀, Or.inl hp₀K⟩
  let U : Diagram P {d : Certificate R // B d} := T.restrict hBclosed n
  let b' : P a → {d : Certificate R // B d} := fun i => ⟨b i, Or.inl (hbK i)⟩
  let s : P a → {d : Certificate R // B d} := fillInputs W b' n
  have hwU : WellFounded U.Earlier := T.restrict_wf hBclosed n (catalogue_wf o)
  have hmax : ∀ m : {d : Certificate R // B d}, ¬ U.Earlier n m := by
    rintro ⟨d, hdB⟩
    cases hdB with
    | inl hdK =>
      rintro ⟨j, hj⟩
      exact hcNotK ((congrArg K (congrArg Subtype.val hj)).mp (barrier_closed o a W b d hdK j))
    | inr hEq =>
      cases hEq
      rintro ⟨j, hj⟩
      exact hcNotK ((congrArg K (congrArg Subtype.val hj)).mp (hcSrc j))
  have hpn : p ≠ n := fun hEq =>
    hcNotK ((congrArg K (congrArg Subtype.val hEq)).mp hp₀K)
  have hsi : ∃ i, s i = n := by
    rcases hW with ⟨i₀, hi₀⟩
    exact ⟨i₀, fillInputs_of_mem hi₀ b' n⟩
  have hfeas : (U.extend a s).Feasible R := by
    refine (U.extend_feasible_iff a s R).mpr ⟨fun m => z m.val, fun m => hzRuns m.val m.property, ?_⟩
    rcases hzAcc with ⟨w, hw⟩
    exact ⟨w, (congrArg (fun u => R a u w) (fillInputs_map W b' n (fun m => z m.val))).mpr hw⟩
  have hopens : OpensAfter U R n p a s :=
    (opensAfter_iff U R n p a s hwU).mpr ⟨hmax, hpn, hsi, hfeas⟩
  have hb'ne : ∀ i, b' i ≠ n := fun i hEq =>
    hcNotK ((congrArg K (congrArg Subtype.val hEq)).mp (hbK i))
  refine ⟨{d : Certificate R // B d}, U, n, p, a, W, b', hwU, hW, hb'ne, hopens, ?_⟩
  intro y hyRuns v hv hacc
  let g : Certificate R → V := fun d =>
    open Classical in if hd : K d then y ⟨d, Or.inl hd⟩ else z d
  have hg_eq : ∀ (d : Certificate R) (hdK : K d) (hdB : B d), g d = y ⟨d, hdB⟩ := by
    intro d hdK hdB
    unfold g
    rw [dif_pos hdK]
  have hgRuns : T.RunsOn R K g := by
    intro d hdK
    have hdn : (⟨d, Or.inl hdK⟩ : {d : Certificate R // B d}) ≠ n := fun hEq =>
      hcNotK ((congrArg K (congrArg Subtype.val hEq)).mp hdK)
    have hgd : g d = y ⟨d, Or.inl hdK⟩ := hg_eq d hdK (Or.inl hdK)
    have hgsrc : (fun j => g (T.src d j)) = fun j => y (U.src ⟨d, Or.inl hdK⟩ j) :=
      funext fun j => hg_eq (T.src d j) (barrier_closed o a W b d hdK j) (hBclosed d (Or.inl hdK) j)
    rw [hgsrc, hgd]
    exact hyRuns ⟨d, Or.inl hdK⟩ hdn
  have hgb : (fun i => y (b' i)) = fun i => g (b i) :=
    funext fun i => (hg_eq (b i) (hbK i) (Or.inl (hbK i))).symm
  rw [hgb] at hacc
  rcases hv with hvX | ⟨⟨q₀, hqB⟩, hqn, hqv⟩
  · exact hExtra g hgRuns v hvX hacc
  · have hqK : K q₀ := by
      cases hqB with
      | inl hk => exact hk
      | inr hEq =>
        cases hEq
        exact False.elim (hqn rfl)
    have hgq : g q₀ = v := (hg_eq q₀ hqK hqB).trans hqv
    rw [← hgq] at hacc
    rcases (barrier_iff o a W b q₀).mp hqK with ⟨_, _, hblock⟩
    exact hblock g hgRuns (hgRuns q₀ hqK) hacc

/-- Exact certificate-catalogue characterization of `EssentialBeyond R X`: an essential
opening beyond the extra freely supplied value pool `X` exists under `R` if and only if
`R` admits a `ProperBarrierBeyond R X` on its universal certificate catalogue. This
characterization quantifies over joint valid runs on the barrier and does not by itself
yield fixed-history recovery, finite reachability, or an algorithm. -/
theorem essentialBeyond_iff_properBarrierBeyond (R : Law P V) (X : V → Prop) :
    EssentialBeyond R X ↔ ProperBarrierBeyond R X :=
  ⟨EssentialBeyond.properBarrierBeyond, ProperBarrierBeyond.essentialBeyond⟩

private theorem properBarrier_iff_beyond_empty (R : Law P V) :
    ProperBarrier R ↔ ProperBarrierBeyond R (fun _ => False) := by
  constructor
  · rintro ⟨o, a, W, b, hW, hin, hout⟩
    exact ⟨o, a, W, b, hW, hin, hout, fun _ _ _ hv => False.elim hv⟩
  · rintro ⟨o, a, W, b, hW, hin, hout, _⟩
    exact ⟨o, a, W, b, hW, hin, hout⟩

/-- Any essential opening under `R` induces a `ProperBarrier R` on the universal
certificate diagram `catalogue (f p)`. -/
theorem Essential.properBarrier {R : Law P V} (h : Essential R) : ProperBarrier R :=
  (properBarrier_iff_beyond_empty R).mpr
    (EssentialBeyond.properBarrierBeyond ((essential_iff_beyond_empty R).mp h))

/-- Any `ProperBarrier R` yields an essential opening under `R` on a downward-closed
restriction of `catalogue o`. -/
theorem ProperBarrier.essential {R : Law P V} (h : ProperBarrier R) : Essential R :=
  EssentialBeyond.essential
    (ProperBarrierBeyond.essentialBeyond ((properBarrier_iff_beyond_empty R).mp h))

/-- Exact certificate-catalogue characterization of `Essential R`: an essential opening
(where no single earlier node can replace all reads of the last occurrence, even under
a fresh valid run of the earlier past) exists under `R` if and only if `R` admits a
`ProperBarrier R` on its universal certificate catalogue. -/
theorem essential_iff_properBarrier (R : Law P V) : Essential R ↔ ProperBarrier R :=
  ⟨Essential.properBarrier, ProperBarrier.essential⟩

end Intrinsic.Formation
