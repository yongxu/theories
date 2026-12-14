import GainOpening
import IndependentSupply

/-!
# ActivityOnset: Onset Conditions for First-Time Startability Under a Fixed Law

Under a fixed formation law `R : Law P V`, this module relates global startability of a target
activity `a : S` to `ActivityBeyond R a X` (an opening occurrence `n` before which `a` cannot
start under arbitrary independent per-port rewiring with free values in `X`):

- **`activityBeyond_of_supply`:** given a well-founded `R`-feasible diagram `D` on which `a`
  cannot yet start (`¬ CanUseOn D R a (fun _ => True)`), a supply property `hs` allowing any
  `R`-run of `D` to be replaced by an `R`-run whose present values cover both `X` and the
  previous run's present values (not necessarily preserving values node-by-node), `HasFiniteUse R a`,
  and `Enabled (Possible R) a`, some well-founded diagram witnesses `ActivityBeyond R a X`. The
  proof restricts to a closed subset of `D.beside (catalogue o)` (which has no cross-diagram
  edges); the returned existential preserves no embedding of `D` and does not guarantee that this
  continuation is obtainable on `D`.
- **`ActivityBeyond.necessary_onset`:** extracts the necessary onset conditions from
  `ActivityBeyond R a X`: `a` is enabled (`Enabled (Possible R) a`), `X` alone cannot start `a`
  (`¬ CanUseValues R a X`), and there exists a well-founded `R`-feasible diagram on which `a`
  cannot start (the restricted earlier cut `U \ {n}`).
- **`activityBeyond_empty_iff`:** for `X = fun _ => False` under `HasFiniteUse R a`, characterizes
  `ActivityBeyond R a (fun _ => False)` exactly by `Enabled (Possible R) a` together with the
  existence of a well-founded `R`-feasible diagram on which `a` cannot start.
- **`RealizesPool` and `activityBeyond_iff_of_realizesPool`:** when `X` is realized as the full
  value pool of a well-founded diagram `U` (every `v ∈ X` appears in some fixed run `x`, and
  every value of every run `y` of `U` lies in `X`), under `HasFiniteUse R a` we obtain
  `ActivityBeyond R a X ↔ Enabled (Possible R) a ∧ ¬ CanUseValues R a X`.

Scope and caveats:
- All statements hold for a fixed formation law `R : Law P V`.
- `HasFiniteUse R a` and `RealizesPool R X` are used as sufficient hypotheses (no necessity is
  claimed); `RealizesPool R X` is strong and implies `X` is nonempty (via `U.root`).
- In `activityBeyond_of_supply`, `D.beside (catalogue o)` has no cross-diagram edges and its
  closed-subset restriction serves strictly as an existential witness; `ActivityBeyond R a X`
  preserves no embedding of `D` and does not guarantee that this continuation or the full
  certificate catalogue is obtainable on `D` in practice.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S M V : Type u} {P : S → Type u} {R : Law P V} {D : Diagram P M}
  {a : S} {X : V → Prop}

/-- A value pool `X : V → Prop` is realized by a well-founded diagram `U` under `R` when `U` has
a legal run `x` exhibiting every value in `X`, and every value produced by any legal run `y` of
`U` stays within `X`. This is a strong sufficient condition (implies `X` is nonempty via `U.root`);
no necessity is claimed. -/
def RealizesPool (R : Law P V) (X : V → Prop) : Prop :=
  ∃ (N : Type u) (U : Diagram P N) (x : N → V), WellFounded U.Earlier ∧ U.Runs R x ∧
    (∀ v, X v → Present x (fun _ => True) v) ∧ (∀ y, U.Runs R y → ∀ m, X (y m))

/-- Sufficient onset condition for `ActivityBeyond R a X` under a fixed law `R`: if `a` has
finite use (`HasFiniteUse R a`) and is enabled (`Enabled (Possible R) a`), and `D` is a
well-founded `R`-feasible diagram where `a` cannot yet start while any run of `D` can be
re-run on `D` to cover both `X` and its previously present values, then some well-founded
diagram witnesses `ActivityBeyond R a X`. The proof restricts to a closed subset of
`D.beside (catalogue o)` (no cross-diagram edges) purely as an existential witness; the returned
`ActivityBeyond` proposition preserves no embedding of `D` and does not guarantee that this
continuation is obtainable on `D`. -/
theorem activityBeyond_of_supply (hf : HasFiniteUse R a) (ha : Enabled (Possible R) a)
    (hw : WellFounded D.Earlier) (hfeas : D.Feasible R)
    (hno : ¬ CanUseOn D R a (fun _ => True))
    (hs : ∀ x, D.Runs R x → ∃ y, D.Runs R y ∧
      ∀ v, X v ∨ Present x (fun _ => True) v → Present y (fun _ => True) v) :
    ActivityBeyond R a X := by
  rcases hfeas with ⟨x, hx⟩
  rcases D.unfolds_iff.mpr hw with ⟨t, ht⟩
  rcases certificate_of_builds (D.runs_builds ht hx D.root) with ⟨o, _⟩
  let E : Diagram P (Certificate R) := catalogue o
  let T : Diagram P (Sum M (Certificate R)) := D.beside E
  have hB : T.Closed (fun _ => True) := fun _ _ _ => True.intro
  have hyes : CanUseOn T R a (fun _ => True) :=
    ⟨Sum.elim x Sigma.fst,
      fun m _ => Diagram.beside_runs hx (catalogue_runs o) m,
      CanUseValues.mono (catalogue_canUse (R := R) ha) (by
        rintro v ⟨c, _, rfl⟩
        exact ⟨Sum.inr c, True.intro, rfl⟩)⟩
  exact activityBeyond_of_interval
    (Diagram.beside_wf hw (catalogue_wf o))
    (Diagram.beside_closed D E)
    hB
    (fun _ _ => True.intro)
    ⟨Sum.inl D.root, True.intro⟩
    hf
    (fun h => hno ((beside_left_iff D E R a).mp h))
    hyes
    (fun _ _ hleft _ _ hy => beside_supply hs hleft hy)

/-- Necessary onset conditions extracted from `ActivityBeyond R a X`: activity `a` is enabled
under `Possible R`, cannot start from values in `X` alone, and admits a well-founded
`R`-feasible diagram (the restricted earlier cut `U \ {n}`) on which `a` cannot start. -/
theorem ActivityBeyond.necessary_onset (h : ActivityBeyond R a X) :
    Enabled (Possible R) a ∧ ¬ CanUseValues R a X ∧
    ∃ (N : Type u) (U : Diagram P N), WellFounded U.Earlier ∧ U.Feasible R ∧
      ¬ CanUseOn U R a (fun _ => True) := by
  rcases h with ⟨N, U, n, p, s, hw, ho, hno⟩
  rcases (opensAfter_iff U R n p a s hw).mp ho with ⟨hmax, hpn, _, hfeas⟩
  rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hx, hok⟩
  have hxAll : U.RunsOn R (fun _ => True) x := fun m _ => hx m
  have hUclosed : U.Closed (fun _ => True) := fun _ _ _ => True.intro
  have hcan : CanUseValues R a (Present x (fun _ => True)) :=
    (canUseValues_present_iff R a x (fun _ => True)).mpr ⟨s, fun _ => True.intro, hok⟩
  have hen : Enabled (Possible R) a :=
    (canUseValues_iff_enabled R a).mp
      (CanUseValues.mono hcan (fun _ hv => present_reachable hw hUclosed hxAll hv))
  have hnot : ¬ CanUseValues R a X := by
    intro hX
    have hpres : CanUseValues R a (Present (fun v : V => v) X) :=
      CanUseValues.mono hX (fun v hv => ⟨v, hv, rfl⟩)
    rcases (canUseValues_present_iff R a (fun v : V => v) X).mp hpres with ⟨g, hg, hRg⟩
    exact hno x (fun m _ => hx m) g (fun i => Or.inl (hg i)) hRg
  let A : N → Prop := fun m => m ≠ n
  have hA : U.Closed A := fun m _ i hEq => hmax m ⟨i, hEq⟩
  let r : {m : N // A m} := ⟨p, hpn⟩
  let U' : Diagram P {m : N // A m} := U.restrict hA r
  have hno' : ¬ CanUseOn U' R a (fun _ => True) := by
    rintro ⟨y, hy, huse⟩
    rcases (canUseValues_present_iff R a y (fun _ => True)).mp huse with ⟨s', _, hok'⟩
    let y' : N → V := fun q =>
      open Classical in if hq : A q then y ⟨q, hq⟩ else y r
    have hy'_eq : ∀ q (hq : A q), y' q = y ⟨q, hq⟩ := by
      intro q hq
      unfold y'
      rw [dif_pos hq]
    have hy' : U.RunsOn R A y' := by
      intro q hq
      have hsrc : (fun i => y' (U.src q i)) = fun i => y ⟨U.src q i, hA q hq i⟩ :=
        funext fun i => hy'_eq (U.src q i) (hA q hq i)
      rw [hsrc, hy'_eq q hq]
      exact hy ⟨q, hq⟩ True.intro
    exact hno y' hy' (fun i => y (s' i))
      (fun i => Or.inr ⟨(s' i).val, (s' i).property, hy'_eq (s' i).val (s' i).property⟩)
      hok'
  exact ⟨hen, hnot, {m : N // A m}, U', U.restrict_wf hA r hw,
    (U.restrict_feasible_iff hA r R).mpr ⟨x, fun m _ => hx m⟩, hno'⟩

/-- Under the sufficient hypothesis `HasFiniteUse R a` (no necessity is claimed) for a fixed
law `R`, `ActivityBeyond R a (fun _ => False)` holds if and only if `a` is enabled and some
well-founded `R`-feasible diagram cannot yet start `a`. -/
theorem activityBeyond_empty_iff (R : Law P V) (a : S) (hf : HasFiniteUse R a) :
    ActivityBeyond R a (fun _ => False) ↔ Enabled (Possible R) a ∧
      ∃ (N : Type u) (U : Diagram P N), WellFounded U.Earlier ∧ U.Feasible R ∧
        ¬ CanUseOn U R a (fun _ => True) := by
  constructor
  · intro h
    rcases h.necessary_onset with ⟨hen, _, hex⟩
    exact ⟨hen, hex⟩
  · rintro ⟨hen, N, U, hw, hfeas, hno⟩
    refine activityBeyond_of_supply hf hen hw hfeas hno ?_
    intro x hx
    refine ⟨x, hx, fun v hv => ?_⟩
    rcases hv with hfalse | hpres
    · exact False.elim hfalse
    · exact hpres

/-- Under the sufficient hypotheses `HasFiniteUse R a` and `RealizesPool R X` (no necessity is
claimed) for a fixed law `R`, `ActivityBeyond R a X` holds if and only if `a` is enabled and
cannot start from `X` alone. -/
theorem activityBeyond_iff_of_realizesPool (hf : HasFiniteUse R a) (hp : RealizesPool R X) :
    ActivityBeyond R a X ↔ Enabled (Possible R) a ∧ ¬ CanUseValues R a X := by
  constructor
  · intro h
    rcases h.necessary_onset with ⟨hen, hnot, _⟩
    exact ⟨hen, hnot⟩
  · rintro ⟨hen, hnot⟩
    rcases hp with ⟨N, U, x, hw, hx, hcov, hsub⟩
    have hno : ¬ CanUseOn U R a (fun _ => True) := by
      rintro ⟨y, hy, huse⟩
      have hyRuns : U.Runs R y := fun m => hy m True.intro
      exact hnot (CanUseValues.mono huse (by
        rintro v ⟨m, _, rfl⟩
        exact hsub y hyRuns m))
    have hs : ∀ y, U.Runs R y → ∃ z, U.Runs R z ∧
        ∀ v, X v ∨ Present y (fun _ => True) v → Present z (fun _ => True) v := by
      intro y hy
      refine ⟨x, hx, fun v hv => ?_⟩
      rcases hv with hvX | ⟨m, _, rfl⟩
      · exact hcov v hvX
      · exact hcov (y m) (hsub y hy m)
    exact activityBeyond_of_supply hf hen hw ⟨x, hx⟩ hno hs

end Intrinsic.Formation
