import Essential

/-!
# EssentialValues: Pure Value-Level Generation Criterion for Fixed-Run Essentiality

Characterizes `FixedEssential R` — existence of a well-founded past diagram with a last
occurrence `n` opening a step `a` whose single fixed run `x` blocks every single-source
redirection of `n` to any earlier node `q ≠ n` — purely in terms of `R`'s own inductively
generated reachable values, without presupposing finite ports, finite outputs, inhabited
value carriers, or any external diagram:

- `avoiding R G` restricts `R` to local steps whose output fails `G`.
- `ValueCrossing R` asserts the existence of a target activity `a`, a nonempty subset of
  ports `W`, and a background tuple `b` whose entries are all reachable under
  `avoiding R (Accepts R a W b)`, together with some `R`-reachable value `v` accepted by
  `a` in that background.
- `exists_avoiding_step` extracts, from any `R`-reachable value satisfying `G`, a single
  `R`-step producing a `G`-value from inputs all reachable under `avoiding R G`.
- `fixedEssential_iff_valueCrossing` proves `FixedEssential R ↔ ValueCrossing R` for
  arbitrary relational laws `R`, and `essential_iff_valueCrossing` deduces
  `Essential R ↔ ValueCrossing R` under `Determinate R` via `essential_iff_fixedEssential`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V : Type u} {P : S → Type u}

/-- The local sub-law of `R` permitting only steps whose output avoids `G`. -/
def avoiding (R : Law P V) (G : V → Prop) : Law P V :=
  fun a g v => R a g v ∧ ¬ G v

/-- Value-level crossing criterion for fixed-run essentiality: some target activity `a`,
nonempty port subset `W`, and background values `b` all reachable while avoiding every
`Accepts R a W b`-value still admit some `R`-reachable value accepted in that background. -/
def ValueCrossing (R : Law P V) : Prop :=
  ∃ (a : S) (W : P a → Prop) (b : P a → V), (∃ i, W i) ∧
    (∀ i, ReachableValue (avoiding R (Accepts R a W b)) (b i)) ∧
    ∃ v, ReachableValue R v ∧ Accepts R a W b v

private theorem certificate_of_reachableValue {R : Law P V} {v : V}
    (hv : ReachableValue R v) : ∃ c : Certificate R, c.1 = v := by
  rcases (reachableValue_iff R v).mp hv with ⟨t, hb⟩
  exact certificate_of_builds hb

/-- No value reachable under `avoiding R G` satisfies `G`. -/
theorem not_of_reachableValue_avoiding {R : Law P V} {G : V → Prop} {v : V}
    (hv : ReachableValue (avoiding R G) v) : ¬ G v := by
  rcases (reachableValue_iff (avoiding R G) v).mp hv with ⟨t, hb⟩
  cases t with
  | node _ _ =>
    rw [builds_node] at hb
    rcases hb with ⟨_, hR, _⟩
    exact hR.2

private theorem reachable_avoiding_or_step {R : Law P V} (G : V → Prop) {t : Tree P} {v : V}
    (hb : Builds R t v) :
    ReachableValue (avoiding R G) v ∨
      ∃ (d : S) (g : P d → V) (w : V),
        (∀ i, ReachableValue (avoiding R G) (g i)) ∧ R d g w ∧ G w := by
  induction t generalizing v with
  | node d f ih =>
    rw [builds_node] at hb
    rcases hb with ⟨g, hR, hkids⟩
    by_cases hall : ∀ i, ReachableValue (avoiding R G) (g i)
    · by_cases hGv : G v
      · exact Or.inr ⟨d, g, v, hall, hR, hGv⟩
      · have htrees : ∀ i, ∃ u : Tree P, Builds (avoiding R G) u (g i) :=
          fun i => (reachableValue_iff (avoiding R G) (g i)).mp (hall i)
        rcases Classical.axiomOfChoice htrees with ⟨f', hf'⟩
        refine Or.inl ((reachableValue_iff (avoiding R G) v).mpr ⟨.node d f', ?_⟩)
        rw [builds_node]
        exact ⟨g, ⟨hR, hGv⟩, hf'⟩
    · have hex : ∃ i, ¬ ReachableValue (avoiding R G) (g i) :=
        Classical.byContradiction fun hno =>
          hall fun i => Classical.byContradiction fun hni => hno ⟨i, hni⟩
      rcases hex with ⟨i, hni⟩
      cases ih i (hkids i) with
      | inl hreach => exact False.elim (hni hreach)
      | inr hstep => exact Or.inr hstep

/-- Whenever `G` holds at some `R`-reachable value, some single `R`-step produces a value
satisfying `G` from inputs that are all reachable under `avoiding R G`. -/
theorem exists_avoiding_step {R : Law P V} {G : V → Prop} {v₀ : V}
    (hv₀ : ReachableValue R v₀) (hG₀ : G v₀) :
    ∃ (d : S) (g : P d → V) (v : V),
      (∀ i, ReachableValue (avoiding R G) (g i)) ∧ R d g v ∧ G v := by
  rcases (reachableValue_iff R v₀).mp hv₀ with ⟨t, hb⟩
  cases reachable_avoiding_or_step G hb with
  | inl hreach => exact False.elim (not_of_reachableValue_avoiding hreach hG₀)
  | inr hstep => exact hstep

/-- Every fixed-run essential opening yields a value-level crossing: restricting the fixed run
to the earlier cut `m ≠ n` produces a run of `avoiding R (Accepts R a W b)`, while the last
node's value is `R`-reachable and accepted in that background. -/
theorem FixedEssential.valueCrossing {R : Law P V} (h : FixedEssential R) :
    ValueCrossing R := by
  rcases h with ⟨M, U, n, p, a, s, hw, hopens, x, hx, hok, hbad⟩
  rcases (opensAfter_iff U R n p a s hw).mp hopens with ⟨hmax, hpn, huse, _⟩
  rcases split_wiring s hpn huse with ⟨W, b₀, hW, hb₀, hs⟩
  let b : P a → V := fun i => x (b₀ i)
  have hacc_n : Accepts R a W b (x n) := by
    have heq : (fun i => x (s i)) = fillInputs W b (x n) := by
      rw [hs]
      exact fillInputs_map W b₀ n x
    rcases hok with ⟨w, hw_ok⟩
    rw [heq] at hw_ok
    exact ⟨w, hw_ok⟩
  have hno : ∀ q : M, q ≠ n → ¬ Accepts R a W b (x q) := by
    intro q hq hacc
    apply hbad q hq
    have heq : (fun i => x (Diagram.redirect s n q i)) = fillInputs W b (x q) := by
      rw [hs, redirect_fillInputs W b₀ hb₀ q]
      exact fillInputs_map W b₀ q x
    rcases hacc with ⟨w, hw_acc⟩
    refine ⟨w, ?_⟩
    rw [heq]
    exact hw_acc
  have hcl : U.Closed (fun m => m ≠ n) := fun m _ i hEq => hmax m ⟨i, hEq⟩
  let U' : Diagram P {m // m ≠ n} := U.restrict hcl ⟨p, hpn⟩
  have hw' : WellFounded U'.Earlier := U.restrict_wf hcl ⟨p, hpn⟩ hw
  let x' : {m // m ≠ n} → V := fun m => x m.val
  have hx' : U'.Runs (avoiding R (Accepts R a W b)) x' :=
    fun m => ⟨hx m.val, hno m.val m.property⟩
  rcases U'.unfolds_iff.mpr hw' with ⟨t', ht'⟩
  rcases U.unfolds_iff.mpr hw with ⟨t, ht⟩
  refine ⟨a, W, b, hW, ?_, x n, ?_, hacc_n⟩
  · intro i
    exact (reachableValue_iff (avoiding R (Accepts R a W b)) (b i)).mpr
      ⟨t' ⟨b₀ i, hb₀ i⟩, U'.runs_builds ht' hx' ⟨b₀ i, hb₀ i⟩⟩
  · exact (reachableValue_iff R (x n)).mpr ⟨t n, U.runs_builds ht hx n⟩

/-- Every value-level crossing is realized by a fixed-run essential opening on a one-step
extension of the universal diagram `catalogue` for `avoiding R (Accepts R a W b)`. -/
theorem ValueCrossing.fixedEssential {R : Law P V} (h : ValueCrossing R) :
    FixedEssential R := by
  rcases h with ⟨a, W, b, ⟨i₀, hi₀⟩, hb, v₀, hv₀, hacc₀⟩
  let G : V → Prop := Accepts R a W b
  let R' : Law P V := avoiding R G
  rcases exists_avoiding_step (G := G) hv₀ hacc₀ with ⟨d, g, v, hg, hRdgv, hGv⟩
  rcases Classical.axiomOfChoice (fun i => certificate_of_reachableValue (R := R') (hb i)) with
    ⟨cb, hcb⟩
  rcases Classical.axiomOfChoice (fun j => certificate_of_reachableValue (R := R') (hg j)) with
    ⟨cg, hcg⟩
  let p₀ : Certificate R' := cb i₀
  let T : Diagram P (Certificate R') := catalogue p₀
  let U : Diagram P (Option (Certificate R')) := T.extend d cg
  have hwU : WellFounded U.Earlier := T.extend_wf d cg (catalogue_wf p₀)
  let x : Option (Certificate R') → V := Diagram.extendVal Sigma.fst v
  have hx : U.Runs R x := by
    refine (T.extend_runs d cg Sigma.fst v).mpr ⟨fun c => (catalogue_runs p₀ c).1, ?_⟩
    have hcg_fun : (fun j => Sigma.fst (cg j)) = g := funext hcg
    rw [hcg_fun]
    exact hRdgv
  let s : P a → Option (Certificate R') := fillInputs W (fun i => some (cb i)) none
  have huse : ∃ i, s i = none :=
    ⟨i₀, fillInputs_of_mem hi₀ (fun i => some (cb i)) none⟩
  have hxs : (fun i => x (s i)) = fillInputs W b v :=
    (fillInputs_map W (fun i => some (cb i)) none x).trans
      (congrArg (fun f => fillInputs W f v) (funext hcb))
  have hok : ∃ w, R a (fun i => x (s i)) w := by
    rw [hxs]
    exact hGv
  have hopens : OpensAfter U R none (some p₀) a s :=
    (opensAfter_iff U R none (some p₀) a s hwU).mpr
      ⟨extend_not_earlier_none T d cg,
       (by intro hEq; cases hEq),
       huse,
       (U.extend_feasible_iff a s R).mpr ⟨x, hx, hok⟩⟩
  have hb_ne : ∀ i, (some (cb i) : Option (Certificate R')) ≠ none := fun _ hEq => by cases hEq
  have hbad : ∀ q : Option (Certificate R'), q ≠ none →
      ¬ ∃ w, R a (fun i => x (Diagram.redirect s none q i)) w := by
    intro q hq
    cases q with
    | none => exact False.elim (hq rfl)
    | some c =>
      intro hacc
      have hred : Diagram.redirect s none (some c) =
          fillInputs W (fun i => some (cb i)) (some c) :=
        redirect_fillInputs W (fun i => some (cb i)) hb_ne (some c)
      have hxq : (fun i => x (Diagram.redirect s none (some c) i)) = fillInputs W b c.1 := by
        rw [hred]
        exact (fillInputs_map W (fun i => some (cb i)) (some c) x).trans
          (congrArg (fun f => fillInputs W f c.1) (funext hcb))
      rw [hxq] at hacc
      exact (catalogue_runs p₀ c).2 hacc
  exact ⟨Option (Certificate R'), U, none, some p₀, a, s, hwU, hopens, x, hx, hok, hbad⟩

/-- Fixed-run essentiality holds if and only if `R` exhibits a value-level crossing
`ValueCrossing R` (with no finiteness, determinacy, or inhabitedness assumptions). -/
theorem fixedEssential_iff_valueCrossing (R : Law P V) :
    FixedEssential R ↔ ValueCrossing R :=
  ⟨FixedEssential.valueCrossing, ValueCrossing.fixedEssential⟩

/-- Under a determinate law, pre-occurrence essentiality across all earlier-past runs
coincides with the value-level crossing criterion `ValueCrossing R`. -/
theorem essential_iff_valueCrossing {R : Law P V} (hd : Determinate R) :
    Essential R ↔ ValueCrossing R :=
  (essential_iff_fixedEssential hd).trans (fixedEssential_iff_valueCrossing R)

end Intrinsic.Formation
