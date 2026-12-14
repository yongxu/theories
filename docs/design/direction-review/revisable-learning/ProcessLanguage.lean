import ProcessOrder

set_option autoImplicit false

/-!
Word-language generation (`Spells`) vs. actual next-step `Frontier` on general processes
(`ProcessLanguage`):

Quantification scope: for an arbitrary `Dao.Core.Unfolding.Process S A` with `[DecidableEq A]`
and a fixed initial state `s : S` (without assuming determinism), events are indexed as given
actions numbered by occurrence count: `(a, k) : A × Nat` denotes the `(k + 1)`-st occurrence of
action `a`.

1. `Spells proc s P w` is a pure graph predicate on the event domain `Possible proc s` and edge
   relation `P`, checking left-to-right (equivalently at every split `w = u ++ [a] ++ v`) that
   each occurring event `(a, u.count a)` is `Possible proc s` and all its `P`-predecessors have
   already occurred in `u`.
2. `Uniform proc s` states that any two actual states reached from `s` along the same finite
   action word `w` enable the exact same next actions. Under `ProcessOrder.LocalOrder P`,
   `Frontier proc s P ↔ (∀ w, Feasible proc s w ↔ Spells proc s P w) ∧ Uniform proc s`.
   Similarly, `Persistent proc s ↔ WordPersistent proc s ∧ Uniform proc s`.
3. Without `Uniform`, the induced deterministic word-history process `wordProc proc s` (state
   space `List A`, initial state `[]`, stepping `w --a--> w ++ [a]` iff `Feasible proc s (w ++ [a])`)
   reduces word-language generation directly to `ProcessOrder.exists_localOrder_frontier_net_iff`,
   giving: a locally ordered `CausalEventNet (A × Nat)` generates exactly `Feasible proc s` via
   `Spells` iff `WordPersistent proc s ∧ MeetClosed proc s`.
4. Uniqueness on the real event domain (`Possible proc s`), still without assuming determinism or
   `Uniform`: for any locally ordered strict partial order `net : CausalEventNet (A × Nat)` that
   generates all and only `Feasible proc s` finite words via `Spells`, its transitive precedence
   into every possible target `f` is uniquely forced to be `Necessary proc s`
   (`net_prec_iff_necessary_of_spells`, `spells_net_unique_on_possible`), proved by filtering a
   witness prefix of `f` to its `net.prec`-predecessors while preserving occurrence indices
   (`exists_spells_downClosed`) and applying `feasible_snoc_iff` to obtain an enabling end-state.
   This pins down the transitive partial order on possible targets, not direct/Hasse drawings or
   underlying mechanisms.
-/

namespace ProcessLanguage
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback ProcessOrder

theorem snoc_ind {α : Type} {motive : List α → Prop}
    (nil : motive []) (snoc : ∀ w a, motive w → motive (w ++ [a])) (w : List α) :
    motive w := by
  rw [← List.reverse_reverse w]
  induction w.reverse with
  | nil => exact nil
  | cons a rv ih => rw [List.reverse_cons]; exact snoc rv.reverse a ih

section Generic
variable {S A : Type} [DecidableEq A]

/-! ## 1. `Spells`, `Uniform`, `WordPersistent`, and `Frontier` decomposition -/

omit [DecidableEq A] in
theorem feasible_snoc_iff (proc : Process S A) (s : S) (w : List A) (a : A) :
    Feasible proc s (w ++ [a]) ↔ ∃ t, Trace proc s w t ∧ Enabled proc t a := by
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨t, hw, hlast⟩ := traceAppendIff.mp h
    exact ⟨t, hw, u, traceSingletonIff.mp hlast⟩
  · rintro ⟨t, hw, u, hstep⟩
    exact ⟨u, traceAppendIff.mpr ⟨t, hw, traceSingletonIff.mpr hstep⟩⟩

/-- Pure graph-spelled finite action words on the real event domain `Possible proc s`: at every
split `w = u ++ [a] ++ v`, the occurring event `(a, u.count a)` is `Possible proc s` and all of
its `P`-predecessors have already occurred in `u`. -/
def Spells (proc : Process S A) (s : S) (P : A × Nat → A × Nat → Prop) (w : List A) : Prop :=
  ∀ (u v : List A) (a : A), w = u ++ [a] ++ v →
    Possible proc s (a, u.count a) ∧ ∀ e, P e (a, u.count a) → e.2 < u.count e.1

theorem spells_nil (proc : Process S A) (s : S) (P : A × Nat → A × Nat → Prop) :
    Spells proc s P [] := by
  intro u v a h
  simp at h

theorem spells_snoc_iff (proc : Process S A) (s : S) (P : A × Nat → A × Nat → Prop)
    (w : List A) (a : A) :
    Spells proc s P (w ++ [a]) ↔
      Spells proc s P w ∧ Possible proc s (a, w.count a) ∧
        ∀ e, P e (a, w.count a) → e.2 < w.count e.1 := by
  constructor
  · intro h
    refine ⟨fun u v b hw => h u (v ++ [a]) b (by rw [hw]; simp [List.append_assoc]),
      h w [] a (by simp)⟩
  · rintro ⟨hw, hPoss, hPre⟩ u v b heq
    induction v using ProcessLanguage.snoc_ind with
    | nil =>
      simp only [List.append_nil] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have ⟨h1, h2⟩ := List.append_inj heq (by omega)
      have hab : a = b := by simpa using h2
      subst h1; subst hab
      exact ⟨hPoss, hPre⟩
    | snoc v' c _ =>
      have heq' : w ++ [a] = (u ++ [b] ++ v') ++ [c] := by
        simpa [List.append_assoc] using heq
      have hlen := congrArg List.length heq'
      have ⟨h1, _⟩ := List.append_inj heq' (by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
      exact hw u v' b h1

theorem spells_congr_possible {S₁ S₂ : Type} {proc₁ : Process S₁ A} {s₁ : S₁}
    {proc₂ : Process S₂ A} {s₂ : S₂} {P : A × Nat → A × Nat → Prop}
    (hPoss : ∀ f, Possible proc₁ s₁ f ↔ Possible proc₂ s₂ f) (w : List A) :
    Spells proc₁ s₁ P w ↔ Spells proc₂ s₂ P w := by
  constructor <;> intro h u v a hw <;> obtain ⟨hp, hpre⟩ := h u v a hw
  · exact ⟨(hPoss _).mp hp, hpre⟩
  · exact ⟨(hPoss _).mpr hp, hpre⟩

/-- Same-word next-step uniformity: any two actual states reached from `s` along the same finite
action word `w` enable the exact same next actions. -/
def Uniform (proc : Process S A) (s : S) : Prop :=
  ∀ (w : List A) (t u : S) (a : A),
    Trace proc s w t → Trace proc s w u → (Enabled proc t a ↔ Enabled proc u a)

omit [DecidableEq A] in
theorem feasible_snoc_iff_enabled_of_uniform {proc : Process S A} {s t : S} {w : List A}
    (hU : Uniform proc s) (hw : Trace proc s w t) (a : A) :
    Feasible proc s (w ++ [a]) ↔ Enabled proc t a := by
  rw [feasible_snoc_iff]
  exact ⟨fun ⟨u, hu, henu⟩ => (hU w u t a hu hw).mp henu, fun hent => ⟨t, hw, hent⟩⟩

theorem persistent_imp_uniform {proc : Process S A} {s : S}
    (hP : Persistent proc s) : Uniform proc s := fun w t u a ht hu =>
  ⟨hP w w t u a ht hu rfl (fun _ => Nat.le_refl _),
   hP w w u t a hu ht rfl (fun _ => Nat.le_refl _)⟩

theorem frontier_imp_uniform {proc : Process S A} {s : S}
    {P : A × Nat → A × Nat → Prop} (hF : Frontier proc s P) : Uniform proc s :=
  persistent_imp_uniform (frontier_imp_persistent hF)

/-- Under `LocalOrder P`, exact next-step `Frontier` is equivalent to generating
all and only `Feasible` words via `Spells` together with same-word `Uniform`ity. -/
theorem frontier_iff_spells_and_uniform_of_localOrder (proc : Process S A) (s : S)
    {P : A × Nat → A × Nat → Prop} (hLoc : LocalOrder P) :
    Frontier proc s P ↔
      (∀ w : List A, Feasible proc s w ↔ Spells proc s P w) ∧ Uniform proc s := by
  constructor
  · intro hF
    refine ⟨fun w => ?_, frontier_imp_uniform hF⟩
    induction w using ProcessLanguage.snoc_ind with
    | nil =>
      exact ⟨fun _ => spells_nil proc s P, fun _ => ⟨s, .nil s⟩⟩
    | snoc w a ih =>
      rw [feasible_snoc_iff, spells_snoc_iff]
      constructor
      · rintro ⟨t, hw, hen⟩
        obtain ⟨hPoss, _, hPre⟩ := (hF (a, w.count a) w t hw).mp ⟨rfl, hen⟩
        exact ⟨ih.mp ⟨t, hw⟩, hPoss, hPre⟩
      · rintro ⟨hSpW, hPoss, hPre⟩
        obtain ⟨t, hw⟩ := ih.mpr hSpW
        obtain ⟨_, hen⟩ := (hF (a, w.count a) w t hw).mpr ⟨hPoss, Nat.lt_irrefl _, hPre⟩
        exact ⟨t, hw, hen⟩
  · rintro ⟨hGen, hU⟩ f w t hw
    constructor
    · rintro ⟨hcnt, hen⟩
      have hSp : Spells proc s P (w ++ [f.1]) :=
        (hGen (w ++ [f.1])).mp ((feasible_snoc_iff proc s w f.1).mpr ⟨t, hw, hen⟩)
      have hPre := ((spells_snoc_iff proc s P w f.1).mp hSp).2.2
      have hf : (f.1, w.count f.1) = f := Prod.ext rfl hcnt
      rw [hf] at hPre
      exact ⟨⟨w, t, hw, hcnt, hen⟩, by omega, hPre⟩
    · rintro ⟨hPoss, hnlt, hPre⟩
      have hcnt : w.count f.1 = f.2 := by
        apply Nat.le_antisymm (Nat.le_of_not_lt hnlt)
        apply Nat.le_of_not_lt
        intro hlt
        have hPf : P (f.1, w.count f.1) f := by
          rcases f with ⟨a, k⟩
          exact hLoc a (w.count a) k hlt
        exact Nat.lt_irrefl _ (hPre (f.1, w.count f.1) hPf)
      have hf : (f.1, w.count f.1) = f := Prod.ext rfl hcnt
      have hSpW : Spells proc s P w := (hGen w).mp ⟨t, hw⟩
      have hSpNext : Spells proc s P (w ++ [f.1]) :=
        (spells_snoc_iff proc s P w f.1).mpr ⟨hSpW, hf.symm ▸ hPoss, hf.symm ▸ hPre⟩
      have hFeasNext : Feasible proc s (w ++ [f.1]) := (hGen (w ++ [f.1])).mpr hSpNext
      exact ⟨hcnt, (feasible_snoc_iff_enabled_of_uniform hU hw f.1).mp hFeasNext⟩

/-- Word-level persistence: whenever two feasible action words `w` and `v` from `s` agree on the
count of `a` and `w` has pointwise no greater action counts than `v`, feasibility of `w ++ [a]`
implies feasibility of `v ++ [a]`. -/
def WordPersistent (proc : Process S A) (s : S) : Prop :=
  ∀ (w v : List A) (a : A),
    Feasible proc s w →
    Feasible proc s v →
    w.count a = v.count a →
    (∀ p, w.count p ≤ v.count p) →
    Feasible proc s (w ++ [a]) →
    Feasible proc s (v ++ [a])

theorem persistent_iff_wordPersistent_and_uniform (proc : Process S A) (s : S) :
    Persistent proc s ↔ WordPersistent proc s ∧ Uniform proc s := by
  constructor
  · intro hP
    refine ⟨?_, persistent_imp_uniform hP⟩
    intro w v a _ ⟨u, hv⟩ hcnt hle hfa
    obtain ⟨t, hw, hent⟩ := (feasible_snoc_iff proc s w a).mp hfa
    exact (feasible_snoc_iff proc s v a).mpr ⟨u, hv, hP w v t u a hw hv hcnt hle hent⟩
  · rintro ⟨hWP, hU⟩ w v t u q hw hv hcnt hle hent
    have hfwq : Feasible proc s (w ++ [q]) := (feasible_snoc_iff proc s w q).mpr ⟨t, hw, hent⟩
    have hfvq : Feasible proc s (v ++ [q]) := hWP w v q ⟨t, hw⟩ ⟨u, hv⟩ hcnt hle hfwq
    exact (feasible_snoc_iff_enabled_of_uniform hU hv q).mp hfvq

/-! ## 2. Word-history process and `Spells`-net criterion without `Uniform` -/

/-- Deterministic word-history process induced by `(proc, s)`: states are action words reached
from `[]`, and appending `a` is admissible iff `w ++ [a]` is `Feasible` in `(proc, s)`. -/
def wordProc (proc : Process S A) (s : S) : Process (List A) A where
  step w a w' := w' = w ++ [a] ∧ Feasible proc s (w ++ [a])

omit [DecidableEq A] in
theorem wordProc_trace_iff (proc : Process S A) (s : S) (w u : List A) :
    Trace (wordProc proc s) [] w u ↔ u = w ∧ Feasible proc s w := by
  induction w using ProcessLanguage.snoc_ind generalizing u with
  | nil =>
    rw [traceNilIff]
    exact ⟨fun h => ⟨h.symm, ⟨s, .nil s⟩⟩, fun ⟨h, _⟩ => h.symm⟩
  | snoc w a ih =>
    rw [traceAppendIff]
    constructor
    · rintro ⟨m, hm, hlast⟩
      obtain ⟨hmw, _⟩ := (ih m).mp hm
      subst m
      exact traceSingletonIff.mp hlast
    · rintro ⟨hu, hfa⟩
      subst u
      exact ⟨w, (ih w).mpr ⟨rfl, feasiblePrefix hfa⟩, traceSingletonIff.mpr ⟨rfl, hfa⟩⟩

omit [DecidableEq A] in
theorem wordProc_enabled_iff (proc : Process S A) (s : S) (w : List A) (a : A) :
    Enabled (wordProc proc s) w a ↔ Feasible proc s (w ++ [a]) :=
  ⟨fun ⟨_, _, hfa⟩ => hfa, fun hfa => ⟨w ++ [a], rfl, hfa⟩⟩

omit [DecidableEq A] in
theorem wordProc_feasible_iff (proc : Process S A) (s : S) (w : List A) :
    Feasible (wordProc proc s) [] w ↔ Feasible proc s w :=
  ⟨fun ⟨u, hu⟩ => ((wordProc_trace_iff proc s w u).mp hu).2,
   fun hw => ⟨w, (wordProc_trace_iff proc s w w).mpr ⟨rfl, hw⟩⟩⟩

omit [DecidableEq A] in
theorem wordProc_uniform (proc : Process S A) (s : S) :
    Uniform (wordProc proc s) [] := by
  intro w t u a ht hu
  have htw : t = w := ((wordProc_trace_iff proc s w t).mp ht).1
  have huw : u = w := ((wordProc_trace_iff proc s w u).mp hu).1
  subst t; subst u
  exact Iff.rfl

theorem wordProc_possible_iff (proc : Process S A) (s : S) (f : A × Nat) :
    Possible (wordProc proc s) [] f ↔ Possible proc s f := by
  constructor
  · rintro ⟨w, u, htr, hcnt, hen⟩
    obtain ⟨huw, _⟩ := (wordProc_trace_iff proc s w u).mp htr
    subst u
    have hfa : Feasible proc s (w ++ [f.1]) := (wordProc_enabled_iff proc s w f.1).mp hen
    obtain ⟨t, hw, hent⟩ := (feasible_snoc_iff proc s w f.1).mp hfa
    exact ⟨w, t, hw, hcnt, hent⟩
  · rintro ⟨w, t, hw, hcnt, hent⟩
    exact ⟨w, w, (wordProc_trace_iff proc s w w).mpr ⟨rfl, ⟨t, hw⟩⟩, hcnt,
      (wordProc_enabled_iff proc s w f.1).mpr ((feasible_snoc_iff proc s w f.1).mpr ⟨t, hw, hent⟩)⟩

theorem wordProc_spells_iff (proc : Process S A) (s : S)
    (P : A × Nat → A × Nat → Prop) (w : List A) :
    Spells (wordProc proc s) [] P w ↔ Spells proc s P w :=
  spells_congr_possible (wordProc_possible_iff proc s) w

theorem wordProc_persistent_iff (proc : Process S A) (s : S) :
    Persistent (wordProc proc s) [] ↔ WordPersistent proc s := by
  constructor
  · intro hP w v a hfw hfv hcnt hle hfwa
    have htw : Trace (wordProc proc s) [] w w := (wordProc_trace_iff proc s w w).mpr ⟨rfl, hfw⟩
    have htv : Trace (wordProc proc s) [] v v := (wordProc_trace_iff proc s v v).mpr ⟨rfl, hfv⟩
    have henw : Enabled (wordProc proc s) w a := (wordProc_enabled_iff proc s w a).mpr hfwa
    exact (wordProc_enabled_iff proc s v a).mp (hP w v w v a htw htv hcnt hle henw)
  · intro hWP w v t u q htw htv hcnt hle hent
    obtain ⟨ht, hfw⟩ := (wordProc_trace_iff proc s w t).mp htw
    obtain ⟨hu, hfv⟩ := (wordProc_trace_iff proc s v u).mp htv
    subst t; subst u
    have hfwq : Feasible proc s (w ++ [q]) := (wordProc_enabled_iff proc s w q).mp hent
    exact (wordProc_enabled_iff proc s v q).mpr (hWP w v q hfw hfv hcnt hle hfwq)

theorem wordProc_meetClosed_iff (proc : Process S A) (s : S) :
    MeetClosed (wordProc proc s) [] ↔ MeetClosed proc s := by
  constructor
  · intro hM w v t u hw hv
    have htw : Trace (wordProc proc s) [] w w := (wordProc_trace_iff proc s w w).mpr ⟨rfl, ⟨t, hw⟩⟩
    have htv : Trace (wordProc proc s) [] v v := (wordProc_trace_iff proc s v v).mpr ⟨rfl, ⟨u, hv⟩⟩
    obtain ⟨z, r, htz, hmin⟩ := hM w v w v htw htv
    obtain ⟨r', hz⟩ := ((wordProc_trace_iff proc s z r).mp htz).2
    exact ⟨z, r', hz, hmin⟩
  · intro hM w v t u htw htv
    obtain ⟨t', hw⟩ := ((wordProc_trace_iff proc s w t).mp htw).2
    obtain ⟨u', hv⟩ := ((wordProc_trace_iff proc s v u).mp htv).2
    obtain ⟨z, r', hz, hmin⟩ := hM w v t' u' hw hv
    exact ⟨z, z, (wordProc_trace_iff proc s z z).mpr ⟨rfl, ⟨r', hz⟩⟩, hmin⟩

theorem wordProc_frontier_iff_spells_of_localOrder (proc : Process S A) (s : S)
    {P : A × Nat → A × Nat → Prop} (hLoc : LocalOrder P) :
    Frontier (wordProc proc s) [] P ↔ ∀ w : List A, Feasible proc s w ↔ Spells proc s P w := by
  rw [frontier_iff_spells_and_uniform_of_localOrder (wordProc proc s) [] hLoc]
  refine ⟨fun ⟨hGen, _⟩ w => ?_, fun hGen => ⟨fun w => ?_, wordProc_uniform proc s⟩⟩
  · exact (wordProc_feasible_iff proc s w).symm.trans
      ((hGen w).trans (wordProc_spells_iff proc s P w))
  · exact (wordProc_feasible_iff proc s w).trans
      ((hGen w).trans (wordProc_spells_iff proc s P w).symm)

/-- Without `Uniform`, existence of a locally ordered `CausalEventNet (A × Nat)` generating all
and only the `Feasible` finite words of `(proc, s)` via `Spells` is equivalent to
`WordPersistent proc s ∧ MeetClosed proc s`. -/
theorem exists_localOrder_spells_net_iff (proc : Process S A) (s : S) :
    (∃ net : CausalEventNet (A × Nat),
      LocalOrder net.prec ∧
        ∀ w : List A, Feasible proc s w ↔ Spells proc s net.prec w) ↔
      (WordPersistent proc s ∧ MeetClosed proc s) := by
  have hnet :
      (∃ net : CausalEventNet (A × Nat),
        LocalOrder net.prec ∧
          ∀ w : List A, Feasible proc s w ↔ Spells proc s net.prec w) ↔
      (∃ net : CausalEventNet (A × Nat),
        LocalOrder net.prec ∧ Frontier (wordProc proc s) [] net.prec) :=
    ⟨fun ⟨net, hLoc, hGen⟩ =>
      ⟨net, hLoc, (wordProc_frontier_iff_spells_of_localOrder proc s hLoc).mpr hGen⟩,
     fun ⟨net, hLoc, hF⟩ =>
      ⟨net, hLoc, (wordProc_frontier_iff_spells_of_localOrder proc s hLoc).mp hF⟩⟩
  exact hnet.trans
    ((exists_localOrder_frontier_net_iff (wordProc proc s) []).trans
      (and_congr (wordProc_persistent_iff proc s) (wordProc_meetClosed_iff proc s)))

/-- Exact contrast with `exists_localOrder_spells_net_iff`: actual next-step `Frontier` adds
same-word `Uniform`ity. -/
theorem exists_localOrder_frontier_net_iff_word_and_uniform (proc : Process S A) (s : S) :
    (∃ net : CausalEventNet (A × Nat),
      LocalOrder net.prec ∧ Frontier proc s net.prec) ↔
      (WordPersistent proc s ∧ MeetClosed proc s ∧ Uniform proc s) :=
  (exists_localOrder_frontier_net_iff proc s).trans
    ⟨fun ⟨hP, hM⟩ =>
      let ⟨hWP, hU⟩ := (persistent_iff_wordPersistent_and_uniform proc s).mp hP
      ⟨hWP, hM, hU⟩,
     fun ⟨hWP, hM, hU⟩ =>
      ⟨(persistent_iff_wordPersistent_and_uniform proc s).mpr ⟨hWP, hU⟩, hM⟩⟩

/-! ## 3. Downward-closed filtering and uniqueness on `Possible` events -/

/-- Filtering a `Spells`-valid word `w` to any `P`-downward-closed predicate `D` under
`LocalOrder P` preserves `Spells` and relative order (`Sublist`), and keeps
exactly the occurring events of `w` satisfying `D` without changing their occurrence indices. -/
theorem exists_spells_downClosed {proc : Process S A} {s : S}
    {P : A × Nat → A × Nat → Prop} {D : A × Nat → Prop}
    (hLoc : LocalOrder P) (hDown : ∀ a b, P a b → D b → D a)
    {w : List A} (hw : Spells proc s P w) :
    ∃ u : List A, u.Sublist w ∧ Spells proc s P u ∧
      ∀ g, g.2 < u.count g.1 ↔ g.2 < w.count g.1 ∧ D g := by
  induction w using ProcessLanguage.snoc_ind with
  | nil =>
    exact ⟨[], .slnil, spells_nil proc s P, fun _ => by simp⟩
  | snoc w a ih =>
    obtain ⟨hw', hPoss, hPre⟩ := (spells_snoc_iff proc s P w a).mp hw
    obtain ⟨u, hsub, hu, hocc⟩ := ih hw'
    by_cases hDa : D (a, w.count a)
    · have hcnt : u.count a = w.count a := by
        apply Nat.le_antisymm
        · apply Nat.le_of_not_lt
          intro hgt
          exact Nat.lt_irrefl _ ((hocc (a, w.count a)).mp hgt).1
        · apply Nat.le_of_not_lt
          intro hlt
          exact Nat.lt_irrefl _ ((hocc (a, u.count a)).mpr
            ⟨hlt, hDown _ _ (hLoc a (u.count a) (w.count a) hlt) hDa⟩)
      refine ⟨u ++ [a], hsub.append (.refl [a]), ?_, ?_⟩
      · refine (spells_snoc_iff proc s P u a).mpr ⟨hu, by rwa [hcnt], fun e hPe => ?_⟩
        rw [hcnt] at hPe
        exact (hocc e).mpr ⟨hPre e hPe, hDown e (a, w.count a) hPe hDa⟩
      · intro ⟨b, k⟩
        dsimp only
        rw [count_snoc, count_snoc]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, hcnt]
          refine ⟨fun hk => ⟨hk, ?_⟩, fun h => h.1⟩
          by_cases hkeq : k = w.count a
          · exact hkeq ▸ hDa
          · exact hDown _ _ (hLoc a k (w.count a) (by omega)) hDa
        · simp only [hab, ↓reduceIte, Nat.add_zero]
          exact hocc (b, k)
    · refine ⟨u, hsub.trans (List.sublist_append_left w [a]), hu, ?_⟩
      intro ⟨b, k⟩
      dsimp only
      rw [count_snoc]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        constructor
        · intro hk
          obtain ⟨hkw, hDk⟩ := (hocc (a, k)).mp hk
          exact ⟨Nat.lt_succ_of_lt hkw, hDk⟩
        · rintro ⟨hk, hDk⟩
          have hne : k ≠ w.count a := fun hEq => hDa (hEq ▸ hDk)
          exact (hocc (a, k)).mpr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hne, hDk⟩
      · simp only [hab, ↓reduceIte, Nat.add_zero]
        exact hocc (b, k)

/-- Uniqueness on the real event domain (`Possible proc s`), without determinism or `Uniform`:
for any locally ordered strict partial order `net : CausalEventNet (A × Nat)` that generates
all and only `Feasible proc s` finite words via `Spells`, its transitive precedence into every
possible target `f` coincides with `Necessary proc s`. -/
theorem net_prec_iff_necessary_of_spells {proc : Process S A} {s : S}
    {net : CausalEventNet (A × Nat)} (hLoc : LocalOrder net.prec)
    (hGen : ∀ w : List A, Feasible proc s w ↔ Spells proc s net.prec w)
    {e f : A × Nat} (hPoss : Possible proc s f) :
    net.prec e f ↔ Necessary proc s e f := by
  constructor
  · intro hP w t hw hcnt hen
    have hSp : Spells proc s net.prec (w ++ [f.1]) :=
      (hGen (w ++ [f.1])).mp ((feasible_snoc_iff proc s w f.1).mpr ⟨t, hw, hen⟩)
    have hPre := ((spells_snoc_iff proc s net.prec w f.1).mp hSp).2.2
    have hf : (f.1, w.count f.1) = f := Prod.ext rfl hcnt
    exact hPre e (hf.symm ▸ hP)
  · intro hNec
    obtain ⟨w, t, hw, hcnt, hen⟩ := hPoss
    have hSpWf : Spells proc s net.prec (w ++ [f.1]) :=
      (hGen (w ++ [f.1])).mp ((feasible_snoc_iff proc s w f.1).mpr ⟨t, hw, hen⟩)
    obtain ⟨hSpW, _, hPreW⟩ := (spells_snoc_iff proc s net.prec w f.1).mp hSpWf
    obtain ⟨u, _, hSpU, hocc⟩ := exists_spells_downClosed hLoc
      (D := fun g => net.prec g f) (fun _ _ hab hbf => net.precTrans hab hbf) hSpW
    have hcntU : u.count f.1 = f.2 := by
      apply Nat.le_antisymm
      · apply Nat.le_of_not_lt
        intro hgt
        have hlt : f.2 < w.count f.1 := ((hocc f).mp hgt).1
        omega
      · apply Nat.le_of_not_lt
        intro hlt
        have hP : net.prec (f.1, u.count f.1) f := by
          rcases f with ⟨a, k⟩
          exact hLoc a (u.count a) k hlt
        exact Nat.lt_irrefl _ ((hocc (f.1, u.count f.1)).mpr
          ⟨by show u.count f.1 < w.count f.1; omega, hP⟩)
    have hfw : (f.1, w.count f.1) = f := Prod.ext rfl hcnt
    have hfu : (f.1, u.count f.1) = f := Prod.ext rfl hcntU
    have hSpUf : Spells proc s net.prec (u ++ [f.1]) := by
      refine (spells_snoc_iff proc s net.prec u f.1).mpr ⟨hSpU, ?_, ?_⟩
      · exact hfu.symm ▸ ⟨w, t, hw, hcnt, hen⟩
      · intro g hPg
        rw [hfu] at hPg
        exact (hocc g).mpr ⟨hPreW g (hfw.symm ▸ hPg), hPg⟩
    have hFeasUf : Feasible proc s (u ++ [f.1]) := (hGen (u ++ [f.1])).mpr hSpUf
    obtain ⟨r, hu, henU⟩ := (feasible_snoc_iff proc s u f.1).mp hFeasUf
    exact ((hocc e).mp (hNec u r hu hcntU henU)).2

theorem net_prec_iff_necessary_of_frontier {proc : Process S A} {s : S}
    {net : CausalEventNet (A × Nat)} (hLoc : LocalOrder net.prec)
    (hF : Frontier proc s net.prec)
    {e f : A × Nat} (hPoss : Possible proc s f) :
    net.prec e f ↔ Necessary proc s e f :=
  net_prec_iff_necessary_of_spells hLoc
    ((frontier_iff_spells_and_uniform_of_localOrder proc s hLoc).mp hF).1 hPoss

/-- Any two locally ordered strict partial orders generating the `Feasible` word language of
`(proc, s)` via `Spells` agree on all transitive precedence edges into `Possible proc s`
events. This pins down the transitive partial order on possible targets, not direct/Hasse
drawings or underlying mechanisms. -/
theorem spells_net_unique_on_possible {proc : Process S A} {s : S}
    {net₁ net₂ : CausalEventNet (A × Nat)}
    (hLoc₁ : LocalOrder net₁.prec)
    (hLoc₂ : LocalOrder net₂.prec)
    (hGen₁ : ∀ w : List A, Feasible proc s w ↔ Spells proc s net₁.prec w)
    (hGen₂ : ∀ w : List A, Feasible proc s w ↔ Spells proc s net₂.prec w)
    {e f : A × Nat} (hPoss : Possible proc s f) :
    net₁.prec e f ↔ net₂.prec e f :=
  (net_prec_iff_necessary_of_spells hLoc₁ hGen₁ hPoss).trans
    (net_prec_iff_necessary_of_spells hLoc₂ hGen₂ hPoss).symm

end Generic

end ProcessLanguage
