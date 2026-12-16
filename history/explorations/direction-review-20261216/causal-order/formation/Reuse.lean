import Requirements

/-!
# Reuse: Single Shared Source with Independent Downstream Branches

This module isolates when replacing a source formation changes what can be
supported when one produced value is reused across multiple downstream sites,
using only the requirement family `Need R` induced by the same formation law `R`
(with no external observation, readout, success label, clock, or beneficiary).

**Graph scope.** Every theorem here concerns a single shared source fanning out
into an arbitrary (possibly empty or infinite) family of mutually **independent**
downstream contexts—no second sharing site and no reconvergence / join
constraints between branches. General DAGs with multiple sharing sites or
reconvergence require separate theorems.

Main results:
- `SupportsAtLeast R v w` orders values by which `Need R` requirements they
  satisfy; `Joint X F` asserts that a single value in `X` simultaneously
  satisfies all requirements in `F`.
- `joint_imp_iff_supportsAtLeast`: over all `Need R`-families `F`, `Joint X F →
  Joint Y F` holds iff every `v` in `X` is dominated by some `w` in `Y` under
  `SupportsAtLeast R`.
- `joint_branches_imp_iff_supportsAtLeast` and `joint_branches_trees_imp_iff`:
  via `residual` and `need_iff`, the same criterion is equivalent to quantifying
  only over families `C` of actual feasible contexts (`Uses (Possible R) c`).
  Restricting to singletons links joint reuse back to `Hit` and
  `Equiv (Possible R)` (`equiv_of_joint_iff`).
- `pointwise_hit_imp_joint_iff_hasMax`: pointwise feasibility of every `Need R`-
  family `F` (including empty `F`) implies joint feasibility in `X` iff `X` has
  a greatest element under `SupportsAtLeast R` (`HasMax R X`, not necessarily
  unique).
- `equiv_iff_joint_of_hasMax` and `equiv_iff_joint_of_determinate`: when both
  `Builds R t` and `Builds R u` have greatest elements—and unconditionally for
  all trees (possible or impossible) under `Determinate R`—single-use contextual
  equivalence `Equiv (Possible R) t u` coincides with mutual replaceability
  under arbitrary single-source fan-out reuse.
- `finite_joint_imp_iff_supportsAtLeast` and `finite_joint_branches_imp_iff`:
  when the target set `Y` is covered by a finite `List V`, testing arbitrary
  (possibly infinite) `Need R`-families reduces to testing finite lists.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S : Type u} {P : S → Type u} {V : Type u}

/-- Value `w` supports every downstream `Need R` requirement supported by `v`. -/
def SupportsAtLeast (R : Law P V) (v w : V) : Prop :=
  ∀ Q, Need R Q → Q v → Q w

theorem supportsAtLeast_refl (R : Law P V) (v : V) : SupportsAtLeast R v v :=
  fun _ _ hQv => hQv

theorem supportsAtLeast_trans (R : Law P V) {u v w : V}
    (huv : SupportsAtLeast R u v) (hvw : SupportsAtLeast R v w) :
    SupportsAtLeast R u w :=
  fun Q hQ hQu => hvw Q hQ (huv Q hQ hQu)

/-- A source value set `X` jointly supports a family `F` of independent
downstream requirements via a single value `v`. -/
def Joint (X : V → Prop) (F : (V → Prop) → Prop) : Prop :=
  ∃ v, X v ∧ ∀ Q, F Q → Q v

/-- `X` has a greatest element under `SupportsAtLeast R` (not required to be
unique): some `v` in `X` supports every `Need R` requirement supported by any
element of `X`. Note that `HasMax R X` implies `X` is nonempty. -/
def HasMax (R : Law P V) (X : V → Prop) : Prop :=
  ∃ v, X v ∧ ∀ w, X w → SupportsAtLeast R w v

/-! ### Joint-Reuse Replacement and Value Dominance -/

/-- Exact criterion for single-source fan-out replacement across all families
`F` (including empty or infinite ones) of `Need R` requirements. -/
theorem joint_imp_iff_supportsAtLeast (R : Law P V) (X Y : V → Prop) :
    (∀ F : (V → Prop) → Prop, (∀ Q, F Q → Need R Q) → Joint X F → Joint Y F) ↔
      (∀ v, X v → ∃ w, Y w ∧ SupportsAtLeast R v w) := by
  constructor
  · intro h v hvX
    rcases h (fun Q => Need R Q ∧ Q v) (fun _ hQ => hQ.1)
        ⟨v, hvX, fun _ hQ => hQ.2⟩ with ⟨w, hwY, hwF⟩
    exact ⟨w, hwY, fun Q hNeed hQv => hwF Q ⟨hNeed, hQv⟩⟩
  · intro h F hF hJX
    rcases hJX with ⟨v, hvX, hvF⟩
    rcases h v hvX with ⟨w, hwY, hvw⟩
    exact ⟨w, hwY, fun Q hFQ => hvw Q (hF Q hFQ) (hvF Q hFQ)⟩

/-- Mutual replaceability across all `Need R`-families is mutual value
dominance under `SupportsAtLeast R`. -/
theorem joint_iff_iff_supportsAtLeast (R : Law P V) (X Y : V → Prop) :
    (∀ F : (V → Prop) → Prop, (∀ Q, F Q → Need R Q) → (Joint X F ↔ Joint Y F)) ↔
      (∀ v, X v → ∃ w, Y w ∧ SupportsAtLeast R v w) ∧
      (∀ w, Y w → ∃ v, X v ∧ SupportsAtLeast R w v) := by
  constructor
  · intro h
    exact ⟨(joint_imp_iff_supportsAtLeast R X Y).mp (fun F hF => (h F hF).mp),
      (joint_imp_iff_supportsAtLeast R Y X).mp (fun F hF => (h F hF).mpr)⟩
  · rintro ⟨hXY, hYX⟩ F hF
    exact ⟨(joint_imp_iff_supportsAtLeast R X Y).mpr hXY F hF,
      (joint_imp_iff_supportsAtLeast R Y X).mpr hYX F hF⟩

/-! ### Reduction to Actual Feasible Branches and Connection to `Equiv` -/

/-- Given any witness tree `t₀` (needed only by `need_iff` to fill overwritten
hole entries), dominance under `SupportsAtLeast R` is equivalent to joint-reuse
replacement over families `C` of actual feasible contexts `Uses (Possible R)`. -/
theorem joint_branches_imp_iff_supportsAtLeast (R : Law P V) (t₀ : Tree P)
    (X Y : V → Prop) :
    (∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
      (∃ v, X v ∧ ∀ c, C c → residual R c v) →
      ∃ w, Y w ∧ ∀ c, C c → residual R c w) ↔
      (∀ v, X v → ∃ w, Y w ∧ SupportsAtLeast R v w) := by
  constructor
  · intro h v hvX
    rcases h (fun c => Uses (Possible R) c ∧ residual R c v) (fun _ hc => hc.1)
        ⟨v, hvX, fun _ hc => hc.2⟩ with ⟨w, hwY, hwC⟩
    refine ⟨w, hwY, fun Q hNeed hQv => ?_⟩
    rcases (need_iff R t₀ Q).mp hNeed with ⟨c, hcUses, hQeq⟩
    rw [hQeq] at hQv
    rw [hQeq]
    exact hwC c ⟨hcUses, hQv⟩
  · intro h C hC hJX
    rcases hJX with ⟨v, hvX, hvC⟩
    rcases h v hvX with ⟨w, hwY, hvw⟩
    refine ⟨w, hwY, fun c hc => ?_⟩
    have hNeed : Need R (residual R c) :=
      (need_iff R t₀ (residual R c)).mpr ⟨c, hC c hc, rfl⟩
    exact hvw (residual R c) hNeed (hvC c hc)

/-- Tree-level form of `joint_branches_imp_iff_supportsAtLeast`, using `t`
itself as the witness tree for `need_iff`. -/
theorem joint_branches_trees_imp_iff (R : Law P V) (t u : Tree P) :
    (∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
      (∃ v, Builds R t v ∧ ∀ c, C c → residual R c v) →
      ∃ w, Builds R u w ∧ ∀ c, C c → residual R c w) ↔
      (∀ v, Builds R t v → ∃ w, Builds R u w ∧ SupportsAtLeast R v w) :=
  joint_branches_imp_iff_supportsAtLeast R t (Builds R t) (Builds R u)

/-- For trees `t` and `u`, one-way joint-reuse replacement over actual feasible
branches coincides with one-way replacement over abstract `Need R`-families. -/
theorem joint_branches_trees_imp_iff_joint (R : Law P V) (t u : Tree P) :
    (∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
      (∃ v, Builds R t v ∧ ∀ c, C c → residual R c v) →
      ∃ w, Builds R u w ∧ ∀ c, C c → residual R c w) ↔
      (∀ F : (V → Prop) → Prop, (∀ Q, F Q → Need R Q) →
        Joint (Builds R t) F → Joint (Builds R u) F) :=
  (joint_branches_trees_imp_iff R t u).trans
    (joint_imp_iff_supportsAtLeast R (Builds R t) (Builds R u)).symm

/-- Mutual joint-reuse replaceability over actual feasible branches coincides
with mutual replaceability over `Need R`-families. -/
theorem joint_branches_trees_iff_iff_joint (R : Law P V) (t u : Tree P) :
    (∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
      ((∃ v, Builds R t v ∧ ∀ c, C c → residual R c v) ↔
       (∃ w, Builds R u w ∧ ∀ c, C c → residual R c w))) ↔
      (∀ F : (V → Prop) → Prop, (∀ Q, F Q → Need R Q) →
        (Joint (Builds R t) F ↔ Joint (Builds R u) F)) := by
  have h1 :
      (∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
        ((∃ v, Builds R t v ∧ ∀ c, C c → residual R c v) ↔
         (∃ w, Builds R u w ∧ ∀ c, C c → residual R c w))) ↔
      ((∀ v, Builds R t v → ∃ w, Builds R u w ∧ SupportsAtLeast R v w) ∧
       (∀ w, Builds R u w → ∃ v, Builds R t v ∧ SupportsAtLeast R w v)) := by
    constructor
    · intro h
      exact ⟨(joint_branches_trees_imp_iff R t u).mp (fun C hC => (h C hC).mp),
        (joint_branches_trees_imp_iff R u t).mp (fun C hC => (h C hC).mpr)⟩
    · rintro ⟨htu, hut⟩ C hC
      exact ⟨(joint_branches_trees_imp_iff R t u).mpr htu C hC,
        (joint_branches_trees_imp_iff R u t).mpr hut C hC⟩
  exact h1.trans (joint_iff_iff_supportsAtLeast R (Builds R t) (Builds R u)).symm

/-- A singleton family `{Q}` reduces `Joint` to single-use `Hit`. -/
theorem joint_singleton_iff_hit (X Q : V → Prop) :
    Joint X (fun Q' => Q' = Q) ↔ Hit X Q := by
  constructor
  · rintro ⟨v, hvX, hvF⟩
    exact ⟨v, hvX, hvF Q rfl⟩
  · rintro ⟨v, hvX, hvQ⟩
    exact ⟨v, hvX, fun Q' hEq => by rw [hEq]; exact hvQ⟩

/-- Mutual joint-reuse replaceability always implies single-use contextual
equivalence `Equiv (Possible R)`. -/
theorem equiv_of_joint_iff (R : Law P V) (t u : Tree P)
    (h : ∀ F : (V → Prop) → Prop, (∀ Q, F Q → Need R Q) →
      (Joint (Builds R t) F ↔ Joint (Builds R u) F)) :
    Equiv (Possible R) t u := by
  refine (equiv_iff_hit R t u).mpr fun Q hQ => ?_
  have hsingle := h (fun Q' => Q' = Q) (fun Q' hEq => by rw [hEq]; exact hQ)
  exact (joint_singleton_iff_hit (Builds R t) Q).symm.trans
    (hsingle.trans (joint_singleton_iff_hit (Builds R u) Q))

/-- Branch-context form of `equiv_of_joint_iff`. -/
theorem equiv_of_joint_branches_iff (R : Law P V) (t u : Tree P)
    (h : ∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
      ((∃ v, Builds R t v ∧ ∀ c, C c → residual R c v) ↔
       (∃ w, Builds R u w ∧ ∀ c, C c → residual R c w))) :
    Equiv (Possible R) t u :=
  equiv_of_joint_iff R t u ((joint_branches_trees_iff_iff_joint R t u).mp h)

/-! ### Greatest Elements, Collapse to Single-Use Equivalence, and Determinacy -/

/-- Pointwise feasibility of every `Need R`-family `F` (including empty `F`)
collapses to joint feasibility in `X` if and only if `X` has a greatest element
under `SupportsAtLeast R`. Allowing `F` to be empty rules out empty `X`. -/
theorem pointwise_hit_imp_joint_iff_hasMax (R : Law P V) (X : V → Prop) :
    (∀ F : (V → Prop) → Prop,
      (∀ Q, F Q → Need R Q) → (∀ Q, F Q → Hit X Q) → Joint X F) ↔
      HasMax R X := by
  constructor
  · intro h
    rcases h (fun Q => Need R Q ∧ Hit X Q) (fun _ hQ => hQ.1)
        (fun _ hQ => hQ.2) with ⟨v, hvX, hvF⟩
    exact ⟨v, hvX, fun w hwX Q hNeed hQw => hvF Q ⟨hNeed, ⟨w, hwX, hQw⟩⟩⟩
  · rintro ⟨v, hvX, hvMax⟩ F hNeed hHit
    refine ⟨v, hvX, fun Q hFQ => ?_⟩
    rcases hHit Q hFQ with ⟨w, hwX, hQw⟩
    exact hvMax w hwX Q (hNeed Q hFQ) hQw

/-- Tree-level form of `pointwise_hit_imp_joint_iff_hasMax`: whenever every
context in a feasible family `C` (possibly empty) can individually plug `t`,
a single value built by `t` satisfies all of `C` simultaneously iff `Builds R t`
has a greatest element under `SupportsAtLeast R`. -/
theorem pointwise_possible_imp_joint_branches_iff_hasMax (R : Law P V) (t : Tree P) :
    (∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
      (∀ c, C c → Possible R (plug c t)) →
      ∃ v, Builds R t v ∧ ∀ c, C c → residual R c v) ↔
      HasMax R (Builds R t) := by
  constructor
  · intro h
    rcases h (fun c => Uses (Possible R) c ∧ Possible R (plug c t))
        (fun _ hc => hc.1) (fun _ hc => hc.2) with ⟨v, hv, hvC⟩
    refine ⟨v, hv, fun w hw Q hNeed hQw => ?_⟩
    rcases (need_iff R t Q).mp hNeed with ⟨c, hcUses, hQeq⟩
    rw [hQeq] at hQw
    rw [hQeq]
    have hPoss : Possible R (plug c t) :=
      (possible_plug_iff_hit R c t).mpr ⟨w, hw, hQw⟩
    exact hvC c ⟨hcUses, hPoss⟩
  · rintro ⟨v, hv, hvMax⟩ C hC hPoss
    refine ⟨v, hv, fun c hc => ?_⟩
    rcases (possible_plug_iff_hit R c t).mp (hPoss c hc) with ⟨w, hw, hcw⟩
    have hNeed : Need R (residual R c) :=
      (need_iff R t (residual R c)).mpr ⟨c, hC c hc, rfl⟩
    exact hvMax w hw (residual R c) hNeed hcw

/-- When the target set `Y` has a greatest element, single-use `Hit` implication
across `Need R` is already sufficient for arbitrary joint-reuse replacement. -/
theorem hit_imp_iff_joint_imp_of_hasMax (R : Law P V) (X Y : V → Prop)
    (hY : HasMax R Y) :
    (∀ Q, Need R Q → Hit X Q → Hit Y Q) ↔
      (∀ F : (V → Prop) → Prop, (∀ Q, F Q → Need R Q) → Joint X F → Joint Y F) := by
  constructor
  · intro hHit F hF hJX
    refine (pointwise_hit_imp_joint_iff_hasMax R Y).mpr hY F hF fun Q hFQ => ?_
    rcases hJX with ⟨v, hvX, hvF⟩
    exact hHit Q (hF Q hFQ) ⟨v, hvX, hvF Q hFQ⟩
  · intro hJoint Q hQ hHitX
    have hsingle := hJoint (fun Q' => Q' = Q) (by intro Q' hEq; rw [hEq]; exact hQ)
    exact (joint_singleton_iff_hit Y Q).mp
      (hsingle ((joint_singleton_iff_hit X Q).mpr hHitX))

/-- When both `Builds R t` and `Builds R u` have greatest elements under
`SupportsAtLeast R`, single-use equivalence `Equiv (Possible R) t u` coincides
with mutual replaceability under arbitrary `Need R` joint reuse. -/
theorem equiv_iff_joint_of_hasMax (R : Law P V) {t u : Tree P}
    (ht : HasMax R (Builds R t)) (hu : HasMax R (Builds R u)) :
    Equiv (Possible R) t u ↔
      ∀ F : (V → Prop) → Prop, (∀ Q, F Q → Need R Q) →
        (Joint (Builds R t) F ↔ Joint (Builds R u) F) := by
  constructor
  · intro heq F hF
    have hhit := (equiv_iff_hit R t u).mp heq
    exact ⟨(hit_imp_iff_joint_imp_of_hasMax R (Builds R t) (Builds R u) hu).mp
        (fun Q hQ => (hhit Q hQ).mp) F hF,
      (hit_imp_iff_joint_imp_of_hasMax R (Builds R u) (Builds R t) ht).mp
        (fun Q hQ => (hhit Q hQ).mpr) F hF⟩
  · intro h
    exact equiv_of_joint_iff R t u h

/-- Actual-branch form of `equiv_iff_joint_of_hasMax`. -/
theorem equiv_iff_joint_branches_of_hasMax (R : Law P V) {t u : Tree P}
    (ht : HasMax R (Builds R t)) (hu : HasMax R (Builds R u)) :
    Equiv (Possible R) t u ↔
      ∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
        ((∃ v, Builds R t v ∧ ∀ c, C c → residual R c v) ↔
         (∃ w, Builds R u w ∧ ∀ c, C c → residual R c w)) :=
  (equiv_iff_joint_of_hasMax R ht hu).trans (joint_branches_trees_iff_iff_joint R t u).symm

/-- Under a determinate law, every possible tree has a greatest built value
(in fact, a unique one). -/
theorem hasMax_of_determinate_possible {R : Law P V} (hR : Determinate R)
    {t : Tree P} (ht : Possible R t) : HasMax R (Builds R t) := by
  rcases ht with ⟨v, hv⟩
  refine ⟨v, hv, fun w hw => ?_⟩
  rw [builds_unique hR hw hv]
  exact supportsAtLeast_refl R v

private theorem joint_imp_of_determinate_equiv {R : Law P V} (hR : Determinate R)
    {t u : Tree P} (heq : Equiv (Possible R) t u)
    (F : (V → Prop) → Prop) (hF : ∀ Q, F Q → Need R Q) :
    Joint (Builds R t) F → Joint (Builds R u) F := by
  rintro ⟨v, hv, hvF⟩
  rcases (equiv_now heq).mp ⟨v, hv⟩ with ⟨w, hw⟩
  refine ⟨w, hw, fun Q hFQ => ?_⟩
  rcases ((equiv_iff_hit R t u).mp heq Q (hF Q hFQ)).mp
      ⟨v, hv, hvF Q hFQ⟩ with ⟨w', hw', hQw'⟩
  have hww : w' = w := builds_unique hR hw' hw
  rw [← hww]
  exact hQw'

/-- Under a determinate law `R`, single-use equivalence `Equiv (Possible R) t u`
coincides with mutual joint-reuse replaceability for **all** trees `t` and `u`.
For impossible trees, `equiv_now` (corresponding to the empty context `[]` /
top residual `fun _ => True`) ensures `Builds R t` and `Builds R u` are both
empty, so both sides of `Joint` are false. -/
theorem equiv_iff_joint_of_determinate {R : Law P V} (hR : Determinate R)
    (t u : Tree P) :
    Equiv (Possible R) t u ↔
      ∀ F : (V → Prop) → Prop, (∀ Q, F Q → Need R Q) →
        (Joint (Builds R t) F ↔ Joint (Builds R u) F) := by
  constructor
  · intro heq F hF
    exact ⟨joint_imp_of_determinate_equiv hR heq F hF,
      joint_imp_of_determinate_equiv hR ((equiv_eqv (Possible R)).symm heq) F hF⟩
  · intro h
    exact equiv_of_joint_iff R t u h

/-- Actual-branch form of `equiv_iff_joint_of_determinate`, for all trees `t`
and `u`. -/
theorem equiv_iff_joint_branches_of_determinate {R : Law P V} (hR : Determinate R)
    (t u : Tree P) :
    Equiv (Possible R) t u ↔
      ∀ C : List (Frame P) → Prop, (∀ c, C c → Uses (Possible R) c) →
        ((∃ v, Builds R t v ∧ ∀ c, C c → residual R c v) ↔
         (∃ w, Builds R u w ∧ ∀ c, C c → residual R c w)) :=
  (equiv_iff_joint_of_determinate hR t u).trans
    (joint_branches_trees_iff_iff_joint R t u).symm

/-! ### Finite-Target Reduction to Finite Families of Requirements -/

private theorem exists_need_list_separating (R : Law P V) {Y : V → Prop} {v : V}
    (hsep : ∀ w, Y w → ∃ Q, Need R Q ∧ Q v ∧ ¬ Q w) (l : List V) :
    ∃ qs : List (V → Prop),
      (∀ Q, Q ∈ qs → Need R Q ∧ Q v) ∧
      (∀ w, w ∈ l → Y w → ∃ Q, Q ∈ qs ∧ ¬ Q w) := by
  induction l with
  | nil =>
    exact ⟨[], (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons w ws ih =>
    rcases ih with ⟨qs, hqs, hws⟩
    by_cases hwY : Y w
    · rcases hsep w hwY with ⟨Q, hNeed, hQv, hnotQw⟩
      refine ⟨Q :: qs, ?_, ?_⟩
      · intro Q' hQ'
        cases hQ' with
        | head => exact ⟨hNeed, hQv⟩
        | tail _ hmem => exact hqs Q' hmem
      · intro w' hw' hw'Y
        cases hw' with
        | head => exact ⟨Q, List.Mem.head qs, hnotQw⟩
        | tail _ hmem =>
          rcases hws w' hmem hw'Y with ⟨Q', hQ'mem, hnotQ'w'⟩
          exact ⟨Q', List.Mem.tail Q hQ'mem, hnotQ'w'⟩
    · refine ⟨qs, hqs, ?_⟩
      intro w' hw' hw'Y
      cases hw' with
      | head => exact False.elim (hwY hw'Y)
      | tail _ hmem => exact hws w' hmem hw'Y

private theorem exists_branch_list_of_need_list (R : Law P V) (t₀ : Tree P)
    (qs : List (V → Prop)) (hqs : ∀ Q, Q ∈ qs → Need R Q) :
    ∃ cs : List (List (Frame P)),
      (∀ c, c ∈ cs → Uses (Possible R) c) ∧
      (∀ Q, Q ∈ qs → ∃ c, c ∈ cs ∧ Q = residual R c) ∧
      (∀ c, c ∈ cs → ∃ Q, Q ∈ qs ∧ Q = residual R c) := by
  induction qs with
  | nil =>
    exact ⟨[], (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons Q qs' ih =>
    rcases (need_iff R t₀ Q).mp (hqs Q (List.Mem.head qs')) with ⟨c, hcUses, hQeq⟩
    rcases ih (fun Q' hQ' => hqs Q' (List.Mem.tail Q hQ')) with
      ⟨cs', hcs'Uses, hq2c, hc2q⟩
    refine ⟨c :: cs', ?_, ?_, ?_⟩
    · intro c' hc'
      cases hc' with
      | head => exact hcUses
      | tail _ hmem => exact hcs'Uses c' hmem
    · intro Q' hQ'
      cases hQ' with
      | head => exact ⟨c, List.Mem.head cs', hQeq⟩
      | tail _ hmem =>
        rcases hq2c Q' hmem with ⟨c', hc'mem, hEq⟩
        exact ⟨c', List.Mem.tail c hc'mem, hEq⟩
    · intro c' hc'
      cases hc' with
      | head => exact ⟨Q, List.Mem.head qs', hQeq⟩
      | tail _ hmem =>
        rcases hc2q c' hmem with ⟨Q', hQ'mem, hEq⟩
        exact ⟨Q', List.Mem.tail Q hQ'mem, hEq⟩

/-- When the target value set `Y` is covered by a finite list `ys : List V`,
testing finite lists of `Need R` requirements suffices to characterize value
dominance `∀ v, X v → ∃ w, Y w ∧ SupportsAtLeast R v w`. -/
theorem finite_joint_imp_iff_supportsAtLeast (R : Law P V) (X Y : V → Prop)
    (ys : List V) (hY : ∀ w, Y w → w ∈ ys) :
    (∀ qs : List (V → Prop), (∀ Q, Q ∈ qs → Need R Q) →
      Joint X (fun Q => Q ∈ qs) → Joint Y (fun Q => Q ∈ qs)) ↔
      (∀ v, X v → ∃ w, Y w ∧ SupportsAtLeast R v w) := by
  constructor
  · intro h v hvX
    apply Classical.byContradiction
    intro hno
    have hsep : ∀ w, Y w → ∃ Q, Need R Q ∧ Q v ∧ ¬ Q w := fun w hwY =>
      Classical.byContradiction fun hnone =>
        hno ⟨w, hwY, fun Q hNeed hQv =>
          Classical.byContradiction fun hnotQw =>
            hnone ⟨Q, hNeed, hQv, hnotQw⟩⟩
    rcases exists_need_list_separating R hsep ys with ⟨qs, hqs, hcov⟩
    rcases h qs (fun Q hQ => (hqs Q hQ).1)
        ⟨v, hvX, fun Q hQ => (hqs Q hQ).2⟩ with ⟨w, hwY, hwqs⟩
    rcases hcov w (hY w hwY) hwY with ⟨Q, hQmem, hnotQw⟩
    exact hnotQw (hwqs Q hQmem)
  · intro h qs hqs hJX
    exact (joint_imp_iff_supportsAtLeast R X Y).mpr h (fun Q => Q ∈ qs) hqs hJX

/-- Under a finite cover of `Y`, finite-list `Need R` replacement is equivalent
to arbitrary (possibly infinite) `Need R`-family replacement. -/
theorem finite_joint_imp_iff_joint_imp (R : Law P V) (X Y : V → Prop)
    (ys : List V) (hY : ∀ w, Y w → w ∈ ys) :
    (∀ qs : List (V → Prop), (∀ Q, Q ∈ qs → Need R Q) →
      Joint X (fun Q => Q ∈ qs) → Joint Y (fun Q => Q ∈ qs)) ↔
      (∀ F : (V → Prop) → Prop, (∀ Q, F Q → Need R Q) → Joint X F → Joint Y F) :=
  (finite_joint_imp_iff_supportsAtLeast R X Y ys hY).trans
    (joint_imp_iff_supportsAtLeast R X Y).symm

/-- Actual-branch form of `finite_joint_imp_iff_supportsAtLeast`: when `Y` is
covered by a finite list `ys`, checking finite lists of feasible contexts
`Uses (Possible R)` suffices. -/
theorem finite_joint_branches_imp_iff (R : Law P V) (t₀ : Tree P) (X Y : V → Prop)
    (ys : List V) (hY : ∀ w, Y w → w ∈ ys) :
    (∀ cs : List (List (Frame P)), (∀ c, c ∈ cs → Uses (Possible R) c) →
      (∃ v, X v ∧ ∀ c, c ∈ cs → residual R c v) →
      ∃ w, Y w ∧ ∀ c, c ∈ cs → residual R c w) ↔
      (∀ v, X v → ∃ w, Y w ∧ SupportsAtLeast R v w) := by
  constructor
  · intro h
    refine (finite_joint_imp_iff_supportsAtLeast R X Y ys hY).mp fun qs hqs hJX => ?_
    rcases hJX with ⟨v, hvX, hvqs⟩
    rcases exists_branch_list_of_need_list R t₀ qs hqs with
      ⟨cs, hcsUses, hq2c, hc2q⟩
    have hvcs : ∀ c, c ∈ cs → residual R c v := by
      intro c hc
      rcases hc2q c hc with ⟨Q, hQmem, hEq⟩
      rw [← hEq]
      exact hvqs Q hQmem
    rcases h cs hcsUses ⟨v, hvX, hvcs⟩ with ⟨w, hwY, hwcs⟩
    refine ⟨w, hwY, fun Q hQ => ?_⟩
    rcases hq2c Q hQ with ⟨c, hcmem, hEq⟩
    rw [hEq]
    exact hwcs c hcmem
  · intro h cs hcs hJX
    rcases hJX with ⟨v, hvX, hvcs⟩
    rcases h v hvX with ⟨w, hwY, hvw⟩
    refine ⟨w, hwY, fun c hc => ?_⟩
    have hNeed : Need R (residual R c) :=
      (need_iff R t₀ (residual R c)).mpr ⟨c, hcs c hc, rfl⟩
    exact hvw (residual R c) hNeed (hvcs c hc)

end

end Intrinsic.Formation
