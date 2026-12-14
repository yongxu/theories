import Inquiry
import Matching

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v w

/-!
# Non-Circular Inductive Derivation of Distinctions (`Split`)

To analyze how distinctions arise from an abstract inquiry `F` without presupposing
`F.Same`, we define `F.Split` inductively from atomic and counterfactual step
disagreements. Under a locality relation `dep`, induction on `F.Split` locates a
first difference (atomic or on constant targets `True`/`False`) inside any `dep`-closed
set containing both points. This yields local and global collapse criteria and
specializes directly to relational `May` inquiries.
-/

variable {H : Type u} {C : Type v} {I : Type w}

/-- Non-circular inductive derivation of distinguishability in `F`:
a distinction either arises immediately from an atomic question (`now`), or from an
operation `F.pre i` applied to an arbitrary predicate `p` whose every disagreement
`¬ (p a ↔ p b)` is already supported by a strictly smaller derivation (`before`).
The premise `earlier` may require infinitely many well-founded branches; `Split`
compares over the full generated language and does not promise a finite test for
a given pair or a single shared temporal order. -/
inductive Split (F : Inquiry H C I) : H → H → Prop where
  | now {x y : H} (c : C) (diff : ¬ (F.ask c x ↔ F.ask c y)) : Split F x y
  | before {x y : H} (i : I) (p : H → Prop)
      (diff : ¬ (F.pre i p x ↔ F.pre i p y))
      (earlier : ∀ a b, ¬ (p a ↔ p b) → Split F a b) : Split F x y

variable (F : Inquiry H C I)

/-- Any `F`-stable relation `R` (not assumed symmetric or transitive) is disjoint
from `F.Split`. Proved directly by induction on the derivation of `F.Split`. -/
theorem not_split_of_stable {R : H → H → Prop} (hR : F.Stable R)
    {x y : H} (hxy : F.Split x y) : ¬ R x y := by
  induction hxy with
  | now c diff =>
    intro hRxy
    exact diff (hR.1 c hRxy)
  | before i p diff _ ih =>
    intro hRxy
    have hp : Invariant R p := fun a b hRab =>
      Classical.byContradiction fun hne => ih a b hne hRab
    exact diff (hR.2 i p hp hRxy)

/-- The complement of `F.Split` is `F`-stable, without assuming symmetry or
transitivity of `F.Split`. -/
theorem stable_not_split : F.Stable (fun x y => ¬ F.Split x y) := by
  constructor
  · intro c x y hns
    exact Classical.byContradiction fun diff => hns (Split.now c diff)
  · intro i p hp x y hns
    exact Classical.byContradiction fun diff =>
      hns (Split.before i p diff fun a b hne =>
        Classical.byContradiction fun hnsab => hne (hp hnsab))

/-- Non-derivability of a split coincides with indistinguishability `F.Same`. -/
theorem not_split_iff_same {x y : H} : ¬ F.Split x y ↔ F.Same x y :=
  ⟨fun hns => F.coarsest F.stable_not_split hns,
   fun hsame hsp => F.not_split_of_stable F.stable_same hsp hsame⟩

/-- Inductive distinguishability `F.Split` coincides with `¬ F.Same`. -/
theorem split_iff_not_same {x y : H} : F.Split x y ↔ ¬ F.Same x y :=
  ⟨fun hsp hsame => F.not_split_of_stable F.stable_same hsp hsame,
   fun hns => Classical.byContradiction fun hnsp =>
     hns (F.coarsest F.stable_not_split hnsp)⟩

/-- Any counterfactual target `p` whose disagreements are supported by `F.Split`
(as required by `Split.before`) is necessarily `F`-generated. -/
theorem generated_of_split_earlier {p : H → Prop}
    (earlier : ∀ a b, ¬ (p a ↔ p b) → F.Split a b) : F.Generated p :=
  (F.generated_iff p).mpr fun _ _ hab =>
    Classical.byContradiction fun hne =>
      F.not_split_of_stable F.stable_same (earlier _ _ hne) hab

/-- Exact characterization of `F.Generated` via `F.Split`: a predicate `p` is
`F`-generated if and only if every pair where `p` disagrees is split in `F`. -/
theorem generated_iff_split_earlier (p : H → Prop) :
    F.Generated p ↔ ∀ a b, ¬ (p a ↔ p b) → F.Split a b :=
  ⟨fun hp _ _ hne => F.split_iff_not_same.mpr fun hab => hne (hab p hp),
   F.generated_of_split_earlier⟩

/-! ## Locality and First-Difference Principle via `Split`-Induction -/

/-- `F.LocalOn dep` states that for every operation `i` and point `x`, the answer
`F.pre i p x` depends only on the truth values of `p` on `dep`-successors of `x`. -/
def LocalOn (F : Inquiry H C I) (dep : H → H → Prop) : Prop :=
  ∀ i x (p q : H → Prop),
    (∀ z, dep x z → (p z ↔ q z)) → (F.pre i p x ↔ F.pre i q x)

/-- Every inquiry is trivially local with respect to the universal dependency
relation `fun _ _ => True`. -/
theorem localOn_univ : F.LocalOn (fun _ _ => True) := by
  intro i x p q h
  have hpq : p = q := by
    funext z
    exact propext (h z trivial)
  rw [hpq]

/-- Forward closure of a subset `K : H → Prop` under a dependency relation `dep`. -/
def Closed (dep : H → H → Prop) (K : H → Prop) : Prop :=
  ∀ ⦃x y⦄, K x → dep x y → K y

/-- The smallest `dep`-forward-closed set containing both `x` and `y`. -/
def JointReach (dep : H → H → Prop) (x y : H) : H → Prop :=
  fun z => ∀ K, Closed dep K → K x → K y → K z

/-- The joint forward closure `JointReach dep x y` is forward-closed under `dep`. -/
theorem closed_jointReach (dep : H → H → Prop) (x y : H) :
    Closed dep (JointReach dep x y) :=
  fun _ _ hu huv K hK hx hy => hK (hu K hK hx hy) huv

/-- `F.FirstDiffAt a b` holds when `a` and `b` already differ on an atomic question
or on some operation `F.pre i` applied to a constant target (`True` or `False`). -/
def FirstDiffAt (F : Inquiry H C I) (a b : H) : Prop :=
  (∃ c, ¬ (F.ask c a ↔ F.ask c b)) ∨
  (∃ i, ¬ (F.pre i (fun _ => True) a ↔ F.pre i (fun _ => True) b) ∨
        ¬ (F.pre i (fun _ => False) a ↔ F.pre i (fun _ => False) b))

/-- Every first difference directly witnesses a `Split` derivation (without needing
locality). -/
theorem split_of_firstDiffAt {a b : H} (h : F.FirstDiffAt a b) : F.Split a b := by
  rcases h with ⟨c, hdiff⟩ | ⟨i, hT | hF⟩
  · exact Split.now c hdiff
  · exact Split.before i (fun _ => True) hT fun _ _ hne => False.elim (hne Iff.rfl)
  · exact Split.before i (fun _ => False) hF fun _ _ hne => False.elim (hne Iff.rfl)

/-- Local root of any distinction: under `F.LocalOn dep`, if `K` is forward-closed
under `dep` and `x, y ∈ K` are split in `F`, then some pair `a, b ∈ K` exhibits a
first difference (`F.FirstDiffAt a b`).
Proved by `Split`-induction: in `before i p`, if `p` varies on `dep x ∪ dep y` we
descend along the strict subderivation `earlier`; otherwise `p` is constant on
`dep x ∪ dep y` and locality replaces `p` by `True` or `False`. -/
theorem exists_firstDiffAt_of_split {dep : H → H → Prop} {K : H → Prop}
    (hloc : F.LocalOn dep) (hK : Closed dep K)
    {x y : H} (hx : K x) (hy : K y) (hxy : F.Split x y) :
    ∃ a b, K a ∧ K b ∧ F.FirstDiffAt a b := by
  induction hxy with
  | now c diff =>
    exact ⟨_, _, hx, hy, Or.inl ⟨c, diff⟩⟩
  | @before x y i p diff _ ih =>
    let S : H → Prop := fun z => dep x z ∨ dep y z
    have hSK : ∀ z, S z → K z := fun z hz => hz.elim (hK hx) (hK hy)
    cases Classical.em (∃ u v, S u ∧ S v ∧ ¬ (p u ↔ p v)) with
    | inl hvar =>
      rcases hvar with ⟨u, v, hSu, hSv, hne⟩
      exact ih u v hne (hSK u hSu) (hSK v hSv)
    | inr hconst =>
      cases Classical.em (∃ u, S u ∧ p u) with
      | inl hpos =>
        rcases hpos with ⟨u, hSu, hpu⟩
        have hTrue : ∀ z, S z → (p z ↔ True) := fun z hSz =>
          ⟨fun _ => trivial, fun _ =>
            Classical.byContradiction fun hnpz =>
              hconst ⟨u, z, hSu, hSz, fun heq => hnpz (heq.mp hpu)⟩⟩
        have hxT : F.pre i p x ↔ F.pre i (fun _ => True) x :=
          hloc i x p (fun _ => True) fun z hxz => hTrue z (Or.inl hxz)
        have hyT : F.pre i p y ↔ F.pre i (fun _ => True) y :=
          hloc i y p (fun _ => True) fun z hyz => hTrue z (Or.inr hyz)
        exact ⟨x, y, hx, hy,
          Or.inr ⟨i, Or.inl fun h => diff (hxT.trans (h.trans hyT.symm))⟩⟩
      | inr hneg =>
        have hFalse : ∀ z, S z → (p z ↔ False) := fun z hSz =>
          ⟨fun hpz => hneg ⟨z, hSz, hpz⟩, False.elim⟩
        have hxF : F.pre i p x ↔ F.pre i (fun _ => False) x :=
          hloc i x p (fun _ => False) fun z hxz => hFalse z (Or.inl hxz)
        have hyF : F.pre i p y ↔ F.pre i (fun _ => False) y :=
          hloc i y p (fun _ => False) fun z hyz => hFalse z (Or.inr hyz)
        exact ⟨x, y, hx, hy,
          Or.inr ⟨i, Or.inr fun h => diff (hxF.trans (h.trans hyF.symm))⟩⟩

/-- In particular, the root of any split `F.Split x y` lies in the joint forward
closure `JointReach dep x y` of `x` and `y`. -/
theorem exists_firstDiffAt_in_jointReach {dep : H → H → Prop}
    (hloc : F.LocalOn dep) {x y : H} (hxy : F.Split x y) :
    ∃ a b, JointReach dep x y a ∧ JointReach dep x y b ∧ F.FirstDiffAt a b :=
  F.exists_firstDiffAt_of_split hloc (closed_jointReach dep x y)
    (fun _ _ hx _ => hx) (fun _ _ _ hy => hy) hxy

/-- Local first-difference equivalence on any `dep`-closed set `K`:
a split exists within `K` if and only if a first difference exists within `K`. -/
theorem exists_split_on_iff {dep : H → H → Prop} {K : H → Prop}
    (hloc : F.LocalOn dep) (hK : Closed dep K) :
    (∃ x y, K x ∧ K y ∧ F.Split x y) ↔
      ∃ a b, K a ∧ K b ∧ F.FirstDiffAt a b :=
  ⟨fun ⟨_, _, hx, hy, hxy⟩ => F.exists_firstDiffAt_of_split hloc hK hx hy hxy,
   fun ⟨a, b, ha, hb, hdiff⟩ => ⟨a, b, ha, hb, F.split_of_firstDiffAt hdiff⟩⟩

/-- Local total-collapse criterion on any `dep`-closed set `K`:
all pairs in `K` are `F.Same` if and only if every atomic question is constant on `K`
and every operation `F.pre i` is constant on `K` for the two constant targets `True`
and `False`. Taking `dep := fun _ _ => True` and `K := fun _ => True` recovers the
global collapse theorem. -/
theorem all_same_on_iff {dep : H → H → Prop} {K : H → Prop}
    (hloc : F.LocalOn dep) (hK : Closed dep K) :
    (∀ x y, K x → K y → F.Same x y) ↔
      (∀ c x y, K x → K y → (F.ask c x ↔ F.ask c y)) ∧
        ∀ i x y, K x → K y →
          (F.pre i (fun _ => True) x ↔ F.pre i (fun _ => True) y) ∧
          (F.pre i (fun _ => False) x ↔ F.pre i (fun _ => False) y) := by
  constructor
  · intro hall
    have hno : ¬ ∃ a b, K a ∧ K b ∧ F.FirstDiffAt a b := by
      intro hex
      rcases (F.exists_split_on_iff hloc hK).mpr hex with ⟨x, y, hx, hy, hsp⟩
      exact (F.split_iff_not_same.mp hsp) (hall x y hx hy)
    exact ⟨fun c x y hx hy => Classical.byContradiction fun h =>
             hno ⟨x, y, hx, hy, Or.inl ⟨c, h⟩⟩,
           fun i x y hx hy =>
             ⟨Classical.byContradiction fun h =>
                hno ⟨x, y, hx, hy, Or.inr ⟨i, Or.inl h⟩⟩,
              Classical.byContradiction fun h =>
                hno ⟨x, y, hx, hy, Or.inr ⟨i, Or.inr h⟩⟩⟩⟩
  · rintro ⟨hask, hpre⟩ x y hx hy
    exact Classical.byContradiction fun hns => by
      have hsp : F.Split x y := F.split_iff_not_same.mpr hns
      rcases (F.exists_split_on_iff hloc hK).mp ⟨x, y, hx, hy, hsp⟩ with
        ⟨a, b, ha, hb, hdiff⟩
      rcases hdiff with ⟨c, h⟩ | ⟨i, hT | hF⟩
      · exact h (hask c a b ha hb)
      · exact hT (hpre i a b ha hb).1
      · exact hF (hpre i a b ha hb).2

/-- Global total-collapse criterion for `F.Same`: all histories are `F.Same`
if and only if every atomic question is constant and every operation `F.pre i` is
constant on the two constant targets `True` and `False`. -/
theorem all_same_iff :
    (∀ x y, F.Same x y) ↔
      (∀ c x y, F.ask c x ↔ F.ask c y) ∧
        ∀ i x y,
          (F.pre i (fun _ => True) x ↔ F.pre i (fun _ => True) y) ∧
          (F.pre i (fun _ => False) x ↔ F.pre i (fun _ => False) y) := by
  have h := F.all_same_on_iff (dep := fun _ _ => True) (K := fun _ => True)
    F.localOn_univ (fun _ _ _ _ => trivial)
  constructor
  · intro hall
    rcases h.mp (fun x y _ _ => hall x y) with ⟨hask, hpre⟩
    exact ⟨fun c x y => hask c x y trivial trivial,
           fun i x y => hpre i x y trivial trivial⟩
  · rintro ⟨hask, hpre⟩ x y
    exact h.mpr ⟨fun c x y _ _ => hask c x y,
                 fun i x y _ _ => hpre i x y⟩ x y trivial trivial

/-! ## Specialization to Relational `May` Inquiries -/

/-- A relational `May` inquiry is locally determined by its union step relation
`fun x z => ∃ a, r a x z`. -/
theorem localOn_may {A : Type w} (ask : C → H → Prop) (r : A → H → H → Prop) :
    (may ask r).LocalOn (fun x z => ∃ a, r a x z) := by
  intro a x p q h
  constructor
  · rintro ⟨z, hxz, hpz⟩
    exact ⟨z, hxz, (h z ⟨a, hxz⟩).mp hpz⟩
  · rintro ⟨z, hxz, hqz⟩
    exact ⟨z, hxz, (h z ⟨a, hxz⟩).mpr hqz⟩

/-- In a relational `May` inquiry, `May (r a) (fun _ => False)` is identically false
and `May (r a) (fun _ => True)` coincides with `Live (r a)`, so a first difference is
either an atomic-question difference or an enabling (`Live`) difference. -/
theorem firstDiffAt_may_iff {A : Type w}
    {ask : C → H → Prop} {r : A → H → H → Prop} {a b : H} :
    (may ask r).FirstDiffAt a b ↔
      (∃ c, ¬ (ask c a ↔ ask c b)) ∨
      (∃ act, ¬ (Live (r act) a ↔ Live (r act) b)) := by
  have htrue : ∀ act u, May (r act) (fun _ => True) u ↔ Live (r act) u := fun _ _ =>
    ⟨fun ⟨z, hxz, _⟩ => ⟨z, hxz⟩, fun ⟨z, hxz⟩ => ⟨z, hxz, trivial⟩⟩
  constructor
  · rintro (⟨c, hc⟩ | ⟨act, hT | hF⟩)
    · exact Or.inl ⟨c, hc⟩
    · refine Or.inr ⟨act, fun hlive => hT ?_⟩
      exact (htrue act a).trans (hlive.trans (htrue act b).symm)
    · exact False.elim (hF ⟨fun ha => False.elim (strict_may (r act) a ha),
                            fun hb => False.elim (strict_may (r act) b hb)⟩)
  · rintro (⟨c, hc⟩ | ⟨act, hlive⟩)
    · exact Or.inl ⟨c, hc⟩
    · refine Or.inr ⟨act, Or.inl fun hT => hlive ?_⟩
      exact (htrue act a).symm.trans (hT.trans (htrue act b))

/-- For a relational `May` inquiry, if all initial atomic questions are constant, then
any two eventually distinguishable histories witness an enabling (`Live`) difference
between two histories within their joint reachable set. -/
theorem exists_live_diff_of_not_same_may {A : Type w}
    {ask : C → H → Prop} {r : A → H → H → Prop}
    (hconst : ∀ c a b, ask c a ↔ ask c b)
    {x y : H} (hne : ¬ (may ask r).Same x y) :
    ∃ a b,
      JointReach (fun u v => ∃ act, r act u v) x y a ∧
      JointReach (fun u v => ∃ act, r act u v) x y b ∧
      ∃ act, ¬ (Live (r act) a ↔ Live (r act) b) := by
  have hsp : (may ask r).Split x y := (may ask r).split_iff_not_same.mpr hne
  rcases (may ask r).exists_firstDiffAt_in_jointReach (localOn_may ask r) hsp with
    ⟨a, b, ha, hb, hdiff⟩
  rcases firstDiffAt_may_iff.mp hdiff with ⟨c, hc⟩ | hlive
  · exact False.elim (hc (hconst c a b))
  · exact ⟨a, b, ha, hb, hlive⟩

/-- For any atomic questions `ask` and transition family `r : A → H → H → Prop`,
all histories are `(may ask r).Same` iff every atomic question is constant across `H`
and every action's continuation liveness `Live (r a)` is constant across `H`. -/
theorem all_same_may_iff {A : Type w}
    (ask : C → H → Prop) (r : A → H → H → Prop) :
    (∀ x y, (may ask r).Same x y) ↔
      (∀ c x y, ask c x ↔ ask c y) ∧ ∀ a x y, Live (r a) x ↔ Live (r a) y := by
  let F := may ask r
  constructor
  · intro hall
    have hno : ∀ a b, ¬ F.FirstDiffAt a b := fun a b hdiff =>
      (F.split_iff_not_same.mp (F.split_of_firstDiffAt hdiff)) (hall a b)
    exact ⟨fun c a b => Classical.byContradiction fun hc =>
             hno a b (firstDiffAt_may_iff.mpr (Or.inl ⟨c, hc⟩)),
           fun act a b => Classical.byContradiction fun hlive =>
             hno a b (firstDiffAt_may_iff.mpr (Or.inr ⟨act, hlive⟩))⟩
  · rintro ⟨hask, hlive⟩ x y
    exact Classical.byContradiction fun hns => by
      have hsp : F.Split x y := F.split_iff_not_same.mpr hns
      rcases F.exists_firstDiffAt_of_split F.localOn_univ (fun _ _ _ _ => trivial)
        trivial trivial hsp with ⟨a, b, _, _, hdiff⟩
      rcases firstDiffAt_may_iff.mp hdiff with ⟨c, hc⟩ | ⟨act, hact⟩
      · exact hc (hask c a b)
      · exact hact (hlive act a b)

end Intrinsic.Inquiry
