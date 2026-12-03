import DaoliUCIC.Consistency

set_option warningAsError true
set_option genInjectivity false
set_option backward.match.sparseCases false

/-! At source bound two, the finite tower validates marked product formation
and pointwise semantic typing provides the families needed under binders.
The closed products in `bottoms_typed` test whether the mark can be recovered
from the carrier: their sorts differ, but both carriers have no inhabitants.
`tagged_mem_propU_iff` gives the exact effect of tagging the inhabitants.
A derivation-to-marking coherence theorem and the standard recursor model
remain necessary for the consistency argument. -/

namespace DaoliUCIC.Plane1Closure

open AczelV AczelConsistency AczelBoundedUniverses

universe u

/-- Product closure at each positive sort occurring in a bound-two judgment. -/
structure BoundedTower : Prop where
  hPi1 : PiClosed sort1
  hPi2 : PiClosed sort2
  hPi3 : PiClosed sort3

/-- Tag each element of a carrier, including graphs whose domain is empty. -/
def tagImage (G : AczelV.{u}) : AczelV.{u} :=
  .mk G.Index (fun i => pair (singleton empty) (G.child i))

theorem mem_tagImage {v G : AczelV.{u}} :
    v ∈v tagImage G ↔ ∃ g, g ∈v G ∧ v ≈v pair (singleton empty) g := by
  constructor
  · intro ⟨i, hi⟩
    exact ⟨_, mem_child G i, hi⟩
  · intro ⟨g, hg, he⟩
    obtain ⟨i, hi⟩ := mem_iff.mp hg
    exact ⟨i, equiv_trans he (pair_equiv_iff.mpr ⟨equiv_refl _, hi⟩)⟩

theorem tagged_value_not_empty {v G : AczelV.{u}} (hv : v ∈v tagImage G) : ¬ v ≈v empty := by
  obtain ⟨g, _, he⟩ := mem_tagImage.mp hv
  exact fun h => AczelModelBoundary.pair_not_equiv_empty _ g (equiv_trans (equiv_symm he) h)

theorem equiv_false_of_no_member {G : AczelV.{u}} (h : ∀ x, ¬ x ∈v G) : G ≈v propSet False :=
  ext.mp fun x => ⟨fun hx => (h x hx).elim, fun hx => (propSet_false_empty x hx).elim⟩

/-- Tags distinguish each data value from an erased proof. An uninhabited
tagged carrier still represents the false proposition by extensionality. -/
theorem tagged_mem_propU_iff {G : AczelV.{u}} : tagImage G ∈v propU ↔ ¬ ∃ g, g ∈v G := by
  constructor
  · intro h ⟨g, hg⟩
    have ht := mem_tagImage.mpr ⟨g, hg, equiv_refl _⟩
    exact tagged_value_not_empty ht (AczelModelBoundary.member_of_propU_is_proof_irrelevant h ht)
  · intro h
    apply (mem_congr_left (equiv_false_of_no_member (G := tagImage G) ?_)).mpr
      (propSet_mem_propU False)
    intro v hv
    obtain ⟨g, hg, _⟩ := mem_tagImage.mp hv
    exact h ⟨g, hg⟩

theorem tagged_isPropSet_iff {G : Val} : IsPropSet (tagImage G) ↔ ¬ ∃ g, g ∈v G :=
  isPropSet_iff.trans tagged_mem_propU_iff

theorem sort1_transitive {x X : Val} (hx : x ∈v X) (hX : X ∈v sort1) : x ∈v sort1 :=
  lift_transitive (fun _ _ h hU =>
    lift_transitive (fun _ _ h' hU' => typeU_transitive h' hU') h hU) hx hX

theorem propSet_mem_sort1 (P : Prop) : (propSet P : Val) ∈v sort1 :=
  sort1_transitive (propSet_isPropSet P) sort0_mem_sort1

/-- The object terms ∀ A : Type 0, A and ∀ P : Prop, P have distinct sorts. -/
def dataBottom : Term := .piClean .type0 (.var 0)
def proofBottom : Term := .piClean .prop (.var 0)

theorem dataBottom_checked : checkClosedTermBounded 2 4 VerifiedEnv.standard
    dataBottom (.sort BoundedExamples.two) .cleanS1 = true := rfl

theorem proofBottom_checked : checkClosedTermBounded 2 4 VerifiedEnv.standard
    proofBottom .prop .cleanS1 = true := rfl

theorem bottoms_typed :
    (∃ eff, HasTypeLe 2 VerifiedEnv.standard [] dataBottom (.sort BoundedExamples.two) eff) ∧
    (∃ eff, HasTypeLe 2 VerifiedEnv.standard [] proofBottom .prop eff) := by
  obtain ⟨d, hd, _⟩ := checkClosedTermBounded_sound dataBottom_checked
  obtain ⟨p, hp, _⟩ := checkClosedTermBounded_sound proofBottom_checked
  exact ⟨⟨d, hd⟩, ⟨p, hp⟩⟩

private theorem id_ext (A : AczelV.{u}) : FamilyExt A id := fun _ _ _ _ he => he

theorem no_member_dataBottom (f : Val) : ¬ f ∈v piSet sort1 id := by
  intro hf
  obtain ⟨y, _, hy⟩ := app_exists (id_ext sort1) hf (propSet_mem_sort1 False)
  exact propSet_false_empty y hy

theorem no_member_proofBottom (f : Val) : ¬ f ∈v propPiSet sort0 id := by
  intro hf
  obtain ⟨y, hy⟩ := propPiSet_elim hf (propSet_isPropSet False)
  exact propSet_false_empty y hy

theorem bottoms_equiv : piSet sort1 id ≈v propPiSet sort0 id :=
  equiv_trans (equiv_false_of_no_member no_member_dataBottom)
    (equiv_symm (equiv_false_of_no_member no_member_proofBottom))

theorem tagged_bottoms_equiv : tagImage (piSet sort1 id) ≈v propPiSet sort0 id := by
  apply ext.mp
  intro v
  constructor
  · intro hv
    obtain ⟨f, hf, _⟩ := mem_tagImage.mp hv
    exact (no_member_dataBottom f hf).elim
  · intro hv
    exact (no_member_proofBottom v hv).elim

theorem tagged_dataBottom_isPropSet : IsPropSet (tagImage (piSet sort1 id)) :=
  tagged_isPropSet_iff.mpr fun ⟨f, hf⟩ => no_member_dataBottom f hf

/-- No equivalence-invariant predicate on these decoded carriers separates
the two closed products according to the sorts assigned by the checker. -/
theorem no_carrier_sort_classifier (C : Val → Prop)
    (congr : ∀ a b, a ≈v b → (C a ↔ C b)) :
    ¬ (C (propPiSet sort0 id) ∧ ¬ C (tagImage (piSet sort1 id))) :=
  fun ⟨hp, hd⟩ => hd ((congr _ _ tagged_bottoms_equiv).mpr hp)

/-- The two carriers above are the outputs of the existing evaluator at the
codomain levels certified by the two bounded typings. Only sort atoms occur. -/
theorem bottoms_denote (M : Interpretation) (ρ : Assignment)
    (hp : Denotes (M.sort .zero) sort0) (hd : Denotes (M.sort BoundedExamples.one) sort1) :
    let d := Marked.pi 1 .any .cleanS1 .cleanS1 (.sort BoundedExamples.one) (.var 0)
    let p := Marked.pi 0 .any .cleanS1 .cleanS1 (.sort .zero) (.var 0)
    d.erase = dataBottom ∧ p.erase = proofBottom ∧
      Denotes (eval M ρ d) (piSet sort1 id) ∧ Denotes (eval M ρ p) (propPiSet sort0 id) :=
  ⟨rfl, rfl, denotes_pi hd (id_ext _) (fun _ _ _ => Iff.rfl) 1,
    denotes_pi hp (id_ext _) (fun _ _ _ => Iff.rfl) 0⟩

theorem emptySet_equiv_empty : (emptySet : Val) ≈v empty :=
  ext.mp fun x => ⟨fun hx => (propSet_false_empty x hx).elim, fun hx => (not_mem_empty x hx).elim⟩

theorem empty_mem_sort0 : (empty : Val) ∈v sort0 :=
  (mem_congr_left emptySet_equiv_empty).mp (propSet_isPropSet False)

/-- Declaration zero itself is a closed term of the data sort Prop whose
value is equivalent to the empty set. This uses only its declared meaning. -/
theorem standard_empty_data_value (M : Interpretation) (meaning : Denotes (M.const 0 [] []) emptySet) :
    (∃ eff, HasTypeLe 2 VerifiedEnv.standard [] (.const 0 [] []) .prop eff) ∧
    (∃ eff, HasTypeLe 2 VerifiedEnv.standard [] .prop .type0 eff) ∧
    eval M emptyAssignment (.const 0 [] []) empty ∧ empty ∈v sort0 := by
  obtain ⟨d, hd, _⟩ := checkClosedTermBounded_sound
    (show checkClosedTermBounded 2 1 VerifiedEnv.standard (.const 0 [] []) .prop .cleanS1 = true from rfl)
  exact ⟨⟨d, hd⟩, ⟨_, .sort (Nat.zero_le 2) rfl⟩,
    (meaning _).mpr (equiv_symm emptySet_equiv_empty), empty_mem_sort0⟩

theorem tagImage_congr {G H : AczelV.{u}} (he : G ≈v H) : tagImage G ≈v tagImage H := by
  apply ext.mp
  intro v
  constructor
  · intro hv
    obtain ⟨g, hg, ht⟩ := mem_tagImage.mp hv
    exact mem_tagImage.mpr ⟨g, (mem_congr_right he).mp hg, ht⟩
  · intro hv
    obtain ⟨g, hg, ht⟩ := mem_tagImage.mp hv
    exact mem_tagImage.mpr ⟨g, (mem_congr_right he).mpr hg, ht⟩

theorem liftV_tagImage (G : AczelV.{u}) : liftV (tagImage G) ≈v tagImage (liftV G) := by
  have tagLift (g : AczelV.{u}) : liftV (pair (singleton empty) g) ≈v
      pair (singleton empty) (liftV g) :=
    equiv_trans (liftV_pair _ _) (pair_equiv_iff.mpr
      ⟨equiv_trans (liftV_singleton _) (singleton_equiv_iff.mpr liftV_empty), equiv_refl _⟩)
  cases G with
  | mk I f =>
    exact ⟨fun i => ⟨i, tagLift (f i.down)⟩, fun i => ⟨i, tagLift (f i.down)⟩⟩

private theorem tagImage_small_typeU {G : AczelV.{u+1}} (h : G ∈v typeU) :
    tagImage G ∈v typeU := by
  obtain ⟨g, he⟩ := mem_typeU_iff.mp h
  exact mem_typeU_iff.mpr ⟨tagImage g, equiv_trans (tagImage_congr he) (equiv_symm (liftV_tagImage g))⟩

private theorem tagImage_small_lift {U : AczelV.{u}} (h : ∀ g, g ∈v U → tagImage g ∈v U)
    {G : AczelV.{u+1}} (hg : G ∈v liftV U) : tagImage G ∈v liftV U := by
  obtain ⟨g, hm, he⟩ := mem_liftV_iff.mp hg
  exact mem_liftV_iff.mpr ⟨tagImage g, h g hm,
    equiv_trans (tagImage_congr he) (equiv_symm (liftV_tagImage g))⟩

private theorem four_le_absurd {n : Nat} (h : n+4 < 4) : False :=
  Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
    (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))

theorem sortVal_succ_subset {n : Nat} (h : n+1 < 4) {x : Val} :
    x ∈v sortVal ⟨n, Nat.lt_trans (Nat.lt_succ_self n) h⟩ → x ∈v sortVal ⟨n+1, h⟩ := by
  match n with
  | 0 => exact fun hx => sort1_transitive hx sort0_mem_sort1
  | 1 => exact fun hx => lift_transitive (fun _ _ hy hY => typeU_transitive hy hY) hx sort1_mem_sort2
  | 2 => exact fun hx => typeU_transitive hx sort2_mem_sort3
  | k+3 => exact (four_le_absurd (n := k) h).elim

theorem sortVal_cumulative (i j : Fin 4) (h : i.val ≤ j.val) {x : Val}
    (hx : x ∈v sortVal i) : x ∈v sortVal j := by
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  change a ≤ b at h
  induction h with
  | refl => exact hx
  | step h ih => exact sortVal_succ_subset hb (ih (Nat.lt_trans (Nat.lt_succ_self _) hb))

private theorem positive_closure (W : BoundedTower) (j : Fin 4) (pos : j.val ≠ 0) :
    PiClosed (sortVal j) ∧ ∀ g, g ∈v sortVal j → tagImage g ∈v sortVal j := by
  match j with
  | ⟨0, _⟩ => exact (pos rfl).elim
  | ⟨1, _⟩ => exact ⟨W.hPi1, fun _ => tagImage_small_lift
      (fun _ => tagImage_small_lift (fun _ => tagImage_small_typeU))⟩
  | ⟨2, _⟩ => exact ⟨W.hPi2, fun _ => tagImage_small_lift (fun _ => tagImage_small_typeU)⟩
  | ⟨3, _⟩ => exact ⟨W.hPi3, fun _ => tagImage_small_typeU⟩
  | ⟨n+4, hn⟩ => exact (four_le_absurd hn).elim

/-- The finite IMax selects zero for a propositional codomain and otherwise the
larger of the two input levels, including the upper endpoint Sort 3. -/
def imaxSort (i j : Fin 4) : Fin 4 :=
  if j.val = 0 then j else if i.val ≤ j.val then j else i

def taggedProduct (j : Fin 4) (A : Val) (B : Val → Val) : Val :=
  if j.val = 0 then propPiSet A B else tagImage (piSet A B)

private theorem product_formation (W : BoundedTower) (i j : Fin 4) {A : Val} {B : Val → Val}
    (ha : A ∈v sortVal i) (he : FamilyExt A B) (hb : ∀ x, x ∈v A → B x ∈v sortVal j) :
    splitPiSet j.val A B ∈v sortVal (imaxSort i j) ∧ taggedProduct j A B ∈v sortVal (imaxSort i j) := by
  unfold splitPiSet taggedProduct imaxSort
  by_cases hz : j.val = 0
  · rw [if_pos hz, if_pos hz]
    obtain ⟨k, hk⟩ := j
    cases hz
    exact ⟨propPiSet_isPropSet A B, propPiSet_isPropSet A B⟩
  · rw [if_neg hz, if_neg hz, if_neg hz]
    by_cases hij : i.val ≤ j.val
    · rw [if_pos hij]
      obtain ⟨hp, ht⟩ := positive_closure W j hz
      have hm := hp A B (sortVal_cumulative i j hij ha) he hb
      exact ⟨hm, ht _ hm⟩
    · rw [if_neg hij]
      have hji := Nat.le_of_lt (Nat.lt_of_not_ge hij)
      have pos : i.val ≠ 0 := fun h => hz (Nat.eq_zero_of_le_zero (h ▸ hji))
      obtain ⟨hp, ht⟩ := positive_closure W i pos
      have hm := hp A B ha he (fun x hx => sortVal_cumulative j i hji (hb x hx))
      exact ⟨hm, ht _ hm⟩

theorem BoundedTower.pi_formation (W : BoundedTower) (i j : Fin 4) {A : Val} {B : Val → Val}
    (ha : A ∈v sortVal i) (he : FamilyExt A B) (hb : ∀ x, x ∈v A → B x ∈v sortVal j) :
    taggedProduct j A B ∈v sortVal (imaxSort i j) :=
  (product_formation W i j ha he hb).2

theorem imaxSort_eval (ν : Nat → Nat) (l k : Level) (hl : l.eval ν < 4) (hk : k.eval ν < 4) :
    (imaxSort ⟨l.eval ν, hl⟩ ⟨k.eval ν, hk⟩).val = (Level.imax l k).eval ν := by
  change (imaxSort ⟨l.eval ν, hl⟩ ⟨k.eval ν, hk⟩).val =
    match k.eval ν with | 0 => 0 | m+1 => Nat.max (l.eval ν) (m+1)
  generalize h : k.eval ν = m at hk ⊢
  cases m with
  | zero => rfl
  | succ n =>
    unfold imaxSort
    rw [if_neg (Nat.noConfusion : ¬ n+1 = 0)]
    change (if l.eval ν ≤ n+1 then _ else _ : Fin 4).val =
      (if l.eval ν ≤ n+1 then n+1 else l.eval ν)
    split <;> rfl

/-- Assemble the values of a binder body from its pointwise semantic typing.
The bound for the collected fiber can itself depend on the argument. -/
theorem realize_family {M : Interpretation} {ρ : Assignment} {body : Marked}
    {A : Val} {B : Val → Val}
    (h : ∀ x, x ∈v A → SemValid M (extend ρ x) body (B x)) :
    ∃ F, FamilyExt A F ∧ ∀ x, x ∈v A → Denotes (eval M (extend ρ x) body) (F x) ∧
      F x ∈v B x := by
  let R := fun x v => eval M (extend ρ x) body v
  let F := fun x => collectFiber (B x) R x
  have atArg (x : Val) (hx : x ∈v A) : Denotes (R x) (F x) ∧ F x ∈v B x := by
    obtain ⟨v, hv, hm⟩ := h x hx
    have he : F x ≈v v := collectFiber_equiv hm ((hv _).mpr (equiv_refl _))
      (fun _ _ hab ha => (hv _).mpr (equiv_trans (equiv_symm hab) ((hv _).mp ha)))
      (fun _ _ ha hb => equiv_trans ((hv _).mp ha) (equiv_symm ((hv _).mp hb)))
    exact ⟨fun w => (hv w).trans
      ⟨fun hw => equiv_trans hw (equiv_symm he), fun hw => equiv_trans hw he⟩,
      (mem_congr_left he).mpr hm⟩
  refine ⟨F, ?_, atArg⟩
  intro x y hx hy he
  exact ((atArg y hy).1 _).mp ((eval_under_equiv M body ρ he _).mp
    (((atArg x hx).1 _).mpr (equiv_refl _)))

/-- Formation for the existing marked evaluator at every admissible IMax,
including pointwise existential denotations of the codomain. -/
theorem BoundedTower.marked_pi_valid (W : BoundedTower) (i j : Fin 4)
    {M : Interpretation} {ρ : Assignment} {dom cod : Marked} {A : Val}
    (r de le) (hd : Denotes (eval M ρ dom) A) (ha : A ∈v sortVal i)
    (hb : ∀ x, x ∈v A → SemValid M (extend ρ x) cod (sortVal j)) :
    SemValid M ρ (.pi j.val r de le dom cod) (sortVal (imaxSort i j)) := by
  obtain ⟨B, he, hc⟩ := realize_family hb
  exact ⟨_, denotes_pi hd he (fun x hx => (hc x hx).1) j.val,
    (product_formation W i j ha he (fun x hx => (hc x hx).2)).1⟩

theorem marked_lam_valid (n : Nat) {M : Interpretation} {ρ : Assignment}
    {dom body : Marked} {A : Val} {B : Val → Val} (r de ce)
    (hd : Denotes (eval M ρ dom) A) (he : FamilyExt A B)
    (hb : ∀ x, x ∈v A → SemValid M (extend ρ x) body (B x)) :
    SemValid M ρ (.lam n r de ce dom body) (splitPiSet n A B) := by
  cases n with
  | zero =>
    refine ⟨empty, fun _ => Iff.rfl, propPiSet_intro ?_⟩
    intro x hx
    obtain ⟨v, _, hm⟩ := hb x hx
    exact ⟨v, hm⟩
  | succ n =>
    obtain ⟨F, hf, ht⟩ := realize_family hb
    exact ⟨_, denotes_lam hd hf (fun x hx => (ht x hx).1) n,
      mapGraph_mem he hf (fun x hx => (ht x hx).2)⟩

theorem marked_app_valid (n : Nat) {M : Interpretation} {ρ : Assignment}
    {fn arg : Marked} {A x : Val} {B : Val → Val} (he : FamilyExt A B)
    (hp : n = 0 → ∀ a, a ∈v A → IsPropSet (B a))
    (hf : SemValid M ρ fn (splitPiSet n A B))
    (ha : Denotes (eval M ρ arg) x) (hx : x ∈v A) :
    SemValid M ρ (.app n fn arg) (B x) := by
  obtain ⟨f, hd, hm⟩ := hf
  cases n with
  | zero => exact ⟨empty, fun _ => Iff.rfl, erased_app_mem (hp rfl) hm hx⟩
  | succ n =>
    obtain ⟨y, hr, hy⟩ := app_exists he hm hx
    exact ⟨y, denotes_app hd ha he hm hr n, hy⟩

theorem marked_let_valid {M : Interpretation} {ρ : Assignment}
    {arg body : Marked} (dom : Marked) {x T : Val} (ha : Denotes (eval M ρ arg) x)
    (hb : SemValid M (extend ρ x) body T) : SemValid M ρ (.letIn dom arg body) T := by
  obtain ⟨v, hv, hm⟩ := hb
  exact ⟨v, fun w => (eval_zeta M dom arg body ρ ha w).trans
    ((eval_substTop M body arg ρ x ha w).trans (hv w)), hm⟩

/-- The same empty data product exists over the first positive universe of
any tower with the universe operations of the unrestricted interpretation. -/
theorem tower_tagged_dataBottom_mem_prop (W : UniverseTower.{u}) :
    tagImage (piSet (W.U 1) id) ∈v W.U 0 := by
  apply (mem_congr_right W.prop).mpr
  apply tagged_mem_propU_iff.mpr
  intro ⟨f, hf⟩
  have hp := (mem_congr_right W.prop).mpr (propSet_mem_propU False)
  have hs := W.cumulative 0 1 (Nat.zero_le _) _ hp
  obtain ⟨y, _, hy⟩ := app_exists (id_ext _) hf hs
  exact propSet_false_empty y hy

/-- Both markings erase to the closed type Prop → Prop. Its codomain Prop
has sort Type 0, hence its typing rule selects the positive mark. -/
def propArrow (n : Nat) : Marked :=
  .pi n .any .cleanS1 .cleanS1 (.sort .zero) (.sort .zero)

theorem propArrow_checked : checkClosedTermBounded 2 4 VerifiedEnv.standard
    (propArrow 1).erase .type0 .cleanS1 = true := rfl

/-- Requiring the right erasure and membership in the right semantic sort
admits a spurious zero marking. The typing rule has no such ambiguity. -/
theorem erasure_and_membership_do_not_determine_mark (M : Interpretation) (ρ : Assignment)
    (h : Denotes (M.sort .zero) sort0) :
    (propArrow 1).erase = (propArrow 0).erase ∧
    (∃ eff, HasTypeLe 2 VerifiedEnv.standard [] (propArrow 1).erase .type0 eff) ∧
    SemValid M ρ (propArrow 1) sort1 ∧ SemValid M ρ (propArrow 0) sort1 ∧
    ∀ v w, eval M ρ (propArrow 1) v → eval M ρ (propArrow 0) w → ¬ v ≈v w := by
  obtain ⟨eff, ht, _⟩ := checkClosedTermBounded_sound propArrow_checked
  let B := fun _ : Val => sort0
  have hb : FamilyExt sort0 B := fun _ _ _ _ _ => equiv_refl _
  have graph : Denotes (eval M ρ (propArrow 1)) (piSet sort0 B) :=
    denotes_pi h hb (fun _ _ => h) 1
  have proof : Denotes (eval M ρ (propArrow 0)) (propPiSet sort0 B) :=
    denotes_pi h hb (fun _ _ => h) 0
  have propSmall := propPiSet_isPropSet sort0 B
  refine ⟨rfl, ⟨eff, ht⟩, ⟨_, graph, arrowClosed_sort1 _ _ sort0_mem_sort1 sort0_mem_sort1⟩,
    ⟨_, proof, sort1_transitive propSmall sort0_mem_sort1⟩, ?_⟩
  intro v w hv hw he
  have same := equiv_trans (equiv_symm ((graph v).mp hv)) (equiv_trans he ((proof w).mp hw))
  have hid := mapGraph_mem hb (id_ext sort0) (fun _ hx => hx)
  have hempty := proof_value_equiv_empty propSmall ((mem_congr_right same).mp hid)
  exact AczelModelBoundary.graph_with_application_not_empty
    ((mapGraph_app (id_ext sort0)).mpr ⟨propSet_isPropSet False, equiv_refl _⟩) hempty

end DaoliUCIC.Plane1Closure
