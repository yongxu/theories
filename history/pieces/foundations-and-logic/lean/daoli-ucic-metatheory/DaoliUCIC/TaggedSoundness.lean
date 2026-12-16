import DaoliUCIC.Plane1Closure

set_option warningAsError true
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace DaoliUCIC.TaggedSoundness

open AczelV AczelConsistency AczelBoundedUniverses Plane1Closure

universe u

def propTy (P : Prop) : AczelV.{u} := pair empty (propSet P)
def dataTy (C : AczelV.{u}) : AczelV.{u} := pair (singleton empty) C

def InTy (v T : AczelV.{u}) : Prop :=
  ∃ tag car, T ≈v pair tag car ∧ v ∈v car

def IsPropTy (T : AczelV.{u}) : Prop := ∃ P, T ≈v propTy P
def IsDataTy (T : AczelV.{u}) : Prop := ∃ C, T ≈v dataTy C

theorem propTy_disjoint_dataTy (T : AczelV.{u}) : ¬ (IsPropTy T ∧ IsDataTy T) := by
  intro ⟨⟨_, hp⟩, ⟨_, hd⟩⟩
  exact empty_not_equiv_singleton (pair_equiv_iff.mp (equiv_trans (equiv_symm hp) hd)).1

theorem InTy_congr {v w T U : AczelV.{u}} (hv : v ≈v w) (hT : T ≈v U) :
    InTy v T ↔ InTy w U := by
  constructor
  · intro ⟨tag, car, he, hm⟩
    exact ⟨tag, car, equiv_trans (equiv_symm hT) he, (mem_congr_left hv).mp hm⟩
  · intro ⟨tag, car, he, hm⟩
    exact ⟨tag, car, equiv_trans hT he, (mem_congr_left hv).mpr hm⟩

theorem inTy_pair {v tag C : AczelV.{u}} : InTy v (pair tag C) ↔ v ∈v C := by
  constructor
  · intro ⟨_, _, he, hm⟩
    exact (mem_congr_right (pair_equiv_iff.mp he).2).mpr hm
  · intro hm
    exact ⟨tag, C, equiv_refl _, hm⟩

theorem inTy_propTy {v : AczelV.{u}} {P : Prop} :
    InTy v (propTy P) ↔ v ≈v empty ∧ P := inTy_pair.trans mem_propSet_iff

theorem InTy_propTy_false (v : AczelV.{u}) : ¬ InTy v (propTy False) :=
  fun h => (inTy_propTy.mp h).2

/-- The two pointwise classification rules give incompatible conclusions at
the very same family over the false proposition. -/
theorem no_pointwise_tPi (B : AczelV.{u} → AczelV.{u}) :
    ¬ ∃ T : AczelV.{u},
      ((∀ x, InTy x (propTy False) → IsPropTy (B x)) → IsPropTy T) ∧
      ((∀ x, InTy x (propTy False) → IsDataTy (B x)) → IsDataTy T) := by
  intro ⟨T, hp, hd⟩
  exact propTy_disjoint_dataTy T
    ⟨hp (fun x hx => (InTy_propTy_false x hx).elim),
     hd (fun x hx => (InTy_propTy_false x hx).elim)⟩

/-- Closed instances of the two product sorts over the same empty domain. -/
theorem empty_domain_products_checked :
    checkClosedTermBounded 2 4 VerifiedEnv.standard
      (.piClean (.constSimple 0) (.constSimple 0)) .prop .cleanS1 = true ∧
    checkClosedTermBounded 2 4 VerifiedEnv.standard
      (.piClean (.constSimple 0) (.constSimple 2)) .type0 .cleanS1 = true := ⟨rfl, rfl⟩

/-- A Kuratowski pair places every member of its second component in its
double union. This bound lets us decode arbitrary equivalent presentations
without choosing a representative. -/
private def unionV (S : AczelV.{u}) : AczelV.{u} :=
  .mk ((i : S.Index) × (S.child i).Index) (fun p => (S.child p.1).child p.2)

private theorem mem_unionV {x S : AczelV.{u}} :
    x ∈v unionV S ↔ ∃ y, y ∈v S ∧ x ∈v y := by
  constructor
  · intro ⟨⟨i, j⟩, he⟩
    exact ⟨_, mem_child S i, mem_iff.mpr ⟨j, he⟩⟩
  · intro ⟨y, hy, hx⟩
    obtain ⟨i, hi⟩ := mem_iff.mp hy
    obtain ⟨j, hj⟩ := mem_iff.mp ((mem_congr_right hi).mp hx)
    exact ⟨⟨i, j⟩, hj⟩

def carrier (T : AczelV.{u}) : AczelV.{u} :=
  let S := unionV (unionV T)
  .mk {i : S.Index // InTy (S.child i) T} (fun p => S.child p.val)

theorem mem_carrier {x T : AczelV.{u}} : x ∈v carrier T ↔ InTy x T := by
  constructor
  · intro ⟨i, hi⟩
    exact (InTy_congr hi (equiv_refl T)).mpr i.property
  · intro h
    obtain ⟨tag, C, he, hx⟩ := h
    have hc : C ∈v unionV T := mem_unionV.mpr ⟨upair tag C,
      (mem_congr_right he).mpr (mem_upair_iff.mpr (.inr (equiv_refl _))),
      mem_upair_iff.mpr (.inr (equiv_refl _))⟩
    obtain ⟨i, hi⟩ := mem_iff.mp (mem_unionV.mpr ⟨C, hc, hx⟩)
    exact ⟨⟨i, (InTy_congr hi (equiv_refl T)).mp ⟨tag, C, he, hx⟩⟩, hi⟩

theorem carrier_congr {T U : AczelV.{u}} (h : T ≈v U) : carrier T ≈v carrier U :=
  ext.mp fun x => mem_carrier.trans ((InTy_congr (equiv_refl x) h).trans mem_carrier.symm)

theorem carrier_pair (tag C : AczelV.{u}) : carrier (pair tag C) ≈v C :=
  ext.mp fun _ => mem_carrier.trans inTy_pair

private def sortTag : Nat → AczelV.{u}
  | 0 => empty
  | _ + 1 => singleton empty

def codes (n : Nat) (U : AczelV.{u}) : AczelV.{u} :=
  .mk U.Index (fun i => pair (sortTag n) (U.child i))

private theorem mem_codes {T U : AczelV.{u}} {n : Nat} :
    T ∈v codes n U ↔ ∃ C, C ∈v U ∧ T ≈v pair (sortTag n) C := by
  constructor
  · intro ⟨i, hi⟩
    exact ⟨_, mem_child U i, hi⟩
  · intro ⟨C, hc, he⟩
    obtain ⟨i, hi⟩ := mem_iff.mp hc
    exact ⟨i, equiv_trans he (pair_equiv_iff.mpr ⟨equiv_refl _, hi⟩)⟩

private theorem codes_congr (n : Nat) {U V : AczelV.{u}} (h : U ≈v V) :
    codes n U ≈v codes n V := by
  apply ext.mp
  intro T
  constructor
  · intro ht
    obtain ⟨C, hc, he⟩ := mem_codes.mp ht
    exact mem_codes.mpr ⟨C, (mem_congr_right h).mp hc, he⟩
  · intro ht
    obtain ⟨C, hc, he⟩ := mem_codes.mp ht
    exact mem_codes.mpr ⟨C, (mem_congr_right h).mpr hc, he⟩

private theorem lift_sortTag (n : Nat) : liftV (sortTag.{u} n) ≈v sortTag n := by
  cases n with
  | zero => exact liftV_empty
  | succ n => exact equiv_trans (liftV_singleton _) (singleton_equiv_iff.mpr liftV_empty)

private theorem lift_codes (n : Nat) (U : AczelV.{u}) :
    liftV (codes n U) ≈v codes n (liftV U) := by
  cases U with
  | mk I f =>
    have h := fun i => equiv_trans (liftV_pair (sortTag n) (f i))
      (pair_equiv_iff.mpr ⟨lift_sortTag n, equiv_refl _⟩)
    exact ⟨fun i => ⟨⟨i.down⟩, h i.down⟩, fun j => ⟨⟨j.down⟩, h j.down⟩⟩

private theorem codes_small_typeU (n : Nat) {U : AczelV.{u+1}} (hu : U ∈v typeU) :
    codes n U ∈v typeU := by
  obtain ⟨u, he⟩ := mem_typeU_iff.mp hu
  exact mem_typeU_iff.mpr ⟨codes n u, equiv_trans (codes_congr n he) (equiv_symm (lift_codes n u))⟩

private theorem codes_small_lift (n : Nat) {U : AczelV.{u}}
    (h : ∀ C, C ∈v U → codes n C ∈v U) {D : AczelV.{u+1}} (hd : D ∈v liftV U) :
    codes n D ∈v liftV U := by
  obtain ⟨C, hc, he⟩ := mem_liftV_iff.mp hd
  exact mem_liftV_iff.mpr ⟨codes n C, h C hc,
    equiv_trans (codes_congr n he) (equiv_symm (lift_codes n C))⟩

def tSort (i : Fin 4) : Val := dataTy (codes i.val (sortVal i))
abbrev tSort0 := tSort ⟨0, by decide⟩
abbrev tSort1 := tSort ⟨1, by decide⟩
abbrev tSort2 := tSort ⟨2, by decide⟩
abbrev tSort3 := tSort ⟨3, by decide⟩

theorem inTy_tSort0 {T : Val} : InTy T tSort0 ↔ IsPropTy T := by
  constructor
  · intro ht
    obtain ⟨C, hc, he⟩ := mem_codes.mp (inTy_pair.mp ht)
    obtain ⟨p, hp⟩ := isPropSet_iff.mp hc
    exact ⟨p.down, equiv_trans he (pair_equiv_iff.mpr ⟨equiv_refl _, hp⟩)⟩
  · intro ⟨P, hp⟩
    exact inTy_pair.mpr (mem_codes.mpr ⟨propSet P, propSet_isPropSet P, hp⟩)

theorem inTy_tSort_pos {i : Fin 4} (hi : i.val ≠ 0) {T : Val} :
    InTy T (tSort i) ↔ ∃ C, C ∈v sortVal i ∧ T ≈v dataTy C := by
  obtain ⟨n, hn⟩ := i
  cases n with
  | zero => exact (hi rfl).elim
  | succ n => exact inTy_pair.trans mem_codes

theorem tSort0_in_tSort1 : InTy tSort0 tSort1 := by
  apply inTy_pair.mpr
  exact mem_codes.mpr ⟨_, codes_small_lift 0 (fun _ => codes_small_lift 0
    (fun _ => codes_small_typeU 0)) sort0_mem_sort1, equiv_refl _⟩

theorem tSort1_in_tSort2 : InTy tSort1 tSort2 := by
  apply inTy_pair.mpr
  exact mem_codes.mpr ⟨_, codes_small_lift 1 (fun _ => codes_small_typeU 1) sort1_mem_sort2,
    equiv_refl _⟩

theorem tSort2_in_tSort3 : InTy tSort2 tSort3 := by
  apply inTy_pair.mpr
  exact mem_codes.mpr ⟨_, codes_small_typeU 2 sort2_mem_sort3, equiv_refl _⟩

private theorem carrier_small {i : Fin 4} {T : Val} (ht : InTy T (tSort i)) :
    carrier T ∈v sortVal i := by
  obtain ⟨C, hc, he⟩ := mem_codes.mp (inTy_pair.mp ht)
  exact (mem_congr_left (equiv_trans (carrier_congr he) (carrier_pair _ C))).mpr hc

/-- The codomain sort from the formation judgment selects the product code,
including for a family with no arguments. -/
def tPi (codLevel : Nat) (T : AczelV.{u}) (B : AczelV.{u} → AczelV.{u}) : AczelV.{u} :=
  match codLevel with
  | 0 => propTy (∀ x, InTy x T → InTy empty (B x))
  | _ + 1 => dataTy (piSet (carrier T) (fun x => carrier (B x)))

private theorem positive_pi_closed (W : BoundedTower) (i : Fin 4) (hi : i.val ≠ 0) :
    PiClosed (sortVal i) := by
  match i with
  | ⟨0, _⟩ => exact (hi rfl).elim
  | ⟨1, _⟩ => exact W.hPi1
  | ⟨2, _⟩ => exact W.hPi2
  | ⟨3, _⟩ => exact W.hPi3
  | ⟨n+4, hn⟩ => exact (Nat.not_lt_of_ge (Nat.le_add_left 4 n) hn).elim

theorem tPi_formation_bounded (W : BoundedTower) (i j : Fin 4)
    {T : Val} {B : Val → Val} (ht : InTy T (tSort i))
    (he : ∀ x y, InTy x T → InTy y T → x ≈v y → B x ≈v B y)
    (hb : ∀ x, InTy x T → InTy (B x) (tSort j)) :
    InTy (tPi j.val T B) (tSort (imaxSort i j)) := by
  obtain ⟨n, hn⟩ := j
  cases n with
  | zero => exact inTy_tSort0.mpr ⟨_, equiv_refl _⟩
  | succ n =>
    let j : Fin 4 := ⟨n+1, hn⟩
    have pos : j.val ≠ 0 := fun h => Nat.noConfusion h
    have extB : FamilyExt (carrier T) (fun x => carrier (B x)) := fun x y hx hy hxy =>
      carrier_congr (he x y (mem_carrier.mp hx) (mem_carrier.mp hy) hxy)
    have smallB := fun x (hx : x ∈v carrier T) => carrier_small (hb x (mem_carrier.mp hx))
    change InTy (dataTy (piSet (carrier T) (fun x => carrier (B x)))) (tSort (imaxSort i j))
    unfold imaxSort
    rw [if_neg pos]
    by_cases hij : i.val ≤ j.val
    · rw [if_pos hij]
      exact (inTy_tSort_pos pos).mpr ⟨_, positive_pi_closed W j pos _ _
        (sortVal_cumulative i j hij (carrier_small ht)) extB smallB, equiv_refl _⟩
    · rw [if_neg hij]
      have hji := Nat.le_of_lt (Nat.lt_of_not_ge hij)
      have ipos : i.val ≠ 0 := fun h => pos (Nat.eq_zero_of_le_zero (h ▸ hji))
      exact (inTy_tSort_pos ipos).mpr ⟨_, positive_pi_closed W i ipos _ _ (carrier_small ht) extB
        (fun x hx => sortVal_cumulative j i hji (smallB x hx)), equiv_refl _⟩

/-- Even bounded formation alone cannot be uniform in the semantic domain
and fiber function if the latter carries no codomain sort. -/
theorem no_unindexed_tPi_formation_bounded
    (prod : Val → (Val → Val) → Val) :
    ¬ (∀ (i j : Fin 4) (T : Val) (B : Val → Val), InTy T (tSort i) →
      (∀ x y, InTy x T → InTy y T → x ≈v y → B x ≈v B y) →
      (∀ x, InTy x T → InTy (B x) (tSort j)) →
      InTy (prod T B) (tSort (imaxSort i j))) := by
  intro form
  let P := propTy.{3} False
  let B := fun _ : Val => P
  have small : InTy P tSort0 := inTy_tSort0.mpr ⟨False, equiv_refl _⟩
  have atSort (j : Fin 4) := form ⟨0, by decide⟩ j P B small
    (fun _ _ _ _ _ => equiv_refl P) (fun x hx => (InTy_propTy_false x hx).elim)
  have hp : InTy (prod P B) tSort0 := atSort ⟨0, by decide⟩
  have hd : InTy (prod P B) tSort1 := atSort ⟨1, by decide⟩
  obtain ⟨C, _, hc⟩ := (inTy_tSort_pos (i := ⟨1, by decide⟩) (by decide)).mp hd
  exact propTy_disjoint_dataTy _ ⟨inTy_tSort0.mp hp, C, hc⟩

/-- The tagged meanings of the two closed products from Plane1Closure.
The quantified variable is itself a type code, so its fiber is decoded. -/
theorem tagged_bottoms_separated :
    tPi 1 tSort1 id ≈v dataTy empty ∧ tPi 0 tSort0 id ≈v propTy False ∧
    ¬ tPi 1 tSort1 id ≈v tPi 0 tSort0 id := by
  have hd : tPi 1 tSort1 id ≈v dataTy empty := by
    apply pair_equiv_iff.mpr
    refine ⟨equiv_refl _, ext.mp (fun f => ⟨?_, fun hf => (not_mem_empty _ hf).elim⟩)⟩
    intro hf
    have small : InTy (dataTy empty) tSort1 := inTy_pair.mpr (mem_codes.mpr
      ⟨empty, sort1_transitive empty_mem_sort0 sort0_mem_sort1, equiv_refl _⟩)
    obtain ⟨y, _, hy⟩ := app_exists (B := fun x => carrier (id x))
      (fun _ _ _ _ h => carrier_congr h) hf (mem_carrier.mpr small)
    exact (not_mem_empty y (inTy_pair.mp (mem_carrier.mp hy))).elim
  have hp : tPi 0 tSort0 id ≈v propTy False := by
    apply pair_equiv_iff.mpr
    refine ⟨equiv_refl _, propSet_equiv_iff.mpr ⟨?_, False.elim⟩⟩
    intro all
    exact InTy_propTy_false empty (all (propTy False) (inTy_tSort0.mpr ⟨False, equiv_refl _⟩))
  exact ⟨hd, hp, fun h => propTy_disjoint_dataTy _
    ⟨⟨False, equiv_trans h hp⟩, ⟨empty, hd⟩⟩⟩

theorem inTy_proof_iff {T v : AczelV.{u}} (hT : IsPropTy T) :
    InTy v T ↔ v ≈v empty ∧ InTy empty T := by
  obtain ⟨P, hP⟩ := hT
  have atP := InTy_congr (equiv_refl v) hP
  constructor
  · intro hv
    have he := (inTy_propTy.mp (atP.mp hv)).1
    exact ⟨he, (InTy_congr he (equiv_refl _)).mp hv⟩
  · intro ⟨he, h⟩
    exact (InTy_congr he (equiv_refl _)).mpr h

theorem tagged_proof_irrel {T v w : AczelV.{u}} (hT : IsPropTy T)
    (hv : InTy v T) (hw : InTy w T) : v ≈v w :=
  equiv_trans ((inTy_proof_iff hT).mp hv).1 (equiv_symm ((inTy_proof_iff hT).mp hw).1)

/-- The large equality eliminator transports the minor at (a,a,refl) to
(a,b,p). Both the index and proof arguments of the motive may vary. -/
theorem tagged_eq_rec {A a b p v : AczelV.{u}} {C : AczelV.{u} → AczelV.{u} → AczelV.{u}}
    (ha : InTy a A) (hb : InTy b A) (hp : InTy p (propTy (a ≈v b)))
    (extC : ∀ x y q r, InTy x A → InTy y A → x ≈v y → q ≈v r → C x q ≈v C y r)
    (hv : InTy v (C a empty)) : InTy v (C b p) := by
  obtain ⟨he, hab⟩ := inTy_propTy.mp hp
  exact (InTy_congr (equiv_refl _) (extC _ _ _ _ ha hb hab (equiv_symm he))).mp hv

/-- A graph on the proof of an edge. Its domain is empty when the edge is absent. -/
private def edgeGraph (P : Prop) (f : P → Val) : Val :=
  .mk (ULift.{3} (PLift P)) (fun h => pair empty (f h.down.down))

private theorem edgeGraph_congr {P Q : Prop} {f : P → Val} {g : Q → Val}
    (hp : P ↔ Q) (h : ∀ p q, f p ≈v g q) : edgeGraph P f ≈v edgeGraph Q g :=
  ⟨fun p => ⟨⟨⟨hp.mp p.down.down⟩⟩, pair_equiv_iff.mpr ⟨equiv_refl _, h _ _⟩⟩,
   fun q => ⟨⟨⟨hp.mpr q.down.down⟩⟩, pair_equiv_iff.mpr ⟨equiv_refl _, h _ _⟩⟩⟩

private theorem edgeGraph_app {P : Prop} {f : P → Val} {p z : Val} :
    AppRel (edgeGraph P f) p z ↔ ∃ h : P, p ≈v empty ∧ z ≈v f h := by
  constructor
  · intro ⟨h, he⟩
    exact ⟨h.down.down, pair_equiv_iff.mp he⟩
  · intro ⟨h, he⟩
    exact ⟨⟨⟨h⟩⟩, pair_equiv_iff.mpr he⟩

private theorem edgeGraph_typed {P : Prop} {f : P → Val} {C : Val}
    (ht : ∀ h, InTy (f h) C) :
    InTy (edgeGraph P f) (tPi 1 (propTy P) (fun _ => C)) := by
  apply inTy_pair.mpr
  apply (mem_piSet_iff (fun _ _ _ _ _ => equiv_refl _)).mpr
  constructor
  · intro z ⟨h, he⟩
    exact ⟨empty, f h.down.down, mem_carrier.mpr (inTy_propTy.mpr ⟨equiv_refl _, h.down.down⟩),
      mem_carrier.mpr (ht _), he⟩
  · intro p hp
    obtain ⟨he, h⟩ := inTy_propTy.mp (mem_carrier.mp hp)
    exact ⟨f h, edgeGraph_app.mpr ⟨h, he, equiv_refl _⟩⟩
  · intro _ _ _ h k
    obtain ⟨_, _, he⟩ := edgeGraph_app.mp h
    obtain ⟨_, _, ke⟩ := edgeGraph_app.mp k
    exact equiv_trans he (equiv_symm ke)

/-- The edge relation used by the existing Aczel accessibility proposition. -/
abbrev Pred (A : Val) (R : Val → Val → Prop) (y x : Val) := y ∈v A ∧ R y x

/-- The recursive hypothesis supplied to the minor is curried over a
predecessor and an edge proof, as in the telescope of declaration 22. -/
def accIHGraph (A : Val) (R : Val → Val → Prop) (x : Val)
    (f : ∀ y, Pred A R y x → Val) : Val :=
  .mk A.Index (fun i =>
    pair (A.child i) (edgeGraph (R (A.child i) x)
      (fun hr => f _ ⟨mem_child A i, hr⟩)))

private theorem accIHGraph_congr {A x x' : Val} {R : Val → Val → Prop}
    {f : ∀ y, Pred A R y x → Val} {g : ∀ y, Pred A R y x' → Val}
    (hr : ∀ y, y ∈v A → (R y x ↔ R y x'))
    (he : ∀ y h k, f y h ≈v g y k) :
    accIHGraph A R x f ≈v accIHGraph A R x' g := by
  have atIndex (i : A.Index) :
      (accIHGraph A R x f).child i ≈v (accIHGraph A R x' g).child i :=
    pair_equiv_iff.mpr ⟨equiv_refl _, edgeGraph_congr (hr _ (mem_child A i))
      (fun _ _ => he _ _ _)⟩
  exact ⟨fun i => ⟨i, atIndex i⟩, fun i => ⟨i, atIndex i⟩⟩

/-- Lean accessibility supplies a recursive value for each edge witness.
The two small graph indices above assemble the hypotheses without choice. -/
noncomputable def accValue (A : Val) (R : Val → Val → Prop) (step : Val → Val → Val)
    {x : Val} (h : Acc (Pred A R) x) : Val :=
  Acc.recOn (motive := fun _ _ => Val) h
    (fun x _ ih => step x (accIHGraph A R x ih))

def AccRecRel (A : Val) (R : Val → Val → Prop) (step : Val → Val → Val) (x v : Val) : Prop :=
  ∃ h : Acc (Pred A R) x, v ≈v accValue A R step h

theorem accRecRel_unique {A x v w : Val} {R : Val → Val → Prop} {step : Val → Val → Val}
    (hv : AccRecRel A R step x v) (hw : AccRecRel A R step x w) : v ≈v w := by
  obtain ⟨_, hv⟩ := hv
  obtain ⟨_, hw⟩ := hw
  exact equiv_trans hv (equiv_symm hw)

theorem accRecRel_iota {A x v : Val} {R : Val → Val → Prop} {step : Val → Val → Val}
    (down : ∀ y, Pred A R y x → Acc (Pred A R) y) :
    AccRecRel A R step x v ↔
      v ≈v step x (accIHGraph A R x (fun y h => accValue A R step (down y h))) := by
  constructor
  · intro ⟨_, hv⟩
    exact (show v ≈v accValue A R step (.intro x down) from hv)
  · intro hv
    exact ⟨.intro x down, hv⟩

private theorem accValue_congr {A x x' : Val} {R : Val → Val → Prop} {step : Val → Val → Val}
    (hr : ∀ y z z', y ∈v A → z ≈v z' → (R y z ↔ R y z'))
    (hs : ∀ z z' g g', z ≈v z' → g ≈v g' → step z g ≈v step z' g')
    (he : x ≈v x') (h : Acc (Pred A R) x) (h' : Acc (Pred A R) x') :
    accValue A R step h ≈v accValue A R step h' := by
  cases h
  cases h'
  apply hs _ _ _ _ he
  exact accIHGraph_congr (fun y hy => hr y _ _ hy he) (fun _ _ _ => equiv_refl _)

private theorem accIHGraph_typed {D x : Val} {R : Val → Val → Prop} {C : Val → Val}
    {f : ∀ y, Pred (carrier D) R y x → Val}
    (hr : ∀ y y', y ≈v y' → (R y x ↔ R y' x))
    (hc : FamilyExt (carrier D) C)
    (hf : ∀ y y' h k, y ≈v y' → f y h ≈v f y' k)
    (ht : ∀ y h, InTy (f y h) (C y)) :
    InTy (accIHGraph (carrier D) R x f) (tPi 1 D (fun y =>
      tPi 1 (propTy (R y x)) (fun _ => C y))) := by
  let A := carrier D
  let G := fun y (hy : y ∈v A) => edgeGraph (R y x) (fun h => f y ⟨hy, h⟩)
  have eg (y y' : Val) (hy : y ∈v A) (hy' : y' ∈v A) (he : y ≈v y') :
      G y hy ≈v G y' hy' := edgeGraph_congr (hr _ _ he) (fun _ _ => hf _ _ _ _ he)
  have extC : FamilyExt A (fun y => carrier (tPi 1 (propTy (R y x)) (fun _ => C y))) := by
    intro y y' hy hy' he
    apply carrier_congr
    apply pair_equiv_iff.mpr
    refine ⟨equiv_refl _, piSet_congr (fun _ _ _ _ _ => equiv_refl _)
      (fun _ _ _ _ _ => equiv_refl _) ?_ (fun _ _ => carrier_congr (hc _ _ hy hy' he))⟩
    exact carrier_congr (pair_equiv_iff.mpr ⟨equiv_refl _, propSet_equiv_iff.mpr (hr _ _ he)⟩)
  apply inTy_pair.mpr
  apply (mem_piSet_iff extC).mpr
  constructor
  · intro z ⟨i, hi⟩
    exact ⟨_, _, mem_child A i, mem_carrier.mpr (edgeGraph_typed (fun _ => ht _ _)), hi⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iff.mp hy
    exact ⟨G y hy, i, pair_equiv_iff.mpr ⟨hi, eg _ _ hy (mem_child A i) hi⟩⟩
  · intro y z w ⟨i, hi⟩ ⟨j, hj⟩
    have ei := pair_equiv_iff.mp hi
    have ej := pair_equiv_iff.mp hj
    exact equiv_trans ei.2 (equiv_trans (eg _ _ (mem_child A i) (mem_child A j)
      (equiv_trans (equiv_symm ei.1) ej.1)) (equiv_symm ej.2))

/-- Data elimination with an extensional motive on indices. Its erased proof
argument is empty. The minor receives a typed curried induction hypothesis. -/
theorem acc_rec_sound {D x p : Val} {R : Val → Val → Prop} {C : Val → Val}
    {step : Val → Val → Val}
    (hr : ∀ y y' z z', y ≈v y' → z ≈v z' → (R y z ↔ R y' z'))
    (hc : FamilyExt (carrier D) C)
    (hs : ∀ z z' g g', z ≈v z' → g ≈v g' → step z g ≈v step z' g')
    (typedStep : ∀ z g, InTy z D → InTy g
      (tPi 1 D (fun y => tPi 1 (propTy (R y z)) (fun _ => C y))) → InTy (step z g) (C z))
    (hx : InTy x D) (hp : InTy p (propTy (Acc (Pred (carrier D) R) x))) :
    ∃ v, InTy v (C x) ∧ AccRecRel (carrier D) R step x v := by
  have ax := (inTy_propTy.mp hp).2
  refine ⟨accValue _ _ step ax, ?_, ax, equiv_refl _⟩
  clear hp
  induction ax with
  | intro z down ih =>
    apply typedStep _ _ hx
    apply accIHGraph_typed (fun y y' he => hr _ _ _ _ he (equiv_refl z)) hc
    · intro y y' h k he
      exact accValue_congr (fun a b c _ e => hr a a b c (equiv_refl _) e) hs he _ _
    · intro y h
      exact ih y h (mem_carrier.mp h.1)

/-- A single graph reader implements application in both branches. Erased
functions denote the empty graph, whose read at every argument is empty. -/
private theorem read_empty {f : Val} (hf : f ≈v empty) (x : Val) : readGraph f x ≈v empty := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, _⟩ := readGraph_mem.mp hz
    exact (not_mem_empty _ ((mem_congr_right hf).mp hy)).elim
  · intro hz
    exact (not_mem_empty _ hz).elim

private theorem read_typed_graph {A f x : Val} {B : Val → Val}
    (he : FamilyExt A B) (hf : f ∈v piSet A B) (hx : x ∈v A) :
    readGraph f x ∈v B x := by
  obtain ⟨v, hv, ht⟩ := app_exists he hf hx
  apply (mem_congr_left (y := v) ?_).mpr ht
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨w, hw, hm⟩ := readGraph_mem.mp hz
    exact (mem_congr_right (app_unique he hf hw hv)).mp hm
  · intro hz
    exact readGraph_mem.mpr ⟨v, hv, hz⟩

theorem tPi_app (n : Nat) {D f x : Val} {C : Val → Val}
    (he : FamilyExt (carrier D) C) (hf : InTy f (tPi n D C)) (hx : InTy x D) :
    InTy (readGraph f x) (C x) := by
  cases n with
  | zero =>
    obtain ⟨h, typed⟩ := inTy_propTy.mp hf
    exact (InTy_congr (read_empty h x) (equiv_refl _)).mpr (typed x hx)
  | succ n => exact mem_carrier.mp (read_typed_graph
      (fun a b ha hb e => carrier_congr (he a b ha hb e)) (inTy_pair.mp hf) (mem_carrier.mpr hx))

def tLam (n : Nat) (D : Val) (f : Val → Val) : Val :=
  match n with
  | 0 => empty
  | _+1 => mapGraph (carrier D) f

theorem tPi_lam (n : Nat) {D : Val} {C f : Val → Val}
    (he : FamilyExt (carrier D) C) (hf : FamilyExt (carrier D) f)
    (ht : ∀ x, InTy x D → InTy (f x) (C x))
    (hprop : n = 0 → ∀ x, InTy x D → IsPropTy (C x)) :
    InTy (tLam n D f) (tPi n D C) := by
  cases n with
  | zero => exact inTy_propTy.mpr ⟨equiv_refl _, fun x hx =>
      ((inTy_proof_iff (hprop rfl x hx)).mp (ht x hx)).2⟩
  | succ n => exact inTy_pair.mpr (mapGraph_mem (fun a b ha hb e => carrier_congr (he a b ha hb e))
      hf (fun x hx => mem_carrier.mpr (ht x (mem_carrier.mp hx))))

theorem tPi_beta (n : Nat) {D x : Val} {f : Val → Val} (hx : InTy x D)
    (he : FamilyExt (carrier D) f) (hp : n = 0 → f x ≈v empty) :
    readGraph (tLam n D f) x ≈v f x := by
  cases n with
  | zero => exact equiv_trans (read_empty (equiv_refl _) x) (equiv_symm (hp rfl))
  | succ n => exact readGraph_map he (mem_carrier.mpr hx)

theorem tPi_eta (n : Nat) {D f : Val} {C : Val → Val}
    (he : FamilyExt (carrier D) C) (hf : InTy f (tPi n D C)) :
    tLam n D (readGraph f) ≈v f := by
  cases n with
  | zero => exact equiv_symm (inTy_propTy.mp hf).1
  | succ n =>
    have extC : FamilyExt (carrier D) (fun x => carrier (C x)) :=
      fun a b ha hb e => carrier_congr (he a b ha hb e)
    have graph := (mem_piSet_iff extC).mp (inTy_pair.mp hf)
    have extF : FamilyExt (carrier D) (readGraph f) :=
      fun _ _ _ _ e => readGraph_congr (equiv_refl f) e
    have readEdge (x y : Val) (hy : AppRel f x y) : readGraph f x ≈v y := by
      apply ext.mp
      intro z
      constructor
      · intro hz
        obtain ⟨w, hw, hm⟩ := readGraph_mem.mp hz
        exact (mem_congr_right (graph.unique _ _ _ hw hy)).mp hm
      · intro hz
        exact readGraph_mem.mpr ⟨y, hy, hz⟩
    apply ext.mp
    intro z
    constructor
    · intro hz
      obtain ⟨x, hx, hp⟩ := (mapGraph_edges extF z).mp hz
      obtain ⟨y, hy⟩ := graph.total x hx
      exact (mem_congr_left (equiv_trans hp (pair_equiv_iff.mpr ⟨equiv_refl _, readEdge x y hy⟩))).mpr hy
    · intro hz
      obtain ⟨x, y, hx, _, hp⟩ := graph.edges _ hz
      exact (mapGraph_edges extF _).mpr ⟨x, hx, equiv_trans hp (pair_equiv_iff.mpr
        ⟨equiv_refl _, equiv_symm (readEdge x y ((mem_congr_left hp).mp hz))⟩)⟩

/-- At a *specified* formation sort, membership fixes the zero/positive
branch of this product regardless of the domain. -/
theorem tPi_mark_at_sort {n : Nat} {j : Fin 4} {D : Val} {B : Val → Val}
    (h : InTy (tPi n D B) (tSort j)) : n = 0 ↔ j.val = 0 := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    cases n with
    | zero => exact Iff.rfl
    | succ n => exact (propTy_disjoint_dataTy _ ⟨inTy_tSort0.mp h, _, equiv_refl _⟩).elim
  | succ k =>
    cases n with
    | zero =>
      obtain ⟨C, _, he⟩ := (inTy_tSort_pos (i := ⟨k+1,hk⟩) (fun e => Nat.noConfusion e)).mp h
      exact (propTy_disjoint_dataTy _ ⟨⟨_,equiv_refl _⟩, C, he⟩).elim
    | succ n => exact ⟨fun e => Nat.noConfusion e, fun e => Nat.noConfusion e⟩

/-- Within a single universe code, carrier equivalence recovers the entire
type. Both representations have the tag selected by that universe. -/
theorem universe_code_ext {n : Nat} {A T U : AczelV.{u}} (ht : InTy T (dataTy (codes n A)))
    (hu : InTy U (dataTy (codes n A))) :
    T ≈v U ↔ carrier T ≈v carrier U := by
  refine ⟨carrier_congr, fun h => ?_⟩
  obtain ⟨A,_,ta⟩ := mem_codes.mp (inTy_pair.mp ht)
  obtain ⟨B,_,ub⟩ := mem_codes.mp (inTy_pair.mp hu)
  have ca := equiv_trans (carrier_congr ta) (carrier_pair _ A)
  have cb := equiv_trans (carrier_congr ub) (carrier_pair _ B)
  exact equiv_trans ta (equiv_trans (pair_equiv_iff.mpr
    ⟨equiv_refl _,equiv_trans (equiv_symm ca) (equiv_trans h cb)⟩) (equiv_symm ub))

theorem tSort_code_ext {i : Fin 4} {T U : Val} (ht : InTy T (tSort i)) (hu : InTy U (tSort i)) :
    T ≈v U ↔ carrier T ≈v carrier U := universe_code_ext ht hu

private theorem same_members {D E : AczelV.{u}} (h : carrier D ≈v carrier E) (x : AczelV.{u}) :
    InTy x D ↔ InTy x E :=
  mem_carrier.symm.trans ((mem_congr_right h).trans mem_carrier)

/-- At a fixed codomain mark, a product uses only the carriers of its domain
and fibers. Fiber agreement is needed only over members of the domain. -/
theorem tPi_congr_carriers (n : Nat) {D E : AczelV.{u}} {C C' : AczelV.{u} → AczelV.{u}} (hd : carrier D ≈v carrier E)
    (hc : ∀ x, InTy x D → carrier (C x) ≈v carrier (C' x))
    (he : FamilyExt (carrier D) (fun x => carrier (C x)))
    (he' : FamilyExt (carrier E) (fun x => carrier (C' x))) :
    tPi n D C ≈v tPi n E C' := by
  cases n with
  | zero =>
    apply pair_equiv_iff.mpr
    refine ⟨equiv_refl _, propSet_equiv_iff.mpr ⟨?_, ?_⟩⟩
    · intro h x hE
      have hx := (same_members hd x).mpr hE
      exact (same_members (hc x hx) empty).mp (h x hx)
    · intro h x hx
      exact (same_members (hc x hx) empty).mpr (h x ((same_members hd x).mp hx))
  | succ n =>
    exact pair_equiv_iff.mpr ⟨equiv_refl _,piSet_congr he he' hd (fun x hx => hc x (mem_carrier.mp hx))⟩

private theorem tPi_congr (n : Nat) {D E : Val} {C C' : Val → Val} (hd : D ≈v E)
    (hc : ∀ x y, x ≈v y → C x ≈v C' y)
    (he : FamilyExt (carrier D) C) (he' : FamilyExt (carrier E) C') :
    tPi n D C ≈v tPi n E C' :=
  tPi_congr_carriers n (carrier_congr hd) (fun x _ => carrier_congr (hc x x (equiv_refl _)))
    (fun x y hx hy eq => carrier_congr (he x y hx hy eq))
    (fun x y hx hy eq => carrier_congr (he' x y hx hy eq))

/-- Every product over an empty domain has the singleton carrier. This also
covers the propositional branch, whose quantified condition is vacuous. -/
theorem tPi_carrier_empty_domain (n : Nat) {D : AczelV.{u}} (B : AczelV.{u} → AczelV.{u})
    (none : ∀ x, ¬ InTy x D) : carrier (tPi n D B) ≈v unitSet := by
  apply ext.mp
  intro f
  apply Iff.trans _ (show (f ≈v empty) ↔ f ∈v unitSet from mem_singleton_iff.symm)
  refine mem_carrier.trans ?_
  cases n with
  | zero =>
    exact inTy_propTy.trans ⟨And.left,fun h => ⟨h,fun x hx => (none x hx).elim⟩⟩
  | succ n =>
    have vac : ∀ x, ¬ x ∈v carrier D := fun x hx => none x (mem_carrier.mp hx)
    have he : FamilyExt (carrier D) (fun x => carrier (B x)) := fun x _ hx => (vac x hx).elim
    refine inTy_pair.trans ((mem_piSet_iff he).trans ⟨?_, ?_⟩)
    · intro graph
      apply ext.mp
      intro z
      constructor
      · intro hz
        obtain ⟨x,_,hx,_,_⟩ := graph.edges z hz
        exact (vac x hx).elim
      · intro hz
        exact (not_mem_empty _ hz).elim
    · intro eq
      have noElt : ∀ z, ¬ z ∈v f := fun z hz => not_mem_empty _ ((mem_congr_right eq).mp hz)
      exact ⟨fun z hz => (noElt z hz).elim,fun x hx => (vac x hx).elim,
        fun x y _ edge _ => (noElt (pair x y) edge).elim⟩

/-- Empty-domain elaborations at the same result sort denote equivalent
codes even when their domain codes and codomain syntax differ. -/
theorem tPi_empty_at_sort {i : Fin 4} {n k D E B C}
    (hD : ∀ x, ¬ InTy x D) (hE : ∀ x, ¬ InTy x E)
    (hp : InTy (tPi n D B) (tSort i)) (hq : InTy (tPi k E C) (tSort i)) :
    tPi n D B ≈v tPi k E C :=
  (tSort_code_ext hp hq).mpr (equiv_trans (tPi_carrier_empty_domain n B hD)
    (equiv_symm (tPi_carrier_empty_domain k C hE)))

def FiberMark (n : Nat) (T : AczelV.{u}) : Prop :=
  match n with
  | 0 => IsPropTy T
  | _+1 => IsDataTy T

private theorem clash_on_fiber {S T : AczelV.{u}} (eq : S ≈v T) (hp : IsPropTy S) (hd : IsDataTy T) : False := by
  obtain ⟨P,h⟩ := hp
  exact propTy_disjoint_dataTy T ⟨⟨P,equiv_trans (equiv_symm eq) h⟩,hd⟩

/-- Fiber codes determine the product carrier even when the two formation
marks differ. In the mixed cases any domain member would give a fiber with
both tags, so both products have the singleton carrier. -/
theorem tPi_carriers_of_formed_fibers {D E : AczelV.{u}} {B C : AczelV.{u} → AczelV.{u}} (n k : Nat)
    (hd : carrier D ≈v carrier E) (hc : ∀ x, InTy x D → B x ≈v C x)
    (left : ∀ x, InTy x D → FiberMark n (B x)) (right : ∀ x, InTy x E → FiberMark k (C x))
    (eb : FamilyExt (carrier D) (fun x => carrier (B x)))
    (ec : FamilyExt (carrier E) (fun x => carrier (C x))) :
    carrier (tPi n D B) ≈v carrier (tPi k E C) := by
  have same (i : Nat) := carrier_congr (tPi_congr_carriers i hd (fun x hx => carrier_congr (hc x hx)) eb ec)
  have vac (i j : Nat) (no : ∀ x, ¬ InTy x D) : carrier (tPi i D B) ≈v carrier (tPi j E C) :=
    equiv_trans (tPi_carrier_empty_domain i B no) (equiv_symm (tPi_carrier_empty_domain j C
      (fun x hx => no x ((same_members hd x).mpr hx))))
  cases n <;> cases k
  · exact same 0
  · exact vac _ _ fun x hx => clash_on_fiber (hc x hx) (left x hx) (right x ((same_members hd x).mp hx))
  · exact vac _ _ fun x hx => clash_on_fiber (equiv_symm (hc x hx)) (right x ((same_members hd x).mp hx)) (left x hx)
  · exact same 1

/-- Sorts and constants are the only parameters of evaluation. Marks on Pi
and lambda specify their codomain sort. Applications always read the graph. -/
structure Atoms where
  sort : Level → Val
  const : ConstId → List Level → List TaintEffect → Val

private def pushVal (ρ : Nat → Val) (x : Val) : Nat → Val
  | 0 => x
  | i+1 => ρ i

def denote (M : Atoms) (ρ : Nat → Val) : Marked → Val
  | .sort l => M.sort l
  | .var i => ρ i
  | .const c ls es => M.const c ls es
  | .pi n _ _ _ a b => tPi n (denote M ρ a) (fun x => denote M (pushVal ρ x) b)
  | .lam n _ _ _ a b => tLam n (denote M ρ a) (fun x => denote M (pushVal ρ x) b)
  | .app _ f a => readGraph (denote M ρ f) (denote M ρ a)
  | .letIn _ v b => denote M (pushVal ρ (denote M ρ v)) b

private theorem pushVal_congr {ρ τ : Nat → Val} {x y : Val}
    (h : ∀ i, ρ i ≈v τ i) (he : x ≈v y) : ∀ i, pushVal ρ x i ≈v pushVal τ y i
  | 0 => he
  | i+1 => h i

private theorem tLam_congr (n : Nat) {A B : Val} {F G : Val → Val}
    (h : A ≈v B) (hf : FamilyExt (carrier A) F) (hg : FamilyExt (carrier B) G)
    (agree : ∀ x, x ∈v carrier A → F x ≈v G x) :
    tLam n A F ≈v tLam n B G := by
  cases n with
  | zero => exact equiv_refl _
  | succ n => exact mapGraph_congr (carrier_congr h) hf hg agree

theorem denote_congr (M : Atoms) (t : Marked) {ρ τ : Nat → Val} (h : ∀ i, ρ i ≈v τ i) :
    denote M ρ t ≈v denote M τ t := by
  induction t generalizing ρ τ with
  | sort | const => exact equiv_refl _
  | var i => exact h i
  | pi n _ _ _ a b ha hb =>
    exact tPi_congr n (ha h) (fun _ _ e => hb (pushVal_congr h e))
      (fun _ _ _ _ e => hb (pushVal_congr (fun _ => equiv_refl _) e))
      (fun _ _ _ _ e => hb (pushVal_congr (fun _ => equiv_refl _) e))
  | lam n _ _ _ a b ha hb =>
    exact tLam_congr n (ha h)
      (fun _ _ _ _ e => hb (pushVal_congr (fun _ => equiv_refl _) e))
      (fun _ _ _ _ e => hb (pushVal_congr (fun _ => equiv_refl _) e))
      (fun _ _ => hb (pushVal_congr h (equiv_refl _)))
  | app _ _ _ hf ha => exact readGraph_congr (hf h) (ha h)
  | letIn _ _ _ _ hv hb => exact hb (pushVal_congr h (hv h))

private theorem denote_familyExt (M : Atoms) (t : Marked) (ρ : Nat → Val) (D : Val) :
    FamilyExt (carrier D) (fun x => denote M (pushVal ρ x) t) :=
  fun _ _ _ _ e => denote_congr M t (pushVal_congr (fun _ => equiv_refl _) e)

theorem denote_rename (M : Atoms) (t : Marked) (σ : Nat → Nat) (ρ τ : Nat → Val)
    (h : ∀ i, τ (σ i) ≈v ρ i) : denote M τ (t.rename σ) ≈v denote M ρ t := by
  have under {r : Nat → Nat} {s t : Nat → Val} (hr : ∀ i, t (r i) ≈v s i) {x y : Val}
      (he : x ≈v y) : ∀ i, pushVal t x (Term.upRen r i) ≈v pushVal s y i :=
    fun i => by cases i with | zero => exact he | succ i => exact hr i
  induction t generalizing ρ τ σ with
  | sort | const => exact equiv_refl _
  | var i => exact h i
  | pi n _ _ _ a b ha hb =>
    exact tPi_congr n (ha σ ρ τ h) (fun x y e => hb _ _ _ (under h e))
      (denote_familyExt M _ _ _) (denote_familyExt M _ _ _)
  | lam n _ _ _ a b ha hb =>
    exact tLam_congr n (ha σ ρ τ h) (denote_familyExt M _ _ _) (denote_familyExt M _ _ _)
      (fun x _ => hb _ _ _ (under h (equiv_refl x)))
  | app _ _ _ hf ha => exact readGraph_congr (hf _ _ _ h) (ha _ _ _ h)
  | letIn _ _ _ _ hv hb => exact hb _ _ _ (under h (hv _ _ _ h))

theorem denote_bind (M : Atoms) (t : Marked) (σ : Nat → Marked) (ρ τ : Nat → Val)
    (h : ∀ i, denote M τ (σ i) ≈v ρ i) : denote M τ (t.bind σ) ≈v denote M ρ t := by
  have under {r : Nat → Marked} {s t : Nat → Val} (hr : ∀ i, denote M t (r i) ≈v s i)
      {x y : Val} (he : x ≈v y) :
      ∀ i, denote M (pushVal t x) (Marked.under r i) ≈v pushVal s y i := by
    intro i
    cases i with
    | zero => exact he
    | succ i => exact equiv_trans (denote_rename M (r i) Nat.succ t (pushVal t x)
        (fun k => equiv_refl (t k))) (hr i)
  induction t generalizing σ ρ τ with
  | sort | const => exact equiv_refl _
  | var i => exact h i
  | pi n _ _ _ a b ha hb =>
    exact tPi_congr n (ha σ ρ τ h) (fun x y e => hb _ _ _ (under h e))
      (denote_familyExt M _ _ _) (denote_familyExt M _ _ _)
  | lam n _ _ _ a b ha hb =>
    exact tLam_congr n (ha σ ρ τ h) (denote_familyExt M _ _ _) (denote_familyExt M _ _ _)
      (fun x _ => hb _ _ _ (under h (equiv_refl x)))
  | app _ _ _ hf ha => exact readGraph_congr (hf _ _ _ h) (ha _ _ _ h)
  | letIn _ _ _ _ hv hb => exact hb _ _ _ (under h (hv _ _ _ h))

theorem denote_substTop (M : Atoms) (body arg : Marked) (ρ : Nat → Val) :
    denote M ρ (body.bind (Marked.single arg)) ≈v denote M (pushVal ρ (denote M ρ arg)) body :=
  denote_bind M body _ _ _ (fun i => by cases i <;> exact equiv_refl _)

/-- The raw carrier universes are cumulative. Their sort codes contain the
tagged small types, so their successor premise concerns the image of the
lower universe under its tag. -/
structure TaggedUniverseTower.{w} extends UniverseTower.{w} where
  codesSmall : ∀ n, codes n (U n) ∈v U (n+1)

namespace TaggedUniverseTower

def sort (W : TaggedUniverseTower.{u}) (n : Nat) := dataTy (codes n (W.U n))

theorem sort_rule (W : TaggedUniverseTower.{u}) (n : Nat) : InTy (W.sort n) (W.sort (n+1)) :=
  inTy_pair.mpr (mem_codes.mpr ⟨_, W.codesSmall n, equiv_refl _⟩)

theorem sort_zero (W : TaggedUniverseTower.{u}) (T : AczelV.{u}) :
    InTy T (W.sort 0) ↔ IsPropTy T := by
  constructor
  · intro ht
    obtain ⟨C, hc, he⟩ := mem_codes.mp (inTy_pair.mp ht)
    obtain ⟨p, hp⟩ := (mem_congr_right W.prop).mp hc
    exact ⟨p.down, equiv_trans he (pair_equiv_iff.mpr ⟨equiv_refl _, hp⟩)⟩
  · intro ⟨P, hp⟩
    exact inTy_pair.mpr (mem_codes.mpr ⟨propSet P,
      (mem_congr_right W.prop).mpr (propSet_mem_propU P), hp⟩)

theorem sort_pos (W : TaggedUniverseTower.{u}) (n : Nat) (T : AczelV.{u}) :
    InTy T (W.sort (n+1)) ↔ ∃ C, C ∈v W.U (n+1) ∧ T ≈v dataTy C :=
  inTy_pair.trans mem_codes

private theorem small (W : TaggedUniverseTower.{u}) {i T} (ht : InTy T (W.sort i)) :
    carrier T ∈v W.U i := by
  obtain ⟨C, hc, he⟩ := mem_codes.mp (inTy_pair.mp ht)
  exact (mem_congr_left (equiv_trans (carrier_congr he) (carrier_pair _ C))).mpr hc

/-- The same product interprets unrestricted universe expressions under any
valuation. Cumulativity is used only for the decoded carriers. -/
theorem pi_formation (W : TaggedUniverseTower.{u}) (ν : Nat → Nat) (l k : Level)
    {T : AczelV.{u}} {B : AczelV.{u} → AczelV.{u}}
    (ht : InTy T (W.sort (l.eval ν))) (he : FamilyExt (carrier T) B)
    (hb : ∀ x, InTy x T → InTy (B x) (W.sort (k.eval ν))) :
    InTy (tPi (k.eval ν) T B) (W.sort ((Level.imax l k).eval ν)) := by
  have raw := W.toUniverseTower.pi_formation ν l k (W.small ht)
    (fun x y hx hy e => carrier_congr (he x y hx hy e))
    (fun x hx => W.small (hb x (mem_carrier.mp hx)))
  change splitPiSet (k.eval ν) (carrier T) (fun x => carrier (B x)) ∈v W.U
    (match k.eval ν with | 0 => 0 | n+1 => Nat.max (l.eval ν) (n+1)) at raw
  change InTy _ (W.sort (match k.eval ν with | 0 => 0 | n+1 => Nat.max (l.eval ν) (n+1)))
  generalize hk : k.eval ν = m at raw ⊢
  cases m with
  | zero => exact (W.sort_zero _).mpr ⟨_, equiv_refl _⟩
  | succ n =>
    let j := Nat.max (l.eval ν) (n+1)
    have positive : n+1 ≤ j := by
      change n+1 ≤ if l.eval ν ≤ n+1 then n+1 else l.eval ν
      split
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (Nat.lt_of_not_ge ‹¬ _›)
    change piSet (carrier T) (fun x => carrier (B x)) ∈v W.U j at raw
    change InTy (dataTy _) (W.sort j)
    cases hj : j with
    | zero => exact (Nat.not_succ_le_zero n (hj ▸ positive)).elim
    | succ t => exact (W.sort_pos t _).mpr ⟨_, hj ▸ raw, equiv_refl _⟩

end TaggedUniverseTower

/-- Global constants used by a marked term. A fresh declaration cannot
change the denotation of a term scoped in the preceding environment. -/
def declaredIn (env : Env) : Marked → Bool
  | .const c _ _ => (env.lookup c).isSome
  | .sort _ | .var _ => true
  | .pi _ _ _ _ a b | .lam _ _ _ _ a b | .app _ a b => declaredIn env a && declaredIn env b
  | .letIn a v b => declaredIn env a && declaredIn env v && declaredIn env b

private theorem declaredIn_mono {env env' : Env}
    (includes : ∀ c, (env.lookup c).isSome = true → (env'.lookup c).isSome = true)
    {t : Marked} (h : declaredIn env t = true) : declaredIn env' t = true := by
  induction t with
  | const c _ _ => exact includes c h
  | sort | var => rfl
  | pi _ _ _ _ _ _ ha hb | lam _ _ _ _ _ _ ha hb | app _ _ _ ha hb =>
    exact and_true.mpr ⟨ha (and_true.mp h).1, hb (and_true.mp h).2⟩
  | letIn _ _ _ ha hv hb =>
    obtain ⟨hav, hb'⟩ := and_true.mp h
    obtain ⟨ha', hv'⟩ := and_true.mp hav
    exact and_true.mpr ⟨and_true.mpr ⟨ha ha', hv hv'⟩, hb hb'⟩

theorem denote_atoms_agree {env : Env} {M N : Atoms}
    (sorts : ∀ l, M.sort l ≈v N.sort l)
    (consts : ∀ c ls es, (env.lookup c).isSome = true → M.const c ls es ≈v N.const c ls es)
    {t : Marked} (h : declaredIn env t = true) (ρ : Nat → Val) :
    denote M ρ t ≈v denote N ρ t := by
  induction t generalizing ρ with
  | sort l => exact sorts l
  | const c ls es => exact consts c ls es h
  | var => exact equiv_refl _
  | pi n _ _ _ a b ha hb =>
    obtain ⟨hd, hc⟩ := and_true.mp h
    exact tPi_congr n (ha hd ρ) (fun x y e => equiv_trans (hb hc (pushVal ρ x))
      (denote_congr N b (pushVal_congr (fun _ => equiv_refl _) e)))
      (denote_familyExt M _ _ _) (denote_familyExt N _ _ _)
  | lam n _ _ _ a b ha hb =>
    obtain ⟨hd, hc⟩ := and_true.mp h
    exact tLam_congr n (ha hd ρ) (denote_familyExt M _ _ _) (denote_familyExt N _ _ _)
      (fun x _ => hb hc (pushVal ρ x))
  | app _ f a hf ha => exact readGraph_congr (hf (and_true.mp h).1 ρ) (ha (and_true.mp h).2 ρ)
  | letIn _ v b _ hv hb =>
    obtain ⟨hav, hc⟩ := and_true.mp h
    exact equiv_trans (hb hc _) (denote_congr N b
      (pushVal_congr (fun _ => equiv_refl _) (hv (and_true.mp hav).2 ρ)))

namespace Standard

private abbrev EnvVal := Nat → Val
private abbrev Extensional (f : EnvVal → Val) :=
  ∀ ρ τ, (∀ i, ρ i ≈v τ i) → f ρ ≈v f τ

/-- Curry a primitive operation along the actual marked declaration telescope.
The leaf reads its arguments in de Bruijn order. -/
def curry (M : Atoms) (leaf : EnvVal → Val) (ρ : EnvVal) : Marked → Val
  | .pi n _ _ _ a b => tLam n (denote M ρ a) (fun x => curry M leaf (pushVal ρ x) b)
  | _ => leaf ρ

private theorem curry_congr (M : Atoms) (t : Marked) {leaf : EnvVal → Val}
    (hl : Extensional leaf) {ρ τ : EnvVal} (h : ∀ i, ρ i ≈v τ i) :
    curry M leaf ρ t ≈v curry M leaf τ t := by
  induction t generalizing ρ τ with
  | pi n _ _ _ a b _ ih =>
    exact tLam_congr n (denote_congr M a h)
      (fun _ _ _ _ e => ih (pushVal_congr (fun _ => equiv_refl _) e))
      (fun _ _ _ _ e => ih (pushVal_congr (fun _ => equiv_refl _) e))
      (fun _ _ => ih (pushVal_congr h (equiv_refl _)))
  | _ => exact hl _ _ h

/-- Pointwise obligations at the binders and result of a declaration. -/
def TelescopeValid (M : Atoms) (leaf : EnvVal → Val) (ρ : EnvVal) : Marked → Prop
  | .pi n _ _ _ a b => ∀ x, InTy x (denote M ρ a) →
      (n = 0 → IsPropTy (denote M (pushVal ρ x) b)) ∧ TelescopeValid M leaf (pushVal ρ x) b
  | t => InTy (leaf ρ) (denote M ρ t)

theorem curry_typed (M : Atoms) (t : Marked) {leaf : EnvVal → Val} (hl : Extensional leaf)
    {ρ : EnvVal} (hv : TelescopeValid M leaf ρ t) : InTy (curry M leaf ρ t) (denote M ρ t) := by
  induction t generalizing ρ with
  | pi n _ _ _ a b _ ih =>
    exact tPi_lam n (denote_familyExt M _ _ _)
      (fun _ _ _ _ e => curry_congr M b hl (pushVal_congr (fun _ => equiv_refl _) e))
      (fun x hx => ih (hv x hx).2) (fun hn x hx => (hv x hx).1 hn)
  | _ => exact hv

theorem curry_apply (M : Atoms) {b a : Marked} {leaf : EnvVal → Val} (hl : Extensional leaf)
    {ρ : EnvVal} {n r de le x} (hv : TelescopeValid M leaf ρ (.pi n r de le a b))
    (hx : InTy x (denote M ρ a)) :
    readGraph (curry M leaf ρ (.pi n r de le a b)) x ≈v curry M leaf (pushVal ρ x) b :=
  tPi_beta n hx (fun _ _ _ _ e => curry_congr M b hl (pushVal_congr (fun _ => equiv_refl _) e))
    (fun hn => ((inTy_proof_iff ((hv x hx).1 hn)).mp (curry_typed M b hl (hv x hx).2)).1)

private def boundedSort (l : Level) : Val :=
  let n := l.eval (fun _ => 0)
  if h : n < 4 then tSort ⟨n,h⟩ else empty

private theorem boundedSort_at (l : Level) (h : l.eval (fun _ => 0) < 4) :
    boundedSort l = tSort ⟨l.eval (fun _ => 0), h⟩ := dif_pos h

private abbrev c (i : Nat) := Marked.const i [] []
private abbrev binder (n : Nat) (r : RoleSlot) (a b : Marked) :=
  Marked.pi n r .cleanS1 .cleanS1 a b
private abbrev ap (a b : Marked) := Marked.app 1 a b
private abbrev levelNum (l : Level) := l.eval (fun _ => 0)
private abbrev motiveTy (cid : Nat) (l : Level) := binder 1 .domain (c cid) (.sort l)
private abbrev resultTy (m : Nat) := ap (.var m) (.var 0)
private abbrev atCtor (m k : Nat) := ap (.var m) (c k)

private def emptyRecTy (l : Level) : Marked :=
  let n := levelNum l
  binder n .motive (motiveTy 0 l) (binder n .elim (c 0) (resultTy 1))

private def unitRecTy (l : Level) : Marked :=
  let n := levelNum l
  binder n .motive (motiveTy 2 l) (binder n .elim (atCtor 0 3)
    (binder n .elim (c 2) (resultTy 2)))

private def boolRecTy (l : Level) : Marked :=
  let n := levelNum l
  binder n .motive (motiveTy 5 l) (binder n .elim (atCtor 0 6)
    (binder n .elim (atCtor 1 7) (binder n .elim (c 5) (resultTy 3))))

private abbrev noArgs : EnvVal := fun _ => empty

private def finiteBase : Atoms where
  sort := boundedSort
  const i _ _ := match i with
    | 0 => propTy False
    | 2 => dataTy unitSet
    | 5 => dataTy boolSet
    | 7 => singleton empty
    | _ => empty

private def boolBranches (a b : Val) := upair (pair empty a) (pair (singleton empty) b)
private def boolLeaf (ρ : EnvVal) := readGraph (boolBranches (ρ 2) (ρ 1)) (ρ 0)

private theorem boolLeaf_ext : Extensional boolLeaf := fun _ _ h =>
  readGraph_congr (upair_congr (pair_equiv_iff.mpr ⟨equiv_refl _, h 2⟩)
    (pair_equiv_iff.mpr ⟨equiv_refl _, h 1⟩)) (h 0)

private theorem boolBranch_false (a b : Val) : readGraph (boolBranches a b) empty ≈v a := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, hm⟩ := readGraph_mem.mp hz
    cases mem_upair_iff.mp hy with
    | inl h => exact (mem_congr_right (pair_equiv_iff.mp h).2).mp hm
    | inr h => exact (empty_not_equiv_singleton (pair_equiv_iff.mp h).1).elim
  · intro hz
    exact readGraph_mem.mpr ⟨a, mem_upair_iff.mpr (.inl (equiv_refl _)), hz⟩

private theorem boolBranch_true (a b : Val) : readGraph (boolBranches a b) (singleton empty) ≈v b := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨y, hy, hm⟩ := readGraph_mem.mp hz
    cases mem_upair_iff.mp hy with
    | inl h => exact (empty_not_equiv_singleton (equiv_symm (pair_equiv_iff.mp h).1)).elim
    | inr h => exact (mem_congr_right (pair_equiv_iff.mp h).2).mp hm
  · intro hz
    exact readGraph_mem.mpr ⟨b, mem_upair_iff.mpr (.inr (equiv_refl _)), hz⟩

private theorem pi_prop {n : Nat} (h : n = 0) (A : Val) (B : Val → Val) :
    IsPropTy (tPi n A B) := by cases h; exact ⟨_, equiv_refl _⟩

private theorem motive_prop {l : Level} {m x D : Val}
    (hm : InTy m (tPi 1 D (fun _ => boundedSort l))) (hx : InTy x D) (hn : levelNum l = 0) :
    IsPropTy (readGraph m x) := by
  have h := tPi_app 1 (fun _ _ _ _ _ => equiv_refl _) hm hx
  have small : levelNum l < 4 := hn ▸ (by decide : 0 < 4)
  rw [boundedSort_at l small] at h
  have eq : (⟨levelNum l, small⟩ : Fin 4) = ⟨0, by decide⟩ := Fin.ext hn
  rw [eq] at h
  exact inTy_tSort0.mp h

private theorem emptyRec_valid (l : Level) (ρ : EnvVal) :
    TelescopeValid finiteBase (fun _ => empty) ρ (emptyRecTy l) := by
  intro m _
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro x hx
  exact (InTy_propTy_false x hx).elim

private theorem unitRec_valid (l : Level) (ρ : EnvVal) :
    TelescopeValid finiteBase (fun τ => τ 1) ρ (unitRecTy l) := by
  intro m hm
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro a ha
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro x hx
  have he := mem_singleton_iff.mp (inTy_pair.mp hx)
  exact ⟨motive_prop hm hx, (InTy_congr (equiv_refl a) (readGraph_congr (equiv_refl m) he)).mpr ha⟩

private theorem boolRec_valid (l : Level) (ρ : EnvVal) :
    TelescopeValid finiteBase boolLeaf ρ (boolRecTy l) := by
  intro m hm
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro a ha
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro b hb
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro x hx
  refine ⟨motive_prop hm hx, ?_⟩
  change InTy (readGraph (boolBranches a b) x) (readGraph m x)
  cases mem_upair_iff.mp (inTy_pair.mp hx) with
  | inl h => exact (InTy_congr (equiv_trans (readGraph_congr (equiv_refl _) h)
      (boolBranch_false a b)) (readGraph_congr (equiv_refl m) h)).mpr ha
  | inr h => exact (InTy_congr (equiv_trans (readGraph_congr (equiv_refl _) h)
      (boolBranch_true a b)) (readGraph_congr (equiv_refl m) h)).mpr hb

/-- All references in these three declaration types precede their recursors. -/
def finiteAtoms : Atoms where
  sort := finiteBase.sort
  const i ls es := match i, ls with
    | 1, [l] => curry finiteBase (fun _ => empty) noArgs (emptyRecTy l)
    | 4, [l] => curry finiteBase (fun τ => τ 1) noArgs (unitRecTy l)
    | 8, [l] => curry finiteBase boolLeaf noArgs (boolRecTy l)
    | _, _ => finiteBase.const i ls es

/-- A certificate checks the actual stored declaration and instantiated type,
and validates its marked interpretation under every assignment. -/
def RealizesInstance (M : Atoms) (id : ConstId) (ls : List Level) (es : List TaintEffect) : Prop :=
  ∃ d t, VerifiedEnv.standard.lookup id = some d ∧
    ls.length = d.levelParams ∧ es.length = d.effParams ∧
    d.ty.instLevelsAndEffs ls es = some (Marked.erase t) ∧ declaredIn VerifiedEnv.standard t = true ∧
    ∀ ρ, InTy (M.const id ls es) (denote M ρ t)

private theorem lift_unit : liftV (unitSet : AczelV.{u}) ≈v unitSet :=
  equiv_trans (liftV_singleton _) (singleton_equiv_iff.mpr liftV_empty)

private theorem lift_bool : liftV (boolSet : AczelV.{u}) ≈v boolSet :=
  equiv_trans (liftV_upair _ _) (upair_congr liftV_empty lift_unit)

private theorem small_three_lifts {a : AczelV.{0}} {b : AczelV.{1}} {c : AczelV.{2}} {d : Val}
    (ha : liftV a ≈v b) (hb : liftV b ≈v c) (hc : liftV c ≈v d) : d ∈v sort1 :=
  (mem_congr_left hc).mp (liftV_mem_iff.mpr ((mem_congr_left hb).mp
    (liftV_mem_iff.mpr ((mem_congr_left ha).mp (liftV_mem_typeU a)))))

def readArgs (f : Val) : List Val → Val
  | [] => f
  | x :: xs => readArgs (readGraph f x) xs

private theorem readArgs_congr {f g : Val} (h : f ≈v g) (xs : List Val) :
    readArgs f xs ≈v readArgs g xs := by
  induction xs generalizing f g with
  | nil => exact h
  | cons x _ ih => exact ih (readGraph_congr h (equiv_refl x))

private def ArgsTyped (M : Atoms) (ρ : EnvVal) (t : Marked) : List Val → Prop
  | [] => True
  | x :: xs => match t with
    | .pi _ _ _ _ a b => InTy x (denote M ρ a) ∧ ArgsTyped M (pushVal ρ x) b xs
    | _ => False

private def afterArgs (M : Atoms) (leaf : EnvVal → Val) (ρ : EnvVal) (t : Marked) : List Val → Val
  | [] => curry M leaf ρ t
  | x :: xs => match t with
    | .pi _ _ _ _ _ b => afterArgs M leaf (pushVal ρ x) b xs
    | _ => empty

private theorem curry_reads (M : Atoms) {leaf : EnvVal → Val} (hl : Extensional leaf)
    {ρ : EnvVal} {t : Marked} {xs : List Val} (hv : TelescopeValid M leaf ρ t)
    (ht : ArgsTyped M ρ t xs) :
    readArgs (curry M leaf ρ t) xs ≈v afterArgs M leaf ρ t xs := by
  induction xs generalizing ρ t with
  | nil => cases t <;> exact equiv_refl _
  | cons x xs ih =>
    cases t with
    | pi n r de le a b =>
      exact equiv_trans (readArgs_congr (curry_apply M hl hv ht.1) xs) (ih (hv x ht.1).2 ht.2)
    | _ => exact False.elim ht

private theorem insert_self_congr {a b : AczelV.{u}} (he : a ≈v b) : insert a a ≈v insert b b := by
  apply ext.mp
  intro z
  exact mem_insert_iff.trans ((or_congr
    ⟨fun h => equiv_trans h he, fun h => equiv_trans h (equiv_symm he)⟩
    (mem_congr_right he)).trans mem_insert_iff.symm)

private theorem ordinal_mem {i j : Nat} (h : i < j) : (vonNeumann i : AczelV.{u}) ∈v vonNeumann j := by
  induction h with
  | refl => exact mem_insert_iff.mpr (.inl (equiv_refl _))
  | step _ ih => exact mem_insert_iff.mpr (.inr ih)

private theorem ordinal_inj {i j : Nat} (h : (vonNeumann i : AczelV.{u}) ≈v vonNeumann j) : i = j := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun hg => not_mem_self _ ((mem_congr_right h).mp (ordinal_mem hg))
  · exact Nat.le_of_not_gt fun hg => not_mem_self _ ((mem_congr_right h).mpr (ordinal_mem hg))

private theorem lift_ordinal (n : Nat) : liftV (vonNeumann n : AczelV.{u}) ≈v vonNeumann n := by
  induction n with
  | zero => exact liftV_empty
  | succ n ih =>
    apply ext.mp
    intro z
    constructor
    · intro hz
      obtain ⟨a, ha, he⟩ := mem_liftV_iff.mp hz
      cases mem_insert_iff.mp ha with
      | inl h => exact mem_insert_iff.mpr (.inl (equiv_trans he (equiv_trans (liftV_equiv_iff.mpr h) ih)))
      | inr h => exact mem_insert_iff.mpr (.inr ((mem_congr_right ih).mp (mem_liftV_iff.mpr ⟨a, h, he⟩)))
    · intro hz
      cases mem_insert_iff.mp hz with
      | inl h => exact mem_liftV_iff.mpr ⟨_, mem_insert_iff.mpr (.inl (equiv_refl _)),
          equiv_trans h (equiv_symm ih)⟩
      | inr h =>
        obtain ⟨a, ha, he⟩ := mem_liftV_iff.mp ((mem_congr_right ih).mpr h)
        exact mem_liftV_iff.mpr ⟨a, mem_insert_iff.mpr (.inr ha), he⟩

private theorem lift_nat : liftV (natSet : AczelV.{u}) ≈v natSet :=
  ⟨fun i => ⟨⟨i.down.down⟩, lift_ordinal _⟩, fun i => ⟨⟨⟨i.down⟩⟩, lift_ordinal _⟩⟩

private def iterNat (z s : Val) : Nat → Val
  | 0 => z
  | n+1 => readArgs s [vonNeumann n, iterNat z s n]

private def natGraph (z s : Val) : Val :=
  .mk (ULift.{3} Nat) (fun n => pair (vonNeumann n.down) (iterNat z s n.down))

private theorem natGraph_congr {z z' s s' : Val} (hz : z ≈v z') (hs : s ≈v s') :
    natGraph z s ≈v natGraph z' s' := by
  have h (n : Nat) : iterNat z s n ≈v iterNat z' s' n := by
    induction n with
    | zero => exact hz
    | succ n ih => exact readGraph_congr (readGraph_congr hs (equiv_refl _)) ih
  exact ⟨fun i => ⟨i, pair_equiv_iff.mpr ⟨equiv_refl _, h _⟩⟩,
    fun i => ⟨i, pair_equiv_iff.mpr ⟨equiv_refl _, h _⟩⟩⟩

private theorem natGraph_read (z s : Val) {x : Val} {n : Nat} (hx : x ≈v vonNeumann n) :
    readGraph (natGraph z s) x ≈v iterNat z s n := by
  apply ext.mp
  intro w
  constructor
  · intro hw
    obtain ⟨v, ⟨i, hi⟩, hm⟩ := readGraph_mem.mp hw
    obtain ⟨ex, ev⟩ := pair_equiv_iff.mp hi
    change x ≈v vonNeumann i.down at ex
    have eq := ordinal_inj (equiv_trans (equiv_symm ex) hx)
    exact eq ▸ (mem_congr_right ev).mp hm
  · intro hw
    exact readGraph_mem.mpr ⟨_, ⟨⟨n⟩, pair_equiv_iff.mpr ⟨hx, equiv_refl _⟩⟩, hw⟩

private def natLeaf (ρ : EnvVal) := readGraph (natGraph (ρ 2) (ρ 1)) (ρ 0)

private theorem natLeaf_ext : Extensional natLeaf := fun _ _ h =>
  readGraph_congr (natGraph_congr (h 2) (h 1)) (h 0)

private def natRecTy (l : Level) : Marked :=
  let n := levelNum l
  let succMinor := binder n .any (c 9) (binder n .proof (ap (.var 2) (.var 0))
    (ap (.var 3) (ap (c 11) (.var 1))))
  binder n .motive (motiveTy 9 l) (binder n .elim (atCtor 0 10)
    (binder n .elim succMinor (binder n .elim (c 9) (resultTy 3))))

private abbrev natCode : Val := dataTy natSet
private def succValue := mapGraph natSet (fun x => insert x x)

private theorem succ_read {x : Val} (hx : InTy x natCode) : readGraph succValue x ≈v insert x x :=
  readGraph_map (fun _ _ _ _ e => insert_self_congr e) (inTy_pair.mp hx)

private def natBase : Atoms where
  sort := finiteAtoms.sort
  const i ls es := match i with
    | 9 => natCode
    | 10 => empty
    | 11 => succValue
    | _ => finiteAtoms.const i ls es

private theorem natRec_valid (l : Level) (ρ : EnvVal) : TelescopeValid natBase natLeaf ρ (natRecTy l) := by
  intro m hm
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro z hz
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro s hs
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro x hx
  refine ⟨motive_prop hm hx, ?_⟩
  let C := fun a => carrier (readGraph m a)
  let Step := fun (n : Nat) y r => r ≈v readArgs s [vonNeumann n, y]
  have hstep (n : Nat) (y : Val) (hy : y ∈v C (vonNeumann n)) :
      ∃ r, r ∈v C (vonNeumann (n+1)) ∧ Step n y r := by
    have hn : InTy (vonNeumann n) natCode := inTy_pair.mpr (vonNeumann_mem_natSet n)
    have app := tPi_app (levelNum l) (denote_familyExt natBase _ _ _) hs hn
    have out := tPi_app (levelNum l) (denote_familyExt natBase _ _ _) app (mem_carrier.mp hy)
    exact ⟨_, mem_carrier.mpr ((InTy_congr (equiv_refl _) (readGraph_congr (equiv_refl m)
      (succ_read hn))).mp out), equiv_refl _⟩
  obtain ⟨v, hv, n, hn, deriv⟩ := nat_rec_sound (step := Step) C
    (fun _ _ _ _ e => carrier_congr (readGraph_congr (equiv_refl _) e))
    (mem_carrier.mpr hz) hstep (inTy_pair.mp hx)
  have sound {k r} (d : NatRecRel z Step k r) : r ≈v iterNat z s k := by
    induction d with
    | zero h => exact h
    | succ d h ih => exact equiv_trans h (readGraph_congr (equiv_refl _) ih)
  exact (InTy_congr (equiv_trans (natGraph_read z s hn) (equiv_symm (sound deriv)))
    (equiv_refl _)).mpr (mem_carrier.mp hv)

def natAtoms : Atoms where
  sort := natBase.sort
  const i ls es := match i, ls with
    | 12, [l] => curry natBase natLeaf noArgs (natRecTy l)
    | _, _ => natBase.const i ls es

private abbrev par (n : Nat) := binder n .any
private abbrev pSort := Marked.sort .zero
private abbrev app2 (f a b : Marked) := ap (ap f a) b
private abbrev app3 (f a b d : Marked) := ap (app2 f a b) d
private abbrev app4 (f a b d e : Marked) := ap (app3 f a b d) e

private def orTy := par 1 pSort (par 1 pSort pSort)
private def orCtorTy (k : Nat) := par 0 pSort (par 0 pSort
  (par 0 (.var k) (app2 (c 13) (.var 2) (.var 1))))
private def orRecTy : Marked :=
  let motive := binder 1 .domain (app2 (c 13) (.var 1) (.var 0)) pSort
  let left := par 0 (.var 2) (ap (.var 1) (app3 (c 14) (.var 3) (.var 2) (.var 0)))
  let right := par 0 (.var 2) (ap (.var 2) (app3 (c 15) (.var 4) (.var 3) (.var 0)))
  par 0 pSort (par 0 pSort (binder 0 .motive motive (binder 0 .elim left
    (binder 0 .elim right (binder 0 .elim (app2 (c 13) (.var 4) (.var 3)) (resultTy 3))))))

private def orCode (a b : Val) := propTy (InTy empty a ∨ InTy empty b)
private def orLeaf (ρ : EnvVal) := orCode (ρ 1) (ρ 0)
private theorem orLeaf_ext : Extensional orLeaf := fun _ _ h => pair_equiv_iff.mpr
  ⟨equiv_refl _, propSet_equiv_iff.mpr (or_congr (InTy_congr (equiv_refl _) (h 1))
    (InTy_congr (equiv_refl _) (h 0)))⟩

private theorem or_valid (ρ : EnvVal) : TelescopeValid natAtoms orLeaf ρ orTy := by
  intro a _
  refine ⟨(fun h => nomatch h), ?_⟩
  intro b _
  exact ⟨(fun h => nomatch h), inTy_tSort0.mpr ⟨_, equiv_refl _⟩⟩

private def orValue := curry natAtoms orLeaf noArgs orTy

private theorem or_read {a b : Val} (ha : InTy a tSort0) (hb : InTy b tSort0) :
    readArgs orValue [a,b] ≈v orCode a b :=
  curry_reads natAtoms orLeaf_ext (or_valid noArgs) (xs := [a,b]) ⟨ha,hb,trivial⟩

private theorem erased_pi {D : Val} {B : Val → Val} (h : ∀ x, InTy x D → InTy empty (B x)) :
    InTy empty (tPi 0 D B) := inTy_propTy.mpr ⟨equiv_refl _, h⟩

private theorem erased_reads (xs : List Val) : readArgs empty xs ≈v empty := by
  induction xs with
  | nil => exact equiv_refl _
  | cons x xs ih => exact equiv_trans (readArgs_congr (read_empty (equiv_refl _) x) xs) ih

def orAtoms : Atoms where
  sort := natAtoms.sort
  const i ls es := match i with
    | 13 => orValue
    | 14 | 15 | 16 => empty
    | _ => natAtoms.const i ls es

private theorem or_rec_typed (ρ : EnvVal) : InTy empty (denote orAtoms ρ orRecTy) := by
  apply erased_pi
  intro a ha
  apply erased_pi
  intro b hb
  apply erased_pi
  intro m _
  apply erased_pi
  intro left hl
  apply erased_pi
  intro right hr
  apply erased_pi
  intro x hx
  have h := inTy_propTy.mp ((InTy_congr (equiv_refl x) (or_read ha hb)).mp hx)
  have branch {bTy ctor : Val} (branch : Val) (p : Val)
      (hbranch : InTy branch (tPi 0 bTy (fun w => readGraph m (readArgs ctor [a,b,w]))))
      (hctor : ctor ≈v empty) (hp : InTy p bTy) : InTy empty (readGraph m x) := by
    have out := (inTy_propTy.mp hbranch).2 p hp
    have e := equiv_trans (readArgs_congr hctor [a,b,p]) (erased_reads [a,b,p])
    exact (InTy_congr (equiv_refl empty) (readGraph_congr (equiv_refl m)
      (equiv_trans e (equiv_symm h.1)))).mp out
  exact h.2.elim (fun hp => branch (ctor := empty) left empty hl (equiv_refl _) hp)
    (fun hp => branch (ctor := empty) right empty hr (equiv_refl _) hp)

private abbrev poly (i : Nat) (l : Level) := Marked.const i [l] []
private abbrev eqAt (l : Level) (a x y : Marked) := app3 (poly 17 l) a x y
private abbrev reflAt (l : Level) (a x : Marked) := app2 (poly 18 l) a x
private def eqTy (l : Level) := par 1 (.sort l) (par 1 (.var 0) (par 1 (.var 1) pSort))
private def reflTy (l : Level) := par 0 (.sort l) (par 0 (.var 0) (eqAt l (.var 1) (.var 0) (.var 0)))
private def eqRecTy (l k : Level) : Marked :=
  let n := levelNum k
  let motive := par 1 (.var 0) (par 1 (.var 1)
    (binder 1 .domain (eqAt l (.var 2) (.var 1) (.var 0)) (.sort k)))
  let minor := par n (.var 1) (app3 (.var 1) (.var 0) (.var 0) (reflAt l (.var 2) (.var 0)))
  par n (.sort l) (binder n .motive motive (binder n .elim minor
    (par n (.var 2) (par n (.var 3) (binder n .elim (eqAt l (.var 4) (.var 1) (.var 0))
      (app3 (.var 4) (.var 2) (.var 1) (.var 0)))))))

private def eqLeaf (ρ : EnvVal) := propTy (ρ 1 ≈v ρ 0)
private theorem eqLeaf_ext : Extensional eqLeaf := by
  intro ρ τ h
  exact pair_equiv_iff.mpr ⟨equiv_refl _, propSet_equiv_iff.mpr
    ⟨fun e => equiv_trans (equiv_symm (h 1)) (equiv_trans e (h 0)),
     fun e => equiv_trans (h 1) (equiv_trans e (equiv_symm (h 0)))⟩⟩

private theorem eq_valid (l : Level) (ρ : EnvVal) : TelescopeValid orAtoms eqLeaf ρ (eqTy l) := by
  intro D _
  refine ⟨(fun h => nomatch h), ?_⟩
  intro a _
  refine ⟨(fun h => nomatch h), ?_⟩
  intro b _
  exact ⟨(fun h => nomatch h), inTy_tSort0.mpr ⟨_, equiv_refl _⟩⟩

private def eqValue (l : Level) := curry orAtoms eqLeaf noArgs (eqTy l)
private theorem eq_read (l : Level) {D a b : Val} (hD : InTy D (boundedSort l))
    (ha : InTy a D) (hb : InTy b D) : readArgs (eqValue l) [D,a,b] ≈v propTy (a ≈v b) :=
  curry_reads orAtoms eqLeaf_ext (eq_valid l noArgs) (xs := [D,a,b]) ⟨hD,ha,hb,trivial⟩

private def eqBase : Atoms where
  sort := orAtoms.sort
  const i ls es := match i, ls with
    | 17, [l] => eqValue l
    | 18, [_] => empty
    | _, _ => orAtoms.const i ls es

private def eqRecLeaf (ρ : EnvVal) := readGraph (ρ 3) (ρ 2)
private theorem eqRecLeaf_ext : Extensional eqRecLeaf := fun _ _ h => readGraph_congr (h 3) (h 2)

private theorem eqRec_valid (l k : Level) (ρ : EnvVal) :
    TelescopeValid eqBase eqRecLeaf ρ (eqRecTy l k) := by
  intro D hD
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro m hm
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro f hf
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro a ha
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro b hb
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro p hp
  have hm₁ := tPi_app 1 (denote_familyExt eqBase _ _ _) hm ha
  have hm₂ := tPi_app 1 (denote_familyExt eqBase _ _ _) hm₁ hb
  refine ⟨motive_prop hm₂ hp, ?_⟩
  have h := inTy_propTy.mp ((InTy_congr (equiv_refl p) (eq_read l hD ha hb)).mp hp)
  have minor := tPi_app (levelNum k) (denote_familyExt eqBase _ _ _) hf ha
  exact (InTy_congr (equiv_refl (readGraph f a))
    (readGraph_congr (readGraph_congr (equiv_refl (readGraph m a)) h.2)
      (equiv_trans (erased_reads [D,a]) (equiv_symm h.1)))).mp minor

def eqAtoms : Atoms where
  sort := eqBase.sort
  const i ls es := match i, ls with
    | 19, [l,k] => curry eqBase eqRecLeaf noArgs (eqRecTy l k)
    | _, _ => eqBase.const i ls es

private abbrev edge (r y x : Val) := readArgs r [y,x]
private abbrev relates (r y x : Val) := InTy empty (edge r y x)
private abbrev accessible (D r x : Val) := Acc (Pred (carrier D) (relates r)) x
private abbrev accCode (D r x : Val) := propTy (accessible D r x)

private theorem edge_congr {R S y y' x x' : Val} (hr : R ≈v S) (hy : y ≈v y') (hx : x ≈v x') :
    edge R y x ≈v edge S y' x' := readGraph_congr (readGraph_congr hr hy) hx

private theorem accessible_transport {D E R S x x' : Val} (hd : D ≈v E) (hr : R ≈v S)
    (hx : x ≈v x') (h : accessible D R x) : accessible E S x' := by
  induction h generalizing x' with
  | intro _ _ ih =>
    constructor
    intro y hy
    apply ih y _ (equiv_refl y)
    exact ⟨(mem_congr_right (carrier_congr hd)).mpr hy.1,
      (InTy_congr (equiv_refl empty) (edge_congr hr (equiv_refl y) hx)).mpr hy.2⟩

private theorem accCode_congr {D E R S x x' : Val} (hd : D ≈v E) (hr : R ≈v S) (hx : x ≈v x') :
    accCode D R x ≈v accCode E S x' := pair_equiv_iff.mpr ⟨equiv_refl _, propSet_equiv_iff.mpr
      ⟨accessible_transport hd hr hx, accessible_transport (equiv_symm hd) (equiv_symm hr) (equiv_symm hx)⟩⟩

private abbrev relTy := par 1 (.var 0) (par 1 (.var 1) pSort)
private abbrev accAt (l : Level) (D R x : Marked) := app3 (poly 20 l) D R x
private abbrev introAt (l : Level) (D R x f : Marked) := app4 (poly 21 l) D R x f
private def accTy (l : Level) := par 1 (.sort l) (par 1 relTy (par 1 (.var 1) pSort))
private def accIntroTy (l : Level) :=
  let down := par 0 (.var 2) (par 0 (app2 (.var 2) (.var 0) (.var 1))
    (accAt l (.var 4) (.var 3) (.var 1)))
  par 0 (.sort l) (par 0 relTy (par 0 (.var 1) (par 0 down (accAt l (.var 3) (.var 2) (.var 1)))))

private def accRecTy (l k : Level) :=
  let n := levelNum k
  let motive := par 1 (.var 1) (binder 1 .domain (accAt l (.var 2) (.var 1) (.var 0)) (.sort k))
  let down := par 0 (.var 3) (par 0 (app2 (.var 3) (.var 0) (.var 1))
    (accAt l (.var 5) (.var 4) (.var 1)))
  let ih := par n (.var 4) (par n (app2 (.var 4) (.var 0) (.var 2))
    (app2 (.var 4) (.var 1) (app2 (.var 2) (.var 1) (.var 0))))
  let minor := par n (.var 2) (par n down (binder n .proof ih
    (app2 (.var 3) (.var 2) (introAt l (.var 5) (.var 4) (.var 2) (.var 1)))))
  par n (.sort l) (par n relTy (binder n .motive motive (binder n .elim minor
    (par n (.var 3) (binder n .elim (accAt l (.var 4) (.var 3) (.var 0))
      (app2 (.var 3) (.var 1) (.var 0)))))))

private def accLeaf (ρ : EnvVal) := accCode (ρ 2) (ρ 1) (ρ 0)
private theorem accLeaf_ext : Extensional accLeaf :=
  fun _ _ h => accCode_congr (h 2) (h 1) (h 0)

private theorem acc_valid (l : Level) (ρ : EnvVal) : TelescopeValid eqAtoms accLeaf ρ (accTy l) := by
  intro D _
  refine ⟨(fun h => nomatch h), ?_⟩
  intro R _
  refine ⟨(fun h => nomatch h), ?_⟩
  intro x _
  exact ⟨(fun h => nomatch h), inTy_tSort0.mpr ⟨_, equiv_refl _⟩⟩

private def accTypeValue (l : Level) := curry eqAtoms accLeaf noArgs (accTy l)
private abbrev relType (D : Val) := tPi 1 D (fun _ => tPi 1 D (fun _ => tSort0))
private theorem acc_read (l : Level) {D R x : Val} (hD : InTy D (boundedSort l))
    (hR : InTy R (relType D)) (hx : InTy x D) :
    readArgs (accTypeValue l) [D,R,x] ≈v accCode D R x :=
  curry_reads eqAtoms accLeaf_ext (acc_valid l noArgs) (xs := [D,R,x]) ⟨hD,hR,hx,trivial⟩

private def accBase : Atoms where
  sort := eqAtoms.sort
  const i ls es := match i, ls with
    | 20, [l] => accTypeValue l
    | 21, [_] => empty
    | _, _ => eqAtoms.const i ls es

private theorem accIntro_typed (l : Level) (ρ : EnvVal) : InTy empty (denote accBase ρ (accIntroTy l)) := by
  apply erased_pi
  intro D hD
  apply erased_pi
  intro R hR
  apply erased_pi
  intro x hx
  apply erased_pi
  intro f hf
  apply (InTy_congr (equiv_refl empty) (acc_read l hD hR hx)).mpr
  apply inTy_propTy.mpr
  refine ⟨equiv_refl _, .intro x ?_⟩
  intro y hy
  have h := (inTy_propTy.mp ((inTy_propTy.mp hf).2 y (mem_carrier.mp hy.1))).2 empty hy.2
  exact (inTy_propTy.mp ((InTy_congr (equiv_refl empty)
    (acc_read l hD hR (mem_carrier.mp hy.1))).mp h)).2

private abbrev stepAt (minor x g : Val) := readArgs minor [x,empty,g]
private theorem stepAt_congr {m m' x x' g g' : Val} (hm : m ≈v m') (hx : x ≈v x') (hg : g ≈v g') :
    stepAt m x g ≈v stepAt m' x' g' := readGraph_congr
      (readGraph_congr (readGraph_congr hm hx) (equiv_refl empty)) hg

private theorem accIHGraph_cross {A B x x' : Val} {R S : Val → Val → Prop}
    {f : ∀ y, Pred A R y x → Val} {g : ∀ y, Pred B S y x' → Val}
    (hA : A ≈v B) (hR : ∀ y y', y ≈v y' → (R y x ↔ S y' x'))
    (hfg : ∀ y y' h k, y ≈v y' → f y h ≈v g y' k) :
    accIHGraph A R x f ≈v accIHGraph B S x' g := by
  have branches (i : A.Index) (j : B.Index) (e : A.child i ≈v B.child j) :
      (accIHGraph A R x f).child i ≈v (accIHGraph B S x' g).child j :=
    pair_equiv_iff.mpr ⟨e, edgeGraph_congr (hR _ _ e) (fun _ _ => hfg _ _ _ _ e)⟩
  constructor
  · intro i
    obtain ⟨j, hj⟩ := mem_iff.mp ((mem_congr_right hA).mp (mem_child A i))
    exact ⟨j, branches i j hj⟩
  · intro j
    obtain ⟨i, hi⟩ := mem_iff.mp ((mem_congr_right hA).mpr (mem_child B j))
    exact ⟨i, branches i j (equiv_symm hi)⟩

private theorem accValue_cross {D E R S f g x x' : Val} (hd : D ≈v E) (hr : R ≈v S) (hf : f ≈v g)
    (hx : x ≈v x') (h : accessible D R x) (h' : accessible E S x') :
    accValue _ _ (stepAt f) h ≈v accValue _ _ (stepAt g) h' := by
  induction h generalizing x' with
  | intro z down ih =>
    cases h' with
    | intro z' down' =>
      apply stepAt_congr hf hx
      apply accIHGraph_cross (A := carrier D) (B := carrier E) (x := z) (x' := x')
        (R := relates R) (S := relates S)
        (f := fun y a => accValue _ _ (stepAt f) (down y a))
        (g := fun y b => accValue _ _ (stepAt g) (down' y b)) (carrier_congr hd) (fun y y' hy =>
        InTy_congr (equiv_refl empty) (edge_congr hr hy hx))
      intro y y' a b e
      exact ih y a e (down' y' b)

/-- Union of a proof-indexed family. It is defined for every raw input,
including an inaccessible one, and agrees with the value at any witness. -/
private def guarded (P : Prop) (f : P → Val) : Val :=
  .mk ((p : ULift.{3} (PLift P)) × (f p.down.down).Index) (fun ij => (f ij.1.down.down).child ij.2)

private theorem mem_guarded {P : Prop} {f : P → Val} {z : Val} :
    z ∈v guarded P f ↔ ∃ h, z ∈v f h :=
  ⟨fun ⟨⟨p,i⟩, e⟩ => ⟨p.down.down, mem_iff.mpr ⟨i,e⟩⟩,
   fun ⟨h, hz⟩ => let ⟨i, hi⟩ := mem_iff.mp hz; ⟨⟨⟨⟨h⟩⟩,i⟩,hi⟩⟩

private theorem guarded_at {P : Prop} {f : P → Val} (h : P) : guarded P f ≈v f h :=
  ext.mp fun _ => mem_guarded.trans ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨h, hm⟩⟩

private noncomputable def accResult (D R minor x : Val) : Val :=
  guarded (accessible D R x) (fun h => accValue _ _ (stepAt minor) h)

private theorem accResult_congr {D E R S f g x x' : Val} (hd : D ≈v E) (hr : R ≈v S)
    (hf : f ≈v g) (hx : x ≈v x') : accResult D R f x ≈v accResult E S g x' := by
  apply ext.mp
  intro z
  constructor
  · intro hz
    obtain ⟨h, hm⟩ := mem_guarded.mp hz
    have k := accessible_transport hd hr hx h
    exact mem_guarded.mpr ⟨k, (mem_congr_right (accValue_cross hd hr hf hx h k)).mp hm⟩
  · intro hz
    obtain ⟨k, hm⟩ := mem_guarded.mp hz
    have h := accessible_transport (equiv_symm hd) (equiv_symm hr) (equiv_symm hx) k
    exact mem_guarded.mpr ⟨h, (mem_congr_right (accValue_cross hd hr hf hx h k)).mpr hm⟩

private noncomputable def accRecLeaf (n : Nat) (ρ : EnvVal) : Val :=
  match n with
  | 0 => empty
  | _+1 => accResult (ρ 5) (ρ 4) (ρ 2) (ρ 1)

private theorem accRecLeaf_ext (n : Nat) : Extensional (accRecLeaf n) := by
  cases n with
  | zero => exact fun _ _ _ => equiv_refl _
  | succ n => exact fun _ _ h => accResult_congr (h 5) (h 4) (h 2) (h 1)

private theorem edge_prop {D R x y : Val} (hR : InTy R (relType D)) (hy : InTy y D) (hx : InTy x D) :
    IsPropTy (edge R y x) := inTy_tSort0.mp (tPi_app 1 (fun _ _ _ _ _ => equiv_refl _)
      (tPi_app 1 (fun _ _ _ _ _ => equiv_refl _) hR hy) hx)

private theorem propTy_reify {T : Val} (ht : IsPropTy T) : T ≈v propTy (InTy empty T) := by
  obtain ⟨P, hp⟩ := ht
  exact equiv_trans hp (pair_equiv_iff.mpr ⟨equiv_refl _, propSet_equiv_iff.mpr
    ⟨fun h => (InTy_congr (equiv_refl empty) hp).mpr (inTy_propTy.mpr ⟨equiv_refl _, h⟩),
     fun h => (inTy_propTy.mp ((InTy_congr (equiv_refl empty) hp).mp h)).2⟩⟩)

private abbrev downType (l : Level) (D R x : Val) :=
  tPi 0 D (fun y => tPi 0 (edge R y x) (fun _ => readArgs (accTypeValue l) [D,R,y]))

private theorem down_typed (l : Level) {D R x : Val} (hD : InTy D (boundedSort l))
    (hR : InTy R (relType D)) (hx : InTy x D) (ax : accessible D R x) :
    InTy empty (downType l D R x) := by
  apply erased_pi
  intro y hy
  apply erased_pi
  intro p hp
  apply (InTy_congr (equiv_refl empty) (acc_read l hD hR hy)).mpr
  exact inTy_propTy.mpr ⟨equiv_refl _, ax.inv
    ⟨mem_carrier.mpr hy, ((inTy_proof_iff (edge_prop hR hy hx)).mp hp).2⟩⟩

private abbrev ihType (n : Nat) (D R m x f : Val) :=
  tPi n D (fun y => tPi n (edge R y x) (fun p => readArgs m [y,readArgs f [y,p]]))

private theorem ihGraph_typed {D R m f x : Val}
    {g : ∀ y, Pred (carrier D) (relates R) y x → Val}
    (hr : InTy R (relType D)) (hx : InTy x D) (hf : f ≈v empty)
    (hg : ∀ y y' h k, y ≈v y' → g y h ≈v g y' k)
    (ht : ∀ y h, InTy (g y h) (readArgs m [y,empty])) :
    InTy (accIHGraph (carrier D) (relates R) x g) (ihType 1 D R m x f) := by
  let B := fun y => tPi 1 (propTy (relates R y x)) (fun _ => readArgs m [y,empty])
  let C := fun y => tPi 1 (edge R y x) (fun p => readArgs m [y,readArgs f [y,p]])
  have extB : FamilyExt (carrier D) B := by
    intro a b _ _ e
    apply tPi_congr 1 (pair_equiv_iff.mpr ⟨equiv_refl _, propSet_equiv_iff.mpr
      (InTy_congr (equiv_refl empty) (edge_congr (equiv_refl _) e (equiv_refl _)))⟩)
      (fun _ _ _ => readGraph_congr (readGraph_congr (equiv_refl m) e) (equiv_refl empty))
      (fun _ _ _ _ _ => equiv_refl _) (fun _ _ _ _ _ => equiv_refl _)
  have extC : FamilyExt (carrier D) C := by
    intro a b _ _ e
    let coherent := fun {a b p q : Val} (e : a ≈v b) (h : p ≈v q) =>
      edge_congr (equiv_refl m) e (edge_congr (equiv_refl f) e h)
    exact tPi_congr 1 (edge_congr (equiv_refl _) e (equiv_refl _))
      (fun _ _ h => coherent e h) (fun _ _ _ _ h => coherent (equiv_refl _) h)
      (fun _ _ _ _ h => coherent (equiv_refl _) h)
  have ht' := accIHGraph_typed (D := D) (x := x) (R := relates R)
    (C := fun y => readArgs m [y,empty]) (f := g) (fun a b e => InTy_congr (equiv_refl empty)
      (edge_congr (equiv_refl R) e (equiv_refl x)))
    (fun _ _ _ _ e => edge_congr (equiv_refl m) e (equiv_refl empty)) hg ht
  apply (InTy_congr (equiv_refl _) (pair_equiv_iff.mpr ⟨equiv_refl _,
    piSet_congr (fun a b ha hb e => carrier_congr (extB a b ha hb e))
      (fun a b ha hb e => carrier_congr (extC a b ha hb e)) (equiv_refl (carrier D)) ?_⟩)).mp ht'
  intro y hy
  apply carrier_congr
  apply tPi_congr 1 (equiv_symm (propTy_reify (edge_prop hr (mem_carrier.mp hy) hx)))
    (fun _ p _ => edge_congr (equiv_refl m) (equiv_refl y)
      (equiv_symm (equiv_trans (readArgs_congr hf [y,p]) (erased_reads [y,p]))))
    (fun _ _ _ _ _ => equiv_refl _)
    (fun _ _ _ _ h => edge_congr (equiv_refl m) (equiv_refl y)
      (edge_congr (equiv_refl f) (equiv_refl y) h))

private theorem accRec_valid (l k : Level) (ρ : EnvVal) :
    TelescopeValid accBase (accRecLeaf (levelNum k)) ρ (accRecTy l k) := by
  let n := levelNum k
  intro D hD
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro R hR
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro m hm
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro f hf
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro x hx
  refine ⟨fun h => pi_prop h _ _, ?_⟩
  intro p hp
  have mAt {y} (hy : InTy y D) : InTy (readGraph m y)
      (tPi 1 (readArgs (accTypeValue l) [D,R,y]) (fun _ => boundedSort k)) :=
    tPi_app 1 (denote_familyExt accBase _ _ _) hm hy
  refine ⟨motive_prop (mAt hx) hp, ?_⟩
  obtain ⟨ep, ax⟩ := inTy_propTy.mp ((InTy_congr (equiv_refl p) (acc_read l hD hR hx)).mp hp)
  let C := fun y => readArgs m [y,empty]
  have Cprop {y} (hy : InTy y D) (ay : accessible D R y) (hn : n = 0) : IsPropTy (C y) :=
    motive_prop (mAt hy) ((InTy_congr (equiv_refl empty) (acc_read l hD hR hy)).mpr
      (inTy_propTy.mpr ⟨equiv_refl _,ay⟩)) hn
  have minorAt {z g} (hz : InTy z D) (az : accessible D R z) (hg : InTy g (ihType n D R m z empty)) :
      InTy (stepAt f z g) (C z) := by
    have h₁ := tPi_app n (denote_familyExt accBase _ _ _) hf hz
    have h₂ := tPi_app n (denote_familyExt accBase _ _ _) h₁ (down_typed l hD hR hz az)
    have h₃ := tPi_app n (denote_familyExt accBase _ _ _) h₂ hg
    exact (InTy_congr (equiv_refl _) (edge_congr (equiv_refl m) (equiv_refl z)
      (erased_reads [D,R,z,empty]))).mp h₃
  apply (InTy_congr (equiv_refl _) (edge_congr (equiv_refl m) (equiv_refl x) ep)).mpr
  change InTy (accRecLeaf n _) (C x)
  cases hn : n with
  | zero =>
    have recProp {z} (az : accessible D R z) : InTy z D → InTy empty (C z) := by
      induction az with
      | intro z down ih =>
        intro hz
        have az : accessible D R z := .intro _ down
        apply ((inTy_proof_iff (Cprop hz az hn)).mp (minorAt (g := empty) hz az ?_)).2
        rw [hn]
        apply erased_pi
        intro y hy
        apply erased_pi
        intro q hq
        exact (InTy_congr (equiv_refl _) (edge_congr (equiv_refl m) (equiv_refl y)
          (erased_reads [y,q]))).mpr (ih y ⟨mem_carrier.mpr hy,
            ((inTy_proof_iff (edge_prop hR hy hz)).mp hq).2⟩ hy)
    exact recProp ax hx
  | succ j =>
    have recData {z} (az : accessible D R z) : InTy z D → InTy (accValue _ _ (stepAt f) az) (C z) := by
      induction az with
      | intro z down ih =>
        intro hz
        apply minorAt hz (.intro _ down)
        rw [hn]
        exact ihGraph_typed (m := m) (g := fun y a => accValue _ _ (stepAt f) (down y a))
          hR hz (equiv_refl empty)
          (fun _ _ _ _ e => accValue_cross (equiv_refl D) (equiv_refl R) (equiv_refl f) e _ _)
          (fun y a => ih y a (mem_carrier.mp a.1))
    exact (InTy_congr (guarded_at ax) (equiv_refl (C x))).mpr (recData ax hx)

noncomputable def standardAtoms : Atoms where
  sort := accBase.sort
  const i ls es := match i, ls with
    | 22, [l,k] => curry accBase (accRecLeaf (levelNum k)) noArgs (accRecTy l k)
    | _, _ => accBase.const i ls es

theorem acc_standard_instances (l k : Level) :
    RealizesInstance standardAtoms 20 [l] [] ∧ RealizesInstance standardAtoms 21 [l] [] ∧
    RealizesInstance standardAtoms 22 [l,k] [] := by
  refine ⟨⟨_, accTy l, rfl, rfl, rfl, rfl, rfl, fun _ => curry_typed eqAtoms _ accLeaf_ext (acc_valid l noArgs)⟩,
    ⟨_, accIntroTy l, rfl, rfl, rfl, rfl, rfl, accIntro_typed l⟩,
    ⟨_, accRecTy l k, rfl, rfl, rfl, rfl, rfl, fun _ =>
      curry_typed accBase _ (accRecLeaf_ext _) (accRec_valid l k noArgs)⟩⟩

theorem finite_standard_instances (l : Level) :
    RealizesInstance standardAtoms 0 [] [] ∧ RealizesInstance standardAtoms 1 [l] [] ∧
    RealizesInstance standardAtoms 2 [] [] ∧ RealizesInstance standardAtoms 3 [] [] ∧
    RealizesInstance standardAtoms 4 [l] [] ∧ RealizesInstance standardAtoms 5 [] [] ∧
    RealizesInstance standardAtoms 6 [] [] ∧ RealizesInstance standardAtoms 7 [] [] ∧
    RealizesInstance standardAtoms 8 [l] [] := by
  refine ⟨⟨_, .sort .zero, rfl, rfl, rfl, rfl, rfl, fun _ => inTy_tSort0.mpr ⟨False, equiv_refl _⟩⟩,
    ⟨_, emptyRecTy l, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    ⟨_, .sort (.succ .zero), rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩,
    ⟨_, c 2, rfl, rfl, rfl, rfl, rfl, fun _ => inTy_pair.mpr (mem_singleton_iff.mpr (equiv_refl _))⟩,
    ⟨_, unitRecTy l, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    ⟨_, .sort (.succ .zero), rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩,
    ⟨_, c 5, rfl, rfl, rfl, rfl, rfl, fun _ => inTy_pair.mpr (mem_upair_iff.mpr (.inl (equiv_refl _)))⟩,
    ⟨_, c 5, rfl, rfl, rfl, rfl, rfl, fun _ => inTy_pair.mpr (mem_upair_iff.mpr (.inr (equiv_refl _)))⟩,
    ⟨_, boolRecTy l, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  · intro ρ
    exact curry_typed finiteBase (emptyRecTy l) (fun _ _ _ => equiv_refl _) (emptyRec_valid l noArgs)
  · exact (inTy_tSort_pos (i := ⟨1, by decide⟩) (by decide)).mpr
      ⟨unitSet, small_three_lifts lift_unit lift_unit lift_unit, equiv_refl _⟩
  · intro ρ
    exact curry_typed finiteBase (unitRecTy l) (fun _ _ h => h 1) (unitRec_valid l noArgs)
  · exact (inTy_tSort_pos (i := ⟨1, by decide⟩) (by decide)).mpr
      ⟨boolSet, small_three_lifts lift_bool lift_bool lift_bool, equiv_refl _⟩
  · intro ρ
    exact curry_typed finiteBase (boolRecTy l) boolLeaf_ext (boolRec_valid l noArgs)


theorem unit_rec_iota (l : Level) (m a : Val)
    (hm : InTy m (tPi 1 (dataTy unitSet) (fun _ => standardAtoms.sort l)))
    (ha : InTy a (readGraph m empty)) :
    readArgs (standardAtoms.const 4 [l] []) [m, a, standardAtoms.const 3 [] []] ≈v a :=
  curry_reads finiteBase (fun _ _ h => h 1) (unitRec_valid l noArgs)
    (xs := [m,a,empty]) ⟨hm, ha, inTy_pair.mpr (mem_singleton_iff.mpr (equiv_refl _)), trivial⟩

theorem bool_rec_iota (l : Level) (m a b : Val)
    (hm : InTy m (tPi 1 (dataTy boolSet) (fun _ => standardAtoms.sort l)))
    (ha : InTy a (readGraph m empty)) (hb : InTy b (readGraph m (singleton empty))) :
    readArgs (standardAtoms.const 8 [l] []) [m, a, b, standardAtoms.const 6 [] []] ≈v a ∧
    readArgs (standardAtoms.const 8 [l] []) [m, a, b, standardAtoms.const 7 [] []] ≈v b := by
  have run (x : Val) (hx : x ∈v boolSet) :
      readArgs (standardAtoms.const 8 [l] []) [m,a,b,x] ≈v readGraph (boolBranches a b) x :=
    curry_reads finiteBase boolLeaf_ext (boolRec_valid l noArgs) (xs := [m,a,b,x])
      ⟨hm, ha, hb, inTy_pair.mpr hx, trivial⟩
  exact ⟨equiv_trans (run _ (mem_upair_iff.mpr (.inl (equiv_refl _)))) (boolBranch_false a b),
    equiv_trans (run _ (mem_upair_iff.mpr (.inr (equiv_refl _)))) (boolBranch_true a b)⟩


theorem nat_standard_instances (l : Level) :
    RealizesInstance standardAtoms 9 [] [] ∧ RealizesInstance standardAtoms 10 [] [] ∧
    RealizesInstance standardAtoms 11 [] [] ∧ RealizesInstance standardAtoms 12 [l] [] := by
  refine ⟨⟨_, .sort (.succ .zero), rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩,
    ⟨_, c 9, rfl, rfl, rfl, rfl, rfl, fun _ => inTy_pair.mpr (vonNeumann_mem_natSet 0)⟩,
    ⟨_, binder 1 .any (c 9) (c 9), rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩,
    ⟨_, natRecTy l, rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩⟩
  · exact (inTy_tSort_pos (i := ⟨1, by decide⟩) (by decide)).mpr
      ⟨natSet, small_three_lifts lift_nat lift_nat lift_nat, equiv_refl _⟩
  · apply inTy_pair.mpr
    have h : succValue ∈v piSet natSet (fun _ => natSet) :=
      mapGraph_mem (fun _ _ _ _ _ => equiv_refl _) (fun _ _ _ _ e => insert_self_congr e) (by
        intro x hx
        obtain ⟨n, he⟩ := mem_natSet_iff.mp hx
        exact mem_natSet_iff.mpr ⟨n+1, insert_self_congr he⟩)
    exact (mem_congr_right (piSet_congr (fun _ _ _ _ _ => equiv_refl _)
      (fun _ _ _ _ _ => equiv_refl _) (equiv_symm (carrier_pair _ _))
      (fun _ _ => equiv_symm (carrier_pair _ _)))).mp h
  · exact curry_typed natBase (natRecTy l) natLeaf_ext (natRec_valid l noArgs)

theorem nat_rec_iota (l : Level) (m z s : Val)
    (hm : InTy m (tPi 1 natCode (fun _ => standardAtoms.sort l)))
    (hz : InTy z (readGraph m empty))
    (hs : InTy s (tPi (levelNum l) natCode (fun x => tPi (levelNum l) (readGraph m x)
      (fun _ => readGraph m (readGraph succValue x))))) :
    readArgs (standardAtoms.const 12 [l] []) [m,z,s,standardAtoms.const 10 [] []] ≈v z ∧
    ∀ x, InTy x natCode →
      readArgs (standardAtoms.const 12 [l] []) [m,z,s,readGraph (standardAtoms.const 11 [] []) x] ≈v
        readArgs s [x, readArgs (standardAtoms.const 12 [l] []) [m,z,s,x]] := by
  have run (x : Val) (hx : InTy x natCode) :
      readArgs (standardAtoms.const 12 [l] []) [m,z,s,x] ≈v readGraph (natGraph z s) x :=
    curry_reads natBase natLeaf_ext (natRec_valid l noArgs) (xs := [m,z,s,x])
      ⟨hm,hz,hs,hx,trivial⟩
  refine ⟨equiv_trans (run _ (inTy_pair.mpr (vonNeumann_mem_natSet 0)))
    (natGraph_read z s (n := 0) (equiv_refl _)), ?_⟩
  intro x hx
  obtain ⟨n, he⟩ := mem_natSet_iff.mp (inTy_pair.mp hx)
  have hnext : readGraph succValue x ≈v vonNeumann (n+1) :=
    equiv_trans (succ_read hx) (insert_self_congr he)
  exact equiv_trans (run _ (inTy_pair.mpr (mem_natSet_iff.mpr ⟨n+1, hnext⟩)))
    (equiv_trans (natGraph_read z s hnext) (equiv_symm (readGraph_congr
      (readGraph_congr (equiv_refl s) he) (equiv_trans (run x hx) (natGraph_read z s he)))))


theorem or_standard_instances :
    RealizesInstance standardAtoms 13 [] [] ∧ RealizesInstance standardAtoms 14 [] [] ∧
    RealizesInstance standardAtoms 15 [] [] ∧ RealizesInstance standardAtoms 16 [] [] := by
  refine ⟨⟨_, orTy, rfl, rfl, rfl, rfl, rfl, fun _ => curry_typed natAtoms orTy orLeaf_ext (or_valid noArgs)⟩,
    ⟨_, orCtorTy 1, rfl, rfl, rfl, rfl, rfl, ?_⟩, ⟨_, orCtorTy 0, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    ⟨_, orRecTy, rfl, rfl, rfl, rfl, rfl, or_rec_typed⟩⟩
  all_goals
    intro ρ
    apply erased_pi
    intro a ha
    apply erased_pi
    intro b hb
    apply erased_pi
    intro x hx
    apply (InTy_congr (equiv_refl empty) (or_read ha hb)).mpr
    apply inTy_propTy.mpr
    refine ⟨equiv_refl _, ?_⟩
  · exact .inl (((inTy_proof_iff (inTy_tSort0.mp ha)).mp hx).2)
  · exact .inr (((inTy_proof_iff (inTy_tSort0.mp hb)).mp hx).2)

theorem or_rec_iota (a b m left right p : Val)
    (hl : InTy left (tPi 0 a (fun x => readGraph m (readArgs empty [a,b,x]))))
    (hr : InTy right (tPi 0 b (fun x => readGraph m (readArgs empty [a,b,x])))) :
    readArgs (standardAtoms.const 16 [] []) [a,b,m,left,right,readArgs (standardAtoms.const 14 [] []) [a,b,p]]
      ≈v readGraph left p ∧
    readArgs (standardAtoms.const 16 [] []) [a,b,m,left,right,readArgs (standardAtoms.const 15 [] []) [a,b,p]]
      ≈v readGraph right p :=
  ⟨equiv_trans (erased_reads _) (equiv_symm (read_empty (inTy_propTy.mp hl).1 p)),
   equiv_trans (erased_reads _) (equiv_symm (read_empty (inTy_propTy.mp hr).1 p))⟩


theorem eq_standard_instances (l k : Level) :
    RealizesInstance standardAtoms 17 [l] [] ∧ RealizesInstance standardAtoms 18 [l] [] ∧
    RealizesInstance standardAtoms 19 [l,k] [] := by
  refine ⟨⟨_, eqTy l, rfl, rfl, rfl, rfl, rfl, fun _ => curry_typed orAtoms _ eqLeaf_ext (eq_valid l noArgs)⟩,
    ⟨_, reflTy l, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    ⟨_, eqRecTy l k, rfl, rfl, rfl, rfl, rfl, fun _ => curry_typed eqBase _ eqRecLeaf_ext (eqRec_valid l k noArgs)⟩⟩
  intro ρ
  apply erased_pi
  intro D hD
  apply erased_pi
  intro x hx
  exact (InTy_congr (equiv_refl _) (eq_read l hD hx hx)).mpr
    (inTy_propTy.mpr ⟨equiv_refl _, equiv_refl x⟩)

theorem eq_rec_iota (l k : Level) (D m f a : Val)
    (hD : InTy D (standardAtoms.sort l)) (ha : InTy a D)
    (hm : InTy m (tPi 1 D (fun x => tPi 1 D (fun y =>
      tPi 1 (readArgs (standardAtoms.const 17 [l] []) [D,x,y]) (fun _ => standardAtoms.sort k)))))
    (hf : InTy f (tPi (levelNum k) D (fun x =>
      readArgs m [x,x,readArgs (standardAtoms.const 18 [l] []) [D,x]]))) :
    readArgs (standardAtoms.const 19 [l,k] []) [D,m,f,a,a,readArgs (standardAtoms.const 18 [l] []) [D,a]] ≈v
      readGraph f a := by
  have hp := (InTy_congr (erased_reads [D,a]) (eq_read l hD ha ha)).mpr
    (inTy_propTy.mpr ⟨equiv_refl _, equiv_refl a⟩)
  exact curry_reads eqBase eqRecLeaf_ext (eqRec_valid l k noArgs)
    (xs := [D,m,f,a,a,readArgs empty [D,a]]) ⟨hD,hm,hf,ha,ha,hp,trivial⟩

private theorem edgeGraph_as_map {P : Prop} {T : Val} {f : P → Val} {F : Val → Val}
    (hp : T ≈v propTy P) (h : ∀ p, InTy p T → ∀ q, f q ≈v F p) :
    edgeGraph P f ≈v mapGraph (carrier T) F := by
  constructor
  · intro q
    have hm : InTy empty T := (InTy_congr (equiv_refl empty) hp).mpr
      (inTy_propTy.mpr ⟨equiv_refl _, q.down.down⟩)
    obtain ⟨j, hj⟩ := mem_iff.mp (mem_carrier.mpr hm)
    exact ⟨j, pair_equiv_iff.mpr ⟨hj, h _ (mem_carrier.mp (mem_child _ j)) q.down.down⟩⟩
  · intro i
    have hm := mem_carrier.mp (mem_child (carrier T) i)
    obtain ⟨he, q⟩ := inTy_propTy.mp ((InTy_congr (equiv_refl _) hp).mp hm)
    exact ⟨⟨⟨q⟩⟩, pair_equiv_iff.mpr ⟨equiv_symm he, h _ hm q⟩⟩

/-- The first four typed arguments to declaration 22 are the type, relation,
motive and minor. Their precise telescope is shared with its typing proof. -/
def AccRecArgs (l k : Level) (D R m minor : Val) : Prop :=
  ArgsTyped accBase noArgs (accRecTy l k) [D,R,m,minor]

theorem acc_rec_iota (l k : Level) {D R m minor x field : Val}
    (args : AccRecArgs l k D R m minor) (hx : InTy x D) (hf : InTy field (downType l D R x)) :
    let recur := fun y p => readArgs (standardAtoms.const 22 [l,k] []) [D,R,m,minor,y,p]
    let maj := readArgs (standardAtoms.const 21 [l] []) [D,R,x,field]
    recur x maj ≈v readArgs minor [x,field,tLam (levelNum k) D (fun y =>
      tLam (levelNum k) (edge R y x) (fun q => recur y (readArgs field [y,q])))] := by
  obtain ⟨hD,hR,hm,hMinor,_⟩ := args
  let n := levelNum k
  let recFn := fun y p => readArgs (standardAtoms.const 22 [l,k] []) [D,R,m,minor,y,p]
  let maj := readArgs empty [D,R,x,field]
  let F := fun y q => recFn y (readArgs field [y,q])
  let ih := tLam n D (fun y => tLam n (edge R y x) (F y))
  change recFn x maj ≈v readArgs minor [x,field,ih]
  have ax : accessible D R x := by
    constructor
    intro y hy
    have e := (inTy_propTy.mp ((inTy_propTy.mp hf).2 y (mem_carrier.mp hy.1))).2 empty hy.2
    exact (inTy_propTy.mp ((InTy_congr (equiv_refl _) (acc_read l hD hR (mem_carrier.mp hy.1))).mp e)).2
  have runs {y q} (hy : InTy y D) (hq : InTy q (readArgs (accTypeValue l) [D,R,y])) :
      recFn y q ≈v accRecLeaf n (pushVal (pushVal (pushVal (pushVal (pushVal (pushVal noArgs D) R) m) minor) y) q) :=
    curry_reads accBase (accRecLeaf_ext n) (accRec_valid l k noArgs) (xs := [D,R,m,minor,y,q])
      ⟨hD,hR,hm,hMinor,hy,hq,trivial⟩
  have major := runs hx ((InTy_congr (erased_reads [D,R,x,field]) (acc_read l hD hR hx)).mpr
    (inTy_propTy.mpr ⟨equiv_refl _,ax⟩))
  have efield := (inTy_propTy.mp hf).1
  cases hn : n with
  | zero =>
    have h₁ := tPi_app n (denote_familyExt accBase _ _ _) hMinor hx
    have h₂ := tPi_app n (denote_familyExt accBase _ _ _) h₁ hf
    change InTy (readArgs minor [x,field]) (tPi n _ _) at h₂
    rw [hn] at h₂ major
    exact equiv_trans major (equiv_symm (read_empty (inTy_propTy.mp h₂).1 ih))
  | succ j =>
    rw [hn] at major
    apply equiv_trans major
    apply equiv_trans (guarded_at ax)
    cases ax with
    | intro _ down =>
      apply readGraph_congr (readGraph_congr (equiv_refl (readGraph minor x)) (equiv_symm efield))
      change accIHGraph (carrier D) (relates R) x
        (fun y h => accValue _ _ (stepAt minor) (down y h)) ≈v ih
      dsimp only [ih]
      rw [hn]
      have same (i : (carrier D).Index) :
          let y := (carrier D).child i
          edgeGraph (relates R y x) (fun h => accValue _ _ (stepAt minor)
            (down y ⟨mem_child (carrier D) i, h⟩)) ≈v tLam (j+1) (edge R y x) (F y) := by
        let y := (carrier D).child i
        have hy : InTy y D := mem_carrier.mp (mem_child _ i)
        apply edgeGraph_as_map (propTy_reify (edge_prop hR hy hx))
        intro q hq h
        have hh := (inTy_propTy.mp ((inTy_propTy.mp hf).2 y hy)).2 q hq
        have child := runs hy ((InTy_congr (equiv_trans (readArgs_congr efield [y,q])
          (erased_reads [y,q])) (equiv_refl _)).mpr hh)
        rw [hn] at child
        exact equiv_symm (equiv_trans child (guarded_at (down y ⟨mem_child _ i,h⟩)))
      exact ⟨fun i => ⟨i, pair_equiv_iff.mpr ⟨equiv_refl _,same i⟩⟩,
        fun i => ⟨i, pair_equiv_iff.mpr ⟨equiv_refl _,same i⟩⟩⟩

private theorem empty_list_of_length_zero {α : Type} {xs : List α} (h : xs.length = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => cases h

private theorem length_instance {d : Decl} {cid : ConstId} {ls : List Level} {es : List TaintEffect}
    (lookup : VerifiedEnv.standard.lookup cid = some d) (hl : ls.length = d.levelParams)
    (he : es.length = d.effParams) {sample : List Level}
    (one : RealizesInstance standardAtoms cid sample []) :
    ls.length = sample.length ∧ es = [] := by
  obtain ⟨d', _, hs, hls, hes, _⟩ := one
  cases Option.some.inj (lookup.symm.trans hs)
  exact ⟨hl.trans hls.symm, empty_list_of_length_zero (he.trans hes.symm)⟩

private theorem mono_instance {d : Decl} {cid : Nat} {ls : List Level} {es : List TaintEffect} (h : VerifiedEnv.standard.lookup cid = some d)
    (hl : ls.length = d.levelParams) (he : es.length = d.effParams)
    (model : RealizesInstance standardAtoms cid [] []) : RealizesInstance standardAtoms cid ls es := by
  obtain ⟨hls, rfl⟩ := length_instance h hl he model
  cases empty_list_of_length_zero hls
  exact model

private theorem one_instance {d : Decl} {cid : Nat} {ls : List Level} {es : List TaintEffect} (h : VerifiedEnv.standard.lookup cid = some d)
    (hl : ls.length = d.levelParams) (he : es.length = d.effParams)
    (model : ∀ l, RealizesInstance standardAtoms cid [l] []) : RealizesInstance standardAtoms cid ls es := by
  obtain ⟨hls, rfl⟩ := length_instance h hl he (model .zero)
  cases ls with
  | nil => cases hls
  | cons l tail =>
    cases empty_list_of_length_zero (Nat.succ.inj hls)
    exact model l

private theorem two_instance {d : Decl} {cid : Nat} {ls : List Level} {es : List TaintEffect} (h : VerifiedEnv.standard.lookup cid = some d)
    (hl : ls.length = d.levelParams) (he : es.length = d.effParams)
    (model : ∀ l k, RealizesInstance standardAtoms cid [l,k] []) : RealizesInstance standardAtoms cid ls es := by
  obtain ⟨hls, rfl⟩ := length_instance h hl he (model .zero .zero)
  cases ls with
  | nil => exact False.elim (Nat.noConfusion hls)
  | cons l tail =>
    cases tail with
    | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj hls))
    | cons k rest =>
      cases empty_list_of_length_zero (Nat.succ.inj (Nat.succ.inj hls))
      exact model l k

/-- Exhaustive over the real lookup table and all universe instances.
The upper sort bound is needed by product formation in the fundamental
theorem, not to type the curried primitive values. -/
theorem declaration (cid : ConstId) {d : Decl} {ls : List Level} {es : List TaintEffect}
    (h : VerifiedEnv.standard.lookup cid = some d) (hl : ls.length = d.levelParams)
    (he : es.length = d.effParams) : RealizesInstance standardAtoms cid ls es := by
  match cid with
  | 0 => exact mono_instance h hl he (finite_standard_instances .zero).1
  | 1 => exact one_instance h hl he (fun l => (finite_standard_instances l).2.1)
  | 2 => exact mono_instance h hl he (finite_standard_instances .zero).2.2.1
  | 3 => exact mono_instance h hl he (finite_standard_instances .zero).2.2.2.1
  | 4 => exact one_instance h hl he (fun l => (finite_standard_instances l).2.2.2.2.1)
  | 5 => exact mono_instance h hl he (finite_standard_instances .zero).2.2.2.2.2.1
  | 6 => exact mono_instance h hl he (finite_standard_instances .zero).2.2.2.2.2.2.1
  | 7 => exact mono_instance h hl he (finite_standard_instances .zero).2.2.2.2.2.2.2.1
  | 8 => exact one_instance h hl he (fun l => (finite_standard_instances l).2.2.2.2.2.2.2.2)
  | 9 => exact mono_instance h hl he (nat_standard_instances .zero).1
  | 10 => exact mono_instance h hl he (nat_standard_instances .zero).2.1
  | 11 => exact mono_instance h hl he (nat_standard_instances .zero).2.2.1
  | 12 => exact one_instance h hl he (fun l => (nat_standard_instances l).2.2.2)
  | 13 => exact mono_instance h hl he or_standard_instances.1
  | 14 => exact mono_instance h hl he or_standard_instances.2.1
  | 15 => exact mono_instance h hl he or_standard_instances.2.2.1
  | 16 => exact mono_instance h hl he or_standard_instances.2.2.2
  | 17 => exact one_instance h hl he (fun l => (eq_standard_instances l .zero).1)
  | 18 => exact one_instance h hl he (fun l => (eq_standard_instances l .zero).2.1)
  | 19 => exact two_instance h hl he (fun l k => (eq_standard_instances l k).2.2)
  | 20 => exact one_instance h hl he (fun l => (acc_standard_instances l .zero).1)
  | 21 => exact one_instance h hl he (fun l => (acc_standard_instances l .zero).2.1)
  | 22 => exact two_instance h hl he (fun l k => (acc_standard_instances l k).2.2)
  | _+23 => cases h

private theorem boundedSort_eq {l k : Level} (h : levelNum l = levelNum k) :
    boundedSort l = boundedSort k :=
  congrArg (fun n => if h : n < 4 then tSort ⟨n,h⟩ else empty) h

/-- Partial evaluation of a fixed, finite declaration telescope leaves only
its numerical marks and interpreted sort values as universe parameters. -/
private abbrev equalAtOne (i : Nat) := ∀ (l k : Level) (es : List TaintEffect),
  levelNum l = levelNum k → standardAtoms.const i [l] es = standardAtoms.const i [k] es

private abbrev equalAtTwo (i : Nat) := ∀ (l k l' k' : Level) (es : List TaintEffect),
  levelNum l = levelNum l' → levelNum k = levelNum k' →
  standardAtoms.const i [l,k] es = standardAtoms.const i [l',k'] es

set_option linter.unusedSimpArgs false in
private theorem one_slots : equalAtOne 1 ∧ equalAtOne 4 ∧ equalAtOne 8 ∧ equalAtOne 12 ∧
    equalAtOne 17 ∧ equalAtOne 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro l k es h
    dsimp only [standardAtoms, accBase, eqAtoms, eqBase, orAtoms, natAtoms, natBase,
    finiteAtoms, finiteBase, accTypeValue, eqValue, orValue,
    accRecTy, eqRecTy, accTy, eqTy, orTy, natRecTy, boolRecTy, unitRecTy, emptyRecTy,
    motiveTy, resultTy, atCtor, relTy, eqAt, reflAt, accAt, introAt, app4, app3, app2,
    ap, par, binder, c, poly, pSort, curry, denote, pushVal]
    first | rw [h, boundedSort_eq h] | rw [boundedSort_eq h] | rw [h]

set_option linter.unusedSimpArgs false in
private theorem two_slots : equalAtTwo 19 ∧ equalAtTwo 22 := by
  constructor
  all_goals
    intro l k l' k' es hl hk
    dsimp only [standardAtoms, accBase, eqAtoms, eqBase, orAtoms, natAtoms, natBase,
    finiteAtoms, finiteBase, accTypeValue, eqValue, orValue,
    accRecTy, eqRecTy, accTy, eqTy, orTy, natRecTy, boolRecTy, unitRecTy, emptyRecTy,
    motiveTy, resultTy, atCtor, relTy, eqAt, reflAt, accAt, introAt, app4, app3, app2,
    ap, par, binder, c, poly, pSort, curry, denote, pushVal]
    try rw [hl]
    try rw [hk]
    try rw [boundedSort_eq hl]
    try rw [boundedSort_eq hk]

private theorem one_levels {ls ls' : List Level} (h : LevelsEq ls ls') (hl : ls.length = 1)
    (c : Nat) (es : List TaintEffect) (slot : equalAtOne c) :
    standardAtoms.const c ls es = standardAtoms.const c ls' es := by
  match ls, ls' with
  | [l], [k] => exact slot l k es ((levelEq_iff _ _).mp h.1 _)
  | [], _ => cases hl
  | _ :: _ :: _, _ => exact (Nat.noConfusion (Nat.succ.inj hl) : False).elim
  | [_], [] => exact False.elim h
  | [_], _ :: _ :: _ => exact False.elim h.2

private theorem two_levels {ls ls' : List Level} (h : LevelsEq ls ls') (hl : ls.length = 2)
    (c : Nat) (es : List TaintEffect) (slot : equalAtTwo c) :
    standardAtoms.const c ls es = standardAtoms.const c ls' es := by
  match ls, ls' with
  | [l,k], [l',k'] => exact slot _ _ _ _ es ((levelEq_iff _ _).mp h.1 _) ((levelEq_iff _ _).mp h.2.1 _)
  | [], _ => exact False.elim (Nat.noConfusion hl)
  | [_], _ => exact False.elim (Nat.noConfusion (Nat.succ.inj hl))
  | _ :: _ :: _ :: _, _ => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj hl)))
  | [_,_], [] => exact False.elim h
  | [_,_], [_] => exact False.elim h.2
  | [_,_], _ :: _ :: _ :: _ => exact False.elim h.2.2

theorem const_congr {cid d ls ls' es} (h : VerifiedEnv.standard.lookup cid = some d)
    (hl : List.length ls = d.levelParams) (hh : LevelsEq ls ls') :
    standardAtoms.const cid ls es = standardAtoms.const cid ls' es := by
  match cid with
  | 0 => rfl
  | 1 =>
    cases Option.some.inj (show some ((VerifiedEnv.standard.lookup 1).get (by rfl)) = some d from h)
    exact one_levels hh hl _ es one_slots.1
  | 2 => rfl
  | 3 => rfl
  | 4 =>
    cases Option.some.inj (show some ((VerifiedEnv.standard.lookup 4).get (by rfl)) = some d from h)
    exact one_levels hh hl _ es one_slots.2.1
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 =>
    cases Option.some.inj (show some ((VerifiedEnv.standard.lookup 8).get (by rfl)) = some d from h)
    exact one_levels hh hl _ es one_slots.2.2.1
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 =>
    cases Option.some.inj (show some ((VerifiedEnv.standard.lookup 12).get (by rfl)) = some d from h)
    exact one_levels hh hl _ es one_slots.2.2.2.1
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 =>
    cases Option.some.inj (show some ((VerifiedEnv.standard.lookup 17).get (by rfl)) = some d from h)
    exact one_levels hh hl _ es one_slots.2.2.2.2.1
  | 18 =>
    cases Option.some.inj (show some ((VerifiedEnv.standard.lookup 18).get (by rfl)) = some d from h)
    exact one_levels hh hl _ es (fun _ _ _ _ => rfl)
  | 19 =>
    cases Option.some.inj (show some ((VerifiedEnv.standard.lookup 19).get (by rfl)) = some d from h)
    exact two_levels hh hl _ es two_slots.1
  | 20 =>
    cases Option.some.inj (show some ((VerifiedEnv.standard.lookup 20).get (by rfl)) = some d from h)
    exact one_levels hh hl _ es one_slots.2.2.2.2.2
  | 21 =>
    cases Option.some.inj (show some ((VerifiedEnv.standard.lookup 21).get (by rfl)) = some d from h)
    exact one_levels hh hl _ es (fun _ _ _ _ => rfl)
  | 22 =>
    cases Option.some.inj (show some ((VerifiedEnv.standard.lookup 22).get (by rfl)) = some d from h)
    exact two_levels hh hl _ es two_slots.2
  | _+23 => cases h

end Standard
/-- Scope and level bounds obtained at an actual bounded constant occurrence,
including its instantiated declaration type before conversions. -/
structure BoundedInstance (d : Decl) (ls : List Level) (es : List TaintEffect) : Prop where
  levelsScoped : ∀ l, l ∈ ls → l.inScope 0 = true
  effectsScoped : ∀ e, e ∈ es → EffectWF e
  levelsBounded : ls.all (fun l => decide (l.eval (fun _ => 0) ≤ 3)) = true
  typeBounded : ∃ T, d.ty.instLevelsAndEffs ls es = some T ∧ termLevelsLe 3 T = true

private theorem monoInstance {d T} (inst : d.ty.instLevelsAndEffs [] [] = some T)
    (bounded : termLevelsLe 3 T = true) : BoundedInstance d [] [] where
  levelsScoped _ h := nomatch h
  effectsScoped _ h := nomatch h
  levelsBounded := rfl
  typeBounded := ⟨T,inst,bounded⟩

/-- A model of the standard primitives and total definitions/theorems can
be restricted to its atoms. All sort and primitive values agree with the
ones used by the constructor computation theorems. Each transparent body
has a marked interpretation agreeing with its constant at every valuation. -/
structure TaggedEnvInterpretation (env : Env) (M : Atoms) : Prop where
  sorts : ∀ l, M.sort l ≈v Standard.standardAtoms.sort l
  primitives : ∀ cid d, VerifiedEnv.standard.lookup cid = some d →
    env.lookup cid = some d ∧ ∀ ls es, M.const cid ls es ≈v Standard.standardAtoms.const cid ls es
  levelCongr : ∀ cid d ls ls' es, env.lookup cid = some d → ls.length = d.levelParams →
    LevelsEq ls ls' → M.const cid ls es ≈v M.const cid ls' es
  newKinds : ∀ cid d, env.lookup cid = some d → VerifiedEnv.standard.lookup cid = none →
    (∃ body flag, d.kind = .def_ body flag) ∨ (∃ body, d.kind = .thm body)
  declarations : ∀ cid d ls es T, env.lookup cid = some d → ls.length = d.levelParams →
    es.length = d.effParams → d.ty.instLevelsAndEffs ls es = some T → BoundedInstance d ls es →
    ∃ t : Marked, t.erase = T ∧ declaredIn env t = true ∧
      ∀ ρ, InTy (M.const cid ls es) (denote M ρ t)
  transparent : ∀ cid d body ls es result, env.lookup cid = some d → d.kind = .def_ body true →
    body.instLevelsAndEffs ls es = some result → ls.length = d.levelParams → es.length = d.effParams →
    BoundedInstance d ls es → termLevelsLe 3 result = true →
    ∃ b : Marked, b.erase = result ∧ declaredIn env b = true ∧ ∀ ρ, M.const cid ls es ≈v denote M ρ b

theorem standard_tagged_interpretation : TaggedEnvInterpretation VerifiedEnv.standard Standard.standardAtoms where
  sorts _ := equiv_refl _
  primitives _ _ h := ⟨h, fun _ _ => equiv_refl _⟩
  levelCongr _ _ _ _ _ h hl eq := (Standard.const_congr h hl eq) ▸ equiv_refl _
  newKinds _ _ h hn := by rw [hn] at h; cases h
  declarations cid d ls es T h hl he inst _ := by
    obtain ⟨d', t, h', _, _, ht, hsco, hm⟩ := Standard.declaration cid h hl he
    cases Option.some.inj (h.symm.trans h')
    exact ⟨t, Option.some.inj (ht.symm.trans inst), hsco, hm⟩
  transparent cid d body ls es result h hk _ _ _ _ _ := by
    have noDef (ds : List Decl)
        (ok : ds.all (fun a => match a.kind with | .def_ _ _ => false | _ => true) = true)
        (lk : Env.lookupList cid ds = some d) : False := by
      induction ds with
      | nil => cases lk
      | cons a ds ih =>
        have hh := and_true.mp ok
        unfold Env.lookupList at lk
        split at lk
        · cases Option.some.inj lk
          have bad := hh.1
          change (match d.kind with | .def_ _ _ => false | _ => true) = true at bad
          rw [hk] at bad
          cases bad
        · exact ih hh.2 lk
    exact (noDef VerifiedEnv.standard.decls rfl h).elim

/-- Inversion through arbitrary conversions. A sort used as a term must be
a permitted source, including inside a binder. A product used as a term
requires a typing derivation for its codomain. -/
private def headFormation (bound : Nat) (env : Env) (ctx : Ctx) : Term → Prop
  | .sort l => l.eval (fun _ => 0) ≤ bound
  | .pi _ de _ a b => ∃ u eff, HasTypeLe bound env (⟨a,de,none⟩ :: ctx) b (.sort u) eff
  | _ => True

private theorem head_formation {bound env ctx e T eff} (ht : HasTypeLe bound env ctx e T eff) :
    headFormation bound env ctx e := by
  induction ht using HasTypeLe.rec (motive_2 := fun _ _ _ _ _ _ => True)
  all_goals first | exact trivial | assumption | exact ⟨_,_,by assumption⟩

/-- The highest source sort can be returned by a checked lambda. The lambda's
inferred product type then has no formation derivation at the same bound. -/
theorem bounded_lambda_without_bounded_type_formation :
    let e := Term.lamClean .prop (.sort BoundedExamples.two)
    let T := Term.piClean .prop (.sort BoundedExamples.three)
    checkClosedTermBounded 2 3 VerifiedEnv.standard e T .cleanS1 = true ∧
      HasTypeLe 2 VerifiedEnv.standard [] e T .cleanS1 ∧
      ¬ ∃ S eff, HasTypeLe 2 VerifiedEnv.standard [] T S eff := by
  refine ⟨rfl, ((BoundedChecker.infer 2 3 VerifiedEnv.standard [] _).get (by rfl)).typed, ?_⟩
  intro ⟨_, _, ht⟩
  obtain ⟨_, _, hb⟩ := head_formation ht
  have h : 3 ≤ 2 := head_formation hb
  exact (by decide : ¬ 3 ≤ 2) h

/-- A semantic realization of a declaration in its predecessor environment.
The witnesses below may depend on the instance. The single value assigned
to that instance agrees with the closed body at every valuation. -/
structure BodyInterpretation (env : Env) (M : Atoms) (d : Decl) (body : Term)
    (value : List Level → List TaintEffect → Val) : Prop where
  levelCongr : ∀ ls ls' es, ls.length = d.levelParams → LevelsEq ls ls' → value ls es ≈v value ls' es
  type : ∀ ls es T, ls.length = d.levelParams → es.length = d.effParams →
    d.ty.instLevelsAndEffs ls es = some T → BoundedInstance d ls es → ∃ t : Marked, t.erase = T ∧ declaredIn env t = true ∧
      ∀ ρ, InTy (value ls es) (denote M ρ t)
  body : ∀ ls es b, ls.length = d.levelParams → es.length = d.effParams →
    body.instLevelsAndEffs ls es = some b → BoundedInstance d ls es → termLevelsLe 3 b = true →
    ∃ m : Marked, m.erase = b ∧ declaredIn env m = true ∧
      ∀ ρ, value ls es ≈v denote M ρ m

def extendAtoms (M : Atoms) (cid : ConstId) (value : List Level → List TaintEffect → Val) : Atoms where
  sort := M.sort
  const i ls es := if i == cid then value ls es else M.const i ls es

private theorem extend_interpretation {env M d body value} (model : TaggedEnvInterpretation env M)
    (fresh : env.lookup d.id = none)
    (kind : (∃ flag, d.kind = .def_ body flag) ∨ d.kind = .thm body)
    (realized : BodyInterpretation env M d body value) :
    TaggedEnvInterpretation (env.addDecl d) (extendAtoms M d.id value) := by
  let N := extendAtoms M d.id value
  have look (i : ConstId) : (env.addDecl d).lookup i = (if i == d.id then some d else env.lookup i) := rfl
  have old {i : ConstId} (hi : (env.lookup i).isSome = true) : (i == d.id) = false := by
    cases h : (i == d.id) with
    | false => rfl
    | true =>
      cases (of_decide_eq_true h : i = d.id)
      rw [fresh] at hi
      cases hi
  have includes (i : ConstId) (hi : (env.lookup i).isSome = true) :
      ((env.addDecl d).lookup i).isSome = true := by rw [look, old hi]; exact hi
  have agrees {i : ConstId} (ls es) (hi : (env.lookup i).isSome = true) :
      M.const i ls es ≈v N.const i ls es := by
    change _ ≈v if i == d.id then value ls es else M.const i ls es
    rw [old hi]
    exact equiv_refl _
  have keep {t : Marked} (ht : declaredIn env t = true) (ρ) : denote M ρ t ≈v denote N ρ t :=
    denote_atoms_agree (M := M) (N := N) (fun l => equiv_refl (M.sort l)) (fun _ ls es hi => agrees ls es hi) ht ρ
  constructor
  · exact model.sorts
  · intro cid a h
    obtain ⟨ha,hv⟩ := model.primitives cid a h
    have known : (env.lookup cid).isSome = true := by rw [ha]; rfl
    exact ⟨by rw [look, old known]; exact ha,
      fun ls es => equiv_trans (equiv_symm (agrees ls es known)) (hv ls es)⟩
  · intro cid a ls ls' es ha hl eq
    rw [look] at ha
    split at ha
    · rename_i hc
      cases Option.some.inj ha
      change (if cid == d.id then value ls es else M.const cid ls es) ≈v
        (if cid == d.id then value ls' es else M.const cid ls' es)
      rw [if_pos hc, if_pos hc]
      exact realized.levelCongr _ _ _ hl eq
    · have known : (env.lookup cid).isSome = true := by rw [ha]; rfl
      exact equiv_trans (equiv_symm (agrees ls es known))
        (equiv_trans (model.levelCongr _ _ _ _ _ ha hl eq) (agrees ls' es known))
  · intro cid a ha unknown
    rw [look] at ha
    split at ha
    · cases Option.some.inj ha
      exact kind.elim (fun ⟨flag,hk⟩ => .inl ⟨body,flag,hk⟩) (fun hk => .inr ⟨body,hk⟩)
    · exact model.newKinds cid a ha unknown
  · intro cid a ls es T ha hl he inst eligible
    rw [look] at ha
    split at ha
    · rename_i hc
      cases Option.some.inj ha
      obtain ⟨t, ht, hsc, hv⟩ := realized.type ls es T hl he inst eligible
      refine ⟨t,ht,declaredIn_mono includes hsc,fun ρ => ?_⟩
      change InTy (if cid == d.id then value ls es else M.const cid ls es) _
      rw [if_pos hc]
      exact (InTy_congr (equiv_refl _) (keep hsc ρ)).mp (hv ρ)
    · have known : (env.lookup cid).isSome = true := by rw [ha]; rfl
      obtain ⟨t, ht, hsc, hv⟩ := model.declarations _ _ _ _ _ ha hl he inst eligible
      exact ⟨t,ht,declaredIn_mono includes hsc,
        fun ρ => (InTy_congr (agrees ls es known) (keep hsc ρ)).mp (hv ρ)⟩
  · intro cid a b ls es result ha hk inst hl he eligible hbnd
    rw [look] at ha
    split at ha
    · rename_i hc
      cases Option.some.inj ha
      have hb : body = b := by
        cases kind with
        | inl hd => obtain ⟨flag,hd⟩ := hd; cases hd.symm.trans hk; rfl
        | inr ht => cases ht.symm.trans hk
      cases hb
      obtain ⟨t, ht, hsc, hv⟩ := realized.body ls es result hl he inst eligible hbnd
      refine ⟨t,ht,declaredIn_mono includes hsc,fun ρ => ?_⟩
      change (if cid == d.id then value ls es else M.const cid ls es) ≈v _
      rw [if_pos hc]
      exact equiv_trans (hv ρ) (keep hsc ρ)
    · have known : (env.lookup cid).isSome = true := by rw [ha]; rfl
      obtain ⟨t, ht, hsc, hv⟩ := model.transparent _ _ _ _ _ _ ha hk inst hl he eligible hbnd
      exact ⟨t,ht,declaredIn_mono includes hsc,
        fun ρ => equiv_trans (equiv_symm (agrees ls es known)) (equiv_trans (hv ρ) (keep hsc ρ))⟩


/-- Each binder records its codomain sort in the raw context at that binder.
The sort witness may sit above the bounded judgment's last source sort. -/
def FormationMarks (env : Env) (ctx : Ctx) : Marked → Prop
  | .pi n _ de _ a b => FormationMarks env ctx a ∧
      FormationMarks env (⟨a.erase,de,none⟩ :: ctx) b ∧
      ∃ u eff, HasType env (⟨a.erase,de,none⟩ :: ctx) b.erase (.sort u) eff ∧
        (n = 0 ↔ u.eval (fun _ => 0) = 0)
  | .lam n _ de _ a b => FormationMarks env ctx a ∧
      FormationMarks env (⟨a.erase,de,none⟩ :: ctx) b ∧
      ∃ T u eb eT, HasType env (⟨a.erase,de,none⟩ :: ctx) b.erase T eb ∧
        HasType env (⟨a.erase,de,none⟩ :: ctx) T (.sort u) eT ∧
        (n = 0 ↔ u.eval (fun _ => 0) = 0)
  | .app _ f a => FormationMarks env ctx f ∧ FormationMarks env ctx a
  | .letIn a v b => FormationMarks env ctx a ∧ FormationMarks env ctx v ∧
      ∃ pre, FormationMarks env (⟨a.erase,pre,some v.erase⟩ :: ctx) b
  | _ => True

/-- Local conditions for product formation and beta at each reachable binder. -/
def ValidMarks (M : Atoms) (ρ : Nat → Val) : Marked → Prop
  | .pi n _ _ _ a b => ValidMarks M ρ a ∧ ∀ x, InTy x (denote M ρ a) →
      ValidMarks M (pushVal ρ x) b ∧
      FiberMark n (denote M (pushVal ρ x) b)
  | .lam n _ _ _ a b => ValidMarks M ρ a ∧ ∀ x, InTy x (denote M ρ a) →
      ValidMarks M (pushVal ρ x) b ∧ (n = 0 → denote M (pushVal ρ x) b ≈v empty)
  | .app _ f a => ValidMarks M ρ f ∧ ValidMarks M ρ a
  | .letIn a v b => ValidMarks M ρ a ∧ ValidMarks M ρ v ∧
      ValidMarks M (pushVal ρ (denote M ρ v)) b
  | _ => True

theorem validMarks_beta {M ρ n k r de ce a b x}
    (h : ValidMarks M ρ (.lam n r de ce a b)) (hx : InTy (denote M ρ x) (denote M ρ a)) :
    denote M ρ (.app k (.lam n r de ce a b) x) ≈v denote M ρ (b.bind (Marked.single x)) :=
  equiv_trans (tPi_beta n hx (denote_familyExt M b _ _) ((h.2 _ hx).2))
    (equiv_symm (denote_substTop M b x ρ))

structure RealizedBody (env : Env) (M : Atoms) (d : Decl) (body : Term)
    (value : List Level → List TaintEffect → Val) : Prop where
  admitted : EnvWF (env.addDecl d)
  levelCongr : ∀ ls ls' es, ls.length = d.levelParams → LevelsEq ls ls' → value ls es ≈v value ls' es
  type : ∀ ls es T, ls.length = d.levelParams → es.length = d.effParams →
    d.ty.instLevelsAndEffs ls es = some T → BoundedInstance d ls es → ∃ t : Marked, t.erase = T ∧ declaredIn env t = true ∧
      FormationMarks env [] t ∧
      ∀ ρ, ValidMarks M ρ t ∧ InTy (value ls es) (denote M ρ t)
  body : ∀ ls es b, ls.length = d.levelParams → es.length = d.effParams →
    body.instLevelsAndEffs ls es = some b → BoundedInstance d ls es → termLevelsLe 3 b = true →
    ∃ m : Marked, m.erase = b ∧ declaredIn env m = true ∧
      FormationMarks env [] m ∧
      ∀ ρ, ValidMarks M ρ m ∧ value ls es ≈v denote M ρ m

private theorem RealizedBody.interpretation {env M d b v} (h : RealizedBody env M d b v) :
    BodyInterpretation env M d b v where
  levelCongr := h.levelCongr
  type ls es T hl he hi eligible := by
    obtain ⟨t,r,s,_,ht⟩ := h.type ls es T hl he hi eligible
    exact ⟨t,r,s,fun ρ => (ht ρ).2⟩
  body ls es b hl he hi eligible hbnd := by
    obtain ⟨t,r,s,_,ht⟩ := h.body ls es b hl he hi eligible hbnd
    exact ⟨t,r,s,fun ρ => (ht ρ).2⟩

/-- The standard environment followed by fresh certified definitions or theorems.
Certificates refer to the predecessor in which their bodies were checked. -/
inductive TaggedEnvModel : Env → Atoms → Prop where
  | standard : TaggedEnvModel VerifiedEnv.standard Standard.standardAtoms
  | extend {env M d b v} : TaggedEnvModel env M → env.lookup d.id = none →
      ((∃ flag, d.kind = .def_ b flag) ∨ d.kind = .thm b) → RealizedBody env M d b v →
      TaggedEnvModel (env.addDecl d) (extendAtoms M d.id v)

theorem TaggedEnvModel.interpretation {env M} (h : TaggedEnvModel env M) : TaggedEnvInterpretation env M := by
  induction h with
  | standard => exact standard_tagged_interpretation
  | extend _ fresh kind body ih => exact extend_interpretation ih fresh kind body.interpretation

private def constInstanceAt (env : Env) : Term → Prop
  | .const cid ls es => ∃ d, env.lookup cid = some d ∧ ls.length = d.levelParams ∧
      es.length = d.effParams ∧ BoundedInstance d ls es
  | _ => True

private theorem constInstance_of_typing {env Γ e T eff} (typed : HasTypeLe 2 env Γ e T eff) :
    constInstanceAt env e := by
  induction typed using HasTypeLe.rec (motive_2 := fun _ _ _ _ _ _ => True)
  all_goals first | assumption | exact True.intro | skip
  rename_i bound
  exact ⟨_,by assumption,by assumption,by assumption,by assumption,by assumption,
    (and_true.mp (and_true.mp bound).1).2,_,by assumption,(and_true.mp bound).2⟩

/-- Every bounded constant occurrence, through any number of conversions,
has a semantic witness at its original instantiated declaration type. -/
theorem TaggedEnvModel.const_instance {env M Γ cid ls es T eff} (model : TaggedEnvModel env M)
    (typed : HasTypeLe 2 env Γ (.const cid ls es) T eff) :
    ∃ d t, env.lookup cid = some d ∧ d.ty.instLevelsAndEffs ls es = some (Marked.erase t) ∧
      declaredIn env t = true ∧ ∀ ρ, InTy (M.const cid ls es) (denote M ρ t) := by
  obtain ⟨d,lookup,hl,he,instanceOK⟩ := constInstance_of_typing typed
  obtain ⟨S,inst,_⟩ := instanceOK.typeBounded
  obtain ⟨t,erase,scope,mem⟩ := model.interpretation.declarations cid d ls es S lookup hl he inst instanceOK
  exact ⟨d,t,lookup,erase ▸ inst,scope,mem⟩

theorem TaggedEnvModel.wellFormed {env M} (h : TaggedEnvModel env M) : EnvWF env := by
  cases h with
  | standard => exact VerifiedEnv.standard_wf
  | extend _ _ _ body => exact body.admitted

theorem standard_tagged_model : TaggedEnvModel VerifiedEnv.standard Standard.standardAtoms := .standard

theorem envModel_extend_def {env M d body flag value} (model : TaggedEnvModel env M)
    (fresh : env.lookup d.id = none) (kind : d.kind = .def_ body flag)
    (realized : RealizedBody env M d body value) :
    TaggedEnvModel (env.addDecl d) (extendAtoms M d.id value) :=
  .extend model fresh (.inl ⟨flag,kind⟩) realized

theorem envModel_extend_thm {env M d body value} (model : TaggedEnvModel env M)
    (fresh : env.lookup d.id = none) (kind : d.kind = .thm body)
    (realized : RealizedBody env M d body value) :
    TaggedEnvModel (env.addDecl d) (extendAtoms M d.id value) :=
  .extend model fresh (.inr kind) realized

/-- Both judgments use a fixed marked expression in a given assignment.
In particular, two uses of SemVal with the same marks evaluate to the same
raw value. Relating different marks for a common source is a further lemma. -/
def SemTy (M : Atoms) (ρ : Nat → Val) (a : Marked) (i : Fin 4) : Prop :=
  InTy (denote M ρ a) (tSort i)

def SemVal (M : Atoms) (ρ : Nat → Val) (e a : Marked) : Prop :=
  InTy (denote M ρ e) (denote M ρ a)

theorem semTy_pi (W : BoundedTower) {M ρ a b i j r de le}
    (ha : SemTy M ρ a i) (hb : ∀ x, InTy x (denote M ρ a) → SemTy M (pushVal ρ x) b j) :
    SemTy M ρ (.pi j.val r de le a b) (imaxSort i j) :=
  tPi_formation_bounded W i j ha
    (fun _ _ _ _ h => denote_congr M b (pushVal_congr (fun _ => equiv_refl _) h)) hb

theorem semVal_lam {M ρ a b t n r de ce}
    (hb : ∀ x, InTy x (denote M ρ a) → SemVal M (pushVal ρ x) b t)
    (hprop : n = 0 → ∀ x, InTy x (denote M ρ a) → IsPropTy (denote M (pushVal ρ x) t)) :
    SemVal M ρ (.lam n r de ce a b) (.pi n r de ce a t) :=
  tPi_lam n (denote_familyExt M t _ _) (denote_familyExt M b _ _) hb hprop

theorem semVal_app {M ρ f x a b n r de le} (hf : SemVal M ρ f (.pi n r de le a b))
    (hx : SemVal M ρ x a) : SemVal M ρ (.app n f x) (b.bind (Marked.single x)) :=
  (InTy_congr (equiv_refl _) (denote_substTop M b x ρ)).mpr
    (tPi_app n (denote_familyExt M b _ _) hf hx)

theorem semVal_letIn {M ρ a v b t} (hb : SemVal M (pushVal ρ (denote M ρ v)) b t) :
    SemVal M ρ (.letIn a v b) (t.bind (Marked.single v)) :=
  (InTy_congr (equiv_refl _) (denote_substTop M t v ρ)).mpr hb

theorem semVal_conv {M ρ e S T} (h : SemVal M ρ e S) (eq : denote M ρ S ≈v denote M ρ T) :
    SemVal M ρ e T := (InTy_congr (equiv_refl _) eq).mp h

/-- Local effects participate in the typing rules. The raw binder types and
let values identify the two telescopes when comparing sort derivations. -/
def sameTelescope (Γ Δ : Ctx) :=
  Γ.map (fun e => (e.ty,e.val)) = Δ.map (fun e => (e.ty,e.val))

/-- Only the zero/positive distinction is observed by the tagged semantics.
The two clauses concern raw typing of a type and raw typing of a value whose
type itself has a sort. They make no reference to semantic evaluation. -/
structure SortClassification (env : Env) : Prop where
  type : ∀ {Γ Δ e u v i j}, sameTelescope Γ Δ →
    HasType env Γ e (.sort u) i → HasType env Δ e (.sort v) j →
    (u.eval (fun _ => 0) = 0 ↔ v.eval (fun _ => 0) = 0)
  value : ∀ {Γ Δ e A B u v i j k l}, sameTelescope Γ Δ →
    HasType env Γ e A i → HasType env Γ A (.sort u) j →
    HasType env Δ e B k → HasType env Δ B (.sort v) l →
    (u.eval (fun _ => 0) = 0 ↔ v.eval (fun _ => 0) = 0)

private theorem extendTelescope {Γ Δ a b v w} (de ce : TaintEffect)
    (h : sameTelescope Γ Δ) (ha : a = b) (hv : v = w) :
    sameTelescope (⟨a,de,v⟩ :: Γ) (⟨b,ce,w⟩ :: Δ) := by
  cases ha
  cases hv
  exact congrArg (List.cons _) h

private theorem mark_pi_eq {n k : Nat} (h : n = 0 ↔ k = 0) (D : Val) (B : Val → Val) :
    tPi n D B = tPi k D B := by
  cases n <;> cases k
  · rfl
  · exact False.elim (Nat.noConfusion (h.mp rfl))
  · exact False.elim (Nat.noConfusion (h.mpr rfl))
  · rfl

private theorem mark_lam_eq {n k : Nat} (h : n = 0 ↔ k = 0) (D : Val) (B : Val → Val) :
    tLam n D B = tLam k D B := by
  cases n <;> cases k
  · rfl
  · exact False.elim (Nat.noConfusion (h.mp rfl))
  · exact False.elim (Nat.noConfusion (h.mpr rfl))
  · rfl

private theorem formed_agree {env : Env} (C : SortClassification env) (M : Atoms) (m : Marked)
    {s : Marked} {Γ Δ : Ctx} {ρ τ : Nat → Val}
    (hr : ∀ i, ρ i ≈v τ i) (hΓ : sameTelescope Γ Δ) (erase : m.erase = s.erase)
    (hm : FormationMarks env Γ m) (hs : FormationMarks env Δ s) : denote M ρ m ≈v denote M τ s := by
  induction m generalizing s Γ Δ ρ τ with
  | sort | const => cases s <;> cases erase; exact equiv_refl _
  | var => cases s <;> cases erase; exact hr _
  | pi n r de le a b ha hb =>
    cases s <;> try (solve | cases erase)
    rename_i k r' de' le' a' b'
    injection erase with rr rd re ad bd
    cases rr; cases rd; cases re
    have ctx := extendTelescope de de hΓ ad (rfl : (none : Option Term) = none)
    obtain ⟨u,eu,hu,mu⟩ := hm.2.2
    obtain ⟨v,ev,hv,mv⟩ := hs.2.2
    have tags := mu.trans ((C.type ctx hu (bd ▸ hv)).trans mv.symm)
    change tPi n _ _ ≈v tPi k _ _
    rw [mark_pi_eq tags]
    exact tPi_congr k (ha hr hΓ ad hm.1 hs.1)
      (fun x y eq => hb (pushVal_congr hr eq) ctx bd hm.2.1 hs.2.1)
      (denote_familyExt M _ _ _) (denote_familyExt M _ _ _)
  | lam n r de ce a b ha hb =>
    cases s <;> try (solve | cases erase)
    rename_i k r' de' ce' a' b'
    injection erase with rr rd re ad bd
    cases rr; cases rd; cases re
    have ctx := extendTelescope de de hΓ ad (rfl : (none : Option Term) = none)
    obtain ⟨A,u,eb,eu,ht,hu,mu⟩ := hm.2.2
    obtain ⟨B,v,eb',ev,ht',hv,mv⟩ := hs.2.2
    have tags := mu.trans ((C.value ctx ht hu (bd ▸ ht') hv).trans mv.symm)
    change tLam n _ _ ≈v tLam k _ _
    rw [mark_lam_eq tags]
    exact tLam_congr k (ha hr hΓ ad hm.1 hs.1)
      (denote_familyExt M _ _ _) (denote_familyExt M _ _ _)
      (fun x _ => hb (pushVal_congr hr (equiv_refl x)) ctx bd hm.2.1 hs.2.1)
  | app _ f a hf ha =>
    cases s <;> try (solve | cases erase)
    injection erase with fd ad
    exact readGraph_congr (hf hr hΓ fd hm.1 hs.1) (ha hr hΓ ad hm.2 hs.2)
  | letIn a v b ha hv hb =>
    cases s <;> try (solve | cases erase)
    rename_i a2 v2 b2
    injection erase with ad vd bd
    obtain ⟨e,be⟩ := hm.2.2
    obtain ⟨e',be'⟩ := hs.2.2
    exact hb (s := b2) (τ := pushVal τ (denote M τ v2)) (pushVal_congr hr (hv hr hΓ vd hm.2.1 hs.2.1))
      (extendTelescope e e' hΓ ad (congrArg some vd)) bd be be'

theorem formationMarks_denote_unique {env M Γ ρ m s} (C : SortClassification env)
    (eq : m.erase = s.erase) (hm : FormationMarks env Γ m) (hs : FormationMarks env Γ s) :
    denote M ρ m ≈v denote M ρ s :=
  formed_agree C M m (fun _ => equiv_refl _) rfl eq hm hs

/-- All realizations of a source term at one marked type, closed under
extensional equivalence of values. -/
def RealizesAt (env : Env) (M : Atoms) (Γ : Ctx) (ρ : Nat → Val)
    (e : Term) (S : Marked) (v : Val) : Prop :=
  ∃ x : Marked, x.erase = e ∧ FormationMarks env Γ x ∧ ValidMarks M ρ x ∧
    SemVal M ρ x S ∧ v ≈v denote M ρ x

def ReadsType (env : Env) (M : Atoms) (Γ : Ctx) (ρ : Nat → Val) (T : Term) (S : Marked) : Prop :=
  S.erase = T ∧ FormationMarks env Γ S ∧ ValidMarks M ρ S

/-- The left endpoint has a witness. At each admissible reading of the
common type, the two endpoints realize the same values. -/
structure RealizesDefEq (env : Env) (M : Atoms) (Γ : Ctx) (ρ : Nat → Val) (a b T : Term) : Prop where
  witness : ∃ S v, ReadsType env M Γ ρ T S ∧ RealizesAt env M Γ ρ a S v
  agree : ∀ S, ReadsType env M Γ ρ T S → ∀ v,
    RealizesAt env M Γ ρ a S v ↔ RealizesAt env M Γ ρ b S v

theorem RealizesDefEq.refl {env M Γ ρ a T}
    (h : ∃ S v, ReadsType env M Γ ρ T S ∧ RealizesAt env M Γ ρ a S v) :
    RealizesDefEq env M Γ ρ a a T := ⟨h,fun _ _ _ => Iff.rfl⟩

theorem RealizesDefEq.symm {env M Γ ρ a b T} (h : RealizesDefEq env M Γ ρ a b T) :
    RealizesDefEq env M Γ ρ b a T := by
  obtain ⟨S,v,hs,hv⟩ := h.witness
  exact ⟨⟨S,v,hs,(h.agree S hs v).mp hv⟩,fun A ha w => (h.agree A ha w).symm⟩

theorem RealizesDefEq.trans {env M Γ ρ a b c T}
    (ab : RealizesDefEq env M Γ ρ a b T) (bc : RealizesDefEq env M Γ ρ b c T) :
    RealizesDefEq env M Γ ρ a c T :=
  ⟨ab.witness,fun S hs v => (ab.agree S hs v).trans (bc.agree S hs v)⟩

/-- When the raw sort classification is available, a single pair of
formed witnesses suffices to establish agreement for every reading. -/
theorem RealizesDefEq.of_formed {env M Γ ρ a b T S v} (C : SortClassification env)
    (read : ReadsType env M Γ ρ T S) (ha : RealizesAt env M Γ ρ a S v) (hb : RealizesAt env M Γ ρ b S v) :
    RealizesDefEq env M Γ ρ a b T := by
  have move {a b R w} (hw : RealizesAt env M Γ ρ a R w) (hr : ReadsType env M Γ ρ T R)
      (a0 : RealizesAt env M Γ ρ a S v) (b0 : RealizesAt env M Γ ρ b S v) :
      RealizesAt env M Γ ρ b R w := by
    obtain ⟨x,hx,fx,_,_,wx⟩ := hw
    obtain ⟨x0,hx0,fx0,_,_,vx⟩ := a0
    obtain ⟨y,hy,fy,vy,ty,ev⟩ := b0
    have arg := formationMarks_denote_unique (M := M) (ρ := ρ) C (hx.trans hx0.symm) fx fx0
    have sort := formationMarks_denote_unique (M := M) (ρ := ρ) C (read.1.trans hr.1.symm) read.2.1 hr.2.1
    exact ⟨y,hy,fy,vy,semVal_conv ty sort,equiv_trans wx (equiv_trans arg (equiv_trans (equiv_symm vx) ev))⟩
  exact ⟨⟨S,v,read,ha⟩,fun _ hr _ => ⟨fun hw => move hw hr ha hb,fun hw => move hw hr hb ha⟩⟩

theorem RealizesDefEq.proofIrrel {env M Γ ρ a b P}
    (typeWitness : ∃ S, ReadsType env M Γ ρ P S)
    (typed : ∀ S, ReadsType env M Γ ρ P S → IsPropTy (denote M ρ S) ∧
      (∃ v, RealizesAt env M Γ ρ a S v) ∧ (∃ v, RealizesAt env M Γ ρ b S v)) :
    RealizesDefEq env M Γ ρ a b P := by
  obtain ⟨S,hs⟩ := typeWitness
  obtain ⟨v,hv⟩ := (typed S hs).2.1
  refine ⟨⟨S,v,hs,hv⟩,fun R hr w => ?_⟩
  obtain ⟨prop,ax,bx⟩ := typed R hr
  have transfer {e f} (he : RealizesAt env M Γ ρ e R w) (hf : ∃ u, RealizesAt env M Γ ρ f R u) :
      RealizesAt env M Γ ρ f R w := by
    obtain ⟨x,_,_,_,tx,wx⟩ := he
    obtain ⟨_,y,hy,fy,vy,ty,_⟩ := hf
    exact ⟨y,hy,fy,vy,ty,equiv_trans wx (tagged_proof_irrel prop tx ty)⟩
  exact ⟨fun h => transfer h bx,fun h => transfer h ax⟩

/-- Sorts, variables and constants have a unique marked preimage under erasure. -/
private def atomic : Marked → Prop
  | .sort _ | .var _ | .const _ _ _ => True
  | _ => False

private theorem atomic_read {env M Γ ρ S v m} (h : atomic m) :
    RealizesAt env M Γ ρ m.erase S v ↔ SemVal M ρ m S ∧ v ≈v denote M ρ m := by
  constructor
  · intro ⟨x,eq,_,_,tx,hx⟩
    have same : x = m := by
      cases m <;> first | contradiction | cases x <;> cases eq <;> rfl
    cases same
    exact ⟨tx,hx⟩
  · intro ⟨t,e⟩
    refine ⟨m,rfl,?_,?_,t,e⟩ <;> cases m <;> first | exact True.intro | contradiction

private theorem atomic_conversion {env M Γ ρ a b S T} (ha : atomic a) (hb : atomic b)
    (read : ReadsType env M Γ ρ T S) (typed : SemVal M ρ a S) (eq : denote M ρ a ≈v denote M ρ b) :
    RealizesDefEq env M Γ ρ a.erase b.erase T := by
  refine ⟨⟨S,_,read,(atomic_read ha).mpr ⟨typed,equiv_refl _⟩⟩,fun R _ v => ?_⟩
  apply (atomic_read ha).trans
  apply Iff.trans _ (atomic_read hb).symm
  have mem := InTy_congr eq (equiv_refl (denote M ρ R))
  exact ⟨fun ⟨ta,va⟩ => ⟨mem.mp ta,equiv_trans va eq⟩,
    fun ⟨tb,vb⟩ => ⟨mem.mpr tb,equiv_trans vb (equiv_symm eq)⟩⟩

theorem TaggedEnvModel.sort_mem {env M} (model : TaggedEnvModel env M) {l : Level}
    (bound : l.eval (fun _ => 0) ≤ 2) : InTy (M.sort l) (M.sort (.succ l)) := by
  apply (InTy_congr (model.interpretation.sorts l) (model.interpretation.sorts (.succ l))).mpr
  change InTy (Standard.boundedSort l) (Standard.boundedSort (.succ l))
  let n := l.eval (fun _ => 0)
  have small : n < 4 := Nat.le_trans (Nat.succ_le_succ bound) (by decide)
  have next : n+1 < 4 := Nat.succ_le_succ (Nat.succ_le_succ bound)
  rw [Standard.boundedSort_at l small,Standard.boundedSort_at (.succ l) next]
  change InTy (tSort ⟨n,small⟩) (tSort ⟨n+1,next⟩)
  change n ≤ 2 at bound
  generalize n = k at bound small next ⊢
  cases k with
  | zero => exact tSort0_in_tSort1
  | succ k =>
    cases k with
    | zero => exact tSort1_in_tSort2
    | succ k =>
      cases k with
      | zero => exact tSort2_in_tSort3
      | succ k => exact ((by decide : ¬ 3 ≤ 2) (Nat.le_trans (Nat.le_add_left 3 k) bound)).elim

theorem RealizesDefEq.sortEq {env M Γ ρ l k} (model : TaggedEnvModel env M)
    (bound : l.eval (fun _ => 0) ≤ 2) (h : levelEq l k = true) :
    RealizesDefEq env M Γ ρ (.sort l) (.sort k) (.sort (.succ l)) := by
  have eq : Standard.standardAtoms.sort l = Standard.standardAtoms.sort k :=
    Standard.boundedSort_eq ((levelEq_iff l k).mp h _)
  exact atomic_conversion (a := .sort l) (b := .sort k) (S := .sort (.succ l))
    trivial trivial ⟨rfl,trivial,trivial⟩ (model.sort_mem bound)
    (equiv_trans (model.interpretation.sorts _) (eq ▸ equiv_symm (model.interpretation.sorts _)))

theorem RealizesDefEq.constCong {env M Γ ρ cid d ls ks es S T} (model : TaggedEnvModel env M)
    (found : env.lookup cid = some d) (arity : ls.length = d.levelParams) (eq : LevelsEq ls ks)
    (read : ReadsType env M Γ ρ T S) (typed : SemVal M ρ (.const cid ls es) S) :
    RealizesDefEq env M Γ ρ (.const cid ls es) (.const cid ks es) T :=
  atomic_conversion (a := .const cid ls es) (b := .const cid ks es) trivial trivial read typed
    (model.interpretation.levelCongr _ _ _ _ _ found arity eq)

/-- Membership at the upper endpoint suffices for this lambda even though
its product type has no bounded formation derivation. -/
theorem top_lambda_semVal (ρ : Nat → Val) :
    SemVal Standard.standardAtoms ρ
      (.lam 1 .any .cleanS1 .cleanS1 (.sort .zero) (.sort BoundedExamples.two))
      (.pi 1 .any .cleanS1 .cleanS1 (.sort .zero) (.sort BoundedExamples.three)) :=
  semVal_lam (fun _ _ => tSort2_in_tSort3) (fun h => nomatch h)

/-- A type with two nested products. Only its inner mark varies. -/
def nestedArrow (n : Nat) : Marked :=
  .pi 1 .any .cleanS1 .cleanS1 (Plane1Closure.propArrow n) (.sort .zero)

private theorem erased_prop_arrow_empty (x : Val) (hx : InTy x (tPi 0 tSort0 (fun _ => tSort0))) : False := by
  have impossible := (inTy_propTy.mp hx).2 (propTy False) (inTy_tSort0.mpr ⟨False, equiv_refl _⟩)
  obtain ⟨P, hp⟩ := inTy_tSort0.mp impossible
  exact AczelModelBoundary.pair_not_equiv_empty _ _ (equiv_symm hp)

/-- Agreement on erasure, outer mark, and tagged result universe does not
force agreement on a nested domain. Both readings of (Prop → Prop) → Prop
are small data codes. The inner zero mark violates the inner Pi rule. -/
theorem nested_marks_at_same_tagged_type (W : BoundedTower) (ρ : Nat → Val) :
    (nestedArrow 1).erase = (nestedArrow 0).erase ∧
    checkClosedTermBounded 2 6 VerifiedEnv.standard (nestedArrow 1).erase .type0 .cleanS1 = true ∧
    SemTy Standard.standardAtoms ρ (nestedArrow 1) ⟨1,by decide⟩ ∧
    SemTy Standard.standardAtoms ρ (nestedArrow 0) ⟨1,by decide⟩ ∧
    ¬ denote Standard.standardAtoms ρ (nestedArrow 1) ≈v denote Standard.standardAtoms ρ (nestedArrow 0) := by
  let i : Fin 4 := ⟨1,by decide⟩
  let z : Fin 4 := ⟨0,by decide⟩
  let D := tPi 1 tSort0 (fun _ => tSort0)
  let E := tPi 0 tSort0 (fun _ => tSort0)
  have hd : InTy D tSort1 := tPi_formation_bounded W i i tSort0_in_tSort1
    (fun _ _ _ _ _ => equiv_refl _) (fun _ _ => tSort0_in_tSort1)
  have he : InTy E tSort0 := inTy_tSort0.mpr ⟨_, equiv_refl _⟩
  refine ⟨rfl, rfl, tPi_formation_bounded W i i hd (fun _ _ _ _ _ => equiv_refl _) (fun _ _ => tSort0_in_tSort1),
    tPi_formation_bounded W z i he (fun _ _ _ _ _ => equiv_refl _) (fun _ _ => tSort0_in_tSort1), ?_⟩
  have good : InTy (tLam 1 tSort0 id) D :=
    tPi_lam 1 (fun _ _ _ _ _ => equiv_refl _) (fun _ _ _ _ e => e) (fun _ h => h) (fun h => nomatch h)
  have bad : InTy empty (tPi 1 E (fun _ => tSort0)) := by
    apply inTy_pair.mpr
    apply (mem_piSet_iff (fun _ _ _ _ _ => equiv_refl _)).mpr
    exact ⟨fun x hx => (not_mem_empty x hx).elim, fun x hx => (erased_prop_arrow_empty x (mem_carrier.mp hx)).elim,
      fun x y _ h _ => (not_mem_empty (pair x y) h).elim⟩
  intro h
  have transferred : InTy empty (tPi 1 D (fun _ => tSort0)) := (InTy_congr (equiv_refl empty) h).mpr bad
  obtain ⟨y, app, _⟩ := app_exists (B := fun _ => carrier tSort0)
    (fun _ _ _ _ _ => equiv_refl _) (inTy_pair.mp transferred) (mem_carrier.mpr good)
  exact not_mem_empty _ app

/-- Recursive mark validity recovers coherence for the shared-type example
above. This result only needs the formation tags of actually reached fibers. -/
theorem nested_valid_marks_agree {n k : Nat} (ρ : Nat → Val)
    (hn : ValidMarks Standard.standardAtoms ρ (nestedArrow n))
    (hk : ValidMarks Standard.standardAtoms ρ (nestedArrow k)) :
    denote Standard.standardAtoms ρ (nestedArrow n) ≈v denote Standard.standardAtoms ρ (nestedArrow k) := by
  have inner := tPi_carriers_of_formed_fibers (D := tSort0) (E := tSort0)
    (B := fun _ => tSort0) (C := fun _ => tSort0) n k (equiv_refl _)
    (fun _ _ => equiv_refl _) (fun x hx => (hn.1.2 x hx).2) (fun x hx => (hk.1.2 x hx).2)
    (fun _ _ _ _ _ => equiv_refl _) (fun _ _ _ _ _ => equiv_refl _)
  exact tPi_congr_carriers 1 inner (fun _ _ => equiv_refl (carrier tSort0))
    (fun _ _ _ _ _ => equiv_refl _) (fun _ _ _ _ _ => equiv_refl _)

/-- Realization for a closed source judgment asks for both marked syntax
trees and membership at their actual denotations. -/
def ClosedTaggedRealization (M : Atoms) (e T : Term) : Prop :=
  ∃ m t : Marked, m.erase = e ∧ t.erase = T ∧ SemVal M (fun _ => empty) m t

theorem empty_has_no_tagged_realizer {env M} (model : TaggedEnvModel env M) (e : Term) :
    ¬ ClosedTaggedRealization M e (.const 0 [] []) := by
  intro ⟨m,t,_,he,hv⟩
  have eq : t = .const 0 [] [] := by cases t <;> cases he; rfl
  cases eq
  have h := (model.interpretation.primitives 0 _ (show VerifiedEnv.standard.lookup 0 =
    some ((VerifiedEnv.standard.lookup 0).get (by rfl)) from rfl)).2 [] []
  exact InTy_propTy_false _ ((InTy_congr (equiv_refl _) h).mp hv)

theorem consistency_of_tagged_realization {env M} (model : TaggedEnvModel env M)
    (realize : ∀ e eff, HasTypeLe 2 env [] e (.const 0 [] []) eff →
      ClosedTaggedRealization M e (.const 0 [] [])) :
    ¬ ∃ e eff, HasTypeLe 2 env [] e (.const 0 [] []) eff :=
  fun ⟨e,eff,ht⟩ => empty_has_no_tagged_realizer model e (realize e eff ht)


/-- A derivation may need larger universes than the terms in its conclusion. -/
private def EventuallyBounded (P : Nat → Prop) : Prop := ∃ k, ∀ n, k ≤ n → P n

private theorem eventually_pure {P : Nat → Prop} (h : ∀ n, P n) : EventuallyBounded P :=
  ⟨0, fun n _ => h n⟩

private theorem eventually_apply {P Q : Nat → Prop} (hp : EventuallyBounded P)
    (hf : EventuallyBounded (fun n => P n → Q n)) : EventuallyBounded Q := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hf
  exact ⟨i+j, fun n h => hj n (Nat.le_trans (Nat.le_add_left j i) h)
    (hi n (Nat.le_trans (Nat.le_add_right i j) h))⟩

private theorem eventually_and {p q : Nat → Bool}
    (hp : EventuallyBounded fun n => p n = true) (hq : EventuallyBounded fun n => q n = true) :
    EventuallyBounded fun n => (p n && q n) = true :=
  eventually_apply hp (eventually_apply hq (eventually_pure fun _ b a => and_true.mpr ⟨a,b⟩))

private theorem eventually_list {α : Type} (xs : List α) (p : Nat → α → Bool)
    (h : ∀ x, EventuallyBounded fun n => p n x = true) :
    EventuallyBounded fun n => xs.all (p n) = true := by
  induction xs with
  | nil => exact eventually_pure fun _ => rfl
  | cons x xs ih => exact eventually_and (h x) ih

private theorem eventually_term (e : Term) : EventuallyBounded fun n => termLevelsLe (n+1) e = true := by
  induction e with
  | sort l => exact ⟨_, fun _ h => decide_eq_true (Nat.le_succ_of_le h)⟩
  | var => exact eventually_pure fun _ => rfl
  | const cid ls es => exact eventually_list ls _ (fun l => ⟨l.eval (fun _ => 0),
      fun _ h => decide_eq_true (Nat.le_succ_of_le h)⟩)
  | pi _ _ _ _ _ ha hb | lam _ _ _ _ _ ha hb | app _ _ ha hb => exact eventually_and ha hb
  | letIn _ _ _ ha hv hb => exact eventually_and (eventually_and ha hv) hb

private theorem eventually_ctx (ctx : Ctx) : EventuallyBounded fun n => contextLevelsLe (n+1) ctx = true := by
  apply eventually_list
  intro entry
  apply eventually_and (eventually_term entry.ty)
  cases entry.val with
  | none => exact eventually_pure fun _ => rfl
  | some v => exact eventually_term v

private theorem eventually_typing (env ctx e T eff)
    (h : EventuallyBounded fun n => typingLevelsLe n ctx e T = true → HasTypeLe n env ctx e T eff) :
    EventuallyBounded fun n => HasTypeLe n env ctx e T eff :=
  eventually_apply (eventually_and (eventually_and (eventually_ctx ctx) (eventually_term e))
    (eventually_term T)) h

private theorem eventually_conversion (env ctx a b T eff)
    (h : EventuallyBounded fun n => conversionLevelsLe n ctx a b T = true → DefEqLe n env ctx a b T eff) :
    EventuallyBounded fun n => DefEqLe n env ctx a b T eff :=
  eventually_apply (eventually_and (eventually_and (eventually_and (eventually_ctx ctx) (eventually_term a))
    (eventually_term T)) (eventually_term b)) h

private theorem sort_source_le {n ctx l e} (h : typingLevelsLe n ctx e (.sort (.succ l)) = true) :
    l.eval (fun _ => 0) ≤ n :=
  Nat.le_of_succ_le_succ (of_decide_eq_true (and_true.mp h).2)

set_option maxHeartbeats 900000 in
/-- Every finite unrestricted derivation, including each conversion detour,
has a common ceiling for all of its premises. -/
theorem eventually_bounded_derivations (env : Env) :
    (∀ {ctx e T eff}, HasType env ctx e T eff → ∃ k, ∀ n, k ≤ n → HasTypeLe n env ctx e T eff) ∧
    (∀ {ctx a b T eff}, DefEq env ctx a b T eff → ∃ k, ∀ n, k ≤ n → DefEqLe n env ctx a b T eff) := by
  constructor
  case' left =>
    intro ctx e T eff ht
    change EventuallyBounded _
    induction ht using HasType.rec (motive_2 := fun ctx a b T eff _ =>
      EventuallyBounded fun n => DefEqLe n env ctx a b T eff)
  case' right =>
    intro ctx a b T eff he
    change EventuallyBounded _
    induction he using DefEq.rec (motive_1 := fun ctx e T eff _ =>
      EventuallyBounded fun n => HasTypeLe n env ctx e T eff)
  all_goals
    (first | apply eventually_typing | apply eventually_conversion)
    repeat' (rename_i ih; apply eventually_apply ih; clear ih)
    apply eventually_pure
    intros
    first
      | solve | apply HasTypeLe.sort <;> first | assumption | apply sort_source_le; assumption
      | solve | apply HasTypeLe.var <;> first | assumption
      | solve | apply HasTypeLe.const <;> first | assumption
      | solve | apply HasTypeLe.pi <;> first | assumption
      | solve | apply HasTypeLe.lam <;> first | assumption
      | solve | apply HasTypeLe.app <;> first | assumption
      | solve | apply HasTypeLe.letIn <;> first | assumption
      | solve | apply HasTypeLe.conv <;> first | assumption
      | solve | apply DefEqLe.refl <;> first | assumption
      | solve | apply DefEqLe.symm <;> first | assumption
      | solve | apply DefEqLe.trans <;> first | assumption
      | solve | apply DefEqLe.sortEq <;> first | assumption | apply sort_source_le; exact (and_true.mp (by assumption)).1
      | solve | apply DefEqLe.piCong <;> first | assumption
      | solve | apply DefEqLe.lamCong <;> first | assumption
      | solve | apply DefEqLe.appCong <;> first | assumption
      | solve | apply DefEqLe.constCong <;> first | assumption
      | solve | apply DefEqLe.beta <;> first | assumption
      | solve | apply DefEqLe.zeta <;> first | assumption
      | solve | apply DefEqLe.localDelta <;> first | assumption
      | solve | apply DefEqLe.delta <;> first | assumption
      | solve | apply DefEqLe.iota <;> first | assumption
      | solve | apply DefEqLe.eta <;> first | assumption
      | solve | apply DefEqLe.proofIrrel <;> first | assumption

/-- Checking every finite ceiling suffices for unrestricted declarative consistency. -/
theorem consistency_iff_all_bounds (env : Env) :
    (¬ ∃ e eff, HasType env [] e (.const 0 [] []) eff) ↔
    (∀ n, ¬ ∃ e eff, HasTypeLe n env [] e (.const 0 [] []) eff) := by
  constructor
  · intro h n ⟨e,eff,ht⟩
    exact h ⟨e,eff,hasTypeLe_to_hasType ht⟩
  · intro h ⟨e,eff,ht⟩
    obtain ⟨k,hk⟩ := (eventually_bounded_derivations env).1 ht
    exact h k ⟨e,eff,hk k (Nat.le_refl _)⟩

namespace CheckerValidity

private def push (ρ : Nat → Prop) (p : Prop) : Nat → Prop
  | 0 => p
  | n+1 => ρ n

/-- A predicate for the conversion fragment implemented by bounded ascription.
Applications occurring in types are opaque to this checker. -/
private def Holds (ρ : Nat → Prop) : Term → Prop
  | .var i => ρ i
  | .const cid _ _ => cid ≠ 0
  | .pi _ _ _ a b => ∀ p : Prop, Holds ρ a → Holds (push ρ p) b
  | _ => True

private theorem pi_iff {A A' : Prop} {B B' : Prop → Prop} (ha : A ↔ A')
    (hb : ∀ p, B p ↔ B' p) : (∀ p, A → B p) ↔ (∀ p, A' → B' p) :=
  ⟨fun h p a => (hb p).mp (h p (ha.mpr a)), fun h p a => (hb p).mpr (h p (ha.mp a))⟩

private theorem rename_iff (e : Term) {ρ τ : Nat → Prop} {s : Nat → Nat}
    (eq : ∀ i, ρ (s i) ↔ τ i) : Holds ρ (e.rename s) ↔ Holds τ e := by
  induction e generalizing ρ τ s with
  | var i => exact eq i
  | pi _ _ _ _ _ ha hb =>
    apply pi_iff (ha eq)
    intro p
    apply hb
    intro i
    cases i with | zero => exact Iff.rfl | succ i => exact eq i
  | sort | const | lam | app | letIn => exact Iff.rfl

private theorem bind_iff (e : Term) {ρ τ : Nat → Prop} {s : Nat → Term}
    (eq : ∀ i, Holds ρ (s i) ↔ τ i) : Holds ρ (e.bind s) ↔ Holds τ e := by
  induction e generalizing ρ τ s with
  | var i => exact eq i
  | pi _ _ _ _ _ ha hb =>
    apply pi_iff (ha eq)
    intro p
    apply hb
    intro i
    cases i with
    | zero => exact Iff.rfl
    | succ i => exact (rename_iff (s i) (ρ := push ρ p) (τ := ρ) (s := Nat.succ)
        (fun _ => Iff.rfl)).trans (eq i)
  | sort | const | lam | app | letIn => exact Iff.rfl

private theorem substTop_iff (e v : Term) (ρ : Nat → Prop) :
    Holds ρ (e.substTop v) ↔ Holds (push ρ (Holds ρ v)) e := by
  apply bind_iff
  intro i
  cases i <;> exact Iff.rfl

private def Good : Ctx → (Nat → Prop) → Prop
  | [], _ => True
  | e :: ctx, ρ => Holds (fun i => ρ (i+1)) e.ty ∧ Good ctx (fun i => ρ (i+1))

private theorem good_var {ctx ρ i entry} (h : Good ctx ρ) (found : Ctx.lookup ctx i = some entry) :
    Holds ρ (entry.ty.shift (i+1) 0) := by
  induction ctx generalizing i ρ with
  | nil => cases found
  | cons e ctx ih =>
    cases i with
    | zero =>
      cases Option.some.inj found
      exact (rename_iff entry.ty (τ := fun n => ρ (n+1)) (fun _ => Iff.rfl)).mpr h.1
    | succ i =>
      have hi := ih h.2 found
      apply (rename_iff entry.ty (τ := fun j => ρ ((j+(i+1))+1)) (fun _ => Iff.rfl)).mpr
      exact (rename_iff entry.ty (ρ := fun j => ρ (j+1)) (fun _ => Iff.rfl)).mp hi

/-- Standard recursors return a motive application. Constructors return an
inductive family or a positive constant identifier. -/
private def goodResult : Term → Bool
  | .var _ => false
  | .const i _ _ => i != 0
  | .pi _ _ _ _ b => goodResult b
  | _ => true

private theorem result_holds {e : Term} (ok : goodResult e = true) (ρ : Nat → Prop) : Holds ρ e := by
  induction e generalizing ρ with
  | var => cases ok
  | const i => intro he; cases he; cases ok
  | pi _ _ _ _ b _ hb => exact fun p _ => hb ok (push ρ p)
  | sort | lam | app | letIn => trivial

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a,rfl,h⟩

private theorem inst_good {ls es t} (e : Term) (ok : goodResult e = true)
    (hi : e.instCore ls es = some t) : goodResult t = true := by
  induction e generalizing t with
  | sort =>
    unfold Term.instCore at hi
    split at hi <;> cases hi
    rfl
  | var => cases ok
  | const =>
    unfold Term.instCore at hi
    split at hi
    · cases hi
    · obtain ⟨_,_,h⟩ := bind_some hi
      cases Option.some.inj h
      exact ok
  | pi _ _ _ _ _ _ hb =>
    unfold Term.instCore at hi
    obtain ⟨_,_,h⟩ := bind_some hi
    obtain ⟨_,_,h⟩ := bind_some h
    obtain ⟨_,_,h⟩ := bind_some h
    obtain ⟨cod,hcod,h⟩ := bind_some h
    cases Option.some.inj h
    exact hb (t := cod) ok hcod
  | lam =>
    unfold Term.instCore at hi
    obtain ⟨_,_,hi⟩ := bind_some hi
    obtain ⟨_,_,hi⟩ := bind_some hi
    obtain ⟨_,_,hi⟩ := bind_some hi
    obtain ⟨_,_,hi⟩ := bind_some hi
    cases Option.some.inj hi
    rfl
  | app =>
    unfold Term.instCore at hi
    obtain ⟨_,_,hi⟩ := bind_some hi
    obtain ⟨_,_,hi⟩ := bind_some hi
    cases Option.some.inj hi
    rfl
  | letIn =>
    unfold Term.instCore at hi
    obtain ⟨_,_,hi⟩ := bind_some hi
    obtain ⟨_,_,hi⟩ := bind_some hi
    obtain ⟨_,_,hi⟩ := bind_some hi
    cases Option.some.inj hi
    rfl

private theorem standard_holds {cid d ls es t} (found : VerifiedEnv.standard.lookup cid = some d)
    (hi : d.ty.instLevelsAndEffs ls es = some t) (ρ : Nat → Prop) : Holds ρ t := by
  have good : goodResult d.ty = true := by
    match cid with
    | 0 => cases Option.some.inj found; rfl
    | 1 => cases Option.some.inj found; rfl
    | 2 => cases Option.some.inj found; rfl
    | 3 => cases Option.some.inj found; rfl
    | 4 => cases Option.some.inj found; rfl
    | 5 => cases Option.some.inj found; rfl
    | 6 => cases Option.some.inj found; rfl
    | 7 => cases Option.some.inj found; rfl
    | 8 => cases Option.some.inj found; rfl
    | 9 => cases Option.some.inj found; rfl
    | 10 => cases Option.some.inj found; rfl
    | 11 => cases Option.some.inj found; rfl
    | 12 => cases Option.some.inj found; rfl
    | 13 => cases Option.some.inj found; rfl
    | 14 => cases Option.some.inj found; rfl
    | 15 => cases Option.some.inj found; rfl
    | 16 => cases Option.some.inj found; rfl
    | 17 => cases Option.some.inj found; rfl
    | 18 => cases Option.some.inj found; rfl
    | 19 => cases Option.some.inj found; rfl
    | 20 => cases Option.some.inj found; rfl
    | 21 => cases Option.some.inj found; rfl
    | 22 => cases Option.some.inj found; rfl
    | _+23 => cases found
  unfold Term.instLevelsAndEffs at hi
  split at hi
  · exact result_holds (inst_good _ good hi) ρ
  · cases hi

private theorem ascribe_holds {n env ctx e T ρ}
    (r : BoundedChecker.Inferred n env ctx e) (hr : Holds ρ r.ty)
    (ok : (BoundedChecker.ascribe r T).isSome = true) : Holds ρ T := by
  by_cases he : r.ty = T
  · exact he ▸ hr
  unfold BoundedChecker.ascribe at ok
  rw [dif_neg he] at ok
  cases r with
  | mk ty eff ht => cases ty <;> cases T <;> first | exact True.intro | cases ok

private theorem guarded_some {α : Type} {P : Prop} [Decidable P] {f : P → Option α} {y : α}
    (ok : (if h : P then f h else none) = some y) : ∃ h, f h = some y := by
  by_cases h : P
  · exact ⟨h, (dif_pos h).symm.trans ok⟩
  · rw [dif_neg h] at ok
    cases ok

private theorem infer_holds (n fuel : Nat)
    {ctx e ρ} {r : BoundedChecker.Inferred n VerifiedEnv.standard ctx e}
    (hg : Good ctx ρ) (ok : BoundedChecker.infer n fuel VerifiedEnv.standard ctx e = some r) :
    Holds ρ r.ty := by
  induction fuel generalizing ctx e ρ with
  | zero => cases ok
  | succ fuel ih =>
    cases e with
    | sort l =>
      obtain ⟨_,ok⟩ := guarded_some ok
      change (if _ : _ then some _ else none) = some r at ok
      obtain ⟨_,eq⟩ := guarded_some ok
      cases Option.some.inj eq
      trivial
    | var i =>
      obtain ⟨⟨entry,found⟩,_,ok⟩ := bind_some ok
      obtain ⟨_,_,ok⟩ := bind_some ok
      change (if _ : _ then some _ else none) = some r at ok
      obtain ⟨_,eq⟩ := guarded_some ok
      cases Option.some.inj eq
      exact good_var hg found
    | const cid ls es =>
      obtain ⟨⟨d,found⟩,_,ok⟩ := bind_some ok
      dsimp only at ok
      iterate 5 (obtain ⟨_,ok⟩ := guarded_some ok)
      obtain ⟨⟨ty,inst⟩,_,ok⟩ := bind_some ok
      obtain ⟨_,_,ok⟩ := bind_some ok
      obtain ⟨_,_,ok⟩ := bind_some ok
      change (if _ : _ then some _ else none) = some r at ok
      obtain ⟨_,eq⟩ := guarded_some ok
      cases Option.some.inj eq
      exact standard_holds found inst ρ
    | pi role de le a b =>
      obtain ⟨⟨ty,_,_⟩,_,ok⟩ := bind_some ok
      cases ty <;> try (change none = some r at ok; cases ok)
      obtain ⟨⟨ty,_,_⟩,_,ok⟩ := bind_some ok
      cases ty <;> try (change none = some r at ok; cases ok)
      obtain ⟨_,_,ok⟩ := bind_some ok
      obtain ⟨_,_,ok⟩ := bind_some ok
      obtain ⟨_,_,ok⟩ := bind_some ok
      change (if _ : _ then some _ else none) = some r at ok
      obtain ⟨_,eq⟩ := guarded_some ok
      cases Option.some.inj eq
      trivial
    | lam role de ce a b =>
      obtain ⟨⟨ty,_,_⟩,_,ok⟩ := bind_some ok
      cases ty <;> try (change none = some r at ok; cases ok)
      obtain ⟨body,hb,ok⟩ := bind_some ok
      obtain ⟨_,_,ok⟩ := bind_some ok
      obtain ⟨_,_,ok⟩ := bind_some ok
      obtain ⟨_,_,ok⟩ := bind_some ok
      dsimp only at ok
      iterate 2 (obtain ⟨_,ok⟩ := guarded_some ok)
      obtain ⟨_,_,ok⟩ := bind_some ok
      change (if _ : _ then some _ else none) = some r at ok
      obtain ⟨_,eq⟩ := guarded_some ok
      cases Option.some.inj eq
      intro p hp
      exact ih (ρ := push ρ p) ⟨hp,hg⟩ hb
    | app f a =>
      obtain ⟨⟨ty,ef,ht⟩,hf,ok⟩ := bind_some ok
      cases ty <;> try (change none = some r at ok; cases ok)
      rename_i role de le dom cod
      have fn := ih hg hf
      obtain ⟨arg,ha,ok⟩ := bind_some ok
      obtain ⟨typed,htyped,ok⟩ := bind_some ok
      dsimp only at ok
      obtain ⟨_,ok⟩ := guarded_some ok
      obtain ⟨_,_,ok⟩ := bind_some ok
      change (if _ : _ then some _ else none) = some r at ok
      obtain ⟨_,eq⟩ := guarded_some ok
      cases Option.some.inj eq
      exact (substTop_iff cod a ρ).mpr (fn (Holds ρ a)
        (ascribe_holds arg (ih hg ha) (by rw [htyped]; rfl)))
    | letIn a v b =>
      obtain ⟨⟨ty,_,_⟩,_,ok⟩ := bind_some ok
      cases ty <;> try (change none = some r at ok; cases ok)
      obtain ⟨val,hv,ok⟩ := bind_some ok
      obtain ⟨typed,htyped,ok⟩ := bind_some ok
      obtain ⟨⟨pre,hpre⟩,_,ok⟩ := bind_some ok
      obtain ⟨body,hb,ok⟩ := bind_some ok
      obtain ⟨_,_,ok⟩ := bind_some ok
      change (if _ : _ then some _ else none) = some r at ok
      obtain ⟨_,eq⟩ := guarded_some ok
      cases Option.some.inj eq
      apply (substTop_iff _ _ ρ).mpr
      apply ih (ρ := push ρ (Holds ρ v)) _ hb
      exact ⟨ascribe_holds val (ih hg hv) (by rw [htyped]; rfl), hg⟩

/-- Bounded inference and ascription preserve validity at every ceiling.
Identifier zero denotes false in this interpretation. -/
theorem rejects_empty (ceiling fuel : Nat) (e : Term) (bound : TaintEffect) :
    checkClosedTermBounded ceiling fuel VerifiedEnv.standard e (.const 0 [] []) bound = false := by
  cases h : checkClosedTermBounded ceiling fuel VerifiedEnv.standard e (.const 0 [] []) bound with
  | false => rfl
  | true =>
    unfold checkClosedTermBounded at h
    have ok := (and_true.mp h).2
    cases hi : BoundedChecker.infer ceiling fuel VerifiedEnv.standard [] e with
    | none => rw [hi] at ok; cases ok
    | some r =>
      rw [hi] at ok
      have holds := infer_holds ceiling fuel (ρ := fun _ => True) (ctx := []) trivial hi
      exact False.elim (ascribe_holds r holds (and_true.mp ok).1 rfl)

end CheckerValidity

theorem checkClosedTermBounded_consistent (_ : BoundedTower) (fuel : Nat) (e : Term) (bound : TaintEffect) :
    checkClosedTermBounded 2 fuel VerifiedEnv.standard e (.const 0 [] []) bound = false :=
  CheckerValidity.rejects_empty 2 fuel e bound


namespace BooleanExtension

private abbrev c (i : Nat) : Marked := .const i [] []
private abbrev body (n : Nat) : Marked :=
  .app n (.lam n .any .cleanS1 .cleanS1 (c 2) (c 7)) (c 3)
private abbrev d : Decl := ⟨23, 0, 0, .cleanS1, .constSimple 5, .def_ (body 1).erase true⟩
private abbrev env := VerifiedEnv.standard.addDecl d

private theorem mono {t T : Term}
    (ht : t.instLevelsAndEffs [] [] = some t) (hT : T.instLevelsAndEffs [] [] = some T)
    (h : HasTypeLe 2 VerifiedEnv.standard [] t T .cleanS1) :
    SchemaTyped VerifiedEnv.standard [] 0 0 t T .cleanS1 := by
  intro ls es hl he _ _
  cases List.eq_nil_of_length_eq_zero hl
  cases List.eq_nil_of_length_eq_zero he
  exact ⟨[],t,T,.cleanS1,.cleanS1,rfl,ht,hT,rfl,hasTypeLe_to_hasType h,rfl⟩

private theorem admitted : EnvWF env := by
  apply EnvWF.def_ (d := d) (val := (body 1).erase) (transparent := true) VerifiedEnv.standard_wf rfl rfl
  · exact ⟨rfl, rfl, .cleanS1, rfl, rfl⟩
  · exact ⟨.cleanS1,rfl,rfl⟩
  · exact ⟨_, mono (t := d.ty) (T := .type0) rfl rfl (((BoundedChecker.infer 2 3 VerifiedEnv.standard [] d.ty).get (by rfl)).typed)⟩
  · exact mono rfl rfl (((BoundedChecker.infer 2 5 VerifiedEnv.standard [] (body 1).erase).get (by rfl)).typed)

private theorem converts :
    DefEqLe 2 env [] (.constSimple 23) (.constSimple 7) (.constSimple 5) .cleanS1 := by
  have ht := ((BoundedChecker.infer 2 5 env [] (body 1).erase).get (by rfl)).typed
  have step : DefEqLe 2 env [] (.constSimple 23) (body 1).erase (.constSimple 5) .cleanS1 :=
    .delta (decl := d) (val := (body 1).erase) rfl rfl rfl
      (((BoundedChecker.infer 2 1 env [] (.constSimple 23)).get (by rfl)).typed) ht
      ⟨⟨rfl,rfl⟩,all_true.mp rfl⟩ rfl
  have beta : DefEqLe 2 env [] (body 1).erase (.constSimple 7) (.constSimple 5) .cleanS1 :=
    .beta ht (((BoundedChecker.infer 2 1 env [] (.constSimple 7)).get (by rfl)).typed)
      ⟨⟨rfl,rfl⟩,all_true.mp rfl⟩ rfl
  exact .trans step beta rfl rfl

private theorem zero_read (ρ : Nat → Val) :
    denote Standard.standardAtoms ρ (body 0) ≈v empty :=
  tPi_beta 0 (D := dataTy unitSet) (x := empty) (f := fun _ => empty)
    (inTy_pair.mpr (mem_singleton_iff.mpr (equiv_refl _))) (fun _ _ _ _ _ => equiv_refl _) (fun _ => equiv_refl _)

private theorem erased_body : BodyInterpretation VerifiedEnv.standard Standard.standardAtoms d (body 1).erase
    (fun _ _ => empty) where
  levelCongr _ _ _ _ _ := equiv_refl _
  type ls es T hl he hi _ := by
    cases List.eq_nil_of_length_eq_zero hl
    cases List.eq_nil_of_length_eq_zero he
    cases Option.some.inj hi
    exact ⟨c 5,rfl,rfl,fun _ => inTy_pair.mpr (mem_upair_iff.mpr (.inl (equiv_refl _)))⟩
  body ls es b hl he hi _ _ := by
    cases List.eq_nil_of_length_eq_zero hl
    cases List.eq_nil_of_length_eq_zero he
    cases Option.some.inj hi
    exact ⟨body 0,rfl,rfl,fun ρ => equiv_symm (zero_read ρ)⟩

/-- A well-formed transparent definition reduces to Boolean true. With only
erasure and membership as checks, its lambda can be erased and assigned
Boolean false. Both endpoints of the conversion are closed constants. -/
theorem erasure_model_fails_conversion :
    ∃ env M, EnvWF env ∧ TaggedEnvInterpretation env M ∧
      DefEqLe 2 env [] (.constSimple 23) (.constSimple 7) (.constSimple 5) .cleanS1 ∧
      ¬ M.const 23 [] [] ≈v M.const 7 [] [] := by
  exact ⟨env, _, admitted, extend_interpretation standard_tagged_interpretation (by rfl) (.inl ⟨true,rfl⟩) erased_body,
    converts, empty_not_equiv_singleton⟩

private theorem unit_mem : InTy (Standard.standardAtoms.const 3 [] []) (Standard.standardAtoms.const 2 [] []) :=
  inTy_pair.mpr (mem_singleton_iff.mpr (equiv_refl _))

private theorem valid_body (ρ : Nat → Val) : ValidMarks Standard.standardAtoms ρ (body 1) :=
  ⟨⟨trivial,fun _ _ => ⟨trivial,fun h => nomatch h⟩⟩,trivial⟩

private theorem formed_body : FormationMarks VerifiedEnv.standard [] (body 1) := by
  let ctx : Ctx := [⟨.constSimple 2,.cleanS1,none⟩]
  exact ⟨⟨trivial,trivial,.constSimple 5,.succ .zero,.cleanS1,.cleanS1,
    hasTypeLe_to_hasType (((BoundedChecker.infer 2 1 VerifiedEnv.standard ctx (.constSimple 7)).get (by rfl)).typed),
    hasTypeLe_to_hasType (((BoundedChecker.infer 2 1 VerifiedEnv.standard ctx (.constSimple 5)).get (by rfl)).typed),
    Iff.rfl⟩, trivial⟩

private theorem true_body : RealizedBody VerifiedEnv.standard Standard.standardAtoms d (body 1).erase
    (fun _ _ => singleton empty) where
  admitted := admitted
  levelCongr _ _ _ _ _ := equiv_refl _
  type ls es T hl he hi _ := by
    cases List.eq_nil_of_length_eq_zero hl
    cases List.eq_nil_of_length_eq_zero he
    cases Option.some.inj hi
    exact ⟨c 5,rfl,rfl,trivial,fun _ =>
      ⟨trivial,inTy_pair.mpr (mem_upair_iff.mpr (.inr (equiv_refl _)))⟩⟩
  body ls es b hl he hi _ _ := by
    cases List.eq_nil_of_length_eq_zero hl
    cases List.eq_nil_of_length_eq_zero he
    cases Option.some.inj hi
    exact ⟨body 1,rfl,rfl,formed_body,fun ρ => ⟨valid_body ρ,
      equiv_symm (validMarks_beta (x := c 3) (a := c 2) (b := c 7) (k := 1) (valid_body ρ).1 unit_mem)⟩⟩

private theorem erase_app {m : Marked} {f a : Term} (h : m.erase = .app f a) :
    ∃ n g x, m = .app n g x ∧ g.erase = f ∧ x.erase = a := by
  cases m <;> cases h
  exact ⟨_,_,_,rfl,rfl,rfl⟩

private theorem erase_lam {m : Marked} {r de ce a b} (h : m.erase = .lam r de ce a b) :
    ∃ n D t, m = .lam n r de ce D t ∧ D.erase = a ∧ t.erase = b := by
  cases m <;> cases h
  exact ⟨_,_,_,rfl,rfl,rfl⟩

private theorem erase_const {m : Marked} {i} (h : m.erase = .constSimple i) : m = c i := by
  cases m <;> cases h
  rfl

/-- All certificates for this actual extension give the Boolean value to
which the raw delta and beta derivation converts it. -/
theorem certified_extension_computes :
    (∃ M, TaggedEnvModel env M ∧
      DefEqLe 2 env [] (.constSimple 23) (.constSimple 7) (.constSimple 5) .cleanS1 ∧
      M.const 23 [] [] ≈v M.const 7 [] []) ∧
    ∀ value, RealizedBody VerifiedEnv.standard Standard.standardAtoms d (body 1).erase value →
      value [] [] ≈v singleton empty := by
  constructor
  · exact ⟨_,envModel_extend_def standard_tagged_model (by rfl) (by rfl) true_body,converts,equiv_refl _⟩
  · intro value hv
    obtain ⟨m,hm,_,_,sem⟩ := hv.body [] [] (body 1).erase rfl rfl rfl (monoInstance (T := d.ty) rfl rfl) rfl
    obtain ⟨k,g,x,rfl,hg,hx⟩ := erase_app hm
    obtain ⟨n,D,t,rfl,hD,ht⟩ := erase_lam hg
    cases erase_const hD
    cases erase_const ht
    cases erase_const hx
    obtain ⟨valid,he⟩ := sem (fun _ => empty)
    exact equiv_trans he (validMarks_beta (x := c 3) (a := c 2) (b := c 7) (k := k) valid.1 unit_mem)

end BooleanExtension

namespace EmptyExtension

private abbrev dom (n : Nat) := Plane1Closure.propArrow n
private abbrev ty : Marked := .pi 0 .any .cleanS1 .cleanS1 (dom 0) (.const 0 [] [])
private abbrev body : Marked := .lam 0 .any .cleanS1 .cleanS1 (dom 0) (.var 0)
private abbrev d : Decl := ⟨23,0,0,.cleanS1,ty.erase,.def_ body.erase false⟩
private abbrev env := VerifiedEnv.standard.addDecl d
private abbrev e := Term.app (.constSimple 23) (.lamClean .prop (.var 0))

private theorem weakBody : BodyInterpretation VerifiedEnv.standard Standard.standardAtoms d body.erase
    (fun _ _ => empty) where
  levelCongr _ _ _ _ _ := equiv_refl _
  type ls es T hl he hi _ := by
    cases List.eq_nil_of_length_eq_zero hl
    cases List.eq_nil_of_length_eq_zero he
    cases Option.some.inj hi
    refine ⟨ty,rfl,rfl,fun ρ => inTy_propTy.mpr ⟨equiv_refl _,fun x hx => ?_⟩⟩
    exact (erased_prop_arrow_empty x hx).elim
  body ls es b hl he hi _ _ := by
    cases List.eq_nil_of_length_eq_zero hl
    cases List.eq_nil_of_length_eq_zero he
    cases Option.some.inj hi
    exact ⟨body,rfl,rfl,fun _ => equiv_refl _⟩

/-- The membership-only contract admits a single declaration after the
standard environment that the actual checker can apply to inhabit Empty. -/
theorem interpretation_accepts_empty :
    ∃ env M e, TaggedEnvInterpretation env M ∧
      checkClosedTermBounded 2 8 env e (.constSimple 0) .cleanS1 = true ∧
      HasTypeLe 2 env [] e (.constSimple 0) .cleanS1 := by
  exact ⟨env,_,e,extend_interpretation standard_tagged_interpretation (by rfl) (.inl ⟨false,rfl⟩) weakBody,
    rfl,((BoundedChecker.infer 2 8 env [] e).get (by rfl)).typed⟩

private theorem erase_pi {m : Marked} {r de le a b} (h : m.erase = .pi r de le a b) :
    ∃ n D t, m = .pi n r de le D t ∧ D.erase = a ∧ t.erase = b := by
  cases m <;> cases h
  exact ⟨_,_,_,rfl,rfl,rfl⟩

private theorem erase_prop {m : Marked} (h : m.erase = Term.prop) : m = .sort .zero := by
  cases m <;> cases h
  rfl

/-- Every witness of the declared type fails the recursive mark conditions
or has an empty carrier, including witnesses with positive outer marks. -/
theorem no_certified_body (value) : ¬ RealizedBody VerifiedEnv.standard Standard.standardAtoms d body.erase value := by
  intro h
  obtain ⟨m,hm,_,_,hsem⟩ := h.type [] [] ty.erase rfl rfl rfl (monoInstance (T := d.ty) rfl rfl)
  obtain ⟨k,D,c,rfl,hD,hc⟩ := erase_pi hm
  obtain ⟨n,a,b,rfl,ha,hb⟩ := erase_pi hD
  cases erase_prop ha
  cases erase_prop hb
  have c0 : c = .const 0 [] [] := by cases c <;> cases hc; rfl
  cases c0
  obtain ⟨valid,hv⟩ := hsem (fun _ => empty)
  cases n with
  | zero =>
    have p : IsPropTy tSort0 := (valid.1.2 (propTy False) (inTy_tSort0.mpr ⟨False,equiv_refl _⟩)).2
    exact propTy_disjoint_dataTy tSort0 ⟨p,_,equiv_refl _⟩
  | succ n =>
    have hId : InTy (tLam (n+1) tSort0 id) (tPi (n+1) tSort0 (fun _ => tSort0)) :=
      tPi_lam _ (fun _ _ _ _ _ => equiv_refl _) (fun _ _ _ _ e => e) (fun _ h => h) (fun e => nomatch e)
    exact InTy_propTy_false _ (tPi_app k (C := fun _ => propTy False) (fun _ _ _ _ _ => equiv_refl _) hv hId)

end EmptyExtension


end DaoliUCIC.TaggedSoundness
