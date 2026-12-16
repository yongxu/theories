import LocalOrder

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v w

variable {H : Type u} {C : Type v} {I : Type w}

/-!
# Reachability across all compatible graphs

Compatibility requires witnesses for the local affirmations on generated targets.
It permits extra reachability, including cycles. Such graphs exist exactly when
the selected operations reject the empty target. In this nonempty family,
derivability of a generated target means every graph reaches some member.
One exact graph suffices precisely when a common target member can always be
chosen across the family.

Exactness makes reachability least among compatible graphs. It does not
minimize the step relation. In the rooted partial order case the covering
steps are forced, and they generate the order precisely when every comparable
pair is connected by a finite chain of covers.
-/

/-- A transition system `G` on `(F.withClosure J).State` is compatible with the local
`J`-affirmations of `F` from origin `o : H` when `G.root = (F.withClosure J).state o` and
every `J`-permitted local affirmation `F.pre i q x` on an `F`-generated predicate `q` is
witnessed by finite `G`-reachability from `(F.withClosure J).state x` to some `y` with
`q y`. Extra reachability edges, cycles, and unreachable states are permitted, and
`F.Derives` does not appear in the definition. -/
def Compatible (F : Inquiry H C I) (J : I → Prop) (o : H)
    (G : System (F.withClosure J).State) : Prop :=
  G.root = (F.withClosure J).state o ∧
    ∀ i, J i → ∀ q, F.Generated q → ∀ x, F.pre i q x →
      ∃ y, G.Reach ((F.withClosure J).state x) ((F.withClosure J).state y) ∧ q y

/-- Local `J`-operations of `F` never affirm the empty predicate `fun _ => False`. -/
def EmptyRejected (F : Inquiry H C I) (J : I → Prop) : Prop :=
  ∀ i, J i → ∀ x, ¬ F.pre i (fun _ => False) x

variable (F : Inquiry H C I) (J : I → Prop)

private theorem generated_false : F.Generated (fun _ => False) :=
  (F.generated_iff (fun _ => False)).mpr (fun _ _ _ => Iff.rfl)

private theorem state_withClosure_eq_iff {x y : H} :
    (F.withClosure J).state x = (F.withClosure J).state y ↔ F.Same x y :=
  (F.withClosure J).state_eq.trans (F.same_withClosure J x y)

private theorem exists_of_pre {F : Inquiry H C I} {J : I → Prop}
    (hempty : F.EmptyRejected J) {i : I} (hi : J i) {q : H → Prop} {x : H}
    (hx : F.pre i q x) : ∃ y, q y :=
  Classical.byContradiction fun hno =>
    have hq : q = fun _ => False :=
      funext fun y => propext ⟨fun hqy => hno ⟨y, hqy⟩, False.elim⟩
    hempty i hi x (hq ▸ hx)

private theorem cut_descend {K : H → Prop} (hK : F.Generated K) (x : H) :
    (∃ z, (F.withClosure J).state z = (F.withClosure J).state x ∧ K z) ↔ K x :=
  ⟨fun ⟨_, hzx, hKz⟩ => (((F.state_withClosure_eq_iff J).mp hzx) K hK).mp hKz,
   fun hKx => ⟨x, rfl, hKx⟩⟩

/-- Separating transition system associated with a predicate `K : H → Prop` on
`(F.withClosure J).State`: a step `s → t` is allowed whenever the descended predicate at
`t` implies the descended predicate at `s`. -/
private def cutSystem (o : H) (K : H → Prop) : System (F.withClosure J).State where
  root := (F.withClosure J).state o
  step s t := (∃ y, (F.withClosure J).state y = t ∧ K y) →
    (∃ x, (F.withClosure J).state x = s ∧ K x)

private theorem cutSystem_reach_iff (o : H) {K : H → Prop} (hK : F.Generated K) (x y : H) :
    (F.cutSystem J o K).Reach ((F.withClosure J).state x) ((F.withClosure J).state y) ↔
      (K y → K x) := by
  have hstep : ∀ s t, (F.cutSystem J o K).Reach s t ↔ (F.cutSystem J o K).step s t := by
    intro s t
    constructor
    · intro h
      induction h with
      | refl => exact id
      | tail _ hst ih => exact fun ht => ih (hst ht)
    · exact fun h => System.Reach.ofStep (D := F.cutSystem J o K) h
  rw [hstep]
  exact ⟨fun h hKy => (F.cut_descend J hK x).mp (h ((F.cut_descend J hK y).mpr hKy)),
         fun h hky => (F.cut_descend J hK x).mpr (h ((F.cut_descend J hK y).mp hky))⟩

private theorem compatible_cutSystem (o : H) (hempty : F.EmptyRejected J) {K : H → Prop}
    (hK : F.Cut J K) : F.Compatible J o (F.cutSystem J o K) := by
  refine ⟨rfl, fun i hi q hq x hpre => ?_⟩
  by_cases hsub : ∀ y, q y → K y
  · rcases exists_of_pre hempty hi hpre with ⟨y, hqy⟩
    have hKx : K x := hK.2 i hi q hq hsub x hpre
    exact ⟨y, (F.cutSystem_reach_iff J o hK.1 x y).mpr (fun _ => hKx), hqy⟩
  · have hnot : ∃ y, q y ∧ ¬ K y :=
      Classical.byContradiction fun hno =>
        hsub fun y hqy => Classical.byContradiction fun hnKy => hno ⟨y, hqy, hnKy⟩
    rcases hnot with ⟨y, hqy, hnKy⟩
    exact ⟨y, (F.cutSystem_reach_iff J o hK.1 x y).mpr (fun hKy => False.elim (hnKy hKy)), hqy⟩

/-- Any compatible transition system forces local `J`-operations to reject the empty target. -/
theorem emptyRejected_of_compatible (o : H) {G : System (F.withClosure J).State}
    (hG : F.Compatible J o G) : F.EmptyRejected J :=
  fun i hi x hx =>
    let ⟨_, _, hfalse⟩ := hG.2 i hi (fun _ => False) F.generated_false x hx
    hfalse

/-- A compatible transition system on `(F.withClosure J).State` exists from origin `o : H`
if and only if `F.EmptyRejected J` holds. -/
theorem exists_compatible_iff (o : H) :
    (∃ G : System (F.withClosure J).State, F.Compatible J o G) ↔ F.EmptyRejected J := by
  constructor
  · rintro ⟨G, hG⟩
    exact F.emptyRejected_of_compatible J o hG
  · intro hempty
    let G : System (F.withClosure J).State := ⟨(F.withClosure J).state o, fun _ _ => True⟩
    exact ⟨G, rfl, fun _ hi _ _ _ hx =>
      let ⟨y, hqy⟩ := exists_of_pre hempty hi hx
      ⟨y, System.Reach.ofStep (D := G) trivial, hqy⟩⟩

/-- Unconditional soundness of derivation in every compatible graph: for an arbitrary
predicate `p : H → Prop` (without assuming `F.Generated p` or `F.EmptyRejected J`),
`F.Derives J p x` implies that every compatible system `G` reaches some `y` with `p y`
from `(F.withClosure J).state x`. -/
theorem reach_of_derives (o : H) {p : H → Prop} {x : H} (hder : F.Derives J p x)
    {G : System (F.withClosure J).State} (hG : F.Compatible J o G) :
    ∃ y, G.Reach ((F.withClosure J).state x) ((F.withClosure J).state y) ∧ p y := by
  induction hder with
  | done hx => exact ⟨_, System.Reach.refl _, hx⟩
  | use hi hq hpre _ ih =>
    rcases hG.2 _ hi _ hq _ hpre with ⟨y, hxy, hqy⟩
    rcases ih y hqy with ⟨z, hyz, hpz⟩
    exact ⟨z, hxy.trans hyz, hpz⟩

/-- Exact recovery of `F.Derives J` from all compatible transition systems: under
`F.EmptyRejected J`, for every `F`-generated predicate `p : H → Prop` and history `x : H`,
`F.Derives J p x` holds iff every compatible system `G` reaches some `y` with `p y` from
`(F.withClosure J).state x`. The rejection hypothesis ensures a nonempty family. Without it
the right side is vacuously true at every source for every target. -/
theorem derives_iff_all_compatible (o : H) (hempty : F.EmptyRejected J)
    {p : H → Prop} (hp : F.Generated p) (x : H) :
    F.Derives J p x ↔
      ∀ G : System (F.withClosure J).State, F.Compatible J o G →
        ∃ y, G.Reach ((F.withClosure J).state x) ((F.withClosure J).state y) ∧ p y := by
  constructor
  · intro hder G hG
    exact F.reach_of_derives J o hder hG
  · intro hall
    refine (F.derives_iff_cuts J hp x).mpr fun K hK hsub => ?_
    rcases hall (F.cutSystem J o K) (F.compatible_cutSystem J o hempty hK) with ⟨y, hxy, hpy⟩
    exact ((F.cutSystem_reach_iff J o hK.1 x y).mp hxy) (hsub y hpy)

/-- Specialization of `derives_iff_all_compatible` to a single equivalence class `F.Same y`:
under `F.EmptyRejected J`, `F.Derives J (F.Same y) x` holds iff `(F.withClosure J).state y`
is reachable from `(F.withClosure J).state x` in every compatible system `G`. -/
theorem derives_class_iff_all_compatible (o : H) (hempty : F.EmptyRejected J) (x y : H) :
    F.Derives J (F.Same y) x ↔
      ∀ G : System (F.withClosure J).State, F.Compatible J o G →
        G.Reach ((F.withClosure J).state x) ((F.withClosure J).state y) := by
  rw [F.derives_iff_all_compatible J o hempty (F.generated_class y) x]
  constructor
  · intro hall G hG
    rcases hall G hG with ⟨z, hxz, hyz⟩
    rwa [← (F.state_withClosure_eq_iff J).mpr hyz] at hxz
  · intro hall G hG
    exact ⟨y, hall G hG, F.same_equiv.refl y⟩

/-- Equivalent `Edge`-form of `derives_class_iff_all_compatible` on `(F.withClosure J).State`. -/
theorem derived_edge_iff_all_compatible (o : H) (hempty : F.EmptyRejected J) (x y : H) :
    Edge ((F.withClosure J).reduced.pre none)
      ((F.withClosure J).state x) ((F.withClosure J).state y) ↔
      ∀ G : System (F.withClosure J).State, F.Compatible J o G →
        G.Reach ((F.withClosure J).state x) ((F.withClosure J).state y) :=
  (F.derived_edge_iff J x y).trans (F.derives_class_iff_all_compatible J o hempty x y)

/-- Quantifier-swap characterization of `F.SingleTarget J` (unconditionally, without assuming
`F.EmptyRejected J`): for any `o : H`, `F.SingleTarget J` holds iff, for every `F`-generated
predicate `p` and history `x`, reaching `p` in every compatible graph `G` (`∀ G ∃ y`) implies
a single target witness `y` satisfying `p` that is reached in every compatible graph `G`
(`∃ y ∀ G`). Both sides force `F.EmptyRejected J` via the empty generated target
`fun _ => False`. (The reverse implication `∃ y ∀ G → ∀ G ∃ y` holds unconditionally.) -/
theorem singleTarget_iff_swap (o : H) :
    F.SingleTarget J ↔
      ∀ p, F.Generated p → ∀ x,
        (∀ G : System (F.withClosure J).State, F.Compatible J o G →
          ∃ y, G.Reach ((F.withClosure J).state x) ((F.withClosure J).state y) ∧ p y) →
        ∃ y, p y ∧
          ∀ G : System (F.withClosure J).State, F.Compatible J o G →
            G.Reach ((F.withClosure J).state x) ((F.withClosure J).state y) := by
  constructor
  · intro hs
    have hempty : F.EmptyRejected J := fun i hi a ha =>
      let ⟨_, hf, _⟩ := hs i hi (fun _ => False) F.generated_false a ha
      hf
    intro p hp x hall
    have hder : F.Derives J p x :=
      (F.derives_iff_all_compatible J o hempty hp x).mpr hall
    rcases (F.derives_iff_single J hs hp x).mp hder with ⟨y, hpy, hclass⟩
    exact ⟨y, hpy, (F.derives_class_iff_all_compatible J o hempty x y).mp hclass⟩
  · intro hswap
    have hempty : F.EmptyRejected J := fun j hj a ha =>
      let ⟨_, hf, _⟩ := hswap (fun _ => False) F.generated_false a
        (fun G hG => hG.2 j hj (fun _ => False) F.generated_false a ha)
      hf
    intro i hi p hp x hpre
    rcases hswap p hp x (fun G hG => hG.2 i hi p hp x hpre) with ⟨y, hpy, hall⟩
    exact ⟨y, hpy, (F.derives_class_iff_all_compatible J o hempty x y).mpr hall⟩

/-- Exact realization by a single transition system `G` on `(F.withClosure J).State` is
equivalent to `G` being compatible with local `J`-affirmations and having the least
*reachability* relation (`G.Reach`) among all compatible systems. No separate
`EmptyRejected` hypothesis is needed because compatibility implies `EmptyRejected`. -/
theorem realizes_iff_least_reach (o : H) (G : System (F.withClosure J).State) :
    (F.withClosure J).Realizes o none G ↔
      F.Compatible J o G ∧
        ∀ G' : System (F.withClosure J).State, F.Compatible J o G' →
          ∀ s t, G.Reach s t → G'.Reach s t := by
  let U := F.withClosure J
  constructor
  · intro hreal
    have hcomp : F.Compatible J o G :=
      ⟨hreal.1, fun i hi q hq x hpre =>
        (hreal.2 q ((F.generated_withClosure J q).mpr hq) x).mp
          (Derives.use hi hq hpre (fun _ hy => Derives.done hy))⟩
    refine ⟨hcomp, fun G' hG' s t hst => ?_⟩
    rcases U.state_onto s with ⟨x, rfl⟩
    rcases U.state_onto t with ⟨y, rfl⟩
    have hder : F.Derives J (F.Same y) x :=
      (hreal.2 (F.Same y) ((F.generated_withClosure J (F.Same y)).mpr (F.generated_class y)) x).mpr
        ⟨y, hst, F.same_equiv.refl y⟩
    rcases F.reach_of_derives J o hder hG' with ⟨z, hxz, hyz⟩
    rwa [← (F.state_withClosure_eq_iff J).mpr hyz] at hxz
  · rintro ⟨hG, hleast⟩
    have hempty : F.EmptyRejected J := F.emptyRejected_of_compatible J o hG
    refine ⟨hG.1, fun p hp x => ?_⟩
    have hpF : F.Generated p := (F.generated_withClosure J p).mp hp
    constructor
    · intro hder
      exact F.reach_of_derives J o hder hG
    · rintro ⟨y, hxy, hpy⟩
      exact (F.derives_iff_all_compatible J o hempty hpF x).mpr
        (fun G' hG' => ⟨y, hleast G' hG' _ _ hxy, hpy⟩)

/-- Combined with `singleTarget_iff_graph`, `F.SingleTarget J` holds iff there exists a
compatible transition system whose reachability relation is least among all compatible
transition systems (unconditionally, without assuming `EmptyRejected`). -/
theorem singleTarget_iff_exists_least_reach (o : H) :
    F.SingleTarget J ↔
      ∃ G : System (F.withClosure J).State, F.Compatible J o G ∧
        ∀ G' : System (F.withClosure J).State, F.Compatible J o G' →
          ∀ s t, G.Reach s t → G'.Reach s t :=
  (F.singleTarget_iff_graph J o).trans
    ⟨fun ⟨G, hG⟩ => ⟨G, (F.realizes_iff_least_reach J o G).mp hG⟩,
     fun ⟨G, hG⟩ => ⟨G, (F.realizes_iff_least_reach J o G).mpr hG⟩⟩

end Intrinsic.Inquiry
