import Derivation
import FromQuestions

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v w

variable {H : Type u} {C : Type v} {I : Type w}

/-!
Deriving global reachability, a rooted DAG / partial order, and forced one-step transitions from
local operations `J : I → Prop` of an arbitrary inquiry `F : Inquiry H C I` and origin `o : H`,
without presupposing global reachability, acyclicity, monotonicity, discreteness, or finiteness.
-/

section Derived

/-- Arbitrary unions of `F`-generated `J`-cuts remain `J`-cuts. -/
def UnionClosed (F : Inquiry H C I) (J : I → Prop) : Prop :=
  ∀ B : (H → Prop) → Prop, (∀ K, B K → F.Cut J K) → F.Cut J (fun x => ∃ K, B K ∧ K x)

variable (F : Inquiry H C I) (J : I → Prop)

/-- On `(F.withClosure J).State`, singleton edges of derived reachability coincide with
`F.Derives J (F.Same y) x`, without additivity (`F.SingleTarget J`) or choosing representatives. -/
theorem derived_edge_iff (x y : H) :
    Edge ((F.withClosure J).reduced.pre none)
      ((F.withClosure J).state x) ((F.withClosure J).state y) ↔
      F.Derives J (F.Same y) x := by
  have hsame : (F.withClosure J).Same y = F.Same y :=
    funext fun z => propext (F.same_withClosure J y z)
  rw [(F.withClosure J).edge_state_iff none x y]
  change F.Derives J ((F.withClosure J).Same y) x ↔ F.Derives J (F.Same y) x
  rw [hsame]

/-- Equivalent `J`-cut implication form of `derived_edge_iff`, unconditional in `F` and `J`. -/
theorem derived_edge_iff_cuts (x y : H) :
    Edge ((F.withClosure J).reduced.pre none)
      ((F.withClosure J).state x) ((F.withClosure J).state y) ↔
      ∀ K, F.Cut J K → K y → K x :=
  (F.derived_edge_iff J x y).trans (F.derives_class_iff J x y)

/-- Unconditional reflexivity of `Edge ((F.withClosure J).reduced.pre none)` on effective states. -/
theorem derived_edge_refl (s : (F.withClosure J).State) :
    Edge ((F.withClosure J).reduced.pre none) s s := by
  rcases (F.withClosure J).state_onto s with ⟨x, rfl⟩
  exact (F.derived_edge_iff J x x).mpr (Derives.done (F.same_equiv.refl x))

/-- Unconditional transitivity of `Edge ((F.withClosure J).reduced.pre none)` on effective states. -/
theorem derived_edge_trans {s t u : (F.withClosure J).State}
    (hst : Edge ((F.withClosure J).reduced.pre none) s t)
    (htu : Edge ((F.withClosure J).reduced.pre none) t u) :
    Edge ((F.withClosure J).reduced.pre none) s u := by
  rcases (F.withClosure J).state_onto s with ⟨x, rfl⟩
  rcases (F.withClosure J).state_onto t with ⟨y, rfl⟩
  rcases (F.withClosure J).state_onto u with ⟨z, rfl⟩
  exact (F.derived_edge_iff_cuts J x z).mpr fun K hK hKz =>
    (F.derived_edge_iff_cuts J x y).mp hst K hK
      ((F.derived_edge_iff_cuts J y z).mp htu K hK hKz)

private theorem cut_derives {p : H → Prop} (hp : F.Generated p) :
    F.Cut J (F.Derives J p) :=
  ⟨F.generated_derives J hp, fun _ hi _ hq hsub _ hx => Derives.use hi hq hx hsub⟩

private theorem derives_cut_iff {K : H → Prop} (hK : F.Cut J K) (x : H) :
    F.Derives J K x ↔ K x :=
  ⟨fun h => (F.derives_iff_cuts J hK.1 x).mp h K hK (fun _ hy => hy), Derives.done⟩

/-- Unconditionally, arbitrary intersections of `F`-generated `J`-cuts are `J`-cuts. -/
theorem cut_inter (B : (H → Prop) → Prop) (hB : ∀ K, B K → F.Cut J K) :
    F.Cut J (fun x => ∀ K, B K → K x) :=
  ⟨Generated.all B fun K hBK => (hB K hBK).1,
   fun i hi q hq hsub x hx K hBK =>
     (hB K hBK).2 i hi q hq (fun y hqy => hsub y hqy K hBK) x hx⟩

/-- Under `F.SingleTarget J`, a predicate `K : H → Prop` is a `J`-cut iff it is downward-closed
along derived reachability `F.Derives J (F.Same y) x`. -/
theorem cut_iff_lower (hs : F.SingleTarget J) (K : H → Prop) :
    F.Cut J K ↔ ∀ x y, F.Derives J (F.Same y) x → K y → K x := by
  constructor
  · intro hK x y hder hKy
    exact (F.derives_class_iff J x y).mp hder K hK hKy
  · intro hlow
    refine ⟨(F.generated_iff K).mpr fun x y hxy => ?_, fun i hi q hq hsub x hx => ?_⟩
    · exact ⟨hlow y x (Derives.done hxy), hlow x y (Derives.done (F.same_equiv.symm hxy))⟩
    · rcases hs i hi q hq x hx with ⟨y, hqy, hder⟩
      exact hlow x y hder (hsub y hqy)

/-- Static cut-closure form of `SingleTarget`: `F.SingleTarget J` holds iff arbitrary unions of
`F`-generated `J`-cuts are `J`-cuts (`F.UnionClosed J`). -/
theorem singleTarget_iff_unionClosed : F.SingleTarget J ↔ F.UnionClosed J := by
  constructor
  · intro hs B hB
    refine (F.cut_iff_lower J hs _).mpr ?_
    rintro x y hder ⟨K, hBK, hKy⟩
    exact ⟨K, hBK, (F.derives_class_iff J x y).mp hder K (hB K hBK) hKy⟩
  · intro huc i hi q hq x hx
    let B : (H → Prop) → Prop := fun K => ∃ y, q y ∧ K = F.Derives J (F.Same y)
    have hB : ∀ K, B K → F.Cut J K := by
      rintro K ⟨y, _, rfl⟩
      exact F.cut_derives J (F.generated_class y)
    have hmem : ∃ K, B K ∧ K x :=
      (huc B hB).2 i hi q hq
        (fun y hqy => ⟨F.Derives J (F.Same y), ⟨y, hqy, rfl⟩, Derives.done (F.same_equiv.refl y)⟩)
        x hx
    rcases hmem with ⟨_, ⟨y, hqy, rfl⟩, hder⟩
    exact ⟨y, hqy, hder⟩

/-- Directed-graph representability boundary (allowing cycles, without requiring rootedness or a
partial order): for any `o : H`, `F.SingleTarget J` holds iff some transition system
`D : System (F.withClosure J).State` realizes `(F.withClosure J).pre none` on all generated
predicates. -/
theorem singleTarget_iff_graph (o : H) :
    F.SingleTarget J ↔
      ∃ D : System (F.withClosure J).State, (F.withClosure J).Realizes o none D := by
  let U := F.withClosure J
  constructor
  · intro hs
    let D : System U.State := ⟨U.state o, Edge (U.reduced.pre none)⟩
    have hreach : ∀ s t, D.Reach s t ↔ Edge (U.reduced.pre none) s t := by
      intro s t
      constructor
      · intro h
        induction h with
        | refl => exact F.derived_edge_refl J _
        | tail _ hstep ih => exact F.derived_edge_trans J ih hstep
      · exact fun h => System.Reach.ofStep (D := D) h
    refine ⟨D, rfl, fun p hp x => ?_⟩
    have hpF : F.Generated p := (F.generated_withClosure J p).mp hp
    refine (F.derives_iff_single J hs hpF x).trans ?_
    constructor
    · rintro ⟨y, hpy, hder⟩
      exact ⟨y, (hreach _ _).mpr ((F.derived_edge_iff J x y).mpr hder), hpy⟩
    · rintro ⟨y, hxy, hpy⟩
      exact ⟨y, hpy, (F.derived_edge_iff J x y).mp ((hreach _ _).mp hxy)⟩
  · rintro ⟨D, _, hreal⟩ i hi p hp x hx
    have hder : F.Derives J p x := Derives.use hi hp hx (fun _ hy => Derives.done hy)
    have hpU : U.Generated p := (F.generated_withClosure J p).mpr hp
    rcases (hreal p hpU x).mp hder with ⟨y, hxy, hpy⟩
    have hsameU : U.Generated (F.Same y) :=
      (F.generated_withClosure J (F.Same y)).mpr (F.generated_class y)
    exact ⟨y, hpy, (hreal (F.Same y) hsameU x).mpr ⟨y, hxy, F.same_equiv.refl y⟩⟩

/-- Boundary for recovering `ReachLaw` from local responses `J` and origin `o : H` without
presupposing global reachability. -/
theorem reachLaw_derived_iff (o : H) :
    ReachLaw ((F.withClosure J).state o) ((F.withClosure J).reduced.pre none) ↔
      F.SingleTarget J ∧
      (∀ K, F.Cut J K → (∃ x, K x) → K o) ∧
      (∀ x y, (∀ K, F.Cut J K → (K x ↔ K y)) → F.Same x y) := by
  let U := F.withClosure J
  constructor
  · intro h
    rcases (U.reachLaw_iff o none).mp h with ⟨hadd, _, _, hroot, hsep⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (F.singleTarget_iff J).mpr fun B hB x =>
        hadd B (fun p hpB => (F.generated_withClosure J p).mpr (hB p hpB)) x
    · intro K hK hex
      exact (F.derives_cut_iff J hK o).mp
        (hroot K ((F.generated_withClosure J K).mpr hK.1) hex)
    · intro x y hcut
      refine (F.same_withClosure J x y).mp (hsep x y fun p hp => ?_)
      exact hcut (F.Derives J p) (F.cut_derives J ((F.generated_withClosure J p).mp hp))
  · rintro ⟨hs, hcutRoot, hcutSep⟩
    refine (U.reachLaw_iff o none).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro B hB x
      exact (F.singleTarget_iff J).mp hs B
        (fun p hpB => (F.generated_withClosure J p).mp (hB p hpB)) x
    · exact fun _ _ _ hx => Derives.done hx
    · exact fun _ _ _ hx => F.derives_bind J hx (fun _ hy => hy)
    · intro p hp ⟨x, hpx⟩
      exact (F.derives_iff_cuts J ((F.generated_withClosure J p).mp hp) o).mpr
        fun K hK hsub => hcutRoot K hK ⟨x, hsub x hpx⟩
    · intro x y heq
      refine (F.same_withClosure J x y).mpr (hcutSep x y fun K hK => ?_)
      have hKU : U.Generated K := (F.generated_withClosure J K).mpr hK.1
      exact (F.derives_cut_iff J hK x).symm.trans ((heq K hKU).trans (F.derives_cut_iff J hK y))

/-- Purely static cut criterion for a rooted acyclic transition system (rooted DAG) on
`(F.withClosure J).State` realizing derived reachability from `o : H`: phrased solely in terms
of `F.Cut J` without mentioning reachability or `F.Derives` on the right-hand side. The
quantification ranges over all `F`-generated `J`-cuts on the raw history space `H` (closure
under atomic questions, negation, `F.pre`, and arbitrary intersections), not merely predicates
obtainable a priori by direct observation. -/
theorem rooted_dag_iff_cuts (o : H) :
    (∃ D : System (F.withClosure J).State, (F.withClosure J).Realizes o none D ∧
      (∀ s, D.Reach D.root s) ∧ (∀ ⦃s t⦄, D.step s t → ¬ D.Reach t s)) ↔
      F.UnionClosed J ∧
      (∀ K, F.Cut J K → (∃ x, K x) → K o) ∧
      (∀ x y, (∀ K, F.Cut J K → (K x ↔ K y)) → F.Same x y) := by
  rw [(F.withClosure J).realizes_dag_iff o none, F.reachLaw_derived_iff J o,
    F.singleTarget_iff_unionClosed J]

/-- Under `h : ReachLaw ((F.withClosure J).state o) ((F.withClosure J).reduced.pre none)`,
the recovered extension partial order `h.order.le` coincides with `J`-cut implication. -/
theorem order_iff_cuts {o : H}
    (h : ReachLaw ((F.withClosure J).state o) ((F.withClosure J).reduced.pre none))
    (x y : H) :
    h.order.le ((F.withClosure J).state x) ((F.withClosure J).state y) ↔
      ∀ K, F.Cut J K → K y → K x :=
  F.derived_edge_iff_cuts J x y

end Derived

section ForcedSteps

/-- An effective one-step edge `(s, t)` on `F.State` is forced by `(F, o, i)` when every
transition system `D : System F.State` realizing `(o, i)` contains `D.step s t`. -/
def Forced (F : Inquiry H C I) (o : H) (i : I) (s t : F.State) : Prop :=
  ∀ D : System F.State, F.Realizes o i D → D.step s t

/-- Unconditionally (for arbitrary `F`, `o`, and `i`), `⟨F.state o, F.Forced o i⟩` realizes
`(o, i)` iff there exists a realizing system whose step relation is contained in every
realization. -/
theorem forced_realizes_iff_exists_least (F : Inquiry H C I) (o : H) (i : I) :
    F.Realizes o i ⟨F.state o, F.Forced o i⟩ ↔
      ∃ D : System F.State, F.Realizes o i D ∧
        ∀ D' : System F.State, F.Realizes o i D' → ∀ s t, D.step s t → D'.step s t := by
  constructor
  · intro hreal
    exact ⟨⟨F.state o, F.Forced o i⟩, hreal, fun D' hD' _ _ hst => hst D' hD'⟩
  · rintro ⟨⟨r₀, r⟩, hD, hleast⟩
    have hroot : r₀ = F.state o := hD.1
    subst hroot
    have hstep : r = F.Forced o i := by
      funext s t
      exact propext
        ⟨fun hst D' hD' => hleast D' hD' s t hst, fun hst => hst ⟨F.state o, r⟩ hD⟩
    exact hstep ▸ hD

/-- Under `h : ReachLaw (F.state o) (F.reduced.pre i)` (in particular for `F.withClosure J` at
`none`), `⟨F.state o, F.Forced o i⟩` realizes `(o, i)` iff `h.order.Discrete`. -/
theorem forced_realizes_iff (F : Inquiry H C I) {o : H} {i : I}
    (h : ReachLaw (F.state o) (F.reduced.pre i)) :
    F.Realizes o i ⟨F.state o, F.Forced o i⟩ ↔ h.order.Discrete := by
  have hstep : F.Forced o i = h.order.Atom := by
    funext s t
    exact propext (F.step_iff_all_realizations h s t).symm
  rw [hstep, F.realizes_iff_may_reach]
  exact ⟨fun hr => (h.may_reach_eq_iff_generates h.order.Atom).mp hr.2,
         fun hd => ⟨rfl, (h.may_reach_eq_iff_generates h.order.Atom).mpr hd⟩⟩

end ForcedSteps

end Intrinsic.Inquiry
