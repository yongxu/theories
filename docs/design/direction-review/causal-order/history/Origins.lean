import LocalOrder

set_option autoImplicit false

namespace Intrinsic.Inquiry

universe u v w

variable {H : Type u} {C : Type v} {I : Type w}
variable (F : Inquiry H C I) (J : I → Prop)

/-- Every nontrivial derivation from `x` (`¬ p x`) exits `x` through a single
`J`-permitted local answer on an `F`-generated subgoal `q` excluding `x`;
no finiteness, `ReachLaw`, or `F.Generated p` is needed. -/
theorem derives_without_self {p : H → Prop} {x : H} (hxp : ¬ p x) :
    F.Derives J p x ↔
      ∃ i q, J i ∧ F.Generated q ∧ F.pre i q x ∧ ¬ q x ∧ ∀ y, q y → F.Derives J p y := by
  constructor
  · intro hd
    induction hd with
    | done hx => exact False.elim (hxp hx)
    | use hi hq hpre hsub ih =>
      rename_i i q x
      cases Classical.em (q x) with
      | inl hqx => exact ih x hqx hxp
      | inr hnqx => exact ⟨i, q, hi, hq, hpre, hnqx, hsub⟩
  · rintro ⟨i, q, hi, hq, hpre, _, hsub⟩
    exact Derives.use hi hq hpre hsub

/-- Under `ReachLaw` on the closure (without global discreteness or per-operation
additivity), every irreducible covering step `(x, y)` is witnessed by a `J`-permitted
local answer `F.pre i q x` excluding `x`, hitting `y`, bounded above by `y`, and
meeting the future of `x` only in `y`'s `F.Same`-class. -/
theorem step_local_witness {o : H}
    (h : ReachLaw ((F.withClosure J).state o) ((F.withClosure J).reduced.pre none))
    (x y : H)
    (hs : h.order.Atom ((F.withClosure J).state x) ((F.withClosure J).state y)) :
    ∃ i q, J i ∧ F.Generated q ∧ F.pre i q x ∧ ¬ q x ∧ q y ∧
      (∀ z, q z → h.order.le ((F.withClosure J).state z) ((F.withClosure J).state y)) ∧
      (∀ z, q z → h.order.le ((F.withClosure J).state x) ((F.withClosure J).state z) → F.Same y z) := by
  let U := F.withClosure J
  rcases hs with ⟨hxy, hne, hmid⟩
  have hnsame : ¬ F.Same y x := fun hyx =>
    hne (U.state_eq.mpr ((F.same_withClosure J x y).mpr (F.same_equiv.symm hyx)))
  have hder : F.Derives J (F.Same y) x := (F.derived_edge_iff J x y).mp hxy
  rcases (F.derives_without_self J hnsame).mp hder with ⟨i, q, hi, hq, hpre, hnqx, hsub⟩
  have hzy : ∀ z, q z → h.order.le (U.state z) (U.state y) :=
    fun z hqz => (F.derived_edge_iff J z y).mpr (hsub z hqz)
  have huniq : ∀ z, q z → h.order.le (U.state x) (U.state z) → F.Same y z := by
    intro z hqz hxz
    cases hmid (U.state z) hxz (hzy z hqz) with
    | inl hzx =>
      have hsame_zx : F.Same z x := (F.same_withClosure J z x).mp (U.state_eq.mp hzx)
      exact False.elim (hnqx ((hsame_zx q hq).mp hqz))
    | inr hzy_eq =>
      exact F.same_equiv.symm ((F.same_withClosure J z y).mp (U.state_eq.mp hzy_eq))
  have hder_q : U.pre none q x := Derives.use hi hq hpre (fun _ hz => Derives.done hz)
  have hqU : U.Generated q := (F.generated_withClosure J q).mpr hq
  rcases ((U.fits_maximalRelation none h.additive) q hqU x).mp hder_q with ⟨z, hmax, hqz⟩
  have hxz : h.order.le (U.state x) (U.state z) := (U.order_le_iff_pre_same h x z).mpr hmax
  have hqy : q y := ((huniq z hqz hxz) q hq).mpr hqz
  exact ⟨i, q, hi, hq, hpre, hnqx, hqy, hzy, huniq⟩

/-- Effective-state transition system whose steps are single-point semantic sensitivities
of `J`-permitted local operations (predicate-transformer sensitivity, not observed
physical direct causation). -/
def links (o : H) : System F.State :=
  ⟨F.state o, fun s t => ∃ i, J i ∧ F.reduced.Sensitive i s t⟩

private theorem links_step_iff (o : H)
    (hadd : ∀ i, J i → Additive (F.reduced.pre i)) (x y : H) :
    (F.links J o).step (F.state x) (F.state y) ↔ ∃ i, J i ∧ F.pre i (F.Same y) x := by
  constructor
  · rintro ⟨i, hi, hsens⟩
    exact ⟨i, hi, (F.edge_state_iff i x y).mp
      ((F.reduced.sensitive_iff_edge i (hadd i hi) (F.state x) (F.state y)).mp hsens)⟩
  · rintro ⟨i, hi, hpre⟩
    exact ⟨i, hi, (F.reduced.sensitive_iff_edge i (hadd i hi) (F.state x) (F.state y)).mpr
      ((F.edge_state_iff i x y).mpr hpre)⟩

/-- Under `ReachLaw` on the closure and complete additivity of each `J`-permitted
operation, every covering step `(x, y)` is backed by some `J`-permitted operation
semantically sensitive at `(F.state x, F.state y)` (not an observed physical direct
causal link). -/
theorem step_sensitive {o : H}
    (h : ReachLaw ((F.withClosure J).state o) ((F.withClosure J).reduced.pre none))
    (hadd : ∀ i, J i → Additive (F.reduced.pre i))
    (x y : H)
    (hs : h.order.Atom ((F.withClosure J).state x) ((F.withClosure J).state y)) :
    ∃ i, J i ∧ F.reduced.Sensitive i (F.state x) (F.state y) := by
  rcases F.step_local_witness J h x y hs with ⟨i, q, hi, hq, hpre, _, _, _, huniq⟩
  rcases ((F.fits_maximalRelation i (hadd i hi)) q hq x).mp hpre with ⟨z, hxz_pre, hqz⟩
  have hxz_der : F.Derives J (F.Same z) x :=
    Derives.use hi (F.generated_class z) hxz_pre (fun _ hw => Derives.done hw)
  have hyz : F.Same y z := huniq z hqz ((F.derived_edge_iff J x z).mpr hxz_der)
  have hstep : (F.links J o).step (F.state x) (F.state z) :=
    (F.links_step_iff J o hadd x z).mpr ⟨i, hi, hxz_pre⟩
  exact (F.state_eq.mpr (F.same_equiv.symm hyz)) ▸ hstep

/-- Complete additivity of every `J`-permitted local operation implies `F.SingleTarget J`,
factoring local rule applications through single `F.Same`-classes. -/
theorem singleTarget_of_additive
    (hadd : ∀ i, J i → Additive (F.reduced.pre i)) :
    F.SingleTarget J := by
  intro i hi p hp x hpre
  rcases ((F.fits_maximalRelation i (hadd i hi)) p hp x).mp hpre with ⟨y, hxy, hpy⟩
  exact ⟨y, hpy, Derives.use hi (F.generated_class y) hxy (fun _ hz => Derives.done hz)⟩

/-- From local additivity to global finite paths, without `ReachLaw`, discreteness,
acyclicity, or finite branching: whenever every `J`-permitted operation is completely
additive on `F.State`, `F.Derives J` on any `F`-generated target `p` is equivalent to
finite-path reachability in `F.links J o`. -/
theorem derives_iff_reach (o : H)
    (hadd : ∀ i, J i → Additive (F.reduced.pre i))
    {p : H → Prop} (hp : F.Generated p) (x : H) :
    F.Derives J p x ↔ ∃ y, (F.links J o).Reach (F.state x) (F.state y) ∧ p y := by
  constructor
  · intro hd
    induction hd with
    | done hx =>
      exact ⟨_, System.Reach.refl _, hx⟩
    | @use i q a hi hq hpre _ ih =>
      rcases ((F.fits_maximalRelation i (hadd i hi)) q hq a).mp hpre with ⟨b, hab, hqb⟩
      rcases ih b hqb with ⟨c, hbc, hpc⟩
      have hstep : (F.links J o).step (F.state a) (F.state b) :=
        (F.links_step_iff J o hadd a b).mpr ⟨i, hi, hab⟩
      exact ⟨c, (System.Reach.ofStep hstep).trans hbc, hpc⟩
  · rintro ⟨y, hreach, hpy⟩
    refine (F.derives_iff_cuts J hp x).mpr fun K hK hpK => ?_
    have hback : ∀ {s t}, (F.links J o).Reach s t →
        ∀ u v, F.state u = s → F.state v = t → K v → K u := by
      intro s t hr
      induction hr with
      | refl =>
        intro u v hu hv hKv
        exact (F.state_eq.mp (hu.trans hv.symm) K hK.1).mpr hKv
      | @tail m _ _ hstep ih =>
        intro u v hu hv hKv
        rcases F.state_onto m with ⟨w, hw⟩
        rw [← hw, ← hv] at hstep
        rcases (F.links_step_iff J o hadd w v).mp hstep with ⟨i, hi, hpre⟩
        have hKw : K w :=
          hK.2 i hi (F.Same v) (F.generated_class v)
            (fun z hvz => (hvz K hK.1).mp hKv) w hpre
        exact ih u w hu hw hKw
    exact hback hreach x y rfl rfl (hpK y hpy)

end Intrinsic.Inquiry
