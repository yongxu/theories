import RecoverOrder
import Effects

set_option autoImplicit false

namespace Intrinsic.Extension

universe u v

variable {X : Type u} {H : Type v}

/-!
# Order Fibers Above an Effective Partial Order

Given an effective rooted partial order `L : Extension X`, a raw domain `H`, and a map `f : H → X`
with `f o = L.root` (with no surjectivity, step, tree, finiteness, or event assumptions), we
characterize exactly which raw relations are possible, forced, or uniquely determined among all
rooted partial orders `A : Extension H` lying above `L`. We then apply this boundary to rooted
partial orders on the raw domain fitting an inquiry operation `F.pre i` under
`ReachLaw (F.state o) (F.reduced.pre i)`.
-/

/-- A rooted partial order `A : Extension H` lies above `L : Extension X` along `f : H → X` at
    root `o : H` iff `A.root = o` and class-level reachability in `A` coincides with `L.le` on
    all pairs `(f x, f y)` with `x, y : H`. No surjectivity of `f`, step preservation, tree
    structure, or event structure is assumed. -/
def Above (L : Extension X) (f : H → X) (o : H) (A : Extension H) : Prop :=
  A.root = o ∧ (∀ x y, L.le (f x) (f y) ↔ ∃ z, A.le x z ∧ f z = f y)

/-- Extensionality for `Extension H`: two rooted partial orders coincide iff they share the same
    root and pointwise-equivalent order relations. -/
private theorem extension_ext {A B : Extension H} (hroot : A.root = B.root)
    (hle : ∀ x y, A.le x y ↔ B.le x y) : A = B := by
  cases A with
  | mk rA leA _ _ _ _ =>
    cases B with
    | mk rB leB _ _ _ _ =>
      dsimp only at hroot hle
      subst hroot
      have hfn : leA = leB := funext fun x => funext fun y => propext (hle x y)
      subst hfn
      rfl

/-- Parameterized candidate order on `H` determined by a target predicate `V : H → Prop`:
    beyond reflexivity and the root `o`, `a ≤ b` holds iff `L.le (f a) (f b)`, `b` lies in
    `V \ {o}`, and either `a` and `b` lie in distinct `f`-classes or `¬ V a`. -/
private def fiberRel (L : Extension X) (f : H → X) (o : H) (V : H → Prop) (a b : H) : Prop :=
  a = b ∨ a = o ∨ (L.le (f a) (f b) ∧ V b ∧ b ≠ o ∧ (f a ≠ f b ∨ ¬ V a))

/-- `fiberRel` is antisymmetric for every predicate `V : H → Prop`, without assuming `h0` or
    any fiber-covering condition on `V`. -/
private theorem fiberRel_antisymm (L : Extension X) (f : H → X) (o : H) (V : H → Prop)
    {a b : H} (hab : L.fiberRel f o V a b) (hba : L.fiberRel f o V b a) : a = b := by
  rcases hab with rfl | rfl | ⟨hfab, _, hbNe, hsep⟩
  · rfl
  · rcases hba with rfl | rfl | ⟨_, _, haNe, _⟩
    · rfl
    · rfl
    · exact absurd rfl haNe
  · rcases hba with rfl | rfl | ⟨hfba, hVa, _, _⟩
    · rfl
    · exact absurd rfl hbNe
    · have hfEq : f a = f b := L.antisymm hfab hfba
      rcases hsep with hne | hnVa
      · exact absurd hfEq hne
      · exact absurd hVa hnVa

/-- `fiberRel` is transitive for every predicate `V : H → Prop`, without assuming `h0` or
    any fiber-covering condition on `V`. -/
private theorem fiberRel_trans (L : Extension X) (f : H → X) (o : H) (V : H → Prop)
    {a b c : H} (hab : L.fiberRel f o V a b) (hbc : L.fiberRel f o V b c) :
    L.fiberRel f o V a c := by
  rcases hab with rfl | rfl | hab3
  · exact hbc
  · exact Or.inr (Or.inl rfl)
  · rcases hbc with rfl | rfl | ⟨hfbc, hVc, hcNe, hsep⟩
    · exact Or.inr (Or.inr hab3)
    · exact absurd rfl hab3.2.2.1
    · rcases hab3 with ⟨hfab, hVb, _, _⟩
      have hfbcNe : f b ≠ f c := by
        rcases hsep with hne | hnVb
        · exact hne
        · exact absurd hVb hnVb
      have hfacNe : f a ≠ f c := fun hfac =>
        hfbcNe ((L.antisymm hfab (hfac.symm ▸ hfbc)).symm.trans hfac)
      exact Or.inr (Or.inr ⟨L.trans hfab hfbc, hVc, hcNe, Or.inl hfacNe⟩)

/-- The rooted partial order on `H` induced by `fiberRel L f o V` for an arbitrary predicate
    `V : H → Prop`. -/
private def fiberOrder (L : Extension X) (f : H → X) (o : H) (V : H → Prop) : Extension H where
  root := o
  le := L.fiberRel f o V
  refl _ := Or.inl rfl
  trans hab hbc := L.fiberRel_trans f o V hab hbc
  antisymm hab hba := L.fiberRel_antisymm f o V hab hba
  least _ := Or.inr (Or.inl rfl)

/-- If `f o = L.root` and `V : H → Prop` contains at least one representative in every `f`-fiber
    present in `H`, then `L.fiberOrder f o V` satisfies `L.Above f o`. -/
private theorem fiberOrder_above (L : Extension X) (f : H → X) (o : H) (h0 : f o = L.root)
    {V : H → Prop} (hV : ∀ y, ∃ z, f z = f y ∧ V z) :
    L.Above f o (L.fiberOrder f o V) := by
  refine ⟨rfl, fun x y => ⟨?_, ?_⟩⟩
  · intro hxy
    by_cases hfx : f x = f y
    · exact ⟨x, Or.inl rfl, hfx⟩
    · rcases hV y with ⟨z, hfz, hVz⟩
      have hzNe : z ≠ o := by
        intro hzo
        have hfyRoot : f y = L.root := hfz.symm.trans (hzo.symm ▸ h0)
        have hfxRoot : f x = L.root := L.antisymm (hfyRoot ▸ hxy) (L.least (f x))
        exact hfx (hfxRoot.trans hfyRoot.symm)
      refine ⟨z, Or.inr (Or.inr ⟨hfz.symm ▸ hxy, hVz, hzNe, Or.inl ?_⟩), hfz⟩
      exact fun hEq => hfx (hEq.trans hfz)
  · rintro ⟨z, hxz, hfz⟩
    rw [← hfz]
    rcases hxz with rfl | rfl | ⟨hfxz, _, _, _⟩
    · exact L.refl (f x)
    · exact h0.symm ▸ L.least (f z)
    · exact hfxz

/-- Possibility criterion for an order pair `(x, y)` across all compatible lifts `A : Extension H`:
    assuming only `L : Extension X`, `f : H → X`, `o : H`, and `h0 : f o = L.root`, there exists
    `A` with `L.Above f o A` and `A.le x y` iff `L.le (f x) (f y)` and `y = o → x = o`. -/
theorem above_possible_iff (L : Extension X) (f : H → X) (o : H) (h0 : f o = L.root)
    (x y : H) :
    (∃ A, L.Above f o A ∧ A.le x y) ↔ L.le (f x) (f y) ∧ (y = o → x = o) := by
  constructor
  · rintro ⟨A, hA, hxy⟩
    refine ⟨(hA.2 x y).mpr ⟨y, hxy, rfl⟩, fun hyo => ?_⟩
    subst hyo
    exact A.antisymm hxy (hA.1 ▸ A.least x)
  · rintro ⟨hle, hyo⟩
    have htriv : L.Above f o (L.fiberOrder f o fun _ => True) :=
      L.fiberOrder_above f o h0 fun w => ⟨w, rfl, trivial⟩
    by_cases hxy : x = y
    · exact ⟨L.fiberOrder f o (fun _ => True), htriv, Or.inl hxy⟩
    · by_cases hxo : x = o
      · exact ⟨L.fiberOrder f o (fun _ => True), htriv, Or.inr (Or.inl hxo)⟩
      · have hyNe : y ≠ o := fun hy => hxo (hyo hy)
        by_cases hf : f x = f y
        · have hV : ∀ w, ∃ z, f z = f w ∧ z ≠ x := fun w => by
            by_cases hwx : w = x
            · subst hwx
              exact ⟨y, hf.symm, fun hyx => hxy hyx.symm⟩
            · exact ⟨w, rfl, hwx⟩
          refine ⟨L.fiberOrder f o (fun w => w ≠ x), L.fiberOrder_above f o h0 hV, ?_⟩
          exact Or.inr (Or.inr ⟨hle, fun hyx => hxy hyx.symm, hyNe, Or.inr fun hxx => hxx rfl⟩)
        · exact ⟨L.fiberOrder f o (fun _ => True), htriv,
            Or.inr (Or.inr ⟨hle, trivial, hyNe, Or.inl hf⟩)⟩

/-- Unconditional existence of a lifted rooted partial order: for any `L : Extension X`,
    `f : H → X`, and `o : H` with `h0 : f o = L.root`, there exists `A : Extension H`
    satisfying `L.Above f o A`. -/
theorem exists_above (L : Extension X) (f : H → X) (o : H) (h0 : f o = L.root) :
    ∃ A, L.Above f o A :=
  let ⟨A, hA, _⟩ := (L.above_possible_iff f o h0 o o).mpr ⟨L.refl (f o), id⟩
  ⟨A, hA⟩

/-- Forcing criterion for an order pair `(x, y)` across all compatible lifts `A : Extension H`:
    assuming only `L : Extension X`, `f : H → X`, `o : H`, and `h0 : f o = L.root`, `A.le x y`
    holds for every `A` satisfying `L.Above f o A` iff `x = y`, `x = o`, or `L.le (f x) (f y)`
    with `y` uniquely determined in its `f`-fiber (`∀ z, f z = f y → z = y`). -/
theorem above_forced_iff (L : Extension X) (f : H → X) (o : H) (h0 : f o = L.root)
    (x y : H) :
    (∀ A, L.Above f o A → A.le x y) ↔
      x = y ∨ x = o ∨ (L.le (f x) (f y) ∧ ∀ z, f z = f y → z = y) := by
  constructor
  · intro hforced
    by_cases hxy : x = y
    · exact Or.inl hxy
    · by_cases hxo : x = o
      · exact Or.inr (Or.inl hxo)
      · rcases L.exists_above f o h0 with ⟨A₀, hA₀⟩
        have hle : L.le (f x) (f y) := (hA₀.2 x y).mpr ⟨y, hforced A₀ hA₀, rfl⟩
        refine Or.inr (Or.inr ⟨hle, fun z hfz => ?_⟩)
        by_cases hzy : z = y
        · exact hzy
        · have hV : ∀ w, ∃ u, f u = f w ∧ u ≠ y := fun w => by
            by_cases hwy : w = y
            · subst hwy
              exact ⟨z, hfz, hzy⟩
            · exact ⟨w, rfl, hwy⟩
          have hrel :=
            hforced (L.fiberOrder f o (fun w => w ≠ y)) (L.fiberOrder_above f o h0 hV)
          rcases hrel with hEq | hEq | ⟨_, hVy, _, _⟩
          · exact absurd hEq hxy
          · exact absurd hEq hxo
          · exact absurd rfl hVy
  · rintro (rfl | rfl | ⟨hle, hsingle⟩) A hA
    · exact A.refl x
    · exact hA.1 ▸ A.least y
    · rcases (hA.2 x y).mp hle with ⟨z, hxz, hfz⟩
      exact hsingle z hfz ▸ hxz

/-- Uniqueness criterion for compatible lifts: assuming only `L : Extension X`, `f : H → X`,
    `o : H`, and `h0 : f o = L.root`, all `A : Extension H` satisfying `L.Above f o A` are equal
    iff `f` is injective on `H \ {o}` (`∀ x y, x ≠ o → y ≠ o → f x = f y → x = y`). -/
theorem above_unique_iff (L : Extension X) (f : H → X) (o : H) (h0 : f o = L.root) :
    (∀ A B, L.Above f o A → L.Above f o B → A = B) ↔
      ∀ x y, x ≠ o → y ≠ o → f x = f y → x = y := by
  constructor
  · intro huniq x y hxo hyo hf
    have hposs : ∃ A, L.Above f o A ∧ A.le x y :=
      (L.above_possible_iff f o h0 x y).mpr ⟨hf ▸ L.refl (f x), fun hy => absurd hy hyo⟩
    have hforc : ∀ B, L.Above f o B → B.le x y := by
      rcases hposs with ⟨A, hA, hxy⟩
      intro B hB
      exact huniq A B hA hB ▸ hxy
    rcases (L.above_forced_iff f o h0 x y).mp hforc with hEq | hEq | ⟨_, hsingle⟩
    · exact hEq
    · exact absurd hEq hxo
    · exact hsingle x hf
  · intro hinj A B hA hB
    have hdir : ∀ {C D}, L.Above f o C → L.Above f o D → ∀ x y, C.le x y → D.le x y := by
      intro C D hC hD x y hxy
      rcases (L.above_possible_iff f o h0 x y).mp ⟨C, hC, hxy⟩ with ⟨hle, hyo⟩
      refine (L.above_forced_iff f o h0 x y).mpr ?_ D hD
      by_cases hxyEq : x = y
      · exact Or.inl hxyEq
      · by_cases hxo : x = o
        · exact Or.inr (Or.inl hxo)
        · have hyNe : y ≠ o := fun hy => hxo (hyo hy)
          refine Or.inr (Or.inr ⟨hle, fun z hfz => ?_⟩)
          by_cases hzo : z = o
          · have hfyRoot : f y = L.root := hfz.symm.trans (hzo.symm ▸ h0)
            have hfxRoot : f x = L.root := L.antisymm (hfyRoot ▸ hle) (L.least (f x))
            exact absurd (hinj x y hxo hyNe (hfxRoot.trans hfyRoot.symm)) hxyEq
          · exact hinj z y hzo hyNe hfz
    exact extension_ext (hA.1.trans hB.1.symm) fun x y =>
      ⟨hdir hA hB x y, hdir hB hA x y⟩

end Intrinsic.Extension

namespace Intrinsic.Inquiry

universe u v w

variable {H : Type u} {C : Type v} {I : Type w}

/-- For any inquiry `F : Inquiry H C I`, origin `o : H`, operation `i : I`, and
    `h : ReachLaw (F.state o) (F.reduced.pre i)`, a rooted partial order `A : Extension H`
    (with no extra step, tree, discreteness, or event assumptions) has root `o` and fits `i`
    on all `F`-generated predicates iff `A` lies above `h.order` along `F.state` at `o`. -/
theorem fits_order_iff (F : Inquiry H C I) {o : H} {i : I}
    (h : ReachLaw (F.state o) (F.reduced.pre i)) (A : Extension H) :
    (A.root = o ∧ F.Fits i A.le) ↔ h.order.Above F.state o A := by
  have hsame : ∀ x y,
      (∃ z, A.le x z ∧ F.Same y z) ↔ ∃ z, A.le x z ∧ F.state z = F.state y := fun x y =>
    ⟨fun ⟨z, hxz, hyz⟩ => ⟨z, hxz, F.state_eq.mpr (F.same_equiv.symm hyz)⟩,
     fun ⟨z, hxz, hst⟩ => ⟨z, hxz, F.same_equiv.symm (F.state_eq.mp hst)⟩⟩
  rw [F.fits_iff i A.le]
  constructor
  · rintro ⟨hroot, _, hclass⟩
    exact ⟨hroot, fun x y => (F.edge_state_iff i x y).trans ((hclass x y).trans (hsame x y))⟩
  · rintro ⟨hroot, habove⟩
    refine ⟨hroot, h.additive, fun x y => ?_⟩
    exact (F.edge_state_iff i x y).symm.trans ((habove x y).trans (hsame x y).symm)

/-- Uniqueness boundary for rooted partial orders on the raw domain `H` fitting `i` at root `o`:
    under `h : ReachLaw (F.state o) (F.reduced.pre i)`, there is a unique `A : Extension H`
    with `A.root = o` and `F.Fits i A.le` (among rooted partial orders alone, imposing no
    additional structure) iff `F.Same` is trivial off `o`
    (`∀ x y, x ≠ o → y ≠ o → F.Same x y → x = y`). -/
theorem raw_order_unique_iff (F : Inquiry H C I) {o : H} {i : I}
    (h : ReachLaw (F.state o) (F.reduced.pre i)) :
    (∃ A : Extension H, (A.root = o ∧ F.Fits i A.le) ∧
      ∀ B : Extension H, (B.root = o ∧ F.Fits i B.le) → B = A) ↔
      ∀ x y, x ≠ o → y ≠ o → F.Same x y → x = y := by
  constructor
  · rintro ⟨A, _, huniq⟩ x y hxo hyo hsame
    have haboveUniq : ∀ C D, h.order.Above F.state o C → h.order.Above F.state o D → C = D :=
      fun C D hC hD =>
        (huniq C ((F.fits_order_iff h C).mpr hC)).trans
          (huniq D ((F.fits_order_iff h D).mpr hD)).symm
    exact (h.order.above_unique_iff F.state o rfl).mp haboveUniq x y hxo hyo
      (F.state_eq.mpr hsame)
  · intro hinj
    have haboveUniq : ∀ C D, h.order.Above F.state o C → h.order.Above F.state o D → C = D :=
      (h.order.above_unique_iff F.state o rfl).mpr fun x y hxo hyo hst =>
        hinj x y hxo hyo (F.state_eq.mp hst)
    rcases h.order.exists_above F.state o rfl with ⟨A, hA⟩
    exact ⟨A, (F.fits_order_iff h A).mpr hA,
      fun B hB => haboveUniq B A ((F.fits_order_iff h B).mp hB) hA⟩

end Intrinsic.Inquiry
