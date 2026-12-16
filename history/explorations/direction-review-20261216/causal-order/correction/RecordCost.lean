import AuditWindow

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : Intrinsic.System S} {H : Presentation D E}

/-- Adding one event `d` extends the noticed record at `r` by `v d` precisely when `C d r`. -/
theorem notice_add {M : Type u} {v : E → M} {C : E → E → Prop}
    {d r : E} {x y : S} (hxy : AddsOne H d x y) (m : M) :
    notice C (record H v y) r m ↔ notice C (record H v x) r m ∨ C d r ∧ v d = m := by
  have hseen := hxy.seen
  constructor
  · rintro ⟨e, hC, hy, hv⟩
    rcases (hseen e).mp hy with hx | rfl
    · exact Or.inl ⟨e, hC, hx, hv⟩
    · exact Or.inr ⟨hC, hv⟩
  · rintro (⟨e, hC, hx, hv⟩ | ⟨hC, hv⟩)
    · exact ⟨e, hC, (hseen e).mpr (Or.inl hx), hv⟩
    · exact ⟨d, hC, hxy.2.2, hv⟩

/-- If a single-event step flips `gate · r` from false to true under a local rule,
the added event `d` must reach `r` and carry a value not yet noticed before the step. -/
private theorem step_flip {M : Type u} {v : E → M} {C : E → E → Prop} {gate : S → E → Prop}
    {d r : E} {x y : S}
    (read : (M → Prop) → Prop)
    (localRule : ∀ h, gate h r ↔ read (notice C (record H v h) r))
    (hxy : AddsOne H d x y) (hoff : ¬gate x r) (hon : gate y r) :
    C d r ∧ ¬notice C (record H v x) r (v d) := by
  have hne : notice C (record H v y) r ≠ notice C (record H v x) r := fun heq =>
    hoff ((localRule x).mpr (heq ▸ (localRule y).mp hon))
  refine ⟨?_, ?_⟩
  · exact Classical.byContradiction fun hnc => hne <| funext fun m => propext
      ⟨fun hm => ((notice_add hxy m).mp hm).elim id fun h => absurd h.1 hnc,
       fun hm => (notice_add hxy m).mpr (Or.inl hm)⟩
  · exact fun hmem => hne <| funext fun m => propext
      ⟨fun hm => ((notice_add hxy m).mp hm).elim id fun h => h.2 ▸ hmem,
       fun hm => (notice_add hxy m).mpr (Or.inl hm)⟩

/-- Two single-event extensions of the same state that both reach `r` yet yield opposite gate
outcomes must carry distinct observed values. -/
private theorem branch_ne {M : Type u} {v : E → M} {C : E → E → Prop} {gate : S → E → Prop}
    {d₁ d₂ r : E} {y u₁ u₂ : S}
    (read : (M → Prop) → Prop)
    (localRule : ∀ h, gate h r ↔ read (notice C (record H v h) r))
    (h1 : AddsOne H d₁ y u₁) (h2 : AddsOne H d₂ y u₂)
    (hC1 : C d₁ r) (hC2 : C d₂ r) (hon : gate u₁ r) (hoff : ¬gate u₂ r) :
    v d₁ ≠ v d₂ := by
  intro heq
  have hsame : notice C (record H v u₁) r = notice C (record H v u₂) r :=
    funext fun m => propext
      ⟨fun hm => (notice_add h2 m).mpr (((notice_add h1 m).mp hm).elim Or.inl
          fun h => Or.inr ⟨hC2, heq ▸ h.2⟩),
       fun hm => (notice_add h1 m).mpr (((notice_add h2 m).mp hm).elim Or.inl
          fun h => Or.inr ⟨hC1, heq.symm ▸ h.2⟩)⟩
  exact hoff ((localRule u₂).mpr (hsame ▸ (localRule u₁).mp hon))

/-- In any system exhibiting an `AuditWindow`, any local rule deciding `gate · r` from the
noticed record of `v` must receive all four causal sources `a, b, q, s` and keep all four
observed values pairwise distinct. -/
theorem AuditWindow.record_cost {M : Type u} {v : E → M} {C : E → E → Prop} {gate : S → E → Prop}
    {a b q s r : E} {x y z j k i w : S}
    (win : AuditWindow H gate a b q s r x y z j k i w)
    (read : (M → Prop) → Prop)
    (localRule : ∀ h, gate h r ↔ read (notice C (record H v h) r)) :
    (C a r ∧ C b r ∧ C q r ∧ C s r) ∧
    (v a ≠ v b ∧ v a ≠ v q ∧ v a ≠ v s ∧ v b ≠ v q ∧ v b ≠ v s ∧ v q ≠ v s) := by
  rcases step_flip read localRule win.withA win.off.1 win.on.1 with ⟨hCa, hna_y⟩
  rcases step_flip read localRule win.afterA win.off.2.2.1 win.on.1 with ⟨hCq, _⟩
  rcases step_flip read localRule win.lastB win.off.2.1 win.on.2 with ⟨hCb, hnb_z⟩
  rcases step_flip read localRule win.afterB win.off.2.2.2 win.on.2 with ⟨hCs, hns_i⟩
  have hq_y : notice C (record H v y) r (v q) :=
    (notice_add win.report (v q)).mpr (Or.inr ⟨hCq, rfl⟩)
  have hq_z : notice C (record H v z) r (v q) :=
    (notice_add win.review (v q)).mpr (Or.inl hq_y)
  have hs_z : notice C (record H v z) r (v s) :=
    (notice_add win.review (v s)).mpr (Or.inr ⟨hCs, rfl⟩)
  have hq_i : notice C (record H v i) r (v q) :=
    (notice_add win.withB (v q)).mpr (Or.inl hq_y)
  have hab : v a ≠ v b :=
    branch_ne read localRule win.withA win.withB hCa hCb win.on.1 win.off.2.2.2
  have has : v a ≠ v s :=
    branch_ne read localRule win.withA win.review hCa hCs win.on.1 win.off.2.1
  exact ⟨⟨hCa, hCb, hCq, hCs⟩,
    ⟨hab,
     fun h => (h ▸ hna_y) hq_y,
     has,
     fun h => (h ▸ hnb_z) hq_z,
     fun h => (h ▸ hnb_z) hs_z,
     fun h => hns_i (h ▸ hq_i)⟩⟩

end Intrinsic.Repair
