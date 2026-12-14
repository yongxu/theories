import Init

/-! Obligations need not be binary. A history can carry a different
set of acceptable consequences. Losses remove observations after the
history. No existence of a distinguished local initiator is assumed. -/
set_option autoImplicit false
namespace InTime.Missing
universe u v w a
variable {W : Type u} {I : Type v} {V : Type w} {A : Type a}

open Classical in
noncomputable def erase (lost : I → Prop) (x : I → V) (i : I) : Option V :=
  if lost i then none else some (x i)

theorem same {l k : I → Prop} {x y : I → V} :
    erase l x = erase k y ↔ l = k ∧ ∀ i, ¬ l i → x i = y i := by
  classical
  constructor
  · intro eq
    have sites : l = k := by
      funext i
      have e := congrFun eq i
      by_cases a : l i <;> by_cases b : k i <;> simp [erase, a, b] at e ⊢
    subst k
    exact ⟨rfl, fun i no => by simpa [erase, no] using congrFun eq i⟩
  · rintro ⟨rfl, agree⟩
    funext i
    by_cases h : l i
    · simp [erase, h]
    · simp [erase, h, agree i h]

/-- One common terminal action, required for every admitted erasure.
'Allowed' and the wanted consequences are supplied separately. -/
def possible (seen : W → I → V) (allowed : (I → Prop) → Prop) (good : W → A → Prop) :=
  ∃ choose : (I → Option V) → A, ∀ w l, allowed l → good w (choose (erase l (seen w)))

/-- An entire class of indistinguishable histories must admit a single
action. Pairwise compatibility is generally weaker. -/
theorem commonAction [Nonempty A] (seen : W → I → V) (allowed : (I → Prop) → Prop)
    (good : W → A → Prop) :
    possible seen allowed good ↔
    ∀ w l, allowed l → ∃ a, ∀ u, (∀ i, ¬ l i → seen w i = seen u i) → good u a := by
  classical
  constructor
  · rintro ⟨choose, ok⟩ w l permit
    refine ⟨choose (erase l (seen w)), fun u eq => ?_⟩
    rw [same.mpr ⟨rfl, eq⟩]
    exact ok u l permit
  · intro all
    have values (z : I → Option V) : ∃ a, ∀ w l, allowed l → z = erase l (seen w) → good w a := by
      by_cases hit : ∃ w l, allowed l ∧ z = erase l (seen w)
      · obtain ⟨w, l, valid, rfl⟩ := hit
        obtain ⟨a, works⟩ := all w l valid
        refine ⟨a, fun u k _ e => works u (same.mp e).2⟩
      · exact ⟨Classical.ofNonempty, fun w l v e => (hit ⟨w,l,v,e⟩).elim⟩
    exact ⟨fun z => Classical.choose (values z), fun w l valid =>
      Classical.choose_spec (values _) w l valid rfl⟩

/-- A unique required result can always be recovered exactly iff every
required difference survives every admissible loss. -/
theorem recovery [Nonempty A] (seen : W → I → V) (allowed : (I → Prop) → Prop)
    (result : W → A) :
    possible seen allowed (fun w a => a = result w) ↔
    ∀ w u, result w ≠ result u → ∀ l, allowed l →
      ∃ i, ¬ l i ∧ seen w i ≠ seen u i := by
  classical
  rw [commonAction]
  constructor
  · intro all w u diff l valid
    obtain ⟨a, works⟩ := all w l valid
    apply Classical.byContradiction
    intro miss
    exact diff ((works w (fun _ _ => rfl)).symm.trans (works u (fun i live =>
      Classical.byContradiction fun bad => miss ⟨i,live,bad⟩)))
  · intro sep w l valid
    refine ⟨result w, fun u eq => ?_⟩
    apply Classical.byContradiction
    intro diff
    obtain ⟨i, live, ne⟩ := sep w u diff l valid
    exact ne (eq i live)

end InTime.Missing
