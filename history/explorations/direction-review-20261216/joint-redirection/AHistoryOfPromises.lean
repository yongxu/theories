import PatternsOfExtension

/-! Recover the events of an extension order of guarantees. An
extension preserves earlier *requests*. The plans witnessing them
may change until the moment of execution. This order is not the
reversible contact relation on the materials. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff
open Composite Finset Intrinsic Intrinsic.System
universe u
variable {E : Type u} {W : Family E} {i : Issue E}

abbrev Stage (W : Family E) := {r : Request E // W.possible r}

def order (W : Family E) : System (Stage W) where
  root := ⟨fun _ => False,W.relax (W.single none) (fun _ h => h.elim)⟩
  step x y := Adds x.val y.val

def view (W : Family E) : Presentation (order W) (Issue E) where
  net := ⟨fun _ _ => False,fun _ h => h,fun h _ => h⟩
  seen x := x.val
  empty _ h := h
  finite _ := W.finite.subset (fun _ _ => trivial)
  ext h := Subtype.ext (funext fun e => propext (h e))
  visible a := ⟨⟨_,W.single a⟩,rfl⟩
  down _ := fun _ _ h => h.elim
  realize x q sub _ := ⟨⟨q,W.relax x.property sub⟩,fun _ => Iff.rfl⟩
  step_iff _ _ := Iff.rfl

theorem reach (x y : Stage W) : (order W).Reach x y ↔ includes x.val y.val :=
  (view W).reach_iff x y

/-- The same question asked with the events reconstructed from
the order instead of the names supplied by the modeller. -/
theorem unnamed (W : Family E) (r : Request E) :
    (∃ y : Stage W, ∀ i, r i → (order W).Present y ((view W).event i)) ↔ W.possible r := by
  constructor
  · rintro ⟨y,all⟩
    exact W.relax y.property (fun i h => ((view W).seen_iff_present y i).mpr (all i h))
  intro yes
  exact ⟨⟨r,yes⟩,fun i h => ((view W).seen_iff_present _ _).mp h⟩

def erased (W : Family E) : Stage W := ⟨_,W.single none⟩

theorem erasing (W : Family E) : (order W).step (order W).root (erased W) :=
  ⟨none,id,fun _ => ⟨fun e => .inr e,fun h => h.resolve_left id⟩⟩

noncomputable def ask (W : Family E) (x : E) : Stage W :=
  (view W).origin (some x)

theorem jointlyAt (x : Stage W) (q : E → Prop) :
    together (order W) (ask W) x q ↔
      W.possible (fun i => x.val i ∨ ∃ y : E, i = some y ∧ q y) := by
  constructor
  · rintro ⟨u,fromX,all⟩
    apply W.relax u.property
    rintro i (here|⟨y,rfl,h⟩)
    · exact (reach x u).mp fromX i here
    exact ((view W).seen_iff_reach_origin _ _).mpr (all y h)
  intro yes
  refine ⟨⟨_,yes⟩,(reach ..).mpr (fun _ h => .inl h),?_⟩
  intro a r
  exact ((view W).seen_iff_reach_origin _ _).mp (.inr ⟨a,rfl,r⟩)

end JointDecision.Attempts.Futures.Handoff
