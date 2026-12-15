import BothGoneAtOnce

/-! A note is created from the two incident records of one surviving end. Clear it on that end's own attempt at this product, and clear the whole book if the end leaves. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

/-- The first coordinate is the holder, the second the remembered result.
The finite set below is a representation, not a globally visible list. -/
abbrev Notes (H : Type*) := Finset (H × H)
variable {i : H} {b : Notes H}

def newNotes (s t : Scene H) : Notes H :=
  (s.parents.filter (fun f => breakAt f.2 f.1 s t)).biUnion fun f =>
    {(f.2,f.1*f.2),(f.2,f.2*f.1)}

theorem fromOneEnd (s t : Scene H) :
    (i,x) ∈ newNotes s t ↔ x ∈ learn i s t := by
  simp only [newNotes,learn,inferred,mem_biUnion,mem_filter,mem_insert,
    mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p,k⟩,⟨b,m⟩,g⟩
    simp only at g m
    have eq : i = k := g.elim And.left And.left
    subst i
    exact ⟨(p,k),⟨mem_filter.mpr ⟨b,.inr (.inl (mem_singleton_self _))⟩,rfl,(onlyOwn _ _ _ _).mpr m⟩,
      g.imp And.right And.right⟩
  rintro ⟨⟨p,k⟩,⟨h,eq,m⟩,g⟩
  change k = i at eq
  subst k
  exact ⟨(p,i),⟨(mem_filter.mp h).1,(onlyOwn _ _ _ _).mp m⟩,g.imp (And.intro rfl) (And.intro rfl)⟩

def revise (b : Notes H) (s : Scene H) (e : Call H) (t : Scene H) : Notes H :=
  newNotes s t ∪ b.filter (fun v => v.1 ∈ t.here ∧ (¬touches v.1 e ∨ v.2 ≠ child e))

theorem reviseHere (b : Notes H) (s : Scene H) (e : Call H) (t : Scene H) :
    (i,x) ∈ revise b s e t ↔
      x ∈ learn i s t ∨ (i,x) ∈ b ∧ i ∈ (view t {i}).here ∧
        (¬touches i e ∨ x ≠ child e) := by
  rw [revise,mem_union,mem_filter,fromOneEnd]
  simp [view]

def readPair (b : Notes H) (e : Call H) :=
  (e.1,child e) ∈ b ∨ (e.2,child e) ∈ b

instance (b : Notes H) (e : Call H) : Decidable (readPair b e) := by
  unfold readPair;infer_instance

def traceNotes (b : Notes H) (s : Scene H) : Script H → Notes H
  | [] => b
  | e::l => traceNotes (revise b s e (act s e)) (act s e) l

theorem notesAppend (b : Notes H) (s : Scene H) (l r : Script H) :
    traceNotes b s (l ++ r) = traceNotes (traceNotes b s l) (sceneAfter s l) r := by
  induction l generalizing s b with
  | nil => rfl
  | cons f l ih => exact ih _ _

theorem learnNow (a : Sound s) (h : (i,x) ∈ newNotes s (act s e)) :
    x ∈ (act s e).here := soundAtBirth a (fromOneEnd _ _ |>.mp h)

end Composite.Ties.Returns
