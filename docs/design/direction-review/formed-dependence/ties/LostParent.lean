import PassItOn

/-! Alternative first trigger. It uses two already attached links to
the departing party. No multiplication, predicted product or chosen
target occurs in the filter. Constructing the old attachments still
relies on the material law, and noticing an edge loss is assumed. -/
namespace Composite.Ties
open Finset

/-- A single surviving birth involving the relay k as newborn.
The request is sent only when k loses the other end of a withdrawal
and that very end was one of k's own parents. -/
def kin {I : Type*} [DecidableEq I] (parentChild : Finset (I × I))
    (p : I) (candidates : Finset (Later I)) :=
  candidates.filter fun t => (p,t.2.2) ∈ parentChild

/-- Given the old links and their actual broken endpoints, this rule
is unchanged by a simultaneous renaming even across different types. -/
theorem kin_rename {I J : Type*} [DecidableEq I] [DecidableEq J] (r : I ≃ J)
    (b : Finset (I × I)) (p : I) (c : Finset (Later I)) :
    let edge := fun f : I × I => (r f.1,r f.2)
    let port := fun t : Later I => (r t.1,t.2.1,r t.2.2)
    kin (b.image edge) (r p) (c.image port) = (kin b p c).image port := by
  dsimp only
  ext t
  simp only [kin,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨u,h,rfl⟩,⟨⟨x,y⟩,a,w⟩⟩
    obtain ⟨f,g⟩ := Prod.mk.inj w
    dsimp only at f g
    rw [r.injective f,r.injective g] at a
    exact ⟨u,⟨h,a⟩,rfl⟩
  · rintro ⟨u,⟨h,a⟩,rfl⟩
    exact ⟨⟨u,h,rfl⟩,⟨(p,u.2.2),a,rfl⟩⟩

variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {p : H} {e : Call H} {t : Later H}

/-- Project the surviving triples onto their parent-child incidences. -/
def parentChild (s : Scene H) :=
  s.parents.biUnion fun f => {(f.1,child f),(f.2,child f)}

def kinPorts (s : Scene H) (p : H) := kin (parentChild s) p (raw s p)

theorem actual_parent :
    t ∈ kinPorts s p ↔ t ∈ raw s p ∧
      ∃ f ∈ s.parents, touches p f ∧ child f = t.2.2 := by
  simp only [kinPorts,kin,mem_filter,mem_biUnion,mem_insert,mem_singleton,
    parentChild,touches,Prod.mk.injEq]
  grind

/-- At the relay, both records are in its own direct view. -/
theorem own_relative (s : Scene H) (p : H) (t : Later H) :
    t ∈ kinPorts s p ↔ t ∈ kinPorts (view s {t.2.2}) p := by
  rcases t with ⟨j,d,k⟩
  cases d <;> simp [actual_parent,raw,view,place] <;> grind

def kinLoss (s : Scene H) (b : Marks H) (p : H) :=
  (b ∪ relay s ((kinPorts s p).image Prod.fst)).filter (fun e => ¬touches p e)

def respond (s : Scene H) (b : Marks H) (e : Call H) := dispatch kinLoss s b e
def kinAfter (s : Scene H) (b : Marks H) : Script H → Marks H
  | [] => b
  | f::r => kinAfter (act s f) (respond s b f) r

theorem no_earlier {l : Script H} (h : Cold s l) : kinAfter s ∅ l = ∅ := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    have k : respond s ∅ f = ∅ := by
      refine silent_step _ ?_ h.1
      intro u g
      simp [kinLoss,kinPorts,kin,g,relay]
    rw [kinAfter,k,ih h.2]

theorem on_withdrawal (a : enabled s.here e.1 e.2) (u : child e ∈ s.here) :
    respond s ∅ e = kinLoss s ∅ (child e) := by
  simp [respond,dispatch,a,u]

theorem first_mark :
    e ∈ kinLoss s ∅ p ↔ e ∈ (remove s p).calls ∧
      ∃ t ∈ raw s p, touches t.1 e ∧
        ∃ f ∈ s.parents, touches p f ∧ child f = t.2.2 := by
  simp only [kinLoss,empty_union,mem_filter,relay,mem_image,actual_parent,remove,touches]
  grind

end Composite.Ties
