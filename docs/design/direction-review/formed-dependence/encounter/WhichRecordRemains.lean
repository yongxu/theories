import VisibleInBoth

/-! The only difference in live births after v is lost is the
single x,y record. In both cases the first response is forced. -/
namespace Composite.Ties.Return.Trial
open Finset
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def kept (q : H) (recent : Bool) :=
  w.residual.filter (fun f => recent = true ∨ f ≠ (w.x,w.strike q))
def neighbors (q : H) (recent : Bool) := insert (w.together q) (w.kept q recent)
def richness (q : H) := insert (w.strike q*q) (w.many {q}).here
def edge (q : H) (recent : Bool) : Scene H :=
  ⟨(w.richness q).erase w.v,w.neighbors q recent,{w.last},∅,∅⟩

theorem deck_here (q : H) (recent : Bool) : (w.onDeck q recent).here = w.richness q := by
  cases recent <;> rfl

theorem empty_deck (q : H) (recent : Bool) :
    (w.onDeck q recent).cuts = ∅ ∧ (w.onDeck q recent).calls = ∅ ∧
    (w.onDeck q recent).later = ∅ := by cases recent <;> exact ⟨rfl,rfl,rfl⟩

theorem kept_iff (q : H) (recent : Bool) (f : Call H) :
    f ∈ w.kept q recent ↔ f ∈ w.residual ∧ (recent = true ∨ f ≠ (w.x,w.strike q)) :=
  mem_filter

variable {w} (h : Valid w) {q : H} (k : Pairing w q) (recent : Bool)
include h k

theorem Valid.deck_parents (f : Call H) :
    f ∈ (w.onDeck q recent).parents ↔
      f = (w.v,q) ∨ f = w.first ∨ f ∈ w.neighbors q recent := by
  have m : (w.x,w.strike q) ≠ w.first := by
    intro e
    have y : touches w.v (w.x,w.strike q) :=
      e.symm ▸ (show touches w.v w.first from (in_place ..).mpr (.inr rfl))
    exact y.elim h.separate.2.2.1 (h.lies_apart k.member).2.2.2.1
  have c : (w.x,w.strike q) ≠ w.together q :=
    fun t => k.apart (congrArg Prod.snd t.symm)
  have t : (w.x,w.strike q) ≠ (w.v,q) :=
    fun e => h.separate.2.2.1 (congrArg Prod.fst e)
  have y : f ∈ (born (w.many {q}) (w.together q)).parents ↔
      f = w.together q ∨ f = w.first ∨ f ∈ w.residual ∨ f = (w.v,q) := by
    rw [born,mem_insert,show (w.many {q}).parents = w.made w.qs ∪ w.co {q} from rfl,many_iff]
    simp
  cases recent <;> simp only [onDeck,keepIf,hidden,if_true,Bool.false_eq_true,if_false,
    mem_erase,y,neighbors,mem_insert,kept_iff] <;> grind

theorem Valid.neighbor_free (f : Call H) (a : f ∈ w.neighbors q recent) :
    ¬touches w.v f ∧ child f ≠ w.v := by
  rcases mem_insert.mp a with rfl|b
  · exact ⟨fun t => t.elim (h.lies_apart k.member).2.2.2.1
      (h.lies_apart k.meets.1).2.2.2.1,
      fun t => k.fresh (by rw [show w.strike q*q = w.v from t]; simp [many,bare,now,pool,initial])⟩
  · exact h.unaffected _ ((w.kept_iff ..).mp b).1

theorem Valid.earlier_break :
    enabled (w.onDeck q recent).here w.last.1 w.last.2 ∧
    child w.last ∈ (w.onDeck q recent).here ∧ Visible (w.onDeck q recent) w.last := by
  obtain ⟨a,b⟩ := h.before_many {q}
  rw [deck_here]
  refine ⟨⟨mem_insert_of_mem a.1,mem_insert_of_mem a.2.1,a.2.2⟩,mem_insert_of_mem b,?_⟩
  intro _ _
  rw [h.leave]
  have x : w.x ∈ pair w.last := by unfold last; cases w.d <;> simp [place,pair]
  have y : w.first ∈ (view (w.onDeck q recent) (pair w.last)).parents := by
    apply mem_filter.mpr
    refine ⟨(h.deck_parents k recent _).mpr (.inr (.inl rfl)),?_⟩
    unfold first
    cases w.d
    · exact .inr (.inl x)
    · exact .inl x
  have c : w.v ∈ family w.first := by unfold first; cases w.d <;> simp [family,pair,place]
  exact mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨w.first,y,c⟩))))

theorem Valid.deck_clears : act (w.onDeck q recent) w.last = w.edge q recent := by
  obtain ⟨a,b,_⟩ := h.earlier_break k recent
  obtain ⟨c,n,l⟩ := w.empty_deck q recent
  have z : joins (w.onDeck q recent) w.last = ∅ := by simp [joins,c]
  have m : ¬touches w.v w.last := by
    simp [last,in_place,h.separate.2.2.1,h.separate.2.2.2.2.2.1]
  have r : (w.onDeck q recent).parents.filter (fun e => ¬touches w.v e ∧ child e ≠ w.v) =
      w.neighbors q recent := by
    ext f
    rw [mem_filter,h.deck_parents k recent]
    have p := h.neighbor_free k recent f
    have x : touches w.v w.first := (in_place ..).mpr (.inr rfl)
    have t : touches w.v (w.v,q) := .inl rfl
    grind
  rw [act,if_pos a,if_pos b]
  simp [cut,z,remove,h.leave,c,n,l,r,edge,deck_here,filter_singleton,m]

end Composite.Ties.Return.Trial
