import WhenANewRuleRemains

/-! One failed contact can leave a standing offer at its present right participant. Success consumes that very offer. No query, deadline, list of targets or end signal is provided to the update. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

abbrev Notes (G : Type*) := Finset (Call G)

/-- A record (l,r) belongs to r. Only a miss at r overwrites
r's previous offer. A new product inherits no offer. -/
def update (s : State G) (B : Notes G) (x y : G) : Notes G :=
  if enabled s x y then
    (B.erase (x,y)).filter fun p => p.2 ≠ x*y
  else if y ∈ s then
    insert (x,y) (B.filter fun p => p.2 ≠ y)
  else B

def stored (s : State G) (B : Notes G) :=
  (∀ p ∈ B, p.2 ∈ s) ∧
  ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q

theorem maintained {B : Notes G} (h : stored s B) (l r : G) :
    stored (step s l r) (update s B l r) := by
  by_cases on : enabled s l r
  · rw [update,if_pos on]
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨inB,ne⟩ := mem_filter.mp hp
      exact (notChanged _ ne).mpr (h.1 p (mem_erase.mp inB).2)
    intro p hp q hq
    exact h.2 p (mem_erase.mp (mem_filter.mp hp).1).2 q
      (mem_erase.mp (mem_filter.mp hq).1).2
  rw [update,if_neg on,step,if_neg on]
  split
  next yes =>
    constructor
    · intro p hp
      rcases mem_insert.mp hp with rfl|e
      · exact yes
      exact h.1 _ (mem_filter.mp e).1
    intro p hp q hq eq
    rcases mem_insert.mp hp with rfl|a <;> rcases mem_insert.mp hq with rfl|b
    · rfl
    · exact ((mem_filter.mp b).2 eq.symm).elim
    · exact ((mem_filter.mp a).2 eq).elim
    exact h.2 _ (mem_filter.mp a).1 _ (mem_filter.mp b).1 eq
  exact h

structure Place (G : Type*) where
  stock : State G
  marks : Field G
  records : Notes G
  agenda : Script G

def use (t : Place G) (x y : G) (tail : Script G) : Place G :=
  ⟨step t.stock x y, tick t.stock t.marks x y,update t.stock t.records x y,tail⟩

/-- Ordinary attempts keep their order. Independently, ANY successful
meeting with an outstanding offer can occur. No extra waiting moves. -/
inductive Next (t : Place G) : Place G → Prop where
  | planned {x y : G} {tail : Script G} (first : t.agenda = (x,y)::tail) : Next t (use t x y tail)
  | returnOf {x y : G} (pending : (x,y) ∈ t.records) (can : enabled t.stock x y) :
      Next t (use t x y t.agenda)

def effort (t : Place G) := 2 * t.agenda.length + t.records.card

theorem less {B : Notes G} (s : State G) (x y : G) :
    (update s B x y).card ≤ B.card + 1 := by
  unfold update
  split
  · exact le_trans (card_filter_le ..) (le_trans (card_erase_le ..) (by omega))
  split
  · exact le_trans (card_insert_le ..) (Nat.add_le_add_right (card_filter_le ..) _)
  omega

theorem drops {t u : Place G} (h : Next t u) : effort u < effort t := by
  cases h with
  | @planned x y tail first =>
    have bound := less (B := t.records) t.stock x y
    simp only [effort,use,first,List.length_cons]
    omega
  | @returnOf x y pending can =>
    have smaller : (update t.stock t.records x y).card < t.records.card := by
      rw [update,if_pos can]
      exact lt_of_le_of_lt (card_filter_le ..) (card_erase_lt_of_mem pending)
    simp only [effort,use]
    omega

/-- Every possible execution reaches a stop in finitely many
transitions. It may stop with an offer whose partner cannot arrive. -/
theorem termination : WellFounded (fun t u : Place G => Next u t) :=
  Subrelation.wf (fun {_ _} h => drops h) (measure (effort (G := G))).wf

theorem holds {t u : Place G} (h : Next t u) (ok : stored t.stock t.records) :
    stored u.stock u.records := by
  cases h <;> exact maintained ok _ _

def closed (t : Place G) := ∀ u, ¬Next t u

theorem stopped (t : Place G) :
    closed t ↔ t.agenda = [] ∧ ∀ p ∈ t.records, ¬enabled t.stock p.1 p.2 := by
  constructor
  · intro stop
    refine ⟨?_,fun ⟨x,y⟩ haveIt on => stop _ (.returnOf haveIt on)⟩
    cases e : t.agenda with
    | nil => rfl
    | cons p tl =>
        obtain ⟨x,y⟩ := p
        exact (stop _ (.planned e)).elim
  rintro ⟨done,no⟩ u stepTaken
  cases stepTaken with
  | planned first => simp [done] at first
  | returnOf pending can => exact (no _ pending) can

theorem maximal (t : Place G) :
    ∃ w, Relation.ReflTransGen Next t w ∧ closed w := by
  induction t using (termination (G := G)).induction with
  | h t ih =>
    by_cases stop : closed t
    · exact ⟨t,.refl,stop⟩
    unfold closed at stop
    push Not at stop
    obtain ⟨u,h⟩ := stop
    obtain ⟨w,tail,ends⟩ := ih u h
    exact ⟨w,.head h tail,ends⟩

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
