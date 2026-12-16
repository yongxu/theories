import AnOfferThatCanNeverMatter

/-! The budget counts external attempts only. Each live retry other than the disputed one consumes a note left by an earlier missed attempt. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open Intrinsic AfterChoice

def byThen (s : State G) (x y : G) (n : ℕ) :=
  ∃ L : Script G, L.length ≤ n ∧ enabled (run s L) x y

def opportunities (t : Place G) (e : Call G) :=
  t.agenda.length + (t.records.erase e).card

def unavailable (t : Place G) (e : Call G) :=
  ¬ byThen t.stock e.1 e.2 (opportunities t e)

variable {a b : G} {v w : Place G} {e : Call G}

theorem tooSoon (h : unavailable v e) : ¬enabled v.stock e.1 e.2 :=
  fun on => h ⟨[],Nat.zero_le _,on⟩

theorem fewer (x y : G) (s : State G) (e : Call G) (B : Notes G) :
    ((update s B x y).erase e).card ≤ (B.erase e).card + 1 := by
  have h : (update s B x y).erase e ⊆ insert (x,y) (B.erase e) := by
    intro p hp
    obtain ⟨ne,prior⟩ := mem_erase.mp hp
    unfold update at prior
    by_cases same : p = (x,y)
    · exact mem_insert.mpr (.inl same)
    refine mem_insert_of_mem (mem_erase.mpr ⟨ne,?_⟩)
    split at prior
    · exact mem_of_mem_erase (mem_filter.mp prior).1
    split at prior
    · exact (mem_filter.mp ((mem_insert.mp prior).resolve_left same)).1
    exact prior
  exact (card_le_card h).trans (card_insert_le ..)

theorem usedOne (on : enabled s x y) (B : Notes G) (e : Call G) :
    (update s B x y).erase e ⊆ (B.erase e).erase (x,y) := by
  intro p hp
  rw [mem_erase,update,if_pos on,mem_filter,mem_erase] at hp
  exact mem_erase.mpr ⟨hp.2.1.1,mem_erase.mpr ⟨hp.1,hp.2.1.2⟩⟩

theorem spend (h : unavailable v e)
    (fewer : opportunities (use v a b L) e < opportunities v e) :
    unavailable (use v a b L) e := by
  rintro ⟨A,len,on⟩
  exact h ⟨(a,b)::A,Nat.succ_le_of_lt (lt_of_le_of_lt len fewer),on⟩

theorem cannotArrive (h : unavailable v e) (go : Next v w) : unavailable w e := by
  cases go with
  | @planned x y L first =>
    by_cases on : enabled v.stock x y
    · apply spend h
      have le := (card_le_card (usedOne on v.records e)).trans (card_erase_le ..)
      simp only [opportunities,use,first,List.length_cons]
      omega
    have bound := fewer x y v.stock e v.records
    rintro ⟨K,ok,now⟩
    refine h ⟨K,?_,?_⟩
    · simp only [opportunities,use,first,List.length_cons] at ok ⊢
      omega
    · simp only [use,show step v.stock x y = v.stock from if_neg on] at now
      exact now
  | @returnOf x y debt on =>
    apply spend h
    have diff : (x,y) ≠ e := fun eq => tooSoon (eq ▸ h) on
    have lt := lt_of_le_of_lt (card_le_card (usedOne on v.records e))
      (card_erase_lt_of_mem (mem_erase.mpr ⟨diff,debt⟩))
    exact Nat.add_lt_add_left lt _

def lookingWithout (t : Place G) (e : Call G) :=
  (t.stock,t.marks,t.records.erase e,t.agenda)

def hidden (e : Call G) (v w : Place G) :=
  unavailable v e ∧ unavailable w e ∧ lookingWithout v e = lookingWithout w e

theorem stillHidden {B C : Notes G} (same : B.erase e = C.erase e)
    (s : State G) (x y : G) :
    (update s B x y).erase e = (update s C x y).erase e := by
  ext p
  by_cases diff : p = e
  · simp [diff]
  have eq : p ∈ B ↔ p ∈ C := by
    simpa [diff] using (show p ∈ B.erase e ↔ p ∈ C.erase e by rw [same])
  unfold update
  split
  · simp only [mem_erase,mem_filter,eq]
  split
  · simp only [mem_erase,mem_filter,mem_insert,eq]
  simp only [mem_erase,eq]

theorem sameLater (h : hidden e v w) (a b : G) (L : Script G)
    (l : Next v (use v a b L)) (r : Next w (use w a b L)) :
    hidden e (use v a b L) (use w a b L) := by
  have eq := h.2.2
  simp only [lookingWithout,Prod.mk.injEq] at eq
  refine ⟨cannotArrive h.1 l,cannotArrive h.2.1 r,?_⟩
  simp only [lookingWithout,use,eq.1,eq.2.1,stillHidden eq.2.2.1]

theorem cannotSeparate (e : Call G) : Matches Next (hidden e) := by
  intro p q h w go
  have eq := h.2.2
  simp only [lookingWithout,Prod.mk.injEq] at eq
  cases go with
  | @planned x y K top =>
    have right : Next q (use q x y K) := .planned (eq.2.2.2.symm.trans top)
    exact ⟨_,right,sameLater h x y K (.planned top) right⟩
  | @returnOf x y debt on =>
    have diff : (x,y) ≠ e := fun e0 => tooSoon (e0 ▸ h.1) on
    have there : (x,y) ∈ q.records.erase e := eq.2.2.1 ▸ mem_erase.mpr ⟨diff,debt⟩
    have right : Next q (use q x y q.agenda) :=
      .returnOf (mem_of_mem_erase there) (eq.1 ▸ on)
    refine ⟨_,right,?_⟩
    rw [eq.2.2.2]
    exact sameLater h x y _ (by rw [← eq.2.2.2]; exact .returnOf debt on) right

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
