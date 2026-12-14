import PortDelivery
import Mathlib.Data.Finset.Basic

/-! An infinite array can have disconnected fibres under finite
editing. For any output consulting only a finite set, the same trace
bound holds if those entries can be changed independently. -/
namespace Relay.Survey
universe u v w
variable {W : Type u} {I : Type v} {O : Type w} (S : Survey W I O)

def Replaceable := ∀ (x y : W) (i : I), ∃ z,
  S.read z i = S.read y i ∧ ∀ j, j ≠ i → S.read z j = S.read x j

def FiniteQueries (L : Lab W) := ∀ f, L f → ∀ j, ∃ A : Finset I, ∀ x y,
  (∀ i ∈ A, S.read x i = S.read y i) → S.read (f x) j = S.read (f y) j

variable {S} {L : Lab W}

theorem Replaceable.fill (h : S.Replaceable) (x y : W) (A : Finset I) :
    ∃ z, S.Moves (fun i => S.read x i ≠ S.read y i) x z ∧
      (∀ i ∈ A, S.read z i = S.read y i) ∧ ∀ i ∉ A, S.read z i = S.read x i := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨x,.stay _,by simp,by simp⟩
  | @insert i A fresh ih =>
    obtain ⟨z,m,p,q⟩ := ih
    by_cases eq : S.read x i = S.read y i
    · exact ⟨z,m,by simpa [q i fresh,eq] using p,fun j n => q j (fun k => n (Finset.mem_insert_of_mem k))⟩
    obtain ⟨t,r,s⟩ := h z y i
    have d : S.Edit i z t := ⟨by rw [q i fresh,r]; exact eq,fun j u => (s j u).symm⟩
    refine ⟨t,.next m eq d,?_,?_⟩
    · intro j a
      rcases Finset.mem_insert.mp a with rfl|old
      · exact r
      · exact (s j (fun e => fresh (e ▸ old))).trans (p _ old)
    · intro j b
      obtain ⟨u,v⟩ := not_or.mp (mt Finset.mem_insert.mpr b)
      exact (s j u).trans (q j v)

theorem local_trace (h : S.Replaceable) (finite : S.FiniteQueries L) : S.Explained L := by
  intro f a x y j diff
  obtain ⟨A,knows⟩ := finite f a j
  obtain ⟨z,m,s,_⟩ := h.fill x y A
  have d : S.read (f x) j ≠ S.read (f z) j := fun e => diff (e.trans (knows z y s))
  obtain ⟨i,k,p⟩ := m.trace (f := fun u => S.read (f u) j) d
  exact ⟨i,k,_,a,p⟩

theorem array : (Survey.mk (fun x : I → O => x)).Replaceable := by
  classical
  intro x y i
  refine ⟨(fun j => if j = i then y i else x j),?_,?_⟩
  · exact if_pos rfl
  · exact fun j n => if_neg n

end Relay.Survey
