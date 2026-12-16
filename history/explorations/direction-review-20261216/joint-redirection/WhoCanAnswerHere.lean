import FourLocalStates

/-! A local command is justified by its consequence in this history. It selects the first operand of a real probe. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

namespace Local
open Roles

abbrev Log := M → Word
variable {t : State M} {k : M} {log : Log} {fire : Word → Bool}
def work (i : Bool) (fire : Word → Bool) (t : State M) (log : Log) :=
  responds fire t log (goal i) (pairOf i).1 (pairOf i).2

def worksOnAll (fire : Word → Bool) :=
  ∀ n : Fin 8, ∀ i j : Fin 6, i ≤ j → ∀ b : Bool,
    work b fire (actualStock n i j) (heardHere n i j)

theorem oldPair (i : Bool) :
    enabled stock (pairOf i).1 (pairOf i).2 ∧ (pairOf i).1*(pairOf i).2 = goal i := by
  cases i <;> decide

theorem previous {n : Fin 8} {i j : Fin 6} (le : i ≤ j)
    (all : worksOnAll fire) (inUse : u ∈ actualStock n i j) :
    alone fire (actualStock n i j) (heardHere n i j) (key n) := by
  have yes := all n i j le false
  obtain ⟨here,range⟩ := reaches n i j le
  have eq : insert (key n) (remain n i j) = actualStock n i j := insert_erase here
  have ask : goal false ∈ remain n i j := by
    exact mem_erase.mpr ⟨fun e => (goodKey n).1 (mem_union_right _
      (e ▸ (by decide : goal false ∈ costlyGoals))),inUse⟩
  rw [← eq] at yes ⊢
  exact mustOffer paired.origins (member _ false) range (oldPair false).1
    (oldPair false).2 ask yes

def fits (k : M) (t : State M) :=
  k ∈ outcomes ∧ between stock (options goal) (t.erase k) ∧ k ∈ t

theorem fitsKey (n : Fin 8) {i j : Fin 6} (le : i ≤ j) : fits (key n) (actualStock n i j) :=
  ⟨by rw [← allKeys];exact mem_image_of_mem _ (mem_univ n),
    (reaches n i j le).2,(reaches n i j le).1⟩

theorem notOneOf (fit : fits k t) : k ∉ stock ∧ k ∉ options goal := by
  have out := (allEightPartners.2.2.2.2.2.2 _ fit.1).1
  exact ⟨fun h => out (mem_union_left _ h),
    fun h => out (mem_union_right _ ((by decide : options goal ⊆ costlyGoals) h))⟩

theorem ready.aloneHere (fit : fits k t) (rd : ready k t log) :
    alone (voice four) t log k := by
  refine ⟨fit.2.2,(spoke _).mpr rd.1,fun x hx ne => ?_⟩
  have inOld := fit.2.1.2 (mem_erase.mpr ⟨ne,hx⟩)
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,spoke]
  rcases mem_union.mp inOld with old|other
  · exact rd.2.2.1 x old
  rw [rd.2.1 _ other hx]
  decide

def talk (i : Bool) (k : M) := attempt (goal i) (pairOf i).1 (pairOf i).2 (some k)

theorem receives (fit : fits k t) (i : Bool) :
    (firstRead t (talk i k) = true ↔ goal i ∈ t) ∧
    path t 2 (talk i k) = [(k,goal i),if goal i ∈ t then (k,goal i) else pairOf i] ∧
    endsAt t t (insert (goal i) t) 2 (talk i k) := by
  have ne : goal i ≠ k := fun e => (notOneOf fit).2 (e ▸ member goal i)
  have act := (allEightPartners.2.2.2.2.2.2 _ fit.1).2 (goal i)
    ((by decide : options goal ⊆ costlyGoals) (member _ i))
  have facts := trueReport paired.origins (member _ i) fit.2.1 (oldPair i).1
    (oldPair i).2 (notOneOf fit).1 act
  rw [insert_erase fit.2.2] at facts
  have mem : goal i ∈ t.erase k ↔ goal i ∈ t := by simp [ne]
  simp only [mem] at facts
  exact facts

theorem answers (fit : fits k t) (one : alone fire t log k) (i : Bool) :
    work i fire t log ∧
    (firstRead t (talk i k) = true ↔ goal i ∈ t) ∧
    path t 2 (talk i k) = [(k,goal i),if goal i ∈ t then (k,goal i) else pairOf i] ∧
    endsAt t t (insert (goal i) t) 2 (talk i k) := by
  have facts := receives fit i
  exact ⟨routes one facts.2.2,facts⟩

theorem works : worksOnAll (voice four) := by
  intro n i j le b
  have fit := fitsKey n le
  exact (answers fit ((allReady n i j le).aloneHere fit) b).1

end Local

end JointDecision.Attempts.Futures.Handoff.Four
