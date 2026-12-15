import WhoCanPromise
import WhoCouldKnow

/-! Evidence for a set of commitments. A site carries the name
of any observed omission, or reports none so far. These messages
require a complete reading of the indicated term at the reporting
site. Local silence does not imply global omission. The joint reader
sees which terminals survived. -/
set_option autoImplicit false
namespace InTime.Arrivals.Remainder
open Spread Missing

variable {I : Type} [DecidableEq I]

def indicates (v r : Terms) : Option Term → Prop
  | none => ∀ e, v e → r e
  | some e => v e ∧ ¬r e

open Classical in
noncomputable def pick (bad : Terms) : Option Term :=
  if h : ∃ e, bad e then some h.choose else none

open Classical in
noncomputable def localReport (v : I → Terms) (r : Terms) (i : I) :=
  pick (fun e => v i e ∧ ¬r e)

omit [DecidableEq I] in
theorem localized (v : I → Terms) : respects v (localReport v) := by
  intro a b i agree
  unfold localReport
  congr 1
  funext e
  apply propext
  by_cases m : v i e
  · rw [agree e m]
  simp [m]

omit [DecidableEq I] in
theorem trueHere (v : I → Terms) (r : Terms) (i : I) : indicates (v i) r (localReport v r i) := by
  unfold localReport pick;split
  · next h => exact h.choose_spec
  next no =>
    exact fun e m => Classical.byContradiction (fun h => no ⟨e,m,h⟩)

def carry (p : I × I) : Contact I (Option Term) where
  left := p.1
  right := p.2
  apply x i := if i = p.1 ∨ i = p.2 then (x p.1).or (x p.2) else x i
  outside _ _ a b := if_neg (fun h => h.elim a b)
  localPair _ _ a b := by simp [a,b]

theorem combined {v : I → Terms} {r : Terms} {before : I → Option Term}
    (h : ∀ i, indicates (v i) r (before i)) (p : I × I) (i : I) :
    indicates (joinAt p v i) r ((carry p).apply before i) := by
  by_cases hit : i = p.1 ∨ i = p.2
  · have a := h p.1
    have b := h p.2
    simp only [carry,if_pos hit]
    cases e : before p.1 with
    | some j =>
      rw [e] at a
      exact ⟨by simp [joinAt,hit,a.1],a.2⟩
    | none =>
      rw [e] at a
      cases f : before p.2 with
      | some j =>
        rw [f] at b
        exact ⟨by simp [joinAt,hit,b.1],b.2⟩
      | none =>
        rw [f] at b
        intro j has
        rw [joinAt,if_pos hit] at has
        exact has.elim (a j) (b j)
  have eq : joinAt p v i = v i := by funext e;rw [joinAt,if_neg hit]
  simpa only [carry,if_neg hit,eq] using h i

theorem received (pairs : List (I × I)) {v : I → Terms} {r : Terms} {before : I → Option Term}
    (h : ∀ i, indicates (v i) r (before i)) :
    ∀ i, indicates (toDate pairs v i) r (run (pairs.map carry) before i) := by
  induction pairs generalizing v before with
  | nil => exact h
  | cons p ps ih => exact ih (combined h p)

/-- Terminal reader sees positions and erasures. -/
def reached (v : I → Terms) (l : I → Prop) (e : Term) := ∃ i, ¬l i ∧ v i e

noncomputable def collect (z : I → Option (Option Term)) :=
  pick (fun e => ∃ i, z i = some (some e))

omit [DecidableEq I] in
theorem got {v : I → Terms} {r : Terms} {x : I → Option Term}
    (ok : ∀ i, indicates (v i) r (x i)) (l : I → Prop) :
    indicates (reached v l) r (collect (erase l x)) := by
  classical
  unfold collect pick
  split
  · next existsOne =>
    obtain ⟨i,h⟩ := existsOne.choose_spec
    have live : ¬l i := fun dead => by simp [erase,dead] at h
    have localEq : x i = some existsOne.choose := by simpa [erase,live] using h
    have a := ok i
    rw [localEq] at a
    exact ⟨⟨i,live,a.1⟩,a.2⟩
  next none =>
    rintro e ⟨i,live,seen⟩
    have a := ok i
    cases read : x i with
    | none => rw [read] at a;exact a e seen
    | some j => exact (none ⟨j,i,by simp [erase,live,read]⟩).elim

open Classical in
noncomputable def readMask (z : I → Option (Option Term)) := fun i => z i = none

omit [DecidableEq I] in
theorem correctMask (l : I → Prop) (x : I → Option Term) : readMask (erase l x) = l := by
  classical
  funext i;apply propext
  by_cases dead : l i <;> simp [readMask,erase,dead]

end InTime.Arrivals.Remainder
