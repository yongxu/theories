import ThreeReplies

/-! Give a later participant no archive. The same two deliveries
are available. With feedback, the deadline for keeping the earlier
partner need not be the deadline for keeping the later partner. -/
set_option autoImplicit false
namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j n : ℕ} {tree : Plan G}

/-- i is to be retained in the history with K. The other history
must keep j, hence must remove i starting from the plain stock. -/
def chooses (d : Two G) (P : Finset ℕ) (i j n : ℕ) (tree : Plan G) :=
  let t := both d P i j
  finish (insert (extra d i j) t) n tree = leftWith d P i ∧ finish t n tree = leftWith d P j

def keeps (d : Two G) (P : Finset ℕ) (i j n : ℕ) (tree : Plan G) :=
  let t := both d P i j
  let u := insert (extra d i j) t
  chooses d P i j n tree ∧
  retains (leftWith d P i) d.a u (path u n tree) ∧ retains (leftWith d P j) d.a t (path t n tree)

def enoughLater (P : Finset ℕ) (i j n : ℕ) :=
  4 ≤ n ∨ (3 ≤ n ∧ j+1 ∈ P) ∨ (2 ≤ n ∧ (i+1 ∈ P ∨ gap P i j))

variable (fr : d.Free)
include fr

theorem directRemoval (ne : i ≠ j) {L : Script G} (len : L.length ≤ 2)
    (ok : run (both d P i j) L = leftWith d P i) : j+1 ∈ P ∨ gap P i j := by
  have eq : run (leftWith d P i) L.reverse = both d P i j := by rw [← ok,rewind]
  exact (firstStep fr ne).mp (atMostTwo (missingPartner fr P ne)
    (L := L.reverse) (by simpa using len) eq)

theorem price (ne : i ≠ j) (ok : chooses d P i j n tree) : enoughLater P i j n := by
  let t := both d P i j
  let u := insert (extra d i j) t
  have left : finish u n tree = leftWith d P i := ok.1
  have right : finish t n tree = leftWith d P j := ok.2
  have aux : extra d i j ∉ leftWith d P i := fun h => notAmong fr P i j (inBoth _ _ _ _ h)
  have diff : extra d i j ≠ partner d j := fun h =>
    notAmong fr P i j (h.symm ▸ show partner d j ∈ t from mem_insert_self ..)
  have low : 2 ≤ n :=
    (eachNeedsACall diff (s := u) (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
      aux (missingPartner fr P ne) (L := path u n tree) left).trans (size ..)
  by_cases high : 4 ≤ n
  · exact .inl high
  have directly (L : Script G) (b : L.length ≤ 2) (e : run t L = leftWith d P j) :
      enoughLater P i j n := by
    unfold t at e
    rw [eitherOrder] at e
    exact .inr (.inr ⟨low,(directRemoval fr ne.symm b e).imp_right gap.symm⟩)
  by_cases early : n ≤ 2
  · exact directly _ ((size ..).trans early) right
  have eq : n = 3 := by omega
  subst n
  rcases threeReplies (notAmong fr P i j) tree with same|⟨L,b,e⟩|⟨L,b,e⟩
  · let L := path t 3 tree
    have bothPaths : run u L = leftWith d P i := by
      change path t 3 tree = path u 3 tree at same
      unfold L;rw [same];exact left
    have lim : L.length ≤ 3 := size ..
    rcases noShortcut fr ne (P := P) (L := L) bothPaths right with h|⟨_,g⟩
    · omega
    exact .inr (.inr ⟨low,.inr g⟩)
  · exact directly L b (e.trans right)
  rcases directRemoval fr ne b (e.trans left) with h|h
  · exact .inr (.inl ⟨le_rfl,h⟩)
  exact .inr (.inr ⟨low,.inr h⟩)

end JointDecision.Hidden
