import PairTable
import FromGrowth

/-! Recover both inputs as the terminal-pair by predecessor subtable
of a downward-closed family. One predetermined spare column is the root.
The only difference between the families is a single possible pair. -/
namespace Pulse.Track
noncomputable section
open Matrix Return Alternatives Finset
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] (G : Track V E)

theorem poles : G.start ≠ G.stop := by
  intro eq
  have h := G.far
  rw [← eq,G.origin] at h
  omega

theorem oriented {i k : Row E} (a : G.left i = G.left k) (b : G.right i = G.right k) :
    i = k := by
  have p := G.poles
  rcases i with (_|_) | ⟨c,e⟩ <;> rcases k with (_|_) | ⟨d,f⟩ <;>
    simp [left,right,p,p.symm] at *
  · grind
  · grind
  · grind
  · grind
  · exact ⟨a.1,G.unique _ _ a.2 b.2⟩

theorem forward (i : Row E) :
    G.level (G.left i).2 < G.level (G.right i).2 ∨
    (G.level (G.left i).2 = G.level (G.right i).2 ∧
     (G.left i).1 = false ∧ (G.right i).1 = true) := by
  rcases i with (_|_) | ⟨c,e⟩ <;> simp [left,right,G.next]

theorem not_reversed (i k : Row E) (h : G.left i = G.right k) : G.right i ≠ G.left k := by
  intro g
  have b := G.forward i
  rw [h,g] at b
  have c := G.forward k
  grind

variable [DecidableEq V]

def ends (i : Row E) : Finset (Site V) := {G.left i,G.right i}

theorem ends_unique : Function.Injective G.ends := by
  intro i k eq
  have l : G.left i ∈ G.ends k := by rw [← eq]; simp [ends]
  have r : G.right i ∈ G.ends k := by rw [← eq]; simp [ends]
  simp only [ends,mem_insert,mem_singleton] at l r
  have ne := G.separate i
  rcases l with a|a <;> rcases r with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact G.oriented a b
  · exact (G.not_reversed _ _ a b).elim
  · exact (ne (a.trans b.symm)).elim

def history (live : Row E → Prop) : Family (Site V) where
  ok s := s.card ≤ 1 ∨ ∃ i, live i ∧ s = G.ends i
  empty := .inl (by simp)
  single _ := .inl (by simp)
  down := by
    intro s t h ok
    have le := card_le_card h
    rcases ok with q|⟨i,p,eq⟩
    · exact .inl (le.trans q)
    · have card : t.card = 2 := by rw [eq,ends,card_pair (G.separate i)]
      by_cases a : s.card ≤ 1
      · exact .inl a
      · exact .inr ⟨i,p,(eq_of_subset_of_card_le h (by omega)).trans eq⟩

variable (live : Row E → Prop)

theorem allowed (i : Row E) : (G.history live).ok (G.ends i) ↔ live i := by
  constructor
  · rintro (small | ⟨k,p,eq⟩)
    · rw [ends,card_pair (G.separate _)] at small
      omega
    · exact (G.ends_unique eq).symm ▸ p
  · exact fun p => .inr ⟨i,p,rfl⟩

def predecessor : Col V → (G.history live).State
  | none => (G.history live).system.root
  | some v => ⟨{v},(G.history live).single _⟩

def finalRow (i : Row E) : (G.history live).State :=
  if h : live i then ⟨G.ends i,(G.allowed live i).mpr h⟩ else (G.history live).system.root

theorem terminal {i : Row E} (h : live i) :
    Growth.last (G.history live).system (G.finalRow live i) := by
  rintro t ⟨e,n,eq⟩
  have card : t.val.card = 3 := by
    rw [eq,card_insert_of_notMem n,finalRow,dif_pos h]
    simp only [ends,card_pair (G.separate _)]
  rcases t.property with low|⟨k,_,g⟩
  · omega
  · rw [g,ends,card_pair (G.separate _)] at card
    omega

theorem enters {i : Row E} (h : live i) (v : Site V) :
    (G.history live).system.step (G.predecessor live (some v)) (G.finalRow live i) ↔
      v = G.left i ∨ v = G.right i := by
  rw [finalRow,dif_pos h]
  change (∃ e, e ∉ ({v} : Finset _) ∧ G.ends i = insert e {v}) ↔ _
  constructor
  · rintro ⟨e,_,q⟩
    have m : v ∈ G.ends i := by rw [q]; simp
    simpa [ends] using m
  · rintro (rfl|rfl)
    · exact ⟨_,by simpa using (G.separate i).symm,pair_comm _ _⟩
    · exact ⟨_,by simpa using G.separate i,rfl⟩

def raw : Matrix (Row E) (Col V) ℝ := Matrix.of fun i j =>
  Growth.seed (G.history live).system (G.finalRow live i) (G.predecessor live j) / 4

theorem readout (i : Row E) (j : Col V) :
    G.raw live i j = if live i then G.pairs i j else 0 := by
  by_cases h : live i
  · rw [if_pos h,raw,Matrix.of_apply,Growth.seed,Matrix.of_apply]
    cases j with
    | none =>
      have off : ¬(G.history live).system.step (G.predecessor live none) (G.finalRow live i) := by
        rw [finalRow,dif_pos h]
        rintro ⟨a,_,eq⟩
        change G.ends i = insert a ∅ at eq
        have g := congrArg Finset.card eq
        rw [ends,card_pair (G.separate _)] at g
        simp at g
      simp [off,empty]
    | some v =>
      rw [flat]
      simp only [G.terminal live h,true_and,G.enters live h]
      split <;> norm_num
  · rw [if_neg h,raw,Matrix.of_apply,Growth.seed,Matrix.of_apply,finalRow,dif_neg h]
    have off : ¬(G.history live).system.step (G.predecessor live j)
        (G.history live).system.root := by
      rintro ⟨a,_,eq⟩
      change ∅ = insert a _ at eq
      exact (insert_ne_empty _ _) eq.symm
    simp [off]

theorem all_pairs : G.raw (fun _ => True) = G.pairs := by
  ext i j
  simp [readout]

theorem one_less [DecidableEq E] : G.raw (fun i => i ≠ there) = G.cut := by
  ext i j
  rw [readout]
  by_cases h : i = there <;> simp [cut,scale,factor,h]

end
end Pulse.Track
