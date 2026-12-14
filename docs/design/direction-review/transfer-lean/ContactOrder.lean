import Influence

/-!
# Is the order of actual occurrences needed?

The earlier field is unknown. Even with the entire terminal field, a
list of occurrence counts can lose information. Compare all orderings
when the contact law admits them all. A particular event order may rule
out some swaps, so the negative direction needs actual permission.
-/

namespace ContactOrder

open Contact Remaining Influence
variable {V : Type} [DecidableEq V] {G : V → V → Prop}

omit [DecidableEq V] in
/-- At most one nontrivial writer, and that writer cannot be changed. -/
def FixedWriter (G : V → V → Prop) (t : V) :=
  ∀ b : Edge G, b.dst = t → b.src ≠ t → ∀ a : Edge G, a.src ≠ a.dst →
    (a.dst = t → a.src = b.src) ∧ a.dst ≠ b.src

def CountEnough (G : V → V → Prop) [DecidableEq (Edge G)] (t : V) (g : Int) :=
  ∀ w v : Word G, (∀ a, w.count a = v.count a) →
    ∀ x y : Field V, run w x = run v y → x t % g = y t % g

theorem consBack (a : Edge G) (w : Word G) (z : Field V) :
    back (a :: w) z = hit (back w z) a := by
  rw [back,back,List.reverse_cons,run,List.foldl_append]
  rfl

private theorem hitParity (a : Edge G) (x : Field V) (i : V) :
    hit x a i % 2 = x i % 2 := parity [a] x i

private theorem step (a : Edge G) (x : Field V) (i : V) :
    hit x a i = if i = a.dst then 2 * x a.src - x i else x i := rfl

private theorem commuteFour (a b : Edge G) (x : Field V) (t : V) :
    hit (hit x a) b t % 4 = hit (hit x b) a t % 4 := by
  have ca := hitParity a x b.src
  have cb := hitParity b x a.src
  rw [step b (hit x a),step a (hit x b),step a x t,step b x t]
  split <;> split <;> omega

theorem forgetOrderFour {w v : Word G} (ord : w.Perm v) (z : Field V) (t : V) :
    back w z t % 4 = back v z t % 4 := by
  induction ord generalizing t with
  | nil => rfl
  | cons e _ ih =>
    have dst := ih t
    have src := ih e.src
    rw [consBack,consBack,hit,hit]
    split <;> omega
  | swap a b w =>
    rw [consBack,consBack,consBack,consBack]
    exact commuteFour _ _ _ _
  | trans _ _ l r => exact (l t).trans (r t)

private theorem unchanged {i : V} (no : ∀ c : Edge G, c.src ≠ c.dst → c.dst ≠ i)
    (a : Edge G) (z : Field V) : hit z a i = z i := by
  by_cases eq : i = a.dst
  · have self : a.src = i := by
      by_cases p : a.src = a.dst
      · exact p.trans eq.symm
      · exact False.elim (no a p eq.symm)
    rw [hit,if_pos eq,self]
    omega
  · exact if_neg eq

private theorem writer {t : V} (h : FixedWriter G t) (b : Edge G) (here : b.dst = t)
    (ne : b.src ≠ t) (w : Word G) (z : Field V) : back w z b.src = z b.src := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [consBack,unchanged (i := b.src) (fun c n => (h b here ne c n).2),ih]

private theorem fixedStep {t : V} (h : FixedWriter G t)
    (a : Edge G) (w : Word G) (z : Field V) :
    back (a :: w) z t =
      if a.dst = t ∧ a.src ≠ t then 2 * z a.src - back w z t else back w z t := by
  rw [consBack,hit]
  by_cases eq : a.dst = t
  · rw [if_pos eq.symm]
    by_cases ne : a.src = t
    · rw [if_neg (fun p => p.2 ne),ne]
      omega
    · rw [if_pos ⟨eq,ne⟩,writer h a eq ne]
  · rw [if_neg (Ne.symm eq),if_neg (fun p => eq p.1)]

theorem forgetFixed {t : V} (h : FixedWriter G t) {w v : Word G}
    (ord : w.Perm v) (z : Field V) : back w z t = back v z t := by
  induction ord with
  | nil => rfl
  | cons e _ ih => rw [fixedStep h,fixedStep h,ih]
  | swap a b w =>
    rw [fixedStep h,fixedStep h a w,fixedStep h,fixedStep h b w]
    split
    · rename_i hb
      split
      · rename_i ha
        have eq := (h b hb.1 hb.2 a (fun p => ha.2 (p.trans ha.1))).1 ha.1
        rw [eq]
      · rfl
    · rfl
  | trans _ _ l r => exact l.trans r

/-- Assemble an ordering directly from finite counts. This spelling
keeps the proof free of classical choice. -/
theorem fromCounts {A : Type} [DecidableEq A] {w v : List A}
    (counts : ∀ a, w.count a = v.count a) : w.Perm v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact .nil
    | cons b v =>
      have h : 0 < (b :: v).count b := List.count_pos_iff.mpr (.head _)
      rw [← counts,List.count_nil] at h
      exact False.elim (Nat.lt_irrefl 0 h)
  | cons b w ih =>
    have mem : b ∈ v := List.count_pos_iff.mp (by
      rw [← counts]
      exact List.count_pos_iff.mpr (.head _))
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
    have p : (l ++ b :: r).Perm (b :: (l ++ r)) := List.perm_middle
    have rest (i : A) := (counts i).trans (p.count_eq i)
    refine (List.Perm.cons b (ih ?_)).trans p.symm
    intro i
    have e := rest i
    rw [List.count_cons,List.count_cons] at e
    exact Nat.add_right_cancel e

variable [DecidableEq (Edge G)]

theorem orderIff (t : V) (g : Int) :
    CountEnough G t g ↔ g ∣ 4 ∨ FixedWriter G t := by
  constructor
  · intro ok
    by_cases four : g ∣ 4
    · exact .inl four
    right
    intro b hb nb a na
    have swap (x : Field V) : g ∣ hit (hit x a) b t - hit (hit x b) a t := by
      have eq := ok [b,a] [a,b] (List.Perm.swap a b []).count_eq
        (back [b,a] x) (back [a,b] x) ((onto _ x).trans (onto _ x).symm)
      rw [Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact eq
    constructor
    · intro ha
      by_cases eq : a.src = b.src
      · exact eq
      · have nta : a.src ≠ t := fun p => na (p.trans ha.symm)
        have bad := swap (unit b.src)
        rw [step b (hit _ a),if_pos hb.symm,step a (hit _ b),if_pos ha.symm,
          step a _ b.src,if_neg (fun p => nb (p.trans ha)),step b _ a.src,
          if_neg (fun p => nta (p.trans hb)),step a _ t,if_pos ha.symm,
          step b _ t,if_pos hb.symm,unit,if_pos rfl,unit,if_neg eq] at bad
        have sub (u : Int) : 2*1-(2*0-u)-(2*0-(2*1-u)) = 4 := by omega
        rw [sub] at bad
        exact False.elim (four bad)
    · intro ha
      have nt : t ≠ a.dst := fun eq => nb (ha.symm.trans eq.symm)
      have bad := swap (unit a.src)
      have inc : b.src ≠ a.src := fun p => na (p.symm.trans ha.symm)
      rw [step b (hit _ a),if_pos hb.symm,step a (hit _ b),if_neg nt,
        step a _ b.src,if_pos ha.symm,step a _ t,if_neg nt,step b _ t,if_pos hb.symm,
        unit,if_pos rfl,unit,if_neg inc] at bad
      have sub (u : Int) : 2*(2*1-0)-u-(2*0-u) = 4 := by omega
      rw [sub] at bad
      exact four bad
  · intro h w v counts x y eq
    have ord := fromCounts counts
    have same : back w (run w x) t % g = back v (run w x) t % g := by
      rcases h with dvd|fixed
      · rw [← Int.emod_emod_of_dvd _ dvd,forgetOrderFour ord,Int.emod_emod_of_dvd _ dvd]
      · rw [forgetFixed fixed ord]
    rwa [undo,eq,undo] at same

#print axioms consBack
#print axioms forgetOrderFour
#print axioms forgetFixed
#print axioms fromCounts
#print axioms orderIff

end ContactOrder
