import Dao.Core.Unfolding

/-!
Local redistribution with finite send lists on an arbitrary site type `V`.
Each site fires when its stock reaches `threshold`, deducting `threshold` and
sending a fixed multiset of nonnegative integer shares to other sites.
-/

namespace Redistribution
open Dao.Core.Unfolding

structure Law (V : Type) where
  threshold : V → Nat
  send : V → List V
  positive : ∀ p, 0 < threshold p
  bounded : ∀ p, (send p).length ≤ threshold p
  other : ∀ p, p ∉ send p

abbrev Field (V : Type) := V → Int

variable {V : Type} [DecidableEq V]

def Ready (L : Law V) (s : Field V) (p : V) : Prop :=
  (L.threshold p : Int) ≤ s p

def fire (L : Law V) (s : Field V) (p : V) : Field V :=
  fun q => s q + ((L.send p).count q : Int) - (if q = p then (L.threshold p : Int) else 0)

def process (L : Law V) : Process (Field V) V where
  step s p t := Ready L s p ∧ t = fire L s p

/-- Total nonnegative deliveries received at site `p` across the firings in `w`. -/
def received (L : Law V) : List V → V → Nat
  | [], _ => 0
  | x :: xs, p => (L.send x).count p + received L xs p

theorem received_erase_of_mem (L : Law V) {v : List V} {x : V} (hx : x ∈ v) (p : V) :
    received L v p = (L.send x).count p + received L (v.erase x) p := by
  induction v with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy
      simp [received]
    · have hmem : x ∈ ys := by
        cases hx with
        | head => exact absurd rfl hxy
        | tail _ h => exact h
      have hbeq : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, received]
      rw [ih hmem]
      omega

theorem received_mono (L : Law V) {w v : List V} (le : ∀ q, w.count q ≤ v.count q) (p : V) :
    received L w p ≤ received L v p := by
  induction w generalizing v with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hpos : 0 < v.count x := by
      have hx := le x
      rw [List.count_cons_self] at hx
      omega
    have hmem : x ∈ v := List.count_pos_iff.mp hpos
    have hsub : ∀ q, xs.count q ≤ (v.erase x).count q := by
      intro q
      have hq := le q
      by_cases hqx : q = x
      · subst hqx
        rw [List.count_cons_self] at hq
        rw [List.count_erase_self]
        omega
      · have hne : x ≠ q := fun h => hqx h.symm
        rw [List.count_cons_of_ne hne] at hq
        rw [List.count_erase_of_ne hqx]
        exact hq
    have hrec := ih hsub
    rw [received, received_erase_of_mem L hmem p]
    omega

/-- Exact site-wise stock accounting along any legal trace. -/
theorem account {L : Law V} {s t : Field V} {w : List V}
    (h : Trace (process L) s w t) (p : V) :
    t p = s p + (received L w p : Int) - (w.count p : Int) * (L.threshold p : Int) := by
  induction h with
  | nil =>
    simp [received]
  | @cons x m y a as step _ ih =>
    obtain ⟨_, rfl⟩ := step
    rw [ih]
    unfold fire
    simp only [received]
    by_cases hpa : p = a
    · subst hpa
      rw [List.count_cons_self]
      have hcast : ((as.count p + 1 : Nat) : Int) = (as.count p : Int) + 1 := by omega
      have hmul : ((as.count p + 1 : Nat) : Int) * (L.threshold p : Int) =
          (as.count p : Int) * (L.threshold p : Int) + (L.threshold p : Int) := by
        rw [hcast, Int.add_mul, Int.one_mul]
      simp only [↓reduceIte]
      omega
    · have hap : a ≠ p := fun h => hpa h.symm
      rw [List.count_cons_of_ne hap]
      simp only [hpa, ↓reduceIte]
      omega

/-- Fixing the site and its own firing count, firing no fewer times elsewhere
yields no less stock at that site. -/
theorem stock_mono {L : Law V} {s t u : Field V} {w v : List V}
    (h : Trace (process L) s w t) (g : Trace (process L) s v u)
    (p : V) (eq : w.count p = v.count p) (le : ∀ q, w.count q ≤ v.count q) :
    t p ≤ u p := by
  rw [account h p, account g p, eq]
  have hrec : received L w p ≤ received L v p := received_mono L le p
  omega

/-- Equal firing counts determine the resulting stock pointwise at every site. -/
theorem stock_eq_of_count_eq {L : Law V} {s t u : Field V} {w v : List V}
    (h : Trace (process L) s w t) (g : Trace (process L) s v u)
    (eq : ∀ q, w.count q = v.count q) (p : V) :
    t p = u p :=
  Int.le_antisymm
    (stock_mono h g p (eq p) (fun q => Nat.le_of_eq (eq q)))
    (stock_mono g h p (eq p).symm (fun q => Nat.le_of_eq (eq q).symm))

theorem ready_mono {L : Law V} {s t u : Field V} {w v : List V}
    (h : Trace (process L) s w t) (g : Trace (process L) s v u)
    (p : V) (eq : w.count p = v.count p) (le : ∀ q, w.count q ≤ v.count q) :
    Ready L t p → Ready L u p :=
  fun hr => Int.le_trans hr (stock_mono h g p eq le)

theorem ready_iff_of_count_eq {L : Law V} {s t u : Field V} {w v : List V}
    (h : Trace (process L) s w t) (g : Trace (process L) s v u)
    (eq : ∀ q, w.count q = v.count q) (p : V) :
    Ready L t p ↔ Ready L u p :=
  ⟨ready_mono h g p (eq p) (fun q => Nat.le_of_eq (eq q)),
   ready_mono g h p (eq p).symm (fun q => Nat.le_of_eq (eq q).symm)⟩

theorem enabled_iff_ready {L : Law V} {s : Field V} {p : V} :
    Enabled (process L) s p ↔ Ready L s p :=
  ⟨fun ⟨_, hr, _⟩ => hr, fun hr => ⟨fire L s p, hr, rfl⟩⟩

theorem count_snoc (w : List V) (a p : V) :
    (w ++ [a]).count p = w.count p + if a = p then 1 else 0 := by
  rw [List.count_append]
  by_cases h : a = p
  · subst h
    simp
  · simp [h]

/-- Any two legal prefixes from the same initial field can be completed from the end
of the first to a legal trace whose site counts are the pointwise maximum. -/
theorem complete_max {L : Law V} {s t u : Field V} {w v : List V}
    (h : Trace (process L) s w t) (g : Trace (process L) s v u) :
    ∃ z r, Trace (process L) t z r ∧ ∀ p, (w ++ z).count p = max (w.count p) (v.count p) := by
  rw [← List.reverse_reverse v] at g ⊢
  generalize v.reverse = rv at g ⊢
  induction rv generalizing u with
  | nil =>
    refine ⟨[], t, .nil t, ?_⟩
    intro p
    simp
  | cons a rv ih =>
    rw [List.reverse_cons] at g ⊢
    obtain ⟨m, hg', hlast⟩ := traceAppendIff.mp g
    obtain ⟨hready, _⟩ := traceSingletonIff.mp hlast
    obtain ⟨z', r', hz', hcnt⟩ := ih hg'
    by_cases hlt : rv.reverse.count a < w.count a
    · refine ⟨z', r', hz', ?_⟩
      intro p
      rw [hcnt p, count_snoc]
      by_cases hap : a = p
      · subst hap
        simp only [↓reduceIte]
        omega
      · simp only [hap, ↓reduceIte]
        omega
    · have hwz' : Trace (process L) s (w ++ z') r' :=
        traceAppendIff.mpr ⟨t, h, hz'⟩
      have heq_a : rv.reverse.count a = (w ++ z').count a := by
        rw [hcnt a]
        omega
      have hle_all : ∀ q, rv.reverse.count q ≤ (w ++ z').count q := by
        intro q
        rw [hcnt q]
        exact Nat.le_max_right _ _
      have hready' : Ready L r' a :=
        ready_mono hg' hwz' a heq_a hle_all hready
      have hz : Trace (process L) t (z' ++ [a]) (fire L r' a) :=
        traceAppendIff.mpr ⟨r', hz', traceSingletonIff.mpr ⟨hready', rfl⟩⟩
      refine ⟨z' ++ [a], fire L r' a, hz, ?_⟩
      intro p
      rw [← List.append_assoc, count_snoc, count_snoc, hcnt p]
      by_cases hap : a = p
      · subst hap
        simp only [↓reduceIte]
        omega
      · simp only [hap, ↓reduceIte]
        omega

end Redistribution
