import Scope

/-!
An attempted contact may initially do nothing. Which earlier rearrangements
can give it a detectable effect after other sites have left? Compare the two
runs on every *common* later history, allowing the later graph to differ
from the graph available for preparation.
-/
namespace Contact
open EffectLevels

variable {V : Type} [DecidableEq V] {G H K : V → V → Prop}
  {q : View V} {e : Edge K} {n : Nat} {x : V → Int}

theorem afterHit : alike H q (hit x e) x ↔
    ∀ t, q.sites t → ∀ l, Path H e.dst t l → l ≤ q.time →
      (2:Int)^(l+1) * x e.src % q.modulus = 2^(l+1) * x e.dst % q.modulus := by
  have eq : hit x e e.dst - x e.dst = 2*(x e.src-x e.dst) := by
    simp only [hit, if_true]
    omega
  have single : alike H q (hit x e) x ↔ silent H q e.dst (hit x e e.dst - x e.dst) := by
    rw [pointwise]
    refine ⟨fun h => h e.dst, ?_⟩
    intro h i
    by_cases a : i = e.dst
    · subst i; exact h
    · intro t _ k _ _
      simp only [hit, if_neg a, Int.sub_self, Int.mul_zero, Int.dvd_zero]
  rw [single, eq]
  simp only [silent, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    ← Int.mul_sub, Int.pow_succ, Int.mul_assoc]

private theorem constant (w : List (Edge G)) (a : Int) :
    w.foldl hit (fun _ => a) = (fun _ => a) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    have u : hit (fun _ => a) e = (fun _ => a) := by
      funext i
      simp only [hit, show 2*a-a = a by omega, ite_self]
    rw [List.foldl_cons,u,ih]

private theorem linear (w : List (Edge G)) (a : Int) (z : V → Int) :
    w.foldl hit (fun i => a*z i) = (fun i => a * w.foldl hit z i) := by
  induction w generalizing z with
  | nil => rfl
  | cons e w ih =>
    have u : hit (fun i => a*z i) e = (fun i => a * hit z e i) := by
      funext i
      by_cases b : i = e.dst
      · simp only [hit, if_pos b, Int.mul_sub, Int.mul_left_comm a 2]
      · simp only [hit, if_neg b]
    rw [List.foldl_cons, u, ih, List.foldl_cons]

/-- Two distinct sites cannot silently change together if every intermediate
state must keep them equal: an elementary update writes at most one site. -/
private theorem anchored {a b : V} (ne : a ≠ b) (f : Int → Int)
    (w : List (Edge G)) (z : V → Int)
    (h : ∀ u : List (Edge G), u.length ≤ w.length →
      f (u.foldl hit z a) = f (u.foldl hit z b)) :
    f (w.foldl hit z a) = f (z a) ∧ f (w.foldl hit z b) = f (z a) := by
  induction w generalizing z with
  | nil => exact ⟨rfl, (h [] (by exact Nat.le_refl _)).symm⟩
  | cons g w ih =>
    have next := ih (hit z g) (fun u le => h (g :: u) (Nat.succ_le_succ le))
    have first : f (hit z g a) = f (z a) := by
      by_cases eg : a = g.dst
      · have eb : b ≠ g.dst := fun hb => ne (eg.trans hb.symm)
        have same : f (hit z g a) = f (hit z g b) :=
          h [g] (Nat.succ_le_succ (Nat.zero_le _))
        have keep : hit z g b = z b := if_neg eb
        rw [same, keep]
        exact (h [] (Nat.zero_le _)).symm
      · rw [show hit z g a = z a from if_neg eg]
    exact ⟨next.1.trans first, next.2.trans first⟩

private theorem toBase {a b : V} (ne : a ≠ b) (c m : Int) :
    (∀ w : List (Edge G), w.length ≤ n →
      c * w.foldl hit x a % m = c * w.foldl hit x b % m) ↔
    ∀ j, (j = a ∨ j = b) →
      within G m j n (fun i => c*x i) (fun _ => c*x a) := by
  constructor
  · intro h j hj w le
    rw [linear, constant]
    have pair := anchored ne (fun v => c*v%m) w x
      (fun u len => h u (Nat.le_trans len le))
    rcases hj with rfl|rfl
    · exact pair.1
    · exact pair.2
  · intro h w le
    have l := h a (.inl rfl) w le
    have r := h b (.inr rfl) w le
    rw [linear, constant] at l r
    exact l.trans r.symm

/-- No preparation of length at most n gives e an observable effect
precisely when every allowed combination of incoming and outgoing
paths leaves the upstream value equivalent to the initial source
value at the corresponding comparison level. The starting field is fixed on both sides. -/
theorem formation (ne : e.src ≠ e.dst) :
    (∀ w : List (Edge G), w.length ≤ n →
      alike H q (hit (w.foldl hit x) e) (w.foldl hit x)) ↔
    ∀ t, q.sites t → ∀ l, Path H e.dst t l → l ≤ q.time →
      ∀ j, (j = e.src ∨ j = e.dst) →
        ∀ i k, Path G i j k → k ≤ n →
          level walk (readMod q.modulus) (k+(l+1)) (x i) (x e.src) := by
  constructor
  · intro h t ht l p le j endpt i k path len
    have pair := (toBase (G:=G) (x:=x) (n:=n) ne ((2:Int)^(l+1)) q.modulus).mp
      (fun w hw => afterHit.mp (h w hw) t ht l p le)
    have d := criterion.mp (pair j endpt) i k path len
    rw [doubling, Int.pow_add, Int.mul_assoc, Int.mul_sub ((2:Int)^(l+1))]
    exact d
  · intro h w hw
    apply afterHit.mpr
    intro t ht l p le
    apply (toBase (G:=G) (x:=x) (n:=n) ne ((2:Int)^(l+1)) q.modulus).mpr _ w hw
    intro j endpt
    apply criterion.mpr
    intro i k path len
    have d := h t ht l p le j endpt i k path len
    rw [doubling, Int.pow_add, Int.mul_assoc, Int.mul_sub ((2:Int)^(l+1))] at d
    exact d

#print axioms afterHit
#print axioms formation
end Contact
