import EffectLevels

/-!
A field of integers, with no privileged site. At a contact i → j the
value at j is reflected about the present value at i. The pivot is not
an externally supplied translation. A site, time budget and resolution
are chosen only when comparing the consequences of two initial fields.
-/
namespace Contact
open Dao.Core.Continuation EffectLevels
variable {V : Type} {G : V → V → Prop}

structure Edge (G : V → V → Prop) where
  src : V
  dst : V
  permitted : G src dst

inductive Path (G : V → V → Prop) : V → V → Nat → Prop where
  | here (v : V) : Path G v v 0
  | cons {i j t : V} {n : Nat} : G i j → Path G j t n → Path G i t (n+1)

variable [DecidableEq V]

def hit (x : V → Int) (e : Edge G) (v : V) : Int :=
  if v = e.dst then 2 * x e.src - x v else x v

def see (m : Int) (t : V) (q : Int) (x : V → Int) : Prop := x t % m = q

def within (G : V → V → Prop) (m : Int) (t : V) (n : Nat) (x y : V → Int) : Prop :=
  ∀ w : List (Edge G), w.length ≤ n →
    w.foldl hit x t % m = w.foldl hit y t % m

def along (G : V → V → Prop) (m : Int) (t : V) (n : Nat) (x y : V → Int) : Prop :=
  ∀ i k, Path G i t k → k ≤ n → m ∣ (2:Int)^k * (x i - y i)

variable {m : Int} {t : V} {n : Nat} {x y : V → Int}

private theorem update (e : Edge G) (k : Nat) (x y : V → Int) :
    (2:Int)^k * (hit x e e.dst - hit y e e.dst) =
    2^(k+1) * (x e.src - y e.src) - 2^k * (x e.dst - y e.dst) := by
  simp only [hit, if_true, Int.pow_succ, Int.mul_assoc, ← Int.mul_sub]
  exact congrArg ((2:Int)^k * ·) (by omega)

private theorem pull {i : V} {k : Nat} (p : Path G i t k) :
    ∀ {n : Nat} {x y : V → Int}, within G m t n x y → k ≤ n →
      m ∣ (2:Int)^k * (x i - y i) := by
  induction p with
  | here t =>
    intro n x y h _
    rw [Int.pow_zero, Int.one_mul, Int.dvd_iff_emod_eq_zero,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact h [] (Nat.zero_le _)
  | @cons i j t k a _ ih =>
    intro n x y h le
    let e : Edge G := ⟨i,j,a⟩
    have next : within G m t k (hit x e) (hit y e) :=
      fun w hw => h (e :: w) (Nat.le_trans (Nat.succ_le_succ hw) le)
    have post := ih next (Nat.le_refl _)
    have pre := ih h (Nat.le_trans (Nat.le_succ _) le)
    change m ∣ (2:Int)^k * (hit x e e.dst - hit y e e.dst) at post
    rw [update] at post
    have both := Int.dvd_add post pre
    change m ∣ (2:Int)^(k+1) * (x i - y i) - 2^k * (x j - y j) +
      2^k * (x j - y j) at both
    rwa [Int.sub_add_cancel] at both

private theorem push (h : along G m t (n+1) x y) (e : Edge G) :
    along G m t n (hit x e) (hit y e) := by
  intro i k p le
  have pre := h i k p (Nat.le.step le)
  by_cases eq : i = e.dst
  · subst i
    rw [update]
    exact Int.dvd_sub (h _ _ (.cons e.permitted p) (Nat.succ_le_succ le)) pre
  · simpa only [hit, if_neg eq] using pre

/-- Full characterization including interference from changes at multiple
sites. In the forward direction both omitting and using a contact matter. -/
theorem criterion : within G m t n x y ↔ along G m t n x y := by
  refine ⟨fun h _ _ p le => pull p h le, ?_⟩
  intro h w
  induction w generalizing x y n with
  | nil =>
    intro _
    have e := h t 0 (.here t) (Nat.zero_le _)
    rwa [Int.pow_zero, Int.one_mul, Int.dvd_iff_emod_eq_zero,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero] at e
  | cons a w ih =>
    intro le
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ n => exact ih (push h a) (Nat.le_of_succ_le_succ le)

/-- The layers defined by iterating a comparison of procedures coincide
exactly with the distinctions that survive k directed contacts. -/
theorem levels : within G m t n x y ↔
    ∀ i k, Path G i t k → k ≤ n → level walk (readMod m) k (x i) (y i) := by
  simp only [criterion, along, doubling]

/-- The unlimited-time version uses precisely the existing continuation test. -/
theorem forever :
    Same (hit (G := G)) (see m t) x y ↔
    ∀ i k, Path G i t k → level walk (readMod m) k (x i) (y i) := by
  constructor
  · intro h i k p
    have ok : within G m t k x y := fun w _ =>
      (h (w,w.foldl hit y t % m)).mpr rfl
    exact levels.mp ok i k p (Nat.le_refl _)
  · rintro h ⟨w,q⟩
    have ok : within G m t w.length x y := levels.mpr fun i k p _ => h i k p
    simp only [after, see, ok w (Nat.le_refl _)]

#print axioms criterion
#print axioms levels
#print axioms forever
end Contact
