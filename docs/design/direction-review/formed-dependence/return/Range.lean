import Loop

/-! The distance here counts initial direct effects. It is not an input
to the evolution. The outer bound is sharp for a nonnegative initial
response. Intermediate distances can have cancellations. -/
namespace Return
open Matrix Finset
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def Route (B : Matrix I J ℝ) : Nat → I → I → Prop
  | 0, i, k => i = k
  | n+1, i, k => ∃ j, Route B n i j ∧ Acts B k j

variable {B : Matrix I J ℝ} {a b : Nat} {i k : I}

theorem cut_route :
    Route B (a+b) i k ↔ ∃ j, Route B a i j ∧ Route B b j k := by
  induction b generalizing k with
  | zero => simp [Route]
  | succ n ih =>
    change (∃ l, Route B (a+n) i l ∧ Acts B k l) ↔
      (∃ j, Route B a i j ∧ ∃ l, Route B n j l ∧ Acts B k l)
    simp only [ih]
    exact ⟨fun ⟨l,⟨j,h,g⟩,q⟩ => ⟨j,h,l,g,q⟩, fun ⟨j,h,l,g,q⟩ => ⟨l,⟨j,h,g⟩,q⟩⟩

def Beyond (B : Matrix I J ℝ) (d : Nat) (i k : I) : Prop :=
  ∀ m, m < d → ¬Route B m i k

def Front (B : Matrix I J ℝ) (d : Nat) (M : Matrix I I ℝ) : Prop :=
  ∀ i k, Beyond B d i k → 0 ≤ M i k ∧ (M i k ≠ 0 ↔ Route B d i k)

variable {A C : Matrix I I ℝ}

theorem Front.path (f : Front B a A) (p : A i k ≠ 0) :
    ∃ m, m ≤ a ∧ Route B m i k := by
  by_contra! h
  exact h a le_rfl ((f i k (fun m l => h m l.le)).2.mp p)

/-- At the first possible distance, every contributing factor must itself
be at its first possible distance. Thus no signed contributions cancel. -/
theorem Front.product (f : Front B a A) (g : Front B b C) : Front B (a+b) (A*C) := by
  intro i k off
  have left {j : I} {n : Nat} (u : n ≤ b) (p : Route B n j k) : Beyond B a i j :=
    fun m l h => off (m+n) (by omega) (cut_route.mpr ⟨j,h,p⟩)
  have right {j : I} {m : Nat} (u : m ≤ a) (p : Route B m i j) : Beyond B b j k :=
    fun n l h => off (m+n) (by omega) (cut_route.mpr ⟨j,p,h⟩)
  have term (j : I) (p : A i j * C j k ≠ 0) :
      0 < A i j * C j k ∧ Route B (a+b) i k := by
    have x : A i j ≠ 0 := left_ne_zero_of_mul p
    have y : C j k ≠ 0 := right_ne_zero_of_mul p
    obtain ⟨m,u,r⟩ := f.path x
    obtain ⟨n,v,s⟩ := g.path y
    have h := f i j (left v s)
    have l := g j k (right u r)
    exact ⟨mul_pos (lt_of_le_of_ne h.1 x.symm) (lt_of_le_of_ne l.1 y.symm),
      cut_route.mpr ⟨j,h.2.mp x,l.2.mp y⟩⟩
  have nonneg (j : I) (_ : j ∈ univ) : 0 ≤ A i j * C j k := by
    by_cases p : A i j * C j k = 0
    · exact p.ge
    · exact (term j p).1.le
  rw [Matrix.mul_apply]
  refine ⟨sum_nonneg nonneg,?_,?_⟩
  · intro nz
    by_contra no
    exact nz (sum_eq_zero fun j _ => by by_contra p; exact no (term j p).2)
  · intro way
    obtain ⟨j,r,s⟩ := cut_route.mp way
    have x := (f i j (left le_rfl s)).2.mpr r
    have y := (g j k (right le_rfl r)).2.mpr s
    exact (sum_pos' nonneg ⟨j,mem_univ j,(term j (mul_ne_zero x y)).1⟩).ne'

theorem Front.negative {H : Matrix I J ℝ} (f : Front B a (response H))
    (pos : 0 < a) : Front B a (-correct H) := by
  intro i k h
  have ne : i ≠ k := h 0 pos
  have e : (-correct H) i k = response H i k / 2 := by
    simp only [correct,Matrix.neg_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,if_neg ne]
    ring
  rw [e]
  exact ⟨div_nonneg (f i k h).1 (by norm_num),
    ⟨fun nz => (f i k h).2.mp (fun z => nz (by rw [z,zero_div])),
      fun p => div_ne_zero ((f i k h).2.mpr p) (by norm_num)⟩⟩

theorem initial_front (nonneg : ∀ i k, 0 ≤ response B i k) : Front B 1 (response B) := by
  intro i k h
  have ne : i ≠ k := h 0 (by decide)
  exact ⟨nonneg i k,by simpa [Route] using (acts_iff B ne).symm⟩

theorem front {H : Matrix I J ℝ} (base : Front B 1 (response H)) (n : Nat) :
    Front B (3^n) (response (update^[n] H)) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    have m := ih.negative (by exact pow_pos (by decide) _)
    have e := (m.product ih).product m
    rw [Function.iterate_succ_apply',closes,pow_succ,
      show 3^n * 3 = 3^n + 3^n + 3^n by omega]
    simpa only [neg_mul,mul_neg,neg_neg] using e

/-- No earlier round can have a direct effect at this exact initial distance. -/
theorem arrival {H : Matrix I J ℝ} (base : Front B 1 (response H)) (n : Nat)
    (off : Beyond B (3^n) i k) (way : Route B (3^n) i k) :
    Acts (update^[n] H) k i ∧ ∀ m < n, ¬Acts (update^[m] H) k i := by
  have ne : i ≠ k := off 0 (pow_pos (by decide) _)
  refine ⟨(acts_iff _ ne).mpr (((front base n) i k off).2.mpr way),?_⟩
  intro m lt on
  obtain ⟨l,u,p⟩ := (front base m).path ((acts_iff _ ne).mp on)
  exact off l (u.trans_lt (Nat.pow_lt_pow_right (by decide) lt)) p

end Return
