import LastContact

/-! A separate divisor at each occurrence. This inductive invariant
works for arbitrary integers and for either update policy. -/
namespace Division
variable {I K : Type} [Fintype K]

def Scale (s : Stock I K) (w : Values I) :=
  ∀ i j, w j ∣ w i * gain (s i) (s j)

variable {s : Stock I K} {w : Values I} {i j m b : I}

theorem Scale.move (h : Scale s w) {x : ℤ} (e : w i ∣ x) (j : I) :
    w j ∣ x * gain (s i) (s j) := by
  obtain ⟨q,rfl⟩ := e
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left (h i j) _

variable [DecidableEq I]

theorem Scale.retain (h : Scale s w) (m b : I) : Scale (Division.retain s m b) w := by
  intro i j
  by_cases eq : i = j
  · subst i; exact dvd_mul_right _ _
  by_cases e : j = b
  · subst j
    rw [change _ eq,mul_add,← mul_assoc]
    exact dvd_add (h i b) (h.move (h i m) b)
  by_cases f : i = b
  · subst i
    rw [swap,change _ (Ne.symm eq),swap (s j) (s b),swap (s j) (s m),
      swap (s m) (s b),mul_comm (gain (s m) (s j)),mul_add,← mul_assoc]
    exact dvd_add (h b j) (h.move (h b m) j)
  rw [untouched _ f,untouched _ e]
  exact h i j

omit [DecidableEq I] in
theorem Scale.rescale (h : Scale s w) (f : Values I) :
    Scale (fun i k => f i * s i k) w := by
  intro i j
  have e : gain (fun k => f i * s i k) (fun k => f j * s j k) =
      gain (s i) (s j) * (f i * f j) := by
    unfold gain
    rw [neg_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [e,← mul_assoc]
  exact dvd_mul_of_dvd_left (h i j) _

theorem Scale.pay (h : Scale s w) (ne : m ≠ b) : Scale (Division.pay s m b) w := by
  let f := fun i => if i = m then 1 - gain (s m) (s b) else 1
  have e : Division.pay s m b = fun i k => f i * Division.retain s m b i k := by
    funext i k
    by_cases z : i = m
    · subst i; simp [Division.pay,f,untouched s ne,sub_mul]
    · simp [Division.pay,f,z]
  rw [e]; exact (h.retain m b).rescale f

theorem Scale.sent (h : Scale s w) {v : Values I} (a : ∀ i, w i ∣ v i)
    (m b i : I) : w i ∣ send s v m b i := by
  rw [effect]
  split
  · next e => subst i; exact dvd_add (a _) (h.move (a m) b)
  · exact a i

theorem Scale.passed (h : Scale s w) {v : Values I} (a : ∀ i, w i ∣ v i)
    (m b i : I) : w i ∣ pass s v m b i := by
  rw [pass]
  split
  · next e => subst i; exact dvd_sub (a m) (dvd_mul_of_dvd_left (a m) _)
  · exact h.sent a m b i

theorem Scale.kept (h : Scale s w) {v : Values I} (a : ∀ i, w i ∣ v i)
    (L : Plan I) (i : I) : w i ∣ play s v L i := by
  induction L generalizing s v with
  | nil => exact a i
  | cons pair L ih =>
    obtain ⟨m,b⟩ := pair
    exact ih (h.retain m b) (h.sent a m b)

theorem Scale.paid (h : Scale s w) {v : Values I} (a : ∀ i, w i ∣ v i)
    {L : Plan I} (ok : Allowed s L) (i : I) : w i ∣ exchange s v L i := by
  induction L generalizing s v with
  | nil => exact a i
  | cons pair L ih =>
    obtain ⟨m,b⟩ := pair
    exact ih (h.pay ok.1.1) (h.passed a m b) ok.2

theorem Barrier.paid {a : I} {d : ℤ} (wall : Barrier s (fun _ => True) a b d)
    {L : Plan I} (ok : Allowed s L) : d ∣ exchange s (spike a 1) L b := by
  classical
  obtain ⟨side,left,right,cross⟩ := wall
  let w : Values I := fun i => if side i then 1 else d
  have h : Scale s w := by
    intro i j
    by_cases x : side j
    · simp [w,x]
    by_cases y : side i
    · by_cases z : gain (s i) (s j) = 0
      · simp [w,z]
      have e := cross i j y x ⟨trivial,trivial,fun eq => x (eq ▸ y),z⟩
      simpa [w,x,y] using e
    simp [w,x,y]
  have init (i : I) : w i ∣ spike a 1 i := by
    by_cases e : i = a
    · subst i; simp [w,left]
    simp [spike,e]
  simpa [w,right] using h.paid init ok b

end Division
