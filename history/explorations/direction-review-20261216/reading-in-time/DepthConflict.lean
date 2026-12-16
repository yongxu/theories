import LastRecipient

/-! A label computed from the row size alone must separate every pair
of admitted positive lengths. The witness uses just one total and one site. -/
set_option autoImplicit false
namespace InTime.WhoActs
open Division

def stride (g : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => stride g n * (1 - level g n)

theorem dividesOwn (g : ℤ) (n : ℕ) : stride g n ∣ level g n := by
  induction n with
  | zero => exact one_dvd _
  | succ n ih =>
    rw [stride, level]
    apply mul_dvd_mul ih
    rw [show 1 - level g n = -(level g n - 1) by ring, neg_dvd, sq]
    exact dvd_mul_right ..

theorem dividesLater (g : ℤ) {n m : ℕ} (le : n ≤ m) : stride g n ∣ level g m := by
  induction m, le using Nat.le_induction with
  | base => exact dividesOwn ..
  | succ m _ ih => rw [level]; exact dvd_mul_of_dvd_left ih _

variable {I K : Type} [Fintype K] [DecidableEq I] {V X : Type*}
  {s : Stock I K} {i j : I}

def repeated (i j : I) : ℕ → Plan I
  | 0 => []
  | n+1 => repeated i j n ++ [(i,j)]

omit [DecidableEq I] in
theorem repeats (i j : I) (n : ℕ) :
    (repeated i j n).length = n ∧ internalTo i j (repeated i j n) := by
  induction n with
  | zero => simp [repeated, internalTo]
  | succ n ih =>
    refine ⟨by simp [repeated, ih.1], ?_⟩
    intro p mem
    rcases List.mem_append.mp mem with h | h
    · exact ih.2 p h
    · exact .inl (List.mem_singleton.mp h)

theorem sentOnly (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 4 ≤ gain (s i) (s j)) (v : Values I) (n : ℕ) :
    exchange s v (repeated i j n) i = v i * stride (gain (s i) (s j)) n := by
  induction n with
  | zero => simp [repeated, exchange, stride]
  | succ n ih =>
    have h := (along ne opp big v _ (repeats i j n).2).2.2.1
    rw [(repeats i j n).1] at h
    rw [repeated, (atLast s v _ i j).2.1, pass, if_pos rfl, h, ih, stride]
    ring

def distinguishesDepth (window : ℕ → Prop) (g : ℤ) (tag : ℤ → V) :=
  ∀ {n m}, window n → window m → tag (level g (n+1)) = tag (level g (m+1)) → n = m

variable {window : ℕ → Prop}

/-- Short path: i sends n+1 times. Long path: i starts at zero,
sends m times, receives once. The final value at i is identical.
Even the history with total +1 on its own forces distinct labels. -/
theorem sameNumber (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 4 ≤ gain (s i) (s j)) {tag : ℤ → V}
    {l r : V × ℤ → Option X} {P : X → Prop}
    (each : ∀ z : ℤ, ∃ v : Values I, v i = z ∧ v i + v j = 1 ∧
      lastWord window tag s v i j P l r ∧ lastWord window tag s v j i P r l)
    {n m : ℕ} (hn : window n) (hm : window m) (lt : n < m) :
    tag (level (gain (s i) (s j)) (n+1)) ≠ tag (level (gain (s i) (s j)) (m+1)) := by
  let g := gain (s i) (s j)
  obtain ⟨z, hz⟩ := dividesLater g (n := n+1) (m := m) lt
  obtain ⟨v, hi, _, left, _⟩ := each z
  obtain ⟨w, zero, one, _, right⟩ := each 0
  have short := (left _ (repeats i j n).2 (by rwa [(repeats i j n).1])).2.1
  have back : internalTo j i (repeated i j m) :=
    fun p mem => ((repeats i j m).2 p mem).symm
  obtain ⟨x, long, _⟩ := (right _ back (by rwa [(repeats i j m).1])).2.2
  have e := (terminalViews ne opp big tag v _ (repeats i j n).2).2.1
  have rev : ∀ k, s j k + s i k = 0 := fun k => (add_comm ..).trans (opp k)
  have u := (terminalViews ne.symm rev (by rw [swap]; exact big) tag w _ back).2.2
  have sum := (along ne opp big w _ (repeats i j m).2).2.2.2
  rw [one, sentOnly ne opp big, zero, zero_mul, zero_add] at sum
  rw [(repeats i j n).1, sentOnly ne opp big, hi] at e
  rw [(repeats i j m).1, swap (s j) (s i), sum, add_comm (w j), one] at u
  have leftVal : -(z * stride g n * (level g n - 1)) = level g m := by
    rw [hz, stride]
    ring
  have rightVal : 1 + 1 * (level g m - 1) = level g m := by ring
  dsimp only [g] at leftVal rightVal
  intro equal
  rw [e, leftVal, equal] at short
  rw [u, rightVal] at long
  rw [short] at long
  contradiction

theorem labelsNeeded (ne : i ≠ j) (opp : ∀ k, s i k + s j k = 0)
    (big : 4 ≤ gain (s i) (s j)) {tag : ℤ → V}
    {l r : V × ℤ → Option X} {P : X → Prop}
    (each : ∀ z : ℤ, ∃ v : Values I, v i = z ∧ v i + v j = 1 ∧
      lastWord window tag s v i j P l r ∧ lastWord window tag s v j i P r l) :
    distinguishesDepth window (gain (s i) (s j)) tag := by
  intro n m hn hm eq
  rcases lt_trichotomy n m with h | h | h
  · exact (sameNumber ne opp big each hn hm h eq).elim
  · exact h
  · exact (sameNumber ne opp big each hm hn h eq.symm).elim

theorem labelsEnough {g : ℤ} {tag : ℤ → V} (h : distinguishesDepth window g tag) :
    ∃ decode, recovers window g tag decode := by
  classical
  let found (x : V) := ∃ n, window n ∧ tag (level g (n+1)) = x
  refine ⟨fun x => if ok : found x then level g (Classical.choose ok) else 0, ?_⟩
  intro n hn
  have ok : found (tag (level g (n+1))) := ⟨n, hn, rfl⟩
  simp only [dif_pos ok]
  exact congrArg (level g) (h (Classical.choose_spec ok).1 hn (Classical.choose_spec ok).2)

end InTime.WhoActs
