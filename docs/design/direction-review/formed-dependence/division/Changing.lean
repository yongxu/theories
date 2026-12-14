import Retention

/-! Transfer and retention in the same event. Every later contact
is checked in the stock produced by its actual prefix. -/
namespace Division
variable {I K : Type} [Fintype K] [DecidableEq I]

def Active (s : Stock I K) (live : I → Prop) : Plan I → Prop
  | [] => True
  | (m,b)::L => Use s live m b ∧ Active (retain s m b) live L

def play (s : Stock I K) (v : Values I) : Plan I → Values I
  | [] => v
  | (m,b)::L => play (retain s m b) (send s v m b) L

def influence (s : Stock I K) (L : Plan I) (a b : I) := play s (spike a 1) L b

def Correct (s : Stock I K) (live : I → Prop) (a b : I) (delta : ℤ) :=
  ∃ L, Active s live L ∧ influence s L a b ∣ delta

variable {s : Stock I K} {live side : I → Prop} {a b m : I} {d : ℤ} {L : Plan I}

theorem actual (v : Values I) (x : ℤ) :
    play s (adjust v a x) L b = play s v L b + x * influence s L a b := by
  have aux (w : Values I) : play s (fun k => v k + x * w k) L b =
      play s v L b + x * play s w L b := by
    induction L generalizing s v w with
    | nil => rfl
    | cons pair L ih =>
      obtain ⟨i,j⟩ := pair
      have e : send s (fun k => v k + x * w k) i j =
          fun k => send s v i j k + x * send s w i j k := by
        funext k
        simp only [effect]
        split <;> ring
      rw [play,e,ih]; rfl
  have e : adjust v a x = fun k => v k + x * spike a 1 k := by
    funext k; simp [adjust,spike]
  rw [e,aux]; rfl

theorem correct_iff (v : Values I) (delta : ℤ) :
    Correct s live a b delta ↔
      ∃ L x, Active s live L ∧ play s (adjust v a x) L b = play s v L b + delta := by
  constructor
  · rintro ⟨L,ok,x,rfl⟩
    exact ⟨L,x,ok,by rw [actual,mul_comm x]⟩
  · rintro ⟨L,x,ok,h⟩
    rw [actual,add_right_inj,mul_comm] at h
    exact ⟨L,ok,x,h.symm⟩

def Blocks (s : Stock I K) (live side : I → Prop) (d : ℤ) :=
  ∀ i j, side i → ¬side j → live i → live j → d ∣ gain (s i) (s j)

theorem Blocks.keep (h : Blocks s live side d) (on : Use s live m b) :
    Blocks (retain s m b) live side d := by
  intro i j u v l r
  have ne : i ≠ j := by rintro rfl; exact v u
  by_cases e : j = b
  · subst j
    rw [change s ne]
    apply dvd_add (h _ _ u v l r)
    by_cases w : side m
    · exact dvd_mul_of_dvd_right (h _ _ w v on.1 r) _
    · exact dvd_mul_of_dvd_left (h _ _ u w l on.1) _
  by_cases f : i = b
  · subst i
    rw [swap,change s ne.symm,swap (s j) (s b),swap (s j) (s m),swap (s m) (s b)]
    apply dvd_add (h _ _ u v l r)
    by_cases w : side m
    · exact dvd_mul_of_dvd_left (h _ _ w v on.1 r) _
    · exact dvd_mul_of_dvd_right (h _ _ u w l on.1) _
  rw [untouched _ f,untouched _ e]
  exact h _ _ u v l r

theorem Barrier.changing (wall : Barrier s live a b d) (ok : Active s live L) :
    d ∣ influence s L a b := by
  obtain ⟨side,start,stop,cross⟩ := wall
  have h : Blocks s live side d := by
    intro i j u v l r
    by_cases z : gain (s i) (s j) = 0
    · rw [z]; exact dvd_zero _
    exact cross i j u v ⟨l,r,fun e => v (e ▸ u),z⟩
  have aux (v : Values I) (p : ∀ i, ¬side i → d ∣ v i) : d ∣ play s v L b := by
    clear cross
    induction L generalizing s v with
    | nil => exact p b stop
    | cons pair L ih =>
      obtain ⟨i,j⟩ := pair
      rw [Active] at ok
      rw [play]
      apply ih ok.2 (h.keep ok.1)
      intro k n
      rw [effect]
      split
      · next e =>
        subst k
        apply dvd_add (p _ n)
        by_cases m : side i
        · exact dvd_mul_of_dvd_right (h _ _ m n ok.1.1 ok.1.2.1) _
        · exact dvd_mul_of_dvd_left (p i m) _
      · exact p _ n
  apply aux (spike a 1)
  intro i n
  have ne : i ≠ a := by rintro rfl; exact n start
  simp [spike,ne]

theorem exact_two (ne : a ≠ b) (delta : ℤ) :
    Correct s (both a b) a b delta ↔ gain (s a) (s b) ∣ delta := by
  constructor
  · rintro ⟨L,ok,h⟩
    exact dvd_trans ((isolated s ne).changing ok) h
  intro h
  by_cases z : gain (s a) (s b) = 0
  · rw [z,zero_dvd_iff] at h
    exact ⟨[],trivial,by rw [h]; exact dvd_zero _⟩
  refine ⟨[(a,b)],⟨⟨Or.inl rfl,Or.inr rfl,ne,z⟩,trivial⟩,?_⟩
  change response s [(a,b)] a b ∣ delta
  rwa [one_use s ne]

theorem changing_exit (ne : a ≠ b) (off : ¬Meets s a b) (m : I) (delta : ℤ) :
    Correct (retain s m b) (both a b) a b delta ↔
      gain (s a) (s m) * gain (s m) (s b) ∣ delta := by
  rw [exact_two ne,← isolated_adjust _ ne,after_exit s ne off]

end Division
