import Delivery

/-! A cut is a proof about all future finite schedules, including
repeated contacts. For zero and prime divisors these cuts are complete. -/
namespace Division
variable {I K : Type} [Fintype K] {s : Stock I K} {live : I → Prop} {a b : I}

def Barrier (s : Stock I K) (live : I → Prop) (a b : I) (d : ℤ) :=
  ∃ side : I → Prop, side a ∧ ¬side b ∧
    ∀ i j, side i → ¬side j → Use s live i j → d ∣ gain (s i) (s j)

def SplitsProducts (d : ℤ) := ∀ x y : ℤ, d ∣ x*y → d ∣ x ∨ d ∣ y

variable [DecidableEq I] {d : ℤ} {L : Plan I}

theorem Barrier.divides (wall : Barrier s live a b d) (ok : Legal s live L) :
    d ∣ response s L a b := by
  obtain ⟨side,inside,outside,cross⟩ := wall
  have keep (v : Values I) (h : ∀ i, ¬side i → d ∣ v i) :
      ∀ i, ¬side i → d ∣ run s v L i := by
    induction L generalizing v with
    | nil => exact h
    | cons pair L ih =>
      obtain ⟨i,j⟩ := pair
      have edge : Use s live i j := ok _ (List.mem_cons_self ..)
      rw [run]
      apply ih (fun p m => ok p (List.mem_cons_of_mem _ m))
      intro k n
      rw [effect]
      split
      · next e =>
        subst k
        apply dvd_add (h j n)
        by_cases m : side i
        · exact dvd_mul_of_dvd_right (cross i j m n edge) _
        · exact dvd_mul_of_dvd_left (h i m) _
      · exact h k n
  apply keep (spike a 1) _ b outside
  intro i n
  have ne : i ≠ a := by rintro rfl; exact n inside
  simp [spike,ne]

theorem Barrier.forbids (wall : Barrier s live a b d) {target : ℤ} (no : ¬d ∣ target) :
    ¬CanAdjust s live a b target := by
  rintro ⟨_,ok,h⟩
  exact no (dvd_trans (wall.divides ok) h)

theorem cut_iff (unit : ¬d ∣ 1) (law : SplitsProducts d) :
    Barrier s live a b d ↔ ∀ L, Legal s live L → d ∣ response s L a b := by
  refine ⟨fun h _ ok => h.divides ok,fun all => ?_⟩
  let side (i : I) := ∃ L, Legal s live L ∧ ¬d ∣ response s L a i
  refine ⟨side,⟨[],by simp [Legal],by simpa [response,run,spike] using unit⟩,
    fun ⟨L,ok,n⟩ => n (all L ok),?_⟩
  rintro i j ⟨L,ok,n⟩ out edge
  have outside (M : Plan I) (h : Legal s live M) : d ∣ response s M a j := by
    by_contra e
    exact out ⟨M,h,e⟩
  have ext : Legal s live (L ++ [(i,j)]) := by
    intro p m
    rcases List.mem_append.mp m with m|m
    · exact ok p m
    · rw [List.mem_singleton.mp m]; exact edge
  have h := outside _ ext
  rw [response,append,run,run,effect,if_pos rfl] at h
  have z : d ∣ response s L a j + response s L a i * gain (s i) (s j) := h
  have m := dvd_sub z (outside L ok)
  rw [add_sub_cancel_left] at m
  exact (law _ _ m).resolve_left n

theorem affect_iff :
    CanAffect s live a b ↔ ¬Barrier s live a b 0 := by
  have law : SplitsProducts 0 := by simp [SplitsProducts,mul_eq_zero]
  rw [cut_iff (by simp : ¬(0:ℤ) ∣ 1) law]
  simp [CanAffect]

end Division
