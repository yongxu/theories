import PartitionLaw

/-! Schedules are lists in chronological order. An enabled use is an
actual pair of local actions, with the intermediate field restored. -/
namespace Division
variable {I K : Type} [Fintype K]
abbrev Plan (I : Type) := List (I × I)
abbrev Values (I : Type) := I → ℤ

def Use (s : Stock I K) (live : I → Prop) (i j : I) :=
  live i ∧ live j ∧ Meets s i j

def Legal (s : Stock I K) (live : I → Prop) (L : Plan I) :=
  ∀ p ∈ L, Use s live p.1 p.2

variable [DecidableEq I] (s : Stock I K)
def send (v : Values I) (i j : I) : Values I :=
  fun k => if k = j then (cycle (s i) (s j) ⟨v i,fun _ => 0,v j⟩).y else v k

theorem effect (v : Values I) (i j k : I) :
    send s v i j k = if k = j then v j + v i * gain (s i) (s j) else v k := by
  simp [send,pulse]

def run (v : Values I) : Plan I → Values I
  | [] => v
  | (i,j)::L => run (send s v i j) L

theorem append (v : Values I) (L M : Plan I) :
    run s v (L ++ M) = run s (run s v L) M := by
  induction L generalizing v with
  | nil => rfl
  | cons h L ih => obtain ⟨i,j⟩ := h; exact ih _

def spike (a : I) (x : ℤ) : Values I := fun k => if k = a then x else 0

/-- Compare paired histories with the same arbitrary initial data.
The unit response controls every integer correction at the source. -/
theorem paired (v w : Values I) (x : ℤ) (L : Plan I) (b : I) :
    run s (fun k => v k + x * w k) L b = run s v L b + x * run s w L b := by
  induction L generalizing v w with
  | nil => rfl
  | cons h L ih =>
    obtain ⟨i,j⟩ := h
    have add : send s (fun k => v k + x * w k) i j =
        fun k => send s v i j k + x * send s w i j k := by
      funext k
      simp only [effect]
      split <;> ring
    rw [run,add,ih]; rfl

def response (L : Plan I) (a b : I) := run s (spike a 1) L b
def adjust (v : Values I) (a : I) (x : ℤ) : Values I := fun k => v k + spike a x k

theorem difference (v : Values I) (a b : I) (L : Plan I) (x : ℤ) :
    run s (adjust v a x) L b = run s v L b + x * response s L a b := by
  have e : adjust v a x = fun k => v k + x * spike a 1 k := by
    funext k; simp [adjust,spike]
  rw [e,paired]; rfl

theorem can_adjust (v : Values I) (a b : I) (L : Plan I) (target : ℤ) :
    (∃ x, run s (adjust v a x) L b = target) ↔ response s L a b ∣ target - run s v L b := by
  constructor
  · rintro ⟨x,h⟩
    rw [difference,mul_comm] at h
    exact ⟨x,by omega⟩
  · rintro ⟨x,h⟩
    exact ⟨x,by rw [difference,mul_comm]; omega⟩

def CanAffect (live : I → Prop) (a b : I) :=
  ∃ L, Legal s live L ∧ response s L a b ≠ 0

def CanAdjust (live : I → Prop) (a b : I) (delta : ℤ) :=
  ∃ L, Legal s live L ∧ response s L a b ∣ delta

end Division
