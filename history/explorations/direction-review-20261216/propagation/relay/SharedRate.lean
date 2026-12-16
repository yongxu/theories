import Transit

/-! A change of carrier at either end costs a bounded number of layers
when conversion at one station can be transported by symmetry. -/
namespace Relay
noncomputable section
open Filter Topology
universe u v w p q
variable {W : Type u} {I : Type v} {O : Type w} {G : Type p} {T : Type q}
  {S : Survey W I O} {L : Lab W} [AddCommGroup G] {P : G → T → Port S}

structure Medium (L : Lab W) (P : G → T → Port S) where
  ref : T
  shift : ∀ z, ∃ R : Rename L, ∀ x a, R.matchesPort (P x a) (P (z+x) a)
  reach : ∀ x, Accessible L (P 0 ref) (P x ref)
  change : ∀ a b, Accessible L (P 0 a) (P 0 b)

namespace Medium
variable (M : Medium L P)

include M in
theorem translate {n : ℕ} {x y : G} {a b : T}
    (p : Delivers L n (P x a) (P y b)) (z : G) :
    Delivers L n (P (z+x) a) (P (z+y) b) := by
  obtain ⟨R,h⟩ := M.shift z
  exact R.transport (h _ _) (h _ _) p

include M in
theorem movable (x : G) (a b : T) : Accessible L (P 0 a) (P x b) := by
  obtain ⟨r,p⟩ := M.change a M.ref
  obtain ⟨s,q⟩ := M.reach x
  obtain ⟨t,u⟩ := M.change M.ref b
  have v := M.translate u x
  rw [add_zero] at v
  exact ⟨r+s+t,(p.serial q).serial v⟩

def clock : Travel G where
  ticks x := duration (M.reach x)
  idle := Nat.eq_zero_of_le_zero ((duration_le _).mpr (.stay _ _))
  join x y := by
    have u := M.translate (fastest (M.reach y)) x
    rw [add_zero] at u
    exact (duration_le _).mpr ((fastest (M.reach x)).serial u)

include M in
theorem converting [Fintype T] : Uniform L P := by
  apply finite_converters 0 _ M.change
  intro y
  obtain ⟨R,h⟩ := M.shift y
  exact ⟨R,fun a => by simpa using h 0 a⟩

theorem common {a b : ℕ → T} (c : Comparable L P) (x : G) :
    Tendsto (fun n : ℕ => (duration (M.movable (n • x) (a n) (b n)) : ℝ) / n)
      atTop (𝓝 (M.clock.rate x)) := by
  obtain ⟨r,h⟩ := c
  have zero : Tendsto (fun n : ℕ => (r:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have up := (M.clock.limit x).add zero
  have low := (M.clock.limit x).sub zero
  rw [add_zero] at up
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low up
  · intro n
    have le := (duration_le (M.reach (n • x))).mpr
      (h _ _ _ _ _ _ _ (fastest (M.movable (n • x) (a n) (b n))))
    simp only [Travel.bill,clock,← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sub_le_iff_le_add]
    exact_mod_cast le
  · intro n
    have le := (duration_le (M.movable (n • x) (a n) (b n))).mpr
      (h _ _ _ _ _ _ _ (fastest (M.reach (n • x))))
    simp only [Travel.bill,clock,← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast le

theorem finite_common [Fintype T] (a b : ℕ → T) (x : G) :
    Tendsto (fun n : ℕ => (duration (M.movable (n • x) (a n) (b n)) : ℝ) / n)
      atTop (𝓝 (M.clock.rate x)) :=
  M.common (uniform_iff.mp M.converting) x

end Medium
end
end Relay
