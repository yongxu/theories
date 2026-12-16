import CommonLift

/-! If the bound fails, the covering geometry admits a direct null
return in a control run with no intervening device. This path can
pass through the transponder or arrive at a logged time. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {D : Type*} [Group D] {A : Ruler (ℝ × V)}
variable (Q : Cover A g D) {x y z : ℝ × V}
  {C R : Clock A.flat.frame p} {s u j k r v : ℝ}

namespace Cover
variable {Q} {w l : ℝ}

theorem Trip.or_return (a : Q.Trip C R s r j) (b : Q.Trip C R u v k)
    (free : C.Free) (su : s ≤ u) (sj : s < j) (uk : u < k) (jk : j < k) :
    (v-r)^2 ≤ (u-s)*(k-j) ∨ Q.SelfReturn C s k := by
  by_cases no : Q.SelfReturn C s k
  · exact Or.inr no
  obtain ⟨n,f⟩ := b.2.2.2.1
  have rv := a.order b jk
  have sk := (sj.trans jk).le
  have o := b.2.1.1
  have endpt := b.2.2.1
  obtain ⟨m,l⟩ := a.unwrap no a.1 endpt sk le_rfl jk.le o rv.le f
  have last := b.unwrap no a.1 endpt sk su le_rfl o le_rfl f
  have t : Exchange C (Q.lift n⁻¹ R) s u j k r v := ⟨a.1,b.1,m,l,last⟩
  exact .inl (t.flat_bound free sj uk rv)

theorem Reply.or_return (a : Q.Reply C R s j) (b : Q.Reply C R u l)
    (c : Q.Reply C R w k) (free : C.Free) (turn : R.Free) (su : s ≤ u)
    (sw : s ≤ w) (sk : s ≤ k) (jl : j < l) (lk : l < k) :
    l-u ≤ max (j-s) (k-w) ∨ Q.SelfReturn C s k := by
  by_cases no : Q.SelfReturn C s k
  · exact Or.inr no
  obtain ⟨r,i⟩ := a
  obtain ⟨t,m⟩ := b
  obtain ⟨v,f⟩ := c
  obtain ⟨n,z⟩ := f.2.2.2.1
  have jk := jl.trans lk
  have o := f.2.1.1
  have e := f.2.2.1
  have x := i.unwrap no i.1 e sk le_rfl jk.le o (i.order f jk).le z
  have y := m.unwrap no i.1 e sk su lk.le o (m.order f lk).le z
  have h := f.unwrap no i.1 e sk sw le_rfl o le_rfl z
  exact .inl (Echo.no_peak free (Q.lift_free n⁻¹ turn) ⟨i.1,r,x⟩ ⟨m.1,t,y⟩ ⟨f.1,v,h⟩ jl lk)

theorem wrap_test {d : ℝ} (h : d ∈ Ioo (0:ℝ) 1) (free : C.Free) (turn : R.Free)
    (a : Q.Reply C R (-arrival d) 0) (b : Q.Reply C R (-d) d)
    (c : Q.Reply C R 0 (arrival d)) : Q.SelfReturn C (-arrival d) (arrival d) := by
  have lt := later_than_first h
  have z := h.1
  exact (a.or_return b c free turn (by linarith) (by linarith) (by linarith) z lt).resolve_left
    (by simp only [sub_neg_eq_add,zero_add,sub_zero,max_self,← two_mul]; exact (sooner h).not_ge)

end Cover
end
end Radar.Gradiometer
