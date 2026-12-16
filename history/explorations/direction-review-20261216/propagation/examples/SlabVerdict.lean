import SlabReceipt

/-! Same emission window and initial launch on both
solutions. Both return directly. For all independent timing
errors in the window, only the minus sign can return by the
deadline, even allowing relays on the other side. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

variable [FiniteDimensional ℝ V]
    {P : (scene p d).Probe 0 (1,0) 1} {Q : (scene p d).Probe 0 (1,0) 0}

theorem alive {z : ℝ} {f : (scene p d).Probe 0 (1,0) z}
    {l : ℝ} (i : l ∈ f.domain) (m : 0 ≤ r) (n : r ≤ l) : r ∈ f.domain :=
  (isPreconnected_iff_ordConnected.mp f.connected).out f.now i ⟨m,n⟩

theorem by_deadline (h : Window t w) (q : w ∈ Q.domain)
    (m : s = -1 → (1/4:ℝ) ∈ P.domain) :
    viaProbe g P Q t w ↔ s = -1 := by
  rcases sq_eq_one_iff.mp d with v|v
  · subst s
    exact iff_of_false (miss p _ _ h) (by norm_num)
  subst s
  obtain ⟨k,l,i,_⟩ := limits h
  exact iff_of_true (hit p _ _ h (alive p d q (by linarith) (by linarith)) q (m rfl)) rfl

theorem two_legs (h : Window t w) (m : (7/25:ℝ) ∈ P.domain) (n : (331/1000:ℝ) ∈ Q.domain) :
    ∃ r y, Receipt p d P Q t r y ∧ (y ≤ w ↔ s = -1) := by
  obtain ⟨a₁,a₂,b₁,b₂⟩ := limits h
  have j : 0 < t := by linarith
  have k : 0 < w := by linarith
  have i := alive p d n j.le (by linarith)
  have f := alive p d n k.le (by linarith)
  rcases sq_eq_one_iff.mp d with v|v
  · subst s
    have u : elapsed 1 (43/100) ∈ P.domain :=
      alive p _ m (by norm_num [elapsed]) (by norm_num [elapsed])
    have q : elapsed 1 (4/5) ∈ Q.domain :=
      alive p _ n (by norm_num [elapsed]) (by norm_num [elapsed])
    obtain ⟨r,y,c,_⟩ := direct_by p d (j := 31/100) i j u q (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [elapsed]; linarith)
      (by norm_num [square,elapsed]) (by norm_num [square,elapsed])
    exact ⟨r,y,c,(c.ceil k.le f).symm.trans (iff_of_false (miss p P Q h) (by norm_num))⟩
  subst s
  have u : elapsed (-1) (204/1000) ∈ P.domain :=
    alive p _ m (by norm_num [elapsed]) (by norm_num [elapsed])
  have q : elapsed (-1) (223/1000) ∈ Q.domain :=
    alive p _ n (by norm_num [elapsed]) (by norm_num [elapsed])
  obtain ⟨r,y,c,x⟩ := direct_by p d (j := 187/1000) i j u q (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [elapsed]; linarith)
    (by norm_num [square,elapsed]) (by norm_num [square,elapsed])
  have e : elapsed (-1) (223/1000) < w := by norm_num [elapsed]; linarith
  exact ⟨r,y,c,iff_of_true (x.trans e.le) rfl⟩

theorem both (h : Window t w) (m : (7/25:ℝ) ∈ P.domain) (n : (331/1000:ℝ) ∈ Q.domain) :
    (viaProbe g P Q t w ↔ s = -1) ∧
    ∃! rw : ℝ × ℝ, Receipt p d P Q t rw.1 rw.2 ∧ (viaProbe g P Q t w ↔ rw.2 ≤ w) := by
  obtain ⟨_,_,k,l⟩ := limits h
  obtain ⟨r,y,c,_⟩ := two_legs p d h m n
  have j := alive p d n (show 0 ≤ w by linarith) (by linarith)
  refine ⟨by_deadline p d h j (fun _ => alive p d m (by norm_num) (by norm_num)),
    (r,y),⟨c,c.ceil (by linarith) j⟩,?_⟩
  rintro ⟨r',y'⟩ ⟨b,_⟩
  have z := b.unique c
  exact Prod.ext z.1 z.2

theorem actual (h : Window t w) :
    ∃! y, ∃ r, Receipt p d (flight p d 1) (flight p d 0) t r y ∧
      (y ≤ w ↔ s = -1) := by
  have m : (7/25:ℝ) ∈ duration s ∧ (331/1000:ℝ) ∈ duration s := by
    rcases sq_eq_one_iff.mp d with rfl|rfl <;> norm_num [duration,elapsed]
  obtain ⟨r,y,c,a⟩ := two_legs p d (P := flight p d 1) (Q := flight p d 0) h m.1 m.2
  refine ⟨y,⟨r,c,a⟩,?_⟩
  rintro y' ⟨_,b,_⟩
  exact (b.unique c).2

end
end Radar.Radiation.Signal
