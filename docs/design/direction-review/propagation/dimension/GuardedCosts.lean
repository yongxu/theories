import ScaleCuts

/-! One measurement per ordered pair. The raw charge is
in ticks, or half the total number of ticks for a round trip. -/
namespace Relay.Guard
noncomputable section
open Filter Topology Set Radar.CausalCuts
variable {G J : Type*} [AddCommGroup G]
local notation "Label" => ℤ × G
variable {q : G → ℝ} {c : Gauge G} {b : ℝ}

structure Tracks (q : G → ℝ) (c : Gauge G) : Prop where
  lower : ∀ x, c.time x ≤ q x
  limit : ∀ x, Tendsto (fun m : ℕ => q (m • x) / m) atTop (𝓝 (c.time x))

def WithSlack (q : G → ℝ) (b : ℝ) (X Y : Label) (yes : Prop) :=
  (yes → q (Y.2-X.2)+b < (Y.1:ℝ)-X.1) ∧
  (¬yes → (Y.1:ℝ)-X.1 ≤ q (Y.2-X.2))

def Tested (q : G → ℝ) (b : ℝ) (J : Type*) :=
  ∃ (p : J → Label) (y z : Set J → Label), ∀ A i,
    WithSlack q b (p i) (y A) (i ∈ A) ∧ WithSlack q b (z A) (p i) (i ∈ A)

def Under (c : Gauge G) (X Y : Label) :=
  c.time (Y.2-X.2) < (Y.1:ℝ)-X.1

def Ahead (q : G → ℝ) (c : Gauge G) (b : ℝ) := ∀ x, q x ≤ c.time x + b

def shift (d : ℤ) (X : Label) : Label := (X.1+d,X.2)

theorem Tracks.restore (h : Tracks q c) {d : ℕ} (lag : Ahead q c d)
    {X Y : ℤ × G} {yes : Prop} (t : WithSlack q d X Y yes) :
    (Under c X (shift (-(d:ℤ)) Y) ↔ yes) ∧
    (Under c (shift d X) Y ↔ yes) := by
  have a := h.lower (Y.2-X.2)
  have r := lag (Y.2-X.2)
  simp only [Under,shift,Int.cast_add,Int.cast_natCast,Int.cast_neg]
  constructor <;> constructor
  · intro u
    by_contra k
    linarith [t.2 k]
  · intro y
    linarith [t.1 y]
  · intro u
    by_contra k
    linarith [t.2 k]
  intro y
  linarith [t.1 y]

theorem Tracks.sound (h : Tracks q c) {d : ℕ} (lag : Ahead q c d)
    (t : Tested q d J) : Allows (Under c) J := by
  obtain ⟨p,y,z,a⟩ := t
  exact ⟨p,fun A => ⟨⟨shift (-(d:ℤ)) (y A),fun i => (h.restore lag (a A i).1).1⟩,
    ⟨shift d (z A),fun i => (h.restore lag (a A i).2).2⟩⟩⟩

end
end Relay.Guard
