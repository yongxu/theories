import Transit

/-! Reciprocity of oriented triangles is the test for synchronization
in a homogeneous additive geometry. It does not presuppose round balls. -/
namespace Relay.Gauge
noncomputable section
variable {G : Type*} [AddCommGroup G] (p : Gauge G)

def drift (x : G) := (p.time x - p.time (-x))/2

def radar : Gauge G where
  time x := (p.time x + p.time (-x))/2
  zero := by simp [p.zero]
  pos x := by linarith [p.pos x,p.pos (-x)]
  triangle x y := by
    rw [neg_add]
    linarith [p.triangle x y,p.triangle (-x) (-y)]
  copies n x := by rw [← smul_neg,p.copies,p.copies]; ring

theorem even (x : G) : p.radar.time (-x) = p.radar.time x := by
  simp only [radar,neg_neg]; ring

theorem split (x : G) : p.time x = p.radar.time x + p.drift x := by
  simp only [radar,drift]; ring

def Reciprocal := ∀ x y : G,
  p.time x + p.time y + p.time (-(x+y)) =
  p.time (x+y) + p.time (-y) + p.time (-x)

theorem reciprocal_iff :
    p.Reciprocal ↔ ∀ x y, p.drift (x+y) = p.drift x + p.drift y := by
  unfold Reciprocal drift
  constructor
  · intro h x y; linarith [h x y]
  · intro h x y; linarith [h x y]

def offset (h : p.Reciprocal) : G →+ ℝ where
  toFun := p.drift
  map_zero' := by simp [drift]
  map_add' := p.reciprocal_iff.mp h

/-- Arbitrary site-by-site clock origins are allowed. If they remove
the asymmetry, their differences are forced and reciprocity follows. -/
theorem synchronizable : p.Reciprocal ↔ ∃ c : G → ℝ, ∀ x y,
    p.time (y-x) - (c y - c x) = p.time (x-y) - (c x - c y) := by
  constructor
  · intro h
    refine ⟨p.offset h,fun x y => ?_⟩
    have g : p.drift (y-x) = p.offset h y - p.offset h x := map_sub (p.offset h) y x
    rw [drift,neg_sub] at g
    linarith
  · rintro ⟨c,h⟩
    have g (x y : G) : p.drift (y-x) = c y - c x := by
      rw [drift,neg_sub]; linarith [h x y]
    have a (x : G) : p.drift x = c x - c 0 := by simpa using g 0 x
    apply p.reciprocal_iff.mpr
    intro x y
    have e := g x (x+y)
    rw [add_sub_cancel_left] at e
    linarith [a x,a (x+y)]

theorem unique_sync {c : G → ℝ} (h : ∀ x y,
    p.time (y-x) - (c y - c x) = p.time (x-y) - (c x - c y)) (x y : G) :
    c y - c x = p.drift (y-x) ∧
      p.time (y-x) - (c y-c x) = p.radar.time (y-x) := by
  simp only [drift,radar,neg_sub]
  constructor <;> linarith [h x y]

/-- Later appointments are allowed by waiting at the receiver. -/
def Before (r s : ℝ × G) := p.time (s.2-r.2) ≤ s.1-r.1

theorem trans {a b c : ℝ × G} (e : p.Before a b) (f : p.Before b c) : p.Before a c := by
  unfold Before at *
  have g := p.triangle (c.2-b.2) (b.2-a.2)
  rw [sub_add_sub_cancel] at g
  linarith

def stamp (r : ℝ × G) := r.1 - p.drift r.2

theorem order (h : p.Reciprocal) (a b : ℝ × G) :
    p.Before a b ↔ p.radar.time (b.2-a.2) ≤ p.stamp b - p.stamp a := by
  have g : p.drift (b.2-a.2) = p.drift b.2 - p.drift a.2 := map_sub (p.offset h) _ _
  rw [Before,p.split (b.2-a.2),g,stamp,stamp]
  constructor <;> intro q <;> linarith

end
end Relay.Gauge
