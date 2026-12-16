import InertialChart

/-! A flat covering region with calibrated deck transformations.
A signal can use any image of the receiving event. In particular
we do not insist that different legs use a common lift. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {D : Type*} [Group D] {A : Ruler (ℝ × V)}

/-- The reachability rule below is given on the covering patch.
No assertion that every locally flat manifold admits such a
description is needed. -/
structure Cover (A : Ruler (ℝ × V)) (g : Metric V) (D : Type*) [Group D] where
  convex : Convex ℝ A.region
  step : D → Overlap A.flat.frame A.flat.frame
  metric : ∀ n, (step n).Calibrated g
  id : ∀ x ∈ A.region, (step 1).atPoint x = x
  mul : ∀ h n, ∀ x ∈ A.region,
    (step (h*n)).atPoint x = (step h).atPoint ((step n).atPoint x)
  apart : ∀ n, n ≠ 1 → ∀ x ∈ A.region, ¬ Future ((step n).atPoint x - x)

variable (Q : Cover A g D) {x y z : ℝ × V}
  {C R : Clock A.flat.frame p} {s u j k r v : ℝ}
namespace Cover

def Reach (x y : W) :=
  ∃ n : D, LocalFrame.Joined A.flat.region (A.flat.frame.causal g) x ((Q.step n).atPoint y)

def Hit (x : W) (C : Clock A.flat.frame p) (t : ℝ) :=
  t ∈ C.duration ∧ Q.Reach x (C.pos t) ∧
  ∀ s ∈ C.duration, s < t → ¬ Q.Reach x (C.pos s)

def Trip (C R : Clock A.flat.frame p) (s r j : ℝ) :=
  s ∈ C.duration ∧ Q.Hit (C.pos s) R r ∧ Q.Hit (R.pos r) C j

def Reply (C R : Clock A.flat.frame p) (s j : ℝ) := ∃ r, Q.Trip C R s r j

include p in
theorem straight (i : x ∈ A.region) (h : y ∈ A.region) :
    Q.Reach x y ↔ ∃ n, Future ((Q.step n).atPoint y - x) := by
  constructor
  · rintro ⟨n,w⟩
    exact ⟨n,needed p (A := A.flat) w⟩
  · rintro ⟨n,w⟩
    exact ⟨n,segment_signal (A := A.flat) Q.convex i ((Q.step n).inside _ h) w g⟩

theorem direct (h : y ∈ A.region)
    (a : LocalFrame.Joined A.flat.region (A.flat.frame.causal g) x y) : Q.Reach x y :=
  ⟨1,by rw [Q.id _ h]; exact a⟩

variable {Q}

theorem Reach.join (i : Q.Reach x y) (h : Q.Reach y z) (m : z ∈ A.region) : Q.Reach x z := by
  obtain ⟨n,a⟩ := i
  obtain ⟨k,b⟩ := h
  exact ⟨n*k,by rw [Q.mul n k z m]; exact a.join (carries_path (Q.metric n).future b)⟩

theorem Trip.order (a : Q.Trip C R s r j) (b : Q.Trip C R u v k) (lt : j < k) :
    r < v := by
  by_contra! le
  have i := Q.direct (R.inside _ a.2.1.1) (R.reach b.2.1.1 a.2.1.1 le)
  exact b.2.2.2.2 _ a.2.2.1 lt (i.join a.2.2.2.1 (C.inside _ a.2.2.1))

end Cover
end
end Radar.Gradiometer
