import FirstReturn

/-! Verify reachability by constructing a segment. A supporting
linear functional of the signal cone rules out *any* earlier
receipt along the same clock, including paths with relays. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {A : Ruler (ℝ × V)}
  {n : V} {x y : ℝ × V} {d : ℝ}

theorem through {B : Set W} (sub : B ⊆ A.region) (openLine : Convex ℝ B)
    (a : x ∈ B) (b : y ∈ B) (test : Future (y-x)) (g : Metric V) :
    LocalFrame.Joined A.region (A.frame.causal g) x y := by
  let c := fun s : ℝ => x + s • (y-x)
  have i (s) (t : s ∈ Icc (0:ℝ) 1) : c s ∈ A.region := by
    apply sub
    apply openLine.segment_subset a b
    rw [segment_eq_image']
    exact ⟨s,t,rfl⟩
  have v (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) : HasDerivAt c (y-x) s := by
    simpa [c] using (((hasDerivAt_id' s).smul_const (y-x)).const_add x)
  have j (s) (h : s ∈ Icc (0:ℝ) 1) := (A.future g (i s h) (y-x)).mpr test
  have q : LocalFrame.Joined A.region (A.frame.causal g) (c 0) (c 1) :=
    .segment c (fun _ => y-x) i v j
  simpa [c,add_sub_cancel] using q

theorem segment_signal (openLine : Convex ℝ A.region)
    (a : x ∈ A.region) (b : y ∈ A.region) (test : Future (y-x)) (g : Metric V) :
    LocalFrame.Joined A.region (A.frame.causal g) x y :=
  through (Subset.refl _) openLine a b test g

theorem Clock.reach {s : ℝ} {F : LocalFrame (ℝ × V) (ℝ × V)} (C : Clock F p) (i : s ∈ C.duration) (j : t ∈ C.duration)
    (h : s ≤ t) : LocalFrame.Joined F.region (F.causal g) (C.pos s) (C.pos t) := by
  let r := fun v : ℝ => s+v*(t-s)
  have hr (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : r v ∈ C.duration := by
    rw [show r v = (1-v)*s + v*t by unfold r; ring]
    exact C.interval i j (sub_nonneg.mpr hv.2) hv.1 (by ring)
  let b v := (t-s) • F.vec (C.pos (r v)) (C.vel (r v))
  have m (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      HasDerivAt (C.pos ∘ r) (b v) v := by
    have a : HasDerivAt r (t-s) v := by
      simpa [r] using (((hasDerivAt_id' v).mul_const (t-s)).const_add s)
    exact (C.time _ (hr _ hv)).scomp v a
  have n (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
      F.causal g ((C.pos ∘ r) v) (b v) := by
    unfold b
    rw [Function.comp_apply,F.causal_iff,map_smul,F.retract,Future,Prod.smul_snd,
      Prod.smul_fst,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (C.future _ (hr _ hv)) (sub_nonneg.mpr h)
  have pth : LocalFrame.Joined F.region (F.causal g) ((C.pos ∘ r) 0) ((C.pos ∘ r) 1) :=
    .segment _ b (fun v hv => C.inside _ (hr v hv)) m n
  simpa [r,add_sub_cancel] using pth

theorem first (openLine : Convex ℝ A.region) (a : x ∈ A.region)
    (C : Clock A.frame p) (h : t ∈ C.duration)
    (nn : g.dot n n = 1) (pos : 0 < d) (eq : C.pos t - x = (d,d • n)) :
    First x C t := by
  have n1 : ‖n‖ = 1 := by rw [g.square] at nn; nlinarith [norm_nonneg n]
  have f : Future (C.pos t-x) := by
    rw [eq,Future]
    simp [norm_smul,n1,abs_of_pos pos]
  have j : reading g n (C.pos t) = reading g n x := by
    apply sub_eq_zero.mp
    rw [← map_sub,eq,reading]
    simp [Metric.tensor_apply,nn]
  refine ⟨h,segment_signal openLine a (C.inside _ h) f g,?_⟩
  intro s hs before path
  have q := clock_strict C nn hs h before
  change reading g n (C.pos s) < reading g n (C.pos t) at q
  rw [j] at q
  exact (not_lt_of_ge (increases p nn (A := A) path)) q

/-- Two instantaneous returns. Each pair of timestamps on one
clock uses its own origin, both clocks use the same time unit. -/
def Exchange {F : LocalFrame (ℝ × V) (ℝ × V)} (C R : Clock F p) (s u j k r v : ℝ) :=
  s ∈ C.duration ∧ u ∈ C.duration ∧
  First (C.pos s) R r ∧ First (R.pos r) C j ∧
  First (C.pos u) R v ∧ First (R.pos v) C k

/-- Schedule both emissions in advance. Whether the first reply
arrives at d is part of the observed record. -/
def Tape {F : LocalFrame (ℝ × V) (ℝ × V)} (C R : Clock F p) (d gap last : ℝ) :=
  Exchange C R (-d) 0 d last 0 gap

def Log {F : LocalFrame (ℝ × V) (ℝ × V)} (C R : Clock F p) (d last : ℝ) :=
  Tape C R d d last

theorem Log.unique {F : LocalFrame (ℝ × V) (ℝ × V)} {C R : Clock F p}
    {s : ℝ} (a : Log C R d s) (b : Log C R d t) : s = t :=
  a.2.2.2.2.2.unique b.2.2.2.2.2

end
end Radar.Gradiometer
