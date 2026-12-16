import NormalizedMeter

/-! Compare at equal proper times. Neither the initial event
nor the velocity labels nor the patch are identified in advance. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

variable {y v w : ℝ × V} {c : A.frame.FreeFall p x v} {q : H.frame.FreeFall p y w} {T : ℝ}

structure Session (c : A.frame.FreeFall p x v) (T : ℝ) : Prop where
  time : g.tensor v v = 1
  future : 0 < v.1
  duration : 0 < T
  runs : Runs c T

namespace Session
variable (r : Session c T)
include r

theorem start : x ∈ A.region := by
  simpa only [c.start] using (r.runs 0 (left_mem_Icc.mpr r.duration.le)).1

theorem light : 0 < strength c :=
  positive_strength c r.start r.time r.future

theorem one : ratio c 0 = 1 := by rw [ratio,c.start,div_self (A.positive _ r.start).ne']

theorem compare (s : Session q T) : signal c 0 = signal q 0 ↔ strength c = strength q := by
  rw [at_launch,at_launch,sq_eq_sq₀ r.light.le s.light.le]

theorem shorter {t : ℝ} (z : 0 < t) (h : t ≤ T) : Session c t :=
  ⟨r.time,r.future,z,fun _ i => r.runs _ ⟨i.1,i.2.trans h⟩⟩

theorem sample (h : Illuminated A p j) (nz : j ≠ 0) :
    Sample T (strength c) j (ratio c) (change c) := h.normalized nz r.start r.runs

theorem reading (h : Illuminated A p j) (nz : j ≠ 0) (z) (i : z ∈ Icc 0 T) :
    signal c z = strength c ^ 2 * ratio c z ^ 6 := h.signal_at nz r.start r.runs z i

theorem equal_ratio {d : ℝ} (s : Session q T) (h : Illuminated A p j) (k : Illuminated H p d)
    (nz : j ≠ 0) (dz : d ≠ 0) (first : signal c 0 = signal q 0) (z) (i : z ∈ Icc 0 T) :
    signal c z = signal q z ↔ ratio c z = ratio q z := by
  rw [r.reading h nz z i,s.reading k dz z i,← (r.compare s).mp first,
    mul_right_inj' (pow_ne_zero 2 r.light.ne'),
    pow_left_inj₀ ((r.sample h nz).positive z i).le ((s.sample k dz).positive z i).le
      (by decide : 6 ≠ 0)]

end Session

def Match (c : A.frame.FreeFall p x v) (q : H.frame.FreeFall p y w) (z : ℝ) :=
  signal c z = signal q z

def SameStart (c : A.frame.FreeFall p x v) (q : H.frame.FreeFall p y w) :=
  strength c = strength q ∧ mark A e a b x = mark H e a b y

theorem endpoints (left : Illuminated A p j) (right : Illuminated H p j)
    (gravity : 0 < j) (r : Session c T) (s : Session q T) :
    Match c q 0 ∧ Match c q T ↔ SameStart c q := by
  have f := r.sample left gravity.ne'
  have d := s.sample right gravity.ne'
  have i := right_mem_Icc.mpr r.duration.le
  have start := r.one.trans s.one.symm
  constructor
  · rintro ⟨α,β⟩
    have finish := (r.equal_ratio s left right gravity.ne' gravity.ne' α T i).mp β
    have first := (r.compare s).mp α
    rw [← first] at d
    have z := same_slope r.duration r.light gravity.le f d start finish
    rw [change,change,c.start,q.start] at z
    exact ⟨first,z⟩
  rintro ⟨first,u⟩
  have m := (r.compare s).mpr first
  refine ⟨m,(r.equal_ratio s left right gravity.ne' gravity.ne' m T i).mpr ?_⟩
  rw [← first] at d
  exact f.record d start (by rw [change,change,c.start,q.start]; exact u) i

theorem records (left : Illuminated A p j) (right : Illuminated H p j)
    (gravity : 0 < j) (r : Session c T) (s : Session q T) (same : SameStart c q) :
    ∀ t ∈ Icc 0 T, Match c q t := by
  intro z i
  rcases i.1.eq_or_lt with h|h
  · rw [← h]
    exact (r.compare s).mpr same.1
  exact ((endpoints left right gravity (r.shorter h i.2) (s.shorter h i.2)).mpr same).2

end
end Radar.Radiation
