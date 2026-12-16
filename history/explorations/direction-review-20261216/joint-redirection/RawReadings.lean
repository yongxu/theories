import Simultaneous

/-!
Remove the same-background reference. The receiver only observes its
own readings, including before and after the unknown input at A. The
initial values are arbitrary. The plan, split instant and contact
coefficients are known and common to both input cases.
-/
set_option autoImplicit false
namespace JointDecision.Raw
open Division

variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {a b : I} {P L : Plan I}

def stock (s : Stock I K) : Plan I → Stock I K
  | [] => s
  | (i,j)::L => stock (retain s i j) L

def reads (s : Stock I K) (v : Values I) (P : Plan I) (b : I) (t : Nat) :=
  play s v (P.take t) b

abbrev Trace := (Nat → ℤ) × (Nat → ℤ)

/-- Before the input and after the input. The initial reading in each
part is included. Beyond the last contact the reading stays fixed. -/
def trace (s : Stock I K) (a b : I) (P L : Plan I) (v : Values I) (x : ℤ) : Trace :=
  (reads s v P b, reads (stock s P) (adjust (play s v P) a x) L b)

def live (s : Stock I K) (a b : I) (P L : Plan I) :=
  Active s (Division.both a b) P ∧ Active (stock s P) (Division.both a b) L

def separates (s : Stock I K) (a b : I) (P L : Plan I) (x : ℤ) :=
  ∀ v w, trace s a b P L v x ≠ trace s a b P L w 0

def possible (s : Stock I K) (a b : I) (k : Nat) :=
  ∃ P L x, live s a b P L ∧ P.length + L.length ≤ k ∧ separates s a b P L x

theorem classifier (x : ℤ) : separates s a b P L x ↔
    ∃ on : Trace → Prop, ∀ v, on (trace s a b P L v x) ∧ ¬ on (trace s a b P L v 0) := by
  constructor
  · intro h
    exact ⟨fun tr => ∃ v, trace s a b P L v x = tr,
      fun v => ⟨⟨v,rfl⟩,fun ⟨w,eq⟩ => h w v eq⟩⟩
  · rintro ⟨on,ok⟩ v w eq
    exact (ok w).2 (eq ▸ (ok v).1)

theorem zero (v : Values I) (a : I) : adjust v a 0 = v := by
  funext i
  simp [adjust,spike]

/-- With no earlier calibration, the same values before post-input
play can arise from an unobserved initial offset at A. -/
theorem raw (ne : a ≠ b) (s : Stock I K) (L : Plan I) (v : Values I) (x : ℤ) :
    trace s a b [] L v x = trace s a b [] L (adjust v a x) 0 := by
  apply Prod.ext
  · funext t
    simp [trace,reads,play,adjust,spike,ne.symm]
  · simp [trace,play,zero]

theorem silence (ne : a ≠ b) (s : Stock I K) (P : Plan I) (v : Values I) (x : ℤ) :
    trace s a b P [] v x = trace s a b P [] v 0 := by
  refine Prod.ext rfl (funext fun t => ?_)
  simp [trace,reads,play,adjust,spike,ne.symm]

theorem used (ne : a ≠ b) {x : ℤ} (ok : separates s a b P L x) :
    0 < P.length ∧ 0 < L.length := by
  have v : Values I := fun _ => 0
  constructor
  · cases P with
    | nil => exact (ok _ _ (raw ne s L v x)).elim
    | cons => simp
  · cases L with
    | nil => exact (ok _ _ (silence ne s P v x)).elim
    | cons => simp

theorem stillLinked (ne : a ≠ b) {x : ℤ} (use : live s a b P L) (ok : separates s a b P L x) :
    gain (stock s P a) (stock s P b) ≠ 0 := by
  intro broken
  let v : Values I := fun _ => 0
  apply ok v v
  refine Prod.ext rfl (funext fun j => ?_)
  have path := Calendar.realPrefix use.2 j
  have dvd : Correct (stock s P) (Division.both a b) a b
      (influence (stock s P) (L.take j) a b) := ⟨_,path,dvd_refl _⟩
  have gone := (exact_two ne _).mp dvd
  rw [broken,zero_dvd_iff] at gone
  simp [trace,reads,actual,gone]

end JointDecision.Raw
