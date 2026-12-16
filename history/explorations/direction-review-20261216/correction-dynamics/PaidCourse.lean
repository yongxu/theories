import PublicRule
import Renewal

/-!
The actual successor and its public belief stay together. A rule sees only
the latter. The test at a handoff uses the prefix policy and its actual
information and termination costs. Afterwards the rule acts on every
supported report, including reports of its own interventions.
-/
namespace Correction.Paid.Study
open Filter Topology
noncomputable section

abbrev Node (X J : Type) (H : ℕ → Type) := Belief X J H × Point X J H

/-- The researcher supplies these interpretations. Each may refer to
the current physical state, accounts and record, also after revisions. -/
structure Question (X J A : Type) (H : ℕ → Type) where
  guard : Point X J H → Prop
  same : Point X J H → Point X J H → Prop
  gives : Point X J H → A → Point X J H → Prop

variable {I X J O A : Type} {H : ℕ → Type} [∀ n, Fintype (H n)] [Fintype J]
  (s : Study I X J O A H) (q : Question X J A H)

def advance (u : Node X J H) (a : A) (v : Point X J H) : Node X J H :=
  (s.update u.1 a (notice u.2 a v), v)

def course : Course (Node X J H) (Belief X J H) A where
  read := Prod.fst
  can u := s.allowed q.guard u.2
  move u a v := s.move.step u.2 a v.2 ∧ v.1 = (s.advance u a v.2).1
  next u a can := by
    obtain ⟨v, step⟩ := ((s.allowedIff q.guard u.2 a).mp can).2.1
    exact ⟨s.advance u a v, step, rfl⟩
  same u v := q.same u.2 v.2
  gives u a v := q.gives u.2 a v.2

/-- The bill and the new body are fixed by this very action. All that
can still vary is the delivered record, drawn from a finite type. -/
theorem branches : (s.course q).Branches := by
  classical
  intro u a
  cases e : run s.law u.2.actual a with
  | none =>
    refine ⟨∅, ?_⟩
    rintro v ⟨⟨o,x,step,_⟩,_⟩
    rw [e] at step
    contradiction
  | some pair =>
    let make (y : H (u.2.time+1)) := s.advance u a ⟨u.2.time+1,y,pair.2⟩
    refine ⟨Finset.univ.image make, ?_⟩
    rintro ⟨B,v⟩ ⟨⟨o,x,step,y,_,eq⟩,obs⟩
    have fixed := Option.some.inj (e.symm.trans step)
    subst pair
    change v = _ at eq
    subst v
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, Prod.ext obs.symm rfl⟩

def fromBelief (B : Belief X J H) (u : Node X J H) := u.1 = B ∧ B u.2

variable {π : Belief X J H → A} {B : Belief X J H}

theorem consistent {u : Node X J H}
    (h : (s.course q).Reached (fromBelief B) π u) : u.1 u.2 := by
  induction h with
  | start h => exact h.1.symm ▸ h.2
  | @after x y _ step ih =>
    rw [show y.1 = _ from step.2]
    exact ⟨x.2, ih, step.1, rfl⟩

theorem safeIff (D : Node X J H → Prop) :
    (s.course q).Safe D π ↔ ∀ u, D u → s.runs q.guard π u.1 u.2 := by
  constructor
  · intro safe
    have go (n : ℕ) (u : Node X J H) (hu : (s.course q).Reached D π u) :
        s.prefixOK q.guard π n u.1 u.2 := by
      induction n generalizing u with
      | zero => trivial
      | succ n ih =>
        exact ⟨safe u hu, fun y step =>
          ih (s.advance u (π u.1) y) (.after hu ⟨step,rfl⟩)⟩
    exact fun u hu n => go n u (.start hu)
  · intro all u hu
    have runs : s.runs q.guard π u.1 u.2 := by
      induction hu with
      | start h => exact all _ h
      | @after x y _ step ih =>
        rw [show y.1 = _ from step.2]
        exact fun n => (ih (n+1)).2 _ step.1
    exact (runs 1).1

theorem fromCell :
    (s.course q).Safe (fromBelief B) π ↔ ∀ x, B x → s.runs q.guard π B x := by
  rw [safeIff]
  exact ⟨fun h x hx => h (B,x) ⟨rfl,hx⟩,
    fun h u hu => by rw [hu.1]; exact h u.2 hu.2⟩

theorem necessaryForPassing (h : (s.course q).Produces (fromBelief B) π) :
    s.viable q.guard B :=
  s.necessary _ π B ((s.fromCell q).mp h.1)

/-- With finitely many actions, failure is exactly a same-belief
finite conflict for every attempted covering proof. A singleton can
fail locally, even at a point included only by that proposed proof. -/
theorem noRule [Fintype A] (B : Belief X J H) :
    (¬ ∃ π, (s.course q).Produces (fromBelief B) π) ↔
    ∀ c : Course.Certificate (Node X J H), (∀ u, fromBelief B u → c.domain u) →
      ∃ (b : Belief X J H) (S : Finset (Node X J H)),
        (∀ u ∈ S, c.domain u ∧ u.1 = b) ∧
        Minimal ((s.course q).valid c) S ∧ S.card ≤ Fintype.card A :=
  Course.impossibleIff (s.branches q) _

def atHandoff (n : ℕ) (i : I) (z : H n) : Node X J H :=
  (s.belief n z, ⟨n,z,s.now i n z⟩)

def outside (C : Node X J H → Prop) (n : ℕ) (z : H n) :=
  ¬ ∀ x, s.belief n z x → C (s.belief n z, x)

variable [Fintype I] {k : I → I → ℝ}
  (cost : ∀ i j, s.experiment.Budget i j (k i j))
  (live : ∀ i, s.experiment.Persists i)
include cost live

/-- With a fixed set C, an actual state falling outside it is rare
exactly when the public belief failing to fit in C is rare. The
quantifier over worlds on each side is essential. -/
theorem rareIff (C : Node X J H → Prop) :
    (∀ i, Tendsto (fun n => s.experiment.givenLive i n
      (fun z => ¬ C (s.atHandoff n i z))) atTop (𝓝 0)) ↔
    ∀ i, Tendsto (fun n => s.experiment.givenLive i n (s.outside C n)) atTop (𝓝 0) := by
  let ok (n : ℕ) (i : I) (z : H n) (_ : Unit) := C (s.atHandoff n i z)
  have block (i n z) (hz : (s.experiment.records i n).w (some z) ≠ 0) :
      s.outside C n z ↔ Blocked (ok n) z := by
    have all := s.sameRecord cost i n z hz
    apply not_congr
    constructor
    · exact fun h => ⟨(), fun j => h _ ⟨j,all j,rfl⟩⟩
    · rintro ⟨_, h⟩ _ ⟨j,_,rfl⟩
      exact h j
  exact ⟨fun h => (s.atDecision cost live ok (s.outside C) block).mp ⟨fun _ _ => (), h⟩,
    fun h => ((s.atDecision cost live ok (s.outside C) block).mpr h).elim fun _ h' => h'⟩

/-- One public controller at every date, with vanishing conditional
failure to guarantee renewal, iff one certificate works on whole
beliefs apart from a vanishing conditional exception. -/
theorem passingIff :
    (∃ π, ∀ i, Tendsto (fun n => s.experiment.givenLive i n
      (fun z => ¬ (s.course q).succeeds π (s.atHandoff n i z))) atTop (𝓝 0)) ↔
    ∃ c : Course.Certificate (Node X J H),
      (∀ b, ∃ a, ∀ u, c.domain u → u.1 = b → (s.course q).valid c u a) ∧
      ∀ i, Tendsto (fun n => s.experiment.givenLive i n
        (s.outside c.domain n)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨π, good⟩
    obtain ⟨c, valid, iff⟩ := Course.domain (s.branches q) π
    refine ⟨c, (GeneralInquiry.sharedIff c.domain Prod.fst _).mp ⟨π, valid⟩,
      (s.rareIff cost live c.domain).mp ?_⟩
    simp only [← iff]
    exact good
  · rintro ⟨c, acts, rare⟩
    obtain ⟨π, valid⟩ := (GeneralInquiry.sharedIff c.domain Prod.fst _).mpr acts
    have covers : (s.course q).Covers c.domain π c := ⟨fun _ h => h, valid⟩
    have inc := Course.pointwise.mp covers.sound
    refine ⟨π, fun i => ?_⟩
    rw [s.experiment.conditional (live i)]
    have lim := (s.experiment.conditional (live i)
      (fun n z => ¬ c.domain (s.atHandoff n i z))).mp ((s.rareIff cost live _).mpr rare i)
    refine squeeze_zero (fun _ => massNonneg ..) (fun n => ?_) lim
    apply Finset.sum_le_sum
    rintro (_ | z) _
    · exact le_rfl
    apply mul_le_mul_of_nonneg_left _ ((s.experiment.records i n).nonneg _)
    by_cases h : c.domain (s.atHandoff n i z)
    · simp [mark, h, inc _ h]
    · by_cases ok : (s.course q).succeeds π (s.atHandoff n i z) <;> simp [mark, h, ok]

end
#print axioms branches
#print axioms consistent
#print axioms safeIff
#print axioms necessaryForPassing
#print axioms noRule
#print axioms rareIff
#print axioms passingIff
end Correction.Paid.Study
