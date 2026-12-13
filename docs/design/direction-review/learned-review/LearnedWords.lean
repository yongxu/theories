import DecisionSufficiency
import GeneralInquiry
import LivingLanguageDynamics.CoLexicalization

/-! Local changes of vocabulary driven by a loss on a prediction task.
    X is the record actually available to the speaker. The laws are model
    inputs. A lesson uses one probability comparison inside one old word. -/
namespace LearnedWords
open Dao.Analysis.Probability InformationGap DecisionSufficiency
open LivingLanguageDynamics.CoLexicalization GeneralInquiry
open scoped Classical
noncomputable section

structure Vocabulary (X : Type) where
  Word : Type
  finite : Fintype Word
  say : X → Word

attribute [instance] Vocabulary.finite

variable {X Q Z : Type} [Fintype X] [Fintype Z]
  (μ : FinDist X) (P : Q → FinKernel X Z)

def speak (v : Vocabulary X) : FinKernel X v.Word := fun x => diracDist (v.say x)

def Adequate (v : Vocabulary X) : Prop :=
  ∀ i j, 0 < μ.w i → 0 < μ.w j → v.say i = v.say j → ∀ q, P q i = P q j

theorem zeroIff (v : Vocabulary X) :
    (∀ q, gap μ (P q) (speak v) = 0) ↔ Adequate μ P v := by
  simp only [gapZeroIff]
  constructor
  · intro ok i j hi hj eq q
    exact ok q (v.say i) i j hi (by simp [speak,diracDist]) hj
      (by simp [speak,diracDist,eq])
  · intro ok q w i j hi a hj b
    have ei : w = v.say i := by by_contra ne; simp [speak,diracDist,ne] at a
    have ej : w = v.say j := by by_contra ne; simp [speak,diracDist,ne] at b
    exact ok i j hi hj (ei.symm.trans ej) q

/-- Decoding can use Bayes' rule. Unused words receive the prior prediction. -/
theorem readerIff (v : Vocabulary X) :
    Shared (fun i => 0 < μ.w i) v.say (fun i (f : Q → FinDist Z) => ∀ q, f q = P q i) ↔
      Adequate μ P v := by
  constructor
  · rintro ⟨f,h⟩ i j hi hj eq q
    rw [← h i hi q, ← h j hj q,eq]
  · intro ok
    refine ⟨fun w q => posterior μ (P q) (speak v) w, fun i hi q => ?_⟩
    exact posteriorOfPreserved _ _ _ ((gapZeroIff _ _ _).mp
      ((zeroIff μ P v).mpr ok q)) hi (by simp [speak,diracDist])

def Clash (v : Vocabulary X) (i j : X) (q : Q) (z : Z) : Prop :=
  0 < μ.w i ∧ 0 < μ.w j ∧ v.say i = v.say j ∧ (P q i).w z < (P q j).w z

def price (i j : X) (q : Q) (z : Z) := ((P q i).w z + (P q j).w z) / 2

def vote (i j : X) (q : Q) (z : Z) (x : X) : Bool :=
  decide (price P i j q z < (P q x).w z)

def revise (v : Vocabulary X) (i j : X) (q : Q) (z : Z) : Vocabulary X :=
  ⟨v.Word × Option Bool, inferInstance, splitByTok v.say (vote P i j q z) i j⟩

variable {μ P} {v u : Vocabulary X} {i j : X} {q : Q} {z : Z}

/-- The distinction is witnessed by an actual fall in optimal expected payoff. -/
theorem costly (h : Clash μ P v i j q z) :
    ¬ Ticket μ (P q) (speak v) z (price P i j q z) := by
  apply ne_of_lt
  exact strictLoss μ (P q) (speak v) (y := v.say i) h.1
    (by simp [speak,diracDist]) h.2.1 (by simp [speak,diracDist,h.2.2.1])
    (by unfold price; linarith [h.2.2.2]) (by unfold price; linarith [h.2.2.2])

theorem split (h : Clash μ P v i j q z) :
    AnchorStep v.say (revise P v i j q z).say ∧
      (revise P v i j q z).say i ≠ (revise P v i j q z).say j := by
  apply forced_splitBy_eliminates_collision_and_preserves_anchor _ _ h.2.2.1
  have a : ¬ price P i j q z < (P q i).w z := by unfold price; linarith [h.2.2.2]
  have b : price P i j q z < (P q j).w z := by unfold price; linarith [h.2.2.2]
  simp [vote,a,b]

theorem stableIff :
    Adequate μ P v ↔ ∀ i j q z, ¬ Clash μ P v i j q z := by
  constructor
  · intro ok i j q z h
    exact h.2.2.2.ne (congrArg (fun p : FinDist Z => p.w z) (ok i j h.1 h.2.1 h.2.2.1 q))
  · intro done i j hi hj eq q
    apply FinDist.ext
    intro z
    exact le_antisymm (le_of_not_gt (fun lt => done j i q z ⟨hj,hi,eq.symm,lt⟩))
      (le_of_not_gt (fun lt => done i j q z ⟨hi,hj,eq,lt⟩))

variable (μ P) in
inductive Lessons (start : Vocabulary X) : ℕ → Vocabulary X → Prop
  | begin : Lessons start 0 start
  | next {n : ℕ} {w : Vocabulary X} {i j : X} {q : Q} {z : Z} :
      Lessons start n w → Clash μ P w i j q z →
      Lessons start (n+1) (revise P w i j q z)

/-- No lesson separates two records that the initial word and every
    permitted prediction identified. Earlier words remain recoverable. -/
theorem retained {n : ℕ} (r : Lessons μ P u n v) (a b : X) :
    (v.say a = v.say b → u.say a = u.say b) ∧
    (u.say a = u.say b → (∀ q, P q a = P q b) → v.say a = v.say b) := by
  induction r with
  | begin => exact ⟨id,fun e _ => e⟩
  | @next n w i j q z _ h ih =>
    refine ⟨fun e => ih.1 ((split h).1 a b e),?_⟩
    intro eq agree
    have prev := ih.2 eq agree
    simp only [revise,splitByTok,vote,prev,agree q]

theorem meaning {n : ℕ} (r : Lessons μ P u n v) (done : Adequate μ P v)
    {a b : X} (ha : 0 < μ.w a) (hb : 0 < μ.w b) :
    v.say a = v.say b ↔ u.say a = u.say b ∧ ∀ q, P q a = P q b :=
  ⟨fun eq => ⟨(retained r a b).1 eq,done a b ha hb eq⟩,
   fun h => (retained r a b).2 h.1 h.2⟩

def together (v : Vocabulary X) : Finset (X × X) :=
  Finset.univ.filter (fun ab => v.say ab.1 = v.say ab.2)

theorem decreases (h : Clash μ P v i j q z) :
    (together (revise P v i j q z)).card < (together v).card := by
  apply Finset.card_lt_card
  constructor
  · intro ab mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(split h).1 _ _ (Finset.mem_filter.mp mem).2⟩
  · intro sub
    have m : (i,j) ∈ together v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.2.1⟩
    exact (split h).2 (Finset.mem_filter.mp (sub m)).2

theorem bounded {n : ℕ} (r : Lessons μ P u n v) :
    n + (together v).card ≤ (together u).card := by
  induction r with
  | begin => simp
  | next _ h ih => have := decreases h; omega

/-- A finite record alphabet suffices even for infinitely many questions.
    This is existence, with no oracle for discovering exact probabilities. -/
theorem finish (μ : FinDist X) (P : Q → FinKernel X Z) (u : Vocabulary X) :
    ∃ n v, Lessons μ P u n v ∧ Adequate μ P v := by
  suffices go : ∀ k n v, Lessons μ P u n v → (together v).card ≤ k →
      ∃ m w, Lessons μ P u m w ∧ Adequate μ P w by
    exact go _ 0 u .begin (le_refl _)
  intro k
  induction k with
  | zero =>
    intro n v r le
    refine ⟨n,v,r,stableIff.mpr ?_⟩
    intro i j q z h
    have := decreases h
    omega
  | succ k ih =>
    intro n v r le
    by_cases done : Adequate μ P v
    · exact ⟨n,v,r,done⟩
    rw [stableIff] at done
    push Not at done
    obtain ⟨i,j,q,z,h⟩ := done
    exact ih _ _ (.next r h) (Nat.le_of_lt_succ ((decreases h).trans_le le))

/-- Two completed vocabularies translate on the records that occur, even
    if the two speakers repaired different clashes in different orders. -/
theorem translate {n m : ℕ} {w : Vocabulary X} (left : Lessons μ P u n v)
    (right : Lessons μ P u m w) (done : Adequate μ P v) :
    ∃ f : v.Word → w.Word, ∀ x, 0 < μ.w x → f (v.say x) = w.say x := by
  have live : ∃ x, 0 < μ.w x := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) (fun x _ => h x)
    linarith [μ.sumEqOne]
  obtain ⟨a,_⟩ := live
  change Shared (fun x => 0 < μ.w x) v.say (fun x y => y = w.say x)
  rw [sharedIff]
  intro y
  by_cases seen : ∃ x, 0 < μ.w x ∧ v.say x = y
  · obtain ⟨x,hx,ex⟩ := seen
    refine ⟨w.say x, fun t ht et => ?_⟩
    have eq := (meaning left done hx ht).mp (ex.trans et.symm)
    exact (retained right x t).2 eq.1 eq.2
  · exact ⟨w.say a,fun t ht et => False.elim (seen ⟨t,ht,et⟩)⟩

#print axioms zeroIff
#print axioms readerIff
#print axioms costly
#print axioms split
#print axioms stableIff
#print axioms retained
#print axioms meaning
#print axioms decreases
#print axioms bounded
#print axioms finish
#print axioms translate
end
end LearnedWords
