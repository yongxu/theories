import Becoming.Wholes
import Becoming.CommonResponse
import PresentationResponse

/-!
# Which reading of a whole can answer whether it is intact?

AI-written. A yes or no report has a fixed correctness requirement. The grade of
a finite list of parts can answer whether an all-parts whole is active. In the
three-rafter example, reporting whether something remains merges two steps at
which that same question has opposite answers.
-/

namespace Becoming.WholeReading

/-- The requirement for each possible report, fixed before choosing a reading. -/
def Correct {S : Type u} (P : S → Prop) : Bool → S → Prop
  | true, s => P s
  | false, s => ¬ P s

/-- A common yes/no response exists exactly when the claim is decided everywhere
and its truth agrees across every pair the reading relates. -/
theorem common_answer_iff {S : Type u} (E : «际» S) (P : S → Prop) :
    (∃ J, «共应» E (Correct P) J) ↔
      (∀ s, Decided (P s)) ∧ (∀ s t, E s t → (P s ↔ P t)) := by
  apply Iff.trans («共应当且仅当所闭之承遍» E (Correct P))
  constructor
  · intro covers
    constructor
    · intro s
      obtain ⟨a, held⟩ := covers s
      cases a with
      | true => exact Or.inl (held s («所闭之自反» E s))
      | false => exact Or.inr (held s («所闭之自反» E s))
    · intro s t related
      obtain ⟨a, held⟩ := covers s
      have first := held s («所闭之自反» E s)
      have second := held t («缘在所闭» related)
      cases a with
      | true => exact ⟨fun _ => second, fun _ => first⟩
      | false => exact ⟨fun p => False.elim (first p), fun p => False.elim (second p)⟩
  · intro ⟨decided, agrees⟩ s
    cases decided s with
    | inl yes =>
      exact ⟨true, fun _ path => «闭含所闭» (P := P)
        (fun x y h edge => (agrees x y edge).mp h) yes path⟩
    | inr no =>
      exact ⟨false, fun _ path => «闭含所闭» (P := fun x => ¬ P x)
        (fun x y h edge py => h ((agrees x y edge).mpr py)) no path⟩

/-- Two steps have the same observed number of active listed parts. -/
def SameGrade {F C : Type} (W : Web F C) (parts : List F) (t u : Nat) : Prop :=
  ∃ n, W.Grade parts t n ∧ W.Grade parts u n

/-- With each listed part's activity decided, the grade always suffices to answer
whether the all-parts whole is active. Lists may also be empty. -/
theorem grade_answers_intact {F C : Type} {W : Web F C} {parts : List F} {w : F}
    (whole : W.AllWhole (· ∈ parts) w)
    (decided : ∀ t p, p ∈ parts → Decided (W.active t p)) :
    ∃ J, «共应» (SameGrade W parts) (Correct (fun t => W.active t w)) J := by
  apply (common_answer_iff _ _).mpr
  constructor
  · intro t
    obtain ⟨n, grade⟩ := counts_iff_decided.mpr (decided t)
    have exactGrade := (Web.Grade.eq_length_iff (W := W) grade).trans (whole t).symm
    cases Nat.decEq n parts.length with
    | isTrue full => exact Or.inl (exactGrade.mp full)
    | isFalse short => exact Or.inr (fun active => short (exactGrade.mpr active))
  · intro t u same
    obtain ⟨_, before, after⟩ := same
    exact (whole t).trans (before.eq_length_iff.symm.trans (after.eq_length_iff.trans (whole u).symm))

/-- On the same rafter history the grade supports the report, while the observation
"some part remains" at steps zero and one cannot support it. -/
theorem rafters_distinguish_readings :
    (∃ J, «共应» (SameGrade Rafters.web Rafters.rafters)
      (Correct (fun t => Rafters.web.active t .house)) J) ∧
    ¬ ∃ J, «共应» (fun t u => Rafters.web.active t .remains ↔ Rafters.web.active u .remains)
      (Correct (fun t => Rafters.web.active t .house)) J := by
  refine ⟨grade_answers_intact Rafters.house (fun t p _ => Rafters.decided t p), ?_⟩
  intro response
  have agrees := ((common_answer_iff _ _).mp response).2
  have after := Rafters.taken.2.2 1 Nat.zero_lt_one
  have same : Rafters.web.active 0 .remains ↔ Rafters.web.active 1 .remains :=
    ⟨fun _ => after.2.2.1, fun _ => trivial⟩
  exact after.2.2.2 ((agrees 0 1 same).mp Rafters.taken.1.1)

namespace RafterCounts

/-- The standing-rafter and missing-rafter descriptions both answer questions of
the form "are there exactly n rafters standing?" on the given house history. -/
def standing : Presentations.Presentation Nat Nat Nat :=
  ⟨fun t => match t with | 0 => 3 | _ + 1 => 2, fun k n => k = n⟩

def missing : Presentations.Presentation Nat Nat Nat :=
  ⟨fun t => 3 - standing.encode t, fun k n => 3 - k = n⟩

theorem standing_grade (t : Nat) : Rafters.web.Grade Rafters.rafters t (standing.encode t) := by
  cases t with
  | zero => exact Counts.of_all ((Rafters.house 0).mp Rafters.taken.1.1)
  | succ t => exact (Rafters.taken.2.2 _ (Nat.succ_pos t)).1

/-- The very same admissible yes/no regions work whether each step is described
by its number of standing rafters or by its number of missing rafters. -/
theorem standing_and_missing_share_response :
    ∃ J, «共应» (fun s t => standing.encode s = standing.encode t)
          (Correct (fun t => Rafters.web.active t .house)) J ∧
        «共应» (fun s t => missing.encode s = missing.encode t)
          (Correct (fun t => Rafters.web.active t .house)) J := by
  have exactStanding : Presentations.Exact (Rafters.web.Grade Rafters.rafters) standing :=
    fun t n => ⟨fun eq => eq ▸ standing_grade t, fun grade => Counts.unique (standing_grade t) grade⟩
  have reducedStanding : Presentations.Reduced (Rafters.web.Grade Rafters.rafters) standing :=
    fun s t same => Counts.unique ((same _).mp (standing_grade s)) (standing_grade t)
  have recover : ∀ t, 3 - missing.encode t = standing.encode t := by
    intro t
    cases t <;> rfl
  have exactMissing : Presentations.Exact (Rafters.web.Grade Rafters.rafters) missing :=
    fun t n => ⟨fun h => (exactStanding t n).mp ((recover t).symm.trans h),
      fun grade => (recover t).trans ((exactStanding t n).mpr grade)⟩
  have reducedMissing : Presentations.Reduced (Rafters.web.Grade Rafters.rafters) missing :=
    fun s t same => congrArg (3 - ·) (reducedStanding s t same)
  obtain ⟨J, gradeResponse⟩ := rafters_distinguish_readings.1
  have standingResponse := «共应之细» (E' := fun s t => standing.encode s = standing.encode t)
    (fun s t same => ⟨_, standing_grade s, (exactStanding t _).mp same.symm⟩) gradeResponse
  exact ⟨J, standingResponse, (PresentationResponse.exact_reduced_common_response
    exactStanding reducedStanding exactMissing reducedMissing _ J).mp standingResponse⟩

end RafterCounts

namespace OnSiteProbe

/-! A hypothetical extension made after the wording probe. Its four inspections add installed
replacements and keep every removed original on site. These are assumptions of this example;
the two-stage `Rafters.web` above supplies neither replacement nor storage facts. -/

inductive Inspection where
  | first | second | third | fourth

def originalsInstalled : Inspection → Nat
  | .first => 3
  | .second => 2
  | .third => 2
  | .fourth => 0

def replacementsInstalled : Inspection → Nat
  | .first | .second => 0
  | .third => 1
  | .fourth => 3

def installed (s : Inspection) : Nat := originalsInstalled s + replacementsInstalled s

/-- All three originals are physically present, including those taken out and stored. -/
def onSite (s : Inspection) : Nat := 3 + replacementsInstalled s

/-- At the second inspection the installed count is two and the on-site count is three.
Only the on-site count can always answer whether an original is still installed in this
four-inspection model. -/
theorem storage_changes_answerability :
    installed .second ≠ onSite .second ∧
    (¬ ∃ J, «共应» (fun s t => installed s = installed t)
      (Correct (fun s => 0 < originalsInstalled s)) J) ∧
    (∃ J, «共应» (fun s t => onSite s = onSite t)
      (Correct (fun s => 0 < originalsInstalled s)) J) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro common
    have agree := ((common_answer_iff _ _).mp common).2
    have original := (agree .first .fourth rfl).mp (by decide)
    exact (Nat.lt_irrefl 0) original
  · apply (common_answer_iff _ _).mpr
    have underSix (s : Inspection) : 0 < originalsInstalled s ↔ onSite s < 6 := by
      cases s <;> decide
    refine ⟨fun s => ?_, fun s t same => ?_⟩
    · exact Decidable.em _
    · exact (underSix s).trans (same ▸ (underSix t).symm)

end OnSiteProbe

end Becoming.WholeReading
