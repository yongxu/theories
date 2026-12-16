import OldCorrection
import PersonalRead

/-!
# When two separate checks do not authorize one decision

`OldCorrection` imports the original declarations and proof terms from
Keeping and OpenedCorrection. See check_decision_links.sh --correction.
The acceptable outcome is fixed throughout a comparison. A permission
set is shared by all situations. No dynamics of granting it are assumed.
-/

namespace PayoffCorrection

open Becoming.OpenedCorrection
open PersonalRead
open Dao.Analysis.Probability

variable {S O A : Type}

/-- The archived notion at a single configuration. -/
def Joint (read : S → O) (ok : S → A → Prop) (can : A → Prop) :=
  Correctable (fun _ : Unit => read) ok (fun _ => can) ()

/-- The first check ignores permission. The second ignores the need to
act from a reading. When do they always imply the joint requirement? -/
def Suffice (can : A → Prop) :=
  ∀ {T U : Type} (read : T → U) (ok : T → A → Prop),
    Joint read ok (fun _ => True) → (∀ t, ∃ a, ok t a ∧ can a) → Joint read ok can

/-- A refinement that preserves permission keeps every working policy,
via the original theorem. The policy need not use the extra detail. -/
theorem refineWith {read next : S → O} {ok : S → A → Prop} {can later : A → Prop}
    (forget : O → O) (r : ∀ s, forget (next s) = read s)
    (keep : ∀ a, can a → later a) (h : Joint read ok can) :
    Joint next ok later := by
  let reads (i : Bool) := if i then next else read
  let permissions (i : Bool) := if i then later else can
  exact finer_keeps (reading := reads) (executable := permissions)
    (x := false) (x' := true) (acceptable := ok) forget r keep h

/-- Complete classification for an arbitrary fixed permission set.
A failure needs at least two available actions and one excluded action. -/
theorem separateIff (can : A → Prop) :
    Suffice can ↔ (∀ a, can a) ∨ (∀ a b, can a → can b → a = b) := by
  constructor
  · intro combine
    by_cases all : ∀ a, can a
    · exact Or.inl all
    obtain ⟨c, nc⟩ := not_forall.mp all
    right
    intro a b ha hb
    let pick (i : Bool) := if i then b else a
    let ok (i : Bool) (j : A) := j = c ∨ j = pick i
    have free : Joint (fun _ : Bool => ()) ok (fun _ => True) :=
      ⟨fun _ => c, fun _ => ⟨.inl rfl, trivial⟩⟩
    have each (i) : ∃ j, ok i j ∧ can j :=
      ⟨pick i, .inr rfl, by cases i <;> assumption⟩
    obtain ⟨f, h⟩ := combine _ _ free each
    have diff : f () ≠ c := fun eq => nc (eq ▸ (h false).2)
    have left : f () = a := (h false).1.resolve_left diff
    have right : f () = b := (h true).1.resolve_left diff
    exact left.symm.trans right
  · rintro (all | unique) T U read ok free each
    · exact refineWith id (fun _ => rfl) (fun j _ => all j) free
    · by_cases hs : ∃ _ : T, True
      · obtain ⟨s, _⟩ := hs
        obtain ⟨a, _, ha⟩ := each s
        refine ⟨fun _ => a, fun t => ?_⟩
        obtain ⟨b, hb, canb⟩ := each t
        exact ⟨(unique b a canb ha) ▸ hb, ha⟩
      · obtain ⟨f, _⟩ := free
        exact ⟨f, fun s => (hs ⟨s, trivial⟩).elim⟩

/-- The same D/P encounter in either population. The third option C
is represented by none. The two available roles are some false and some true. -/
def canPair (a : Option Bool) := a ≠ none

def ok (b t : ℝ) (i : Bool) (a : Option Bool) :=
  C b i - (match a with
    | none => C b i
    | some false => D b i
    | some true => P b i) ≤ t

theorem price (b t : ℝ) (i a : Bool) :
    ok b t i (some a) ↔ (if i = a then (3 / 10 : ℝ) else 1 / 2) ≤ t := by
  cases i <;> cases a <;>
    norm_num [ok, C, P, D, d, CostFromWen.rules, CostFromWen.share,
      Dao.Alignment.CoGovernance.wellMixedCoopPayoff,
      Dao.Alignment.CoGovernance.wellMixedDefPayoff,
      Dao.Alignment.CoGovernance.wellMixedPunPayoff] <;>
    constructor <;> intro h <;> linarith

variable {M : Type} [Fintype M]

/-- Possible situations include the message actually delivered.
Zero-probability messages impose no constraint. -/
def Seen (K : FinKernel Bool M) := {s : Bool × M // 0 < (K s.1).w s.2}

def fits (K : FinKernel Bool M) (b t : ℝ) (can : Option Bool → Prop) :=
  Joint (fun s : Seen K => s.val.2) (fun s => ok b t s.val.1) can

private theorem delivered (K : FinKernel Bool M) (i : Bool) :
    ∃ y, 0 < (K i).w y := by
  by_contra! h
  have hh : ∑ y, (K i).w y ≤ 0 := Finset.sum_nonpos fun y _ => h y
  rw [(K i).sumEqOne] at hh
  exact one_pos.not_ge hh

private theorem byMessage (K : FinKernel Bool M) (b t : ℝ) (can : Option Bool → Prop) :
    fits K b t can ↔ ∀ y : M, ∃ a, ∀ i, 0 < (K i).w y → ok b t i a ∧ can a := by
  have choice : Becoming.Viability.ChoiceOver M (Option Bool) := by
    intro R h
    exact ⟨fun m => Classical.choose (h m), fun m => Classical.choose_spec (h m)⟩
  unfold fits Joint
  rw [correctable_iff choice]
  constructor
  · intro h y
    obtain ⟨a, ha⟩ := h y
    exact ⟨a, fun i hi => ha ⟨(i, y), hi⟩ rfl⟩
  · intro h y
    obtain ⟨a, ha⟩ := h y
    exact ⟨a, fun s he => ha s.val.1 (he ▸ s.property)⟩

/-- A pointwise guarantee in every supported D/P encounter. The two
endpoints have different tie behavior. The expected loss is the one
already calculated from the same message channel in PersonalRead. -/
theorem toleranceIff (K : FinKernel Bool M) (b t : ℝ) :
    fits K b t canPair ↔ 3 / 10 ≤ t ∧ (1 / 2 ≤ t ∨ overlap K = 0) := by
  rw [byMessage]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := delivered K false
    obtain ⟨a, ha⟩ := h y
    have lower : 3 / 10 ≤ t := by
      obtain ⟨good, can⟩ := ha false hy
      match a with
      | none => exact (can rfl).elim
      | some j =>
        have bound := (price b t false j).mp good
        split at bound <;> linarith
    refine ⟨lower, or_iff_not_imp_left.mpr ?_⟩
    intro lt
    apply (zeroIff K).mpr
    rintro z ⟨hf, ht⟩
    obtain ⟨a, good⟩ := h z
    match a with
    | none => exact (good false hf).2 rfl
    | some false => exact lt ((price b t true false).mp (good true ht).1)
    | some true => exact lt ((price b t false true).mp (good false hf).1)
  · rintro ⟨low, high | sep⟩ y
    · refine ⟨some false, fun i _ => ⟨(price b t i false).mpr ?_, by simp [canPair]⟩⟩
      split <;> assumption
    · by_cases ht : 0 < (K true).w y
      · refine ⟨some true, fun i hi => ⟨?_, by simp [canPair]⟩⟩
        cases i
        · exact ((zeroIff K).mp sep y ⟨hi, ht⟩).elim
        · exact (price b t true true).mpr low
      · refine ⟨some false, fun i hi => ⟨?_, by simp [canPair]⟩⟩
        cases i
        · exact (price b t false false).mpr low
        · exact (ht hi).elim

/-- The two checks each succeed at the same fixed tolerance, but a person
receiving one message for both populations cannot implement the joint rule. -/
theorem separatePass (b : ℝ) :
    let k := CostFromWen.send CostFromWen.sole
    fits k b (3 / 10) (fun _ => True) ∧
    (∀ i, ∃ a, ok b (3 / 10) i a ∧ canPair a) ∧
    ¬ fits k b (3 / 10) canPair := by
  intro k
  refine ⟨⟨fun _ => none, fun s => ⟨?_, trivial⟩⟩, ?_, ?_⟩
  · simp only [ok, sub_self]
    norm_num
  · intro i
    exact ⟨some i, (price b _ i i).mpr (by simp), by simp [canPair]⟩
  · rw [toleranceIff, noSignal k rfl]
    norm_num

/-- On the two orders of the encounter, the same condition that removes
the information loss in expectation makes the sharp tolerance possible. -/
theorem bothOrders {N : Type} [Fintype N] (b : ℝ)
    (kd : FinKernel Bool M) (kp : FinKernel Bool N) :
    (fits kd b (3 / 10) canPair ∧ fits kp b (3 / 10) canPair) ↔
      available b kd kp = informed b := by
  have joined : (overlap kd = 0 ∧ overlap kp = 0) ↔ available b kd kp = informed b := by
    have h := PersonalRead.split b kd kp
    have p := unavailable b
    constructor
    · rintro ⟨e, f⟩
      linarith
    · intro eq
      constructor <;> linarith [(bounds kd).1, (bounds kp).1]
  rw [← joined, toleranceIff, toleranceIff]
  norm_num

#print axioms refineWith
#print axioms separateIff
#print axioms price
#print axioms toleranceIff
#print axioms separatePass
#print axioms bothOrders

end PayoffCorrection
