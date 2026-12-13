import RecipeGrounding
import Dao.Core.Observation

/-!
A record may depend on the whole run, including the actual input. The
reader gets the record, never the index of the run. "Both" means decoding
either possible input under the very same map that transmitted this one.
No assumption that the map persists to a later occasion is made.
-/
namespace UseSignal

open Dao.Core.Observation RecipeGrounding

/-- For distinct binary replies the reply to zero fixes the other row. -/
def inverse (zero : Bool) : Table := ⟨zero, !zero⟩

theorem fromZero (f : Bool → Bool) (distinct : f false ≠ f true) :
    selectDecoder (f false) (f true) = some (inverse (f false)) ∧
      Recovers f (inverse (f false)) := by
  have chosen : selectDecoder (f false) (f true) = some (inverse (f false)) := by
    cases h : f false <;> cases k : f true <;> simp [h, k] at distinct <;> decide
  exact ⟨chosen, actual_selected_decoder_recovers f _ chosen⟩

variable {S Q : Type} (B : S → Prop) (record : S → Q) (f : S → Bool → Bool)

/-- Which information suffices to choose one reader per record? The
two values must be distinct in every admitted run. In addition the record
must determine how zero would have been transmitted during actual use. -/
theorem bothIff :
    Response.Shared B record (fun s t => Recovers (f s) t) ↔
      (∀ s, B s → f s false ≠ f s true) ∧
      ∃ anchor : Q → Bool, ∀ s, B s → anchor (record s) = f s false := by
  have characterize (d : ∀ s, B s → f s false ≠ f s true) :=
    Response.sharedIffDecode B record (fun s t => Recovers (f s) t)
      (fun s => f s false) (fun t => t.read false) inverse
      (by
        intro s _ t good
        have h₀ := good false
        have h₁ := good true
        cases p : f s false <;> cases q : f s true <;> simp [p, q] at h₀ h₁ ⊢
        all_goals simp_all)
      (fun s b => (fromZero (f s) (d s b)).2)
  constructor
  · intro ok
    have d : ∀ s, B s → f s false ≠ f s true := by
      obtain ⟨read, works⟩ := ok
      exact fun s b eq => equal_reference_replies_preclude_any_decoder (f s) eq
        ⟨(read (record s)).read, works s b⟩
    exact ⟨d, (characterize d).mp ok⟩
  · exact fun ⟨d, get⟩ => (characterize d).mpr get

/-- Arbitrary correlations are allowed. If the record contains the raw reply
and each use is injective, the ability to recover just what happened is
already enough to construct the full reader for that use. -/
theorem actualIff (value : S → Bool) (raw : Q → Bool)
    (kept : ∀ s, B s → raw (record s) = f s (value s))
    (distinct : ∀ s, B s → f s false ≠ f s true) :
    (∃ answer : Q → Bool, ∀ s, B s → answer (record s) = value s) ↔
      Response.Shared B record (fun s t => Recovers (f s) t) := by
  constructor
  · rintro ⟨answer, right⟩
    refine (bothIff B record f).mpr ⟨distinct, fun q => raw q != answer q, ?_⟩
    intro s b
    change (raw (record s) != answer (record s)) = f s false
    rw [kept s b, right s b]
    have d := distinct s b
    cases hv : value s <;> cases h : f s false <;> cases k : f s true <;>
      simp [h, k] at d <;> decide
  · rintro ⟨read, good⟩
    refine ⟨fun q => (read q).read (raw q), fun s b => ?_⟩
    change (read (record s)).read (raw (record s)) = value s
    rw [kept s b]
    exact good s b (value s)

/-- If an entire family of signals passes through one unknown but injective
binary channel, the questions that can be answered for all families are
exactly the ones invariant under reversing every signal together. -/
theorem relativeIff {I A : Type} (ask : (I → Bool) → A) :
    (∃ read : (I → Bool) → A,
      ∀ x (g : Bool → Bool), g false ≠ g true → read (g ∘ x) = ask x) ↔
    ∀ x, ask (fun i => !(x i)) = ask x := by
  constructor
  · rintro ⟨read, h⟩ x
    exact (h (fun i => !(x i)) id (by decide)).symm.trans (h x Bool.not (by decide))
  · intro stable
    refine ⟨ask, fun x g d => ?_⟩
    cases p : g false <;> cases q : g true <;> simp [p,q] at d
    · have e : g ∘ x = x := by
        funext i
        change g (x i) = x i
        cases x i <;> assumption
      rw [e]
    · have e : g ∘ x = fun i => !(x i) := by
        funext i
        change g (x i) = !(x i)
        cases x i <;> assumption
      exact (congrArg ask e).trans (stable x)

theorem discrepancy (g : Bool → Bool) (d : g false ≠ g true) (x y : Bool) :
    (g x != g y) = (x != y) := by
  obtain ⟨read, h⟩ := (relativeIff (fun z : Bool → Bool => z false != z true)).mpr
    (by
      intro z
      change (Bool.not (z false) != Bool.not (z true)) = (z false != z true)
      cases z false <;> cases z true <;> rfl)
  let z := fun i : Bool => if i then y else x
  exact (h (g ∘ z) id (by decide)).symm.trans (h z g d)

/-- A third symbol, here named none, may stay fixed while the two
others swap. Both maps are their own inverses. Even knowing the raw
and true values on that fixed symbol does not settle the reader. -/
def three (b : Bool) : Option Bool → Option Bool := Option.map (transduction b)

theorem thirdSymbol :
    (∀ b x, three b (three b x) = x) ∧
    (∀ b, three b none = none) ∧
    ¬ ∃ read : Option Bool → Option Bool, ∀ b x, read (three b x) = x := by
  refine ⟨?_, fun _ => rfl, ?_⟩
  · intro b x
    cases x with
    | none => rfl
    | some x => cases b <;> cases x <;> rfl
  · rintro ⟨read, h⟩
    have e : some false = some true :=
      (h false (some false)).symm.trans (h true (some true))
    cases e

#print axioms fromZero
#print axioms bothIff
#print axioms actualIff
#print axioms relativeIff
#print axioms discrepancy
#print axioms thirdSymbol

end UseSignal
