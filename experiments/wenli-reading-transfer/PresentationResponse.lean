import Becoming.Presentations
import Becoming.CommonResponse

/-!
# Which responses do two presentations support?

AI-written local experiment. A presentation encodes situations and answers a specified family
of questions. Exactness means it answers each question correctly; reduction means it gives the
same code to situations with the same answers. A common response gives at least one admissible
act at each situation and offers the same acts at every situation with the same code.

The admissibility relation is supplied by whoever poses the problem. Whether a human expression
or a case has been adequately represented remains a separate question.
-/

namespace Becoming.PresentationResponse

open Presentations

universe u v w x y z

variable {M : Type u} {Q : Type v} {C : Type w} {D : Type x} {A : Type y}

/-- Two exact reduced presentations of the same answers support the very same response relation.
The codes may have different types, and a response can offer more than one admissible act. -/
theorem exact_reduced_common_response {answers : M → Q → Prop}
    {p : Presentation M Q C} {r : Presentation M Q D}
    (hp : Exact answers p) (rp : Reduced answers p) (hr : Exact answers r) (rr : Reduced answers r)
    (G J : A → M → Prop) :
    «共应» (fun s t => p.encode s = p.encode t) G J ↔
      «共应» (fun s t => r.encode s = r.encode t) G J := by
  have same := reduced_presentations_same_kernel hp rp hr rr
  exact ⟨«共应之细» (fun s t => (same s t).mpr), «共应之细» (fun s t => (same s t).mp)⟩

/-- A new presentation which answers all the old questions retains every old common response,
provided that the old presentation was reduced and the new one is exact. -/
theorem extending_questions_preserves_common_response {Q' : Type z}
    {oldAnswers : M → Q → Prop} {newAnswers : M → Q' → Prop}
    {p : Presentation M Q C} {r : Presentation M Q' D}
    (rp : Reduced oldAnswers p) (hr : Exact newAnswers r)
    (keep : Q → Q') (agrees : ∀ m q, oldAnswers m q ↔ newAnswers m (keep q))
    {G J : A → M → Prop} (common : «共应» (fun s t => p.encode s = p.encode t) G J) :
    «共应» (fun s t => r.encode s = r.encode t) G J := by
  apply «共应之细» _ common
  intro s t same
  exact rp s t fun q =>
    (agrees s q).trans ((equal_codes_same_answers hr same (keep q)).trans (agrees t q).symm)

/-- Two question languages can carry the same responses even with different question and code
types. Each translation preserves the answer to its input question at every situation. Neither
translation needs to undo the other: synonymous questions can go to the same question. -/
theorem translated_questions_share_common_response {Q' : Type z}
    {leftAnswers : M → Q → Prop} {rightAnswers : M → Q' → Prop}
    {p : Presentation M Q C} {r : Presentation M Q' D}
    (hp : Exact leftAnswers p) (rp : Reduced leftAnswers p)
    (hr : Exact rightAnswers r) (rr : Reduced rightAnswers r)
    (forward : Q → Q') (backward : Q' → Q)
    (forward_agrees : ∀ m q, leftAnswers m q ↔ rightAnswers m (forward q))
    (backward_agrees : ∀ m q, rightAnswers m q ↔ leftAnswers m (backward q))
    (G J : A → M → Prop) :
    «共应» (fun s t => p.encode s = p.encode t) G J ↔
      «共应» (fun s t => r.encode s = r.encode t) G J :=
  ⟨extending_questions_preserves_common_response rp hr forward forward_agrees,
   extending_questions_preserves_common_response rr hp backward backward_agrees⟩

/-- One language asks whether the first bit is set. The other has two synonymous ways to ask
that question and stores the opposite bit as its code. No injection can carry its two questions
to the single question, yet the two readings support exactly the same response relations. -/
theorem synonymous_questions_share_common_response (G J : A → Bool × Bool → Prop) :
    (¬ ∃ f : Bool → Unit, ∀ b c, f b = f c → b = c) ∧
    («共应» (fun s t => short.encode s = short.encode t) G J ↔
      «共应» (fun s t : Bool × Bool => Bool.not s.1 = Bool.not t.1) G J) := by
  constructor
  · intro ⟨f, injective⟩
    exact Bool.noConfusion (injective false true (Subsingleton.elim _ _))
  · let synonyms : Bool × Bool → Bool → Prop := fun m _ => firstAnswers m ()
    let opposite : Presentation (Bool × Bool) Bool Bool :=
      ⟨fun m => !m.1, fun code _ => (!code) = true⟩
    have he : Exact synonyms opposite := by
      intro m q
      rcases m with ⟨bit, other⟩
      cases bit <;> exact Iff.rfl
    have hr : Reduced synonyms opposite := by
      intro m n same
      exact congrArg Bool.not (short_reduced m n (fun _ => same false))
    exact translated_questions_share_common_response short_exact short_reduced he hr
      (fun _ => false) (fun _ => ()) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) G J

/-- Refinement has an operational converse. Suppose every requirement expressible with the
coarse codes as acts, if achievable over the coarse reading, remains achievable over the fine
reading. Then the fine reading distinguishes everything the coarse reading distinguishes.
For the converse proof it suffices to ask for the old code itself as the act. -/
theorem refinement_iff_preserves_feasible_responses (coarse : M → C) (fine : M → D) :
    (∀ s t, fine s = fine t → coarse s = coarse t) ↔
      ∀ G : C → M → Prop,
        (∃ J, «共应» (fun s t => coarse s = coarse t) G J) →
        ∃ J, «共应» (fun s t => fine s = fine t) G J := by
  constructor
  · intro refines G h
    obtain ⟨J, common⟩ := h
    exact ⟨J, «共应之细» refines common⟩
  · intro preserves
    apply («映应共应当且仅当同读同应» fine coarse).mp
    exact preserves _ ((«映应共应当且仅当同读同应» coarse coarse).mpr (fun _ _ same => same))

/-- The retained two-bit example makes extension strict. The first bit alone cannot answer both
questions or support the requirement to return the second bit. Reading the pair supports it. -/
theorem second_question_changes_available_response :
    (¬ ∃ read : Bool → Bool → Prop, Exact bothAnswers ⟨Prod.fst, read⟩) ∧
    (¬ ∃ J, «共应» (fun s t => short.encode s = short.encode t)
      (fun a s => s.2 = a) J) ∧
    (∃ J, «共应» (fun s t : Bool × Bool => s = t) (fun a s => s.2 = a) J) := by
  refine ⟨first_summary_cannot_answer_both, ?_, ?_⟩
  · intro common
    have same := («映应共应当且仅当同读同应» short.encode Prod.snd).mp common
    exact Bool.noConfusion (same (false, false) (false, true) rfl)
  · exact («映应共应当且仅当同读同应» id Prod.snd).mpr (fun _ _ eq => congrArg Prod.snd eq)

end Becoming.PresentationResponse
