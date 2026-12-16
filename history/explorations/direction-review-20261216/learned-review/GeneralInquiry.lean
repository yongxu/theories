import InquirySufficiency
import Dao.Core.Observation

/-!
The archive's inquiry process with arbitrary readings and arbitrary
terminal responses. A step need not be deterministic. The observation
is made *after* the step, which must be available and safe beforehand.
-/
namespace GeneralInquiry

open Generative Generative.InquirySufficiency
universe u v w x y
variable {S : Type u} {A : Type v} {R : Type w} {O : Type x} {M : Type y}

/-- The same total decision rule as in the formal core. -/
abbrev Shared := @Dao.Core.Observation.Response.Shared S O R

/-- Unused readings also need a response. Choice enters only when
assembling one function from pointwise existential witnesses. -/
theorem sharedIff (B : S → Prop) (read : S → O) (acceptable : S → R → Prop) :
    Shared B read acceptable ↔
      ∀ o, ∃ r, ∀ s, B s → read s = o → acceptable s r := by
  refine (Dao.Core.Observation.Response.sharedIffCommon B read acceptable).trans ?_
  exact ⟨fun ⟨choose,h⟩ o => ⟨choose o,h o⟩,fun h => Classical.axiomOfChoice h⟩

/-- Pairwise compatibility can be misleading even for a single decision. -/
theorem pairsDoNotSuffice :
    (∀ s t : Fin 3, ∃ r : Fin 3, r ≠ s ∧ r ≠ t) ∧
    ¬ Shared (fun _ : Fin 3 => True) (fun _ => ()) (fun s r => r ≠ s) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨choose,h⟩
  exact h (choose ()) trivial rfl

inductive Plan (A : Type v) (R : Type w) (O : Type x) : Nat → Type (max v w x)
  | unavailable {n} : Plan A R O n
  | stop {n} (r : R) : Plan A R O n
  | probe {n} (a : A) (branch : O → Plan A R O n) : Plan A R O (n+1)

variable (P : Process S A) (safe : S → A → S → Prop)
  (read : S → A → S → O) (finish : S → R → Prop)

/-- Operational semantics from a *single* actual state. All allowed
    transitions are covered. Running out of actions does not count as success. -/
def Works : {n : Nat} → Plan A R O n → S → Prop
  | _, .unavailable, _ => False
  | _, .stop r, s => finish s r
  | _, .probe a more, s => Enabled P s a ∧
      ∀ t, P.step s a t → safe s a t ∧ Works (more (read s a t)) t

def after (B : S → Prop) (a : A) (o : O) (t : S) :=
  ∃ s, B s ∧ P.step s a t ∧ read s a t = o

/-- Backwards calculation on the set of possible states. Empty branches
    can be skipped, but an empty initial set does not certify a task. -/
def Ready : Nat → (S → Prop) → Prop
  | 0, B => InhabitedBelief B ∧ ∃ r, ∀ s, B s → finish s r
  | n+1, B => InhabitedBelief B ∧
      ((∃ r, ∀ s, B s → finish s r) ∨
       ∃ a, InquiryAdmissible P safe B a ∧ ∀ o,
         EmptyBelief (after P read B a o) ∨ Ready n (after P read B a o))

/-- Sending only a compressed reading at this step merges the corresponding
    successor sets. Later observations still use read. -/
theorem taggedStep (B : S → Prop) (a : A) (n : Nat) (tag : O → M) :
    (∃ next : M → Plan A R O n, ∀ s, B s →
      Works P safe read finish (.probe a (fun o => next (tag o))) s) ↔
    InquiryAdmissible P safe B a ∧
      ∀ m, ∃ plan : Plan A R O n, ∀ t,
        after P (fun s i z => tag (read s i z)) B a m t →
        Works P safe read finish plan t := by
  -- The record belongs to a transition. Keeping only its endpoint here
  -- would silently assume that the reading is independent of its source.
  let reached (e : S × S) := B e.1 ∧ P.step e.1 a e.2
  let message (e : S × S) := tag (read e.1 a e.2)
  let works (e : S × S) (p : Plan A R O n) := Works P safe read finish p e.2
  have rule := sharedIff reached message works
  constructor
  · rintro ⟨next,h⟩
    have use : Shared reached message works :=
      ⟨next,fun e r => ((h _ r.1).2 _ r.2).2⟩
    refine ⟨fun s b => ⟨(h s b).1,fun t e => ((h s b).2 t e).1⟩,?_⟩
    intro m
    obtain ⟨plan,ok⟩ := rule.mp use m
    refine ⟨plan,?_⟩
    rintro t ⟨s,b,e,hm⟩
    exact ok (s,t) ⟨b,e⟩ hm
  · rintro ⟨ok,plans⟩
    have use : Shared reached message works := by
      apply rule.mpr
      intro m
      obtain ⟨plan,h⟩ := plans m
      exact ⟨plan,fun e r hm => h _ ⟨e.1,r.1,r.2,hm⟩⟩
    obtain ⟨next,h⟩ := use
    exact ⟨next,fun s b => ⟨(ok s b).1,fun t e =>
      ⟨(ok s b).2 t e,h (s,t) ⟨b,e⟩⟩⟩⟩

theorem readyIff (n : Nat) (B : S → Prop) :
    Ready P safe read finish n B ↔
      InhabitedBelief B ∧ ∃ plan : Plan A R O n, ∀ s, B s → Works P safe read finish plan s := by
  induction n generalizing B with
  | zero =>
    constructor
    · rintro ⟨b,r,h⟩
      exact ⟨b,.stop r,h⟩
    · rintro ⟨⟨s,b⟩,p,h⟩
      cases p with
      | unavailable => exact False.elim (h s b)
      | stop r => exact ⟨⟨s,b⟩,r,h⟩
  | succ n ih =>
    constructor
    · rintro ⟨b,⟨r,h⟩|⟨a,ok,more⟩⟩
      · exact ⟨b,.stop r,h⟩
      · have plans : ∀ o, ∃ p : Plan A R O n, ∀ t, after P read B a o t →
            Works P safe read finish p t := by
          intro o
          rcases more o with empty|next
          · exact ⟨.unavailable,fun t b => empty t b⟩
          · exact ((ih _).mp next).2
        obtain ⟨next,h⟩ := (taggedStep P safe read finish B a n id).mpr ⟨ok,plans⟩
        exact ⟨b,.probe a next,h⟩
    · rintro ⟨⟨s,b⟩,p,h⟩
      cases p with
      | unavailable => exact False.elim (h s b)
      | stop r => exact ⟨⟨s,b⟩,.inl ⟨r,h⟩⟩
      | probe a next =>
        obtain ⟨ok,plans⟩ := (taggedStep P safe read finish B a n id).mp ⟨next,h⟩
        refine ⟨⟨s,b⟩,.inr ⟨a,ok,fun o => ?_⟩⟩
        by_cases live : InhabitedBelief (after P read B a o)
        · exact .inr ((ih _).mpr ⟨live,plans o⟩)
        · exact .inl (fun t e => live ⟨t,e⟩)

/-- Recover the actual archived predicate when readings are Fin k
    and terminal responses are prescribed lists of operations. -/
theorem finiteOriginal {k : Nat} (sense : S → A → S → Fin k)
    (goal : S → Prop) (response : R → List A) (n : Nat) (B : S → Prop) :
    Ready P safe sense (fun s r => Completes P safe goal s (response r)) n B ↔
      Sufficient P safe goal sense response n B := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    rw [Ready, Sufficient]
    simp only [ih]
    rfl

/-- With a deterministic first operation, classify when a single reading
    suffices. A response is chosen *after* the transition. -/
def once (B : S → Prop) (a : A) : Prop :=
  ∃ choose : O → R, ∀ s, B s →
    Works P safe read finish (n := 1) (.probe a (fun o => .stop (choose o))) s

theorem onceIff (step : S → A → S) (B : S → Prop) (a : A) :
    once ⟨fun s i t => t = step s i⟩ safe read finish B a ↔
      (∀ s, B s → safe s a (step s a)) ∧
      Shared B (fun s => read s a (step s a)) (fun s => finish (step s a)) := by
  constructor
  · rintro ⟨choose,h⟩
    exact ⟨fun s b => ((h s b).2 _ rfl).1,choose,fun s b => ((h s b).2 _ rfl).2⟩
  · rintro ⟨ok,choose,h⟩
    refine ⟨choose,fun s b => ⟨⟨_,rfl⟩,?_⟩⟩
    rintro t rfl
    exact ⟨ok s b,h s b⟩

#print axioms sharedIff
#print axioms pairsDoNotSuffice
#print axioms taggedStep
#print axioms readyIff
#print axioms finiteOriginal
#print axioms onceIff
end GeneralInquiry
