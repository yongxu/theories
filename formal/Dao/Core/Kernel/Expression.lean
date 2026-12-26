import Dao.Core.Kernel.Continuation

set_option autoImplicit false
set_option genInjectivity false

/-!
# When are two expressions one?

**Main theorem.** `alikeIffReplaceable`: two texts are equivalent under `Alike` if and only if either can replace the other inside every longer text from every situation for every final question.

`Continuation.Same` says when two *situations* need not be told apart. Here the same tests are read
from the other side: when need two *texts* not be told apart? A sign acts on a situation, a text is
a finite run of signs, and a question is asked at the end.

* `alikeIffReplaceable`: two texts are one expression exactly when either can replace the other
  inside every longer text. `alikeAppend`: so the meaning of a whole is fixed by its parts.
* `agreeIff`: two readers who take texts one sign after another agree on every text exactly when they
  agree on what each sign does in every situation. `orderAlsoShared` and `wholeNamesEachNeeded` say
  what this rests on.
* `Settled`: which unseen cases does a record settle? Cases treated as one with a seen case
  (`settledByMergingIff`), and cases built from signs already heard in every situation
  (`settledByParts`). A sign never heard stays open (`unheardStaysOpen`), and a sign heard in one
  situation only can stay open too (`onceIsNotEnough`).

Texts act one after another, so a sentence whose halves interlock is outside this module. The same
law for contexts with a hole on both sides of a tree is argued on paper in
`docs/design/WEN-COMPOSITION.zh.md`, section 3.3.
-/

namespace Dao.Core.Kernel.Expression

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Continuation

universe u v w x

variable {S : Type u} {A : Type v} {C : Type w}

/-! ## One expression -/

/-- The situation a text leaves behind. -/
def said (step : S → A → S) (s : S) (text : List A) : S :=
  text.foldl step s

/-- Reading two texts one after the other is reading them joined. -/
theorem saidAppend (step : S → A → S) (p q : List A) (s : S) :
    said step s (p ++ q) = said step (said step s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih => exact ih (step s a)

/-- Situations that need not be told apart from one between them need not be told apart. -/
theorem sameTrans {step : S → A → S} {ask : C → S → Prop} {r s t : S}
    (h : Same step ask r s) (k : Same step ask s t) : Same step ask r t :=
  fun c => (h c).trans (k c)

/-- **Situations merged now stay merged after any text**, so what was learned in one holds in the
other. -/
theorem sameSaid {step : S → A → S} {ask : C → S → Prop} {s t : S} (h : Same step ask s t)
    (text : List A) : Same step ask (said step s text) (said step t text) := by
  induction text generalizing s t with
  | nil => exact h
  | cons a text ih => exact ih (sameStep h a)

/-- Two texts are one expression: from every situation they lead to situations that no later text
and question tell apart. -/
def Alike (step : S → A → S) (ask : C → S → Prop) (p q : List A) : Prop :=
  ∀ s, Same step ask (said step s p) (said step s q)

/-- **Two texts are one expression exactly when either can replace the other** inside every longer
text, in every situation, whatever is asked at the end. -/
theorem alikeIffReplaceable (step : S → A → S) (ask : C → S → Prop) (p q : List A) :
    Alike step ask p q ↔ ∀ (before later : List A) (c : C) (s : S),
      ask c (said step s (before ++ (p ++ later))) ↔
        ask c (said step s (before ++ (q ++ later))) := by
  constructor
  · intro h before later c s
    rw [saidAppend, saidAppend, saidAppend step before, saidAppend step q]
    exact h (said step s before) (later, c)
  · rintro h s ⟨later, c⟩
    have k := h [] later c s
    rw [List.nil_append, List.nil_append, saidAppend, saidAppend] at k
    exact k

/-- **The meaning of a whole is fixed by the meanings of its parts.** -/
theorem alikeAppend {step : S → A → S} {ask : C → S → Prop} {p p' q q' : List A}
    (h : Alike step ask p p') (k : Alike step ask q q') :
    Alike step ask (p ++ q) (p' ++ q') := by
  intro s
  rw [saidAppend, saidAppend]
  exact sameTrans (sameSaid (h s) q) (k (said step s p'))

/-- **With fewer questions, whatever was one expression stays one.** A question added later can part
what was merged. `Continuation.extensionIff` says exactly when no merged situations are parted, and
then no merged texts are either. -/
theorem fewerQuestions {D : Type x} {step : S → A → S} {ask : C → S → Prop} (pick : D → C)
    {p q : List A} (h : Alike step ask p q) : Alike step (fun d => ask (pick d)) p q :=
  fun s k => h s (k.1, pick k.2)

/-! ## Two readers -/

/-- **Agreement on the signs of a text is agreement on the text.** -/
theorem agreeOnText {mine yours : S → A → S} {ask : C → S → Prop} :
    ∀ (text : List A), (∀ a, a ∈ text → ∀ s, Same mine ask (mine s a) (yours s a)) →
      ∀ s, Same mine ask (said mine s text) (said yours s text)
  | [], _, _ => fun _ => Iff.rfl
  | a :: text, h, s =>
    sameTrans (sameSaid (h a (.head _) s) text)
      (agreeOnText text (fun b hb => h b (.tail _ hb)) (yours s a))

/-- **Agree on every sign and you agree on every text**, including texts neither has met. Both read
one sign after another, and they agree on what each sign does in every situation. The converse holds
because a sign is itself a text. -/
theorem agreeIff (mine yours : S → A → S) (ask : C → S → Prop) :
    (∀ a s, Same mine ask (mine s a) (yours s a)) ↔
      ∀ text s, Same mine ask (said mine s text) (said yours s text) :=
  ⟨fun h text => agreeOnText text fun a _ => h a, fun h a s => h [a] s⟩

/-- **The way of combining has to be shared too.** Of two readers who agree on every single sign,
one takes them forwards and one backwards. They part at a text of two signs. -/
theorem orderAlsoShared : ∃ mine yours : List Bool → List Bool,
    (∀ a, mine [a] = yours [a]) ∧ mine [true, false] ≠ yours [true, false] :=
  ⟨fun text => text, List.reverse, fun _ => rfl,
    fun h => Bool.noConfusion (congrArg (fun text => text.headD true) h)⟩

/-- **Names without parts must be agreed one by one.** For every name there is a reader who agrees
on all the others and is wrong on that one. -/
theorem wholeNamesEachNeeded {N : Type u} {M : Type v} [DecidableEq N] (mine : N → M) (n : N)
    (m : M) (hm : m ≠ mine n) :
    ∃ yours : N → M, (∀ k, k ≠ n → yours k = mine k) ∧ yours n ≠ mine n :=
  ⟨fun k => if k = n then m else mine k, fun _ hk => if_neg hk,
    fun h => hm ((if_pos rfl).symm.trans h)⟩

/-! ## What a record settles -/

/-- All rules still allowed that agree with the record agree at `c`.
`Dao.Alignment.Theory.SelfRevision.Settled` is the case where the allowed rules are the rising ones
and the record is a list of questions. -/
def Settled {X : Type u} {V : Type v} (allowed : (X → V) → Prop) (seen : X → Prop) (c : X) : Prop :=
  ∀ f g, allowed f → allowed g → (∀ d, seen d → f d = g d) → f c = g c

/-- **First way: treat cases as one.** If all we allow is that merged cases get the same answer, a
record settles exactly the cases merged with a seen one. -/
theorem settledByMergingIff {X : Type u} {M : Type w} {V : Type v} (merge : X → M)
    (seen : X → Prop) (c : X) (known : Decidable (∃ d, seen d ∧ merge d = merge c))
    [DecidableEq M] {a b : V} (hab : a ≠ b) :
    Settled (V := V) (fun f => ∀ d e, merge d = merge e → f d = f e) seen c ↔
      ∃ d, seen d ∧ merge d = merge c := by
  constructor
  · intro h
    match known with
    | isTrue yes => exact yes
    | isFalse no =>
      refine absurd ((h (fun _ => a) (fun d => if merge d = merge c then b else a)
        (fun _ _ _ => rfl) (fun d e k => ?_) (fun d hd => ?_)).trans (if_pos rfl)) hab
      · show (if merge d = merge c then b else a) = if merge e = merge c then b else a
        rw [k]
      · exact (if_neg fun k => no ⟨d, hd, k⟩).symm
  · rintro ⟨d, hd, k⟩ f g hf hg same
    exact (hf d c k).symm.trans ((same d hd).trans (hg d c k))

/-- The rules that read a text one sign after another. -/
def ByParts (f : S × List A → S) : Prop :=
  ∃ step : S → A → S, ∀ s text, f (s, text) = said step s text

/-- **Second way: build cases from parts.** If each sign of a text has been heard alone in every
situation, and the situation it left was seen, the text is settled, though it is merged with nothing
that was heard. -/
theorem settledByParts (heard : A → Prop) (text : List A) (h : ∀ a, a ∈ text → heard a) (s : S) :
    Settled ByParts (fun d : S × List A => ∃ a, heard a ∧ d.2 = [a]) (s, text) := by
  rintro f g ⟨p, hf⟩ ⟨q, hg⟩ same
  have parts : ∀ (text : List A), (∀ a, a ∈ text → heard a) → ∀ s, said p s text = said q s text := by
    intro text
    induction text with
    | nil => intro _ _; rfl
    | cons a text ih =>
      intro h s
      have one : p s a = q s a :=
        (hf s [a]).symm.trans ((same (s, [a]) ⟨a, h a (.head _), rfl⟩).trans (hg s [a]))
      show said p (p s a) text = said q (q s a) text
      rw [one]
      exact ih (fun b hb => h b (.tail _ hb)) (q s a)
  exact (hf s text).trans ((parts text h s).trans (hg s text).symm)

/-- **Hearing a sign in one situation is not enough.** One reader takes it to switch a lamp on, the
other to flip the lamp. With the lamp off they agree, and they part when the sign is said twice. -/
theorem onceIsNotEnough :
    ¬ Settled ByParts (fun d : Bool × List Unit => d = (false, [()])) (false, [(), ()]) := by
  intro h
  exact Bool.noConfusion (h (fun d => said (fun _ _ => true) d.1 d.2)
    (fun d => said (fun s _ => !s) d.1 d.2) ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
    fun d hd => hd ▸ rfl)

/-- **A sign never heard stays open**, even for a reader who builds from parts and has heard every
text without it. -/
theorem unheardStaysOpen [DecidableEq A] (a : A) {s t : S} (hst : s ≠ t) :
    ¬ Settled ByParts (fun d : S × List A => ¬ a ∈ d.2) (s, [a]) := by
  intro h
  let p : S → A → S := fun r _ => r
  let q : S → A → S := fun r b => if b = a then t else r
  have still : ∀ (text : List A), ¬ a ∈ text → ∀ r, said p r text = said q r text := by
    intro text
    induction text with
    | nil => intro _ _; rfl
    | cons b text ih =>
      intro no r
      have hb : b ≠ a := fun e => no (e ▸ .head _)
      show said p r text = said q (if b = a then t else r) text
      rw [if_neg hb]
      exact ih (fun k => no (.tail _ k)) r
  have e : s = if a = a then t else s :=
    h (fun d => said p d.1 d.2) (fun d => said q d.1 d.2) ⟨p, fun _ _ => rfl⟩ ⟨q, fun _ _ => rfl⟩
      (fun d hd => still d.2 hd d.1)
  exact hst (e.trans (if_pos rfl))

end Dao.Core.Kernel.Expression
