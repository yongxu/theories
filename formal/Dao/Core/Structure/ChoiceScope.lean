import Dao.Core.Kernel.Continuation
import Dao.Core.Structure.OrderAndCycles

set_option genInjectivity false

/-!
# Which distinctions can be dropped at a handoff?

Work inside one information cell. The surviving public menu and the range
of admitted cases may change, but the success of each remaining action
in each remaining case is held fixed. The common action may be chosen
after those changes. A separate result considers changing a tie priority
after the report, with a single response function across all cells.

**Main theorem.** `shareIff`: a finite menu allows one shared action for every pointwise feasible
subrange if and only if every pair of menu actions has an upper bound in the menu under
`ContextDominates`.
**Main theorem.** `allMenusIff`: every finite menu allows sharing if and only if some safe total
preorder exists on actions.
-/
namespace Dao.Core.Structure.ChoiceScope

open Dao.Core.Kernel.Observation
open Dao.Core.Structure.OrderAndCycles

universe u v w z
variable {S : Type u} {A : Type v} {Q : Type w} {I : Type z}
  (ok : S → A → Prop)

/-- Any publicly specified subrange on which the goal remains attainable
pointwise admits one common action. An empty menu makes no demand. -/
def CanShare (menu : List A) : Prop :=
  ∀ _ : ∃ a, a ∈ menu, ∀ B : S → Prop,
    (∀ s, B s → ∃ a ∈ menu, ok s a) → ∃ a ∈ menu, ∀ s, B s → ok s a

/-- c serves every case served by either a or b, and possibly others. -/
def Covers (a b c : A) : Prop := ContextDominates ok a c ∧ ContextDominates ok b c

/-- In a finite menu pairwise upper bounds suffice. This is about pairs
of actions, not pairs of hidden states. No decision on success is used. -/
theorem shareIff (menu : List A) :
    CanShare ok menu ↔ ∀ a ∈ menu, ∀ b ∈ menu, ∃ c ∈ menu, Covers ok a b c := by
  constructor
  · intro share a ma b mb
    obtain ⟨c, mc, good⟩ := share ⟨a, ma⟩ (fun s => ok s a ∨ ok s b)
      (fun _ h => h.elim (fun ha => ⟨a, ma, ha⟩) (fun hb => ⟨b, mb, hb⟩))
    exact ⟨c, mc, fun s h => good s (.inl h), fun s h => good s (.inr h)⟩
  · rintro pair ⟨a, ma⟩ B each
    have fold : ∀ xs : List A, (∀ t ∈ xs, t ∈ menu) →
        ∃ c ∈ menu, ∀ t ∈ xs, ContextDominates ok t c := by
      intro xs
      induction xs with
      | nil => exact fun _ => ⟨a, ma, fun _ h => nomatch h⟩
      | cons x xs ih =>
        intro sub
        obtain ⟨y, my, most⟩ := ih (fun t mt => sub t (.tail _ mt))
        obtain ⟨c, mc, xc, yc⟩ := pair x (sub x (.head _)) y my
        refine ⟨c, mc, ?_⟩
        intro t mt
        cases mt with
        | head => exact xc
        | tail _ h => exact fun s ht => yc s (most t h s ht)
    obtain ⟨c, mc, best⟩ := fold menu (fun _ h => h)
    refine ⟨c, mc, ?_⟩
    intro s hs
    obtain ⟨x, mx, hx⟩ := each s hs
    exact best x mx s hx

/-- Two-action menus already force the condition for every finite menu.
On the right is the existing no-crossing criterion for a safe ranking. -/
theorem allMenusIff :
    (∀ menu, CanShare ok menu) ↔ ∃ p : TotalPreorder A, SafeOrder ok p.le := by
  apply Iff.trans _ (totalSafeIffNested ok).symm
  constructor
  · intro h a b
    obtain ⟨c, mc, ac, bc⟩ :=
      (shareIff ok [a,b]).mp (h _) a (.head _) b (.tail _ (.head _))
    cases mc with
    | head => exact .inr bc
    | tail _ mt =>
      cases mt with
      | head => exact .inl ac
      | tail _ m => cases m
  · intro nested menu
    apply (shareIff ok menu).mpr
    intro a ma b mb
    exact (nested a b).elim (fun ab => ⟨b, mb, ab, fun _ h => h⟩)
      (fun ba => ⟨a, ma, fun _ h => h, ba⟩)

/-- Restoring options preserves permission. Then every permitted menu
must retain a common replacement for each originally incomparable pair,
even a pair no longer on offer. Test this by putting the pair back.
No decision on dominance or enumeration of the full action space. -/
theorem withdrawalsIff (allowed : List A → Prop)
    (restore : ∀ m n, allowed m → (∀ a ∈ m, a ∈ n) → allowed n) :
    (∀ m, allowed m → CanShare ok m) ↔
      ∀ m, allowed m → ∀ a b, ContextDominates ok a b ∨ ContextDominates ok b a ∨
        ∃ c ∈ m, Covers ok a b c := by
  constructor
  · intro safe m hm a b
    have on := restore m (a :: b :: m) hm (fun _ h => .tail _ (.tail _ h))
    obtain ⟨c, mc, ac, bc⟩ := (shareIff ok _).mp (safe _ on)
      a (.head _) b (.tail _ (.head _))
    cases mc with
    | head => exact .inr (.inl bc)
    | tail _ h =>
      cases h with
      | head => exact .inl ac
      | tail _ rest => exact .inr (.inr ⟨c, rest, ac, bc⟩)
  · intro protect m hm
    apply (shareIff ok m).mpr
    intro a ma b mb
    rcases protect m hm a b with ab | ba | common
    · exact ⟨b, mb, ab, fun _ h => h⟩
    · exact ⟨a, ma, fun _ h => h, ba⟩
    · exact common

/-- When feasible, a preferred option must win. Otherwise any feasible
action remains acceptable. The report is made before the priority is known. -/
def Honors (B : S → Prop) (q : S → Q) (prefer : I → A) : Prop :=
  ∃ f : Q → Option I → A, ∀ s, B s →
    ok s (f (q s) none) ∧
    ∀ i, ok s (f (q s) (some i)) ∧ (ok s (prefer i) → f (q s) (some i) = prefer i)

/-- The added information cost of later priorities is exactly the ability
to read off feasibility of those options. No global choice of witnesses. -/
theorem prioritiesIff [DecidableEq A] (B : S → Prop) (q : S → Q) (prefer : I → A) :
    Honors ok B q prefer ↔ Response.Shared B q ok ∧
      ∃ test : Q → I → Bool, ∀ s, B s → ∀ i, test (q s) i = true ↔ ok s (prefer i) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun z => f z none, fun s hs => (hf s hs).1⟩,
      fun z i => decide (f z (some i) = prefer i), ?_⟩
    intro s hs i
    obtain ⟨good, wins⟩ := (hf s hs).2 i
    exact ⟨fun e => of_decide_eq_true e ▸ good, fun h => decide_eq_true (wins h)⟩
  · rintro ⟨⟨base, works⟩, test, exactAt⟩
    refine ⟨fun z req => match req with
      | none => base z
      | some i => if test z i then prefer i else base z, ?_⟩
    intro s hs
    refine ⟨works s hs, ?_⟩
    intro i
    change ok s (if test (q s) i then prefer i else base (q s)) ∧
      (ok s (prefer i) → (if test (q s) i then prefer i else base (q s)) = prefer i)
    by_cases h : test (q s) i = true
    · rw [if_pos h]
      exact ⟨(exactAt s hs i).mp h, fun _ => rfl⟩
    · rw [if_neg h]
      exact ⟨works s hs, fun yes => False.elim (h ((exactAt s hs i).mpr yes))⟩

/-- Two cases can share a message if some available action works for both. -/
def Together (menu : List A) (s t : S) : Prop :=
  ∃ a ∈ menu, ok s a ∧ ok t a

/-- Test the whole neighborhood, not only its pairs. If every case is
feasible, the neighborhoods then form the coarsest sufficient partition:
each neighborhood is served by one action, so any two neighbors are
themselves together. Any sufficient cell lies in such a neighborhood.
For finite menus this only needs upper bounds for OVERLAPPING supports. -/
theorem neighborhoodsIff (menu : List A) [∀ s a, Decidable (ok s a)]
    (feasible : ∀ s, ∃ a ∈ menu, ok s a) :
    (∀ s, ∃ c ∈ menu, ∀ t, Together ok menu s t → ok t c) ↔
      ∀ a ∈ menu, ∀ b ∈ menu, ∀ s, ok s a → ok s b →
        ∃ c ∈ menu, Covers ok a b c := by
  constructor
  · intro neighborhoods a ma b mb s ha hb
    obtain ⟨c, mc, h⟩ := neighborhoods s
    exact ⟨c, mc, fun t ht => h t ⟨a, ma, ha, ht⟩, fun t ht => h t ⟨b, mb, hb, ht⟩⟩
  · intro joint s
    have share : CanShare (fun t a => ok s a ∧ ok t a) menu := by
      apply (shareIff _ _).mpr
      intro a ma b mb
      by_cases ha : ok s a
      · by_cases hb : ok s b
        · obtain ⟨c, mc, ac, bc⟩ := joint a ma b mb s ha hb
          exact ⟨c, mc, fun t h => ⟨ac s ha, ac t h.2⟩, fun t h => ⟨bc s hb, bc t h.2⟩⟩
        · exact ⟨a, ma, fun _ h => h, fun _ h => (hb h.1).elim⟩
      · exact ⟨b, mb, fun _ h => (ha h.1).elim, fun _ h => h⟩
    obtain ⟨a, ma, _⟩ := feasible s
    obtain ⟨c, mc, hc⟩ := share ⟨a, ma⟩ (Together ok menu s) (fun _ h => h)
    exact ⟨c, mc, fun t h => (hc t h).2⟩

end Dao.Core.Structure.ChoiceScope

namespace Dao.Core.Structure.ChoiceScope.Reopen

open Dao.Core.Kernel

universe u v w x

variable {Q : Type u} {A : Type v} {I : Type w}
  (C : I → (Q → A) → Prop) (H K : List (Q × A))

/-- All replies are retained, including repeated questions. -/
def Fits (f : Q → A) (history : List (Q × A)) : Prop :=
  ∀ a ∈ history, f a.1 = a.2

def Live (i : I) (history : List (Q × A)) : Prop :=
  ∃ f, C i f ∧ Fits f history

/-- Agreement on every candidate in the union of the reviewable families. -/
def SameFits : Prop :=
  ∀ i f, C i f → (Fits f H ↔ Fits f K)

private theorem fitsCons {f : Q → A} {a : Q × A} {h : List (Q × A)} :
    Fits f (a :: h) ↔ f a.1 = a.2 ∧ Fits f h := by
  refine ⟨fun e => ⟨e _ (.head _), fun b m => e b (.tail _ m)⟩, ?_⟩
  rintro ⟨e, rest⟩ b m
  cases m with
  | head => exact e
  | tail _ m => exact rest b m

/-- For each old reply in K, append the answer f would give. Any survivor
in K must respect both replies to that question. The survivor may vary. -/
private theorem transfer
    (probe : ∀ i a, Live C i (a :: H) → Live C i (a :: K))
    {i : I} {f : Q → A} (member : C i f) (fit : Fits f H) : Fits f K := by
  intro a m
  obtain ⟨g, _, hg⟩ := probe i (a.1, f a.1) ⟨f, member, fitsCons.mpr ⟨rfl, fit⟩⟩
  obtain ⟨new, old⟩ := fitsCons.mp hg
  exact new.symm.trans (old a m)

private theorem fitsOfOne (e : ∀ i a, Live C i (a :: H) ↔ Live C i (a :: K)) :
    SameFits C H K :=
  fun _ _ m => ⟨transfer C H K (fun i a => (e i a).mp) m,
    transfer C K H (fun i a => (e i a).mpr) m⟩

theorem sameIffFits :
    Continuation.Same (fun h a => a :: h) (Live C) H K ↔ SameFits C H K := by
  refine ⟨?_, Continuation.sameOfClosed (SameFits C) ?_ ?_ H K⟩
  · exact fun e => fitsOfOne C H K (fun i a => e ([a], i))
  · intro _ _ e i
    exact ⟨fun ⟨f, m, h⟩ => ⟨f, m, (e i f m).mp h⟩,
           fun ⟨f, m, h⟩ => ⟨f, m, (e i f m).mpr h⟩⟩
  · intro _ _ e a i f m
    exact fitsCons.trans ((and_congr_right fun _ => e i f m).trans fitsCons.symm)

/-- All singleton extensions suffice, even when no question exists. This is
a comparison over possible replies, not a procedure for finding a witness. -/
theorem sameIffOne :
    Continuation.Same (fun h a => a :: h) (Live C) H K ↔
      ∀ i a, Live C i (a :: H) ↔ Live C i (a :: K) :=
  ⟨fun e i a => e ([a], i), fun e => (sameIffFits C H K).mpr (fitsOfOne C H K e)⟩

/-- Decoding from an old name does not imply the name itself can be updated. -/
theorem exactSummaryIffFits {N : Type x} (name : List (Q × A) → N) :
    Observation.ExactSummary (Continuation.after (fun h a => a :: h) (Live C)) name ↔
      ∀ h k, name h = name k → SameFits C h k :=
  (Continuation.exactSummaryIffSame _ _ name).trans
    ⟨fun e h k eq => (sameIffFits C h k).mp (e h k eq),
     fun e h k eq => (sameIffFits C h k).mpr (e h k eq)⟩

end Dao.Core.Structure.ChoiceScope.Reopen
