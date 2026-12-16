import SameEncounters

/-!
A second use of the same contacts. The older memory transmits "I have
already sent", the newer one transmits parity. Both are updated even
when only one rule can initiate a reply.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew.Together
open Composite Finset
open JointDecision.Attempts.Futures
open Handoff Handoff.Four Handoff.Four.Local
set_option maxRecDepth 4096
variable {T : State M} {μ : Shared.Field M} {q : Bool}

def spoke : List Change → Bool
  | [] => false
  | .first::L => spoke L
  | .second::_ => true

def before (q : Bool) (μ : Shared.Field M) :=
  (μ a).sent = q ∧ (μ c).sent = true ∧ μ f = ⟨true,0⟩

def settled (q : Bool) (μ : Shared.Field M) :=
  (μ a).sent = true ∧ (μ c).sent = true ∧ μ f = ⟨true,if q then 2 else 3⟩

theorem hidden (p : before q μ) (L : List Change) (live : Live T (L.map Change.call)) :
    before (q || spoke L) (Shared.written T μ (L.map Change.call)) := by
  induction L generalizing q T μ with
  | nil => simpa [spoke,Shared.written] using p
  | cons j L ih =>
    cases j
    · have on : enabled T e d := live.1
      rw [List.map_cons,Change.call,Shared.written,Shared.tick,if_pos on]
      apply ih (q := q) _ live.2
      have same (i : M) (l : i ≠ e) (r : i ≠ d) (out : i ≠ e*d) :=
        Shared.untouched μ i l r out
      rw [before,same a (by decide) (by decide) (by decide),
        same c (by decide) (by decide) (by decide),same f (by decide) (by decide) (by decide)]
      exact p
    · have on : enabled T a h := live.1
      have next : before true (Shared.exchange μ a h) := by
        rw [before,Shared.sendSide,Shared.untouched μ c (by decide) (by decide) (by decide),
          Shared.untouched μ f (by decide) (by decide) (by decide)]
        exact ⟨rfl,p.2⟩
      rw [List.map_cons,Change.call,Shared.written,Shared.tick,if_pos on,spoke,Bool.or_true]
      exact ih next live.2

theorem firstPair (p : before q μ) (on : enabled T a f) :
    settled q (Shared.written T μ [(a,f),(a,f)]) := by
  rw [Shared.written,Shared.written,Shared.written,Shared.tick,if_pos (stay on),
    Shared.tick,if_pos on,settled,Shared.sendSide,
    Shared.untouched _ c (by decide) (by decide) (by decide),
    Shared.untouched μ c (by decide) (by decide) (by decide),
    Shared.getSide _ on.2.2,Shared.getSide μ on.2.2,Shared.sendSide,p.1,p.2.2]
  refine ⟨rfl,p.2.1,?_⟩
  cases q <;> rfl

theorem persists (p : settled q μ) {x y : M} (m : (x,y) ∈ allowed) :
    settled q (Shared.tick T μ x y) := by
  rw [Shared.tick]
  split
  next on =>
    have sides : ∀ z ∈ allowed, a ≠ z.2 ∧ a ≠ z.1*z.2 ∧ c ≠ z.2 ∧ c ≠ z.1*z.2 ∧
        f ≠ z.1 ∧ f ≠ z.1*z.2 ∧ (z.2 = f → z.1 = a ∨ z.1 = c) := by decide
    obtain ⟨ar,ak,cr,ck,fl,fk,sender⟩ := sides (x,y) m
    have keep (i : M) (r : i ≠ y) (k : i ≠ x*y) (old : (μ i).sent = true) :
        (Shared.exchange μ x y i).sent = true := by
      by_cases l : i = x
      · subst i
        rw [Shared.sendSide]
        rfl
      rwa [Shared.untouched _ _ l r k]
    refine ⟨keep a ar ak p.1,keep c cr ck p.2.1,?_⟩
    by_cases right : y = f
    · have either : x = a ∨ x = c := sender right
      have bit : (μ x).sent = true := either.elim
        (fun e => e.symm ▸ p.1) (fun e => e.symm ▸ p.2.1)
      subst y
      rw [Shared.getSide _ on.2.2,bit,p.2.2]
      cases q <;> rfl
    rw [Shared.untouched _ _ fl (Ne.symm right) fk]
    exact p.2.2
  exact p

theorem through (p : settled q μ) (S : State M) (L : Script M)
    (uses : ∀ i ∈ L, i ∈ allowed) : settled q (Shared.written S μ L) := by
  induction L generalizing S μ with
  | nil => exact p
  | cons i is ih =>
    obtain ⟨x,y⟩ := i
    exact ih (persists p (uses _ (List.mem_cons_self ..))) _
      (fun _ m => uses _ (List.mem_cons_of_mem _ m))

end ContinuationChoice.Encounter.Field.Renew.Together
