import WhereTwoAnswersBecomeInevitable

/-! The retained offer competes with the rest of the agenda. Use the actual choices at each reachable state, with no fairness assumption beyond taking a step when one is possible. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open AfterChoice Intrinsic

def process (t : Place G) : System (Place G) := ⟨t,Next⟩
def finishes (t v : Place G) := ends (process t) t v
def ensures (t : Place G) (P : Place G → Prop) :=
  ∀ v, finishes t v → P v

theorem apartRoot {b c : Place G} (t v : Place G) (p : (process t).Reach b c) :
    (process v).Reach b c := by
  induction p with
  | refl => exact .refl _
  | tail _ on ih => exact .tail ih on

theorem switch {a b : Place G} (t v : Place G) :
    ends (process t) a b ↔ ends (process v) a b :=
  ⟨fun h => ⟨apartRoot t v h.1,h.2⟩,fun h => ⟨apartRoot v t h.1,h.2⟩⟩

theorem stableAnswers {A : Type*} (t : Place G) (r : Place G → A) :
    finalAt (process t) r t ↔
    ∀ a b c, (process t).Reach t a → Next a b → Next a c →
      ∃ u v, ends (process t) b u ∧ ends (process t) c v ∧ r u = r v :=
  matching (D := process t) termination r

theorem forkAtMost {t : Place G} {P : Place G → Prop}
    (good : closed t → P t)
    (next : ∀ v, Next t v → ensures v P) : ensures t P := by
  intro w h
  rcases first h.1 with rfl|⟨v,st,tail⟩
  · exact good h.2
  exact next v st w ⟨apartRoot t v tail,h.2⟩

theorem precedes {t v : Place G} {P : Place G → Prop}
    (on : Next t v) (all : ensures t P) : ensures v P :=
  fun _ ok => all _ (fromBefore (.ofStep on) ((switch v t).mp ok))

theorem finalStop {t : Place G} {P : Place G → Prop}
    (no : closed t) : ensures t P ↔ P t :=
  ⟨fun h => h _ ⟨.refl _,no⟩,fun h => forkAtMost (fun _ => h) (fun a on => (no a on).elim)⟩

/-- Nobody can yet take the other initiative. -/
theorem sole {t : Place G} {P : Place G → Prop}
    (top : t.agenda = (x,y)::L)
    (off : ∀ p ∈ t.records, ¬enabled t.stock p.1 p.2) :
    ensures t P ↔ ensures (use t x y L) P := by
  refine ⟨precedes (.planned top),fun after => forkAtMost
    (fun h => (h _ (.planned top)).elim) ?_⟩
  intro a ha
  cases ha with
  | planned first => rw [top] at first; cases first; exact after
  | returnOf pending can => exact (off _ pending can).elim

theorem offered {s : State G} {μ : Field G} (on : enabled s x y)
    (L : Script G) (P : Place G → Prop) :
    let t := Place.mk s μ {(x,y)} L
    ensures t P ↔
    ensures (use t x y L) P ∧
      ∀ a b T, L = (a,b)::T → ensures (use t a b T) P := by
  intro t
  have nxt : Next t (use t x y L) := .returnOf (mem_singleton_self _) on
  refine ⟨fun all => ⟨precedes nxt all,fun _ _ _ top => precedes (.planned top) all⟩,
    fun ⟨yes,step⟩ => forkAtMost (fun h => (h _ nxt).elim) ?_⟩
  intro a ha
  cases ha with
  | planned top => exact step _ _ _ top
  | returnOf pending can =>
    have eq := mem_singleton.mp pending
    cases eq
    exact yes

def noOffer (s : State G) : Script G → Prop
  | [] => True
  | (x,y)::L => (y ∈ s → enabled s x y) ∧ noOffer (step s x y) L

theorem ofLive (ok : Live s L) : noOffer s L := by
  induction L generalizing s with
  | nil => trivial
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    exact ⟨fun _ => ok.1,ih ok.2⟩

theorem emptyAgain (valid : y ∈ s → enabled s x y) :
    update s ∅ x y = ∅ := by
  unfold update
  by_cases h : enabled s x y
  · simp [h]
  simp [h,mt valid h]

theorem scheduled {μ : Field G} (ok : noOffer s L) (K : Script G) (P : Place G → Prop) :
    ensures ⟨s,μ,∅,L ++ K⟩ P ↔ ensures ⟨run s L,written s μ L,∅,K⟩ P := by
  induction L generalizing s μ with
  | nil => rfl
  | cons cmd L ih =>
    obtain ⟨a,b⟩ := cmd
    rw [noOffer] at ok
    rw [List.cons_append,sole rfl (by simp),use,emptyAgain ok.1]
    exact ih ok.2

theorem noOthers {μ : Field G} (ok : noOffer s L) (P : Place G → Prop) :
    ensures ⟨s,μ,∅,L⟩ P ↔ P ⟨run s L,written s μ L,∅,[]⟩ := by
  simpa only [List.append_nil] using
    ((scheduled (μ := μ) ok [] P).trans (finalStop (by rw [stopped]; simp)))

theorem concatenate (s : State G) (L K : Script G) :
    noOffer s (L ++ K) ↔ noOffer s L ∧ noOffer (run s L) K := by
  induction L generalizing s with
  | nil => simp [noOffer,run]
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.cons_append,noOffer,run,ih,and_assoc]

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
