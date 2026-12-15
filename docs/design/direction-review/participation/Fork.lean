import Inheritance

/-! A refutation of every first policy. If the future fails on a family of
    receipts under one visible word, every successful policy must avoid
    at least one of those receipts. Check every alternative omission. -/
set_option autoImplicit false
namespace Participation.Fork
open Inquiry GeneralInquiry
variable {S A R O T U V W M Q : Type}
variable [DecidableEq S] [DecidableEq R] [DecidableEq M]
variable (X : Menu S A R O) (B : List S) (give : S × R → List T)
    (later : Q → Menu T U V W) (word : T → M) (k n : Nat)

def dropOne {E : Type} [DecidableEq E] (c : List E) (e : E) :=
  c.filter fun x => decide (x ≠ e)

theorem smaller {E : Type} [DecidableEq E] {c : List E} {e : E} (mem : e ∈ c) :
    (dropOne c e).length < c.length := by
  unfold dropOne
  induction c with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases h : x = e
    · subst x
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have next := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
      simpa [List.filter_cons, h] using next

def room (c : List (S × R)) :=
  ∃ p : Plan A R O n, LeavesOpen X B p give later word k ∧ ends X B p ⊆ c

inductive Shut : List (S × R) → Prop
  | now (c) (no : Finite.Block (constrain X fun e => decide (e ∈ c)) n B) : Shut c
  | split (c bad : List (S × R)) (within : bad ⊆ c) (live : ∃ e, e ∈ bad)
      (q : Q) (m : M)
      (no : Finite.Block (later q) k (Menu.mailbox (bad.flatMap give) word m))
      (rest : ∀ e ∈ bad, Shut (dropOne c e)) : Shut c

theorem sound {c : List (S × R)} (h : Shut X B give later word k n c) :
    ¬ room X B give later word k n c := by
  induction h with
  | now c no =>
    rintro ⟨p,open',sub⟩
    apply (Finite.blockIff _ _ _).mp no
    refine ⟨p,fun s hs => (terminal _ _ _ _).mpr ⟨open'.1.2.1 s hs,fun e he => ?_⟩⟩
    exact decide_eq_true (sub ((issued _ _ _ _).mpr ⟨s,hs,he⟩))
  | split c bad _ _ q m no _ ih =>
    rintro ⟨p,open',sub⟩
    by_cases all : bad ⊆ ends X B p
    · obtain ⟨_,f,ok⟩ := open'
      apply (Finite.blockIff _ _ _).mp no
      refine ⟨f q m, fun t ht => ?_⟩
      obtain ⟨member,eq⟩ := List.mem_filter.mp ht
      obtain ⟨e,b,g⟩ := List.mem_flatMap.mp member
      obtain ⟨s,i,x⟩ := (issued _ _ _ _).mp (all b)
      have same : word t = m := of_decide_eq_true eq
      rw [← same]
      exact ok q s i e x t g
    · apply all
      intro e b
      refine Classical.byContradiction fun missing => ?_
      apply ih e b
      refine ⟨p,open',?_⟩
      intro x hx
      exact List.mem_filter.mpr ⟨sub hx,decide_eq_true fun equal => missing (equal ▸ hx)⟩

variable [DecidableEq W]

theorem complete (source : ∃ s, s ∈ B) (allQ : ∀ q, (later q).covers)
    {c : List (S × R)} (alive : ∀ e ∈ c, ∃ t, t ∈ give e)
    (fail : ¬ room X B give later word k n c) : Shut X B give later word k n c := by
  classical
  suffices go : ∀ l, ∀ d : List (S × R), d.length = l →
      (∀ e ∈ d, ∃ t, t ∈ give e) → (¬ room X B give later word k n d) →
      Shut X B give later word k n d from go _ _ rfl alive fail
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro d len funded none
    let Y := constrain X fun e => decide (e ∈ d)
    by_cases possible : ∃ p : Plan A R O n, ∀ s ∈ B, Y.valid p s
    · obtain ⟨p,valid⟩ := possible
      have both {s} (h : s ∈ B) := (terminal X p _ s).mp (valid s h)
      have inside : ends X B p ⊆ d := by
        intro e mem
        obtain ⟨s,b,u⟩ := (issued _ _ _ _).mp mem
        exact of_decide_eq_true ((both b).2 e u)
      have sent : Delivered X B p give :=
        ⟨source,fun _ b => (both b).1,fun e u => funded e (inside u)⟩
      have stuck : ∃ q m z, Finite.Minimal (later q) k z ∧
          z ⊆ Menu.mailbox (successors X B p give) word m := by
        refine Classical.byContradiction fun clear => ?_
        exact none ⟨p,(succession _ _ _ _ _ _ _ allQ).mpr ⟨sent,clear⟩,inside⟩
      obtain ⟨q,m,z,bad,sub⟩ := stuck
      obtain ⟨s,b⟩ := source
      obtain ⟨e,u⟩ := (X.receiptsValid ((both b).1)).1
      refine .split d (ends X B p) inside ⟨e,(issued _ _ _ _).mpr ⟨s,b,u⟩⟩ q m
        (Finite.upward _ _ sub bad.1) ?_
      intro x hx
      have dec := smaller (inside hx)
      rw [len] at dec
      have narrow : dropOne d x ⊆ d := fun _ member => (List.mem_filter.mp member).1
      apply ih _ dec _ rfl (fun a ha => funded a (narrow ha))
      rintro ⟨p',ok,range'⟩
      exact none ⟨p',ok,range'.trans narrow⟩
    · exact .now _ ((Finite.blockIff Y n B).mpr possible)

/-- With every permitted, nonempty handover in the initial bank, refutations
    characterize exactly the negative answer of the earlier powerset search. -/
theorem exact [DecidableEq O] (source : ∃ s, s ∈ B) (cover : X.covers)
    (questions : List Q) (listed : ∀ q, q ∈ questions) (allQ : ∀ q, (later q).covers)
    (c : List (S × R))
    (bank : ∀ e, e ∈ c ↔ X.accept e.1 e.2 = true ∧ ∃ t, t ∈ give e) :
    Shut X B give later word k n c ↔ ¬ preserve X B give later word k questions n := by
  rw [preserveIff _ _ _ _ _ _ _ cover listed allQ]
  constructor
  · rintro h ⟨p,ok⟩
    apply sound _ _ _ _ _ _ _ h
    exact ⟨p,ok,fun e he => (bank e).mpr
      ⟨(witnessed _ _ _ _ ok.1).2 e he,ok.1.2.2 e he⟩⟩
  · intro denied
    apply complete _ _ _ _ _ _ _ source allQ (fun e he => ((bank e).mp he).2)
    rintro ⟨p,ok,_⟩
    exact denied ⟨p,ok⟩

end Participation.Fork
