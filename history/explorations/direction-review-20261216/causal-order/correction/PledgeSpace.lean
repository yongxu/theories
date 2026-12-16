import Identity

set_option autoImplicit false

open Dao.Core.CausalPosetAndFeedback (CausalEventNet)

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I : Type u} {D : System S} {A : Type}

/-- Nodes of the pledge expansion: historical events, exclusive claims, and their deliveries. -/
inductive Node (I : Type u) (A : Type) where
  | past (i : I)
  | claim (a : A)
  | deliver (a : A)

/-- Strict causal precedence on `Node I A`: original precedence on `past`, and `claim a ≺ deliver a`. -/
def order (H : Presentation D I) (A : Type) : CausalEventNet (Node I A) where
  prec x y := match x, y with
    | .past i, .past j => H.net.prec i j
    | .claim a, .deliver b => a = b
    | _, _ => False
  precIrrefl
    | .past i => H.net.precIrrefl i
    | .claim _ => fun h => h
    | .deliver _ => fun h => h
  precTrans := by
    intro x y z hxy hyz
    cases x with
    | past _ =>
      cases y with
      | past _ =>
        cases z with
        | past _ => exact H.net.precTrans hxy hyz
        | claim _ => exact False.elim hyz
        | deliver _ => exact False.elim hyz
      | claim _ => exact False.elim hxy
      | deliver _ => exact False.elim hxy
    | claim _ =>
      cases y with
      | past _ => exact False.elim hxy
      | claim _ => exact False.elim hxy
      | deliver _ => exact False.elim hyz
    | deliver _ => exact False.elim hxy

/-- Legal downward-closed cuts: past events bounded by a state of `H`, at most one claim,
and every delivered pledge compatible with all past events in the cut. -/
def Legal (H : Presentation D I) (C : A → I → Prop) (U : Node I A → Prop) : Prop :=
  Down (order H A) U ∧
    (∃ x : S, ∀ i, U (.past i) → H.seen x i) ∧
    (∀ a b, U (.claim a) → U (.claim b) → a = b) ∧
    (∀ a i, U (.deliver a) → U (.past i) → C a i)

/-- States of the pledge expansion: legal downward-closed sets of nodes. -/
abbrev Cut (H : Presentation D I) (C : A → I → Prop) := {U : Node I A → Prop // Legal H C U}

/-- Single-event transition system on legal cuts. -/
def world (H : Presentation D I) (C : A → I → Prop) : System (Cut H C) where
  root := ⟨fun _ => False,
    ⟨by intro _ _ _ h; exact False.elim h,
     ⟨D.root, fun _ h => False.elim h⟩,
     fun _ _ h _ => False.elim h,
     fun _ _ h _ => False.elim h⟩⟩
  step x y := Adds x.val y.val

/-- Cut embedding a state `x` of `H` with no claim and no delivery yet. -/
def waiting (H : Presentation D I) (C : A → I → Prop) (x : S) : Cut H C :=
  ⟨fun n => match n with
    | .past i => H.seen x i
    | .claim _ => False
    | .deliver _ => False,
   by
     refine ⟨?_, ⟨x, fun _ h => h⟩, fun _ _ h _ => False.elim h, fun _ _ h _ => False.elim h⟩
     intro p q hpq hq
     cases q with
     | past _ =>
       cases p with
       | past _ => exact H.down x hpq hq
       | claim _ => exact False.elim hpq
       | deliver _ => exact False.elim hpq
     | claim _ => exact False.elim hq
     | deliver _ => exact False.elim hq⟩

/-- Cut embedding a state `x` of `H` together with a single active claim `a`. -/
def committed (H : Presentation D I) (C : A → I → Prop) (x : S) (a : A) : Cut H C :=
  ⟨fun n => match n with
    | .past i => H.seen x i
    | .claim b => b = a
    | .deliver _ => False,
   by
     refine ⟨?_, ⟨x, fun _ h => h⟩, ?_, fun _ _ h _ => False.elim h⟩
     · intro p q hpq hq
       cases q with
       | past _ =>
         cases p with
         | past _ => exact H.down x hpq hq
         | claim _ => exact False.elim hpq
         | deliver _ => exact False.elim hpq
       | claim _ =>
         cases p with
         | past _ => exact False.elim hpq
         | claim _ => exact False.elim hpq
         | deliver _ => exact False.elim hpq
       | deliver _ => exact False.elim hq
     · intro _ _ h1 h2
       exact h1.trans h2.symm⟩

/-- Compatibility of pledge `a` with every historical event seen at state `x`. -/
def Covers (H : Presentation D I) (C : A → I → Prop) (a : A) (x : S) : Prop :=
  ∀ i, H.seen x i → C a i

/-- Cut embedding a state `x` of `H` with claim `a` both made and delivered. -/
def finished (H : Presentation D I) (C : A → I → Prop) (x : S) (a : A) (ok : Covers H C a x) :
    Cut H C :=
  ⟨fun n => match n with
    | .past i => H.seen x i
    | .claim b => b = a
    | .deliver b => b = a,
   by
     refine ⟨?_, ⟨x, fun _ h => h⟩, ?_, ?_⟩
     · intro p q hpq hq
       cases q with
       | past _ =>
         cases p with
         | past _ => exact H.down x hpq hq
         | claim _ => exact False.elim hpq
         | deliver _ => exact False.elim hpq
       | claim _ =>
         cases p with
         | past _ => exact False.elim hpq
         | claim _ => exact False.elim hpq
         | deliver _ => exact False.elim hpq
       | deliver _ =>
         cases p with
         | past _ => exact False.elim hpq
         | claim _ => exact hpq.trans hq
         | deliver _ => exact False.elim hpq
     · intro _ _ h1 h2
       exact h1.trans h2.symm
     · intro b i hba hi
       subst hba
       exact ok i hi⟩

private theorem mem_map_past {i : I} :
    ∀ {xs : List I}, i ∈ xs → (Node.past i : Node I A) ∈ xs.map Node.past
  | [], h => nomatch h
  | _ :: _, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ htl => exact List.Mem.tail _ (mem_map_past htl)

/-- Faithful presentation of `world H C` over `Node I A`. -/
def model (H : Presentation D I) (C : A → I → Prop) : Presentation (world H C) (Node I A) where
  net := order H A
  seen x := x.val
  empty _ h := h
  finite x := by
    rcases x.property.2.1 with ⟨s, hs⟩
    rcases H.finite s with ⟨xs, hxs⟩
    by_cases hc : ∃ a : A, x.val (.claim a)
    · rcases hc with ⟨a, ha⟩
      refine ⟨Node.claim a :: Node.deliver a :: xs.map Node.past, fun e he => ?_⟩
      cases e with
      | past i =>
        exact List.Mem.tail _ (List.Mem.tail _ (mem_map_past (hxs i (hs i he))))
      | claim b =>
        have hba : b = a := x.property.2.2.1 b a he ha
        subst hba
        exact List.Mem.head _
      | deliver b =>
        have hprec : (order H A).prec (.claim b) (.deliver b) := rfl
        have hcb : x.val (.claim b) := x.property.1 hprec he
        have hba : b = a := x.property.2.2.1 b a hcb ha
        subst hba
        exact List.Mem.tail _ (List.Mem.head _)
    · refine ⟨xs.map Node.past, fun e he => ?_⟩
      cases e with
      | past i =>
        exact mem_map_past (hxs i (hs i he))
      | claim b =>
        exact False.elim (hc ⟨b, he⟩)
      | deliver b =>
        have hprec : (order H A).prec (.claim b) (.deliver b) := rfl
        have hcb : x.val (.claim b) := x.property.1 hprec he
        exact False.elim (hc ⟨b, hcb⟩)
  ext h := Subtype.ext (funext fun e => propext (h e))
  visible e := by
    cases e with
    | past i =>
      rcases H.visible i with ⟨x, hx⟩
      exact ⟨waiting H C x, hx⟩
    | claim a =>
      exact ⟨committed H C D.root a, rfl⟩
    | deliver a =>
      exact ⟨finished H C D.root a (fun i hi => False.elim (H.empty i hi)), rfl⟩
  down x := x.property.1
  realize x U hsub hd := by
    rcases x.property.2.1 with ⟨s, hs⟩
    exact ⟨⟨U, hd,
      ⟨s, fun i hi => hs i (hsub (.past i) hi)⟩,
      fun a b ha hb => x.property.2.2.1 a b (hsub (.claim a) ha) (hsub (.claim b) hb),
      fun a i ha hi => x.property.2.2.2 a i (hsub (.deliver a) ha) (hsub (.past i) hi)⟩,
      fun _ => Iff.rfl⟩
  step_iff _ _ := Iff.rfl

end Intrinsic.Repair.Receipt.Pledge
