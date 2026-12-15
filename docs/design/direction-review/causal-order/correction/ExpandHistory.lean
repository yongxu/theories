import Identity

set_option autoImplicit false

open Dao.Core.CausalPosetAndFeedback (CausalEventNet)
open Intrinsic.System

namespace Intrinsic.Repair.Expansion

universe u

/-- Four added endpoint consequences: two mutually exclusive commitments and two commuting signals. -/
inductive EndPoint where
  | first | second | report | review
  deriving DecidableEq

open EndPoint

/-- Finite causal background possessing three maximal terminals `p`, `d`, `u` of depths 0, 1, ≥2. -/
structure Background (T : Type u) where
  net : CausalEventNet T
  finite : FinitePred (fun _ : T => True)
  p : T
  d : T
  u : T
  maxP : ∀ v, ¬net.prec p v
  maxD : ∀ v, ¬net.prec d v
  maxU : ∀ v, ¬net.prec u v
  source : ∀ v, ¬net.prec v p
  hasD : ∃ v, net.prec v d
  shortD : ∀ v w, net.prec v w → ¬net.prec w d
  hasU : ∃ v w, net.prec v w ∧ net.prec w u

/-- Nodes of the expanded causal order: background events plus the four added endpoints. -/
abbrev Node (T : Type u) := Sum T EndPoint

variable {T : Type u}

/-- Direct background parents of each added endpoint. -/
def Background.parents (B : Background T) (t : EndPoint) (i : T) : Prop :=
  i = B.p ∨ ((t = second ∨ t = report) ∧ i = B.d) ∨
    ((t = report ∨ t = review) ∧ i = B.u)

/-- Strict precedence on the expanded node set. -/
def Background.prior (B : Background T) : Node T → Node T → Prop
  | .inl i, .inl j => B.net.prec i j
  | .inl i, .inr t => ∃ j, B.parents t j ∧ (i = j ∨ B.net.prec i j)
  | .inr _, _ => False

/-- Expanded causal event net over `Node T`. -/
def Background.order (B : Background T) : CausalEventNet (Node T) where
  prec := B.prior
  precIrrefl := fun e =>
    match e with
    | .inl i => B.net.precIrrefl i
    | .inr _ => fun h => h
  precTrans := by
    intro a b c hab hbc
    cases a with
    | inr _ => exact False.elim hab
    | inl _ =>
      cases b with
      | inr _ => exact False.elim hbc
      | inl _ =>
        cases c with
        | inl _ => exact B.net.precTrans hab hbc
        | inr _ =>
          rcases hbc with ⟨k, hk, hjk⟩
          rcases hjk with rfl | hjk
          · exact ⟨_, hk, Or.inr hab⟩
          · exact ⟨k, hk, Or.inr (B.net.precTrans hab hjk)⟩

/-- Admissible downward-closed cuts avoiding simultaneous `first` and `second`. -/
def legal (B : Background T) (U : Node T → Prop) : Prop :=
  Down B.order U ∧ ¬ (U (.inr first) ∧ U (.inr second))

/-- States of the expanded system: legal downward-closed sets of nodes. -/
abbrev Cut (B : Background T) := {U : Node T → Prop // legal B U}

/-- Single-event transition system on legal cuts of `B`. -/
def Background.world (B : Background T) : System (Cut B) where
  root := ⟨fun _ => False, ⟨by intro _ _ _ h; exact False.elim h, fun h => h.1⟩⟩
  step x y := Adds x.val y.val

private theorem mem_map_inl {i : T} :
    ∀ {xs : List T}, i ∈ xs → (Sum.inl i : Node T) ∈ xs.map Sum.inl
  | [], h => nomatch h
  | _ :: _, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ htl => exact List.Mem.tail _ (mem_map_inl htl)

private theorem legal_principal (B : Background T) (e : Node T) :
    legal B (fun f => f = e ∨ B.order.prec f e) := by
  refine ⟨?_, ?_⟩
  · intro _ _ hab hb
    rcases hb with rfl | hbe
    · exact Or.inr hab
    · exact Or.inr (B.order.precTrans hab hbe)
  · rintro ⟨h1, h2⟩
    rcases h1 with rfl | h1
    · rcases h2 with h2 | h2
      · injection h2 with h2'
        cases h2'
      · exact False.elim h2
    · exact False.elim h1

/-- Faithful presentation of `B.world` over `Node T`. -/
def Background.model (B : Background T) : Presentation B.world (Node T) where
  net := B.order
  seen x := x.val
  empty _ h := h
  finite _ := by
    rcases B.finite with ⟨xs, hxs⟩
    refine ⟨Sum.inr first :: Sum.inr second :: Sum.inr report :: Sum.inr review :: xs.map Sum.inl,
      fun e _ => ?_⟩
    cases e with
    | inl i =>
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (mem_map_inl (hxs i True.intro)))))
    | inr t =>
      cases t with
      | first => exact List.Mem.head _
      | second => exact List.Mem.tail _ (List.Mem.head _)
      | report => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | review => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  ext h := Subtype.ext (funext fun e => propext (h e))
  visible e := ⟨⟨fun f => f = e ∨ B.order.prec f e, legal_principal B e⟩, Or.inl rfl⟩
  down x := x.property.1
  realize x U hsub hd :=
    ⟨⟨U, hd, fun h => x.property.2 ⟨hsub _ h.1, hsub _ h.2⟩⟩, fun _ => Iff.rfl⟩
  step_iff _ _ := Iff.rfl

private theorem max_of_parents (B : Background T) {t : EndPoint} {i : T}
    (hp : B.parents t i) : ∀ v, ¬ B.net.prec i v := by
  rcases hp with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact B.maxP
  · exact B.maxD
  · exact B.maxU

/-- Direct causal covers of an added endpoint `t` in `B.model` are precisely `B.parents t`. -/
theorem Background.source_iff (B : Background T) (i : T) (t : EndPoint) :
    (B.model.net.prec (.inl i) (.inr t) ∧
      ∀ f, B.model.net.prec (.inl i) f → ¬B.model.net.prec f (.inr t)) ↔ B.parents t i := by
  constructor
  · rintro ⟨hprec, hcov⟩
    rcases hprec with ⟨j, hj, hij⟩
    rcases hij with rfl | hij
    · exact hj
    · exact False.elim (hcov (.inl j) hij ⟨j, hj, Or.inl rfl⟩)
  · intro hp
    refine ⟨⟨i, hp, Or.inl rfl⟩, ?_⟩
    intro f hif hft
    cases f with
    | inl j => exact max_of_parents B hp j hif
    | inr _ => exact hft

end Intrinsic.Repair.Expansion
