import ExpansionSites

/-!
# ReuseOutput: Reusing an Expanded Causal Order as the Next Background

Packages the expanded causal order `B.order` of any background `B` into a fresh background
`B.reuse t h : Background (Option (Node T))` whose deep terminal is `report` or `review`
(`h : t = report ∨ t = review`), transferring only the strict partial order without carrying over
the `first`/`second` conflict or claiming to preserve actual execution history:
- `Background.reuse` adjoins an isolated source `none`, maps each old event `i : Node T` to
  `some i`, and sets `p = none`, `d = some (.inr first)`, `u = some (.inr t)`.
- `embed` sends `d : Node T` into the next expanded presentation as `Sum.inl (some d)`.
- `Background.reuse_input` shows that immediate causal inputs of `embed e` in `(B.reuse t h).model`
  are exactly the embedded immediate causal inputs of `e` in `B.model`.
- `Background.reuse_signals` concludes by well-founded causal induction that every anonymous
  set-message run over `immediate` assigns identical signals to `e` and `embed e`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

variable {T : Type u}

/-- Reuses the strict partial order `B.order` as a fresh background with isolated source `none`,
depth-1 endpoint `some (.inr first)`, and deep endpoint `some (.inr t)` (`t = report ∨ t = review`).
Only the partial order is transferred; the prior `first`/`second` conflict is not carried over. -/
def Background.reuse (B : Background T) (t : EndPoint) (h : t = report ∨ t = review) :
    Background (Option (Node T)) where
  net :=
    { prec a b :=
        match a, b with
        | some i, some j => B.order.prec i j
        | _, _ => False
      precIrrefl e :=
        match e with
        | none => fun hx => hx
        | some i => B.order.precIrrefl i
      precTrans := by
        intro a b c hab hbc
        cases a with
        | none => exact False.elim hab
        | some i =>
          cases b with
          | none => exact False.elim hab
          | some j =>
            cases c with
            | none => exact False.elim hbc
            | some k => exact B.order.precTrans hab hbc }
  finite := by
    rcases B.finite with ⟨xs, hxs⟩
    refine ⟨none :: some (.inr first) :: some (.inr second) :: some (.inr report) ::
        some (.inr review) :: xs.map (fun i => some (.inl i)), fun e _ => ?_⟩
    cases e with
    | none => exact List.Mem.head _
    | some n =>
      cases n with
      | inl i =>
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.mem_map.mpr ⟨i, hxs i True.intro, rfl⟩)))))
      | inr ep =>
        cases ep with
        | first => exact List.Mem.tail _ (List.Mem.head _)
        | second => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | report => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        | review =>
          exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.head _))))
  p := none
  d := some (.inr first)
  u := some (.inr t)
  maxP _ hv := hv
  maxD v := by cases v <;> exact fun hv => hv
  maxU v := by cases v <;> exact fun hv => hv
  source v := by cases v <;> exact fun hv => hv
  hasD := ⟨some (.inl B.p), B.p, Or.inl rfl, Or.inl rfl⟩
  shortD v w hvw hwd := by
    cases v with
    | none => exact hvw
    | some i =>
      cases w with
      | none => exact hvw
      | some j =>
        cases j with
        | inr _ => exact hwd
        | inl j =>
          cases i with
          | inr _ => exact hvw
          | inl i =>
            rcases hwd with ⟨k, hk, hjk⟩
            rcases hk with rfl | ⟨h1, _⟩ | ⟨h1, _⟩
            · rcases hjk with rfl | hjk
              · exact B.source i hvw
              · exact B.source j hjk
            · rcases h1 with h1 | h1 <;> cases h1
            · rcases h1 with h1 | h1 <;> cases h1
  hasU :=
    let ⟨v, w, hvw, hwu⟩ := B.hasU
    ⟨some (.inl v), some (.inl w), hvw, B.u, Or.inr (Or.inr ⟨h, rfl⟩), Or.inr hwu⟩

/-- Embeds a node of `B.model` into the expanded presentation of `B.reuse t h`. -/
def embed (d : Node T) : Node (Option (Node T)) :=
  Sum.inl (some d)

/-- Immediate causal predecessors of `embed e` in `(B.reuse t h).model` are precisely the embedded
immediate causal predecessors of `e` in `B.model`. -/
theorem Background.reuse_input (B : Background T) (t : EndPoint) (h : t = report ∨ t = review)
    (e : Node T) (c : Node (Option (Node T))) :
    (immediate (B.reuse t h).model).input c (embed e) ↔
      ∃ d, (immediate B.model).input d e ∧ embed d = c := by
  constructor
  · intro hc
    cases c with
    | inr _ => exact False.elim hc.1
    | inl o =>
      cases o with
      | none => exact False.elim hc.1
      | some d =>
        exact ⟨d, ⟨hc.1, fun f hdf hfe => hc.2 (embed f) hdf hfe⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨hd.1, fun f hdf hfe => ?_⟩
    cases f with
    | inr _ => exact hfe
    | inl o =>
      cases o with
      | none => exact hfe
      | some f' => exact hd.2 f' hdf hfe

/-- Any anonymous set-message run over `immediate` assigns the same signal to `e` in `B.model`
and `embed e` in `(B.reuse t h).model`. -/
theorem Background.reuse_signals (B : Background T) (t : EndPoint) (h : t = report ∨ t = review)
    {M : Type u} {up : (M → Prop) → M} {v : Node T → M} {w : Node (Option (Node T)) → M}
    (hv : Signals (immediate B.model) up v) (hw : Signals (immediate (B.reuse t h).model) up w)
    (e : Node T) :
    v e = w (embed e) := by
  refine (prec_wf B.model).induction (C := fun x => v x = w (embed x)) e ?_
  intro x ih
  rw [hv x, hw (embed x)]
  apply congrArg up
  funext m
  apply propext
  constructor
  · rintro ⟨d, hdx, rfl⟩
    exact ⟨embed d, (B.reuse_input t h x (embed d)).mpr ⟨d, hdx, rfl⟩, (ih d hdx.1).symm⟩
  · rintro ⟨c, hcx, rfl⟩
    rcases (B.reuse_input t h x c).mp hcx with ⟨d, hdx, rfl⟩
    exact ⟨d, hdx, ih d hdx.1⟩

end Intrinsic.Repair.Expansion
