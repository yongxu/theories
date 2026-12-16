import FixedDiagram
import UsePaths

/-!
# SourceDescent: Sharing-Free Root from Strict Source-Swapping Descent

When the same open diagram `E` is fed two different sharing-free source trees `x` and `y`,
every internal node in `Body E` has identical local wiring in `E.fed x` and `E.fed y`, while
the upstream tree `treeCopy x` can realize any address value at its root interface via
`builds_addressLaw`.

Consequently, a wiring homomorphism `f` from `E.fed y` back into `E.fed x` that lands
strictly earlier than `(E.fed x).root` drives a well-founded descent: any step landing in
the shared body `Body E` transfers back across `switch` to a strictly earlier descent step,
until the descent hits the sharing-free upstream `treeCopy x`, from which `FreeAt` pulls
back all the way to `(E.fed x).root`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S N : Type u} {P : S → Type u}

/-- Map every upstream node of `E.fed x` to the upstream root of `E.fed y`, leaving
every shared internal node in `Body E` unchanged. -/
private noncomputable def switch (E : Diagram (OpenPorts P) N) (x y : Tree P) :
    E.FedNodes x → E.FedNodes y
  | .inl _ => .inl (treeCopy y).2.root
  | .inr b => .inr b

private theorem switch_attach (E : Diagram (OpenPorts P) N) (x y : Tree P) (n : N) :
    switch E x y ((treeCopy x).2.attach E n) = (treeCopy y).2.attach E n := by
  cases h : E.op n with
  | none =>
    rw [(treeCopy x).2.attach_none E h, (treeCopy y).2.attach_none E h]
    rfl
  | some a =>
    rw [(treeCopy x).2.attach_some E h, (treeCopy y).2.attach_some E h]
    rfl

private theorem switch_root (E : Diagram (OpenPorts P) N) (x y : Tree P) :
    switch E x y (E.fed x).root = (E.fed y).root :=
  switch_attach E x y E.root

/-- An immediate prerequisite edge starting at an internal node of `Body E` must end in
`Body E` (upstream nodes only depend on upstream nodes) and transfers directly to `E.fed y`. -/
private theorem earlier_switch_of_inr (E : Diagram (OpenPorts P) N) (x y : Tree P)
    {b : Body E} {n : E.FedNodes x}
    (h : (E.fed x).Earlier (.inr b) n) :
    (∃ c : Body E, n = .inr c) ∧
      (E.fed y).Earlier (switch E x y (.inr b)) (switch E x y n) := by
  cases n with
  | inl _ =>
    rcases h with ⟨_, hi⟩
    cases hi
  | inr c =>
    rcases h with ⟨i, hi⟩
    refine ⟨⟨c, rfl⟩, ⟨i, ?_⟩⟩
    change (treeCopy y).2.attach E (internalSrc E c.2.2 i) = .inr b
    rw [← switch_attach E x y (internalSrc E c.2.2 i)]
    exact congrArg (switch E x y) hi

/-- Strict prerequisite paths starting in `Body E` stay in `Body E` and transfer via `switch`
to strict prerequisite paths in `E.fed y`. -/
private theorem transGen_switch_of_inr (E : Diagram (OpenPorts P) N) (x y : Tree P)
    {b : Body E} {n : E.FedNodes x}
    (h : Relation.TransGen (E.fed x).Earlier (.inr b) n) :
    (∃ c : Body E, n = .inr c) ∧
      Relation.TransGen (E.fed y).Earlier (switch E x y (.inr b)) (switch E x y n) := by
  induction h with
  | single hstep =>
    rcases earlier_switch_of_inr E x y hstep with ⟨hc, hstep'⟩
    exact ⟨hc, Relation.TransGen.single hstep'⟩
  | tail _ hstep ih =>
    rcases ih with ⟨⟨c, hc⟩, hprev⟩
    rw [hc] at hstep hprev
    rcases earlier_switch_of_inr E x y hstep with ⟨hd, hstep'⟩
    exact ⟨hd, Relation.TransGen.tail hprev hstep'⟩

/-- Any downward-closed address run on `E.fed y` lifts to `E.fed x` by keeping the `Body E`
part and refilling the sharing-free upstream `treeCopy x` with a fresh address run matching
`g (.inl (treeCopy y).2.root)` at the root interface. -/
private theorem freeAt_of_lift (E : Diagram (OpenPorts P) N) (x y : Tree P)
    {A : E.FedNodes y → Prop} {g : E.FedNodes y → Addr P}
    (hA : (E.fed y).Closed A) (hg : (E.fed y).RunsOn (addressLaw P) A g)
    {n : E.FedNodes x} (hn : ∀ b : Body E, n = .inr b → A (.inr b)) :
    (E.fed x).FreeAt n := by
  have hout : (treeCopy x).2.outputs (addressLaw P) (g (.inl (treeCopy y).2.root)) :=
    ((treeCopy_spec x).2.2.2 (Addr P) (addressLaw P) (g (.inl (treeCopy y).2.root))).mpr
      (builds_addressLaw x (g (.inl (treeCopy y).2.root)))
  rcases hout with ⟨gx, hgx, hgx_root⟩
  let A' : E.FedNodes x → Prop := fun
    | .inl _ => True
    | .inr b => A (.inr b)
  let g' : E.FedNodes x → Addr P := fun
    | .inl m => gx m
    | .inr b => g (.inr b)
  have hA'_attach : ∀ k : N, A ((treeCopy y).2.attach E k) → A' ((treeCopy x).2.attach E k) := by
    intro k hk
    cases h : E.op k with
    | none =>
      rw [(treeCopy x).2.attach_none E h]
      trivial
    | some a =>
      rw [(treeCopy x).2.attach_some E h]
      rw [(treeCopy y).2.attach_some E h] at hk
      exact hk
  have hg'_attach : ∀ k : N, g' ((treeCopy x).2.attach E k) = g ((treeCopy y).2.attach E k) := by
    intro k
    cases h : E.op k with
    | none =>
      rw [(treeCopy x).2.attach_none E h, (treeCopy y).2.attach_none E h]
      exact hgx_root
    | some a =>
      rw [(treeCopy x).2.attach_some E h, (treeCopy y).2.attach_some E h]
  have hA' : (E.fed x).Closed A' := by
    intro w hw i
    cases w with
    | inl _ => trivial
    | inr b => exact hA'_attach (internalSrc E b.2.2 i) (hA (.inr b) hw i)
  have hA'n : A' n := by
    cases n with
    | inl _ => trivial
    | inr b => exact hn b rfl
  have hg' : (E.fed x).RunsOn (addressLaw P) A' g' := by
    intro w hw
    cases w with
    | inl m => exact hgx m
    | inr b =>
      have hrun : addressLaw P b.1
          (fun i => g ((treeCopy y).2.attach E (internalSrc E b.2.2 i))) (g (.inr b)) :=
        hg (.inr b) hw
      have hfun : (fun i => g' ((treeCopy x).2.attach E (internalSrc E b.2.2 i))) =
          (fun i => g ((treeCopy y).2.attach E (internalSrc E b.2.2 i))) :=
        funext fun i => hg'_attach (internalSrc E b.2.2 i)
      change addressLaw P b.1
        (fun i => g' ((treeCopy x).2.attach E (internalSrc E b.2.2 i))) (g (.inr b))
      rw [hfun]
      exact hrun
  exact ⟨A', hA', hA'n, g', hg'⟩

private theorem freeAt_of_switch (E : Diagram (OpenPorts P) N) (x y : Tree P)
    {n : E.FedNodes x} (h : (E.fed y).FreeAt (switch E x y n)) :
    (E.fed x).FreeAt n := by
  rcases h with ⟨A, hA, hAn, g, hg⟩
  refine freeAt_of_lift E x y hA hg fun b hb => ?_
  rw [hb] at hAn
  exact hAn

private theorem freeAt_inl (E : Diagram (OpenPorts P) N) (x : Tree P)
    (m : (treeCopy x).1) :
    (E.fed x).FreeAt (.inl m) :=
  freeAt_of_lift E x x (A := fun _ => False) (g := fun _ => ([] : Addr P))
    (fun _ h _ => False.elim h) (fun _ h => False.elim h) (fun _ h => by cases h)

/-- Well-founded descent: whenever `f (switch n)` sits strictly earlier than `n` in `E.fed x`,
either it already lies in the sharing-free upstream `treeCopy x` or it lies in `Body E`, where
`switch` and `f` propagate the strict descent to a strictly earlier node; in both cases
`FreeAt` pulls back through `f` and lifts back across `switch` to `n`. -/
private theorem freeAt_of_descent_node (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    {x y : Tree P} {f : E.FedNodes y → E.FedNodes x}
    (hf : (E.fed y).Runs (E.fed x).incidence f)
    (n : E.FedNodes x)
    (hdown : Relation.TransGen (E.fed x).Earlier (f (switch E x y n)) n) :
    (E.fed x).FreeAt n := by
  refine (E.wf_fed hw x).transGen.induction
    (C := fun n => Relation.TransGen (E.fed x).Earlier (f (switch E x y n)) n → (E.fed x).FreeAt n)
    n ?_ hdown
  intro n ih hlt
  have hfm : (E.fed x).FreeAt (f (switch E x y n)) := by
    generalize hm : f (switch E x y n) = m
    rw [hm] at hlt
    cases m with
    | inl u => exact freeAt_inl E x u
    | inr b =>
      have hsw : Relation.TransGen (E.fed y).Earlier
          (switch E x y (.inr b)) (switch E x y n) :=
        (transGen_switch_of_inr E x y hlt).2
      have hnext : Relation.TransGen (E.fed x).Earlier
          (f (switch E x y (.inr b))) (f (switch E x y n)) :=
        (E.fed y).map_transGen_earlier hf hsw
      rw [hm] at hnext
      exact ih (.inr b) hlt hnext
  exact freeAt_of_switch E x y ((E.fed y).freeAt_pullback hf hfm)

/-- If a wiring homomorphism from `E.fed y` into `E.fed x` maps `(E.fed y).root` strictly
earlier than `(E.fed x).root`, then `(E.fed x).root` is sharing-free (`FreeAt`). -/
theorem freeAt_of_fed_descent (E : Diagram (OpenPorts P) N) (hw : WellFounded E.Earlier)
    {x y : Tree P} {f : E.FedNodes y → E.FedNodes x}
    (hf : (E.fed y).Runs (E.fed x).incidence f)
    (hdown : Relation.TransGen (E.fed x).Earlier (f (E.fed y).root) (E.fed x).root) :
    (E.fed x).FreeAt (E.fed x).root := by
  rw [← switch_root E x y] at hdown
  exact freeAt_of_descent_node E hw hf (E.fed x).root hdown

end Intrinsic.Formation.Diagram
