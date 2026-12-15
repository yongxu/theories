import RequestWork

/-!
# RequestRelay: Sufficient One-Bit Relay and Silent Ordered Service

Constructive upper bounds for realizing `due H q k` under arbitrary finite replay:
- `Relay H q k r`: either `r = q`, or `r` is a required work event strictly after `q` whose own
  required work after `q` is `Ordered H q r`.
- `two`, `Signalled`, `bySignal`, and `Relay.reacts`: a trusted message `m` routed from a relay
  `r` yields a reactive gate `bySignal H q k route m` for `due H q k`.
- `latch`, `latch_executes`, and `Relay.serves`: a one-bit classical receipt latch over the
  two-menu family `two H q k` executes `bySignal H q k route m` and gives live `Serves`.
- `Ordered.silent`: when `Work H q k` is already `Ordered H q k`, a single constant menu with
  trivial memory serves `due H q k` while ignoring any `route`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S}

/-- Either `r = q`, or `r` is a required work event strictly after `q` with `Ordered H q r`. -/
def Relay (H : Presentation D E) (q k r : E) : Prop :=
  r = q ∨ (Work H q k r ∧ H.net.prec q r ∧ Ordered H q r)

/-- Two-menu family: admits non-work events and events strictly after `q`, plus remaining work
once the bit `b` is set. -/
def two (H : Presentation D E) (q k : E) (b : Bool) (d : E) : Prop :=
  ¬Work H q k d ∨ H.net.prec q d ∨ b = true

/-- Message `m` has been routed by some event already seen at `x`. -/
def Signalled (H : Presentation D E) (route : E → Option M) (m : M) (x : S) : Prop :=
  ∃ d, H.seen x d ∧ route d = some m

/-- Signal-controlled gate admitting non-work events, events strictly after `q`, and all work
once message `m` has been signalled. -/
def bySignal (H : Presentation D E) (q k : E) (route : E → Option M) (m : M) (x : S) (d : E) :
    Prop :=
  ¬Work H q k d ∨ H.net.prec q d ∨ Signalled H route m x

open Classical in
/-- One-bit receipt latch: records arrival of `m`, leaving memory unchanged otherwise. -/
noncomputable def latch (m : M) (m' : M) (v : Option PUnit.{u+1}) : Option PUnit.{u+1} :=
  if m' = m then some ⟨⟩ else v

/-- The one-bit `latch` over `two H q k` executes `bySignal H q k route m` under arbitrary
finite replay. -/
theorem latch_executes (H : Presentation D E) (q k : E) (route : E → Option M) (m : M) :
    Executes H (bySignal H q k route m) (fixedMenus (two H q k))
      route (latch m) none Option.isSome := by
  have hpush : ∀ (d : E) (v : Option PUnit.{u+1}),
      (pushAt route (latch m) d v).isSome = true ↔ v.isSome = true ∨ route d = some m := by
    intro d v
    cases hrd : route d with
    | none =>
      simp only [pushAt, hrd]
      exact ⟨Or.inl, fun h => h.elim id fun h' => by cases h'⟩
    | some m' =>
      simp only [pushAt, hrd]
      by_cases hm : m' = m
      · rw [latch, if_pos hm, hm]
        exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
      · rw [latch, if_neg hm]
        exact ⟨Or.inl, fun h => h.elim id fun h' => by cases h'; exact False.elim (hm rfl)⟩
  have h0 : (none : Option PUnit.{u+1}).isSome = true ↔ Signalled H route m D.root := by
    constructor
    · intro h
      cases h
    · rintro ⟨d, hd, _⟩
      exact False.elim (H.empty d hd)
  refine executes_iff.mpr ⟨fun x v => v.isSome = true ↔ Signalled H route m x, h0, ?_, ?_, ?_⟩
  · refine ⟨⟨none, h0⟩, ?_⟩
    intro x v hv d y hadd _
    rw [hpush, hv]
    constructor
    · rintro (⟨e, hxe, hre⟩ | hrd)
      · exact ⟨e, (hadd.seen e).mpr (Or.inl hxe), hre⟩
      · exact ⟨d, hadd.2.2, hrd⟩
    · rintro ⟨e, hye, hre⟩
      rcases (hadd.seen e).mp hye with hxe | rfl
      · exact Or.inl ⟨e, hxe, hre⟩
      · exact Or.inr hre
  · intro x v hv d hxd
    rw [hpush, hv]
    exact ⟨fun h => h.elim id fun hrd => ⟨d, hxd, hrd⟩, Or.inl⟩
  · intro x v hv d _
    change (¬Work H q k d ∨ H.net.prec q d ∨ v.isSome = true) ↔
      (¬Work H q k d ∨ H.net.prec q d ∨ Signalled H route m x)
    rw [hv]

section

variable {H : Presentation D E}

/-- A trusted message routed from a `Relay H q k r` makes `bySignal H q k route m` react to
`due H q k` under `Compatible H q k`. -/
theorem Relay.reacts {q k r : E} {route : E → Option M} {m : M}
    (relay : Relay H q k r) (joint : Compatible H q k)
    (triggers : route r = some m) (trust : ∀ d, route d = some m → Cone H q d) :
    Reacts H (due H q k) (bySignal H q k route m) := by
  refine reacts_of_move ?_ ?_
  · intro x d hav hgate
    rcases hgate with hnw | hqd | ⟨e, hxe, hre⟩
    · exact Or.inl hnw
    · exact Or.inr (((H.next_iff x d).mp hav).1.2 q hqd)
    · rcases trust e hre with heq | hqe
      · rw [← heq] at hxe
        exact Or.inr hxe
      · exact Or.inr (H.down x hqe hxe)
  · intro x need
    have hxq : H.seen x q := Classical.byContradiction fun h => need (Or.inl h)
    by_cases hsig : Signalled H route m x
    · rcases joint.move need with ⟨d, hwork, hav⟩
      exact ⟨d, hwork, hav, Or.inr (Or.inr hsig)⟩
    · have hnxr : ¬H.seen x r := fun hxr => hsig ⟨r, hxr, triggers⟩
      rcases relay with heq | ⟨hworkr, hqr, hordr⟩
      · rw [heq] at hnxr
        exact False.elim (hnxr hxq)
      · by_cases havr : Available H r x
        · exact ⟨r, hworkr, havr, Or.inr (Or.inl hqr)⟩
        · have jointr : Compatible H q r := fun y hyq => by
            rcases joint y hyq with ⟨z, hyz, hzk⟩
            exact ⟨z, hyz, H.down z hworkr.1 hzk⟩
          have needr : ¬Met H q r x := by
            rintro (hnxq | hxr | havr')
            · exact hnxq hxq
            · exact hnxr hxr
            · exact havr havr'
          rcases jointr.move needr with ⟨p, hworkp, havp⟩
          exact ⟨p, ⟨H.net.precTrans hworkp.1 hworkr.1, hworkp.2⟩, havp,
            Or.inr (Or.inl (hordr p hworkp))⟩

/-- A trusted message routed from a `Relay H q k r` yields live fixed-menu service for `due H q k`
via the one-bit `latch` over `two H q k`. -/
theorem Relay.serves {q k r : E} {route : E → Option M} {m : M}
    (relay : Relay H q k r) (joint : Compatible H q k)
    (triggers : route r = some m) (trust : ∀ d, route d = some m → Cone H q d) :
    Serves H (due H q k) (fixedMenus (two H q k)) route (latch m) none Option.isSome :=
  (latch_executes H q k route m).serves (relay.reacts joint triggers trust) fun _ _ hfree =>
    Or.inl hfree

/-- When `Work H q k` is already `Ordered H q k`, every available work event already witnesses `q`,
so a single trivial menu serves `due H q k` while ignoring any `route`. -/
theorem Ordered.silent {q k : E}
    (o : Ordered H q k) (joint : Compatible H q k) (route : E → Option M) :
    Serves H (due H q k) (fixedMenus (fun (_ : Unit) (_ : E) => True))
      route (fun _ (v : PUnit.{u+1}) => v) ⟨⟩ (fun _ => ()) := by
  have ok :
      Executes H (permit H q k) (fixedMenus (fun (_ : Unit) (_ : E) => True))
        route (fun _ (v : PUnit.{u+1}) => v) ⟨⟩ (fun _ => ()) := by
    intro z _ d hav
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    by_cases hw : Work H q k d
    · exact Or.inr (((H.next_iff z.1 d).mp hav).1.2 q (o d hw))
    · exact Or.inl hw
  exact ok.serves joint.reacts fun _ _ hfree => Or.inl hfree

end

end Intrinsic.Repair.Receipt.Request
