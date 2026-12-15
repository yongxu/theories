import CommittedTurn

/-!
# AuditWindow: On/Off Repair Window Across Two Committed Branches

For a single `Joint` controller governing both mutually exclusive initial choices `{a, b}` and a
single post-hoc repair action `r`, `Joint.audit_window` extracts six reachable `r`-unseen histories
across the two actual commitment branches of an `OpenPair`:
- `y` and `z` (uncommitted), `j` (committed `a` before `q`), and `i` (committed `b` at `y` before
  `s`) are all currently settled, so `gate _ r` must be off.
- `k` (reached via `x →(a) j →(q) k`, avoiding the rejected `y →(a) k` transition) and `w` (reached
  via `y →(b) i →(s) w`) are both unsettled, so `gate _ r` must be on.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Witness of the on/off window for a single repair action `r` across the uncommitted states
`y, z` and the two committed branches `x →(a) j →(q) k` and `y →(b) i →(s) w`. -/
structure AuditWindow (H : Presentation D E) (gate : S → E → Prop) (a b q s r : E)
    (x y z j k i w : S) : Prop where
  report : AddsOne H q x y
  review : AddsOne H s y z
  onlyA : AddsOne H a x j
  withA : AddsOne H a y k
  afterA : AddsOne H q j k
  withB : AddsOne H b y i
  afterB : AddsOne H s i w
  lastB : AddsOne H b z w
  off : ¬gate y r ∧ ¬gate z r ∧ ¬gate j r ∧ ¬gate i r
  on : gate k r ∧ gate w r

variable {H : Presentation D E}

private theorem settled_of_unspent {act : E → Prop} {good fixed : S → E → Prop} {h : S}
    (noAct : Unspent H act h) : Settled H act good fixed h :=
  fun d hd hhd => False.elim (noAct d hhd hd)

private theorem settled_of_seen {act : E → Prop} {r c : E} {good fixed : S → E → Prop} {h : S}
    (ex : Exclusive H act) (unpaid : ∀ l d, fixed l d → H.seen l r)
    (hc : act c) (hseen : H.seen h c) (hnr : ¬H.seen h r) :
    Settled H act good fixed h ↔ good h c := by
  constructor
  · intro hset
    rcases hset c hc hseen with hgood | hfix
    · exact hgood
    · exact False.elim (hnr (unpaid h c hfix))
  · intro hgood d hd hhd
    rw [ex h d c hd hc hhd hseen]
    exact Or.inl hgood

private theorem gate_repair_iff {I : Feed H} {C : E → E → Prop} {act : E → Prop} {r : E}
    {good fixed gate : S → E → Prop}
    (run : Joint I C act (fun e => e = r) good fixed gate)
    (ex : Exclusive H act) (ready : ∀ l, ¬H.seen l r → Available H r l)
    {h : S} (hreach : (gated H gate).Reach D.root h) (hnr : ¬H.seen h r) :
    gate h r ↔ ¬Settled H act good fixed h := by
  constructor
  · intro hgr
    rcases ready h hnr with ⟨t, hadd⟩
    exact (run.2.safe h hreach r t hadd hgr).2 rfl
  · intro hns
    rcases run.2.move hreach (Or.inr hns) with ⟨e, t, hadd, hno, hge⟩
    have hor : act e ∨ e = r := Classical.byContradiction hno
    rcases hor with he | rfl
    · exact False.elim (hns fun d hd hhd => False.elim (Offer.empty ex ⟨he, t, hadd⟩ d hhd hd))
    · exact hge

/-- Under a single `Joint` controller governing `{a, b}` and a unique repair action `r`, an
`OpenPair` with a repair-unspent witness `l` realizes an `AuditWindow`: `r` is withheld at the
settled histories `y, z, j, i` and admitted at the unsettled histories `k, w`. -/
theorem Joint.audit_window {I : Feed H} {C : E → E → Prop} {a b q s r : E}
    {fixed gate : S → E → Prop}
    (run : Joint I C (EitherAct a b) (fun e => e = r) (wanted a b (disputed H q s)) fixed gate)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (sep : ∀ e, EitherAct a b e → e ≠ r)
    (clear : ∃ l, Both H a b l ∧ H.seen l q ∧ H.seen l s ∧ Unspent H (fun e => e = r) l)
    (ready : ∀ l, ¬H.seen l r → Available H r l)
    (unpaid : ∀ l c, fixed l c → H.seen l r) :
    ∃ x y z j k i w, AuditWindow H gate a b q s r x y z j k i w := by
  rcases run.turn_race ex ne o sep clear with ⟨x, y, _, z, i, w, _, hturn, hrace, hunspent⟩
  rcases hturn.forward.start.1 with ⟨j, honlyA⟩
  have honlyA : AddsOne H a x j := honlyA
  rcases hturn.forward.middle.1 with ⟨k, hwithA⟩
  have hwithA : AddsOne H a y k := hwithA
  have hafterA : AddsOne H q j k := replay_step honlyA hwithA hturn.forward.first
  have hnwr : ¬H.seen w r := fun hwr => hunspent r hwr rfl
  have hnzr : ¬H.seen z r := fun hzr => hnwr ((hrace.possible.seen r).mpr (Or.inl hzr))
  have hnir : ¬H.seen i r := fun hir => hnwr ((hrace.late.seen r).mpr (Or.inl hir))
  have hnyr : ¬H.seen y r := fun hyr => hnzr ((hturn.forward.second.seen r).mpr (Or.inl hyr))
  have hnxr : ¬H.seen x r := fun hxr => hnyr ((hturn.forward.first.seen r).mpr (Or.inl hxr))
  have hnjr : ¬H.seen j r := fun hjr =>
    ((honlyA.seen r).mp hjr).elim hnxr (fun hra => sep a (Or.inl rfl) hra.symm)
  have hnkr : ¬H.seen k r := fun hkr =>
    ((hwithA.seen r).mp hkr).elim hnyr (fun hra => sep a (Or.inl rfl) hra.symm)
  have hnq : ¬EitherAct a b q :=
    Offer.empty ex ⟨Or.inl rfl, hturn.forward.middle.1⟩ q hturn.forward.first.2.2
  have hns : ¬EitherAct a b s :=
    Offer.empty ex ⟨Or.inl rfl, hturn.forward.finish.1⟩ s hturn.forward.second.2.2
  have hnqr : q ≠ r := fun hqr => hnyr (hqr ▸ hturn.forward.first.2.2)
  have hgjq : gate j q := run.free j q hnq hnqr
  have hz_reach : (gated H gate).Reach D.root z :=
    Reach.tail hrace.reached ⟨s, hturn.forward.second, hturn.path.2.1⟩
  have hj_reach : (gated H gate).Reach D.root j :=
    Reach.tail hturn.initial ⟨a, honlyA, hturn.original.1⟩
  have hk_reach : (gated H gate).Reach D.root k :=
    Reach.tail hj_reach ⟨q, hafterA, hgjq⟩
  have hi_reach : (gated H gate).Reach D.root i :=
    Reach.tail hrace.reached ⟨b, hrace.actFirst, hrace.pass.1⟩
  have hnks : ¬H.seen k s := fun hks =>
    ((hwithA.seen s).mp hks).elim hturn.forward.second.2.1 (fun hsa => hns (Or.inl hsa))
  refine ⟨x, y, z, j, k, i, w,
    { report := hturn.forward.first
      review := hturn.forward.second
      onlyA := honlyA
      withA := hwithA
      afterA := hafterA
      withB := hrace.actFirst
      afterB := hrace.late
      lastB := hrace.possible
      off :=
        ⟨fun hgr => (gate_repair_iff run ex ready hrace.reached hnyr).mp hgr
            (settled_of_unspent (Offer.empty ex ⟨Or.inl rfl, hturn.forward.middle.1⟩)),
         fun hgr => (gate_repair_iff run ex ready hz_reach hnzr).mp hgr
            (settled_of_unspent (Offer.empty ex ⟨Or.inl rfl, hturn.forward.finish.1⟩)),
         fun hgr => (gate_repair_iff run ex ready hj_reach hnjr).mp hgr
            ((settled_of_seen ex unpaid (Or.inl rfl) honlyA.2.2 hnjr).mpr
              (Or.inl ⟨rfl, fun h => hafterA.2.1 h.1⟩)),
         fun hgr => (gate_repair_iff run ex ready hi_reach hnir).mp hgr
            ((settled_of_seen ex unpaid (Or.inr rfl) hrace.actFirst.2.2 hnir).mpr
              (Or.inr ⟨rfl, (hrace.actFirst.seen q).mpr (Or.inl hturn.forward.first.2.2),
                hrace.late.2.1⟩))⟩
      on :=
        ⟨(gate_repair_iff run ex ready hk_reach hnkr).mpr fun hset => by
            rcases (settled_of_seen ex unpaid (Or.inl rfl) hwithA.2.2 hnkr).mp hset with
              ⟨_, hnd⟩ | ⟨hab, _⟩
            · exact hnd ⟨hafterA.2.2, hnks⟩
            · exact ne hab,
         (gate_repair_iff run ex ready hrace.firstOutcome hnwr).mpr fun hset => by
            rcases (settled_of_seen ex unpaid (Or.inr rfl) hrace.possible.2.2 hnwr).mp hset with
              ⟨hba, _⟩ | ⟨_, hdw⟩
            · exact ne hba.symm
            · exact hdw.2 hrace.late.2.2⟩ }⟩

end Intrinsic.Repair
