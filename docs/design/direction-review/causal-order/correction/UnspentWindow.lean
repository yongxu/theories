import EvidenceOrder
import OneRecovery

/-!
# UnspentWindow: General Criterion for an Unspent `OpenPair` Window

Characterizes when an `OpenPair H a b q s` admits an `r`-unspent state where both `a` and `b`
remain available and both `q` and `s` have occurred:
- `BeforeRepair H a b q s r` states the past-direction condition that `r` is neither a strict
  causal predecessor of `a`, `b`, `q`, or `s`, nor equal to `q` or `s`. It does not require
  causal independence or concurrency (in particular, `r` may lie in the strict future of `a`, `b`,
  `q`, or `s`), nor does it assume that `r` is actually available or recognizable by an agent.
- `OpenPair.unspent_iff` proves that an `r`-unspent state witnessing `Both H a b l`, `H.seen l q`,
  and `H.seen l s` exists iff `BeforeRepair H a b q s r`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Past-direction condition stating that `r` is neither a strict causal predecessor of `a`, `b`,
`q`, or `s`, nor equal to `q` or `s`. This is not causal independence or concurrency, and does not
assume that `r` is usable or recognizable. -/
def BeforeRepair (H : Presentation D E) (a b q s r : E) : Prop :=
  ¬H.net.prec r a ∧ ¬H.net.prec r b ∧ q ≠ r ∧ ¬H.net.prec r q ∧ s ≠ r ∧ ¬H.net.prec r s

variable {H : Presentation D E} {a b q s : E}

/-- An `OpenPair H a b q s` admits an `r`-unspent state where both `a` and `b` are available and
both `q` and `s` have occurred iff `BeforeRepair H a b q s r`. -/
theorem OpenPair.unspent_iff (o : OpenPair H a b q s) (r : E) :
    (∃ l, Both H a b l ∧ H.seen l q ∧ H.seen l s ∧ Unspent H (fun e => e = r) l) ↔
      BeforeRepair H a b q s r := by
  constructor
  · rintro ⟨l, ⟨hal, hbl⟩, hlq, hls, hun⟩
    refine ⟨?_, ?_, hun q hlq, ?_, hun s hls, ?_⟩
    · intro hra
      exact hun r (((H.next_iff l a).mp hal).1.2 r hra) rfl
    · intro hrb
      exact hun r (((H.next_iff l b).mp hbl).1.2 r hrb) rfl
    · intro hrq
      exact hun r (H.down l hrq hlq) rfl
    · intro hrs
      exact hun r (H.down l hrs hls) rfl
  · rintro ⟨hnra, hnrb, hqr, hnrq, hsr, hnrs⟩
    rcases o.together with ⟨w, ⟨haw, hbw⟩, hwq, hws⟩
    let U : E → Prop := fun d =>
      H.seen w d ∧ d ≠ r ∧ ¬H.net.prec r d
    have hsub : ∀ d, U d → H.seen w d := fun _ hd => hd.1
    have hdown : Down H.net U := by
      intro p d hpd hd
      refine ⟨H.down w hpd hd.1, ?_, ?_⟩
      · intro hp
        subst hp
        exact hd.2.2 hpd
      · intro hrp
        exact hd.2.2 (H.net.precTrans hrp hpd)
    rcases H.realize w U hsub hdown with ⟨l, hl⟩
    have hlw : D.Reach l w :=
      (H.reach_iff l w).mpr fun d hd => ((hl d).mp hd).1
    have hav : ∀ t : E, ¬H.net.prec r t → Available H t w → Available H t l := by
      intro t hnrt htw
      rcases htw with ⟨wt, hwt⟩
      have hadd : AddsOne H t w wt := hwt
      have hrt : Ready H.net (H.seen l) t := by
        refine ⟨fun hlt => hadd.2.1 ((hl t).mp hlt).1, fun d hdt => (hl d).mpr ?_⟩
        exact ⟨hadd.ready.2 d hdt,
          fun hEq => hnrt (hEq ▸ hdt),
          fun hrd => hnrt (H.net.precTrans hrd hdt)⟩
      exact (H.next_iff l t).mpr ⟨hrt, wt, hlw.trans (Reach.ofStep hadd.1), hadd.2.2⟩
    exact ⟨l, ⟨hav a hnra haw, hav b hnrb hbw⟩,
      (hl q).mpr ⟨hwq, hqr, hnrq⟩,
      (hl s).mpr ⟨hws, hsr, hnrs⟩,
      fun d hld => ((hl d).mp hld).2.1⟩

end Intrinsic.Repair
