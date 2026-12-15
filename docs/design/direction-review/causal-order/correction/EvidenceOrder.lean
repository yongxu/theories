import RequestWindow

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Both alternative actions `a` and `b` are immediately available at state `x`. -/
def Both (H : Presentation D E) (a b : E) (x : S) : Prop :=
  Available H a x ∧ Available H b x

/-- Two causally unrelated events `q` and `s` outside the strict past of alternatives `a, b`,
both already realized in some history where `a` and `b` are jointly available. -/
structure OpenPair (H : Presentation D E) (a b q s : E) : Prop where
  different : q ≠ s
  unordered : ¬H.net.prec q s ∧ ¬H.net.prec s q
  outside : (¬H.net.prec q a ∧ ¬H.net.prec s a) ∧ (¬H.net.prec q b ∧ ¬H.net.prec s b)
  together : ∃ w, Both H a b w ∧ H.seen w q ∧ H.seen w s

/-- A two-step interval adding `q` then `s` while keeping both `a` and `b` available throughout. -/
structure Interval (H : Presentation D E) (a b q s : E) (x y z : S) : Prop where
  start : Both H a b x
  middle : Both H a b y
  finish : Both H a b z
  first : AddsOne H q x y
  second : AddsOne H s y z

variable {H : Presentation D E} {a b q s : E}

/-- Without any global clock or `Full` assumption, for any state `w` where `a` and `b` are jointly
available and both `q` and `s` have occurred, the two events of an `OpenPair` can arrive in either
order between common endpoints below `w` while preserving the same choice window `{a, b}` at every step. -/
theorem OpenPair.below (o : OpenPair H a b q s) (w : S) (both : Both H a b w)
    (hwq : H.seen w q) (hws : H.seen w s) :
    ∃ x y v z, Interval H a b q s x y z ∧ Interval H a b s q x v z ∧ D.Reach z w := by
  rcases both with ⟨haw, hbw⟩
  rcases haw with ⟨wa, hwa⟩
  have hadda : AddsOne H a w wa := hwa
  rcases hbw with ⟨wb, hwb⟩
  have haddb : AddsOne H b w wb := hwb
  let U : E → Prop := fun d =>
    H.net.prec d q ∨ H.net.prec d s ∨ H.net.prec d a ∨ H.net.prec d b
  have hUsub : ∀ d, U d → H.seen w d := by
    intro d hd
    rcases hd with hdq | hds | hda | hdb
    · exact H.down w hdq hwq
    · exact H.down w hds hws
    · exact hadda.ready.2 d hda
    · exact haddb.ready.2 d hdb
  have hUdown : Down H.net U := by
    intro _ _ hpr hr
    rcases hr with hrq | hrs | hra | hrb
    · exact Or.inl (H.net.precTrans hpr hrq)
    · exact Or.inr (Or.inl (H.net.precTrans hpr hrs))
    · exact Or.inr (Or.inr (Or.inl (H.net.precTrans hpr hra)))
    · exact Or.inr (Or.inr (Or.inr (H.net.precTrans hpr hrb)))
  rcases H.realize w U hUsub hUdown with ⟨x, hx⟩
  have hnxq : ¬ H.seen x q := by
    intro hxq
    rcases (hx q).mp hxq with hqq | hqs | hqa | hqb
    · exact H.net.precIrrefl q hqq
    · exact o.unordered.1 hqs
    · exact o.outside.1.1 hqa
    · exact o.outside.2.1 hqb
  have hnxs : ¬ H.seen x s := by
    intro hxs
    rcases (hx s).mp hxs with hsq | hss | hsa | hsb
    · exact o.unordered.2 hsq
    · exact H.net.precIrrefl s hss
    · exact o.outside.1.2 hsa
    · exact o.outside.2.2 hsb
  have hrq : Ready H.net (H.seen x) q :=
    ⟨hnxq, fun f hfq => (hx f).mpr (Or.inl hfq)⟩
  have hrs : Ready H.net (H.seen x) s :=
    ⟨hnxs, fun f hfs => (hx f).mpr (Or.inr (Or.inl hfs))⟩
  have hxw : ∀ f, H.seen x f → H.seen w f := fun f hxf =>
    hUsub f ((hx f).mp hxf)
  rcases H.advance_within hxw hwq hrq with ⟨y, hxy_step, hy⟩
  rcases H.advance_within hxw hws hrs with ⟨v, hxv_step, hv⟩
  have hxy : AddsOne H q x y := ⟨hxy_step, hnxq, (hy q).mpr (Or.inr rfl)⟩
  have hxv : AddsOne H s x v := ⟨hxv_step, hnxs, (hv s).mpr (Or.inr rfl)⟩
  have hyw : ∀ f, H.seen y f → H.seen w f := fun f hyf =>
    ((hy f).mp hyf).elim (hxw f) (fun hEq => hEq ▸ hwq)
  have hvw : ∀ f, H.seen v f → H.seen w f := fun f hvf =>
    ((hv f).mp hvf).elim (hxw f) (fun hEq => hEq ▸ hws)
  have hnys : ¬ H.seen y s := fun hys =>
    ((hy s).mp hys).elim hnxs (fun hEq => o.different hEq.symm)
  have hrsy : Ready H.net (H.seen y) s :=
    ⟨hnys, fun f hfs => (hy f).mpr (Or.inl (hrs.2 f hfs))⟩
  rcases H.advance_within hyw hws hrsy with ⟨z, hyz_step, hz⟩
  have hyz : AddsOne H s y z := ⟨hyz_step, hnys, (hz s).mpr (Or.inr rfl)⟩
  have hzw : ∀ f, H.seen z f → H.seen w f := fun f hzf =>
    ((hz f).mp hzf).elim (hyw f) (fun hEq => hEq ▸ hws)
  have hvz : AddsOne H q v z := replay_step hxv hyz hxy
  have hboth : ∀ t, (∀ f, H.seen x f → H.seen t f) → (∀ f, H.seen t f → H.seen w f) →
      Both H a b t := by
    intro t hxt htw
    have htw_reach : D.Reach t w := (H.reach_iff t w).mpr htw
    have hta : Ready H.net (H.seen t) a :=
      ⟨fun hta => hadda.2.1 (htw a hta),
       fun f hfa => hxt f ((hx f).mpr (Or.inr (Or.inr (Or.inl hfa))))⟩
    have htb : Ready H.net (H.seen t) b :=
      ⟨fun htb => haddb.2.1 (htw b htb),
       fun f hfb => hxt f ((hx f).mpr (Or.inr (Or.inr (Or.inr hfb))))⟩
    refine ⟨(available_iff hta).mpr ?_, (available_iff htb).mpr ?_⟩
    · exact ⟨wa, htw_reach.trans (Reach.ofStep hadda.1), (H.seen_iff_reach_origin wa a).mp hadda.2.2⟩
    · exact ⟨wb, htw_reach.trans (Reach.ofStep haddb.1), (H.seen_iff_reach_origin wb b).mp haddb.2.2⟩
  have hbx : Both H a b x := hboth x (fun _ h => h) hxw
  have hby : Both H a b y := hboth y (fun f h => (hy f).mpr (Or.inl h)) hyw
  have hbv : Both H a b v := hboth v (fun f h => (hv f).mpr (Or.inl h)) hvw
  have hbz : Both H a b z := hboth z (fun f h => (hz f).mpr (Or.inl ((hy f).mpr (Or.inl h)))) hzw
  exact ⟨x, y, v, z,
    ⟨hbx, hby, hbz, hxy, hyz⟩,
    ⟨hbx, hbv, hbz, hxv, hvz⟩,
    (H.reach_iff z w).mpr hzw⟩

/-- Without any global clock or `Full` assumption, the two events of an `OpenPair` can arrive
in either order between common endpoints while preserving the same choice window `{a, b}` at every step. -/
theorem OpenPair.intervals (o : OpenPair H a b q s) :
    ∃ x y v z, Interval H a b q s x y z ∧ Interval H a b s q x v z := by
  rcases o.together with ⟨w, both, hwq, hws⟩
  rcases o.below w both hwq hws with ⟨x, y, v, z, hqs, hsq, _⟩
  exact ⟨x, y, v, z, hqs, hsq⟩

end Intrinsic.Repair
