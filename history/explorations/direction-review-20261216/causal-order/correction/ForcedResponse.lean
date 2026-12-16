import Streaming
import Aftercare

/-!
# ForcedResponse: Local Streaming Without a Pre-Given Gate Table

When a mandate `K` uniquely forces every non-free permitted step (`ForcedService`), a local
streaming controller (`LocalService`) specified solely by local safety and local availability
induces a `Reader` on the joint invariant `fits x m ∧ (gated H gate).Reach D.root x` for any
reactive controller `gate`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E V : Type u} {D : System S}

/-- Mandate property under which every non-free allowed step requires service and is the unique
non-optional allowed step at that state. -/
structure ForcedService (H : Presentation D E) (K : Mandate S E) : Prop where
  due : ∀ x d y, AddsOne H d x y → ¬ K.free d → K.allow x d y → K.need x
  only : ∀ x d y e z, AddsOne H d x y → ¬ K.free d → K.allow x d y →
    AddsOne H e x z → ¬ K.optional e → K.allow x e z → e = d

/-- Local streaming specification requiring only summary maintenance, single-step safety, and
existence of a non-optional permitted step whenever service is needed. -/
structure LocalService (H : Presentation D E) (K : Mandate S E)
    (push : E → V → V) (ask : E → V → Prop) (fits : S → V → Prop) : Prop where
  start : ∃ m, fits D.root m
  next : ∀ x m, fits x m → ∀ d y, AddsOne H d x y → (K.free d ∨ ask d m) → fits y (push d m)
  safe : ∀ x m, fits x m → ∀ d y, AddsOne H d x y → (K.free d ∨ ask d m) → K.allow x d y
  move : ∀ x m, fits x m → K.need x → ∃ d y, AddsOne H d x y ∧ ¬ K.optional d ∧ (K.free d ∨ ask d m)

variable {H : Presentation D E} {K : Mandate S E}
  {push : E → V → V} {ask : E → V → Prop} {fits : S → V → Prop}

/-- Under `ForcedService`, any locally safe policy that moves when needed admits a non-free
available step iff `K.allow` holds for it. -/
theorem ForcedService.admit_iff_allow (sole : ForcedService H K)
    {x y : S} {d : E} {p : E → Prop}
    (hadd : AddsOne H d x y) (hnf : ¬ K.free d)
    (hsafe : ∀ e z, AddsOne H e x z → p e → K.allow x e z)
    (hmove : K.need x → ∃ e z, AddsOne H e x z ∧ ¬ K.optional e ∧ p e) :
    p d ↔ K.allow x d y := by
  constructor
  · exact hsafe d y hadd
  · intro hallow
    rcases hmove (sole.due x d y hadd hnf hallow) with ⟨e, z, hadd', hno, hpe⟩
    have heq : e = d := sole.only x d y e z hadd hnf hallow hadd' hno (hsafe e z hadd' hpe)
    exact heq ▸ hpe

/-- Any `LocalService` implementation acts as a `Reader` for any reactive controller `gate` on the
joint invariant `fits x m ∧ (gated H gate).Reach D.root x`. -/
theorem ForcedService.reader (sole : ForcedService H K) {ctl : E → Prop}
    (control : ∀ e, ctl e ↔ ¬ K.free e) {gate : S → E → Prop}
    (hr : Reacts H K gate)
    (localRun : LocalService H K push ask fits) :
    Reader H gate ctl push ask (fun x m => fits x m ∧ (gated H gate).Reach D.root x) := by
  refine
    { start := ?_
      next := ?_
      answers := ?_ }
  · rcases localRun.start with ⟨m, hm⟩
    exact ⟨m, hm, Reach.refl D.root⟩
  · intro x m ⟨hfit, hx⟩ d y hadd hgate
    refine ⟨localRun.next x m hfit d y hadd ?_, Reach.tail hx ⟨d, hadd, hgate⟩⟩
    by_cases hfree : K.free d
    · exact Or.inl hfree
    · exact (sole.admit_iff_allow hadd hfree (localRun.safe x m hfit) (localRun.move x m hfit)).mpr
        (hr.safe x hx d y hadd hgate)
  · intro x m ⟨hfit, hx⟩ d hctl ⟨y, hadd⟩
    have hnf : ¬ K.free d := (control d).mp hctl
    have hgate : gate x d ↔ K.allow x d y :=
      sole.admit_iff_allow hadd hnf (hr.safe x hx) (hr.move hx)
    have hloc : (K.free d ∨ ask d m) ↔ K.allow x d y :=
      sole.admit_iff_allow hadd hnf (localRun.safe x m hfit) (localRun.move x m hfit)
    exact hgate.trans (hloc.symm.trans ⟨fun h => h.resolve_left hnf, Or.inr⟩)

/-- Duplicate-message tolerance lifts directly to the joint invariant with reachability. -/
theorem local_repeats {gate : S → E → Prop} (rep : Repeats H push fits) :
    Repeats H push (fun x m => fits x m ∧ (gated H gate).Reach D.root x) :=
  fun x m ⟨hfit, hx⟩ d hseen => ⟨rep x m hfit d hseen, hx⟩

/-- For exclusive `act`, unique `good`, and a singleton repair event `r`, `aftercare` satisfies
`ForcedService` without assuming that `r` is executable or that a remedy exists. -/
theorem aftercare_forced {act : E → Prop} {good fixed : S → E → Prop} {r : E}
    (ex : Exclusive H act) (unique : ∀ x d e, good x d → good x e → d = e) :
    ForcedService H (aftercare H act (fun d => d = r) good fixed) := by
  refine ⟨?_, ?_⟩
  · intro x d y hadd hnf hallow
    have hd : act d ∨ d = r := Classical.byContradiction hnf
    rcases hd with hact | hr
    · exact Or.inl ⟨d, ⟨hact, y, hadd⟩, hallow.1 hact⟩
    · exact Or.inr (hallow.2 hr)
  · intro x d y e z hadd hnf hallowd hadde hno hallowe
    have settled_of_offer : ∀ {c : E} {w : S}, act c → AddsOne H c x w →
        Settled H act good fixed x := fun hact haddw a ha hseen =>
      False.elim (Offer.empty ex ⟨hact, _, haddw⟩ a hseen ha)
    have hd : act d ∨ d = r := Classical.byContradiction hnf
    have he : act e ∨ e = r := Classical.byContradiction hno
    rcases hd with hactd | hdr
    · rcases he with hacte | her
      · exact unique x e d (hallowe.1 hacte) (hallowd.1 hactd)
      · exact False.elim (hallowe.2 her (settled_of_offer hactd hadd))
    · rcases he with hacte | her
      · exact False.elim (hallowd.2 hdr (settled_of_offer hacte hadde))
      · exact her.trans hdr.symm

end Intrinsic.Repair
