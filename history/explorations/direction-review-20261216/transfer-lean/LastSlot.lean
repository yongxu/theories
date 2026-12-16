import LateSignal

/-!
# A last-round receipt can be indispensable at arbitrarily long horizons
-/
set_option autoImplicit false
namespace LastSlot

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply ShortScript LastRead EarlierRead LongPreparation SpareFlight

variable {p : Menu R}

/-- Only the last post-state is missing. Every earlier state and sign
can be used adaptively, and the final sign is still delivered. -/
theorem price (ne : x ≠ y) (routes : Valid o life p) (closed : ¬ spare R o life)
    (m j : Nat) :
    let s := play (2*m+3) (3*m+5) o life 3 ⟨[],[]⟩ (preparation p.c.val p.i.val m)
    possible R (2*m+3) (3*m+5) o life 3 s j ↔ m+2 ≤ j := by
  intro s
  have fullTime := unbounded ne routes.hi routes.lo routes.both p.i.property p.l.property
    p.c.property closed m
  cases j with
  | zero =>
    constructor
    · intro yes
      have := (fullTime 0).mp (LateSignal.weaker yes)
      omega
    · omega
  | succ k =>
    have shape : s = stage x m 0 := generated ne routes.hi routes.both _
    have cap : ReleaseWindow.capped s.busy :=
      ReleaseWindow.generated _ _ _ _ _ _ _ (by simp [ReleaseWindow.capped])
    have gap : WindowTime.Short x y (2*m+3) (3*m+5) 3 s m := by
      apply WindowTime.fromCounts (i := 3) ne (by decide) cap
      · rw [shape,stage,show 2*m+2*3-1 = 2*m+5 by omega]
      · rw [shape,freeAt _ _ _ (Nat.zero_le _)]
    rw [LateSignal.exact routes closed gap,fullTime k]
    omega

theorem sharp (ne : x ≠ y) (routes : Valid o life p) (closed : ¬ spare R o life) (m : Nat) :
    let s := play (2*m+3) (3*m+5) o life 3 ⟨[],[]⟩ (preparation p.c.val p.i.val m)
    solvesWith (2*m+3) (3*m+5) o life 3 s (FeedbackBudget.reader p (2*m+3) (3*m+5) o 3 (m+1) s) ∧
    ¬ ∃ T : Trial R (m+1) 0, solvesWith (2*m+3) (3*m+5) o life 3 s T := by
  intro s
  refine ⟨FeedbackBudget.adequate routes (by decide) ?_,?_⟩
  · exact (unbounded ne routes.hi routes.lo routes.both p.i.property p.l.property
      p.c.property closed m _).mpr (Nat.le_refl _)
  · rintro ⟨T,ok⟩
    have := (price ne routes closed m _).mp (covers (noCount T) ok)
    omega

#print axioms price
#print axioms sharp

end LastSlot
