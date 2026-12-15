import LiveService

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E V M : Type u} {D : System S} {B : Type}

/-- A state paired with a first-receipt list reachable along `H` without gating restrictions. -/
def Marked (H : Presentation D E) (route : E → Option M) (z : S × List M) : Prop :=
  Firsts H (fun _ _ => True) route z.1 z.2

/-- Relational replay simulation: `R` relates each first-receipt list to one or more memory states
of the original controller that agree with `f` and can be driven by finite replay in `learn m ls`
back into `R` after any message step `step m`. -/
structure Simulates (step : M → V → V) (init : V) (pick : V → B) (f : List M → B)
    (R : List M → V → Prop) : Prop where
  start : R [] init
  agrees : ∀ ls v, R ls v → f ls = pick v
  more : ∀ ls v, R ls v → ls.Nodup → ∀ m, ∃ w,
    Echoes step (learn m ls) (step m v) w ∧ R (learn m ls) w

variable {H : Presentation D E} {K : Mandate S E} {supply : B → S → E → Prop}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {f : List M → B} {R : List M → V → Prop}

private theorem pushAt_learn_seen {x : S} {ls : List M} {d : E}
    (hx : Firsts H (fun _ _ => True) route x ls) (hseen : H.seen x d) :
    pushAt route learn d ls = ls := by
  cases hrd : route d with
  | none =>
    simp only [pushAt, hrd]
  | some m =>
    simp only [pushAt, hrd]
    have hm : m ∈ ls := (hx.mem m).mpr ⟨d, hseen, hrd⟩
    rw [learn, if_pos hm]

private theorem echoes_learn_eq {ms ls ls' : List M}
    (hsub : ∀ m, m ∈ ms → m ∈ ls) (hech : Echoes learn ms ls ls') :
    ls' = ls := by
  induction hech with
  | same => rfl
  | add _ hm ih =>
    have hmem := hsub _ hm
    rw [ih, learn, if_pos hmem]

private theorem burst_learn_eq {x : S} {ls ls' : List M}
    (hx : Firsts H (fun _ _ => True) route x ls)
    (hb : Burst H route learn x ls ls') :
    ls' = ls := by
  rcases hb with ⟨ms, hms, hech⟩
  exact echoes_learn_eq (fun m hm => by
    rcases hms m hm with ⟨d, hseen, hrd⟩
    exact (hx.mem m).mpr ⟨d, hseen, hrd⟩) hech

private theorem marked_step (h : Simulates step init pick f R) {x y : S} {ls : List M} {v : V}
    {d : E} (hx : Firsts H (fun _ _ => True) route x ls) (hv : R ls v) (hadd : AddsOne H d x y) :
    Firsts H (fun _ _ => True) route y (pushAt route learn d ls) ∧
      ∃ v', Burst H route step y (pushAt route step d v) v' ∧ R (pushAt route learn d ls) v' := by
  have hy : Firsts H (fun _ _ => True) route y (pushAt route learn d ls) :=
    (learned H (fun _ _ => True) route).1.next x ls hx d y hadd trivial
  refine ⟨hy, ?_⟩
  cases hrd : route d with
  | none =>
    simp only [pushAt, hrd]
    exact ⟨v, Burst.same H route step y v, hv⟩
  | some m =>
    simp only [pushAt, hrd] at hy ⊢
    rcases h.more ls v hv hx.nodup m with ⟨w, hech, hw⟩
    exact ⟨w, ⟨learn m ls, fun m' hm' => (hy.mem m').mp hm', hech⟩, hw⟩

/-- Every reachable state of the first-receipt driven run remains `Marked` and is related by `R` to
some reachable state of the original controller at the same physical state. -/
theorem Simulates.lift_reach (h : Simulates step init pick f R) {z : S × List M}
    (hr : (driven H supply route learn [] f).Reach (D.root, []) z) :
    Marked H route z ∧
      ∃ v, R z.2 v ∧ (driven H supply route step init pick).Reach (D.root, init) (z.1, v) := by
  induction hr with
  | refl =>
    exact ⟨Firsts.start, init, h.start, Reach.refl (D.root, init)⟩
  | tail _ hstep ih =>
    rcases ih with ⟨ha, v, hrel, hreach⟩
    rcases hstep with ⟨d, hadd, hsup, hpush⟩ | ⟨d, hseen, hx, hpush⟩
    · rcases marked_step h ha hrel hadd with ⟨hb, v', hburst, hrel'⟩
      rw [h.agrees _ v hrel] at hsup
      refine ⟨?_, v', ?_, ?_⟩
      · rw [Marked, hpush]
        exact hb
      · rw [hpush]
        exact hrel'
      · exact hburst.reach (Reach.tail hreach (Or.inl ⟨d, hadd, hsup, rfl⟩))
    · have h2 := hpush.trans (pushAt_learn_seen ha hseen)
      refine ⟨?_, v, ?_, ?_⟩
      · rw [Marked, hx, h2]
        exact ha
      · rw [h2]
        exact hrel
      · rw [hx]
        exact hreach

/-- Every `pulse` step of the first-receipt driven run from a `Marked` state related to `v`
preserves `Marked` and lifts to a `pulse` step of the original controller from `(z.1, v)`. -/
theorem Simulates.lift_pulse (h : Simulates step init pick f R) {z w : S × List M} {v : V}
    (hz : Marked H route z) (hrel : R z.2 v)
    (hp : (pulse H K supply route learn [] f).step z w) :
    Marked H route w ∧
      ∃ v', R w.2 v' ∧ (pulse H K supply route step init pick).step (z.1, v) (w.1, v') := by
  rcases hp with ⟨d, hadd, hsup, hnotopt, hburst⟩
  rcases marked_step h hz hrel hadd with ⟨hw1, v', hburst', hrel'⟩
  have hw2 : w.2 = pushAt route learn d z.2 := burst_learn_eq hw1 hburst
  rw [h.agrees z.2 v hrel] at hsup
  refine ⟨?_, v', ?_, ⟨d, hadd, hsup, hnotopt, hburst'⟩⟩
  · rw [Marked, hw2]
    exact hw1
  · rw [hw2]
    exact hrel'

/-- Transfer of `Sure` progress from a simulated controller back to first-receipt memory `learn`. -/
private theorem lift_sure (h : Simulates step init pick f R)
    {u : S × V} (hu : Sure (pulse H K supply route step init pick) (fun w => ¬ K.need w.1) u) :
    ∀ z : S × List M, Marked H route z → R z.2 u.2 → z.1 = u.1 →
      Sure (pulse H K supply route learn [] f) (fun w => ¬ K.need w.1) z := by
  induction hu with
  | hit hdone =>
    intro z _ _ hfst
    rw [← hfst] at hdone
    exact Sure.hit hdone
  | more hstep _ ih =>
    intro z hz hrel hfst
    refine Sure.more ?_ ?_
    · rcases hstep with ⟨y, d, hadd, hsup, hno, _⟩
      rw [← hfst] at hadd hsup
      rw [← h.agrees z.2 _ hrel] at hsup
      exact ⟨(y.1, pushAt route learn d z.2), d, hadd, hsup, hno,
        Burst.same H route learn y.1 (pushAt route learn d z.2)⟩
    · intro w hp
      rcases h.lift_pulse hz hrel hp with ⟨hw, v', hrel', hp'⟩
      rw [hfst] at hp'
      exact ih (w.1, v') hp' w hw hrel' rfl

/-- Any first-receipt policy `f` relationally simulated by a serving controller `(step, init, pick)`
under finite replay of already received messages still satisfies `Serves`. -/
theorem Simulates.transfer (h : Simulates step init pick f R)
    (ok : Serves H K supply route step init pick) :
    Serves H K supply route learn [] f :=
  { free := fun z hz d hav hfree => by
      rcases h.lift_reach hz with ⟨_, v, hrel, hreach⟩
      rw [h.agrees z.2 v hrel]
      exact ok.free (z.1, v) hreach d hav hfree
    safe := fun z hz d y hadd hsup => by
      rcases h.lift_reach hz with ⟨_, v, hrel, hreach⟩
      rw [h.agrees z.2 v hrel] at hsup
      exact ok.safe (z.1, v) hreach d y hadd hsup
    progress := fun z hz => by
      rcases h.lift_reach hz with ⟨hmark, v, hrel, hreach⟩
      exact lift_sure h (ok.progress (z.1, v) hreach) z hmark hrel rfl }

end Intrinsic.Repair.Receipt
