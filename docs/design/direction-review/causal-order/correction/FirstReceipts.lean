import Streaming

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S}

/-- Advance summary `v` on event `d` via `route`; silent events (`none`) leave `v` unchanged. -/
def pushAt (route : E → Option M) (step : M → V → V) (d : E) (v : V) : V :=
  match route d with
  | none => v
  | some m => step m v

/-- Observer tracking a gated presentation through a routed message step; duplicate replay is
added separately via `Repeats H (pushAt route step) fits`. -/
structure Observer (H : Presentation D E) (gate : S → E → Prop) (route : E → Option M)
    (step : M → V → V) (fits : S → V → Prop) : Prop where
  start : ∃ v, fits D.root v
  next : ∀ x v, fits x v → ∀ d y, AddsOne H d x y → gate x d → fits y (pushAt route step d v)

/-- Every state reachable under `gated H gate` admits some summary satisfying `fits`. -/
theorem Observer.at_reach {H : Presentation D E} {gate : S → E → Prop}
    {route : E → Option M} {step : M → V → V} {fits : S → V → Prop}
    (o : Observer H gate route step fits) {x : S}
    (hx : (gated H gate).Reach D.root x) : ∃ v, fits x v := by
  induction hx with
  | refl => exact o.start
  | tail _ hstep ih =>
    rcases ih with ⟨v, hv⟩
    rcases hstep with ⟨d, hadd, hgate⟩
    exact ⟨pushAt route step d v, o.next _ v hv d _ hadd hgate⟩

/-- An optional routed message is already recorded in `ls` (vacuously true for `none`). -/
def Old (ls : List M) (c : Option M) : Prop :=
  ∀ m, c = some m → m ∈ ls

/-- Lists of first-received messages along gated runs of `H`, in reverse order of first arrival. -/
inductive Firsts (H : Presentation D E) (gate : S → E → Prop) (route : E → Option M) :
    S → List M → Prop
  | start : Firsts H gate route D.root []
  | quiet {x y : S} {d : E} {ls : List M} :
      Firsts H gate route x ls → AddsOne H d x y → gate x d → Old ls (route d) →
      Firsts H gate route y ls
  | fresh {x y : S} {d : E} {ls : List M} {m : M} :
      Firsts H gate route x ls → AddsOne H d x y → gate x d → route d = some m → m ∉ ls →
      Firsts H gate route y (m :: ls)

/-- A message belongs to a first-receipt list at `x` iff some event seen at `x` routes to it. -/
theorem Firsts.mem {H : Presentation D E} {gate : S → E → Prop} {route : E → Option M}
    {x : S} {ls : List M} (h : Firsts H gate route x ls) (m : M) :
    m ∈ ls ↔ ∃ e, H.seen x e ∧ route e = some m := by
  induction h with
  | start =>
    constructor
    · intro hm
      cases hm
    · rintro ⟨e, he, _⟩
      exact False.elim (H.empty e he)
  | quiet _ hadd _ hold ih =>
    rw [ih]
    constructor
    · rintro ⟨e, he, hr⟩
      exact ⟨e, (hadd.seen e).mpr (Or.inl he), hr⟩
    · rintro ⟨e, he, hr⟩
      rcases (hadd.seen e).mp he with hxe | rfl
      · exact ⟨e, hxe, hr⟩
      · exact ih.mp (hold m hr)
  | fresh _ hadd _ hrd _ ih =>
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨_, hadd.2.2, hrd⟩
      · rcases ih.mp hm' with ⟨e, he, hr⟩
        exact ⟨e, (hadd.seen e).mpr (Or.inl he), hr⟩
    · rintro ⟨e, he, hr⟩
      rcases (hadd.seen e).mp he with hxe | rfl
      · exact List.mem_cons.mpr (Or.inr (ih.mpr ⟨e, hxe, hr⟩))
      · rw [hrd] at hr
        cases hr
        exact List.mem_cons.mpr (Or.inl rfl)

/-- First-receipt lists contain no duplicate messages. -/
theorem Firsts.nodup {H : Presentation D E} {gate : S → E → Prop} {route : E → Option M}
    {x : S} {ls : List M} (h : Firsts H gate route x ls) : ls.Nodup := by
  induction h with
  | start => exact List.nodup_nil
  | quiet _ _ _ _ ih => exact ih
  | fresh _ _ _ _ hnot ih => exact List.nodup_cons.mpr ⟨hnot, ih⟩

open Classical in
/-- Record message `m` at the head of `ls` if it has not been received before. -/
noncomputable def learn (m : M) (ls : List M) : List M :=
  if m ∈ ls then ls else m :: ls

/-- Recording first receipts via `learn` forms a repeat-tolerant observer for `Firsts`. -/
theorem learned (H : Presentation D E) (gate : S → E → Prop) (route : E → Option M) :
    Observer H gate route learn (Firsts H gate route) ∧
    Repeats H (pushAt route learn) (Firsts H gate route) := by
  constructor
  · refine ⟨⟨[], Firsts.start⟩, ?_⟩
    intro x ls hls d y hadd hgate
    cases hrd : route d with
    | none =>
      simp only [pushAt, hrd]
      refine Firsts.quiet hls hadd hgate ?_
      intro m hm
      rw [hrd] at hm
      cases hm
    | some m =>
      simp only [pushAt, hrd]
      by_cases hm : m ∈ ls
      · rw [learn, if_pos hm]
        refine Firsts.quiet hls hadd hgate ?_
        intro m' hm'
        rw [hrd] at hm'
        cases hm'
        exact hm
      · rw [learn, if_neg hm]
        exact Firsts.fresh hls hadd hgate hrd hm
  · intro x ls hls d hseen
    cases hrd : route d with
    | none =>
      simp only [pushAt, hrd]
      exact hls
    | some m =>
      simp only [pushAt, hrd]
      have hm : m ∈ ls := (hls.mem m).mpr ⟨d, hseen, hrd⟩
      rw [learn, if_pos hm]
      exact hls

end Intrinsic.Repair.Receipt
