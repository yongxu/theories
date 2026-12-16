import Reachable
import Availability
import ProcessOrder

set_option autoImplicit false

/-!
Occurrence-count bridge between an action-labeled process `(proc, s)` and the intrinsic
reachable-state transition system `bare proc s := (base proc s).active`.

Scope: for arbitrary `{S A : Type}` with `[DecidableEq A]`, a process `proc : Process S A`,
and initial state `s : S`, without assuming determinism or fixing any concrete process instance:
- `base proc s` forgets action labels; `Point proc s` and `bare proc s` restrict to states
  reachable from `s`, with `point` and `point_trace` mediating between `Trace` and `Point`.
- `Occ proc s` collects actually `Possible` occurrence-indexed events `(a, k)`.
- `Faithful proc s` holds iff reachable states are faithfully tracked (`Tracks M` plus
  extensionality) by a marking `M : Point proc s → Occ proc s → Prop`.
- Any tracking marking `M` satisfies the root-emptiness, visibility, single-event growth,
  and one-step availability (`Tracks.next_iff`) interfaces required by `Intrinsic.System`.
-/

namespace Intrinsic.Occurrences

open Intrinsic.System Dao.Core.Unfolding ProcessOrder

section ReachBridge

variable {S A : Type} {proc : Process S A} {s t : S} {w : List A}

/-- Unlabeled transition system obtained from `(proc, s)` by forgetting action labels. -/
def base (proc : Process S A) (s : S) : Intrinsic.System S :=
  ⟨s, fun x y => ∃ a, proc.step x a y⟩

/-- States reachable from `s` in `base proc s`. -/
abbrev Point (proc : Process S A) (s : S) :=
  (base proc s).Active

/-- Unlabeled transition system restricted to states reachable from `s`. -/
abbrev bare (proc : Process S A) (s : S) :=
  (base proc s).active

private theorem reach_of_trace {u v : S} {w : List A} (h : Trace proc u w v) :
    (base proc s).Reach u v := by
  induction h with
  | nil u => exact Intrinsic.System.Reach.refl u
  | cons hstep _ ih =>
    exact Intrinsic.System.Reach.trans
      (Intrinsic.System.Reach.ofStep (D := base proc s) ⟨_, hstep⟩) ih

private theorem trace_of_reach {u v : S} (h : (base proc s).Reach u v) :
    ∃ w, Trace proc u w v := by
  induction h with
  | refl => exact ⟨[], .nil _⟩
  | tail _ hstep ih =>
    rcases ih with ⟨w, hw⟩
    rcases hstep with ⟨a, ha⟩
    exact ⟨w ++ [a], traceAppendIff.mpr ⟨_, hw, traceSingletonIff.mpr ha⟩⟩

/-- Embed the endpoint of a finite trace from `s` as a reachable point of `base proc s`. -/
def point (h : Trace proc s w t) : Point proc s :=
  ⟨t, reach_of_trace h⟩

/-- Every reachable point of `base proc s` is the endpoint of some finite trace from `s`. -/
theorem point_trace (x : Point proc s) : ∃ w, Trace proc s w x.val :=
  trace_of_reach x.property

end ReachBridge

section Counting

variable {S A : Type} [DecidableEq A] {proc : Process S A} {s t : S} {w : List A}

/-- Actually possible occurrence-indexed events `(a, k)` from `(proc, s)`. -/
abbrev Occ (proc : Process S A) (s : S) :=
  { f : A × Nat // Possible proc s f }

/-- Any occurrence strictly below the action count of a reachable trace is `Possible`. -/
theorem possible_of_lt (hw : Trace proc s w t) {f : A × Nat} (hlt : f.2 < w.count f.1) :
    Possible proc s f := by
  obtain ⟨u, r, hu, hcnt, hen, _⟩ := prefix_before_event hw hlt
  exact ⟨u, r, hu, hcnt, hen⟩

/-- Reachable end-states coincide iff their witnessed traces have identical action counts. -/
def Faithful (proc : Process S A) (s : S) : Prop :=
  ∀ {w v : List A} {t u : S}, Trace proc s w t → Trace proc s v u →
    (t = u ↔ ∀ a, w.count a = v.count a)

/-- Marking `M` reads each trace endpoint by the occurrences strictly below its action counts. -/
def Tracks (M : Point proc s → Occ proc s → Prop) : Prop :=
  ∀ {w : List A} {t : S} (h : Trace proc s w t) (e : Occ proc s),
    M (point h) e ↔ e.val.2 < w.count e.val.1

private theorem occ_iff_count_eq {w v : List A} {t u : S}
    (hw : Trace proc s w t) (hv : Trace proc s v u) :
    (∀ e : Occ proc s, e.val.2 < w.count e.val.1 ↔ e.val.2 < v.count e.val.1) ↔
      (∀ a, w.count a = v.count a) := by
  constructor
  · intro hocc a
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      intro hlt
      let e : Occ proc s := ⟨(a, v.count a), possible_of_lt hw (f := (a, v.count a)) hlt⟩
      exact Nat.lt_irrefl _ ((hocc e).mp hlt)
    · apply Nat.le_of_not_lt
      intro hlt
      let e : Occ proc s := ⟨(a, w.count a), possible_of_lt hv (f := (a, w.count a)) hlt⟩
      exact Nat.lt_irrefl _ ((hocc e).mpr hlt)
  · intro hcnt e
    rw [hcnt e.val.1]

/-- Action-count faithfulness holds iff reachable points admit an extensional tracking marking. -/
theorem faithful_iff_tracks (proc : Process S A) (s : S) :
    Faithful proc s ↔
      ∃ M : Point proc s → Occ proc s → Prop,
        Tracks M ∧ ∀ {x y}, (∀ e, M x e ↔ M y e) → x = y := by
  constructor
  · intro hF
    let M : Point proc s → Occ proc s → Prop :=
      fun x e => ∃ w, Trace proc s w x.val ∧ e.val.2 < w.count e.val.1
    have hT : Tracks M := by
      intro w t hw e
      constructor
      · rintro ⟨v, hv, hlt⟩
        have hcnt : w.count e.val.1 = v.count e.val.1 := ((hF hw hv).mp rfl) e.val.1
        rw [hcnt]
        exact hlt
      · intro hlt
        exact ⟨w, hw, hlt⟩
    refine ⟨M, hT, ?_⟩
    intro x y hxy
    obtain ⟨w, hw⟩ := point_trace x
    obtain ⟨v, hv⟩ := point_trace y
    have hx : point hw = x := Subtype.ext rfl
    have hy : point hv = y := Subtype.ext rfl
    have hocc : ∀ e : Occ proc s, e.val.2 < w.count e.val.1 ↔ e.val.2 < v.count e.val.1 := by
      intro e
      rw [← hT hw e, ← hT hv e, hx, hy]
      exact hxy e
    exact Subtype.ext ((hF hw hv).mpr ((occ_iff_count_eq hw hv).mp hocc))
  · rintro ⟨M, hT, hext⟩ w v t u hw hv
    constructor
    · intro htu
      have hpt : point hw = point hv := Subtype.ext htu
      refine (occ_iff_count_eq hw hv).mp fun e => ?_
      rw [← hT hw e, ← hT hv e, hpt]
    · intro hcnt
      have hocc := (occ_iff_count_eq hw hv).mpr hcnt
      have hpt : point hw = point hv := hext fun e => by
        rw [hT hw e, hT hv e]
        exact hocc e
      exact congrArg Subtype.val hpt

/-- No occurrence is marked at the root of `bare proc s`. -/
theorem Tracks.empty {M : Point proc s → Occ proc s → Prop} (h : Tracks M) :
    ∀ e, ¬ M (bare proc s).root e := by
  intro e hm
  have hnil : Trace proc s [] s := .nil s
  have hroot : (bare proc s).root = point hnil := Subtype.ext rfl
  rw [hroot, h hnil e, List.count_nil] at hm
  exact Nat.not_lt_zero _ hm

/-- Every possible occurrence is marked at some reachable point. -/
theorem Tracks.visible {M : Point proc s → Occ proc s → Prop} (h : Tracks M) :
    ∀ e, ∃ x, M x e := by
  intro e
  rcases e.property with ⟨w, t, hw, hcnt, t', hstep⟩
  have hw' : Trace proc s (w ++ [e.val.1]) t' :=
    traceAppendIff.mpr ⟨t, hw, traceSingletonIff.mpr hstep⟩
  refine ⟨point hw', (h hw' e).mpr ?_⟩
  rw [count_snoc, if_pos rfl, hcnt]
  exact Nat.lt_succ_self _

/-- Every unlabeled step of `bare proc s` adds exactly one fresh occurrence under `M`. -/
theorem Tracks.grow {M : Point proc s → Occ proc s → Prop} (h : Tracks M) :
    ∀ {x y}, (bare proc s).step x y → Adds (M x) (M y) := by
  intro x y hxy
  rcases hxy with ⟨a, hstep⟩
  obtain ⟨w, hw⟩ := point_trace x
  have hw' : Trace proc s (w ++ [a]) y.val :=
    traceAppendIff.mpr ⟨x.val, hw, traceSingletonIff.mpr hstep⟩
  have hx : point hw = x := Subtype.ext rfl
  have hy : point hw' = y := Subtype.ext rfl
  let e : Occ proc s := ⟨(a, w.count a), ⟨w, x.val, hw, rfl, y.val, hstep⟩⟩
  refine ⟨e, ?_, fun f => ?_⟩
  · rw [← hx, h hw e]
    exact Nat.lt_irrefl _
  · rcases f with ⟨⟨b, k⟩, hf⟩
    rw [← hx, ← hy, h hw, h hw']
    dsimp only
    rw [count_snoc]
    by_cases hab : a = b
    · subst b
      rw [if_pos rfl]
      constructor
      · intro hlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
        · exact Or.inl hlt'
        · exact Or.inr (Subtype.ext (Prod.ext rfl heq))
      · rintro (hlt | heq)
        · exact Nat.lt_succ_of_lt hlt
        · have hk : k = w.count a := congrArg (fun z : Occ proc s => z.val.2) heq
          rw [hk]
          exact Nat.lt_succ_self _
    · rw [if_neg hab, Nat.add_zero]
      constructor
      · exact Or.inl
      · rintro (hlt | heq)
        · exact hlt
        · exact False.elim (hab (congrArg (fun z : Occ proc s => z.val.1) heq).symm)

/-- One-step availability of `e` under `M` at `point hw` coincides with `e` being the next
enabled occurrence at the actual trace endpoint `t`. -/
theorem Tracks.next_iff {M : Point proc s → Occ proc s → Prop} (h : Tracks M)
    (hw : Trace proc s w t) (e : Occ proc s) :
    (bare proc s).Next M (point hw) e ↔
      (w.count e.val.1 = e.val.2 ∧ Enabled proc t e.val.1) := by
  constructor
  · rintro ⟨y, ⟨a, hstep⟩, hn, hy⟩
    have hw' : Trace proc s (w ++ [a]) y.val :=
      traceAppendIff.mpr ⟨t, hw, traceSingletonIff.mpr hstep⟩
    have hyEq : point hw' = y := Subtype.ext rfl
    have hnlt : ¬ e.val.2 < w.count e.val.1 := fun hlt => hn ((h hw e).mpr hlt)
    have hlt : e.val.2 < (w ++ [a]).count e.val.1 := (h hw' e).mp (hyEq.symm ▸ hy)
    rw [count_snoc] at hlt
    by_cases ha : a = e.val.1
    · rw [if_pos ha] at hlt
      refine ⟨Nat.le_antisymm (Nat.le_of_not_lt hnlt) (Nat.le_of_lt_succ hlt), y.val, ?_⟩
      rw [← ha]
      exact hstep
    · rw [if_neg ha, Nat.add_zero] at hlt
      exact False.elim (hnlt hlt)
  · rintro ⟨hcnt, t', hstep⟩
    have hw' : Trace proc s (w ++ [e.val.1]) t' :=
      traceAppendIff.mpr ⟨t, hw, traceSingletonIff.mpr hstep⟩
    refine ⟨point hw', ⟨e.val.1, hstep⟩, ?_, ?_⟩
    · rw [h hw e, hcnt]
      exact Nat.lt_irrefl _
    · rw [h hw' e, count_snoc, if_pos rfl, hcnt]
      exact Nat.lt_succ_self _

end Counting

end Intrinsic.Occurrences
