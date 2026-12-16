import WheneverTheSecondActs

/-! A version without queue sensing. A waiting attachment outlasts
a birth through one live call if another call also touches the
anchor. The second call need not be marked or even executable.
There is no access to the set of marks in this material update. -/
namespace Composite.Ties
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
  {t : Later H} {b : Marks H} {l : Script H}

def linkedStep (s : Scene H) (e : Call H) := sharing s s.calls e

/-- Presence of another (unspent) call at this anchor. -/
theorem incident_calls (s : Scene H) (e : Call H) (u : H) (h : touches u e) :
    (e ∈ s.calls ∧ restAt s.calls e u) ↔
      (e ∈ (view s {u}).calls ∧ restAt (view s {u}).calls e u) := by
  simp only [restAt,view,mem_erase,mem_filter,mem_singleton]
  simp only [touches] at *
  grind

theorem link_survives (a : enabled s.here e.1 e.2) (k : child e ∉ s.here)
    (h : touches t.1 e) :
    t ∈ (linkedStep s e).later ↔
    t ∈ s.later ∧ e ∈ (view s {t.1}).calls ∧ restAt (view s {t.1}).calls e t.1 := by
  rw [← incident_calls s e t.1 h]
  by_cases g : e ∈ s.calls
  · simp [linkedStep,sharing,a,k,h,g]
  · simp [linkedStep,sharing,a,k,h,g,act,born]

def linkedAfter (s : Scene H) (b : Marks H) : Script H → Scene H × Marks H
  | [] => (s,b)
  | e::l => linkedAfter (linkedStep s e) (respond s b e) l

def LinkedRun (s : Scene H) (b : Marks H) : Script H → Prop
  | [] => True
  | e::l => Lit s b e ∧ LinkedRun (linkedStep s e) (respond s b e) l

/-- Once all calls carry marks and the contacts are internal,
both methods of retention make identical predictions. -/
theorem same_with_all (s : Scene H) (l : Script H) :
    (LinkedRun s s.calls l ↔ SharedRun s s.calls l) ∧
    (LinkedRun s s.calls l →
      linkedAfter s s.calls l = shareAfter s s.calls l ∧
      (linkedAfter s s.calls l).2 = (linkedAfter s s.calls l).1.calls) := by
  induction l generalizing s with
  | nil => exact ⟨Iff.rfl,fun _ => ⟨rfl,rfl⟩⟩
  | cons e l ih =>
    rw [LinkedRun,SharedRun,linkedAfter,shareAfter,linkedStep]
    by_cases h : Ready s e
    · have mark : respond s s.calls e = (sharing s s.calls e).calls := by
        rw [kin_all h,(same_this_time _ _ _).2.2.2]
      simp only [mark,and_iff_right (show Lit s s.calls e from ⟨h,h.1⟩)]
      exact ih _
    · simp [Lit,h]

def Unopposed (s : Scene H) : Script H → Prop
  | [] => True
  | e::l => (e ∉ s.calls ∨ s.calls.erase e = ∅) ∧ Unopposed (act s e) l

theorem unopposed_step (m : e ∉ s.calls ∨ s.calls.erase e = ∅) :
    linkedStep s e = act s e := by
  rcases m with g|g
  · simp [linkedStep,sharing,g]
  unfold linkedStep sharing
  split
  next k => rw [act,if_pos k.2.1,if_neg k.2.2]; simp [born,restAt,g]
  · rfl

theorem same_along (a : Unopposed s l) (b : Marks H) :
    linkedAfter s b l = (sceneAfter s l,kinAfter s b l) := by
  induction l generalizing s b with
  | nil => rfl
  | cons f l ih =>
    rw [linkedAfter,unopposed_step a.1,sceneAfter,kinAfter,ih a.2]

def Solo (s : Scene H) (l : Script H) (r : Scene H) :=
  Unopposed s l ∧ sceneAfter s l = r

theorem Solo.more {r w : Scene H} {u : Script H} (a : Solo s l r) (b : Solo r u w) :
    Solo s (l ++ u) w := by
  refine ⟨?_,by rw [after_append,a.2,b.2]⟩
  induction l generalizing s with
  | nil => rw [show s = r from a.2]; exact b.1
  | cons f l ih => exact ⟨a.1.1,ih ⟨a.1.2,a.2⟩⟩

end Composite.Ties
