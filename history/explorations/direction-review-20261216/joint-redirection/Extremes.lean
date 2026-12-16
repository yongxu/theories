import Survival

/-!
Sharp finite tests for an arbitrary pattern of simultaneous losses.
The maximal surviving configurations and the minimal conflicts play
different roles. No uniqueness of an extreme configuration is assumed.
-/
set_option autoImplicit false
namespace JointDecision.Family

universe u v
variable {E : Type u} {I : Type v}

def minimal (P : (E → Prop) → Prop) (r : E → Prop) :=
  P r ∧ ∀ q, P q → (∀ e, q e → r e) → ∀ e, r e → q e

private theorem shrink (P : (E → Prop) → Prop) (xs : List E)
    {r : E → Prop} (yes : P r) (inc : ∀ e, r e → e ∈ xs) :
    ∃ m, minimal P m ∧ ∀ e, m e → r e := by
  classical
  by_cases smaller : ∃ q, P q ∧ (∀ e, q e → r e) ∧ ∃ a, r a ∧ ¬ q a
  · obtain ⟨q, ok, sub, a, here, miss⟩ := smaller
    let ys := xs.filter fun i => decide (i ≠ a)
    have lt : ys.length < xs.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨a,inc a here,by simp⟩
    obtain ⟨m, best, below⟩ := shrink P ys ok fun e h =>
      List.mem_filter.mpr ⟨inc _ (sub _ h),decide_eq_true (fun eq => miss (eq ▸ h))⟩
    exact ⟨m,best,fun e h => sub e (below e h)⟩
  · exact ⟨r, ⟨yes,fun q ok sub e h => Classical.byContradiction fun no =>
      smaller ⟨q,ok,sub,e,h,no⟩⟩, fun _ => id⟩
termination_by xs.length
decreasing_by exact lt

variable (F : Family E)

def conflict := minimal (fun q => ¬ F.ok q)

/-- Minimal set of requests to leave out. Its complement is maximal safe. -/
def omissions := minimal (fun p => F.ok (fun e => ¬ p e))

theorem byConflict (V : I → E → Prop) :
    implementsOne (read V) F.changed ↔
      ∀ m, F.conflict m → ∃ i, ∀ e, m e → V i e := by
  rw [alarmIff]
  constructor
  · intro choose m h
    obtain ⟨i,no⟩ := choose m h.1
    exact ⟨i, fun e on => (h.2 _ no (fun _ p => p.2) e on).1⟩
  · intro cover r bad
    obtain ⟨m,least,below⟩ := shrink (fun q => ¬ F.ok q) F.items bad (fun e _ => F.listed e)
    obtain ⟨i,sees⟩ := cover m least
    exact ⟨i,fun ok => least.1 (F.down (fun e on => ⟨sees e on,below e on⟩) ok)⟩

theorem byOmission (V : I → E → Prop) :
    implementsAll (read V) F.changed ↔
      ∀ m, F.omissions m → ∃ i, ∀ e, m e → V i e := by
  rw [safeIff]
  constructor
  · intro choose m h
    obtain ⟨i,ok⟩ := choose _ h.1
    have test : F.ok (fun e => ¬ (m e ∧ V i e)) := by
      apply F.down _ ok
      intro e miss
      by_cases a : m e
      · exact .inr (fun yes => miss ⟨a,yes⟩)
      · exact .inl a
    exact ⟨i, fun e on => (h.2 _ test (fun _ p => p.1) e on).2⟩
  · intro cover r ok
    have clear : F.ok (fun e => ¬ ¬ r e) :=
      F.down (fun _ n => Classical.byContradiction n) ok
    obtain ⟨m, least, below⟩ := shrink (fun p => F.ok (fun e => ¬ p e))
      F.items (r := fun e => ¬ r e) clear (fun e _ => F.listed e)
    obtain ⟨i,sees⟩ := cover m least
    refine ⟨i,F.down ?_ least.1⟩
    exact fun e h on => h.elim (below e on) (fun blind => blind (sees e on))

end JointDecision.Family
