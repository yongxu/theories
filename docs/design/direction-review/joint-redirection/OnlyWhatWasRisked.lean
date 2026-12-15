import AUsableRelation

/-! One may insist that every other extra remain. The endpoint is
exact, apart from at most one permitted loss. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Several
open Composite Finset
universe u v
variable {G : Type u} [Group G] [DecidableEq G] {s t a b P R H : State G}
    {x y z w r : G} {p q : Plan G} {T : State G → Prop}

def outcome (P R s t : State G) (z : G) (p : Plan G) :=
  meets P R t z p ∧ (finish t 2 p = insert z t ∨
    ∃ r ∈ s, r ∉ P ∧ r ∉ R ∧ finish t 2 p = insert z (t.erase r))

theorem constructive (sub : P ⊆ s) (last : R ⊆ s) (init : s ⊆ t)
    (first : P ⊆ finish t 1 p)
    (endpoints : finish t 2 p = insert z t ∨
      ∃ r ∈ s, r ∉ P ∧ r ∉ R ∧ finish t 2 p = insert z (t.erase r)) :
    outcome P R s t z p := by
  have record : z ∈ finish t 2 p ∧ P ⊆ finish t 2 p ∧ R ⊆ finish t 2 p := by
    rcases endpoints with full|⟨r,_,keep,give,eq⟩
    · rw [full]
      exact ⟨mem_insert_self ..,(sub.trans init).trans (subset_insert ..),
        (last.trans init).trans (subset_insert ..)⟩
    rw [eq]
    exact ⟨mem_insert_self ..,fun _ h => mem_insert_of_mem
      (mem_erase.mpr ⟨fun e => keep (e ▸ h),init (sub h)⟩),fun _ h => mem_insert_of_mem
        (mem_erase.mpr ⟨fun e => give (e ▸ h),init (last h)⟩)⟩
  refine ⟨⟨⟨record.1,throughDeadline ?_⟩,record.2.2⟩,endpoints⟩
  intro k h
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl
  · exact sub.trans init
  · exact first
  exact record.2.1

theorem maker (make : canMake s z) :
    ∃ p : Plan G, ∀ t, s ⊆ t → z ∉ t → ∀ n, 1 ≤ n → finish t n p = insert z t := by
  obtain ⟨x,hx,y,hy,live,eq⟩ := make
  refine ⟨.ask x y .stop .stop,fun t ht out n tn => ?_⟩
  have on : enabled t x y := ⟨ht hx,ht hy,live⟩
  have more := inserted on (fun h => out (eq ▸ h))
  rw [eq] at more
  cases n with
  | zero => omega
  | succ n =>
    rw [finish,path,ite_self,run]
    cases n <;> exact more

theorem chooseTest (m : Alternatives s H) (hw : w ∈ H) (hit : r ∈ actsWith s w) :
    ∃ x, ∀ t, s ⊆ t → ((enabled t x w ↔ w ∈ t) ∧
      (w ∈ t → step t x w = t.erase r) ∧ (w ∉ t → step t x w = t)) := by
  rw [← atRisk (Subset.refl _) (m.closes _ hw)] at hit
  obtain ⟨x,h,rfl⟩ := mem_image.mp hit
  obtain ⟨here,act⟩ := mem_filter.mp h
  refine ⟨x,fun t sub => ?_⟩
  have works : enabled t x w ↔ w ∈ t := ⟨fun yes => yes.2.1,fun yes => ⟨sub here,yes,act⟩⟩
  have old := sub (m.closes _ hw x here act).1
  exact ⟨works,fun yes => by rw [step,if_pos (works.mpr yes),Composite.flip,if_pos old],
    fun no => if_neg (fun live => no (works.mp live))⟩

end JointDecision.Attempts.Futures.Handoff.Several
