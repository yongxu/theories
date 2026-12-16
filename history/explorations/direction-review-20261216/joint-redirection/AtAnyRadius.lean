import PriorLayers

/-! Exact pre-event condition for every deterministic rule, when the name was initially absent from the entire available view. The extra step may also be absent, and marks are not included as an independent reporting channel. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {f : Call H} {n : ℕ} {allow : Call H → Bool}

/-- Radius n+1. The observer gets all layers, not only the outermost. -/
abbrev Reports (H : Type*) (n : ℕ) := Fin (n+1) → Scene H

def readings (s : Scene H) (e : Call H) (n : ℕ) : Reports H n :=
  fun i => view s (layer s e i.val)

def withdrawnBy (allow : Call H → Bool) (rule : Reports H n → Bool) (s : Scene H) (e : Call H) (x : H) :=
  (rule (readings s e n) = true ↔ x ∉ s.here) ∧
  ∀ f, allow f = true → enabled s.here f.1 f.2 → Ready (act s f) e →
    (rule (readings (act s f) e n) = true ↔ x ∉ (act s f).here)

/-- Each possible cause must have been in range at an end and its
ordered withdrawal record must not already have been there. -/
def testBefore (allow : Call H → Bool) (s : Scene H) (e : Call H) (n : ℕ) (x : H) :=
  ∀ f ∈ causes s x, allow f = true → listed s e n f

def inspectLast (allow : Call H → Bool) (x : H) (r : Reports H n) : Bool :=
  decide (∃ f ∈ (r (Fin.last n)).cuts, allow f = true ∧ child f = x ∧ child f ≠ f.2*f.1)

theorem causeFacts (h : f ∈ causes s x) :
    enabled s.here f.1 f.2 ∧ child f = x :=
  ⟨possibleExactly.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem noOldCause (a : Sound s) (k : testBefore allow s e n x)
    (yes : allow f = true) (g : f ∈ s.cuts) (r : child f = x) (p : child f ≠ f.2*f.1) : False := by
  have h := a.2.1 _ g
  have ok : enabled s.here f.1 f.2 := ⟨h.1,h.2,p⟩
  exact (k _ (mem_filter.mpr ⟨possibleExactly.mpr ok,r⟩) yes).2 g

theorem correctLast (a : Sound s) (ready : Ready s e) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+1)) (k : testBefore allow s e n x) :
    withdrawnBy allow (inspectLast (n := n) allow x) s e x := by
  unfold withdrawnBy inspectLast
  simp only [readings,Fin.val_last,decide_eq_true_eq]
  constructor
  · exact ⟨fun ⟨_,z,yes,r,p⟩ => (noOldCause a k yes (mem_filter.mp z).1 r p).elim,fun m => (m live).elim⟩
  intro f valid h _
  rw [goneJustNow live h]
  constructor
  · rintro ⟨j,z,yes,r,p⟩
    have c := (mem_filter.mp z).1
    rw [act,if_pos h] at c
    split at c
    · have eq := (mem_insert.mp (mem_filter.mp c).1).resolve_right
        (fun g => noOldCause a k yes g r p)
      exact eq ▸ r
    exact (noOldCause a k yes (erase_subset _ _ c) r p).elim
  intro eq
  have hit := (k f (mem_filter.mpr ⟨possibleExactly.mpr h,eq⟩) valid).1
  subst x
  rw [act,if_pos h,if_pos live]
  exact ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_insert_self _ _,contactSurvives h⟩,
    onList (beforeVisible live ready far h) hit⟩,valid,rfl,h.2.2⟩

theorem stillThere (ready : Ready s e) (live : child f ∈ s.here)
    (far : child f ∉ layer s e (n+1)) (h : enabled s.here f.1 f.2) :
    Ready (act s f) e := by
  have o : child f ∉ pair e := fun c => far (layerMono ready (Nat.zero_le _) c)
  have no : ¬ touches (child f) e :=
    fun p => o (by simp only [pair,mem_insert,mem_singleton];exact p.imp Eq.symm Eq.symm)
  rw [act,if_pos h,if_pos live]
  exact ⟨mem_filter.mpr ⟨mem_union_left _ ready.1,no⟩,
    mem_erase.mpr ⟨fun p => no (.inl p),ready.2.1⟩,
    mem_erase.mpr ⟨fun p => no (.inr p),ready.2.2.1⟩,ready.2.2.2⟩

theorem missingAlternative (ready : Ready s e) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+1)) (c : f ∈ causes s x) (miss : ¬listed s e n f) :
    let t := act s f
    Ready t e ∧ x ∉ t.here ∧ readings t e n = readings s e n := by
  obtain ⟨h,rfl⟩ := causeFacts c
  refine ⟨stillThere ready live far h,(goneJustNow live h).mpr rfl,?_⟩
  dsimp only
  rw [act,if_pos h,if_pos live]
  funext i
  exact (missesChange live ready far h miss (Nat.le_of_lt_succ i.isLt)).2

theorem anyRule (a : Sound s) (ready : Ready s e) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+1)) :
    (∃ rule : Reports H n → Bool, withdrawnBy allow rule s e x) ↔ testBefore allow s e n x := by
  constructor
  · rintro ⟨rule,ok⟩ f c yes
    by_contra miss
    obtain ⟨r,loss,same⟩ := missingAlternative ready live far c miss
    have signal := (ok.2 f yes (causeFacts c).1 r).mpr loss
    rw [same] at signal
    exact ok.1.mp signal live
  exact fun k => ⟨_,correctLast a ready live far k⟩


theorem asGoodAsAny (a : Sound s) (ready : Ready s e) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+1)) :
    (∃ rule : Reports H n → Bool, withdrawnBy allow rule s e x) ↔
      withdrawnBy allow (inspectLast (n := n) allow x) s e x :=
  ⟨fun b => correctLast a ready live far ((anyRule a ready live far).mp b),fun b => ⟨_,b⟩⟩

/-- No information about the previous cut set need be supplied to
the readout. The condition on the input state is necessary. -/
theorem unrestricted (a : Sound s) :
    testBefore (fun _ => true) s e n x ↔
      (∀ f ∈ causes s x, incidentTo (layer s e n) f) ∧
      (∀ f ∈ s.cuts, child f ≠ f.2*f.1 → child f ≠ x) := by
  constructor
  · exact fun k => ⟨fun f h => (k f h rfl).1,fun _ g p r => noOldCause a k rfl g r p⟩
  exact fun k f h _ => ⟨k.1 f h,fun b => k.2 f b (causeFacts h).1.2.2 (causeFacts h).2⟩

end Composite.Ties.Returns
