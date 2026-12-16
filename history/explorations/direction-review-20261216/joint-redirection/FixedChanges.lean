import AlreadyThere
import Mathlib.Data.Finset.Powerset

/-! Under one script, making the same items present in all
histories must relocate their differences. Only products can
change. Even calls that miss are counted in this lower bound. -/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
    {s t T : State G} {L : Script G} {z : G}

def products (L : Script G) := (L.map (fun c => c.1 * c.2)).toFinset

theorem unchangedElsewhere (s : State G) (out : z ∉ products L) :
    z ∈ run s L ↔ z ∈ s := by
  induction L generalizing s with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    have a : z ≠ x*y ∧ z ∉ products L := by simpa [products] using out
    rw [run,ih _ a.2,step]
    split
    · exact other _ a.1
    rfl

theorem needed (before : z ∉ s) (after : z ∈ run s L) : z ∈ products L := by
  by_contra h
  exact before ((unchangedElsewhere _ h).mp after)

theorem changesElsewhere (diff : s ≠ t) (agree : ∀ x, x ∉ T → (x ∈ s ↔ x ∈ t))
    (left : T ⊆ run s L) (right : T ⊆ run t L) :
    ∃ x ∈ products L, x ∉ T ∧ ¬(x ∈ run s L ↔ x ∈ run t L) := by
  by_contra h
  apply neverTogether diff L
  ext x
  by_cases inT : x ∈ T
  · exact iff_of_true (left inT) (right inT)
  by_cases p : x ∈ products L
  · exact Classical.byContradiction fun ne => h ⟨x,p,inT,ne⟩
  rw [unchangedElsewhere s p,unchangedElsewhere t p]
  exact agree x inT

/-- The size of the family is bounded by the number of possible
configurations of *other* products. No constraint on what those
products are or how often the script changes them. -/
theorem capacity (U : Finset (State G)) (T : State G) (L : Script G)
    (agree : ∀ s ∈ U, ∀ t ∈ U, ∀ x, x ∉ T → (x ∈ s ↔ x ∈ t))
    (missing : ∀ z ∈ T, ∃ s ∈ U, z ∉ s)
    (full : ∀ s ∈ U, T ⊆ run s L) :
    let variablePart := products L \ T
    U.card ≤ 2 ^ variablePart.card ∧ variablePart.card + T.card ≤ L.length := by
  intro v
  have sub : T ⊆ products L := by
    intro z hz
    obtain ⟨s,mem,out⟩ := missing z hz
    exact needed out (full s mem hz)
  constructor
  · rw [← card_powerset]
    apply card_le_card_of_injOn (fun s => run s L ∩ v)
    · intro s _
      exact mem_powerset.mpr inter_subset_right
    intro s hs t ht eq
    by_contra ne
    obtain ⟨x,p,out,diff⟩ := changesElsewhere ne (agree s hs t ht) (full s hs) (full t ht)
    have vx : x ∈ v := mem_sdiff.mpr ⟨p,out⟩
    change run s L ∩ v = run t L ∩ v at eq
    have same : x ∈ run s L ∩ v ↔ x ∈ run t L ∩ v := by rw [eq]
    exact diff (by simpa only [mem_inter,vx,and_true] using same)
  · have limit : (products L).card ≤ L.length := by
      unfold products
      exact (List.toFinset_card_le _).trans (by rw [List.length_map])
    exact (card_sdiff_add_card_eq_card sub).le.trans limit


theorem coveredPair (a b : G) (ne : a ≠ b) (first : a ∈ s)
    (missingA : a ∉ t) (missingB : b ∉ s)
    (agree : ∀ x, x ≠ a → x ≠ b → (x ∈ s ↔ x ∈ t))
    (left : {a,b} ⊆ run s L) (right : {a,b} ⊆ run t L) : 3 ≤ L.length := by
  have diff : s ≠ t := fun e => missingA (e ▸ first)
  have prior : ∀ x, x ∉ ({a,b} : Finset G) → (x ∈ s ↔ x ∈ t) := by
    intro x h
    simp at h
    exact agree x h.1 h.2
  have count := capacity {s,t} {a,b} L (by
      simp only [mem_insert,mem_singleton]
      rintro r (rfl|rfl) u (rfl|rfl) x hx
      · rfl
      · exact prior x (by simpa only [mem_insert,mem_singleton] using hx)
      · exact (prior x (by simpa only [mem_insert,mem_singleton] using hx)).symm
      rfl)
    (by
      intro x hx
      rcases mem_insert.mp hx with rfl|m
      · exact ⟨t,by simp,missingA⟩
      rw [mem_singleton.mp m]
      exact ⟨s,by simp,missingB⟩)
    (by
      intro u hu
      rcases mem_insert.mp hu with rfl|m
      · exact left
      rwa [mem_singleton.mp m])
  have c : ({s,t} : Finset (State G)).card = 2 := by simp [diff]
  have k : ({a,b} : Finset G).card = 2 := by simp [ne]
  let n := (products L \ {a,b}).card
  have low : 2 ≤ 2 ^ n := c ▸ count.1
  have upper : n + 2 ≤ L.length := k ▸ count.2
  have pos : n ≠ 0 := fun e => (by rw [e] at low;exact (by decide : ¬(2 ≤ 2^0)) low)
  omega

end JointDecision.Attempts
