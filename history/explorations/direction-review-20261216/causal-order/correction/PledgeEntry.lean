import PledgeCriterion
import Linearization
import CausalHeight
import FiniteReceipts

set_option autoImplicit false

/-!
# PledgeEntry: Principal-Ideal Size, Causal Height, and the Pledge Gap

Characterizes `Short H n i` and `BoundedEntry H` in terms of principal-ideal sizes
`{j | j = i ∨ H.net.prec j i}`, proves that dropping menu restrictions still leaves a
counting-vs-delivery gap precisely when principal ideals are not uniformly bounded
(`entry_iff_no_gap`), and shows that unbounded causal height is a sufficient condition
for the gap (`height_gap`) via `short_height`.
-/

namespace Intrinsic.Repair.Receipt.Pledge

open Intrinsic.System

universe u

variable {S I : Type u} {D : System S} {H : Presentation D I} {n : Nat} {i : I}

/-- Event `i` is visible within `n` steps iff any root-to-`H.origin i` path has length at most `n`. -/
theorem short_iff_origin (p : D.Path D.root (H.origin i)) :
    Short H n i ↔ p.length ≤ n := by
  constructor
  · rintro ⟨x, q, hq, hseen⟩
    rcases ((H.seen_iff_reach_origin x i).mp hseen).hasPath with ⟨r⟩
    have hlen : p.length + r.length = q.length :=
      (Path.length_append p r).symm.trans (H.laws.paths_length_eq (p.append r) q)
    exact Nat.le_trans (Nat.le_add_right p.length r.length) (by rw [hlen]; exact hq)
  · intro hp
    exact ⟨H.origin i, p, hp, H.seen_origin_self i⟩

private theorem reads_length {x t : S} {p : D.Path x t} {l : List I}
    (hr : H.Reads p l) : p.length = l.length := by
  induction p generalizing l with
  | nil _ =>
    cases l with
    | nil => rfl
    | cons _ _ => exact False.elim hr
  | cons _ _ ih =>
    cases l with
    | nil => exact False.elim hr
    | cons _ _ => exact congrArg (· + 1) (ih hr.2.2)

/-- Event `i` is visible within `n` steps iff its principal ideal `{j | j = i ∨ j ≺ i}` is
covered by a list of length at most `n`. -/
theorem short_iff_cone :
    Short H n i ↔ ∃ xs : List I, xs.length ≤ n ∧ ∀ j, j = i ∨ H.net.prec j i → j ∈ xs := by
  rcases (H.laws.rooted (H.origin i)).hasPath with ⟨p⟩
  rcases H.exists_reads p with ⟨l, hl⟩
  rcases (H.linearization_iff l).mp ⟨p, hl⟩ with ⟨_, hnod, hmem, _⟩
  have hcone : ∀ j, j ∈ l ↔ j = i ∨ H.net.prec j i := fun j =>
    (hmem j).trans ⟨fun h => (H.seen_origin_iff i j).mp h.1,
      fun h => ⟨(H.seen_origin_iff i j).mpr h, H.empty j⟩⟩
  rw [short_iff_origin p, reads_length hl]
  constructor
  · intro hle
    exact ⟨l, hle, fun j hj => (hcone j).mpr hj⟩
  · rintro ⟨xs, hxs, hcov⟩
    exact Nat.le_trans
      (nodup_length_le l hnod xs fun j hj => hcov j ((hcone j).mp hj)) hxs

private theorem height_lt_along :
    ∀ {x t : S} (p : D.Path x t) {k : Nat},
      (∀ e, H.seen x e → height H e < k) →
      ∀ e, H.seen t e → height H e < k + p.length
  | _, _, .nil _, _, hk, e, he => hk e he
  | x, _, .cons (z := z) hstep tail, k, hk, e, he => by
    rcases (H.step_iff x z).mp hstep with ⟨d, _, hz⟩
    have hz_bound : ∀ f, H.seen z f → height H f < k + 1 := by
      intro f hf
      rcases (hz f).mp hf with hxf | hfd
      · exact Nat.lt_trans (hk f hxf) (Nat.lt_succ_self k)
      · subst f
        rcases height_cases H d with h0 | ⟨c, hcd, hc⟩
        · rw [h0]
          exact Nat.succ_pos k
        · have hxc : H.seen x c := by
            rcases (hz c).mp (H.down z hcd ((hz d).mpr (Or.inr rfl))) with hxc | hcdEq
            · exact hxc
            · subst c
              exact False.elim (H.net.precIrrefl d hcd)
          rw [← hc]
          exact Nat.succ_lt_succ (hk c hxc)
    have hres : height H e < (k + 1) + tail.length :=
      height_lt_along tail hz_bound e he
    rw [Nat.succ_add] at hres
    exact hres

/-- Every event visible within `n` steps has causal height strictly below `n`. -/
theorem short_height (h : Short H n i) : height H i < n := by
  rcases h with ⟨_, p, hp, hseen⟩
  have hlt : height H i < 0 + p.length :=
    height_lt_along p (k := 0) (fun e he => False.elim (H.empty e he)) i hseen
  rw [Nat.zero_add] at hlt
  exact Nat.lt_of_lt_of_le hlt hp

/-- `H` has bounded entry iff principal-ideal sizes in `H` are uniformly bounded. -/
theorem entry_iff_cones (H : Presentation D I) :
    BoundedEntry H ↔ ∃ n, ∀ i, ∃ xs : List I, xs.length ≤ n ∧
      ∀ j, j = i ∨ H.net.prec j i → j ∈ xs := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun i => short_iff_cone.mp (hn i)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, fun i => short_iff_cone.mpr (hn i)⟩

/-- Without menu restrictions, every servable pledge admits finite-state live service iff `H` has
bounded entry (uniformly bounded principal ideals). -/
theorem entry_iff_no_gap (H : Presentation D I) :
    (∀ (A : Type) (C : A → I → Prop), Possible H C → Small H C) ↔ BoundedEntry H := by
  rw [← every_pledge_iff H]
  constructor
  · intro h A C hpos
    exact kept_iff_small.mpr (h A C hpos)
  · intro h A C hpos
    exact kept_iff_small.mp (h A C hpos)

/-- Unbounded causal height is sufficient to produce an unrestricted pledge relation that is
`Possible` yet neither `Small` nor `Kept`. -/
theorem height_gap (H : Presentation D I) (large : ∀ n, ∃ i, n ≤ height H i) :
    let C : Nat → I → Prop := fun m i => height H i ≤ m
    Possible H C ∧ ¬Small H C ∧ ¬Kept H C := by
  intro C
  have hns : ¬Small H C := by
    intro hs
    rcases small_iff.mp hs with ⟨m, hm⟩
    rcases large (m + 1) with ⟨i, hi⟩
    exact Nat.lt_irrefl m (Nat.le_trans hi (hm i))
  exact ⟨possible_iff.mpr (fun n => ⟨n, fun _ hi => Nat.le_of_lt (short_height hi)⟩),
    hns, fun hk => hns (kept_iff_small.mp hk)⟩

end Intrinsic.Repair.Receipt.Pledge
