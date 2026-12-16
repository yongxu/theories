import AnonymousMessages
import RequestWindow

/-!
# OfferedProfiles: Local History Bounds Offered Anonymous-Feed Profiles

- Even when a system has infinitely many events, an infinite alphabet, and no global
  finite bound, the finite local history `H.seen x` at a state `x` bounds the set of
  anonymous-feed profiles `I.view d` of all immediately available events `d`.
- `offered_profiles` proves this via finite subsets of the seen views mapped through
  `collect`.
- `bounded_witness` extracts a uniform `Nat` bound for any monotone `Nat`-indexed
  witness over a `FinitePred`, without requiring `DecidableEq` or inherent finiteness.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

/-- All predicates supported on elements of a finite list `xs`. -/
private def subsets {M : Type u} : List M → List (M → Prop)
  | [] => [fun _ => False]
  | a :: xs =>
    let rest := subsets xs
    rest ++ rest.map (fun s m => m = a ∨ s m)

private theorem mem_subsets {M : Type u} :
    ∀ (xs : List M) (p : M → Prop), (∀ m, p m → m ∈ xs) → p ∈ subsets xs
  | [], p, hp => by
    have hEq : p = fun _ => False := by
      funext m
      exact propext ⟨(fun hm => nomatch hp m hm), False.elim⟩
    rw [hEq]
    exact List.Mem.head []
  | a :: xs, p, hp => by
    by_cases hpa : p a
    · let q : M → Prop := fun m => p m ∧ a ≠ m
      have hq : ∀ m, q m → m ∈ xs := by
        intro m hm
        rcases List.mem_cons.mp (hp m hm.1) with rfl | hmem
        · exact False.elim (hm.2 rfl)
        · exact hmem
      have hqmem : q ∈ subsets xs := mem_subsets xs q hq
      have hEq : (fun m => m = a ∨ q m) = p := by
        funext m
        apply propext
        constructor
        · rintro (rfl | ⟨hpm, _⟩)
          · exact hpa
          · exact hpm
        · intro hpm
          by_cases hma : m = a
          · exact Or.inl hma
          · exact Or.inr ⟨hpm, fun ham => hma ham.symm⟩
      rw [← hEq]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q, hqmem, rfl⟩))
    · have hsub : ∀ m, p m → m ∈ xs := by
        intro m hpm
        rcases List.mem_cons.mp (hp m hpm) with rfl | hmem
        · exact False.elim (hpa hpm)
        · exact hmem
      exact List.mem_append.mpr (Or.inl (mem_subsets xs p hsub))

section

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- At any state `x`, the local history `H.seen x` restricts the anonymous-feed profiles
of all immediately available events to a finite set, even if the system has infinitely
many events and no global finite bound. -/
theorem offered_profiles (I : Feed H) (x : S) :
    FinitePred (fun p : Report.{u} => ∃ d, Available H d x ∧ I.view d = p) := by
  rcases seen_list H x with ⟨ys, hys⟩
  refine ⟨(subsets (ys.map I.view)).map collect, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  rcases hd with ⟨y, hstep, hnxd, hyd⟩
  have hadds : AddsOne H d x y := ⟨hstep, hnxd, hyd⟩
  rw [I.view_signals d]
  refine List.mem_map.mpr
    ⟨inbox I I.view d, mem_subsets (ys.map I.view) (inbox I I.view d) ?_, rfl⟩
  rintro _ ⟨c, hcd, rfl⟩
  exact List.mem_map.mpr ⟨c, (hys c).mpr (hadds.ready.2 c (I.earlier hcd)), rfl⟩

end

/-- A monotone `Nat`-indexed witness over a finite predicate admits a uniform upper bound. -/
theorem bounded_witness {M : Type u} {U : M → Prop} (fin : FinitePred U) (Q : M → Nat → Prop)
    (grow : ∀ m i j, i ≤ j → Q m i → Q m j)
    (each : ∀ m, U m → ∃ i, Q m i) : ∃ n, ∀ m, U m → Q m n := by
  rcases fin with ⟨xs, hxs⟩
  have hlist : ∀ l : List M, ∃ n, ∀ m, m ∈ l → U m → Q m n := by
    intro l
    induction l with
    | nil =>
      exact ⟨0, fun _ hmem _ => nomatch hmem⟩
    | cons a _ ih =>
      rcases ih with ⟨n, hn⟩
      by_cases ha : U a
      · rcases each a ha with ⟨k, hk⟩
        refine ⟨Nat.max k n, fun m hmem hm => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact grow _ k (Nat.max k n) (Nat.le_max_left k n) hk
        · exact grow m n (Nat.max k n) (Nat.le_max_right k n) (hn m htl hm)
      · refine ⟨n, fun m hmem hm => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact False.elim (ha hm)
        · exact hn m htl hm
  rcases hlist xs with ⟨n, hn⟩
  exact ⟨n, fun m hm => hn m (hxs m hm) hm⟩

end Intrinsic.Repair
