import Programs
import Lines
import RouteHeight
import Mathlib.Data.Set.Finite.Lattice

/-! Individual sites, as well as full programs, have finite tests.
A finite integer-time ball need not be a finite radar ball. -/
namespace Relay.TrackPlan
noncomputable section
open Set
variable {G : Type*} [AddCommGroup G] (D : TrackPlan G)

theorem finite_exit (i : Site G) : {j | (survey G).Direct D.controls i j}.Finite := by
  obtain ⟨t,_,p⟩ := D.width i
  exact t.finite_toSet.subset fun _ h => p _ (.inl h)

theorem finite_paths (i : Site G) (n : ℕ) :
    {j | (survey G).Via D.controls n i j}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton i).subset
    rintro j (h : (survey G).Via D.controls 0 i j)
    cases h; rfl
  | succ n ih =>
    apply (ih.union (ih.biUnion fun j _ => D.finite_exit j)).subset
    rintro j (h : (survey G).Via D.controls (n+1) i j)
    cases h with
    | wait p => exact .inl p
    | next p q => exact .inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨p,q⟩⟩)

theorem finite_clock (s : Function.Surjective D.jump) :
    (D.medium s).clock.LocallyFinite := by
  intro n
  apply ((D.finite_paths (ground 0) n).image Prod.fst).subset
  intro x p
  have q := (duration_le ((D.medium s).reach x)).mp p
  exact ⟨ground x,D.direct_iff.mp q,rfl⟩

theorem separate (s : Function.Surjective D.jump) : (D.medium s).clock.Separated := by
  intro x p
  have h := D.direct_iff (i := ground 0) (j := ground x) |>.mp
    ((duration_le ((D.medium s).reach x)).mp p.le)
  have eq {a b : Site G} (u : (survey G).Via D.controls 0 a b) : a = b := by
    cases u
    rfl
  exact (congrArg Prod.fst (eq h)).symm

theorem exact_heights (s : Function.Surjective D.jump) (φ : G →+ ℝ) :
    (D.medium s).Height φ ↔ ∀ x, φ x ≤ (D.medium s).clock.rate x :=
  (D.medium s).dual φ D.trace (writable _) (fun x y _ =>
    (D.direct_iff (i := ground x) (j := ground y)).mpr)

theorem play_reverse (w : List Key) (x : State G) :
    D.play w.reverse (D.play w x) = x := by
  have join (r t : List Key) (y : State G) :
      D.play (r++t) y = D.play r (D.play t y) := by
    induction r with
    | nil => rfl
    | cons d r ih => simp only [List.cons_append,play,Function.comp_apply,ih]
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [List.reverse_cons,join]
    change D.play w.reverse (D.act d (D.act d (D.play w x))) = x
    rw [D.undo,ih]

end
end Relay.TrackPlan
