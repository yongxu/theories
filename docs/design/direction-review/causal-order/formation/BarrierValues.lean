import Barrier
import EssentialValues
import LastInputs

/-!
# BarrierValues: Pointwise Cone Characterization of `Barrier` and Avoiding Reachability

Connects the greatest-fixed-point barrier `Barrier o a W b c` on `catalogue o` with
pointwise avoidance of `Accepts R a W (fun i => (b i).1)` across prerequisite cones
and reachability under `avoiding R (Accepts R a W (fun i => (b i).1))`:

- `AvoidsOnCone o a W b c` asserts that no certificate `d` in the prerequisite cone
  `Cone (catalogue o) c` has value `d.1` accepted by `a` across `W` in the canonical
  background `fun i => (b i).1`.
- `avoidsOnCone_of_barrier` holds for arbitrary relational laws `R` (without
  `Determinate R`): every `c` in `Barrier o a W b` forces both every background
  certificate `b i` and `c` itself to satisfy `AvoidsOnCone o a W b`, by downward
  closure (`barrier_closed`) evaluated on the canonical run `catalogue_runs o`.
- `barrier_iff_avoidsOnCone` proves the exact pointwise equivalence under `Determinate R`:
  `AvoidsOnCone o a W b` is downward-closed along `(catalogue o).src`, so whenever every
  `b i` lies in it, every local `R`-run on `AvoidsOnCone o a W b` agrees with `Sigma.fst`
  by `runsOn_unique_of_determinate`, making `AvoidsOnCone o a W b` a post-fixed point of
  `BarrierStep o a W b`.
- `avoidsOnCone_reachable` restricts `catalogue o` to the closed cone `Cone (catalogue o) c`
  and unfolds the canonical run `Sigma.fst`, showing that `AvoidsOnCone o a W b c`
  directly witnesses `ReachableValue (avoiding R (Accepts R a W (fun i => (b i).1))) c.1`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S V : Type u} {P : S → Type u}

/-- Every certificate `d` in the prerequisite cone of `c` in `catalogue o` avoids being
accepted by `a` across the redirected ports `W` in the canonical background `fun i => (b i).1`. -/
def AvoidsOnCone {R : Law P V} (o : Certificate R) (a : S) (W : P a → Prop)
    (b : P a → Certificate R) (c : Certificate R) : Prop :=
  ∀ d, Cone (catalogue o) c d → ¬ Accepts R a W (fun i => (b i).1) d.1

private theorem avoidsOnCone_closed {R : Law P V} (o : Certificate R) (a : S) (W : P a → Prop)
    (b : P a → Certificate R) :
    (catalogue o).Closed (AvoidsOnCone o a W b) :=
  fun c hc j d hd =>
    hc d (cone_subset_of_closed (closed_cone (catalogue o) c)
      (closed_cone (catalogue o) c c (mem_cone_self (catalogue o) c) j) d hd)

/-- Membership in `Barrier o a W b` forces `AvoidsOnCone o a W b` at every background
certificate `b i` and at `c` itself, without assuming `Determinate R`. -/
theorem avoidsOnCone_of_barrier {R : Law P V} {o : Certificate R} {a : S} {W : P a → Prop}
    {b : P a → Certificate R} {c : Certificate R} (h : Barrier o a W b c) :
    (∀ i, AvoidsOnCone o a W b (b i)) ∧ AvoidsOnCone o a W b c := by
  have havoids : ∀ e, Barrier o a W b e → AvoidsOnCone o a W b e := by
    intro e he d hd
    have hBd : Barrier o a W b d :=
      cone_subset_of_closed (barrier_closed o a W b) he d hd
    exact ((barrier_iff o a W b d).mp hBd).2.2 Sigma.fst
      (fun x _ => catalogue_runs o x) (catalogue_runs o d)
  exact ⟨fun i => havoids (b i) (((barrier_iff o a W b c).mp h).1 i), havoids c h⟩

/-- Under a determinate law `R`, `Barrier o a W b c` holds at a fixed certificate `c` and
background `b` if and only if every background certificate `b i` and `c` itself satisfy
`AvoidsOnCone o a W b`. -/
theorem barrier_iff_avoidsOnCone {R : Law P V} (hd : Determinate R) (o : Certificate R)
    (a : S) (W : P a → Prop) (b : P a → Certificate R) (c : Certificate R) :
    Barrier o a W b c ↔ (∀ i, AvoidsOnCone o a W b (b i)) ∧ AvoidsOnCone o a W b c := by
  constructor
  · exact avoidsOnCone_of_barrier
  · rintro ⟨hb, hc⟩
    let Y : Certificate R → Prop := AvoidsOnCone o a W b
    refine ⟨Y, ?_, hc⟩
    intro d hdY
    refine ⟨hb, avoidsOnCone_closed o a W b d hdY, fun z hz _ => ?_⟩
    have hzeq : ∀ x, Y x → z x = x.1 :=
      runsOn_unique_of_determinate (catalogue_wf o) hd (avoidsOnCone_closed o a W b)
        (g₂ := Sigma.fst) hz (fun x _ => catalogue_runs o x)
    have hzb : (fun i => z (b i)) = (fun i => (b i).1) :=
      funext fun i => hzeq (b i) (hb i)
    have hzd : z d = d.1 := hzeq d hdY
    rw [hzb, hzd]
    exact hdY d (mem_cone_self (catalogue o) d)

/-- Any certificate `c` satisfying `AvoidsOnCone o a W b c` realizes a value `c.1`
reachable under the restricted sub-law `avoiding R (Accepts R a W (fun i => (b i).1))`. -/
theorem avoidsOnCone_reachable {R : Law P V} {o : Certificate R} {a : S} {W : P a → Prop}
    {b : P a → Certificate R} {c : Certificate R} (h : AvoidsOnCone o a W b c) :
    ReachableValue (avoiding R (Accepts R a W (fun i => (b i).1))) c.1 := by
  have hcl : (catalogue o).Closed (Cone (catalogue o) c) := closed_cone (catalogue o) c
  let r : {d // Cone (catalogue o) c d} := ⟨c, mem_cone_self (catalogue o) c⟩
  let U : Diagram P {d // Cone (catalogue o) c d} := (catalogue o).restrict hcl r
  have hwU : WellFounded U.Earlier := (catalogue o).restrict_wf hcl r (catalogue_wf o)
  let x : {d // Cone (catalogue o) c d} → V := fun d => d.val.1
  have hx : U.Runs (avoiding R (Accepts R a W (fun i => (b i).1))) x :=
    fun d => ⟨catalogue_runs o d.val, h d.val d.property⟩
  rcases U.unfolds_iff.mpr hwU with ⟨t, ht⟩
  exact (reachableValue_iff (avoiding R (Accepts R a W (fun i => (b i).1))) c.1).mpr
    ⟨t r, U.runs_builds ht hx r⟩

end Intrinsic.Formation
