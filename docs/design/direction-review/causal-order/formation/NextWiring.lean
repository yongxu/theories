import Network

/-!
# NextWiring: One-Step Diagram Extension, Port Redirection, and Determinate Uniqueness

Given a formation diagram `D : Diagram P N` and a new root activity `a : S` wired
to prerequisite nodes `s : P a → N`, `D.extend a s` adjoins a fresh root `none`
over the existing nodes `some m`. `redirect s n p` redirects every port reading
`n` to `p`, and `runs_unique_of_determinate` shows that on a well-founded diagram
any determinate law admits at most one run.
-/

set_option autoImplicit false

namespace Intrinsic.Formation.Diagram

universe u

variable {S V N : Type u} {P : S → Type u}

/-- Adjoin a new root node `none` performing constructor `a` with prerequisite
wiring `s` into an existing diagram `D`. -/
def extend (D : Diagram P N) (a : S) (s : P a → N) : Diagram P (Option N) where
  root := none
  op := fun
    | none => a
    | some m => D.op m
  src := fun
    | none => fun i => some (s i)
    | some m => fun i => some (D.src m i)

/-- Extend a node valuation `x : N → V` to `Option N` by assigning `v` to the
fresh root `none`. -/
def extendVal (x : N → V) (v : V) : Option N → V
  | none => v
  | some n => x n

/-- Extending a well-founded diagram by a fresh root preserves well-foundedness
of `Earlier`. -/
theorem extend_wf (D : Diagram P N) (a : S) (s : P a → N) (hw : WellFounded D.Earlier) :
    WellFounded (D.extend a s).Earlier := by
  have hsome : ∀ n : N, Acc (D.extend a s).Earlier (some n) := by
    intro n
    refine hw.induction (C := fun m => Acc (D.extend a s).Earlier (some m)) n ?_
    intro m ih
    refine Acc.intro (r := (D.extend a s).Earlier) (some m) fun y hy => ?_
    rcases hy with ⟨i, rfl⟩
    exact ih (D.src m i) ⟨i, rfl⟩
  refine WellFounded.intro fun x => ?_
  cases x with
  | some n => exact hsome n
  | none =>
    refine Acc.intro (r := (D.extend a s).Earlier) none fun y hy => ?_
    rcases hy with ⟨i, rfl⟩
    exact hsome (s i)

/-- `extendVal x v` is a run of `D.extend a s` under `R` if and only if `x` is a
run of `D` and `R` permits `v` at `a` from the wired prerequisite values. -/
theorem extend_runs (D : Diagram P N) (a : S) (s : P a → N) {R : Law P V} (x : N → V) (v : V) :
    (D.extend a s).Runs R (extendVal x v) ↔ D.Runs R x ∧ R a (fun i => x (s i)) v := by
  constructor
  · intro h
    exact ⟨fun m => h (some m), h none⟩
  · intro ⟨hx, hv⟩ n
    cases n with
    | none => exact hv
    | some m => exact hx m

/-- Feasibility of `D.extend a s` under `R` holds if and only if some run `x` of
`D` admits a permitted output value at the new root `a`. -/
theorem extend_feasible_iff (D : Diagram P N) (a : S) (s : P a → N) (R : Law P V) :
    (D.extend a s).Feasible R ↔ ∃ x : N → V, D.Runs R x ∧ ∃ v, R a (fun i => x (s i)) v := by
  constructor
  · rintro ⟨w, hw⟩
    have hweq : w = extendVal (fun n => w (some n)) (w none) := by
      funext n
      cases n <;> rfl
    rw [hweq] at hw
    obtain ⟨hx, hv⟩ := (D.extend_runs a s (fun n => w (some n)) (w none)).mp hw
    exact ⟨fun n => w (some n), hx, w none, hv⟩
  · rintro ⟨x, hx, v, hv⟩
    exact ⟨extendVal x v, (D.extend_runs a s x v).mpr ⟨hx, hv⟩⟩

/-- Redirect every port of `s` reading node `n` to node `p`. -/
noncomputable def redirect {I : Type u} (s : I → N) (n p : N) : I → N :=
  open Classical in fun i => if s i = n then p else s i

/-- On a port reading `n`, `redirect s n p` outputs `p`. -/
theorem redirect_eq {I : Type u} (s : I → N) {i : I} {n : N} (p : N) (h : s i = n) :
    redirect s n p i = p :=
  open Classical in
  (if_pos h : (if s i = n then p else s i) = p)

/-- On a port not reading `n`, `redirect s n p` leaves the source unchanged. -/
theorem redirect_ne {I : Type u} (s : I → N) {i : I} {n : N} (p : N) (h : s i ≠ n) :
    redirect s n p i = s i :=
  open Classical in
  (if_neg h : (if s i = n then p else s i) = s i)

/-- On a well-founded diagram, a determinate law admits at most one run. -/
theorem runs_unique_of_determinate (D : Diagram P N) (hw : WellFounded D.Earlier) {R : Law P V}
    (hr : Determinate R) {x y : N → V} (hx : D.Runs R x) (hy : D.Runs R y) : x = y := by
  obtain ⟨t, ht⟩ := D.unfolds_iff.mpr hw
  funext n
  exact builds_unique hr (D.runs_builds ht hx n) (D.runs_builds ht hy n)

end Intrinsic.Formation.Diagram
