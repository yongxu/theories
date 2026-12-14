import TreeCopies

/-!
# UsePaths: Port-Address Runs, Local Freedom from Sharing, and Single-Path Open Diagrams

This module isolates the pure port-address formation law `addressLaw P : Law P (Addr P)`,
which requires every prerequisite port `i` of a node carrying address `q` to carry the
extended address `⟨a, i⟩ :: q`, without bundling any tree or well-foundedness assumption:

- Every formation tree builds every root address under `addressLaw P`
  (`builds_addressLaw`).
- On a diagram `D`, local freedom from sharing at `n` (`Diagram.FreeAt D n`) asks for a
  downward-closed neighborhood containing `n` that admits a local `addressLaw P` run;
  this pulls back along any wiring morphism (`Diagram.freeAt_pullback`) without assuming
  well-foundedness.
- On a rooted diagram `D` (again without well-foundedness), `D.NoSharing` is equivalent
  to global feasibility `D.Feasible (addressLaw P)` (`Diagram.noSharing_iff_address`) and
  to `D.FreeAt D.root` (`Diagram.freeAt_root_iff`).
- For an open diagram `E : Diagram (OpenPorts P) N`, `Diagram.OnePath E` asserts that
  some pinned address law `pin (addressLaw P) q` is feasible on `E`. This constrains port
  addresses only: it does **not** imply a single worldline or the absence of side
  branches. On a rooted open diagram (`E.Rooted`), `E.OnePath` is equivalent to
  `E.NoSharing` together with uniqueness of open-input (`none`) nodes
  (`Diagram.onePath_iff`) — so every open input lies on one named complete path from
  `E.root` (and when `E` has no `none` nodes, the condition degenerates to `E.NoSharing`).
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

section

variable {S M N : Type u} {P : S → Type u}

/-- Pure port-address formation law: each input port `i` of constructor `a` receives the
parent's address `q` extended at the head by `⟨a, i⟩`. -/
def addressLaw (P : S → Type u) : Law P (Addr P) :=
  fun a g q => ∀ i, g i = ⟨a, i⟩ :: q

/-- Under `addressLaw P`, any formation tree `t` can realize any prescribed root address `q`. -/
theorem builds_addressLaw (t : Tree P) (q : Addr P) : Builds (addressLaw P) t q := by
  induction t generalizing q with
  | node a f ih =>
    rw [builds_node]
    exact ⟨fun i => ⟨a, i⟩ :: q, fun _ => rfl, fun i => ih i (⟨a, i⟩ :: q)⟩

namespace Diagram

/-- Local freedom from sharing at node `n`: some downward-closed subset `A` containing `n`
admits a local `addressLaw P`-run. -/
def FreeAt (D : Diagram P N) (n : N) : Prop :=
  ∃ A : N → Prop, D.Closed A ∧ A n ∧ ∃ g : N → Addr P, D.RunsOn (addressLaw P) A g

/-- Local freedom from sharing pulls back along any wiring morphism `D.Runs C.incidence f`
(without requiring well-foundedness of `D.Earlier`). -/
theorem freeAt_pullback (D : Diagram P N) {C : Diagram P M} {f : N → M}
    (hf : D.Runs C.incidence f) {n : N} (h : C.FreeAt (f n)) : D.FreeAt n := by
  rcases h with ⟨A, hcl, hAn, g, hg⟩
  refine ⟨fun x => A (f x), ?_, hAn, fun x => g (f x), ?_⟩
  · intro x hx i
    rcases D.map_earlier hf ⟨i, rfl⟩ with ⟨j, hj⟩
    rw [← hj]
    exact hcl (f x) hx j
  · intro x hx
    have hfx :
        (⟨D.op x, fun i => f (D.src x i)⟩ : Σ b : S, P b → M) = ⟨C.op (f x), C.src (f x)⟩ :=
      hf x
    exact (congrArg
      (fun z : Σ b : S, P b → M => addressLaw P z.1 (fun i => g (z.2 i)) (g (f x))) hfx).mpr
      (hg (f x) hx)

private theorem runs_addressLaw_at (D : Diagram P N) {g : N → Addr P}
    (hg : D.Runs (addressLaw P) g) {n : N} {p : Addr P} (h : D.At n p) :
    g n = p ++ g D.root := by
  induction h with
  | root => rfl
  | @down m q _ i ih =>
    have hstep : g (D.src m i) = ⟨D.op m, i⟩ :: g m := hg m i
    rw [hstep, ih]
    rfl

private theorem closed_at (D : Diagram P N) {A : N → Prop} (hcl : D.Closed A)
    (hroot : A D.root) {n : N} {p : Addr P} (h : D.At n p) : A n := by
  induction h with
  | root => exact hroot
  | @down m _ _ i ih => exact hcl m ih i

/-- On a rooted diagram (without requiring well-foundedness), `NoSharing` is equivalent to
feasibility of `addressLaw P`. -/
theorem noSharing_iff_address (D : Diagram P N) (hr : D.Rooted) :
    D.NoSharing ↔ D.Feasible (addressLaw P) := by
  constructor
  · intro hns
    let g : N → Addr P := fun n => Classical.choose (hr n)
    have hg : ∀ n, D.At n (g n) := fun n => Classical.choose_spec (hr n)
    exact ⟨g, fun n i => hns (hg (D.src n i)) ((hg n).down i)⟩
  · rintro ⟨g, hg⟩ n p q hp hq
    have h1 : g n = p ++ g D.root := D.runs_addressLaw_at hg hp
    have h2 : g n = q ++ g D.root := D.runs_addressLaw_at hg hq
    exact List.append_cancel_right (h1.symm.trans h2)

/-- On a rooted diagram, local freedom at `D.root` is equivalent to global `NoSharing`,
because any downward-closed set containing `D.root` covers every node. -/
theorem freeAt_root_iff (D : Diagram P N) (hr : D.Rooted) :
    D.FreeAt D.root ↔ D.NoSharing := by
  constructor
  · rintro ⟨A, hcl, hroot, g, hg⟩
    refine (D.noSharing_iff_address hr).mpr ⟨g, fun n => ?_⟩
    rcases hr n with ⟨p, hp⟩
    exact hg n (D.closed_at hcl hroot hp)
  · intro hns
    rcases (D.noSharing_iff_address hr).mp hns with ⟨g, hg⟩
    exact ⟨fun _ => True, fun _ _ _ => trivial, trivial, g, fun n _ => hg n⟩

private def openStepProj (P : S → Type u) : Sigma (OpenPorts P) → Sigma P
  | ⟨o, i⟩ =>
    match o, i with
    | none, i => PEmpty.elim i
    | some a, i => ⟨a, i⟩

private def openStepLift (P : S → Type u) (s : Sigma P) : Sigma (OpenPorts P) :=
  ⟨some s.1, s.2⟩

private theorem addressLaw_open_of_pin {q : Addr P}
    {o : Option S} {f : OpenPorts P o → Addr P} {x : Addr P}
    (h : pin (addressLaw P) q o f x) :
    addressLaw (OpenPorts P) o (fun i => (f i).map (openStepLift P)) (x.map (openStepLift P)) := by
  cases o with
  | none =>
    intro i
    exact PEmpty.elim i
  | some a =>
    intro i
    have hi : f i = ⟨a, i⟩ :: x := h i
    dsimp only
    rw [hi]
    rfl

private theorem pin_addressLaw_of_open {q : Addr P}
    {o : Option S} {f : OpenPorts P o → Addr (OpenPorts P)} {x : Addr (OpenPorts P)}
    (h : addressLaw (OpenPorts P) o f x)
    (hnone : o = none → x.map (openStepProj P) = q) :
    pin (addressLaw P) q o (fun i => (f i).map (openStepProj P)) (x.map (openStepProj P)) := by
  cases o with
  | none =>
    exact hnone rfl
  | some a =>
    intro i
    have hi : f i = ⟨some a, i⟩ :: x := h i
    dsimp only
    rw [hi]
    rfl

/-- An open diagram `E` satisfies `OnePath` when some pinned port-address law
`pin (addressLaw P) q` is feasible on `E`.

`OnePath` constrains port addresses only: it does **not** imply a single worldline or the
absence of side branches. When `E` has no open-input (`none`) nodes, the pinning condition
is vacuous and `OnePath` degenerates to address feasibility; only when `E` is `Rooted` does
`OnePath` read as whole-diagram `NoSharing` with all open inputs lying on a single named
complete path from `E.root` (`onePath_iff`). -/
def OnePath (E : Diagram (OpenPorts P) N) : Prop :=
  ∃ q : Addr P, E.Feasible (pin (addressLaw P) q)

/-- On a rooted open diagram `E` (`E.Rooted`), `E.OnePath` holds if and only if `E` has no
sharing anywhere and has at most one open-input (`none`) node (hence every open input sits
at one unique named complete path from `E.root`, and no open-input node can be reached by
two distinct paths). When `E` has no `none` nodes, the second conjunct holds vacuously and
`E.OnePath` degenerates to `E.NoSharing`. -/
theorem onePath_iff (E : Diagram (OpenPorts P) N) (hr : E.Rooted) :
    E.OnePath ↔ E.NoSharing ∧ ∀ (m n : N), E.op m = none → E.op n = none → m = n := by
  constructor
  · rintro ⟨q, g, hg⟩
    let g' : N → Addr (OpenPorts P) := fun n => (g n).map (openStepLift P)
    have hg' : E.Runs (addressLaw (OpenPorts P)) g' :=
      fun n => addressLaw_open_of_pin (hg n)
    refine ⟨(E.noSharing_iff_address hr).mpr ⟨g', hg'⟩, fun m n hm hn => ?_⟩
    have hgm : g m = q := ((E.runs_pin_iff (addressLaw P) q g).mp hg).1 m hm
    have hgn : g n = q := ((E.runs_pin_iff (addressLaw P) q g).mp hg).1 n hn
    rcases hr m with ⟨pm, hpm⟩
    rcases hr n with ⟨pn, hpn⟩
    have h1 : g' m = pm ++ g' E.root := E.runs_addressLaw_at hg' hpm
    have h2 : g' n = pn ++ g' E.root := E.runs_addressLaw_at hg' hpn
    have hmn : g' m = g' n := congrArg (List.map (openStepLift P)) (hgm.trans hgn.symm)
    have hp : pm = pn := List.append_cancel_right (h1.symm.trans (hmn.trans h2))
    rw [hp] at hpm
    exact E.at_unique_node hpm hpn
  · rintro ⟨hns, huniq⟩
    rcases (E.noSharing_iff_address hr).mp hns with ⟨f, hf⟩
    by_cases hex : ∃ n : N, E.op n = none
    · rcases hex with ⟨n₀, hn₀⟩
      refine ⟨(f n₀).map (openStepProj P), fun n => (f n).map (openStepProj P), fun n => ?_⟩
      exact pin_addressLaw_of_open (hf n) fun hn =>
        congrArg (fun k => (f k).map (openStepProj P)) (huniq n n₀ hn hn₀)
    · refine ⟨[], fun n => (f n).map (openStepProj P), fun n => ?_⟩
      exact pin_addressLaw_of_open (hf n) fun hn => False.elim (hex ⟨n, hn⟩)

end Diagram

end

end Intrinsic.Formation
