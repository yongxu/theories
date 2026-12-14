import OpeningUse
import ValueClosure

/-!
# FiniteOpening: Recovering Finite Reachable Witnesses for Opening-Based Change

Under `FinitePorts P`, any `FixedChange R` witness restricts to a finitely covered
(`Covered`) well-founded diagram admitting a one-step opening `OpensAfter` with the
same fixed-run redirection failure. Under `FinitePorts P` and `FiniteOutputs R`,
`ValueClosure.feasible_iff_finite_restrictions` extracts a finite downward-closed
obstruction in the failed redirected extension, yielding a finitely covered
well-founded `OpensAfter` witness for `RobustChange R` without assuming `V` is
inhabited.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

variable {S : Type u} {P : S → Type u} {V N : Type u}

private theorem subtype_eq {α : Type u} {A : α → Prop} {x y : {m // A m}}
    (h : x.val = y.val) : x = y := by
  rcases x with ⟨x, _⟩
  rcases y with ⟨y, _⟩
  cases h
  rfl

/-- Redirecting a subtype-valued wiring agrees with redirecting the underlying wiring
after projecting back to `N`. -/
theorem redirect_restrict_val {I : Type u} {A : N → Prop}
    (s : I → N) (hs : ∀ i, A (s i)) {n p : N} (hn : A n) (hp : A p) (i : I) :
    (Diagram.redirect (fun j => (⟨s j, hs j⟩ : {m // A m})) ⟨n, hn⟩ ⟨p, hp⟩ i).val =
      Diagram.redirect s n p i := by
  rcases Classical.em (s i = n) with hi | hi
  · have hi' : (⟨s i, hs i⟩ : {m // A m}) = ⟨n, hn⟩ := subtype_eq hi
    exact (congrArg Subtype.val
      (Diagram.redirect_eq (fun j => (⟨s j, hs j⟩ : {m // A m})) ⟨p, hp⟩ hi')).trans
      (Diagram.redirect_eq s p hi).symm
  · have hi' : (⟨s i, hs i⟩ : {m // A m}) ≠ ⟨n, hn⟩ := fun h => hi (congrArg Subtype.val h)
    exact (congrArg Subtype.val
      (Diagram.redirect_ne (fun j => (⟨s j, hs j⟩ : {m // A m})) ⟨p, hp⟩ hi')).trans
      (Diagram.redirect_ne s p hi).symm

/-- Under `FinitePorts P`, any well-founded diagram admits a finitely covered downward-closed
subset containing `n`, `p`, all inputs `s i`, and a finite list of `extra` nodes. -/
theorem closed_cover_for_step (hp : FinitePorts P) (U : Diagram P N)
    (hw : WellFounded U.Earlier) (n p : N) (a : S) (s : P a → N) (extra : List N) :
    ∃ A : N → Prop, U.Closed A ∧ Covered A ∧ A n ∧ A p ∧ (∀ i, A (s i)) ∧
      ∀ m, m ∈ extra → A m := by
  rcases hp a with ⟨ports, hports⟩
  rcases finite_closed_cover_gen hp U hw (n :: p :: (ports.map s ++ extra)) with
    ⟨A, hA, hcov, hmem⟩
  refine ⟨A, hA, hcov, ?_, ?_, ?_, ?_⟩
  · exact hmem n (List.mem_cons.mpr (Or.inl rfl))
  · exact hmem p (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
  · intro i
    exact hmem (s i)
      (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, hports i, rfl⟩)))))))
  · intro m hm
    exact hmem m
      (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
        (List.mem_append.mpr (Or.inr hm))))))

/-- Restricting a well-founded diagram to a finitely covered downward-closed subset containing
`n`, `p`, and all inputs `s i` preserves well-foundedness, finite coverage, and yields a
one-step opening `OpensAfter`. -/
theorem finite_opening_restrict {U : Diagram P N} {R : Law P V} {n p : N}
    {a : S} {s : P a → N} (hw : WellFounded U.Earlier)
    (hmax : ∀ m, ¬ U.Earlier n m) (hpn : p ≠ n) (hsi : ∃ i, s i = n)
    (hfeas : (U.extend a s).Feasible R)
    {A : N → Prop} (hA : U.Closed A) (hcov : Covered A)
    (hn : A n) (hpA : A p) (hs : ∀ i, A (s i)) :
    WellFounded (U.restrict hA ⟨p, hpA⟩).Earlier ∧
    Covered (fun _ : {m // A m} => True) ∧
    OpensAfter (U.restrict hA ⟨p, hpA⟩) R ⟨n, hn⟩ ⟨p, hpA⟩ a (fun i => ⟨s i, hs i⟩) := by
  let U' := U.restrict hA ⟨p, hpA⟩
  let n' : {m // A m} := ⟨n, hn⟩
  let p' : {m // A m} := ⟨p, hpA⟩
  let s' : P a → {m // A m} := fun i => ⟨s i, hs i⟩
  have hw' : WellFounded U'.Earlier := U.restrict_wf hA p' hw
  refine ⟨hw', covered_subtype hcov p', (opensAfter_iff U' R n' p' a s' hw').mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro m hm
    rcases hm with ⟨i, hi⟩
    exact hmax m.val ⟨i, congrArg Subtype.val hi⟩
  · intro hEq
    exact hpn (congrArg Subtype.val hEq)
  · rcases hsi with ⟨i, hi⟩
    exact ⟨i, subtype_eq hi⟩
  · rcases (U.extend_feasible_iff a s R).mp hfeas with ⟨x, hrun, hz⟩
    exact (U'.extend_feasible_iff a s' R).mpr ⟨fun m => x m.val, fun m => hrun m.val, hz⟩

/-- Under `FinitePorts P`, `FixedChange R` is equivalent to having a finitely
covered well-founded diagram witness with a one-step opening `OpensAfter`. -/
theorem fixedChange_iff_finite_opening (R : Law P V) (hp : FinitePorts P) :
    FixedChange R ↔
      ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier ∧ Covered (fun _ : M => True) ∧ OpensAfter U R n p a s ∧
        ∃ x : M → V, U.Runs R x ∧ (∃ z, R a (fun i => x (s i)) z) ∧
          ¬ ∃ z, R a (fun i => x (Diagram.redirect s n p i)) z := by
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, hmax, hpn, hsi, x, hrun, hok, hbad⟩
    rcases closed_cover_for_step hp U hw n p a s [] with
      ⟨A, hA, hcov, hn, hpA, hs, _⟩
    let U' := U.restrict hA ⟨p, hpA⟩
    let n' : {m // A m} := ⟨n, hn⟩
    let p' : {m // A m} := ⟨p, hpA⟩
    let s' : P a → {m // A m} := fun i => ⟨s i, hs i⟩
    let x' : {m // A m} → V := fun m => x m.val
    have hfeas : (U.extend a s).Feasible R :=
      (U.extend_feasible_iff a s R).mpr ⟨x, hrun, hok⟩
    rcases finite_opening_restrict hw hmax hpn hsi hfeas hA hcov hn hpA hs with
      ⟨hw', hcov', hopens'⟩
    refine ⟨{m // A m}, U', n', p', a, s', hw', hcov', hopens', x',
      fun m => hrun m.val, hok, ?_⟩
    intro hbad'
    have hred : (fun i => x' (Diagram.redirect s' n' p' i)) =
        fun i => x (Diagram.redirect s n p i) :=
      funext fun i => congrArg x (redirect_restrict_val s hs hn hpA i)
    rw [hred] at hbad'
    exact hbad hbad'
  · rintro ⟨M, U, n, p, a, s, hw, _, hopens, x, hrun, hok, hbad⟩
    exact (fixedChange_iff_opening R).mpr
      ⟨M, U, n, p, a, s, hw, hopens, x, hrun, hok, hbad⟩

/-- Under `FinitePorts P` and `FiniteOutputs R`, `RobustChange R` is equivalent
to having a finitely covered well-founded diagram witness with a one-step
opening `OpensAfter` whose redirected extension is infeasible. -/
theorem robustChange_iff_finite_opening (R : Law P V) (hp : FinitePorts P) (hr : FiniteOutputs R) :
    RobustChange R ↔
      ∃ (M : Type u) (U : Diagram P M) (n p : M) (a : S) (s : P a → M),
        WellFounded U.Earlier ∧ Covered (fun _ : M => True) ∧ OpensAfter U R n p a s ∧
        ¬ (U.extend a (Diagram.redirect s n p)).Feasible R := by
  constructor
  · rintro ⟨M, U, n, p, a, s, hw, hmax, hpn, hsi, hfeas, hnotfeas⟩
    let D : Diagram P (Option M) := U.extend a (Diagram.redirect s n p)
    have hwD : WellFounded D.Earlier := U.extend_wf a (Diagram.redirect s n p) hw
    have hexC : ∃ (C : Option M → Prop) (hC : D.Closed C), Covered C ∧
        ∃ root : {t // C t}, ¬ (D.restrict hC root).Feasible R := by
      apply Classical.byContradiction
      intro hno
      apply hnotfeas
      refine (feasible_iff_finite_restrictions D R hwD hp hr).mpr ?_
      intro C hC hcovC root
      exact Classical.byContradiction fun hnf => hno ⟨C, hC, hcovC, root, hnf⟩
    rcases hexC with ⟨C, hC, hcovC, c₀, hCnotfeas⟩
    rcases hcovC with ⟨lC, hlC⟩
    let pick : Option M → M := fun
      | some m => m
      | none => n
    let extra : List M := lC.map pick
    rcases closed_cover_for_step hp U hw n p a s extra with
      ⟨A, hA, hcovA, hn, hpA, hs, hextra⟩
    have hCA : ∀ m, C (some m) → A m := fun m hm =>
      hextra m (List.mem_map.mpr ⟨some m, hlC (some m) hm, rfl⟩)
    let U' := U.restrict hA ⟨p, hpA⟩
    let n' : {m // A m} := ⟨n, hn⟩
    let p' : {m // A m} := ⟨p, hpA⟩
    let s' : P a → {m // A m} := fun i => ⟨s i, hs i⟩
    rcases finite_opening_restrict hw hmax hpn hsi hfeas hA hcovA hn hpA hs with
      ⟨hw', hcov', hopens'⟩
    refine ⟨{m // A m}, U', n', p', a, s', hw', hcov', hopens', ?_⟩
    intro hfeas'
    rcases (U'.extend_feasible_iff a (Diagram.redirect s' n' p') R).mp hfeas' with
      ⟨u, hu, w, hwR⟩
    let x' : M → V := fun m => open Classical in if h : A m then u ⟨m, h⟩ else w
    have hx' : ∀ {m : M} (hm : A m), x' m = u ⟨m, hm⟩ := by
      intro m hm
      unfold x'
      rw [dif_pos hm]
    have hrunsC : D.RunsOn R C (Diagram.extendVal x' w) := by
      intro t ht
      cases t with
      | none =>
        change R a (fun i => x' (Diagram.redirect s n p i)) w
        have harg : (fun i => x' (Diagram.redirect s n p i)) =
            fun i => u (Diagram.redirect s' n' p' i) := by
          funext i
          have hval : (Diagram.redirect s' n' p' i).val = Diagram.redirect s n p i :=
            redirect_restrict_val s hs hn hpA i
          rw [← hval]
          exact hx' (Diagram.redirect s' n' p' i).property
        rw [harg]
        exact hwR
      | some m =>
        change R (U.op m) (fun i => x' (U.src m i)) (x' m)
        have hm : A m := hCA m ht
        have hsrc : (fun i => x' (U.src m i)) = fun i => u ⟨U.src m i, hA m hm i⟩ :=
          funext fun i => hx' (hA m hm i)
        rw [hsrc, hx' hm]
        exact hu ⟨m, hm⟩
    exact hCnotfeas ((D.restrict_feasible_iff hC c₀ R).mpr ⟨Diagram.extendVal x' w, hrunsC⟩)
  · rintro ⟨M, U, n, p, a, s, hw, _, hopens, hnotfeas⟩
    exact (robustChange_iff_opening R).mpr ⟨M, U, n, p, a, s, hw, hopens, hnotfeas⟩

end Intrinsic.Formation
