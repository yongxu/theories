import FiniteImage
import PortBoundary
import JointSimulation

/-!
# WidthWitness: Cross-Law Existence Witness for the `(k + 2)` Bound

Without `FinitePorts P`, `exists_width_witness` serves only as a cross-law existence witness
attaining the `k + 2` value/node bound; it does not explain how width distinctions arise.

For any `k`, the input values at `n` are pairwise mutually simulated (`Relabels R`) via
separate `none`-preserving global permutations (other ports may be reassigned, not a
single-port change holding all other ports fixed). For `k > 0`, combining with the separate
`no_joint_compression` and failure of uniform source replacement across all ports rules out
a single simulation sending this succeeding input tuple jointly to `≤ k` reachable values.
Blocking a candidate old-diagram input `g` is strictly premised on `d ≠ a ∨ AtMostInputs k g`.
For `k = 0`, there is no such pairwise/joint separation, and at `d = a` that premise is false
(`P a` is nonempty), so that branch is not used to prove substitutability exclusion.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

/-- Cross-law existence witness attaining the `k + 2` value/node bound without `FinitePorts P`
(not explaining how width distinctions arise). For any `k`, input values at `n` are pairwise
mutually simulated (`Relabels R`) via separate `none`-preserving global permutations (other
ports may be reassigned, not single-port change with other ports fixed). For `k > 0`, combining
with `no_joint_compression` and uniform source-replacement failure excludes a single simulation
sending this succeeding input tuple jointly to `≤ k` reachable values; `k = 0` has no such
separation. Blocking candidate old-diagram input `g` strictly requires `d ≠ a ∨ AtMostInputs k g`
(false at `d = a, k = 0` since `P a` is nonempty, so not used to exclude substitutability). -/
theorem exists_width_witness {S : Type u} {P : S → Type u} {a d : S} {k : Nat}
    (ht : Nonempty (Tree P)) (ha : Nonempty (P a)) (hm : MorePorts P d k) :
    ∃ (V M : Type u) (R : Law P V) (U : Diagram P M) (n p : M) (s : P a → M),
      FiniteOutputs R ∧ AtMostInputs (k + 2) (fun m : M => m) ∧
      AtMostInputs (k + 2) (fun v : V => v) ∧
      (∀ x, U.Runs R x → ∀ i j : P (U.op n), Relabels R (x (U.src n i)) (x (U.src n j))) ∧
      U.op n = d ∧ WellFounded U.Earlier ∧ OpensAfter U R n p a s ∧
      (∀ i, s i = n) ∧
      ∀ y : M → V, U.RunsOn R (fun m => m ≠ n) y →
        ∀ g : P a → V, (∀ i, FewInputValue R k (g i) ∨ ∃ q, q ≠ n ∧ y q = g i) →
          (d ≠ a ∨ AtMostInputs k g) → ¬ ∃ w, R a g w := by
  rcases exists_leaf ht with ⟨b, hb⟩
  rcases ha with ⟨i₀⟩
  rcases finite_wide_image (I := P d) hm with ⟨N, f, hNne, hNcov, hnotfew⟩
  rcases hNne with ⟨q₀⟩
  rcases hNcov with ⟨l, hllen, hlcov⟩
  let R : Law P (Option N) := fun e g w =>
    (e = d ∧ ¬ AtMostInputs k g ∧ w = none) ∨ ((∀ i, g i = none) ∧ w ≠ none)
  have hcovN : Covered (fun _ : N => True) := ⟨l, fun q _ => hlcov q⟩
  have hcovV : Covered (fun _ : Option N => True) := covered_option_of_covered hcovN
  have hfinOut : FiniteOutputs R := finiteOutputs_of_covered hcovV
  have hcovM : AtMostInputs (k + 2) (fun m : Option N => m) := by
    refine ⟨none :: l.map Option.some, ?_, fun m => ?_⟩
    · change (l.map Option.some).length + 1 ≤ k + 2
      rw [List.length_map]
      exact Nat.succ_le_succ hllen
    · cases m with
      | none => exact List.Mem.head (l.map Option.some)
      | some q => exact List.Mem.tail none (List.mem_map.mpr ⟨q, hlcov q, rfl⟩)
  have hfew_ne_none : ∀ {v : Option N}, FewInputValue R k v → v ≠ none := by
    rintro v ⟨e, g, hR, _, hfew⟩
    rcases hR with ⟨_, hwide, _⟩ | ⟨_, hne⟩
    · exact False.elim (hwide hfew)
    · exact hne
  have hb_ne_none : ∀ (g : P b → Option N) (v : Option N), R b g v → v ≠ none := by
    intro g v hR
    rcases hR with ⟨_, hwide, _⟩ | ⟨_, hne⟩
    · exact False.elim (hwide ⟨[], Nat.zero_le k, fun i => False.elim (hb i)⟩)
    · exact hne
  let D : Diagram P N := {
    root := q₀
    op := fun _ => b
    src := fun _ i => False.elim (hb i)
  }
  let U : Diagram P (Option N) := D.extend d f
  let s : P a → Option N := fun _ => none
  have hwD : WellFounded D.Earlier :=
    WellFounded.intro fun q =>
      Acc.intro q fun _ h => by
        rcases h with ⟨i, _⟩
        exact False.elim (hb i)
  have hwU : WellFounded U.Earlier := D.extend_wf d f hwD
  have hrunD : D.Runs R Option.some :=
    fun _ => Or.inr ⟨fun i => False.elim (hb i), fun h => by cases h⟩
  have hnotfew_some : ¬ AtMostInputs k (fun i => Option.some (f i)) := by
    intro h
    exact hnotfew (AtMostInputs.map h (fun v : Option N => v.getD q₀))
  have hrunU : U.Runs R (Diagram.extendVal Option.some none) :=
    (D.extend_runs d f Option.some none).mpr ⟨hrunD, Or.inl ⟨rfl, hnotfew_some, rfl⟩⟩
  have hfeas : (U.extend a s).Feasible R :=
    (U.extend_feasible_iff a s R).mpr
      ⟨Diagram.extendVal Option.some none, hrunU, some q₀,
        Or.inr ⟨fun _ => rfl, fun h => by cases h⟩⟩
  have hopens : OpensAfter U R none (some q₀) a s :=
    (opensAfter_iff U R none (some q₀) a s hwU).mpr
      ⟨extend_not_earlier_none D d f,
       (by intro hEq; cases hEq),
       ⟨i₀, rfl⟩,
       hfeas⟩
  have hrel_ne_none : ∀ c c' : Option N, c ≠ none → c' ≠ none → Relabels R c c' := by
    intro c c' hc hc'
    let σ : Option N → Option N := fun z =>
      open Classical in
      if z = c then c' else if z = c' then c else z
    have hσnone : σ none = none := by
      simp [σ, hc.symm, hc'.symm]
    have hσc : σ c = c' := by
      simp [σ]
    have hσinv : ∀ z, σ (σ z) = z := by
      intro z
      rcases Classical.em (z = c) with hzc | hzc
      · rw [hzc]
        rcases Classical.em (c' = c) with hcc' | hcc'
        · simp [σ, hcc']
        · simp [σ, hcc']
      · rcases Classical.em (z = c') with hzc' | hzc'
        · rw [hzc'] at hzc ⊢
          simp [σ, hzc]
        · simp [σ, hzc, hzc']
    refine (relabels_iff_simulates R c c').mpr ⟨fun v w => σ v = w, ?_, hσc⟩
    intro e f' g' v hR hfg
    refine ⟨σ v, ?_, rfl⟩
    rcases hR with ⟨hed, hwide, hv⟩ | ⟨hnone, hne⟩
    · refine Or.inl ⟨hed, ?_, ?_⟩
      · intro hg
        have hgf : (fun i => σ (g' i)) = f' := funext fun i => by
          rw [← hfg i]
          exact hσinv (f' i)
        have hf : AtMostInputs k f' := by
          rw [← hgf]
          exact AtMostInputs.map hg σ
        exact hwide hf
      · rw [hv]
        exact hσnone
    · refine Or.inr ⟨?_, ?_⟩
      · intro i
        rw [← hfg i, hnone i]
        exact hσnone
      · intro hσv
        exact hne ((hσinv v).symm.trans ((congrArg σ hσv).trans hσnone))
  have hrel_inputs :
      ∀ x : Option N → Option N, U.Runs R x →
        ∀ i j : P (U.op none), Relabels R (x (U.src none i)) (x (U.src none j)) := by
    intro x hx i j
    change Relabels R (x (some (f i))) (x (some (f j)))
    have hRi : R b (fun l => x (U.src (some (f i)) l)) (x (some (f i))) := hx (some (f i))
    have hRj : R b (fun l => x (U.src (some (f j)) l)) (x (some (f j))) := hx (some (f j))
    exact hrel_ne_none (x (some (f i))) (x (some (f j)))
      (hb_ne_none (fun l => x (U.src (some (f i)) l)) (x (some (f i))) hRi)
      (hb_ne_none (fun l => x (U.src (some (f j)) l)) (x (some (f j))) hRj)
  have hblock :
      ∀ y : Option N → Option N, U.RunsOn R (fun m => m ≠ none) y →
        ∀ g : P a → Option N, (∀ i, FewInputValue R k (g i) ∨ ∃ q, q ≠ none ∧ y q = g i) →
          (d ≠ a ∨ AtMostInputs k g) → ¬ ∃ w, R a g w := by
    intro y hy g hg hda hgw
    rcases hgw with ⟨w, hRa⟩
    rcases hRa with ⟨had, hwide, _⟩ | ⟨hnone, _⟩
    · rcases hda with hne | hfew
      · exact hne had.symm
      · exact hwide hfew
    · rcases hg i₀ with hfew | ⟨q, hqne, hyeq⟩
      · exact hfew_ne_none hfew (hnone i₀)
      · cases q with
        | none => exact hqne rfl
        | some r =>
          have hRb : R b (fun i => y (U.src (some r) i)) (y (some r)) := hy (some r) hqne
          exact hb_ne_none (fun i => y (U.src (some r) i)) (y (some r)) hRb
            (hyeq.trans (hnone i₀))
  exact ⟨Option N, Option N, R, U, none, some q₀, s,
    hfinOut, hcovM, hcovM, hrel_inputs, rfl, hwU, hopens, fun _ => rfl, hblock⟩

end Intrinsic.Formation
