import SignalLeg

/-! Deform any attained causal path slightly toward a comparison
segment, which itself may leave the open patch. Compactness only
keeps the small perturbation inside. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {A : Ruler (ℝ × V)} {x y : ℝ × V}

private theorem prod_compact : IsCompact (Set.univ : Set (Icc (0:ℝ) 1)) := isCompact_univ

private theorem stays {u v : ℝ → W} (i : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ A.region)
    (c : ContinuousOn u (Icc 0 1)) (d : Continuous v) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ Icc (0:ℝ) 1, (1-a) • u t + a • v t ∈ A.region := by
  let I := Icc (0:ℝ) 1
  let m : ℝ × I → W := fun p => (1-p.1) • u p.2 + p.1 • v p.2
  have r : Continuous (fun y : I => u y) := continuousOn_iff_continuous_restrict.mp c
  have h : Continuous m := ((continuous_const.sub continuous_fst).smul (r.comp continuous_snd)).add
    (continuous_fst.smul (d.comp (continuous_subtype_val.comp continuous_snd)))
  have f : {(0:ℝ)} ×ˢ (Set.univ : Set I) ⊆ m ⁻¹' A.region := by
    rintro ⟨a,t⟩ ⟨ha,_⟩
    change a = 0 at ha
    simpa [m,ha] using i t t.2
  obtain ⟨U,V,o,_,a,b,l⟩ := generalized_tube_lemma isCompact_singleton
    prod_compact (A.opened.preimage h) f
  filter_upwards [o.mem_nhds (a (mem_singleton _))] with z hz
  intro t ht
  exact l (show (z,(⟨t,ht⟩ : I)) ∈ U ×ˢ V from ⟨hz,b (mem_univ _)⟩)

def toward (a : ℝ) (x X : W) := (1-a) • x + a • X

theorem deform (path : LocalFrame.Joined A.region (A.frame.causal g) x y)
    (X Y : W) (m : Future (Y-X)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      LocalFrame.Joined A.region (A.frame.causal g) (toward a x X) (toward a y Y) := by
  induction path generalizing X Y with
  | join p q l r =>
    have z : Future (X-X) := by simp [Future]
    filter_upwards [l X X z,r X Y m] with a i j using i.join j
  | segment u v inside regular go =>
    have c : ContinuousOn u (Icc 0 1) :=
      fun y h => (regular y h).continuousAt.continuousWithinAt
    let w := fun t : ℝ => X + t • (Y-X)
    have wc : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [(stays (A := A) inside c wc).filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a h j
    let U := fun t => toward a (u t) (w t)
    let D := fun t => toward a (v t) (Y-X)
    have i (t) (ht : t ∈ Icc (0:ℝ) 1) : U t ∈ A.region := h t ht
    have d (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt U (D t) t := by
      have r : HasDerivAt w (Y-X) t := by
        simpa [w] using (((hasDerivAt_id' t).smul_const (Y-X)).const_add X)
      exact ((regular _ ht).const_smul (1-a)).add (r.const_smul a)
    have f (t) (ht : t ∈ Icc (0:ℝ) 1) : A.frame.causal g (U t) (D t) :=
      (A.future g (i t ht) _).mpr (Future.mix (sub_nonneg.mpr j.2.le) j.1.le
        ((A.future g (inside t ht) _).mp (go _ ht)) m)
    have k : LocalFrame.Joined A.region (A.frame.causal g) (U 0) (U 1) :=
      .segment _ _ i d f
    simpa [U,w,add_sub_cancel] using k

end
end Radar.Gradiometer
