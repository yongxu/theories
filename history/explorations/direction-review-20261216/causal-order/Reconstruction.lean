import Presentation

set_option autoImplicit false

namespace Intrinsic.System

universe u

namespace Laws

/-- A new intrinsic event appearing across a one-step transition joins with the source to yield the target. -/
theorem join_of_new {S : Type u} {D : System S} (h : D.Laws)
    {x y : S} {e : D.Event}
    (hs : D.step x y) (hp : D.Present y e) (hn : ¬ D.Present x e) :
    D.Join x e.val y :=
  (h.join_of_step hn hp hs).symm

/-- Under `D.Laws`, one-step transitions coincide with adding a single fresh intrinsic event. -/
theorem step_iff_adds {S : Type u} {D : System S} (h : D.Laws) (x y : S) :
    D.step x y ↔ Adds (D.Present x) (D.Present y) := by
  constructor
  · intro hs
    have hxy : D.Reach x y := Reach.ofStep hs
    have hex : ∃ e : D.Event, D.Present y e ∧ ¬ D.Present x e := by
      apply Classical.byContradiction
      intro hno
      have hyx : D.Reach y x := (h.reach_iff_present y x).mpr fun e hye =>
        Classical.byContradiction fun hnxe => hno ⟨e, hye, hnxe⟩
      exact (h.atomic hs).2.1 (h.antisymm hxy hyx)
    rcases hex with ⟨e, hye, hnxe⟩
    refine ⟨e, hnxe, fun f => ⟨fun hyf => ?_, ?_⟩⟩
    · by_cases hxf : D.Present x f
      · exact Or.inl hxf
      · have hfe : D.Reach f.val e.val :=
          ((h.irr_join_iff f.property (h.join_of_new hs hye hnxe)).mp hyf).resolve_left hxf
        have hef : D.Reach e.val f.val :=
          ((h.irr_join_iff e.property (h.join_of_new hs hyf hxf)).mp hye).resolve_left hnxe
        exact Or.inr (Subtype.ext (h.antisymm hfe hef))
    · rintro (hxf | rfl)
      · exact hxf.trans hxy
      · exact hye
  · rintro ⟨e, hnxe, hy⟩
    have hxy : D.Reach x y := (h.reach_iff_present x y).mpr fun f hxf => (hy f).mpr (Or.inl hxf)
    have hne : x ≠ y := fun hEq => hnxe (hEq ▸ (hy e).mpr (Or.inr rfl))
    refine Cover.step ⟨hxy, hne, fun z hxz hzy => ?_⟩
    have hxz' := (h.reach_iff_present x z).mp hxz
    have hzy' := (h.reach_iff_present z y).mp hzy
    by_cases hze : D.Present z e
    · refine Or.inr (h.antisymm hzy ((h.reach_iff_present y z).mpr fun f hyf => ?_))
      rcases (hy f).mp hyf with hxf | rfl
      · exact hxz' f hxf
      · exact hze
    · refine Or.inl (h.antisymm ((h.reach_iff_present z x).mpr fun f hzf => ?_) hxz)
      rcases (hy f).mp (hzy' f hzf) with hxf | rfl
      · exact hxf
      · exact False.elim (hze hzf)

/-- Canonical presentation of `D` by its intrinsic events and reachability-induced causal net. -/
def presentation {S : Type u} {D : System S} (h : D.Laws) : Presentation D D.Event where
  net := h.net
  seen := D.Present
  empty e he := e.property.1 (h.antisymm he (h.rooted e.val))
  finite x := by
    classical
    rcases h.past x with ⟨xs, hxs⟩
    refine ⟨xs.filterMap (fun y => if hy : D.Irr y then some (⟨y, hy⟩ : D.Event) else none),
      fun e he => ?_⟩
    exact List.mem_filterMap.mpr ⟨e.val, hxs e.val he, dif_pos e.property⟩
  ext heq :=
    h.antisymm
      ((h.reach_iff_present _ _).mpr fun e h' => (heq e).mp h')
      ((h.reach_iff_present _ _).mpr fun e h' => (heq e).mpr h')
  visible e := ⟨e.val, Reach.refl e.val⟩
  down _ _ _ hpq hq := hpq.1.trans hq
  realize x U hsub hdown := by
    have hfin : FinitePred (fun y => D.Reach y x ∧ ∀ e, D.Present y e → U e) :=
      (h.past x).subset (fun _ hy => hy.1)
    have hne : ∃ y, D.Reach y x ∧ ∀ e, D.Present y e → U e :=
      ⟨D.root, h.rooted x, fun e he => False.elim (e.property.1 (h.antisymm he (h.rooted e.val)))⟩
    rcases hfin.exists_maximal (fun a b => D.Reach a b ∧ a ≠ b) hne
        (fun _ ha => ha.2 rfl) (fun hab hbc => h.strictTrans hab hbc) with
      ⟨y, ⟨hyx, hyU⟩, hmax⟩
    refine ⟨y, fun e => ⟨hyU e, fun hUe => Classical.byContradiction fun hnye => ?_⟩⟩
    rcases h.joins ⟨x, hyx, hsub e hUe⟩ with ⟨z, hj⟩
    have hzU : ∀ f, D.Present z f → U f := by
      intro f hzf
      rcases (h.irr_join_iff f.property hj).mp hzf with hfy | hfe
      · exact hyU f hfy
      · by_cases hEq : f = e
        · exact hEq ▸ hUe
        · exact hdown ⟨hfe, hEq⟩ hUe
    exact hmax z ⟨hj.2.2 x hyx (hsub e hUe), hzU⟩
      ⟨hj.1, fun hyz => hnye (hyz ▸ hj.2.1)⟩
  step_iff := h.step_iff_adds

end Laws

/-- A system satisfies the intrinsic order laws iff it admits a finite-configuration presentation. -/
theorem laws_iff_presentation {S : Type u} (D : System S) :
    D.Laws ↔ ∃ E : Type u, Nonempty (Presentation D E) :=
  ⟨fun h => ⟨D.Event, ⟨h.presentation⟩⟩, fun ⟨_, ⟨p⟩⟩ => p.laws⟩

/-- A system satisfies the intrinsic order laws and directedness iff it admits a full presentation. -/
theorem laws_directed_iff_full {S : Type u} (D : System S) :
    (D.Laws ∧ D.Directed) ↔ ∃ (E : Type u) (P : Presentation D E), P.Full :=
  ⟨fun ⟨h, hdir⟩ => ⟨D.Event, h.presentation, h.presentation.full_iff_directed.mpr hdir⟩,
   fun ⟨_, p, hfull⟩ => ⟨p.laws, p.full_iff_directed.mp hfull⟩⟩

end Intrinsic.System
