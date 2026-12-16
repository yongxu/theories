import Presentation

set_option autoImplicit false

namespace Intrinsic.System.Presentation

universe u v w

variable {S : Type u} {E : Type v} {F : Type w} {D : System S}

/-- Every event in a presentation realizes its principal downward ideal `{f | f = e ∨ f ≺ e}`. -/
theorem exists_origin (P : Presentation D E) (e : E) :
    ∃ x : S, ∀ f, P.seen x f ↔ f = e ∨ P.net.prec f e := by
  rcases P.visible e with ⟨x₀, hx₀⟩
  have hsub : ∀ f, (f = e ∨ P.net.prec f e) → P.seen x₀ f := by
    intro f hf
    rcases hf with rfl | hfe
    · exact hx₀
    · exact P.down x₀ hfe hx₀
  have hdown : Down P.net (fun f => f = e ∨ P.net.prec f e) := by
    intro p q hpq hq
    rcases hq with rfl | hqe
    · exact Or.inr hpq
    · exact Or.inr (P.net.precTrans hpq hqe)
  exact P.realize x₀ (fun f => f = e ∨ P.net.prec f e) hsub hdown

/-- The state realizing the principal ideal of `e` in `P`. -/
noncomputable def origin (P : Presentation D E) (e : E) : S :=
  Classical.choose (P.exists_origin e)

/-- The events seen at `P.origin e` are precisely `e` and its strict predecessors. -/
theorem seen_origin_iff (P : Presentation D E) (e f : E) :
    P.seen (P.origin e) f ↔ f = e ∨ P.net.prec f e :=
  Classical.choose_spec (P.exists_origin e) f

theorem seen_origin_self (P : Presentation D E) (e : E) :
    P.seen (P.origin e) e :=
  (P.seen_origin_iff e e).mpr (Or.inl rfl)

/-- Event `e` is seen at state `x` iff `x` is reachable from `P.origin e`. -/
theorem seen_iff_reach_origin (P : Presentation D E) (x : S) (e : E) :
    P.seen x e ↔ D.Reach (P.origin e) x := by
  constructor
  · intro hxe
    refine (P.reach_iff (P.origin e) x).mpr (fun f hf => ?_)
    rcases (P.seen_origin_iff e f).mp hf with rfl | hfe
    · exact hxe
    · exact P.down x hfe hxe
  · intro hreach
    exact (P.reach_iff (P.origin e) x).mp hreach e (P.seen_origin_self e)

/-- `P.origin e` is the unique state characterizing `P.seen · e` via reachability. -/
theorem origin_unique (P : Presentation D E) {e : E} {p : S}
    (hp : ∀ x, P.seen x e ↔ D.Reach p x) : p = P.origin e :=
  P.laws.antisymm
    ((hp (P.origin e)).mp (P.seen_origin_self e))
    ((P.seen_iff_reach_origin p e).mp ((hp p).mpr (.refl p)))

/-- Every principal-ideal state `P.origin e` is join-irreducible in `D`. -/
theorem origin_irr (P : Presentation D E) (e : E) : D.Irr (P.origin e) := by
  refine ⟨?_, ?_⟩
  · intro hroot
    exact P.empty e (hroot ▸ P.seen_origin_self e)
  · intro a b hj
    rcases ((P.join_iff a b (P.origin e)).mp hj e).mp (P.seen_origin_self e) with ha | hb
    · exact Or.inl (P.laws.antisymm ((P.seen_iff_reach_origin a e).mp ha) hj.1)
    · exact Or.inr (P.laws.antisymm ((P.seen_iff_reach_origin b e).mp hb) hj.2.1)

/-- The intrinsic event in `D.Event` corresponding to a presented event `e : E`. -/
noncomputable def event (P : Presentation D E) (e : E) : D.Event :=
  ⟨P.origin e, P.origin_irr e⟩

/-- Presented event occurrence coincides with intrinsic event presence at every state. -/
theorem seen_iff_present (P : Presentation D E) (x : S) (e : E) :
    P.seen x e ↔ D.Present x (P.event e) :=
  P.seen_iff_reach_origin x e

/-- `P.event` is the unique map `E → D.Event` matching `P.seen` with `D.Present`. -/
theorem event_unique (P : Presentation D E) (φ : E → D.Event)
    (hφ : ∀ x e, P.seen x e ↔ D.Present x (φ e)) : φ = P.event := by
  funext e
  exact Subtype.ext (P.origin_unique (fun x => hφ x e))

theorem origin_injective (P : Presentation D E) {e₁ e₂ : E}
    (h : P.origin e₁ = P.origin e₂) : e₁ = e₂ := by
  have h12 : e₁ = e₂ ∨ P.net.prec e₁ e₂ :=
    (P.seen_origin_iff e₂ e₁).mp (h ▸ P.seen_origin_self e₁)
  have h21 : e₂ = e₁ ∨ P.net.prec e₂ e₁ :=
    (P.seen_origin_iff e₁ e₂).mp (h.symm ▸ P.seen_origin_self e₂)
  rcases h12 with rfl | hp12
  · rfl
  · rcases h21 with rfl | hp21
    · rfl
    · exact False.elim (P.net.precIrrefl e₁ (P.net.precTrans hp12 hp21))

theorem event_injective (P : Presentation D E) {e₁ e₂ : E}
    (h : P.event e₁ = P.event e₂) : e₁ = e₂ :=
  P.origin_injective (congrArg Subtype.val h)

/-- Strict precedence in `P` coincides with the intrinsic strict order on `D.Event`. -/
theorem prec_iff (P : Presentation D E) (e₁ e₂ : E) :
    P.net.prec e₁ e₂ ↔ P.laws.net.prec (P.event e₁) (P.event e₂) := by
  constructor
  · intro hp
    refine ⟨(P.seen_iff_reach_origin (P.origin e₂) e₁).mp
      ((P.seen_origin_iff e₂ e₁).mpr (Or.inr hp)), ?_⟩
    intro heq
    exact P.net.precIrrefl e₁ (P.event_injective heq ▸ hp)
  · rintro ⟨hreach, hne⟩
    have hseen : P.seen (P.origin e₂) e₁ :=
      (P.seen_iff_reach_origin (P.origin e₂) e₁).mpr hreach
    rcases (P.seen_origin_iff e₂ e₁).mp hseen with rfl | hp
    · exact False.elim (hne rfl)
    · exact hp

/-- Every intrinsic join-irreducible event of `D` is realized by some event in `P`. -/
theorem event_surjective (P : Presentation D E) (p : D.Event) :
    ∃ e : E, P.event e = p := by
  rcases P.laws.event_prior p with ⟨m, hstep, hgreat⟩
  rcases (P.step_iff m p.val).mp hstep with ⟨e, hnme, hpseen⟩
  have hpe : P.seen p.val e := (hpseen e).mpr (Or.inr rfl)
  have hreach : D.Reach (P.origin e) p.val :=
    (P.seen_iff_reach_origin p.val e).mp hpe
  have heq : P.origin e = p.val := Classical.byContradiction fun hne =>
    hnme ((P.seen_iff_reach_origin m e).mpr (hgreat (P.origin e) hreach hne))
  exact ⟨e, Subtype.ext heq⟩

/-- Canonical event renaming from `P` to `Q` mediated by intrinsic events `D.Event`. -/
noncomputable def rename (P : Presentation D E) (Q : Presentation D F) (e : E) : F :=
  Classical.choose (Q.event_surjective (P.event e))

theorem event_rename (P : Presentation D E) (Q : Presentation D F) (e : E) :
    Q.event (P.rename Q e) = P.event e :=
  Classical.choose_spec (Q.event_surjective (P.event e))

theorem origin_rename (P : Presentation D E) (Q : Presentation D F) (e : E) :
    Q.origin (P.rename Q e) = P.origin e :=
  congrArg Subtype.val (P.event_rename Q e)

theorem seen_rename_iff (P : Presentation D E) (Q : Presentation D F) (x : S) (e : E) :
    P.seen x e ↔ Q.seen x (P.rename Q e) := by
  rw [P.seen_iff_present, Q.seen_iff_present, P.event_rename Q e]

theorem rename_injective (P : Presentation D E) (Q : Presentation D F) {e₁ e₂ : E}
    (h : P.rename Q e₁ = P.rename Q e₂) : e₁ = e₂ := by
  apply P.event_injective
  rw [← P.event_rename Q e₁, ← P.event_rename Q e₂, h]

theorem rename_surjective (P : Presentation D E) (Q : Presentation D F) (f : F) :
    ∃ e : E, P.rename Q e = f := by
  rcases P.event_surjective (Q.event f) with ⟨e, he⟩
  refine ⟨e, Q.event_injective ?_⟩
  rw [P.event_rename Q e, he]

theorem rename_left_inv (P : Presentation D E) (Q : Presentation D F) (e : E) :
    Q.rename P (P.rename Q e) = e := by
  apply P.event_injective
  rw [Q.event_rename P, P.event_rename Q]

theorem rename_right_inv (P : Presentation D E) (Q : Presentation D F) (f : F) :
    P.rename Q (Q.rename P f) = f :=
  Q.rename_left_inv P f

theorem prec_rename_iff (P : Presentation D E) (Q : Presentation D F) (e₁ e₂ : E) :
    P.net.prec e₁ e₂ ↔ Q.net.prec (P.rename Q e₁) (P.rename Q e₂) := by
  rw [P.prec_iff, Q.prec_iff, P.event_rename Q e₁, P.event_rename Q e₂]

/-- Any map `E → F` preserving state-wise event occurrence agrees with `P.rename Q`. -/
theorem rename_unique (P : Presentation D E) (Q : Presentation D F) (g : E → F)
    (hg : ∀ x e, P.seen x e ↔ Q.seen x (g e)) : g = P.rename Q := by
  funext e
  apply Q.origin_injective
  have hge : P.origin e = Q.origin (g e) :=
    Q.origin_unique (fun x => (hg x e).symm.trans (P.seen_iff_reach_origin x e))
  rw [P.origin_rename Q e, ← hge]

/-- Event identity and strict precedence are uniquely determined across presentations of `D`:
between any `P : Presentation D E` and `Q : Presentation D F`, there is a unique renaming
preserving every state's event set, and it is a strict order isomorphism. -/
theorem unique_renaming (P : Presentation D E) (Q : Presentation D F) :
    ∃ f : E → F,
      (∀ e₁ e₂, f e₁ = f e₂ → e₁ = e₂) ∧
      (∀ b, ∃ a, f a = b) ∧
      (∀ e₁ e₂, P.net.prec e₁ e₂ ↔ Q.net.prec (f e₁) (f e₂)) ∧
      (∀ x e, P.seen x e ↔ Q.seen x (f e)) ∧
      (∀ g : E → F, (∀ x e, P.seen x e ↔ Q.seen x (g e)) → g = f) :=
  ⟨P.rename Q,
    fun _ _ h => P.rename_injective Q h,
    fun b => P.rename_surjective Q b,
    fun e₁ e₂ => P.prec_rename_iff Q e₁ e₂,
    fun x e => P.seen_rename_iff Q x e,
    fun g hg => P.rename_unique Q g hg⟩

/-- Fixing the state-wise event readings on the same event type uniquely determines `net.prec`. -/
theorem prec_iff_of_seen_iff (P Q : Presentation D E)
    (hseen : ∀ x e, P.seen x e ↔ Q.seen x e) (e₁ e₂ : E) :
    P.net.prec e₁ e₂ ↔ Q.net.prec e₁ e₂ := by
  have hid : id = P.rename Q := P.rename_unique Q id hseen
  have h1 : P.rename Q e₁ = e₁ := (congrFun hid e₁).symm
  have h2 : P.rename Q e₂ = e₂ := (congrFun hid e₂).symm
  rw [P.prec_rename_iff Q e₁ e₂, h1, h2]

/-- Strict causal precedence `e ≺ f` holds iff `e ≠ f` and every state seeing `f` already sees `e`. -/
theorem prec_iff_all (P : Presentation D E) (e f : E) :
    P.net.prec e f ↔ e ≠ f ∧ ∀ x, P.seen x f → P.seen x e := by
  constructor
  · intro hef
    exact ⟨fun hEq => P.net.precIrrefl e (hEq ▸ hef), fun x hxf => P.down x hef hxf⟩
  · rintro ⟨hne, hall⟩
    have hseen : P.seen (P.origin f) e := hall (P.origin f) (P.seen_origin_self f)
    exact ((P.seen_origin_iff f e).mp hseen).resolve_left hne

/-- State reachability is linear iff `P.net.prec` is a strict total order on `E`. -/
theorem linear_iff (P : Presentation D E) :
    (∀ x y, D.Reach x y ∨ D.Reach y x) ↔
      ∀ e f, e = f ∨ P.net.prec e f ∨ P.net.prec f e := by
  constructor
  · intro hlin e f
    rcases hlin (P.origin e) (P.origin f) with hef | hfe
    · rcases (P.seen_origin_iff f e).mp ((P.seen_iff_reach_origin (P.origin f) e).mpr hef) with
        rfl | hprec
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hprec)
    · rcases (P.seen_origin_iff e f).mp ((P.seen_iff_reach_origin (P.origin e) f).mpr hfe) with
        hEq | hprec
      · exact Or.inl hEq.symm
      · exact Or.inr (Or.inr hprec)
  · intro htot x y
    by_cases hxy : D.Reach x y
    · exact Or.inl hxy
    · have hex : ∃ e, P.seen x e ∧ ¬ P.seen y e := Classical.byContradiction fun hno =>
        hxy ((P.reach_iff x y).mpr fun e hxe =>
          Classical.byContradiction fun hnye => hno ⟨e, hxe, hnye⟩)
      rcases hex with ⟨e, hxe, hnye⟩
      refine Or.inr ((P.reach_iff y x).mpr fun f hyf => ?_)
      rcases htot e f with rfl | hef | hfe
      · exact False.elim (hnye hyf)
      · exact False.elim (hnye (P.down y hef hyf))
      · exact P.down x hfe hxe

/-- Any presentation whose strict causal precedence is total is conflict-free (`P.Full`). -/
theorem full_of_total (P : Presentation D E)
    (htot : ∀ e f, e = f ∨ P.net.prec e f ∨ P.net.prec f e) : P.Full :=
  P.full_iff_directed.mpr fun x y =>
    match P.linear_iff.mpr htot x y with
    | Or.inl hxy => ⟨y, hxy, Reach.refl y⟩
    | Or.inr hyx => ⟨x, Reach.refl x, hyx⟩

end Intrinsic.System.Presentation
