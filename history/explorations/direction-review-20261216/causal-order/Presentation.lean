import Dao.Core.CausalPosetAndFeedback
import OrderBasis

set_option autoImplicit false

open Dao.Core.CausalPosetAndFeedback (CausalEventNet)

namespace Intrinsic.System

universe u v

/-- Strict causal event net induced on `D.Event` by restricting strict reachability. -/
def Laws.net {S : Type u} {D : System S} (h : D.Laws) : CausalEventNet D.Event where
  prec a b := D.Reach a.val b.val ∧ a ≠ b
  precIrrefl _ he := he.2 rfl
  precTrans hab hbc :=
    ⟨hab.1.trans hbc.1, fun hac =>
      hab.2 (Subtype.ext (h.antisymm hab.1 (hac ▸ hbc.1)))⟩

/-- Downward closure of an event predicate under strict causal precedence. -/
def Down {E : Type v} (net : CausalEventNet E) (U : E → Prop) : Prop :=
  ∀ ⦃p q⦄, net.prec p q → U q → U p

/-- Single-event extension: `B` adds one fresh event to `A`. -/
def Adds {E : Type v} (A B : E → Prop) : Prop :=
  ∃ e, ¬ A e ∧ ∀ f, B f ↔ A f ∨ f = e

/-- If `B` adds one fresh event to `A` and `e` is fresh in `B`, then `B` adds exactly `e`. -/
theorem Adds.of_fresh {E : Type v} {A B : E → Prop} (h : Adds A B)
    {e : E} (ha : ¬ A e) (hb : B e) (f : E) : B f ↔ A f ∨ f = e := by
  rcases h with ⟨e₀, _, hB⟩
  have hEq : e = e₀ := ((hB e).mp hb).resolve_left ha
  subst hEq
  exact hB f

/-- Event `e` is causally ready at `A`: absent from `A` with all strict predecessors in `A`
(without asserting conflict-free realizability of `A ∪ {e}`). -/
def Ready {E : Type v} (net : CausalEventNet E) (A : E → Prop) (e : E) : Prop :=
  ¬ A e ∧ ∀ f, net.prec f e → A f

/-- Adding a causally ready event preserves downward closure. -/
theorem down_insert {E : Type v} {net : CausalEventNet E} {U : E → Prop} {e : E}
    (hd : Down net U) (hready : Ready net U e) : Down net (fun f => U f ∨ f = e) := by
  intro p q hpq hq
  rcases hq with hUq | rfl
  · exact Or.inl (hd hpq hUq)
  · exact Or.inl (hready.2 p hpq)

/-- A faithful presentation of an unlabeled system `D` by finite downward-closed event sets. -/
structure Presentation {S : Type u} (D : System S) (E : Type v) where
  net : CausalEventNet E
  seen : S → E → Prop
  empty : ∀ e, ¬ seen D.root e
  finite : ∀ x, FinitePred (seen x)
  ext : ∀ {x y}, (∀ e, seen x e ↔ seen y e) → x = y
  visible : ∀ e, ∃ x, seen x e
  down : ∀ x, Down net (seen x)
  realize : ∀ x (U : E → Prop), (∀ e, U e → seen x e) → Down net U → ∃ y, ∀ e, seen y e ↔ U e
  step_iff : ∀ x y, D.step x y ↔ Adds (seen x) (seen y)

private theorem down_or {E : Type v} {net : CausalEventNet E} {U V : E → Prop}
    (hU : Down net U) (hV : Down net V) : Down net (fun e => U e ∨ V e) := by
  intro p q hpq hq
  cases hq with
  | inl h => exact Or.inl (hU hpq h)
  | inr h => exact Or.inr (hV hpq h)

private theorem down_and {E : Type v} {net : CausalEventNet E} {U V : E → Prop}
    (hU : Down net U) (hV : Down net V) : Down net (fun e => U e ∧ V e) := by
  intro p q hpq hq
  exact ⟨hU hpq hq.1, hV hpq hq.2⟩

private theorem exists_shorter_without {α : Type v} :
    ∀ (xs : List α) {a : α}, a ∈ xs →
      ∃ ys : List α, ys.length < xs.length ∧ ∀ b, b ∈ xs → b ≠ a → b ∈ ys
  | [], _, ha => by cases ha
  | x :: tl, a, ha => by
    by_cases hxa : x = a
    · refine ⟨tl, Nat.lt_succ_self tl.length, ?_⟩
      intro b hb hba
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact False.elim (hba hxa)
      · exact hmem
    · have hatl : a ∈ tl := by
        rcases List.mem_cons.mp ha with hax | hmem
        · exact False.elim (hxa hax.symm)
        · exact hmem
      rcases exists_shorter_without tl hatl with ⟨ys, hlt, hys⟩
      refine ⟨x :: ys, Nat.succ_lt_succ hlt, ?_⟩
      intro b hb hba
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (hys b hmem hba))

private theorem fill_aux {S : Type u} {E : Type v} {D : System S}
    (net : CausalEventNet E) (mark : S → E → Prop) (U : E → Prop)
    (hd : Down net U)
    (advance : ∀ z, (∀ e, mark z e → U e) → ∀ e, U e → Ready net (mark z) e →
      ∃ y, D.step z y ∧ ∀ f, mark y f ↔ mark z f ∨ f = e) :
    ∀ (n : Nat) (xs : List E) (x : S),
      xs.length ≤ n →
      (∀ e, mark x e → U e) →
      (∀ e, U e → ¬ mark x e → e ∈ xs) →
      ∃ y, D.Reach x y ∧ ∀ f, mark y f ↔ U f
  | 0, xs, x, hlen, hx, hcov => by
    by_cases hdone : ∀ e, U e → mark x e
    · exact ⟨x, Reach.refl x, fun f => ⟨hx f, hdone f⟩⟩
    · have hex : ∃ a, U a ∧ ¬ mark x a := Classical.byContradiction fun hno =>
        hdone fun e hUe => Classical.byContradiction fun hnxe => hno ⟨e, hUe, hnxe⟩
      rcases hex with ⟨a, hUa, hnxa⟩
      have hmem : a ∈ xs := hcov a hUa hnxa
      cases xs with
      | nil => cases hmem
      | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ hlen)
  | n + 1, xs, x, hlen, hx, hcov => by
    by_cases hdone : ∀ e, U e → mark x e
    · exact ⟨x, Reach.refl x, fun f => ⟨hx f, hdone f⟩⟩
    · have hex : ∃ a, U a ∧ ¬ mark x a := Classical.byContradiction fun hno =>
        hdone fun e hUe => Classical.byContradiction fun hnxe => hno ⟨e, hUe, hnxe⟩
      have hfin : FinitePred (fun e => U e ∧ ¬ mark x e) :=
        ⟨xs, fun e he => hcov e he.1 he.2⟩
      rcases hfin.exists_minimal net.prec hex net.precIrrefl net.precTrans with
        ⟨m, ⟨hUm, hnxm⟩, hmin⟩
      have hready : Ready net (mark x) m := by
        refine ⟨hnxm, fun f hfm => ?_⟩
        have hUf : U f := hd hfm hUm
        exact Classical.byContradiction fun hnxf => hmin f ⟨hUf, hnxf⟩ hfm
      rcases advance x hx m hUm hready with ⟨x', hstep, hx'⟩
      rcases exists_shorter_without xs (hcov m hUm hnxm) with ⟨xs', hlt, hxs'⟩
      have hx'sub : ∀ f, mark x' f → U f := by
        intro f hf
        rcases (hx' f).mp hf with hxf | rfl
        · exact hx f hxf
        · exact hUm
      have hcov' : ∀ f, U f → ¬ mark x' f → f ∈ xs' := by
        intro f hUf hnxf
        apply hxs' f
        · exact hcov f hUf (fun hxf => hnxf ((hx' f).mpr (Or.inl hxf)))
        · intro hfm
          exact hnxf ((hx' f).mpr (Or.inr hfm))
      rcases fill_aux net mark U hd advance n xs' x'
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen)) hx'sub hcov' with
        ⟨y, hreach, hy⟩
      exact ⟨y, (Reach.ofStep hstep).trans hreach, hy⟩

/-- Starting inside a finite downward-closed target `U`, single-event readiness steps fill `U`. -/
theorem fill {S : Type u} {E : Type v} {D : System S}
    (net : CausalEventNet E) (mark : S → E → Prop) (U : E → Prop)
    (hf : FinitePred U) (hd : Down net U) {x : S} (hx : ∀ e, mark x e → U e)
    (advance : ∀ z, (∀ e, mark z e → U e) → ∀ e, U e → Ready net (mark z) e →
      ∃ y, D.step z y ∧ ∀ f, mark y f ↔ mark z f ∨ f = e) :
    ∃ y, D.Reach x y ∧ ∀ f, mark y f ↔ U f := by
  rcases hf with ⟨xs, hxs⟩
  exact fill_aux net mark U hd advance xs.length xs x (Nat.le_refl xs.length) hx
    (fun e hUe _ => hxs e hUe)

namespace Presentation

variable {S : Type u} {E : Type v} {D : System S}

/-- Conflict-free presentation: every finite downward-closed event set is realized. -/
def Full (P : Presentation D E) : Prop :=
  ∀ U : E → Prop, FinitePred U → Down P.net U → ∃ x, ∀ e, P.seen x e ↔ U e

/-- A one-step transition freshly adding `e` adds exactly `e` to the realized event set. -/
theorem seen_step_iff (P : Presentation D E) {x y : S} {e : E}
    (hxy : D.step x y) (hnxe : ¬ P.seen x e) (hye : P.seen y e) (f : E) :
    P.seen y f ↔ P.seen x f ∨ f = e :=
  ((P.step_iff x y).mp hxy).of_fresh hnxe hye f

/-- Any causally ready event already present in a target configuration `t` above `x`
can be added from `x` in one actual step. -/
theorem advance_within (P : Presentation D E) {x t : S} {e : E}
    (hsub : ∀ f, P.seen x f → P.seen t f) (hte : P.seen t e)
    (hr : Ready P.net (P.seen x) e) :
    ∃ z, D.step x z ∧ ∀ f, P.seen z f ↔ P.seen x f ∨ f = e := by
  have hUsub : ∀ f, (P.seen x f ∨ f = e) → P.seen t f := fun f hf =>
    hf.elim (hsub f) (fun hEq => hEq ▸ hte)
  rcases P.realize t (fun f => P.seen x f ∨ f = e) hUsub (down_insert (P.down x) hr) with ⟨z, hz⟩
  exact ⟨z, (P.step_iff x z).mpr ⟨e, hr.1, hz⟩, hz⟩

/-- Reachability in `D` coincides with inclusion of realized event sets. -/
theorem reach_iff (P : Presentation D E) (x y : S) :
    D.Reach x y ↔ ∀ e, P.seen x e → P.seen y e := by
  constructor
  · intro h
    induction h with
    | refl =>
      intro e he
      exact he
    | tail _ hstep ih =>
      rcases (P.step_iff _ _).mp hstep with ⟨_, _, hiff⟩
      intro e he
      exact (hiff e).mpr (Or.inl (ih e he))
  · intro hsub
    rcases fill P.net P.seen (P.seen y) (P.finite y) (P.down y) hsub
        (fun _ hz _ hye hready => P.advance_within hz hye hready) with
      ⟨y', hreach, hy'⟩
    exact P.ext hy' ▸ hreach

/-- Binary joins in `D` correspond to unions of realized event sets. -/
theorem join_iff (P : Presentation D E) (x y z : S) :
    D.Join x y z ↔ ∀ e, P.seen z e ↔ P.seen x e ∨ P.seen y e := by
  constructor
  · rintro ⟨hxz, hyz, hmin⟩
    have hxz' : ∀ e, P.seen x e → P.seen z e := (P.reach_iff x z).mp hxz
    have hyz' : ∀ e, P.seen y e → P.seen z e := (P.reach_iff y z).mp hyz
    have hsub : ∀ e, (P.seen x e ∨ P.seen y e) → P.seen z e := fun e h =>
      h.elim (hxz' e) (hyz' e)
    rcases P.realize z (fun e => P.seen x e ∨ P.seen y e) hsub
        (down_or (P.down x) (P.down y)) with ⟨u, hu⟩
    have hxu : D.Reach x u := (P.reach_iff x u).mpr (fun e h => (hu e).mpr (Or.inl h))
    have hyu : D.Reach y u := (P.reach_iff y u).mpr (fun e h => (hu e).mpr (Or.inr h))
    have hzu : ∀ e, P.seen z e → P.seen u e := (P.reach_iff z u).mp (hmin u hxu hyu)
    intro e
    exact ⟨fun hze => (hu e).mp (hzu e hze), hsub e⟩
  · intro hz
    have hxz : D.Reach x z := (P.reach_iff x z).mpr (fun e h => (hz e).mpr (Or.inl h))
    have hyz : D.Reach y z := (P.reach_iff y z).mpr (fun e h => (hz e).mpr (Or.inr h))
    refine ⟨hxz, hyz, ?_⟩
    intro u hxu hyu
    have hxu' := (P.reach_iff x u).mp hxu
    have hyu' := (P.reach_iff y u).mp hyu
    exact (P.reach_iff z u).mpr (fun e hze => ((hz e).mp hze).elim (hxu' e) (hyu' e))

private theorem exists_cover_list (P : Presentation D E) (hdir : D.Directed) :
    ∀ xs : List E, ∃ w : S, ∀ e, e ∈ xs → P.seen w e
  | [] => ⟨D.root, fun _ h => by cases h⟩
  | a :: tl => by
    rcases P.visible a with ⟨xa, hxa⟩
    rcases exists_cover_list P hdir tl with ⟨w', hw'⟩
    rcases hdir xa w' with ⟨w, hxaw, hw'w⟩
    refine ⟨w, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (P.reach_iff xa w).mp hxaw _ hxa
    · exact (P.reach_iff w' w).mp hw'w e (hw' e hmem)

/-- Fullness of a presentation is equivalent to directedness of the system. -/
theorem full_iff_directed (P : Presentation D E) : P.Full ↔ D.Directed := by
  constructor
  · intro hfull x y
    rcases P.finite x with ⟨xs, hxs⟩
    rcases P.finite y with ⟨ys, hys⟩
    have hfin : FinitePred (fun e => P.seen x e ∨ P.seen y e) := by
      refine ⟨xs ++ ys, fun e he => ?_⟩
      cases he with
      | inl hxe => exact List.mem_append.mpr (Or.inl (hxs e hxe))
      | inr hye => exact List.mem_append.mpr (Or.inr (hys e hye))
    rcases hfull (fun e => P.seen x e ∨ P.seen y e) hfin
        (down_or (P.down x) (P.down y)) with ⟨z, hz⟩
    exact ⟨z,
      (P.reach_iff x z).mpr (fun e h => (hz e).mpr (Or.inl h)),
      (P.reach_iff y z).mpr (fun e h => (hz e).mpr (Or.inr h))⟩
  · intro hdir U hfin hdown
    rcases hfin with ⟨xs, hxs⟩
    rcases exists_cover_list P hdir xs with ⟨w, hw⟩
    exact P.realize w U (fun e hU => hw e (hxs e hU)) hdown

/-- Every presentable system satisfies the intrinsic order laws. -/
theorem laws (P : Presentation D E) : D.Laws where
  rooted x := (P.reach_iff D.root x).mpr (fun e he => False.elim (P.empty e he))
  antisymm := by
    intro x y hxy hyx
    exact P.ext (fun e => ⟨(P.reach_iff x y).mp hxy e, (P.reach_iff y x).mp hyx e⟩)
  joins := by
    intro x y hbdd
    rcases hbdd with ⟨w, hxw, hyw⟩
    have hsub : ∀ e, (P.seen x e ∨ P.seen y e) → P.seen w e := fun e h =>
      h.elim ((P.reach_iff x w).mp hxw e) ((P.reach_iff y w).mp hyw e)
    rcases P.realize w (fun e => P.seen x e ∨ P.seen y e) hsub
        (down_or (P.down x) (P.down y)) with ⟨z, hz⟩
    exact ⟨z, (P.join_iff x y z).mpr hz⟩
  refine := by
    intro x y z w hjoin hwz
    rcases P.realize x (fun e => P.seen w e ∧ P.seen x e)
        (fun _ h => h.2) (down_and (P.down w) (P.down x)) with ⟨a, ha⟩
    rcases P.realize y (fun e => P.seen w e ∧ P.seen y e)
        (fun _ h => h.2) (down_and (P.down w) (P.down y)) with ⟨b, hb⟩
    have hax : D.Reach a x := (P.reach_iff a x).mpr (fun e h => ((ha e).mp h).2)
    have hby : D.Reach b y := (P.reach_iff b y).mpr (fun e h => ((hb e).mp h).2)
    have habw : D.Join a b w := by
      refine (P.join_iff a b w).mpr (fun e => ?_)
      constructor
      · intro hwe
        have hze : P.seen z e := (P.reach_iff w z).mp hwz e hwe
        rcases ((P.join_iff x y z).mp hjoin e).mp hze with hxe | hye
        · exact Or.inl ((ha e).mpr ⟨hwe, hxe⟩)
        · exact Or.inr ((hb e).mpr ⟨hwe, hye⟩)
      · intro hab
        cases hab with
        | inl hae => exact ((ha e).mp hae).1
        | inr hbe => exact ((hb e).mp hbe).1
    exact ⟨a, b, hax, hby, habw⟩
  atomic := by
    intro x y hstep
    rcases (P.step_iff x y).mp hstep with ⟨e₀, hnx, hy⟩
    have hxy : D.Reach x y := Reach.ofStep hstep
    have hne : x ≠ y := by
      intro heq
      subst heq
      exact hnx ((hy e₀).mpr (Or.inr rfl))
    refine ⟨hxy, hne, ?_⟩
    intro z hxz hzy
    have hxz' : ∀ f, P.seen x f → P.seen z f := (P.reach_iff x z).mp hxz
    have hzy' : ∀ f, P.seen z f → P.seen y f := (P.reach_iff z y).mp hzy
    by_cases hz : P.seen z e₀
    · refine Or.inr (P.ext fun f => ⟨hzy' f, fun hyf => ?_⟩)
      rcases (hy f).mp hyf with hxf | rfl
      · exact hxz' f hxf
      · exact hz
    · refine Or.inl (P.ext fun f => ⟨fun hzf => ?_, hxz' f⟩)
      rcases (hy f).mp (hzy' f hzf) with hxf | rfl
      · exact hxf
      · exact False.elim (hz hzf)

end Presentation

end Intrinsic.System
