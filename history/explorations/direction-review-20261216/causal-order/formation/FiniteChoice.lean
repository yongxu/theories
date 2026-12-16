/-!
Compactness for simultaneous assignments over arbitrary positions with finite
candidate lists: if every local condition depends only on finitely many
positions and every finite subfamily has a joint solution, then a global
simultaneous assignment exists. Proved via choice by extending to a maximal
finitely consistent partial pinning; yields no computability or uniform bounds.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u v w

private def Incl {α : Type u} (p q : α → Prop) : Prop :=
  ∀ a, p a → q a

private def Union {α : Type u} (F : (α → Prop) → Prop) : α → Prop :=
  fun a => ∃ t, F t ∧ t a

private theorem incl_refl {α : Type u} (p : α → Prop) : Incl p p :=
  fun _ h => h

private theorem incl_trans {α : Type u} {p q r : α → Prop} (hpq : Incl p q) (hqr : Incl q r) :
    Incl p r :=
  fun a h => hqr a (hpq a h)

private theorem incl_antisymm {α : Type u} {p q : α → Prop} (hpq : Incl p q) (hqp : Incl q p) :
    p = q :=
  funext fun a => propext ⟨hpq a, hqp a⟩

private inductive Stage {α : Type u} (step : (α → Prop) → (α → Prop)) : (α → Prop) → Prop where
  | next (x : α → Prop) : Stage step x → Stage step (step x)
  | union (F : (α → Prop) → Prop) : (∀ t, F t → Stage step t) → Stage step (Union F)

private def Good {α : Type u} (step : (α → Prop) → (α → Prop)) (x : α → Prop) : Prop :=
  ∀ t, Stage step t → Incl t x → ¬ Incl x t → Incl (step t) x

private theorem stage_dichotomy {α : Type u} {step : (α → Prop) → (α → Prop)}
    (hstep : ∀ x, Incl x (step x))
    {x : α → Prop} (hx : Good step x) {y : α → Prop} (hy : Stage step y) :
    Incl y x ∨ Incl (step x) y := by
  induction hy with
  | next z hz ih =>
      match ih with
      | Or.inl hzx =>
          match Classical.em (Incl x z) with
          | Or.inl hxz =>
              have hEq : x = z := incl_antisymm hxz hzx
              exact Or.inr (by rw [hEq]; exact incl_refl (step z))
          | Or.inr hnxz =>
              exact Or.inl (hx z hz hzx hnxz)
      | Or.inr hsz =>
          exact Or.inr (incl_trans hsz (hstep z))
  | union F _ ih =>
      match Classical.em (∃ t, F t ∧ Incl (step x) t) with
      | Or.inl ⟨t, ht, hst⟩ =>
          exact Or.inr (fun a ha => ⟨t, ht, hst a ha⟩)
      | Or.inr hnone =>
          exact Or.inl (fun a ⟨t, ht, hta⟩ =>
            match ih t ht with
            | Or.inl htx => htx a hta
            | Or.inr hst => False.elim (hnone ⟨t, ht, hst⟩))

private theorem stage_good {α : Type u} {step : (α → Prop) → (α → Prop)}
    (hstep : ∀ x, Incl x (step x))
    {x : α → Prop} (hx : Stage step x) : Good step x := by
  induction hx with
  | next z _ ih =>
      intro t ht _ hnst
      match stage_dichotomy hstep ih ht with
      | Or.inr hst => exact False.elim (hnst hst)
      | Or.inl htz =>
          match Classical.em (Incl z t) with
          | Or.inl hzt =>
              have hEq : z = t := incl_antisymm hzt htz
              rw [hEq]
              exact incl_refl (step t)
          | Or.inr hnzt =>
              exact incl_trans (ih t ht htz hnzt) (hstep z)
  | union F _ ih =>
      intro t ht _ hnut
      have hnotall : ∃ s, F s ∧ ¬ Incl s t :=
        Classical.byContradiction fun h =>
          hnut fun a ⟨s, hs, hsa⟩ =>
            Classical.byContradiction fun hnta =>
              h ⟨s, hs, fun hst => hnta (hst a hsa)⟩
      have ⟨s, hs, hnst⟩ := hnotall
      match stage_dichotomy hstep (ih s hs) ht with
      | Or.inr hst =>
          exact False.elim (hnst (incl_trans (hstep s) hst))
      | Or.inl hts =>
          exact incl_trans (ih s hs t ht hts hnst) (fun a ha => ⟨s, hs, ha⟩)

private theorem stage_comparable {α : Type u} {step : (α → Prop) → (α → Prop)}
    (hstep : ∀ x, Incl x (step x))
    {x y : α → Prop} (hx : Stage step x) (hy : Stage step y) :
    Incl x y ∨ Incl y x :=
  match stage_dichotomy hstep (stage_good hstep hx) hy with
  | Or.inl hyx => Or.inr hyx
  | Or.inr hsxy => Or.inl (incl_trans (hstep x) hsxy)

private theorem stage_ok {α : Type u} {OK : (α → Prop) → Prop} {step : (α → Prop) → (α → Prop)}
    (hstep : ∀ x, Incl x (step x))
    (hstep_ok : ∀ x, OK x → OK (step x))
    (hchain : ∀ F : (α → Prop) → Prop,
      (∀ t, F t → OK t) →
      (∀ s t, F s → F t → Incl s t ∨ Incl t s) →
      OK (Union F))
    {x : α → Prop} (hx : Stage step x) : OK x := by
  induction hx with
  | next z _ ih => exact hstep_ok z ih
  | union F hF ih =>
      exact hchain F ih (fun s t hs ht => stage_comparable hstep (hF s hs) (hF t ht))

private theorem exists_step {α : Type u} (OK : (α → Prop) → Prop) (p : α → Prop) :
    ∃ q : α → Prop,
      (OK q ∧ Incl p q ∧ ¬ Incl q p) ∨
      (q = p ∧ ¬ ∃ r, OK r ∧ Incl p r ∧ ¬ Incl r p) :=
  match Classical.em (∃ r, OK r ∧ Incl p r ∧ ¬ Incl r p) with
  | Or.inl ⟨r, hr⟩ => ⟨r, Or.inl hr⟩
  | Or.inr hno => ⟨p, Or.inr ⟨rfl, hno⟩⟩

private theorem zorn_pred {α : Type u} (OK : (α → Prop) → Prop)
    (hchain : ∀ F : (α → Prop) → Prop,
      (∀ t, F t → OK t) →
      (∀ s t, F s → F t → Incl s t ∨ Incl t s) →
      OK (Union F)) :
    ∃ m : α → Prop, OK m ∧ ∀ q, OK q → Incl m q → Incl q m := by
  let step : (α → Prop) → (α → Prop) := fun p => Classical.choose (exists_step OK p)
  have hspec : ∀ x,
      (OK (step x) ∧ Incl x (step x) ∧ ¬ Incl (step x) x) ∨
      (step x = x ∧ ¬ ∃ r, OK r ∧ Incl x r ∧ ¬ Incl r x) :=
    fun x => Classical.choose_spec (exists_step OK x)
  have hstep : ∀ x, Incl x (step x) := fun x =>
    match hspec x with
    | Or.inl ⟨_, hinc, _⟩ => hinc
    | Or.inr ⟨hEq, _⟩ => by rw [hEq]; exact incl_refl x
  have hstep_ok : ∀ x, OK x → OK (step x) := fun x hx =>
    match hspec x with
    | Or.inl ⟨hok, _, _⟩ => hok
    | Or.inr ⟨hEq, _⟩ => by rw [hEq]; exact hx
  let M : α → Prop := Union (Stage step)
  have hM_stage : Stage step M := Stage.union (Stage step) (fun _ ht => ht)
  have hM_ok : OK M := stage_ok hstep hstep_ok hchain hM_stage
  have hstepM_in_M : Incl (step M) M := fun a ha => ⟨step M, Stage.next M hM_stage, ha⟩
  refine ⟨M, hM_ok, fun q hq hMq => Classical.byContradiction fun hnqM => ?_⟩
  match hspec M with
  | Or.inl ⟨_, _, hnot⟩ => exact hnot hstepM_in_M
  | Or.inr ⟨_, hno⟩ => exact hno ⟨q, hq, hMq, hnqM⟩

private theorem list_in_chain_union {α : Type u} {F : (α → Prop) → Prop}
    (hchain : ∀ s t, F s → F t → Incl s t ∨ Incl t s) :
    ∀ (ps : List α), (∀ a, a ∈ ps → Union F a) →
      ps = [] ∨ ∃ t, F t ∧ ∀ a, a ∈ ps → t a
  | [], _ => Or.inl rfl
  | x :: tl, h => by
      have hx : Union F x := h x (List.mem_cons.mpr (Or.inl rfl))
      have htl : ∀ a, a ∈ tl → Union F a :=
        fun a ha => h a (List.mem_cons.mpr (Or.inr ha))
      match list_in_chain_union hchain tl htl with
      | Or.inl hnil =>
          match hx with
          | ⟨t, ht, htx⟩ =>
              exact Or.inr ⟨t, ht, fun a ha =>
                match List.mem_cons.mp ha with
                | Or.inl hax => by rw [hax]; exact htx
                | Or.inr hatl => by rw [hnil] at hatl; cases hatl⟩
      | Or.inr ⟨t2, ht2, htl2⟩ =>
          match hx with
          | ⟨t1, ht1, htx1⟩ =>
              match hchain t1 t2 ht1 ht2 with
              | Or.inl h12 =>
                  exact Or.inr ⟨t2, ht2, fun a ha =>
                    match List.mem_cons.mp ha with
                    | Or.inl hax => by rw [hax]; exact h12 x htx1
                    | Or.inr hatl => htl2 a hatl⟩
              | Or.inr h21 =>
                  exact Or.inr ⟨t1, ht1, fun a ha =>
                    match List.mem_cons.mp ha with
                    | Or.inl hax => by rw [hax]; exact htx1
                    | Or.inr hatl => h21 a (htl2 a hatl)⟩

private theorem split_insert_list {α : Type u} {m : α → Prop} {x : α}
    (ps : List α) (h : ∀ a, a ∈ ps → a = x ∨ m a) :
    ∃ ps' : List α, (∀ a, a ∈ ps' → m a) ∧ ∀ a, a ∈ ps → a = x ∨ a ∈ ps' :=
  open Classical in
  ⟨ps.filter (fun a => decide (m a)),
    fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2,
    fun a ha =>
      match h a ha with
      | Or.inl hax => Or.inl hax
      | Or.inr hma => Or.inr (List.mem_filter.mpr ⟨ha, decide_eq_true hma⟩)⟩

private theorem exists_graph_list {I : Type u} {V : Type v} (f : I → V) (m : I × V → Prop)
    (hf : ∀ i, m (i, f i)) (iset : List I) :
    ∃ ps : List (I × V),
      (∀ iv, iv ∈ ps → m iv) ∧ ∀ i, i ∈ iset → (i, f i) ∈ ps := by
  refine ⟨iset.map (fun i => (i, f i)), ?_, fun i hi => List.mem_map.mpr ⟨i, hi, rfl⟩⟩
  intro iv hiv
  have ⟨i, _, hi⟩ := List.mem_map.mp hiv
  rw [← hi]
  exact hf i

private abbrev FinSat {I : Type u} {V : Type v} {K : Type w}
    (dom : I → List V) (rule : K → (I → V) → Prop)
    (xs : List I) (ks : List K) (ps : List (I × V)) (f : I → V) : Prop :=
  (∀ i, i ∈ xs → f i ∈ dom i) ∧
  (∀ k, k ∈ ks → rule k f) ∧
  (∀ iv, iv ∈ ps → f iv.1 = iv.2)

private abbrev PinOK {I : Type u} {V : Type v} {K : Type w}
    (dom : I → List V) (rule : K → (I → V) → Prop)
    (p : I × V → Prop) : Prop :=
  ∀ (xs : List I) (ks : List K) (ps : List (I × V)),
    (∀ iv, iv ∈ ps → p iv) → ∃ f : I → V, FinSat dom rule xs ks ps f

private theorem pin_from_list {I : Type u} {V : Type v} {K : Type w}
    (dom : I → List V) (rule : K → (I → V) → Prop)
    (m : I × V → Prop)
    (hm_insert : ∀ iv : I × V, PinOK dom rule (fun a => a = iv ∨ m a) → m iv)
    (i : I) :
    ∀ (l : List V),
      (∀ (xs : List I) (ks : List K) (ps : List (I × V)),
        (∀ iv, iv ∈ ps → m iv) →
        ∃ f : I → V, FinSat dom rule xs ks ps f ∧ f i ∈ l) →
      ∃ v : V, v ∈ l ∧ m (i, v)
  | [], hl => by
      have ⟨_, _, hmem⟩ := hl [] [] [] (fun _ h => by cases h)
      cases hmem
  | v :: tl, hl =>
      match Classical.em (PinOK dom rule (fun a => a = (i, v) ∨ m a)) with
      | Or.inl hok =>
          ⟨v, List.mem_cons.mpr (Or.inl rfl), hm_insert (i, v) hok⟩
      | Or.inr hnok => by
          have htl : ∀ (xs : List I) (ks : List K) (ps : List (I × V)),
              (∀ iv, iv ∈ ps → m iv) →
              ∃ f : I → V, FinSat dom rule xs ks ps f ∧ f i ∈ tl := by
            intro xs ks ps hps
            exact Classical.byContradiction fun hno =>
              hnok fun xs1 ks1 ps1 hps1 =>
                match split_insert_list ps1 hps1 with
                | ⟨ps1', hps1', hcov⟩ =>
                    have hps_both : ∀ iv, iv ∈ ps ++ ps1' → m iv := fun iv hiv =>
                      match List.mem_append.mp hiv with
                      | Or.inl h1 => hps iv h1
                      | Or.inr h2 => hps1' iv h2
                    match hl (xs ++ xs1) (ks ++ ks1) (ps ++ ps1') hps_both with
                    | ⟨f, ⟨hdom, hrule, hpin⟩, hfi⟩ =>
                        match List.mem_cons.mp hfi with
                        | Or.inl hfiv =>
                            ⟨f,
                              fun j hj => hdom j (List.mem_append.mpr (Or.inr hj)),
                              fun k hk => hrule k (List.mem_append.mpr (Or.inr hk)),
                              fun iv hiv =>
                                match hcov iv hiv with
                                | Or.inl heq => by rw [heq]; exact hfiv
                                | Or.inr hmem => hpin iv (List.mem_append.mpr (Or.inr hmem))⟩
                        | Or.inr hfitl =>
                            False.elim (hno ⟨f,
                              ⟨fun j hj => hdom j (List.mem_append.mpr (Or.inl hj)),
                               fun k hk => hrule k (List.mem_append.mpr (Or.inl hk)),
                               fun iv hiv => hpin iv (List.mem_append.mpr (Or.inl hiv))⟩,
                              hfitl⟩)
          match pin_from_list dom rule m hm_insert i tl htl with
          | ⟨w, hw, hmw⟩ => exact ⟨w, List.mem_cons.mpr (Or.inr hw), hmw⟩

/-- Compactness for simultaneous assignments: given finite candidate lists `dom i`,
if every rule `k` depends only on finitely many positions (`locality`) and every
finite list of positions and rules admits a joint assignment respecting `dom`
(`finite`), then a global simultaneous assignment exists. -/
theorem compact_assignments {I : Type u} {V : Type v} {K : Type w}
    (dom : I → List V) (rule : K → (I → V) → Prop)
    (locality : ∀ k, ∃ iset : List I, ∀ f g : I → V, (∀ i, i ∈ iset → f i = g i) → rule k f → rule k g)
    (finite : ∀ (xs : List I) (ks : List K), ∃ f : I → V, (∀ i, i ∈ xs → f i ∈ dom i) ∧ ∀ k, k ∈ ks → rule k f) :
    ∃ f : I → V, (∀ i, f i ∈ dom i) ∧ ∀ k, rule k f := by
  have hchain_ok : ∀ F : (I × V → Prop) → Prop,
      (∀ t, F t → PinOK dom rule t) →
      (∀ s t, F s → F t → Incl s t ∨ Incl t s) →
      PinOK dom rule (Union F) := by
    intro F hFok hFchain xs ks ps hps
    match list_in_chain_union hFchain ps hps with
    | Or.inl hnil =>
        have ⟨f, hdom, hrule⟩ := finite xs ks
        exact ⟨f, hdom, hrule, fun iv hiv => by rw [hnil] at hiv; cases hiv⟩
    | Or.inr ⟨t, ht, hpt⟩ =>
        exact hFok t ht xs ks ps hpt
  have ⟨m, hm_ok, hm_max⟩ := zorn_pred (PinOK dom rule) hchain_ok
  have hm_insert : ∀ iv : I × V, PinOK dom rule (fun a => a = iv ∨ m a) → m iv :=
    fun iv hok => hm_max (fun a => a = iv ∨ m a) hok (fun _ h => Or.inr h) iv (Or.inl rfl)
  have hcover : ∀ i : I, ∃ v : V, v ∈ dom i ∧ m (i, v) := by
    intro i
    apply pin_from_list dom rule m hm_insert i (dom i)
    intro xs ks ps hps
    have ⟨f, hdom, hrule, hpin⟩ := hm_ok (i :: xs) ks ps hps
    exact ⟨f,
      ⟨fun j hj => hdom j (List.mem_cons.mpr (Or.inr hj)), hrule, hpin⟩,
      hdom i (List.mem_cons.mpr (Or.inl rfl))⟩
  let f : I → V := fun i => Classical.choose (hcover i)
  have hf_dom : ∀ i, f i ∈ dom i := fun i => (Classical.choose_spec (hcover i)).1
  have hf_m : ∀ i, m (i, f i) := fun i => (Classical.choose_spec (hcover i)).2
  exact ⟨f, hf_dom, fun k => by
    have ⟨iset, hloc⟩ := locality k
    have ⟨ps, hps_m, hps_mem⟩ := exists_graph_list f m hf_m iset
    have ⟨g, _, hg_rule, hg_pin⟩ := hm_ok [] [k] ps hps_m
    exact hloc g f
      (fun i hi => hg_pin (i, f i) (hps_mem i hi))
      (hg_rule k (List.mem_cons.mpr (Or.inl rfl)))⟩

end Intrinsic.Formation
