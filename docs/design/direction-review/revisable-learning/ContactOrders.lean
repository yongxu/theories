import InstantContact
import Intersection

set_option autoImplicit false

/-!
Two-graph actual-delivery cover for `InstantContact` and the two independent boundaries
of `ProcessOrder`'s general single-net criterion.

Scope note:
Sections 2–3 establish an exact two-graph cover specifically for the three-site `InstantContact`
process (`instant roster` from `init`) under fixed site-event identities (`Site`, each occurring
at most once). This is a minimal positive construction for that counterexample, not a general
claim that arbitrary processes or the world always decompose into two causal orders.

Contents:
1. Generic once-per-event graph acceptance (`Fits`, `Linearizes`) over any `(dom, prec)`,
   proved equivalent to linearizing a downward-closed subset (`linearizes_iff_nodup_downClosed`),
   with a rooted-star decomposition (`starNet`, `linearizes_starNet_iff`) and a general
   single-graph obstruction (`linearizes_uij_of_ui_iuj`).
2. Exact two-graph cover of `InstantContact`:
   - Graph 1 (`deliverNet` on all sites): `i ≺ u`, `i ≺ j`, with `u` and `j` spacelike;
     here `i ≺ u` is not material transfer (`u` is already enabled at `init` and receives
     nothing from `i`), but preserves `i`'s opportunity to deliver to `j` before `u` displaces `i`.
   - Graph 2 (`displaceNet` on `{u, i}`): `u ≺ i`, with `j` excluded.
   Every legal finite trace (including `[]` and every prefix) is linearized by one of the two
   graphs, their only overlap is `[]`, and no single `(dom, prec)` on `Site` accepts the same
   language (`no_single_graph`, `no_single_causalEventNet`).
3. Separation by actual delivery when `i` fires: splitting any legal trace at `i` into its
   pre-state `mid` and post-state `post`, the trace belongs to Graph 1 iff `i` actually sends
   a grain to `j` at `mid` (`0 < sentAt roster mid .i .j`), and to Graph 2 iff it sends none
   (`sentAt roster mid .i .j = 0`), with `post.stock .j = mid.stock .j + sentAt roster mid .i .j`.
4. Independence of the two conditions in `ProcessOrder.exists_localOrder_frontier_net_iff`:
   - `InstantContact` satisfies `MeetClosed` and refutes `Persistent` (no `Frontier` net).
   - `lineLaw` on `2, 1, 2` (`Release.Grid.twoSources`) satisfies `Persistent` and refutes
     `MeetClosed` (no `Frontier` net).
-/

namespace Redistribution.ContactOrders
open Dao.Core.Unfolding Dao.Core.CausalPosetAndFeedback
open Redistribution Redistribution.MovingContact Redistribution.ContactChange
open Redistribution.InstantContact

/-! ## 1. Generic once-per-event graph acceptance and rooted-star decomposition -/

section GenericGraph
variable {V : Type}

/-- Step-by-step prefix acceptance for a once-per-event graph `(dom, prec)`:
each next event `a` must lie in `dom`, not yet appear in `seen`, and have every
`prec`-predecessor already in `seen`. -/
def Fits (dom : V → Prop) (prec : V → V → Prop) : List V → List V → Prop
  | _, [] => True
  | seen, a :: rest =>
      dom a ∧ a ∉ seen ∧ (∀ b, prec b a → b ∈ seen) ∧ Fits dom prec (a :: seen) rest

/-- `w` is a linearization of a downward-closed subset of `(dom, prec)`. -/
def Linearizes (dom : V → Prop) (prec : V → V → Prop) (w : List V) : Prop :=
  Fits dom prec [] w

theorem fits_iff {dom : V → Prop} {prec : V → V → Prop} (seen w : List V) :
    Fits dom prec seen w ↔
      w.Nodup ∧
      (∀ a ∈ w, dom a ∧ a ∉ seen) ∧
      (∀ pre suf a, w = pre ++ a :: suf → ∀ b, prec b a → b ∈ pre ∨ b ∈ seen) := by
  induction w generalizing seen with
  | nil =>
    refine ⟨fun _ => ⟨List.nodup_nil, (fun _ h => nomatch h), ?_⟩, fun _ => trivial⟩
    intro pre suf a h
    cases pre <;> cases h
  | cons x xs ih =>
    simp only [Fits, ih (x :: seen)]
    constructor
    · rintro ⟨hdx, hnx, hpx, hnd, hmem, hsplit⟩
      have hxnot : x ∉ xs := fun hx => (hmem x hx).2 (List.mem_cons_self)
      refine ⟨List.nodup_cons.mpr ⟨hxnot, hnd⟩, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨hdx, hnx⟩
        · exact ⟨(hmem a ha').1, fun hs => (hmem a ha').2 (List.mem_cons_of_mem x hs)⟩
      · intro pre suf a heq b hba
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, _⟩ := heq
          exact Or.inr (hpx b hba)
        | cons y pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, hxs⟩ := heq
          rcases hsplit pre' suf a hxs b hba with hp | hs
          · exact Or.inl (List.mem_cons_of_mem x hp)
          · rcases List.mem_cons.mp hs with rfl | hs'
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hs'
    · rintro ⟨hnd, hmem, hsplit⟩
      obtain ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨hdx, hnx⟩ := hmem x List.mem_cons_self
      refine ⟨hdx, hnx, ?_, hnd', ?_, ?_⟩
      · intro b hbx
        rcases hsplit [] xs x rfl b hbx with hp | hs
        · cases hp
        · exact hs
      · intro a ha
        obtain ⟨hda, hna⟩ := hmem a (List.mem_cons_of_mem x ha)
        refine ⟨hda, fun hxs => ?_⟩
        rcases List.mem_cons.mp hxs with rfl | h'
        · exact hxnot ha
        · exact hna h'
      · intro pre suf a hxs b hba
        rcases hsplit (x :: pre) suf a (by simp [hxs]) b hba with hp | hs
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hp'
        · exact Or.inr (List.mem_cons_of_mem x hs)

/-- `Linearizes dom prec w` holds iff `w` has no duplicates, stays in `dom`, and places
every `prec`-predecessor of each occurring event strictly earlier in `w`. -/
theorem linearizes_iff_nodup_downClosed {dom : V → Prop} {prec : V → V → Prop} (w : List V) :
    Linearizes dom prec w ↔
      w.Nodup ∧
      (∀ a ∈ w, dom a) ∧
      (∀ pre suf a, w = pre ++ a :: suf → ∀ b, prec b a → b ∈ pre) := by
  rw [Linearizes, fits_iff]
  constructor
  · rintro ⟨hnd, hmem, hsplit⟩
    refine ⟨hnd, fun a ha => (hmem a ha).1, fun pre suf a h b hba => ?_⟩
    rcases hsplit pre suf a h b hba with hp | hs
    · exact hp
    · cases hs
  · rintro ⟨hnd, hmem, hsplit⟩
    exact ⟨hnd, fun a ha => ⟨hmem a ha, List.not_mem_nil⟩,
      fun pre suf a h b hba => Or.inl (hsplit pre suf a h b hba)⟩

theorem linearizes_prefix {dom : V → Prop} {prec : V → V → Prop} {pre suf : List V}
    (h : Linearizes dom prec (pre ++ suf)) : Linearizes dom prec pre := by
  rw [linearizes_iff_nodup_downClosed] at h ⊢
  obtain ⟨hnd, hmem, hsplit⟩ := h
  refine ⟨hnd.sublist (List.sublist_append_left pre suf),
    fun a ha => hmem a (List.mem_append_left suf ha),
    fun p₁ p₂ a hp b hba => hsplit p₁ (p₂ ++ suf) a (by rw [hp]; simp [List.append_assoc]) b hba⟩

/-- Once every edge source is already in `seen`, the remaining graph is edgeless:
`Fits` reduces to `Nodup` inside `dom` and disjoint from `seen`. -/
theorem fits_of_edges_seen {dom : V → Prop} {prec : V → V → Prop} {seen w : List V}
    (hseen : ∀ x y, prec x y → x ∈ seen) :
    Fits dom prec seen w ↔ w.Nodup ∧ ∀ a ∈ w, dom a ∧ a ∉ seen := by
  rw [fits_iff]
  exact ⟨fun ⟨hnd, hmem, _⟩ => ⟨hnd, hmem⟩,
    fun ⟨hnd, hmem⟩ => ⟨hnd, hmem, fun _ _ _ _ b hba => Or.inr (hseen b _ hba)⟩⟩

/-- Rooted star `CausalEventNet`: root `r` strictly precedes every other event in `dom`,
and removing `r` leaves an edgeless graph. -/
def starNet (dom : V → Prop) (r : V) : CausalEventNet V where
  prec x y := x = r ∧ dom y ∧ y ≠ r
  precIrrefl _ h := h.2.2 h.1
  precTrans hab hbc := absurd hbc.1 hab.2.2

theorem linearizes_starNet_iff {dom : V → Prop} {r : V} (hr : dom r) (w : List V) :
    Linearizes dom (starNet dom r).prec w ↔
      w = [] ∨ ∃ rest, w = r :: rest ∧ rest.Nodup ∧ ∀ a ∈ rest, dom a ∧ a ≠ r := by
  cases w with
  | nil =>
    exact ⟨fun _ => Or.inl rfl, fun _ => trivial⟩
  | cons a rest =>
    constructor
    · rintro ⟨hda, _, hpa, hrest⟩
      have har : a = r := by
        cases Classical.em (a = r) with
        | inl h => exact h
        | inr hne => exact absurd (hpa r ⟨rfl, hda, hne⟩) List.not_mem_nil
      subst har
      have hseen : ∀ x y, (starNet dom a).prec x y → x ∈ [a] := fun _ _ h =>
        h.1 ▸ List.mem_cons_self
      obtain ⟨hnd, hmem⟩ := (fits_of_edges_seen hseen).mp hrest
      refine Or.inr ⟨rest, rfl, hnd, fun x hx => ?_⟩
      obtain ⟨hdx, hnx⟩ := hmem x hx
      exact ⟨hdx, fun h => hnx (h ▸ List.mem_cons_self)⟩
    · rintro (h | ⟨rest', heq, hnd, hmem⟩)
      · cases h
      · cases heq
        refine ⟨hr, List.not_mem_nil, fun _ h => absurd rfl h.2.2, ?_⟩
        have hseen : ∀ x y, (starNet dom r).prec x y → x ∈ [r] := fun _ _ h =>
          h.1 ▸ List.mem_cons_self
        refine (fits_of_edges_seen hseen).mpr ⟨hnd, fun x hx => ?_⟩
        obtain ⟨hdx, hnx⟩ := hmem x hx
        refine ⟨hdx, fun hm => ?_⟩
        rcases List.mem_cons.mp hm with h | h
        · exact hnx h
        · cases h

/-- General single-graph obstruction: any acceptance graph `(dom, prec)` that linearizes
both `[u, i]` and `[i, u, j]` must also linearize `[u, i, j]`, since `[u, i]` and `[i, u]`
have the exact same set of seen events. -/
theorem linearizes_uij_of_ui_iuj {dom : V → Prop} {prec : V → V → Prop} {u i j : V}
    (hui : Linearizes dom prec [u, i]) (hiuj : Linearizes dom prec [i, u, j]) :
    Linearizes dom prec [u, i, j] := by
  rcases hui with ⟨hdu, hnu, hpu, hdi, hni, hpi, _⟩
  rcases hiuj with ⟨_, _, _, _, _, _, hdj, hnj, hpj, _⟩
  refine ⟨hdu, hnu, hpu, hdi, hni, hpi, hdj, ?_, ?_, trivial⟩
  · intro hm
    apply hnj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    exact hm.symm
  · intro b hbj
    have hm := hpj b hbj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    exact hm.symm

end GenericGraph

/-! ## 2. Exact two-graph cover and single-graph impossibility for `InstantContact` -/

/-- Graph 1 domain: all three sites `{u, i, j}`. -/
def deliverDom : Site → Prop := fun _ => True

/-- Graph 1 (`deliverNet`): `i ≺ u` and `i ≺ j`, with `u` and `j` incomparable. -/
def deliverNet : CausalEventNet Site := starNet deliverDom .i

/-- Graph 2 domain: `{u, i}` (`j` cannot occur once `u` displaces `i`). -/
def displaceDom : Site → Prop := fun p => p ≠ .j

/-- Graph 2 (`displaceNet`): `u ≺ i`, without `j`. -/
def displaceNet : CausalEventNet Site := starNet displaceDom .u

theorem deliverNet_prec_iff (x y : Site) :
    deliverNet.prec x y ↔ x = .i ∧ (y = .u ∨ y = .j) := by
  simp only [deliverNet, starNet, deliverDom, true_and]
  cases y <;> simp

theorem deliverNet_spacelike_uj : Spacelike deliverNet .u .j := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [deliverNet_prec_iff]

theorem displaceNet_prec_iff (x y : Site) :
    displaceNet.prec x y ↔ x = .u ∧ y = .i := by
  simp only [displaceNet, starNet, displaceDom]
  cases y <;> simp

private theorem nodup_ne_i_iff (rest : List Site) :
    (rest.Nodup ∧ ∀ a ∈ rest, a ≠ .i) ↔
      rest = [] ∨ rest = [.u] ∨ rest = [.j] ∨ rest = [.u, .j] ∨ rest = [.j, .u] := by
  constructor
  · rintro ⟨hnd, hall⟩
    cases rest with
    | nil => exact Or.inl rfl
    | cons a l1 =>
      obtain ⟨ha1, hnd1⟩ := List.nodup_cons.mp hnd
      have ha : a = .u ∨ a = .j := by
        have h := hall a List.mem_cons_self; cases a <;> simp at h ⊢
      cases l1 with
      | nil =>
        rcases ha with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      | cons b l2 =>
        obtain ⟨hb2, _⟩ := List.nodup_cons.mp hnd1
        have hb : b = .u ∨ b = .j := by
          have h := hall b (List.mem_cons_of_mem a List.mem_cons_self); cases b <;> simp at h ⊢
        have hab : a ≠ b := fun h => ha1 (h ▸ List.mem_cons_self)
        cases l2 with
        | nil =>
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact absurd rfl hab
        | cons c _ =>
          have hc := hall c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
          have hac : a ≠ c := fun h => ha1 (List.mem_cons_of_mem b (h ▸ List.mem_cons_self))
          have hbc : b ≠ c := fun h => hb2 (h ▸ List.mem_cons_self)
          cases a <;> cases b <;> cases c <;> simp at ha hb hc hab hac hbc
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨by decide, fun a ha => by cases a <;> simp at ha ⊢⟩

private theorem nodup_eq_i_iff (rest : List Site) :
    (rest.Nodup ∧ ∀ a ∈ rest, a ≠ .j ∧ a ≠ .u) ↔ rest = [] ∨ rest = [.i] := by
  constructor
  · rintro ⟨hnd, hall⟩
    cases rest with
    | nil => exact Or.inl rfl
    | cons a l1 =>
      obtain ⟨ha1, _⟩ := List.nodup_cons.mp hnd
      have ha : a = .i := by
        have h := hall a List.mem_cons_self; cases a <;> simp at h ⊢
      subst ha
      cases l1 with
      | nil => exact Or.inr rfl
      | cons b _ =>
        have hb : b = .i := by
          have h := hall b (List.mem_cons_of_mem Site.i List.mem_cons_self); cases b <;> simp at h ⊢
        exact absurd (hb ▸ List.mem_cons_self) ha1
  · rintro (rfl | rfl)
    · exact ⟨List.nodup_nil, fun _ h => by cases h⟩
    · exact ⟨by decide, fun a ha => by simp at ha; subst ha; decide⟩

theorem linearizes_deliverNet_iff (w : List Site) :
    Linearizes deliverDom deliverNet.prec w ↔
      w = [] ∨ w = [.i] ∨ w = [.i, .u] ∨ w = [.i, .j] ∨ w = [.i, .u, .j] ∨ w = [.i, .j, .u] := by
  rw [deliverNet, linearizes_starNet_iff trivial]
  simp only [deliverDom, true_and, nodup_ne_i_iff]
  constructor
  · rintro (rfl | ⟨rest, rfl, rfl | rfl | rfl | rfl | rfl⟩) <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨[], rfl, Or.inl rfl⟩
    · exact Or.inr ⟨[.u], rfl, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨[.j], rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact Or.inr ⟨[.u, .j], rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact Or.inr ⟨[.j, .u], rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem linearizes_displaceNet_iff (w : List Site) :
    Linearizes displaceDom displaceNet.prec w ↔ w = [] ∨ w = [.u] ∨ w = [.u, .i] := by
  rw [displaceNet, linearizes_starNet_iff (show displaceDom .u by simp [displaceDom])]
  simp only [displaceDom, nodup_eq_i_iff]
  constructor
  · rintro (rfl | ⟨rest, rfl, rfl | rfl⟩) <;> simp
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨[], rfl, Or.inl rfl⟩
    · exact Or.inr ⟨[.i], rfl, Or.inr rfl⟩

/-- Exact two-graph cover of `InstantContact`: a finite site word `w` (including `[]` and
every prefix) is a legal trace of `instant roster` from `init` iff it linearizes a
downward-closed subset of `deliverNet` or `displaceNet`. -/
theorem feasible_iff_two_graphs (w : List Site) :
    Feasible (instant roster) init w ↔
      Linearizes deliverDom deliverNet.prec w ∨ Linearizes displaceDom displaceNet.prec w := by
  rw [linearizes_deliverNet_iff, linearizes_displaceNet_iff]
  constructor
  · rintro ⟨t, hw⟩
    rcases (InstantContact.trace_iff w t).mp hw with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp
  · rintro ((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
    · exact ⟨init, .nil _⟩
    · exact ⟨sI, trace_i⟩
    · exact ⟨sIU, trace_iu⟩
    · exact ⟨sIJ, trace_ij⟩
    · exact ⟨sIUJ, trace_iuj⟩
    · exact ⟨sIJU, trace_iju⟩
    · exact ⟨init, .nil _⟩
    · exact ⟨sU, trace_u⟩
    · exact ⟨sUI, trace_ui⟩

theorem two_graphs_overlap_iff_nil (w : List Site) :
    (Linearizes deliverDom deliverNet.prec w ∧ Linearizes displaceDom displaceNet.prec w) ↔
      w = [] := by
  rw [linearizes_deliverNet_iff, linearizes_displaceNet_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h2 with rfl | rfl | rfl
    · rfl
    · simp at h1
    · simp at h1
  · rintro rfl; simp

/-- Under fixed site-event identities (`Site`), no single acceptance graph `(dom, prec)`
generates all and only the legal traces of `instant roster` from `init`. -/
theorem no_single_graph :
    ¬ ∃ (dom : Site → Prop) (prec : Site → Site → Prop),
      ∀ w, Feasible (instant roster) init w ↔ Linearizes dom prec w := by
  rintro ⟨dom, prec, hiff⟩
  exact not_feasible_uij ((hiff [.u, .i, .j]).mpr
    (linearizes_uij_of_ui_iuj
      ((hiff [.u, .i]).mp ⟨sUI, trace_ui⟩)
      ((hiff [.i, .u, .j]).mp ⟨sIUJ, trace_iuj⟩)))

theorem no_single_causalEventNet :
    ¬ ∃ (dom : Site → Prop) (net : CausalEventNet Site),
      ∀ w, Feasible (instant roster) init w ↔ Linearizes dom net.prec w :=
  fun ⟨dom, net, h⟩ => no_single_graph ⟨dom, net.prec, h⟩

/-! ## 3. Separating the two graphs by actual delivery when `i` fires -/

/-- Number of grains that `p` sends to `q` when `p` fires at state `st`. -/
def sentAt {V : Type} [DecidableEq V] (roster : List V) (st : State V) (p q : V) : Nat :=
  ((contactLaw roster st.pos).send p).count q

/-- Any legal trace containing action `a` splits at an actual step `mid -a-> post`. -/
theorem trace_split_of_mem {S A : Type} {proc : Process S A} {s t : S} {w : List A} {a : A}
    (hw : Trace proc s w t) (hmem : a ∈ w) :
    ∃ pre suf mid post,
      w = pre ++ a :: suf ∧
      Trace proc s pre mid ∧
      proc.step mid a post ∧
      Trace proc post suf t := by
  induction hw with
  | nil => cases hmem
  | cons hstep hrest ih =>
    cases hmem with
    | head => exact ⟨[], _, _, _, rfl, .nil _, hstep, hrest⟩
    | tail _ hmem' =>
      obtain ⟨pre, suf, mid, post, rfl, hpre, hst, hsuf⟩ := ih hmem'
      exact ⟨_ :: pre, suf, mid, post, rfl, .cons hstep hpre, hst, hsuf⟩

/-- Stock accounting at any non-firing site `q ≠ p` across a single `instant` release of `p`. -/
theorem step_instant_stock_of_ne {V : Type} [DecidableEq V] {roster : List V}
    {mid post : State V} {p q : V} (hne : q ≠ p)
    (hstep : (instant roster).step mid p post) :
    post.stock q = mid.stock q + (sentAt roster mid p q : Int) := by
  rcases hstep with ⟨_, rfl⟩
  simp [stepWith, fire, sentAt, hne]

/-- In Graph 1 (`deliverNet`), `i ≺ u` is not material transfer: `u` is already enabled at
`init`, `i` delivers nothing to `u`, and firing `i` leaves `u`'s stock and position unchanged.
The edge exists because `i` must fire before `u` pushes `i` out of contact with `j`. -/
theorem deliver_i_to_u_not_material_transfer :
    deliverNet.prec .i .u ∧
    Enabled (instant roster) init .u ∧
    sentAt roster init .i .u = 0 ∧
    sI.stock .u = init.stock .u ∧
    sI.pos .u = init.pos .u := by
  refine ⟨(deliverNet_prec_iff .i .u).mpr ⟨rfl, Or.inl rfl⟩,
    ⟨sU, traceSingletonIff.mp trace_u⟩,
    by decide, by decide, by decide⟩

private theorem sentAt_init_ij : sentAt roster init .i .j = 1 := by decide

private theorem sentAt_sU_ij : sentAt roster sU .i .j = 0 := by
  simp [sentAt, after_u_contact_lost.2.2]

private theorem trace_eq_init_of_nil {t : State Site} (h : Trace (instant roster) init [] t) :
    t = init :=
  (traceNilIff.mp h).symm

private theorem trace_eq_sU_of_u {t : State Site} (h : Trace (instant roster) init [.u] t) :
    t = sU := by
  rcases (InstantContact.trace_iff [.u] t).mp h with
    ⟨hw, _⟩ | ⟨_, ht⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ |
    ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩
  all_goals first | exact ht | cases hw

private theorem eq_nil_of_append_cons_eq_cons {α : Type} {pre suf tail : List α} {a : α}
    (heq : pre ++ a :: suf = a :: tail) (hnot : a ∉ tail) : pre = [] := by
  cases pre with
  | nil => rfl
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at heq
    exact absurd (heq.2 ▸ List.mem_append_right xs List.mem_cons_self) hnot

/-- Actual-delivery distinction at any split of a legal trace where `i` fires:
the trace lies in Graph 1 (`deliverNet`) iff `i` actually sends a grain to `j` at its
pre-state `mid`, and lies in Graph 2 (`displaceNet`) iff `i` sends nothing to `j` at `mid`. -/
theorem branch_iff_delivery_at_split {pre suf : List Site} {mid post t : State Site}
    (hpre : Trace (instant roster) init pre mid)
    (hstep : (instant roster).step mid .i post)
    (hsuf : Trace (instant roster) post suf t) :
    (Linearizes deliverDom deliverNet.prec (pre ++ .i :: suf) ↔ 0 < sentAt roster mid .i .j) ∧
    (Linearizes displaceDom displaceNet.prec (pre ++ .i :: suf) ↔ sentAt roster mid .i .j = 0) ∧
    (post.stock .j = mid.stock .j + (sentAt roster mid .i .j : Int)) := by
  have hw : Trace (instant roster) init (pre ++ .i :: suf) t :=
    traceAppendIff.mpr ⟨mid, hpre, .cons hstep hsuf⟩
  have hcov := (feasible_iff_two_graphs (pre ++ .i :: suf)).mp ⟨t, hw⟩
  have h1_sent : Linearizes deliverDom deliverNet.prec (pre ++ .i :: suf) →
      sentAt roster mid .i .j = 1 := by
    intro h1
    rcases (linearizes_starNet_iff (dom := deliverDom) (r := .i) trivial _).mp h1 with
      h | ⟨rest, heq, _, hall⟩
    · cases pre <;> cases h
    · have hnot : .i ∉ rest := fun hm => (hall .i hm).2 rfl
      have hpre_nil : pre = [] := eq_nil_of_append_cons_eq_cons heq hnot
      subst hpre_nil
      rw [trace_eq_init_of_nil hpre]
      exact sentAt_init_ij
  have h2_sent : Linearizes displaceDom displaceNet.prec (pre ++ .i :: suf) →
      sentAt roster mid .i .j = 0 := by
    intro h2
    rcases (linearizes_displaceNet_iff _).mp h2 with h | h | h
    · cases pre <;> cases h
    · have hmem : .i ∈ ([.u] : List Site) := h ▸ List.mem_append_right pre List.mem_cons_self
      simp at hmem
    · have hpre_u : pre = [.u] := by
        cases pre with
        | nil => cases h
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h'⟩ := h
          cases xs with
          | nil => rfl
          | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at h'
            have hlen := congrArg List.length h'.2
            simp at hlen
      subst hpre_u
      rw [trace_eq_sU_of_u hpre]
      exact sentAt_sU_ij
  refine ⟨⟨fun h1 => by rw [h1_sent h1]; decide, fun hpos => ?_⟩,
    ⟨h2_sent, fun hzero => ?_⟩,
    step_instant_stock_of_ne (by decide) hstep⟩
  · rcases hcov with h1 | h2
    · exact h1
    · exfalso; have := h2_sent h2; omega
  · rcases hcov with h1 | h2
    · exfalso; have := h1_sent h1; omega
    · exact h2

/-- Whenever `i` occurs in a legal trace of `instant roster` from `init`, splitting at `i`'s
firing yields a pre-state `mid` and post-state `post` whose actual delivery to `j`
distinguishes Graph 1 from Graph 2. -/
theorem branch_of_actual_delivery {w : List Site} {t : State Site}
    (hw : Trace (instant roster) init w t) (hi : .i ∈ w) :
    ∃ pre suf mid post,
      w = pre ++ .i :: suf ∧
      Trace (instant roster) init pre mid ∧
      (instant roster).step mid .i post ∧
      Trace (instant roster) post suf t ∧
      (Linearizes deliverDom deliverNet.prec w ↔ 0 < sentAt roster mid .i .j) ∧
      (Linearizes displaceDom displaceNet.prec w ↔ sentAt roster mid .i .j = 0) ∧
      (post.stock .j = mid.stock .j + (sentAt roster mid .i .j : Int)) := by
  obtain ⟨pre, suf, mid, post, rfl, hpre, hstep, hsuf⟩ := trace_split_of_mem hw hi
  obtain ⟨h1, h2, hstk⟩ := branch_iff_delivery_at_split hpre hstep hsuf
  exact ⟨pre, suf, mid, post, rfl, hpre, hstep, hsuf, h1, h2, hstk⟩

/-! ## 4. Independent boundaries of `ProcessOrder`'s single-net criterion -/

/-- Boundary 1 (`InstantContact`): reachable counts are `MeetClosed`, yet `Persistent` fails
(witnessed by `[i, u]` vs `[u, i]` at `j`). -/
theorem instant_meetClosed : ProcessOrder.MeetClosed (instant roster) init :=
  InstantContact.meetClosed

theorem instant_not_persistent : ¬ ProcessOrder.Persistent (instant roster) init :=
  fun hP => after_ui_not_enabled_j
    (hP [.i, .u] [.u, .i] sIU sUI .j trace_iu trace_ui
      (counts_ui_eq_iu .j).symm (fun p => Nat.le_of_eq (counts_ui_eq_iu p).symm)
      after_iu_enabled_j)

theorem instant_no_frontier (P : Site × Nat → Site × Nat → Prop) :
    ¬ ProcessOrder.Frontier (instant roster) init P :=
  fun hF => instant_not_persistent (ProcessOrder.frontier_imp_persistent hF)

theorem instant_no_frontier_net :
    ¬ ∃ net : CausalEventNet (Site × Nat),
      ProcessOrder.Frontier (instant roster) init net.prec :=
  fun ⟨net, hF⟩ => instant_no_frontier net.prec hF

/-- Boundary 2 (`lineLaw` on `2, 1, 2`): fixed redistribution is `Persistent`, yet
`MeetClosed` fails (witnessed by `[-1, 0]` and `[1, 0]`). -/
theorem twoSources_persistent :
    ProcessOrder.Persistent (process Line.lineLaw) Release.Grid.twoSources :=
  ProcessOrder.redistribution_persistent Line.lineLaw Release.Grid.twoSources

theorem twoSources_not_meetClosed :
    ¬ ProcessOrder.MeetClosed (process Line.lineLaw) Release.Grid.twoSources :=
  Line.twoSources_not_meetClosed

theorem twoSources_no_frontier (P : Int × Nat → Int × Nat → Prop) :
    ¬ ProcessOrder.Frontier (process Line.lineLaw) Release.Grid.twoSources P :=
  fun hF => twoSources_not_meetClosed (ProcessOrder.frontier_imp_meetClosed hF)

theorem twoSources_no_frontier_net :
    ¬ ∃ net : CausalEventNet (Int × Nat),
      ProcessOrder.Frontier (process Line.lineLaw) Release.Grid.twoSources net.prec :=
  fun ⟨net, hF⟩ => twoSources_no_frontier net.prec hF

/-- The two hypotheses (`Persistent` and `MeetClosed`) in
`ProcessOrder.exists_localOrder_frontier_net_iff` are logically independent, and dropping
either breaks the existence of a `Frontier` causal event net. -/
theorem criterion_boundaries_independent :
    (ProcessOrder.MeetClosed (instant roster) init ∧
     ¬ ProcessOrder.Persistent (instant roster) init ∧
     ¬ ∃ net : CausalEventNet (Site × Nat),
         ProcessOrder.Frontier (instant roster) init net.prec) ∧
    (ProcessOrder.Persistent (process Line.lineLaw) Release.Grid.twoSources ∧
     ¬ ProcessOrder.MeetClosed (process Line.lineLaw) Release.Grid.twoSources ∧
     ¬ ∃ net : CausalEventNet (Int × Nat),
         ProcessOrder.Frontier (process Line.lineLaw) Release.Grid.twoSources net.prec) :=
  ⟨⟨instant_meetClosed, instant_not_persistent, instant_no_frontier_net⟩,
   ⟨twoSources_persistent, twoSources_not_meetClosed, twoSources_no_frontier_net⟩⟩

end Redistribution.ContactOrders
