import Becoming.WholesLasting

/-!
# Applications of the lasting laws to a summed flow

The lasting-law examples call the existing law on the wholes' own flow
(`Flow.wholes`, `Web.wholesWith`), its premises given at the members and passed by
`WholesLasting.wholes_consuming_premises`, a closure, or the spine's passing lemmas.
`premises` packages balance and consumption over the stretch. With supported positive givers,
`unfed_iff` equates the two zero-gift premises on the designated condition.
-/

namespace Becoming

namespace WholesLastingChecks

open WhatLasts FiniteCycles WholesLasting

variable {F C D : Type}

/-- The balance and consumption premises over a stretch of `N` steps, every listed whole consuming:
The consuming members may change at each step of the stretch. -/
theorem premises [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d)) :
    (∀ d ∈ ws, ∀ k, k < N → (L.wholes q ws).BalancesOn (W.wholesWith q nd) [need d] (T + k)) ∧
    (∀ d ∈ ws, ∀ k, k < N → (W.wholesWith q nd).requires (T + k) d (need d) ∧
      d ∈ (L.wholes q ws).present (T + k) ∧ 0 < (L.wholes q ws).take (T + k) d (need d)) :=
  ⟨fun d hd k hk => (Flow.wholes_balancesOn_iff distinct (into k hk)).mpr (balances d hd k hk),
    fun d hd k hk => wholes_consuming_premises hd (consumes d hd k hk).1 (consumes d hd k hk).2⟩

/-- The representative at one step, with the original listed wholes. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) {g : F} {d : D} {c : C} (named : q g = d)
    (listed : d ∈ ws) (balances : L.BalancesOn W [c] t)
    (consumes : W.requires t g c ∧ g ∈ L.present t ∧ 0 < L.take t g c) :
    (L.wholes q ws).BalancesOn (W.wholesWith q nd) [c] t ∧
      ((W.wholesWith q nd).requires t d c ∧ d ∈ (L.wholes q ws).present t ∧
        0 < (L.wholes q ws).take t d c) :=
  ⟨(Flow.wholes_balancesOn_iff distinct into).mpr balances,
    wholes_consuming_premises listed ⟨g, named, consumes.1⟩ ⟨g, consumes.2.1, named, consumes.2.2⟩⟩

/-! ## Fed from within, the loop, the plural loop, supported givers -/

example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d))
    (beyond : ∀ d ∈ ws, W.level T (need d) < N) :
    ∀ d ∈ ws, GivenFromWithin (L.wholes q ws) ws (need d) T N ∧
      ∃ e, e ∈ ws ∧ Feeds (L.wholes q ws) (W.wholesWith q nd) e d :=
  have p := premises (nd := nd) distinct need into balances consumes
  members_given_from_within (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws) need
    (fun _ => N) Flow.wholes_fedClosed p.1 p.2 beyond

example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d))
    (beyond : ∀ d ∈ ws, W.level T (need d) < N) :
    ∀ d ∈ ws, ∃ e, PathIn ws (Feeds (L.wholes q ws) (W.wholesWith q nd)) e e ∧
      (L.wholes q ws).WithinFeeding (W.wholesWith q nd) d e :=
  have p := premises (nd := nd) distinct need into balances consumes
  lasting_composition_fed_from_a_loop (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws)
    need (fun _ => N) Flow.wholes_fedClosed p.1 p.2 beyond

/-- The plural loop, the members' premise being that no member of a whole taking part gives to the
whole's consumed condition. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d))
    (beyond : ∀ d ∈ ws, W.level T (need d) < N)
    (noReturn : ∀ d ∈ ws, ∀ k, k < N → ∀ g, g ∈ L.present (T + k) → q g = d →
      L.give (T + k) g (need d) = 0) :
    let edge := fun e d => e ≠ d ∧ Feeds (L.wholes q ws) (W.wholesWith q nd) e d
    ∀ d ∈ ws, ∃ e, PathIn ws edge e e ∧ PathIn ws edge e d :=
  have p := premises (nd := nd) distinct need into balances consumes
  lasting_composition_plural_loop (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws)
    need (fun _ => N) Flow.wholes_fedClosed p.1 p.2 beyond
    (fun d listed k below => Flow.wholes_give_eq_zero_iff.mpr (noReturn d listed k below))

/-- Supported givers: the one row of the fed section that reads a whole's need, through the wholes'
dependence under a reading bounded by an active requirer. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d))
    (beyond : ∀ d ∈ ws, W.level T (need d) < N) (acting : L.Acting W) (dependent : W.Dependent)
    (bounded : ∀ t d c, (W.wholesWith q nd).active t d → (W.wholesWith q nd).requires t d c →
      nd t d c = 0 ∨ ∃ f, W.active t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c) :
    ∀ d ∈ ws, ∃ k, k < N ∧ ∃ e, e ∈ ws ∧ e ∈ (L.wholes q ws).present (T + k) ∧
      0 < (L.wholes q ws).give (T + k) e (need d) ∧ (W.wholesWith q nd).Supported (T + k) e :=
  have p := premises (nd := nd) distinct need into balances consumes
  members_have_supported_givers (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws) need
    (fun _ => N) Flow.wholes_fedClosed p.1 p.2 beyond (Flow.wholes_acting acting)
    (Web.wholesWith_dependent dependent bounded)

/-! ## Stock bounds -/

/-- `list_stock_bound` over all the listed wholes: its `noGiving` then says that nothing taking part
gives, so it is `unfed_runs_down` (and `Flow.excess_bounded_at`) read at the wholes. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T n : Nat} {c : C} {d : D} (distinct : Distinct ws)
    (member : d ∈ ws) (into : ∀ k, k < n → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (requires : ∀ k, k < n → ∃ f, q f = d ∧ W.requires (T + k) f c)
    (uptake : ∀ k, k < n → 0 < L.taken (T + k) c)
    (noGiving : ∀ k, k < n → ∀ f, f ∈ L.present (T + k) → L.give (T + k) f c = 0) :
    (W.wholesWith q nd).level (T + n) c + n ≤ (W.wholesWith q nd).level T c :=
  list_stock_bound (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws)
    Flow.wholes_fedClosed member
    (fun k below => (Flow.wholes_balancesOn_iff distinct (into k below)).mpr (balances k below))
    requires
    (fun k below => Nat.lt_of_lt_of_le (uptake k below)
      (Nat.le_of_eq (Flow.wholes_taken distinct (into k below) c).symm))
    (fun _ _ k below => Flow.wholes_give_eq_zero_iff.mpr fun f present _ => noGiving k below f present)

/-- `unfed_runs_down` at a whole, the taking member free to change with the step. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {c : C} {d : D} {T w : Nat} (distinct : Distinct ws) (listed : d ∈ ws)
    (into : ∀ j, j < w → ∀ f, f ∈ L.present (T + j) → q f ∈ ws)
    (balances : ∀ j, j < w → L.BalancesOn W [c] (T + j))
    (takes : ∀ j, j < w → ∃ g, g ∈ L.present (T + j) ∧ q g = d ∧ 0 < L.take (T + j) g c)
    (unfed : ∀ j, j < w → ∀ f, f ∈ L.present (T + j) → L.give (T + j) f c = 0) :
    (W.wholesWith q nd).level (T + w) c + w ≤ (W.wholesWith q nd).level T c :=
  unfed_runs_down (L := L.wholes q ws) (W := W.wholesWith q nd) (f := d)
    (fun j below => (Flow.wholes_balancesOn_iff distinct (into j below)).mpr (balances j below))
    (fun j below => match takes j below with
      | ⟨_, present, named, positive⟩ =>
        ⟨listed, grouped_pos_of_mem (g := fun f => L.take (T + j) f c) present named positive⟩)
    (fun j below _ _ => Flow.wholes_give_eq_zero_iff.mpr fun f present _ => unfed j below f present)

/-! ## Loops in time, unfed or renewed, drawn down or renewed, renew or store -/

example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N w : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d))
    (keeps : ∀ d ∈ ws, ∀ k, k + w ≤ N →
      W.level (T + k) (need d) < W.level (T + k + w) (need d) + w) :
    ∀ d ∈ ws, ∀ t, T + ws.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ ws ∧ t ≤ s + ws.length * w ∧ s' ≤ t ∧
        LoopInTime (L.wholes q ws) (W.wholesWith q nd) ws e s s' ∧
        «所闭» (FeedsBefore (L.wholes q ws) (W.wholesWith q nd) ws) (e, s') (d, t) :=
  have p := premises (nd := nd) distinct need into balances consumes
  lasting_composition_loops_in_time (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws)
    need Flow.wholes_fedClosed p.1 p.2 keeps

example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N w : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d))
    (keeps : ∀ d ∈ ws, ∀ k, k + w ≤ N →
      W.level (T + k) (need d) < W.level (T + k + w) (need d) + w)
    {d : D} (member : d ∈ ws) (room : ws.length * w ≤ N) :
    ∃ e s s', T ≤ s ∧ s' ≤ T + ws.length * w ∧
      LoopInTime (L.wholes q ws) (W.wholesWith q nd) ws e s s' :=
  have p := premises (nd := nd) distinct need into balances consumes
  loop_in_time_within (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws)
    need Flow.wholes_fedClosed p.1 p.2 keeps member room

example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N w : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d))
    (keeps : ∀ d ∈ ws, ∀ k, k + w ≤ N →
      W.level (T + k) (need d) < W.level (T + k + w) (need d) + w)
    (noReturn : ∀ d ∈ ws, ∀ k, k < N → ∀ g, g ∈ L.present (T + k) → q g = d →
      L.give (T + k) g (need d) = 0) :
    let feeds := fun a b : D × Nat => a.1 ≠ b.1 ∧
      FeedsBefore (L.wholes q ws) (W.wholesWith q nd) ws a b
    ∀ d ∈ ws, ∀ t, T + ws.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ ws ∧ t ≤ s + ws.length * w ∧ s < s' ∧ s' ≤ t ∧
        «及» feeds (e, s) (e, s') ∧ «所闭» feeds (e, s') (d, t) :=
  have p := premises (nd := nd) distinct need into balances consumes
  lasting_composition_plural_loops_in_time (L := L.wholes q ws) (W := W.wholesWith q nd)
    (members := ws) need Flow.wholes_fedClosed p.1 p.2 keeps
    (fun d listed k below => Flow.wholes_give_eq_zero_iff.mpr (noReturn d listed k below))

/-- `unfed_or_renewed` needs no passing lemma at all: its one premise, that the whole requires its
condition at each step, is by definition that some member does. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N : Nat} (need : D → C)
    (requires : ∀ d ∈ ws, ∀ k, k < N → ∃ f, q f = d ∧ W.requires (T + k) f (need d)) (w : Nat) :
    (∃ d, d ∈ ws ∧ ∃ k, k + w ≤ N ∧ ∀ j, j < w → ∀ e, e ∈ (L.wholes q ws).present (T + k + j) →
      (L.wholes q ws).give (T + k + j) e (need d) = 0) ∨
    (∀ d ∈ ws, ∀ t, T + ws.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ ws ∧ t ≤ s + ws.length * w ∧ s' ≤ t ∧
        LoopInTime (L.wholes q ws) (W.wholesWith q nd) ws e s s' ∧
        «所闭» (FeedsBefore (L.wholes q ws) (W.wholesWith q nd) ws) (e, s') (d, t)) :=
  unfed_or_renewed (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws) (T := T) (N := N)
    need Flow.wholes_fedClosed requires w

example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N : Nat} (need : D → C)
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d)) (w : Nat) :
    (∃ d, d ∈ ws ∧ ∃ k, k + w ≤ N ∧ ∀ j, j < w →
      (L.wholes q ws).given (T + k + j) (need d) < (L.wholes q ws).taken (T + k + j) (need d)) ∨
    (∀ d ∈ ws, ∀ t, T + ws.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ ws ∧ t ≤ s + ws.length * w ∧ s' ≤ t ∧
        LoopInTime (L.wholes q ws) (W.wholesWith q nd) ws e s s' ∧
        «所闭» (FeedsBefore (L.wholes q ws) (W.wholesWith q nd) ws) (e, s') (d, t)) :=
  drawn_down_or_renewed (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws)
    need Flow.wholes_fedClosed (fun d hd k hk =>
      wholes_consuming_premises hd (consumes d hd k hk).1 (consumes d hd k hk).2) w

example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d)) (M : Nat) :
    ∀ d ∈ ws, ∀ t, T + ws.length * (M + 1) ≤ t → t ≤ T + N →
      (∃ e, e ∈ ws ∧ ∃ k, k + (M + 1) ≤ N ∧ t ≤ T + k + ws.length * (M + 1) ∧
        T + k + (M + 1) ≤ t ∧
        (∀ j, j < M + 1 → ∀ h, h ∈ (L.wholes q ws).present (T + k + j) →
          (L.wholes q ws).give (T + k + j) h (need e) = 0) ∧
        W.level (T + k + (M + 1)) (need e) + (M + 1) ≤ W.level (T + k) (need e)) ∨
      ∃ e s s', e ∈ ws ∧ t ≤ s + ws.length * (M + 1) ∧ s' ≤ t ∧
        LoopInTime (L.wholes q ws) (W.wholesWith q nd) ws e s s' ∧
        «所闭» (FeedsBefore (L.wholes q ws) (W.wholesWith q nd) ws) (e, s') (d, t) :=
  have p := premises (nd := nd) distinct need into balances consumes
  renew_or_store (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws)
    need Flow.wholes_fedClosed p.1 p.2 M

/-! ## The capacity forms -/

example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d)) (cap : Nat)
    (capped : ∀ d ∈ ws, ∀ k, k < N → W.level (T + k) (need d) ≤ cap)
    {d : D} (member : d ∈ ws) (room : ws.length * (cap + 1) ≤ N) :
    ∃ e s s', T ≤ s ∧ s' ≤ T + ws.length * (cap + 1) ∧
      LoopInTime (L.wholes q ws) (W.wholesWith q nd) ws e s s' :=
  have p := premises (nd := nd) distinct need into balances consumes
  loop_in_time_within_capacity (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws)
    need cap Flow.wholes_fedClosed p.1 p.2 capped member room

example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d))
    (cap : Nat → Nat) (rising : ∀ s s', s ≤ s' → cap s ≤ cap s')
    (capped : ∀ d ∈ ws, ∀ k, k < N → W.level (T + k) (need d) ≤ cap (T + k)) :
    ∀ d ∈ ws, ∀ t, T + ws.length * (cap t + 1) ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ ws ∧ t ≤ s + ws.length * (cap t + 1) ∧ s' ≤ t ∧
        LoopInTime (L.wholes q ws) (W.wholesWith q nd) ws e s s' ∧
        «所闭» (FeedsBefore (L.wholes q ws) (W.wholesWith q nd) ws) (e, s') (d, t) :=
  have p := premises (nd := nd) distinct need into balances consumes
  loops_in_time_under_rising_capacity (L := L.wholes q ws) (W := W.wholesWith q nd)
    (members := ws) need Flow.wholes_fedClosed p.1 p.2 cap rising capped

/-- No net gain, read at the members through `Flow.wholes_given` and `Flow.wholes_taken`. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {T N S : Nat} (distinct : Distinct ws) (need : D → C)
    (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (balances : ∀ d ∈ ws, ∀ k, k < N → L.BalancesOn W [need d] (T + k))
    (consumes : ∀ d ∈ ws, ∀ k, k < N → (∃ f, q f = d ∧ W.requires (T + k) f (need d)) ∧
      ∃ g, g ∈ L.present (T + k) ∧ q g = d ∧ 0 < L.take (T + k) g (need d))
    (noGain : ∀ d ∈ ws, ∀ k, k < N → L.given (T + k) (need d) ≤ L.taken (T + k) (need d))
    (start : ∀ d ∈ ws, W.level T (need d) ≤ S)
    {d : D} (member : d ∈ ws) (room : ws.length * (S + 1) ≤ N) :
    ∃ e s s', T ≤ s ∧ s' ≤ T + ws.length * (S + 1) ∧
      LoopInTime (L.wholes q ws) (W.wholesWith q nd) ws e s s' :=
  have p := premises (nd := nd) distinct need into balances consumes
  loop_in_time_within_of_no_gain (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws)
    need Flow.wholes_fedClosed p.1 p.2
    (fun d listed k below => Nat.le_trans
      (Nat.le_of_eq (Flow.wholes_given distinct (into k below) (need d)))
      (Nat.le_trans (noGain d listed k below)
        (Nat.le_of_eq (Flow.wholes_taken distinct (into k below) (need d)).symm)))
    start member room

/-! ## The drain -/

/-- The drain's conclusion at the wholes: the one row that uses a reading both covering (for the
certificate, `DrawGate.DrainedBy.wholes`) and bounded (for the wholes' dependence). -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {kind : D → Bool} {gate : DrawGate C} {t : Nat}
    (drain : gate.DrainedBy L W (fun f => kind (q f))) (distinct : Distinct ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws)
    (covers : ∀ t f, f ∈ L.present t → 0 < L.give t f gate.condition →
      W.need t f gate.condition ≤ nd t (q f) gate.condition)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (bounded : ∀ t d c, (W.wholesWith q nd).active t d → (W.wholesWith q nd).requires t d c →
      nd t d c = 0 ∨ ∃ f, W.active t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c)
    (late : gate.deadline (W.wholesWith q nd) ≤ t) :
    (W.wholesWith q nd).level t gate.condition < gate.gate :=
  (drain.wholes distinct into covers).below ((Flow.wholes_balances_iff distinct into).mpr balances)
    (Flow.wholes_acting acting) (Web.wholesWith_dependent dependent bounded) late

/-- The same conclusion from the members' certificate alone, with fewer premises: the levels are the
members'. -/
example {L : Flow F C} {W : Web F C} {kind : F → Bool} {gate : DrawGate C} {t : Nat}
    (drain : gate.DrainedBy L W kind) (balances : L.Balances W) (acting : L.Acting W)
    (dependent : W.Dependent) (late : gate.deadline W ≤ t) :
    W.level t gate.condition < gate.gate :=
  drain.below balances acting dependent late

example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {kind : D → Bool} {gate : DrawGate C}
    (drain : gate.DrainedBy L W (fun f => kind (q f))) (distinct : Distinct ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws)
    (covers : ∀ t f, f ∈ L.present t → 0 < L.give t f gate.condition →
      W.need t f gate.condition ≤ nd t (q f) gate.condition)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (bounded : ∀ t d c, (W.wholesWith q nd).active t d → (W.wholesWith q nd).requires t d c →
      nd t d c = 0 ∨ ∃ f, W.active t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c)
    {T n : Nat} (started : gate.start ≤ T)
    (uptake : ∀ k, k < n → 0 < L.taken (T + k) gate.condition) :
    W.level (T + n) gate.condition + n ≤ W.level T gate.condition :=
  (drain.wholes distinct into covers).stock_bound
    ((Flow.wholes_balances_iff distinct into).mpr balances)
    (Flow.wholes_acting acting) (Web.wholesWith_dependent dependent bounded) started
    (fun k below => Nat.lt_of_lt_of_le (uptake k below)
      (Nat.le_of_eq (Flow.wholes_taken distinct (into (T + k)) gate.condition).symm))

/-- After the listed horizon an active whole requiring a listed gate at its threshold excludes
a certificate on the wholes' own flow. Only the bounded reading enters this exclusion. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {groups : List (List D)} {gates : List D → List (DrawGate C)}
    {t : Nat} {g : List D} {p : D} {gate : DrawGate C} {drawers : D → Bool}
    (distinct : Distinct ws) (into : ∀ t f, f ∈ L.present t → q f ∈ ws)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (bounded : ∀ t d c, (W.wholesWith q nd).active t d → (W.wholesWith q nd).requires t d c →
      nd t d c = 0 ∨ ∃ f, W.active t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c)
    (late : CoreHelpers.foldNatMax groups (fun g => compositionHorizon (W.wholesWith q nd) (gates g)) ≤ t)
    (listed : g ∈ groups) (active : (W.wholesWith q nd).active t p)
    (inside : gate ∈ gates g) (needs : gate.RequiredAt (W.wholesWith q nd) t p) :
    ¬ gate.DrainedBy (L.wholes q ws) (W.wholesWith q nd) drawers :=
  active_excludes_listed_drain ((Flow.wholes_balances_iff distinct into).mpr balances)
    (Flow.wholes_acting acting) (Web.wholesWith_dependent dependent bounded) late listed active inside needs

/-! ## Closure under feeding: the cases of `Flow.wholesAlong_fedClosed_iff` -/

/-- The pullback. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {region : D → Prop} (closed : L.FedClosed W (fun f => region (q f))) :
    (L.wholes q ws).FedClosed (W.wholesWith q nd) region :=
  Flow.wholesAlong_fedClosed_iff.mpr fun t f g inside _ fed => closed f g inside ⟨t, fed⟩

/-- Exact, where every formation taking part lies in a listed whole. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} (into : ∀ t f, f ∈ L.present t → q f ∈ ws) {region : D → Prop} :
    (L.wholes q ws).FedClosed (W.wholesWith q nd) region ↔ L.FedClosed W (fun f => region (q f)) :=
  ⟨fun closed f g inside ⟨t, fed⟩ => match fed with
      | ⟨same, c, required, present, gives⟩ =>
        Flow.wholesAlong_fedClosed_iff.mp closed t f g inside (into t g present)
          ⟨same, c, required, present, gives⟩,
    fun closed => Flow.wholesAlong_fedClosed_iff.mpr fun t f g inside _ fed =>
      closed f g inside ⟨t, fed⟩⟩

/-- `Flow.wholes_fedClosed_image`. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {region : F → Prop} (closed : L.FedClosed W region)
    (whole : ∀ f g, q f = q g → region f → region g) :
    (L.wholes q ws).FedClosed (W.wholesWith q nd) (fun d => ∃ f, q f = d ∧ region f) :=
  Flow.wholesAlong_fedClosed_iff.mpr fun t f g ⟨f', same, inside⟩ _ fed =>
    ⟨g, rfl, closed f g (whole f' f same inside) ⟨t, fed⟩⟩

/-! ## Levels: `Flow.Balances.levels_agree` and the tight step -/

/-- `Flow.Balances.levels_agree` as the case of `Flow.Balances.levels_shift`. -/
example {L L' : Flow F C} {W W' : Web F C} (balances : L.Balances W) (balances' : L'.Balances W')
    {c : C} (start : W.level 0 c = W'.level 0 c) (taken : ∀ t, L.taken t c = L'.taken t c)
    (given : ∀ t, L.given t c = L'.given t c) : ∀ t, W.level t c = W'.level t c :=
  fun t => add_right_cancel (W'.level 0 c)
    ((balances.levels_shift balances' (fun s => (congrArg (· + L'.given s c) (taken s)).trans
        (congrArg (L'.taken s c + ·) (given s).symm)) 0 t).trans
      (congrArg (W'.level t c + ·) start))

/-- A tight step pins a condition from below: where an active requirer's need is the whole level at
one step, every level path the flow balances under which the members stay dependent stands at least
as high at every step. -/
example {L : Flow F C} {W : Web F C} {l : Nat → C → Nat} (balances : L.Balances W)
    (balances' : L.Balances (W.withLevel l)) (dependent' : (W.withLevel l).Dependent)
    {s : Nat} {f : F} {c : C} (active : W.active s f) (requires : W.requires s f c)
    (tight : W.level s c ≤ W.need s f c) : ∀ t, W.level t c ≤ l t c :=
  balances.level_le_of_le_at balances' (fun _ => rfl)
    (Nat.le_trans tight (dependent' s f active c requires))

/-! ## Target 2: consumption ends, at the wholes -/

/-- With each positive giver supported, vanishing on supported participants is exactly
vanishing on all participants. -/
theorem unfed_iff {L : Flow F C} {W : Web F C} {t : Nat} {c : C}
    (givers : L.GiversSupported W t c) :
    (∀ f, f ∈ L.present t → W.Supported t f → L.give t f c = 0) ↔
      ∀ f, f ∈ L.present t → L.give t f c = 0 :=
  ⟨fun unfed f mem => eq_zero_of_not_pos fun positive =>
      Nat.ne_of_gt positive (unfed f mem (givers f mem positive)),
    fun unfed f mem _ => unfed f mem⟩

/-- The fixed-taker `WhatLasts.unfed_runs_down` as a case. -/
example {L : Flow F C} {W : Web F C} {c : C} {f : F} {T w : Nat}
    (balances : ∀ j, j < w → L.BalancesOn W [c] (T + j))
    (takes : ∀ j, j < w → f ∈ L.present (T + j) ∧ 0 < L.take (T + j) f c)
    (unfed : ∀ j, j < w → ∀ g, g ∈ L.present (T + j) → L.give (T + j) g c = 0) :
    W.level (T + w) c + w ≤ W.level T c :=
  Flow.unfed_taking_ends_at w balances unfed fun j hj =>
    total_pos_of_mem (q := fun g => L.take (T + j) g c) (takes j hj).1 (takes j hj).2

/-- `Flow.unfed_consumption_ends_at` as a call of `Flow.unfed_taking_ends_at`. -/
example {L : Flow F C} {W : Web F C} {c : C} {g : F} {T : Nat}
    (unfed : ∀ t f, T ≤ t → W.active t g → f ∈ L.present t → W.Supported t f →
      L.give t f c = 0)
    (consumes : ∀ t, T ≤ t → W.active t g → g ∈ L.present t ∧ 0 < L.take t g c) :
    ∀ n, (∀ k, k < n → L.BalancesOn W [c] (T + k)) →
      (∀ k, k < n → L.GiversSupported W (T + k) c) →
      (∀ k, k < n → W.active (T + k) g) → n ≤ W.level T c :=
  fun n balances givers active => Nat.le_trans (Nat.le_add_left n (W.level (T + n) c))
    (Flow.unfed_taking_ends_at n balances
      (fun k below => (unfed_iff (givers k below)).mp
        (fun f => unfed (T + k) f (Nat.le_add_right T k) (active k below)))
      (fun k below => Nat.lt_of_lt_of_le
        (consumes (T + k) (Nat.le_add_right T k) (active k below)).2
        (le_total_of_mem (q := fun f => L.take (T + k) f c)
          (consumes (T + k) (Nat.le_add_right T k) (active k below)).1)))

/-- A whole's form under no reading and no listing, with the members' support: the whole is active
where some member is; some member taking part takes while it is, the taker free to change. -/
example {L : Flow F C} {W : Web F C} {q : F → D} {d : D} {c : C} {T : Nat}
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (unfed : ∀ t f, T ≤ t → (∃ g, q g = d ∧ W.active t g) → f ∈ L.present t →
      W.Supported t f → L.give t f c = 0)
    (consumes : ∀ t, T ≤ t → (∃ g, q g = d ∧ W.active t g) →
      ∃ g, g ∈ L.present t ∧ q g = d ∧ 0 < L.take t g c) :
    ∀ n, (∀ k, k < n → ∃ g, q g = d ∧ W.active (T + k) g) → n ≤ W.level T c :=
  fun n live => Nat.le_trans (Nat.le_add_left n (W.level (T + n) c))
    (Flow.unfed_taking_ends_at n (fun k _ => balances.on [c] (T + k))
      (fun k below => (unfed_iff (acting.giversSupported dependent (T + k) c)).mp
        (fun f => unfed (T + k) f (Nat.le_add_right T k) (live k below)))
      (fun k below => match consumes (T + k) (Nat.le_add_right T k) (live k below) with
        | ⟨_, present, _, takes⟩ =>
          Nat.lt_of_lt_of_le takes (le_total_of_mem (q := fun f => L.take (T + k) f c) present)))

/-- Under any reading, absence of member feeders gives the wholes' unsupported-feeder premise. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {d : D} {T : Nat}
    (noFeed : ∀ t f g, T ≤ t → q f = d → ¬ L.FedBy W (f, t) (g, t)) :
    ∀ t e, T ≤ t → (L.wholes q ws).FedBy (W.wholesWith q nd) (d, t) (e, t) →
      ¬ (W.wholesWith q nd).Supported t e :=
  fun t _ late fed _ => match Flow.wholes_fedBy_members fed with
    | ⟨f, g, named, _, memberFed⟩ => noFeed t f g late named memberFed

/-- With the wholes' own support: the spine's law on the wholes' flow, through a reading bounded by
an active requirer (no covering). -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {c : C} {d : D} {T : Nat} (distinct : Distinct ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (bounded : ∀ t d c, (W.wholesWith q nd).active t d → (W.wholesWith q nd).requires t d c →
      nd t d c = 0 ∨ ∃ f, W.active t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c)
    (requires : ∀ t, T ≤ t → (W.wholesWith q nd).active t d → (W.wholesWith q nd).requires t d c)
    (unsupported : ∀ t e, T ≤ t → (L.wholes q ws).FedBy (W.wholesWith q nd) (d, t) (e, t) →
      ¬ (W.wholesWith q nd).Supported t e)
    (consumes : ∀ t, T ≤ t → (W.wholesWith q nd).active t d →
      d ∈ (L.wholes q ws).present t ∧ 0 < (L.wholes q ws).take t d c) :
    ∀ n, (∀ k, k < n → (W.wholesWith q nd).active (T + k) d) → n ≤ W.level T c :=
  ((Flow.wholes_balances_iff distinct into).mpr balances).consumption_ends_with_feeders
    (Flow.wholes_acting acting) (Web.wholesWith_dependent dependent bounded) requires unsupported
    consumes

/-- Under the spine law's own premises every feeder is supported, so its premise that everything
feeding `g` is unsupported holds only where nothing feeds `g`. -/
example {L : Flow F C} {W : Web F C} (acting : L.Acting W) (dependent : W.Dependent) {g : F}
    {T : Nat} (unsupported : ∀ t f, T ≤ t → L.FedBy W (g, t) (f, t) → ¬ W.Supported t f) :
    ∀ t f, T ≤ t → ¬ L.FedBy W (g, t) (f, t) :=
  fun t f later fed => match fed with
    | ⟨same, c, required, present, gives⟩ =>
      unsupported t f later ⟨same, c, required, present, gives⟩
        (dependent t f (acting t f c present gives))

/-- The second full-balance consumption law, with no member giving to the consumed condition
on the active steps. A bounded reading passes dependence; grouping passes the zero gifts. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {ws : List D}
    {nd : Nat → D → C → Nat} {c : C} {d : D} {T : Nat} (distinct : Distinct ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (bounded : ∀ t d c, (W.wholesWith q nd).active t d → (W.wholesWith q nd).requires t d c →
      nd t d c = 0 ∨ ∃ f, W.active t f ∧ W.requires t f c ∧ nd t d c ≤ W.need t f c)
    (unfed : ∀ t, T ≤ t → (W.wholesWith q nd).active t d →
      ∀ f, f ∈ L.present t → L.give t f c = 0)
    (consumes : ∀ t, T ≤ t → (W.wholesWith q nd).active t d →
      d ∈ ws ∧ ∃ f, f ∈ L.present t ∧ q f = d ∧ 0 < L.take t f c) :
    ∀ n, (∀ k, k < n → (W.wholesWith q nd).active (T + k) d) → n ≤ W.level T c :=
  ((Flow.wholes_balances_iff distinct into).mpr balances).unfed_consumption_ends
    (Flow.wholes_acting acting) (Web.wholesWith_dependent dependent bounded)
    (fun t _ late live _ _ => Flow.wholes_give_eq_zero_iff.mpr fun f mem _ => unfed t late live f mem)
    (fun t late live => match consumes t late live with
      | ⟨hd, _, mem, same, pos⟩ => ⟨hd, grouped_pos_of_mem (g := fun f => L.take t f c) mem same pos⟩)

/-- The summed reading can follow the list of current participants at every step. -/
example [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    (needs : ∀ t d, (W.wholes q (L.present t)).active t d →
      ∀ c, (W.wholes q (L.present t)).requires t d c →
        ∀ f, f ∈ L.present t → q f = d → W.need t f c ≤ L.take t f c)
    (within : ∀ t d, (W.wholes q (L.present t)).active t d →
      ∀ c, (W.wholes q (L.present t)).requires t d c →
        total (L.present t) (fun f => if q f = d then L.take t f c else 0) ≤ W.level t c) :
    (W.wholesWith q (fun t d c => (W.wholes q (L.present t)).need t d c)).Dependent :=
  fun t d active => Web.wholes_supported_of_takes (needs t d active) (within t d active)

/-! ## Target 3: a consuming instance of the frozen web law -/

/-- The slack, tight and lowered webs all meet the plural lasting law on the same two participants. -/
example (T : Nat) :
    let loops := fun W : Web Bool Bool =>
      let edge := fun g f => g ≠ f ∧ Feeds NotPassing.cycle W g f
      ∀ f ∈ [true, false], ∃ g, PathIn [true, false] edge g g ∧ PathIn [true, false] edge g f
    loops WholesLasting.Slack.web ∧ loops TightStep.web ∧ loops SharedNeed.web := by
  let loops := fun W : Web Bool Bool =>
    let edge := fun g f => g ≠ f ∧ Feeds NotPassing.cycle W g f
    ∀ f ∈ [true, false], ∃ g, PathIn [true, false] edge g g ∧ PathIn [true, false] edge g f
  have pair (W : Web Bool Bool) (balance : NotPassing.cycle.Balances W)
      (consumes : ∀ t f, W.requires t f f ∧ f ∈ NotPassing.cycle.present t ∧
        0 < NotPassing.cycle.take t f f)
      (noReturn : ∀ t f, NotPassing.cycle.give t f f = 0)
      (beyond : ∀ f, W.level T f < 3) : loops W :=
    lasting_composition_plural_loop (L := NotPassing.cycle) (W := W) (members := [true, false])
      (T := T) id (fun _ => 3) (fun _ g _ _ => ListTests.mem_bools g)
      (fun f _ k _ => balance.on [f] (T + k)) (fun f _ k _ => consumes (T + k) f)
      (fun f _ => beyond f) (fun f _ k _ => noReturn (T + k) f)
  obtain ⟨b, _, _, _, _, takes, noReturn, _⟩ := relevelling_fails_where_slack
  obtain ⟨b', _, _, _, takes', _, _⟩ := relevelling_cannot_fail_where_tight
  obtain ⟨b'', _, _, _, takes'', _, _⟩ := dependence_fails_on_a_lasting_pair
  exact ⟨pair _ b takes noReturn (fun f => by cases f <;> exact Nat.le_of_ble_eq_true rfl),
    pair _ b' takes' noReturn (fun f => by cases f <;> exact Nat.le_of_ble_eq_true rfl),
    pair _ b'' takes'' noReturn (fun f => by cases f <;> exact Nat.le_of_ble_eq_true rfl)⟩

/-- For *each* reading exceeding every active requirer's need at the named step and condition
of this pair, the frozen failure holds on the same cross-feeding, consuming cycle. -/
example (nd : Nat → Unit → Bool → Nat) (t : Nat) (c : Bool)
    (positive : 0 < nd t () c)
    (above : ∀ f, WholesLasting.Slack.web.active t f → WholesLasting.Slack.web.requires t f c → WholesLasting.Slack.web.need t f c < nd t () c) :
    let V := WholesLasting.Slack.web.frozenAt t c (nd t () c - 1)
    NotPassing.cycle.Balances V ∧ NotPassing.cycle.Acting V ∧ NotPassing.cycle.Taking V ∧
      (∀ s f, V.requires s f f ∧ f ∈ NotPassing.cycle.present s ∧ 0 < NotPassing.cycle.take s f f) ∧
      (∀ s f, NotPassing.cycle.give s f f = 0) ∧ V.Dependent ∧
      ¬ (V.wholesWith (fun _ => ()) nd).Dependent := by
  obtain ⟨_, acting, taking, dep, _, consumes, noReturn, _⟩ := relevelling_fails_where_slack
  refine ⟨fun _ x => by cases x <;> rfl, acting, taking, consumes, noReturn, ?_⟩
  exact (Web.dependence_fails_frozen (q := fun _ => ()) (nd := nd) (dep t)
    ⟨c, rfl, trivial⟩ ⟨c, rfl, Or.inr rfl⟩ positive above ([] : List Bool)).2.2.2

end WholesLastingChecks

end Becoming
