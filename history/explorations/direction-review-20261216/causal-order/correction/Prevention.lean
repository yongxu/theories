import RightToCorrect

/-!
# Prevention: Stopping New Risk Completions Once a Revision Request Occurs

Extends `RightToCorrect` with a post-request non-completion requirement: once a revision
request `q` is exercised from any pending history, no further `b`-permitted evolution may
newly complete a `risk` configuration that was not already reached at the moment `q` occurred.

- `Prevents H q b risk`: after any `AddsOne H q y z` from a pending `y`, every `risk` state
  reached by a `b`-permitted continuation `w` of `z` was already reached by `z`.
- `prevents_iff` and `prevents_retaining_iff` reduce `Prevents` to checking supported `risk`
  states against `H.origin q`; in particular, `prevents_retaining_iff` rules out every
  `b`-supported `risk` state `t` not already lying below `H.origin q`, so when the right to
  raise `q` is retained, the prohibition on newly completing such risks is already in effect
  from the root.
- `no_stop` shows that under a revisable rule, no `risk` component lying below `g` or `r`
  can be prevented unless it is already below `H.origin q`.
- `Separates` and `local_prevent_iff` / `local_prevent_retaining_iff` give exact local
  realizability characterizations via `PairPermit` and `L.view` separation.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E : Type u} {D : System S}

/-- Once `q` occurs from any pending state, no further `b`-permitted continuation can newly
reach a `risk` state not already reached at the `q`-step. -/
def Prevents (H : Presentation D E) (q : E) (b : E → Prop) (risk : S → Prop) : Prop :=
  ∀ y z, Pending H q b y → AddsOne H q y z →
    ∀ w, (restrict H b).Reach z w → ∀ t, risk t → D.Reach t w → D.Reach t z

section

variable {H : Presentation D E} {q : E} {g r : S} {before after risk : S → Prop} {free b : E → Prop}

private theorem supported_down {t w : S} (hw : Supported H D.root b w) (htw : D.Reach t w) :
    Supported H D.root b t :=
  ⟨H.laws.rooted t, fun e hte hne => hw.2 e ((H.reach_iff t w).mp htw e hte) hne⟩

/-- When `b` supports `H.origin q`, preventing new `risk` completions after `q` holds iff
every `b`-supported `risk` state compatible with `H.origin q` already lies below `H.origin q`. -/
theorem prevents_iff (hq : Supported H D.root b (H.origin q)) :
    Prevents H q b risk ↔ ∀ t, risk t → D.Bounded t (H.origin q) →
      Supported H D.root b t → D.Reach t (H.origin q) := by
  constructor
  · intro hp t hrt hbdd ht
    rcases just_before H q with ⟨y, _, hyq⟩
    have hpy : Pending H q b y :=
      ⟨H.laws.rooted y, fun e hye hne =>
        ⟨hq.2 e ((hyq.seen e).mpr (Or.inl hye)) hne, fun hEq => hyq.2.1 (hEq ▸ hye)⟩⟩
    rcases H.laws.joins hbdd with ⟨w, hjoin⟩
    have hqw : (restrict H b).Reach (H.origin q) w := by
      refine (reach_iff H (H.origin q) b w).mpr ⟨hjoin.2.1, fun e hwe hnqe => ?_⟩
      exact ht.2 e
        ((((H.join_iff t (H.origin q) w).mp hjoin e).mp hwe).resolve_right hnqe)
        (H.empty e)
    exact hp y (H.origin q) hpy hyq w hqw t hrt hjoin.1
  · intro h y z hpy hyz w hzw t hrt htw
    have hqw : (restrict H b).Reach (H.origin q) w := (post_reach hpy hyz).trans hzw
    have hw : Supported H D.root b w :=
      (reach_iff H D.root b w).mp (((reach_iff H D.root b (H.origin q)).mpr hq).trans hqw)
    have hbdd : D.Bounded t (H.origin q) :=
      ⟨w, htw, ((reach_iff H (H.origin q) b w).mp hqw).1⟩
    exact (h t hrt hbdd (supported_down hw htw)).trans ((H.seen_iff_reach_origin z q).mp hyz.2.2)

/-- Under `Retains H q b`, every `b`-supported state is compatible with `H.origin q`. -/
theorem supported_compatible (hr : Retains H q b) {t : S} (ht : Supported H D.root b t) :
    D.Bounded t (H.origin q) := by
  by_cases htq : H.seen t q
  · exact ⟨t, Reach.refl t, (H.seen_iff_reach_origin t q).mp htq⟩
  · exact hr t ⟨ht.1, fun e hte hne => ⟨ht.2 e hte hne, fun hEq => htq (hEq ▸ hte)⟩⟩

/-- Under `Retains H q b`, compatibility is automatic, so `Prevents` requires every
`b`-supported `risk` state to lie below `H.origin q`. -/
theorem prevents_retaining_iff (hq : Supported H D.root b (H.origin q)) (hr : Retains H q b) :
    Prevents H q b risk ↔ ∀ t, risk t → Supported H D.root b t → D.Reach t (H.origin q) := by
  rw [prevents_iff hq]
  exact ⟨fun h t hrt ht => h t hrt (supported_compatible hr ht) ht,
    fun h t hrt _ ht => h t hrt ht⟩

/-- Under a revisable rule that prevents `risk`, no `risk` component below `g` or `r` can lie
outside the past of `H.origin q`. -/
theorem no_stop (h : Revisable H q g r before after b) (ha : Prevents H q b risk)
    {t : S} (hrt : risk t) (ht : D.Reach t g ∨ D.Reach t r) : D.Reach t (H.origin q) := by
  rcases (revisable_iff H q g r before after b).mp h with ⟨hresp, hret⟩
  have hsup := ((responsive_iff H q g r before after b).mp hresp).1
  have hq : Supported H D.root b (H.origin q) := hsup (H.origin q) (Or.inr (Or.inl rfl))
  have hst : Supported H D.root b t :=
    ht.elim (supported_down (hsup g (Or.inl rfl))) (supported_down (hsup r (Or.inr (Or.inr rfl))))
  exact (prevents_retaining_iff hq hret).mp ha t hrt hst

private theorem prevents_shrink {b c : E → Prop}
    (hp : Prevents H q b risk) (hc : Supported H D.root c (H.origin q))
    (hle : ∀ e, c e → b e) : Prevents H q c risk := by
  rw [prevents_iff hc]
  intro t hrt hbdd htc
  exact (prevents_iff (Supported.mono hle hc)).mp hp t hrt hbdd (Supported.mono hle htc)


/-- State `t` contains a non-`free` event whose local `L.view` is disjoint from every non-`free`
event occurring in `g`, `H.origin q`, or `r`. -/
def Separates (L : Channel H) (free : E → Prop) (q : E) (g r : S) (t : S) : Prop :=
  ∃ d, H.seen t d ∧ ¬ free d ∧ ∀ w, Outcomes H q g r w →
      ∀ e, H.seen w e → ¬ free e → L.view e ≠ L.view d

/-- Local view separation is equivalent to `t` not being supported by `PairPermit`. -/
theorem separates_iff (L : Channel H) (free : E → Prop) (q : E) (g r t : S) :
    Separates L free q g r t ↔ ¬ Supported H D.root (PairPermit L free q g r) t := by
  constructor
  · rintro ⟨d, htd, hnfd, hne⟩ hsup
    rcases hsup.2 d htd (H.empty d) with hfd | ⟨e, ⟨⟨w, hOw, hwe⟩, _⟩, hnfe, hview⟩
    · exact hnfd hfd
    · exact hne w hOw e hwe hnfe hview
  · intro hnsup
    exact Classical.byContradiction fun hnsep => hnsup
      ⟨H.laws.rooted t, fun d htd _ =>
        Classical.byContradiction fun hnd => hnsep
          ⟨d, htd, fun hfd => hnd (Or.inl hfd), fun w hOw e hwe hnfe hview =>
            hnd (Or.inr ⟨e, ⟨⟨w, hOw, hwe⟩, H.empty e⟩, hnfe, hview⟩)⟩⟩

private theorem pair_origin (L : Channel H) (free : E → Prop) (q : E) (g r : S) :
    Supported H D.root (PairPermit L free q g r) (H.origin q) :=
  supported_forced L D.root free (Outcomes H q g r) (fun w _ => H.laws.rooted w)
    (H.origin q) (Or.inr (Or.inl rfl))

private theorem pair_prevents_iff (L : Channel H) (free : E → Prop) (q : E) (g r : S)
    (risk : S → Prop) :
    Prevents H q (PairPermit L free q g r) risk ↔
      ∀ t, risk t → ¬D.Reach t (H.origin q) → D.Bounded t (H.origin q) →
        Separates L free q g r t := by
  rw [prevents_iff (pair_origin L free q g r)]
  exact ⟨fun h t hrt hnr hbdd => (separates_iff L free q g r t).mpr fun ht =>
      hnr (h t hrt hbdd ht),
    fun h t hrt hbdd ht => Classical.byContradiction fun hnr =>
      (separates_iff L free q g r t).mp (h t hrt hnr hbdd) ht⟩

theorem pair_prevents_retaining_iff (L : Channel H) (free : E → Prop) (q : E) (g r : S)
    (risk : S → Prop) (hr : Retains H q (PairPermit L free q g r)) :
    Prevents H q (PairPermit L free q g r) risk ↔
      ∀ t, risk t → ¬D.Reach t (H.origin q) → Separates L free q g r t := by
  rw [prevents_retaining_iff (pair_origin L free q g r) hr]
  exact ⟨fun h t hrt hnr => (separates_iff L free q g r t).mpr fun ht => hnr (h t hrt ht),
    fun h t hrt ht => Classical.byContradiction fun hnr =>
      (separates_iff L free q g r t).mp (h t hrt hnr) ht⟩

/-- Exact local realizability of a responsive rule that also prevents new `risk` completions
once `q` is exercised. -/
theorem local_prevent_iff (L : Channel H) (free : E → Prop) (q : E) (g r : S)
    (before after risk : S → Prop) :
    (∃ b, L.can free b ∧ Responsive H q g r before after b ∧ Prevents H q b risk) ↔
    Checks H q g r before after (PairPermit L free q g r) ∧
      ∀ t, risk t → ¬D.Reach t (H.origin q) → D.Bounded t (H.origin q) → Separates L free q g r t := by
  constructor
  · rintro ⟨b, hloc, hresp, hprev⟩
    have hle := pair_le hloc hresp
    exact ⟨((responsive_iff H q g r before after b).mp hresp).2.shrink hle,
      (pair_prevents_iff L free q g r risk).mp
        (prevents_shrink hprev (pair_origin L free q g r) hle)⟩
  · rintro ⟨hchk, hsep⟩
    exact ⟨PairPermit L free q g r, pair_local L free q g r, pair_responsive hchk,
      (pair_prevents_iff L free q g r risk).mpr hsep⟩

/-- Exact local realizability of a revisable rule that also prevents new `risk` completions
once `q` is exercised. -/
theorem local_prevent_retaining_iff (L : Channel H) (free : E → Prop) (q : E) (g r : S)
    (before after risk : S → Prop) :
    (∃ b, L.can free b ∧ Revisable H q g r before after b ∧ Prevents H q b risk) ↔
    Checks H q g r before after (PairPermit L free q g r) ∧ Retains H q (PairPermit L free q g r) ∧
      ∀ t, risk t → ¬D.Reach t (H.origin q) → Separates L free q g r t := by
  constructor
  · rintro ⟨b, hloc, hrev, hprev⟩
    rcases (revisable_iff H q g r before after b).mp hrev with ⟨hresp, hret⟩
    have hle := pair_le hloc hresp
    have hret' := hret.shrink hle
    exact ⟨((responsive_iff H q g r before after b).mp hresp).2.shrink hle, hret',
      (pair_prevents_retaining_iff L free q g r risk hret').mp
        (prevents_shrink hprev (pair_origin L free q g r) hle)⟩
  · rintro ⟨hchk, hret, hsep⟩
    exact ⟨PairPermit L free q g r, pair_local L free q g r,
      (revisable_iff H q g r before after (PairPermit L free q g r)).mpr
        ⟨pair_responsive hchk, hret⟩,
      (pair_prevents_retaining_iff L free q g r risk hret).mpr hsep⟩

end

end

end Intrinsic.Repair
