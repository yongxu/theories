import ServiceWindow

/-!
# ExposedChoice: Strengthening Post-Hoc Aftercare Without Changing the Controller

In any general presented event system `H : Presentation D E` with an exclusive commitment class
`act` and an exclusive single-shot recovery class `repair`, strengthening the post-hoc condition
`fixed` to `fun x c => fixed x c ∧ Q c` (for an event-level property `Q : E → Prop`) does not
derive or guarantee any external value automatically; it characterizes when the *same* controller
`gate` already satisfies the stronger mandate:
- `Exposed H act good gate c` holds when commitment `c` actually appears unsatisfied (`¬good x c`)
  at some `gate`-reachable state `x`.
- `NoRelabel H act repair good` states that no `repair` step turns an already unsatisfied `act`
  commitment from `¬good` into `good`.
- `strengthen_iff` shows that under `Exclusive H act`, `Exclusive H repair`, and `NoRelabel`,
  `gate` reacts to the strengthened `aftercare` mandate iff it reacts to the original mandate and
  every exposed commitment `c` already satisfies `Q c`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Commitment `c` is exposed under `gate`: `c` is an `act` event that appears with `¬good x c`
at some `gate`-reachable state `x`. -/
def Exposed (H : Presentation D E) (act : E → Prop) (good gate : S → E → Prop) (c : E) : Prop :=
  act c ∧ ∃ x, (gated H gate).Reach D.root x ∧ H.seen x c ∧ ¬good x c

/-- No `repair` transition relabels an already-seen unsatisfied `act` commitment from `¬good`
to `good`. -/
def NoRelabel (H : Presentation D E) (act repair : E → Prop) (good : S → E → Prop) : Prop :=
  ∀ x d y c, AddsOne H d x y → repair d → act c → H.seen x c → ¬good x c → ¬good y c

variable {H : Presentation D E} {act repair : E → Prop}
  {good fixed gate : S → E → Prop} {Q : E → Prop}

private theorem settled_iff_of_exposed
    (hQ : ∀ c, Exposed H act good gate c → Q c) {x : S}
    (hx : (gated H gate).Reach D.root x) :
    Settled H act good (fun z c => fixed z c ∧ Q c) x ↔ Settled H act good fixed x := by
  constructor
  · intro h c hc hxc
    exact (h c hc hxc).elim Or.inl fun hfix => Or.inr hfix.1
  · intro h c hc hxc
    by_cases hgood : good x c
    · exact Or.inl hgood
    · exact (h c hc hxc).elim (fun hg => False.elim (hgood hg))
        fun hfix => Or.inr ⟨hfix, hQ c ⟨hc, x, hx, hxc, hgood⟩⟩

private theorem aftercare_transfer {fixed₁ fixed₂ : S → E → Prop}
    (hset : ∀ x, (gated H gate).Reach D.root x →
      (Settled H act good fixed₂ x ↔ Settled H act good fixed₁ x))
    (r : Reacts H (aftercare H act repair good fixed₁) gate) :
    Reacts H (aftercare H act repair good fixed₂) gate := by
  let K₁ := aftercare H act repair good fixed₁
  let K₂ := aftercare H act repair good fixed₂
  have hneed : ∀ x, (gated H gate).Reach D.root x → (K₂.need x ↔ K₁.need x) := fun x hx =>
    ⟨fun h => h.elim Or.inl fun hns => Or.inr fun hs => hns ((hset x hx).mpr hs),
     fun h => h.elim Or.inl fun hns => Or.inr fun hs => hns ((hset x hx).mp hs)⟩
  refine reacts_of_valid (Z := (gated H gate).Reach D.root) (lt := reactLt H K₁ gate)
    (Reach.refl D.root) (wf_of_reacts r) ?_ ?_
  · intro x hx e y hadd hg
    have hv := valid_of_reacts r hx hadd hg
    have hy : (gated H gate).Reach D.root y := Reach.tail hx ⟨e, hadd, hg⟩
    exact ⟨⟨hv.1.1, fun hr hs => hv.1.2 hr ((hset x hx).mp hs)⟩, hy,
      fun hnx hno hny => hv.2.2 ((hneed x hx).mp hnx) hno ((hneed y hy).mp hny)⟩
  · intro x hx hnx
    exact r.move hx ((hneed x hx).mp hnx)

/-- Under exclusive `act`, exclusive `repair`, and non-relabeling `repair`, the same controller
`gate` satisfies the `Q`-strengthened `aftercare` mandate iff it satisfies the original `aftercare`
mandate and every exposed commitment `c` already satisfies `Q c`. -/
theorem strengthen_iff (ex : Exclusive H act) (once : Exclusive H repair)
    (steady : NoRelabel H act repair good) :
    Reacts H (aftercare H act repair good (fun x c => fixed x c ∧ Q c)) gate ↔
    Reacts H (aftercare H act repair good fixed) gate ∧
      ∀ c, Exposed H act good gate c → Q c := by
  constructor
  · intro r
    have hQ : ∀ c, Exposed H act good gate c → Q c := by
      rintro c ⟨hc, x, hx, hxc, hngood⟩
      apply Classical.byContradiction
      intro hnQ
      have hunsx : ¬Settled H act good (fun z d => fixed z d ∧ Q d) x := fun hset =>
        (hset c hc hxc).elim hngood fun hfix => hnQ hfix.2
      rcases r.move hx (Or.inr hunsx) with ⟨d, y, hadd, hno, hg⟩
      have hd_or : act d ∨ repair d := Classical.byContradiction hno
      have hd : repair d := hd_or.elim
        (fun ha => False.elim (Offer.empty ex ⟨ha, y, hadd⟩ c hxc hc))
        id
      have hy : (gated H gate).Reach D.root y := Reach.tail hx ⟨d, hadd, hg⟩
      have hyc : H.seen y c := (H.reach_iff x y).mp (Reach.ofStep hadd.1) c hxc
      have hngoody : ¬good y c := steady x d y c hadd hd hc hxc hngood
      have hunsy : ¬Settled H act good (fun z d => fixed z d ∧ Q d) y := fun hset =>
        (hset c hc hyc).elim hngoody fun hfix => hnQ hfix.2
      rcases r.move hy (Or.inr hunsy) with ⟨f, z, hadd', hno', _⟩
      exact no_more_choices ex once ⟨c, hc, hyc⟩ ⟨d, hd, hadd.2.2⟩ ⟨z, hadd'⟩
        (Classical.byContradiction hno')
    exact ⟨aftercare_transfer (fun x hx => (settled_iff_of_exposed hQ hx).symm) r, hQ⟩
  · rintro ⟨r, hQ⟩
    exact aftercare_transfer (fun x hx => settled_iff_of_exposed hQ hx) r

end Intrinsic.Repair
