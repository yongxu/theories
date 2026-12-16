import FiveNecessary

/-!
# DecisionCost: Four-Signal Lower Bound from Pre-Commitment Choice Alone

Shows that a single uniform anonymous update rule `up : (M → Prop) → M` acting over the physical
output bus `outputs B.grow.model` already requires at least four pairwise distinct signal values
even when:
- the local readout `read : M → (M → Prop) → Prop` is allowed to vary with each anchored
  background `B : Background T`, and
- correctness is only required at offered choice points where neither action (`first`, `second`)
  nor the repair event `fixup T` has occurred yet (reachable via free evidence steps below
  `B.clear`).

Concretely:
- `Decides up` requires every anchored background `B` to admit `(v, read)` matching `wanted` on
  `EitherAct (.inr first) (.inr second)` at `fixup T`-unspent offered states.
- `Decides.distinguishes` derives `Distinguishes up` from `B.clear`, `B.grow.openPair.below`,
  recipient-independence of `outputs`, and `B.sinks`.
- `Decides.four` lifts `Decides.distinguishes` through `Distinguishes.works` and `four_necessary`
  to four pairwise distinct values at `B.grow.p`, `B.grow.d`, `report`, and `review`.

Scope limit: this lower bound applies specifically to a single fixed anonymous set-message update
rule `up` over the `Expansion` template family (with background-dependent readouts) and does not
make claims outside this template structure.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {M : Type u}

/-- A uniform anonymous update rule `up` decides pre-commitment choices over the output bus when
every anchored background `B` admits a causal signal assignment `v` and a (possibly
background-dependent) readout `read` matching `wanted` at every `fixup T`-unspent state where
`first` or `second` is offered (so neither action nor repair has occurred yet). -/
def Decides (up : (M → Prop) → M) : Prop :=
  ∀ {T : Type u} (B : Background T), Anchored B →
    ∃ (v : Node (Plus T) → M) (read : M → (M → Prop) → Prop),
      Signals (immediate B.grow.model) up v ∧
      ∀ x d, Unspent B.grow.model (fun e => e = fixup T) x →
        Offer B.grow.model (EitherAct (.inr first) (.inr second)) x d →
        (runOn B.grow.model (outputs B.grow.model) (.inr first) (.inr second) (fixup T) v read x d ↔
          wanted (.inr first) (.inr second)
            (disputed B.grow.model (.inr report) (.inr review)) x d)

/-- Pre-commitment choice correctness over `outputs B.grow.model` on anchored backgrounds forces
`up` to separate `first` from `second` and `report` from `review`. -/
theorem Decides.distinguishes {up : (M → Prop) → M} (h : Decides up) : Distinguishes up := by
  intro T B trim
  rcases h B trim with ⟨v, read, hv, hdec⟩
  rcases B.clear with ⟨l, hbl, hlq, hls, hnoFixL⟩
  rcases B.grow.openPair.below l hbl hlq hls with ⟨_, y, _, z, hfwd, _, hzl⟩
  have hnoFixZ : Unspent B.grow.model (fun e => e = fixup T) z :=
    fun d hzd => hnoFixL d ((B.grow.model.reach_iff z l).mp hzl d hzd)
  have hnoFixY : Unspent B.grow.model (fun e => e = fixup T) y :=
    fun d hyd => hnoFixZ d ((B.grow.model.reach_iff y z).mp (Reach.ofStep hfwd.second.1) d hyd)
  have hy_disp : disputed B.grow.model (.inr report) (.inr review) y :=
    ⟨hfwd.first.2.2, hfwd.second.2.1⟩
  have hnz_disp : ¬disputed B.grow.model (.inr report) (.inr review) z :=
    fun hd => hd.2 hfwd.second.2.2
  have hny1 : ¬read (v (.inr first))
      (notice (outputs B.grow.model) (record B.grow.model v y) (.inr first)) := by
    intro hread
    rcases (hdec y (.inr first) hnoFixY ⟨Or.inl rfl, hfwd.middle.1⟩).mp (Or.inr hread) with
      ⟨_, hndisp⟩ | ⟨h12, _⟩
    · exact hndisp hy_disp
    · cases h12
  have hy2 : read (v (.inr second))
      (notice (outputs B.grow.model) (record B.grow.model v y) (.inr second)) := by
    rcases (hdec y (.inr second) hnoFixY ⟨Or.inr rfl, hfwd.middle.2⟩).mpr
        (Or.inr ⟨rfl, hy_disp⟩) with hfree | hread
    · exact False.elim (hfree (Or.inl (Or.inr rfl)))
    · exact hread
  have hz1 : read (v (.inr first))
      (notice (outputs B.grow.model) (record B.grow.model v z) (.inr first)) := by
    rcases (hdec z (.inr first) hnoFixZ ⟨Or.inl rfl, hfwd.finish.1⟩).mpr
        (Or.inl ⟨rfl, hnz_disp⟩) with hfree | hread
    · exact False.elim (hfree (Or.inl (Or.inl rfl)))
    · exact hread
  refine ⟨v, hv, ?_, ?_⟩
  · intro heq
    have hsame12 : notice (outputs B.grow.model) (record B.grow.model v y) (.inr first) =
        notice (outputs B.grow.model) (record B.grow.model v y) (.inr second) := by
      funext m
      exact propext ⟨fun ⟨e, hC, hy, hve⟩ => ⟨e, hC, hy, hve⟩,
                     fun ⟨e, hC, hy, hve⟩ => ⟨e, hC, hy, hve⟩⟩
    rw [heq, hsame12] at hny1
    exact hny1 hy2
  · intro heq
    have hq_out : outputs B.grow.model (.inr report) (.inr first) :=
      (B.sinks trim (.inr report) (.inr first)).mpr (Or.inr ⟨report, rfl⟩)
    have hsame_yz : notice (outputs B.grow.model) (record B.grow.model v z) (.inr first) =
        notice (outputs B.grow.model) (record B.grow.model v y) (.inr first) := by
      funext m
      apply propext
      rw [notice_add hfwd.second m]
      constructor
      · rintro (hm | ⟨_, hvm⟩)
        · exact hm
        · exact ⟨.inr report, hq_out, hfwd.first.2.2, heq.trans hvm⟩
      · intro hm
        exact Or.inl hm
    rw [hsame_yz] at hz1
    exact hny1 hz1

/-- Any uniform anonymous update rule `up` deciding pre-commitment choices over the output bus
(even with background-dependent readouts) forces at least four pairwise distinct signals at
`B.grow.p`, `B.grow.d`, `report`, and `review`. -/
theorem Decides.four {up : (M → Prop) → M} (h : Decides up) {T : Type u} (B : Background T)
    {v : Node (Plus T) → M} (hv : Signals (immediate B.grow.model) up v) :
    let x := v (.inl B.grow.p)
    let y := v (.inl B.grow.d)
    let r := v (.inr report)
    let s := v (.inr review)
    x ≠ y ∧ x ≠ r ∧ x ≠ s ∧ y ≠ r ∧ y ≠ s ∧ r ≠ s :=
  four_necessary up (fun B => Distinguishes.works (Decides.distinguishes h) B) B.grow hv

end Intrinsic.Repair.Expansion
