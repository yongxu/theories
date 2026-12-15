import RequiredMoves

/-!
# RepairTarget: Exact Local Realizability for a Concrete Target Configuration

For a concrete target configuration `g` (reaching the up-set `D.Reach g`, without assuming
the current state `x` can reach `g` directly), this module eliminates the existential choice
of completion families `W` from `RequiredMoves`:

- `Clear H x g safe b` characterizes when every `b`-supported continuation from `x` stays
  `safe`, remains compatible (`D.Bounded`) with `g`, and cannot extend forever without
  reaching `D.Reach g`.
- `win_target_iff` proves that `Wins H x safe (D.Reach g) b` holds iff `b` permits every
  event of `g` unseen at `x` and `Clear H x g safe b` holds.
- Across an unknown starting set `X`, `Mandatory L X free g` is the pointwise least local
  permission required by any uniform winning rule, yielding `target_iff`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E : Type u} {D : System S}

/-- Every `b`-supported continuation from `x` remains `safe` and compatible with `g`,
and no infinite `D`-chain of `b`-supported states can evade `D.Reach g` forever. -/
def Clear (H : Presentation D E) (x g : S) (safe : S → Prop) (b : E → Prop) : Prop :=
  (∀ y, Supported H x b y → safe y ∧ D.Bounded y g) ∧
    ¬ Endless D (fun y => Supported H x b y ∧ ¬ D.Reach g y)

/-- `Clear` is preserved when shrinking the permitted event set. -/
theorem Clear.shrink {H : Presentation D E} {x g : S} {safe : S → Prop} {b b' : E → Prop}
    (hc : Clear H x g safe b) (hle : ∀ e, b' e → b e) :
    Clear H x g safe b' := by
  refine ⟨fun y hy => hc.1 y (Supported.mono hle hy), ?_⟩
  rintro ⟨f, hf⟩
  exact hc.2 ⟨f, fun n => ⟨⟨Supported.mono hle (hf n).1.1, (hf n).1.2⟩, (hf n).2⟩⟩

/-- Winning for the concrete target up-set `D.Reach g` is equivalent to permitting every
unseen event of `g` from `x` together with `Clear H x g safe b`. -/
theorem win_target_iff (H : Presentation D E) (x g : S) (safe : S → Prop) (b : E → Prop) :
    Wins H x safe (D.Reach g) b ↔
      (∀ d, H.seen g d → ¬ H.seen x d → b d) ∧ Clear H x g safe b := by
  constructor
  · intro hwin
    rcases test_of_wins hwin with ⟨W, hinc, htest⟩
    have hreach : ∀ y, Supported H x b y → ∃ z, Supported H x b z ∧ D.Reach y z ∧ D.Reach g z := by
      intro y hy
      by_cases hab : Above D W y
      · exact ⟨y, hy, Reach.refl y, htest.stable y hy hab⟩
      · rcases htest.extend y hy hab with ⟨w, hWw, hyw⟩
        have hwSup : Supported H x b w := hinc w hWw
        exact ⟨w, hwSup, hyw, htest.stable w hwSup ⟨w, hWw, Reach.refl w⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro d hgd hnxd
      have hxSup : Supported H x b x :=
        ⟨Reach.refl x, fun _ hxe hnxe => False.elim (hnxe hxe)⟩
      rcases hreach x hxSup with ⟨w, hwSup, _, hgw⟩
      exact hwSup.2 d ((H.reach_iff g w).mp hgw d hgd) hnxd
    · intro y hy
      rcases hreach y hy with ⟨z, _, hyz, hgz⟩
      exact ⟨htest.keep y hy, ⟨z, hyz, hgz⟩⟩
    · rintro ⟨f, hf⟩
      exact htest.ends
        ⟨f, fun n =>
          ⟨⟨(hf n).1.1, fun hab => (hf n).1.2 (htest.stable (f n) (hf n).1.1 hab)⟩, (hf n).2⟩⟩
  · rintro ⟨hallow, hclear⟩
    refine wins_of_test (W := fun y => Supported H x b y ∧ D.Reach g y) (fun _ hw => hw.1) ?_
    refine
      { keep := fun y hy => (hclear.1 y hy).1
        stable := ?_
        extend := ?_
        ends := ?_ }
    · rintro _ _ ⟨_, hw, hwy⟩
      exact hw.2.trans hwy
    · intro y hy _
      rcases H.laws.joins (hclear.1 y hy).2 with ⟨w, hjoin⟩
      have hwSup : Supported H x b w := by
        refine ⟨hy.1.trans hjoin.1, fun e hwe hnxe => ?_⟩
        rcases ((H.join_iff y g w).mp hjoin e).mp hwe with hye | hge
        · exact hy.2 e hye hnxe
        · exact hallow e hge hnxe
      exact ⟨w, ⟨hwSup, hjoin.2.1⟩, hjoin.1⟩
    · rintro ⟨f, hf⟩
      refine hclear.2 ⟨f, fun n => ⟨⟨(hf n).1.1, fun hgf => ?_⟩, (hf n).2⟩⟩
      exact (hf n).1.2 ⟨f n, ⟨(hf n).1.1, hgf⟩, Reach.refl (f n)⟩

section

variable {H : Presentation D E}

/-- Pointwise minimal local permission for reaching `D.Reach g` uniformly from `X`:
`free` events plus every event sharing `L.view` with a non-`free` event of `g` unseen
at some `x` in `X`. -/
def Mandatory (L : Channel H) (X : S → Prop) (free : E → Prop) (g : S) (e : E) : Prop :=
  free e ∨ ∃ d, H.seen g d ∧ ¬ free d ∧ (∃ x, X x ∧ ¬ H.seen x d) ∧ L.view d = L.view e

/-- `Mandatory L X free g` is locally realizable over `L`. -/
theorem mandatory_local (L : Channel H) (X : S → Prop) (free : E → Prop) (g : S) :
    L.can free (Mandatory L X free g) :=
  L.exact_iff.mpr
    ⟨fun t => ∃ d, H.seen g d ∧ ¬ free d ∧ (∃ x, X x ∧ ¬ H.seen x d) ∧ L.view d = t,
      fun _ => Iff.rfl⟩

/-- Every local rule that wins for `D.Reach g` from all `x` in `X` must permit `Mandatory`. -/
theorem mandatory_le {L : Channel H} {X : S → Prop} {free b : E → Prop} {safe : S → Prop} {g : S}
    (loc : L.can free b) (win : ∀ x, X x → Wins H x safe (D.Reach g) b) :
    ∀ e, Mandatory L X free g e → b e := by
  rcases L.exact_iff.mp loc with ⟨read, hread⟩
  intro e he
  rcases he with hfree | ⟨d, hgd, hnfree, ⟨x, hXx, hnxd⟩, hview⟩
  · exact (hread e).mpr (Or.inl hfree)
  · have hbd : b d := ((win_target_iff H x g safe b).mp (win x hXx)).1 d hgd hnxd
    have hreadd : read (L.view d) := ((hread d).mp hbd).resolve_left hnfree
    exact (hread e).mpr (Or.inr (hview ▸ hreadd))

/-- If `Mandatory L X free g` satisfies `Clear` from every `x` in `X`, it wins from all `x` in `X`. -/
theorem mandatory_wins (L : Channel H) (X : S → Prop) (free : E → Prop) (g : S) (safe : S → Prop)
    (ok : ∀ x, X x → Clear H x g safe (Mandatory L X free g)) :
    ∀ x, X x → Wins H x safe (D.Reach g) (Mandatory L X free g) := by
  intro x hXx
  refine (win_target_iff H x g safe (Mandatory L X free g)).mpr ⟨?_, ok x hXx⟩
  intro d hgd hnxd
  by_cases hfree : free d
  · exact Or.inl hfree
  · exact Or.inr ⟨d, hgd, hfree, ⟨x, hXx, hnxd⟩, rfl⟩

/-- Exact characterization of uniform local eventual repair for a concrete target `g`
from an unknown starting state in `X`, without guessing completion families or schedules. -/
theorem target_iff (L : Channel H) (X : S → Prop) (free : E → Prop) (g : S) (safe : S → Prop) :
    (∃ b, L.can free b ∧ ∀ x, X x → Wins H x safe (D.Reach g) b) ↔
      ∀ x, X x → Clear H x g safe (Mandatory L X free g) := by
  constructor
  · rintro ⟨b, hloc, hwin⟩ x hXx
    exact ((win_target_iff H x g safe b).mp (hwin x hXx)).2.shrink (mandatory_le hloc hwin)
  · intro hok
    exact ⟨Mandatory L X free g, mandatory_local L X free g,
      mandatory_wins L X free g safe hok⟩

end

end

end Intrinsic.Repair
