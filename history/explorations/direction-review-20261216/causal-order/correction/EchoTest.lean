import FrozenMessages

/-!
# EchoTest: Exact Static Characterization of Post-`x` Local Rescue

Characterizes when a single uniform non-retroactive replacement machine installed at `x`
(without rewriting the stored past `old` or introducing new labels) can guarantee that an
immediately enabled event `e` eventually occurs while a competing immediately enabled event
`f` never occurs:
- `Rescue I x old e f` packages `Install I x old b` with `Wins H x (fun y => ¬H.seen y f) (D.Reach (H.origin e)) b`.
- `rescue_iff` reduces `Rescue I x old e f` to the static counterfactual condition
  `∃ m n : M, m ≠ n ∧ Clear H x (H.origin e) (fun t => ¬H.seen t f) (Echo I x old e m)`.
- `Rescue.distinguishes` records the immediate consequence `inbox I old e ≠ inbox I old f`,
  already forced by `Clear` on `Echo`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S} {H : Presentation D E}

/-- Post-`x` rescue of `e` against `f` by installing one uniform local replacement machine
without rewriting `old`. -/
def Rescue (I : Feed H) (x : S) (old : E → M) (e f : E) : Prop :=
  ∃ b, Install I x old b ∧ Wins H x (fun y => ¬H.seen y f) (D.Reach (H.origin e)) b

variable {I : Feed H} {x y z : S} {old : E → M} {e f : E}

private theorem supported_step {b : E → Prop} (a : AddsOne H f x z) (hf : b f) :
    Supported H x b z := by
  refine ⟨Reach.ofStep a.1, fun d hzd hnxd => ?_⟩
  have hdf : d = f := ((a.seen d).mp hzd).resolve_left hnxd
  exact hdf.symm ▸ hf

private theorem not_permitted_of_clear {g : S} {b : E → Prop}
    (hclear : Clear H x g (fun t => ¬H.seen t f) b) (af : AddsOne H f x z) : ¬b f :=
  fun hbf => (hclear.1 z (supported_step af hbf)).1 af.2.2

private theorem supported_echo_of_const {m : M} {up : (M → Prop) → M} {v : E → M} {t : S}
    (hc : Continues I x old up v)
    (hup : ∀ s, up s = m → s = inbox I old e)
    (ht : Supported H x (fun d => v d = m) t) :
    Supported H x (Echo I x old e m) t := by
  have hmsg : ∀ d, H.seen t d → v d = frozen H x old m d := by
    intro d htd
    by_cases hxd : H.seen x d
    · rw [hc.1 d hxd, frozen_seen hxd old m]
    · rw [ht.2 d htd hxd, frozen_new hxd old m]
  refine ⟨ht.1, fun d htd hnxd => ?_⟩
  have hin : inbox I v d = inbox I (frozen H x old m) d :=
    inbox_congr I d fun p hpd => hmsg p (H.down t (I.earlier hpd) htd)
  have hvd : up (inbox I v d) = m := (hc.2 d hnxd).symm.trans (ht.2 d htd hnxd)
  exact hin.symm.trans (hup (inbox I v d) hvd)

/-- Exact static echo characterization of post-`x` local rescue for two immediately enabled
events `e` and `f`. -/
theorem rescue_iff (ae : AddsOne H e x y) (af : AddsOne H f x z) :
    Rescue I x old e f ↔
      ∃ m n : M, m ≠ n ∧
        Clear H x (H.origin e) (fun t => ¬H.seen t f) (Echo I x old e m) := by
  constructor
  · rintro ⟨b, ⟨up, read, v, hc, hperm⟩, hwin⟩
    rcases (win_target_iff H x (H.origin e) (fun t => ¬H.seen t f) b).mp hwin with ⟨hallow, hclear⟩
    have hre : read (v e) := (hperm e ae.2.1).mp (hallow e (H.seen_origin_self e) ae.2.1)
    have hnrf : ¬read (v f) := fun hrf =>
      not_permitted_of_clear hclear af ((hperm f af.2.1).mpr hrf)
    have hne : v e ≠ v f := fun hEq => hnrf (hEq ▸ hre)
    refine ⟨v e, v f, hne, hclear.subregion fun _ => ?_⟩
    exact echo_le hc (hc.at_step ae).symm fun d hnxd hvd => (hperm d hnxd).mpr (hvd.symm ▸ hre)
  · rintro ⟨m, n, hmn, hclear⟩
    let target : M → Prop := inbox I old e
    let up : (M → Prop) → M := fun s => @ite M (s = target) (Classical.propDecidable _) m n
    have hup_m : ∀ s, up s = m → s = target := by
      intro s
      dsimp only [up]
      cases Classical.propDecidable (s = target) with
      | isTrue h => exact fun _ => h
      | isFalse _ => exact fun hs => False.elim (hmn hs.symm)
    have hup_target : up target = m := by
      dsimp only [up]
      cases Classical.propDecidable (target = target) with
      | isTrue _ => rfl
      | isFalse hn => exact False.elim (hn rfl)
    rcases continues_exists I x old up with ⟨v, hc⟩
    refine ⟨fun d => v d = m, ⟨up, fun a => a = m, v, hc, fun _ _ => Iff.rfl⟩, ?_⟩
    refine (win_target_iff H x (H.origin e) (fun t => ¬H.seen t f) (fun d => v d = m)).mpr ⟨?_, ?_⟩
    · intro d hgd hnxd
      rcases (H.seen_origin_iff e d).mp hgd with rfl | hde
      · exact (hc.at_step ae).trans hup_target
      · exact False.elim (hnxd (ae.ready.2 d hde))
    · exact hclear.subregion fun _ => supported_echo_of_const hc hup_m

/-- Any post-`x` rescue of `e` against `f` requires their current inboxes under `old` to differ. -/
theorem Rescue.distinguishes (h : Rescue I x old e f)
    (ae : AddsOne H e x y) (af : AddsOne H f x z) :
    inbox I old e ≠ inbox I old f := by
  rcases (rescue_iff ae af).mp h with ⟨m, _, _, hclear⟩
  intro hin
  exact not_permitted_of_clear hclear af ((echo_at af I old e m).mpr hin.symm)

end Intrinsic.Repair
