import LiveMessages
import RepairTarget

/-!
# FrozenMessages: Non-Retroactive Local Machine Replacement and Static Echo

Studies installing a single uniform local anonymous-message machine at a history `x`
without rewriting any past message `old` already sent at events seen by `x`:
- `Continues I x old up v` preserves `old` on all events seen at `x` and applies `up`
  uniformly to `inbox I v d` on all unseen events `d`.
- `Install I x old b` captures local realizability of a post-`x` admission rule `b` by
  one such uniform replacement machine and readout.
- `frozen H x old m` substitutes a fixed message `m` for every event unseen at `x` while
  keeping `old` on the seen past; `Echo I x old e m` is the static counterfactual set of
  events whose frozen inbox matches `inbox I old e`.
- `Supported.echo_messages` and `echo_le` show that along any `Echo`-supported continuation
  from `x`, any replacement machine emitting `m` on `inbox I old e` actually emits `m` at
  every unseen event reached.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S} {H : Presentation D E}

/-- Message assignment preserving `old` on the seen past of `x` and updating uniformly
by `up` on every event unseen at `x`. -/
def Continues (I : Feed H) (x : S) (old : E → M) (up : (M → Prop) → M) (v : E → M) : Prop :=
  (∀ d, H.seen x d → v d = old d) ∧ (∀ d, ¬ H.seen x d → v d = up (inbox I v d))

/-- Post-`x` admission rule `b` realized by installing one uniform local replacement machine
and readout without rewriting any past message in `old`. -/
def Install (I : Feed H) (x : S) (old : E → M) (b : E → Prop) : Prop :=
  ∃ (up : (M → Prop) → M) (read : M → Prop) (v : E → M), Continues I x old up v ∧
    ∀ d, ¬H.seen x d → (b d ↔ read (v d))

/-- Counterfactual message assignment keeping `old` on events seen at `x` and fixing `m`
on all unseen events. -/
noncomputable def frozen (H : Presentation D E) (x : S) (old : E → M) (m : M) : E → M :=
  fun d => @ite M (H.seen x d) (Classical.propDecidable _) (old d) m

/-- Static counterfactual permission: events whose inbox under `frozen H x old m` matches
the target inbox `inbox I old e`. -/
def Echo (I : Feed H) (x : S) (old : E → M) (e : E) (m : M) (d : E) : Prop :=
  inbox I (frozen H x old m) d = inbox I old e

variable {I : Feed H} {x y z : S} {old v w : E → M} {up : (M → Prop) → M} {e f : E} {b c : E → Prop}

/-- Every frozen past `old` and replacement update rule `up` admits a causal continuation
by well-founded recursion on `H.net.prec`. -/
theorem continues_exists (I : Feed H) (x : S) (old : E → M) (up : (M → Prop) → M) :
    ∃ v, Continues I x old up v := by
  let F : ∀ d, (∀ p, H.net.prec p d → M) → M :=
    fun d prev =>
      @ite M (H.seen x d) (Classical.propDecidable _) (old d)
        (up (fun t => ∃ p, ∃ hp : I.input p d, prev p (I.earlier hp) = t))
  let v : E → M := (prec_wf H).fix (C := fun _ => M) F
  refine ⟨v, ?_, ?_⟩
  · intro d hxd
    have hfix : v d = F d (fun p _ => v p) :=
      WellFounded.fix_eq (C := fun _ => M) (prec_wf H) F d
    rw [hfix]
    dsimp only [F]
    cases Classical.propDecidable (H.seen x d) with
    | isTrue _ => rfl
    | isFalse hn => exact False.elim (hn hxd)
  · intro d hnxd
    have hfix : v d = F d (fun p _ => v p) :=
      WellFounded.fix_eq (C := fun _ => M) (prec_wf H) F d
    rw [hfix]
    dsimp only [F]
    cases Classical.propDecidable (H.seen x d) with
    | isTrue h => exact False.elim (hnxd h)
    | isFalse _ =>
      apply congrArg up
      funext t
      apply propext
      constructor
      · rintro ⟨p, hp, hEq⟩
        exact ⟨p, hp, hEq⟩
      · rintro ⟨p, hp, hEq⟩
        exact ⟨p, hp, hEq⟩

/-- Two message assignments agreeing on all direct inputs of `e` produce the same inbox at `e`. -/
theorem inbox_congr (I : Feed H) (e : E) (he : ∀ d, I.input d e → v d = w d) :
    inbox I v e = inbox I w e := by
  funext m
  apply propext
  constructor
  · rintro ⟨d, hde, rfl⟩
    exact ⟨d, hde, (he d hde).symm⟩
  · rintro ⟨d, hde, rfl⟩
    exact ⟨d, hde, he d hde⟩

/-- At a one-step occurrence of `e` from `x`, any continuation computes `v e` from `inbox I old e`. -/
theorem Continues.at_step (hc : Continues I x old up v) (ae : AddsOne H e x y) :
    v e = up (inbox I old e) := by
  rw [hc.2 e ae.2.1]
  apply congrArg up
  exact inbox_congr I e fun d hde => hc.1 d (ae.ready.2 d (I.earlier hde))

/-- On events already seen at `x`, `frozen` returns the stored past message `old`. -/
theorem frozen_seen (hx : H.seen x e) (old : E → M) (m : M) : frozen H x old m e = old e := by
  dsimp only [frozen]
  cases Classical.propDecidable (H.seen x e) with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hx)

/-- On events unseen at `x`, `frozen` returns the counterfactual message `m`. -/
theorem frozen_new (hx : ¬H.seen x e) (old : E → M) (m : M) : frozen H x old m e = m := by
  dsimp only [frozen]
  cases Classical.propDecidable (H.seen x e) with
  | isTrue h => exact False.elim (hx h)
  | isFalse _ => rfl

/-- At a one-step occurrence of `f` from `x`, `Echo` reduces to matching `inbox I old f`
with `inbox I old e`. -/
theorem echo_at (ae : AddsOne H f x z) (I : Feed H) (old : E → M) (e : E) (m : M) :
    Echo I x old e m f ↔ inbox I old f = inbox I old e := by
  have hin : inbox I (frozen H x old m) f = inbox I old f :=
    inbox_congr I f fun d hdf => frozen_seen (ae.ready.2 d (I.earlier hdf)) old m
  exact ⟨fun h => hin.symm.trans h, fun h => hin.trans h⟩

/-- Along any `Echo`-supported continuation from `x`, every continuation machine that emits `m`
on `inbox I old e` agrees with `frozen H x old m` on all events seen at `y`. -/
theorem Supported.echo_messages {m : M} (h : Supported H x (Echo I x old e m) y)
    (hc : Continues I x old up v) (hm : up (inbox I old e) = m) :
    ∀ d, H.seen y d → v d = frozen H x old m d := by
  intro d
  refine (prec_wf H).induction (C := fun d => H.seen y d → v d = frozen H x old m d) d ?_
  intro g ih hyg
  by_cases hxg : H.seen x g
  · rw [hc.1 g hxg, frozen_seen hxg old m]
  · have hecho : inbox I (frozen H x old m) g = inbox I old e := h.2 g hyg hxg
    have hin : inbox I v g = inbox I (frozen H x old m) g :=
      inbox_congr I g fun p hpg =>
        ih p (I.earlier hpg) (H.down y (I.earlier hpg) hyg)
    rw [hc.2 g hxg, hin, hecho, hm, frozen_new hxg old m]

/-- Any post-`x` permission `b` admitting every unseen event that emits `m` supports every
`Echo`-supported state from `x`. -/
theorem echo_le {m : M} (hc : Continues I x old up v) (hm : up (inbox I old e) = m)
    (perm : ∀ d, ¬H.seen x d → v d = m → b d)
    (h : Supported H x (Echo I x old e m) y) : Supported H x b y := by
  refine ⟨h.1, fun d hyd hnxd => ?_⟩
  have hvd : v d = m := (h.echo_messages hc hm d hyd).trans (frozen_new hnxd old m)
  exact perm d hnxd hvd

/-- `Clear` is preserved when passing to any permission whose supported region is contained
in the cleared region. -/
theorem Clear.subregion {g : S} {safe : S → Prop} (h : Clear H x g safe b)
    (sub : ∀ y, Supported H x c y → Supported H x b y) : Clear H x g safe c := by
  refine ⟨fun y hy => h.1 y (sub y hy), ?_⟩
  rintro ⟨seq, hseq⟩
  exact h.2 ⟨seq, fun n => ⟨⟨sub (seq n) (hseq n).1.1, (hseq n).1.2⟩, (hseq n).2⟩⟩

end Intrinsic.Repair
