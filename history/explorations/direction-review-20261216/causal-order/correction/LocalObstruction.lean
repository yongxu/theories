import InterventionTest
import OfferedProfiles

/-!
# LocalObstruction: Command-Level Local-Finiteness Collapse under Single Intervention

For an arbitrary presentation `H`, single-shot mandate `Single H act K`, and shared command codes
`code : E → C` (with no finite-graph, finite-alphabet, or finite-menu assumption):
- `Obstruction` identifies a state `x` in `Group H act route ls` needing service where every
  offered intervention has a command code failing `SafeCode` on that group.
- `forced_common` lifts the first conjunct of `Handles` from counted stages to the whole group.
- `Single.first_iff_clear` characterizes when first-receipt memory `(learn, [])` suffices given
  `CanServe` and `Commands` (`Commands.all` is an explicit premise; `Single` + `Pass` excludes
  pre-intervention probing and post-intervention control of non-`act` events, and the reverse
  controller uses `Classical.choose`).
- `Obstruction.excludes` uses only `Pass` and `code`-invariance (`same`): for any finite command
  set `F : C → Prop`, padded quiet runs (allowing replays mid-run; counts include replays and bound
  real non-silent deliveries only from above) eventually admit an offered intervention while
  excluding all offered events with code in `F`.
- `Single.finite_local` collapses `CanServe` to `(learn, [])` when every unspent state needing
  service offers finitely many command codes.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Intervention

open Intrinsic.System

universe u v

variable {S E M V : Type u} {C : Type v} {D : System S} {B : Type}

/-- State `x` in first-receipt group `ls` obstructs first-receipt service when `x` needs
intervention yet no intervention offered at `x` has a command code safe across the whole group. -/
def Obstruction (H : Presentation D E) (act : E → Prop) (K : Mandate S E)
    (code : E → C) (route : E → Option M) (ls : List M) (x : S) : Prop :=
  Group H act route ls x ∧ K.need x ∧
    ∀ d, Offer H act x d → ¬SafeCode H act K code (Group H act route ls) (code d)

variable {H : Presentation D E} {act : E → Prop} {K : Mandate S E} {code : E → C}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {x : S} {ls : List M}

/-- Every state in a quiet first-receipt group has not yet spent an `act` event. -/
private theorem group_unspent (hx : Group H act route ls x) : Unspent H act x := by
  change Firsts H (quiet act) route x ls at hx
  induction hx with
  | start =>
    exact fun d hd => False.elim (H.empty d hd)
  | quiet _ hadd hq _ ih =>
    intro e he
    rcases (hadd.seen e).mp he with hxe | rfl
    · exact ih e hxe
    · exact hq
  | fresh _ hadd hq _ _ ih =>
    intro e he
    rcases (hadd.seen e).mp he with hxe | rfl
    · exact ih e hxe
    · exact hq

/-- If every counted stage satisfies `Handles`, then any available non-`act` or free event at a
member `x` of `Group H act route ls` is acceptable at `x` and (when `act`) has a command code safe
across the entire first-receipt group. -/
theorem forced_common
    (works : ∀ l n, Handles H act K code (Stage H act route l n))
    (hx : Group H act route ls x)
    {d : E} (av : Available H d x) (req : ¬act d ∨ K.free d) :
    Accept H act K x d ∧ (act d → SafeCode H act K code (Group H act route ls) (code d)) := by
  change Firsts H (quiet act) route x ls at hx
  rcases hx.counted with ⟨nx, hnx⟩
  refine ⟨((works ls nx).1 x hnx d av req).1, ?_⟩
  intro hd e he hce y hy
  change Firsts H (quiet act) route y ls at hy
  rcases hy.counted with ⟨ny, hny⟩
  exact ((works ls (Nat.max nx ny)).1 x (hnx.mono (Nat.le_max_left nx ny)) d av req).2 hd
    e he hce y (hny.mono (Nat.le_max_right nx ny))

/-- Under `Commands act code menu` and an existing live serving controller, first-receipt memory
`(learn, [])` suffices iff no state-group pair forms an `Obstruction`. -/
theorem Single.first_iff_clear
    (one : Single H act K) (full : Commands act code menu) (ok : CanServe H K menu route) :
    (∃ f : List M → B, Serves H K (fixedMenus menu) route learn [] f) ↔
      ¬∃ ls x, Obstruction H act K code route ls x := by
  rw [one.first_all full]
  constructor
  · intro h
    rintro ⟨ls, x, hx, hneed, hno⟩
    rcases (h ls).2 x hx hneed with ⟨d, ho, hsafe⟩
    exact hno d ho hsafe
  · intro hclear ls
    have works : ∀ l n, Handles H act K code (Stage H act route l n) :=
      (one.criterion_all full).mp ok
    refine ⟨?_, ?_⟩
    · intro x hx d av req
      exact forced_common works hx av req
    · intro x hx hneed
      apply Classical.byContradiction
      intro hnone
      exact hclear ⟨ls, x, hx, hneed, fun d ho hsafe => hnone ⟨d, ho, hsafe⟩⟩

/-- At an `Obstruction`, any live serving controller respecting `pass` and `same` (without needing
`Commands.all`) reaches `x` at `pad step init n ls` for all sufficiently large `n` (with replays
inserted mid-run), admits some offered intervention at `x`, and excludes every offered intervention
whose command code belongs to a finite command set `F`. -/
theorem Obstruction.excludes
    (h : Obstruction H act K code route ls x) (one : Single H act K)
    (pass : Pass act menu)
    (same : ∀ b d e, act d → act e → code d = code e → menu b d → menu b e)
    (ok : Serves H K (fixedMenus menu) route step init pick)
    (F : C → Prop) (fin : FinitePred F) :
    ∃ N, ∀ n, N ≤ n →
      Running H menu route step init pick x (pad step init n ls) ∧
      (∃ d, Offer H act x d ∧ menu (pick (pad step init n ls)) d) ∧
      ∀ d, Offer H act x d → F (code d) → ¬menu (pick (pad step init n ls)) d := by
  rcases h with ⟨hx, hneed, hno⟩
  change Firsts H (quiet act) route x ls at hx
  rcases hx.counted with ⟨nx, hnx⟩
  let Q : C → Nat → Prop := fun c k =>
    (∃ d, Offer H act x d ∧ code d = c) →
      ∃ y e, Counted H (quiet act) route y ls k ∧ act e ∧ code e = c ∧ ¬Accept H act K y e
  have hgrow : ∀ c i j, i ≤ j → Q c i → Q c j := by
    intro c i j hij hqi hxc
    rcases hqi hxc with ⟨y, e, hy, he, hce, hna⟩
    exact ⟨y, e, hy.mono hij, he, hce, hna⟩
  have heach : ∀ c, F c → ∃ k, Q c k := by
    intro c _
    by_cases hxc : ∃ d, Offer H act x d ∧ code d = c
    · rcases hxc with ⟨d, ho, rfl⟩
      have hex : ∃ y e, Group H act route ls y ∧ act e ∧ code e = code d ∧ ¬Accept H act K y e := by
        apply Classical.byContradiction
        intro hnone
        exact hno d ho fun e he hce y hy =>
          Classical.byContradiction fun hna => hnone ⟨y, e, hy, he, hce, hna⟩
      rcases hex with ⟨y, e, hy, he, hce, hna⟩
      change Firsts H (quiet act) route y ls at hy
      rcases hy.counted with ⟨k, hk⟩
      exact ⟨k, fun _ => ⟨y, e, hk, he, hce, hna⟩⟩
    · exact ⟨0, fun h => False.elim (hxc h)⟩
  rcases Intrinsic.Repair.bounded_witness fin Q hgrow heach with ⟨nf, hnf⟩
  refine ⟨Nat.max nx nf, fun n hn => ?_⟩
  have hxn : Counted H (quiet act) route x ls n :=
    hnx.mono (Nat.le_trans (Nat.le_max_left nx nf) hn)
  rcases one.bounded pass ok ls n hxn with ⟨hrun, hwx⟩
  refine ⟨hrun, hwx.2.2 hneed, ?_⟩
  intro d ho hfd hmd
  rcases hnf (code d) hfd ⟨d, ho, rfl⟩ with ⟨y, e, hyf, he, hce, hna⟩
  have hyn : Counted H (quiet act) route y ls n :=
    hyf.mono (Nat.le_trans (Nat.le_max_right nx nf) hn)
  have hwy : WorksAt H act K y (menu (pick (pad step init n ls))) :=
    (one.bounded pass ok ls n hyn).2
  have hme : menu (pick (pad step init n ls)) e :=
    same (pick (pad step init n ls)) d e ho.1 he hce.symm hmd
  exact hna (hwy.2.1 e hme)

/-- Under `Commands act code menu` and local finiteness of offered command codes at unspent states
needing service, live service `CanServe` is equivalent to first-receipt memory `(learn, [])`. -/
theorem Single.finite_local
    (one : Single H act K) (full : Commands act code menu)
    (localFin : ∀ x, Unspent H act x → K.need x →
      FinitePred (fun c => ∃ d, Offer H act x d ∧ code d = c)) :
    CanServe H K menu route ↔ ∃ f : List M → B, Serves H K (fixedMenus menu) route learn [] f := by
  constructor
  · intro ok
    rw [one.first_iff_clear full ok]
    rintro ⟨ls, x, hobs⟩
    rcases ok with ⟨W, st, st0, pk, hserves⟩
    have hfin : FinitePred (fun c => ∃ d, Offer H act x d ∧ code d = c) :=
      localFin x (group_unspent hobs.1) hobs.2.1
    rcases hobs.excludes one full.pass full.same hserves
      (fun c => ∃ d, Offer H act x d ∧ code d = c) hfin with ⟨N, hN⟩
    rcases hN N (Nat.le_refl N) with ⟨_, ⟨d, ho, hmd⟩, hexcl⟩
    exact hexcl d ho ⟨d, ho, rfl⟩ hmd
  · rintro ⟨f, ok⟩
    exact ⟨List M, learn, [], f, ok⟩

end Intrinsic.Repair.Receipt.Intervention
