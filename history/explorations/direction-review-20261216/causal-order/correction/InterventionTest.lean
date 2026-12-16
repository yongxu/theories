import InterventionCriterion

/-!
# InterventionTest: Command-Level Intrinsic Tests for Single-Shot Intervention

Eliminates the existential controller and menu-family indexing under `Single H act K` when menus
act through shared command codes `code : E → C` satisfying `Commands act code menu` (passing all
non-`act` events, treating same-code `act` events identically without peeking at hidden event
tokens, and—as an explicit premise—realizing every command subset):
- `Allows`, `SafeCode`, and `Handles` express the physical admissibility and liveness conditions
  on a state group `P : S → Prop`.
- `Commands.handles_iff` equates `Handles H act K code P` with a single menu label working across
  `P`; `Single.criterion_all` and `Single.first_all` specialize `Single.criterion` and
  `Single.first_menus` to `Stage` and `Group`.
- `Single` + `Pass` excludes pre-intervention active probing and post-intervention control of
  non-`act` events; receipt counts include replays (bounding real non-silent deliveries only from
  above, with padding replays allowed mid-run), and the reverse controllers use `Classical.choose`
  (non-algorithmic).
- `command_sets` witnesses `Commands` for `C : Type` (`code = id` recovers the event-level case).
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Intervention

open Intrinsic.System

universe u v

variable {S E M V : Type u} {C : Type v} {D : System S} {B : Type}

/-- Menu family acting through command codes `code : E → C`: every menu passes non-`act` events,
treats same-code `act` events identically, and (explicit premise `all`) realizes every command
subset `P : C → Prop`. -/
structure Commands (act : E → Prop) (code : E → C) (menu : B → E → Prop) : Prop where
  pass : Pass act menu
  same : ∀ b d e, act d → act e → code d = code e → menu b d → menu b e
  all : ∀ P : C → Prop, ∃ b, ∀ d, menu b d ↔ ¬act d ∨ P (code d)

/-- Event `d` is acceptable (`Accept`) at every state in `P`. -/
def Allows (H : Presentation D E) (act : E → Prop) (K : Mandate S E)
    (P : S → Prop) (d : E) : Prop :=
  ∀ x, P x → Accept H act K x d

/-- Command code `c` is safe on `P` when every `act` event with code `c` is acceptable across
`P`. -/
def SafeCode (H : Presentation D E) (act : E → Prop) (K : Mandate S E)
    (code : E → C) (P : S → Prop) (c : C) : Prop :=
  ∀ d, act d → code d = c → Allows H act K P d

/-- Physical criterion for a single command-level menu to handle all states in `P`: every available
non-`act` or free event is acceptable at `x` and (when `act`) has a safe command code across `P`,
and every state in `P` needing service has an offered `act` event with a safe command code. -/
def Handles (H : Presentation D E) (act : E → Prop) (K : Mandate S E)
    (code : E → C) (P : S → Prop) : Prop :=
  (∀ x, P x → ∀ d, Available H d x → (¬act d ∨ K.free d) →
    Accept H act K x d ∧ (act d → SafeCode H act K code P (code d))) ∧
  (∀ x, P x → K.need x → ∃ d, Offer H act x d ∧ SafeCode H act K code P (code d))

/-- States reachable along quiet runs with first-receipt list `ls`. -/
def Group (H : Presentation D E) (act : E → Prop) (route : E → Option M)
    (ls : List M) (x : S) : Prop :=
  Firsts H (quiet act) route x ls

/-- States reachable along quiet runs with first-receipt list `ls` and upper bound `n` on real
non-silent deliveries (matched by receipt counts including mid-run replays). -/
def Stage (H : Presentation D E) (act : E → Prop) (route : E → Option M)
    (ls : List M) (n : Nat) (x : S) : Prop :=
  Counted H (quiet act) route x ls n

variable {H : Presentation D E} {act : E → Prop} {K : Mandate S E} {code : E → C}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {x y : S} {v : V}

/-- Under `Commands act code menu`, `Handles H act K code P` holds iff some menu label works at
every state in `P`. -/
theorem Commands.handles_iff (full : Commands act code menu) {P : S → Prop} :
    Handles H act K code P ↔ ∃ b, ∀ x, P x → WorksAt H act K x (menu b) := by
  constructor
  · intro h
    rcases full.all (SafeCode H act K code P) with ⟨b, hb⟩
    refine ⟨b, fun x hx => ⟨?_, ?_, ?_⟩⟩
    · intro d hav hfree
      by_cases hd : act d
      · exact (hb d).mpr (Or.inr ((h.1 x hx d hav (Or.inr hfree)).2 hd))
      · exact full.pass b d hd
    · intro d hmd
      by_cases hd : act d
      · rcases (hb d).mp hmd with hnact | hsafe
        · exact False.elim (hnact hd)
        · exact hsafe d hd rfl x hx
      · intro y hadd
        exact (h.1 x hx d ⟨y, hadd⟩ (Or.inl hd)).1 y hadd
    · intro hneed
      rcases h.2 x hx hneed with ⟨d, ho, hsafe⟩
      exact ⟨d, ho, (hb d).mpr (Or.inr hsafe)⟩
  · rintro ⟨b, hb⟩
    refine ⟨?_, ?_⟩
    · intro x hx d hav hcond
      have hmd : menu b d := by
        rcases hcond with hnact | hfree
        · exact full.pass b d hnact
        · exact (hb x hx).1 d hav hfree
      refine ⟨(hb x hx).2.1 d hmd, fun hd e he hce z hz => ?_⟩
      exact (hb z hz).2.1 e (full.same b d e hd he hce.symm hmd)
    · intro x hx hneed
      rcases (hb x hx).2.2 hneed with ⟨d, ho, hmd⟩
      exact ⟨d, ho, fun e he hce z hz => (hb z hz).2.1 e (full.same b d e ho.1 he hce.symm hmd)⟩

/-- Under `Commands act code menu`, single-shot live service exists iff every counted stage
satisfies `Handles` (reverse direction via `Classical.choose`, non-algorithmic). -/
theorem Single.criterion_all
    (one : Single H act K) (full : Commands act code menu) :
    CanServe H K menu route ↔ ∀ ls n, Handles H act K code (Stage H act route ls n) := by
  rw [one.criterion full.pass]
  constructor
  · intro h ls n
    exact full.handles_iff.mpr (h ls n)
  · intro h ls n
    exact full.handles_iff.mp (h ls n)

/-- First-receipt memory `(learn, [])` serves a single-shot mandate via `menu` iff every
first-receipt group `Group H act route ls` admits a working menu label (reverse direction via
`Classical.choose`, non-algorithmic). -/
theorem Single.first_menus
    (one : Single H act K) (pass : Pass act menu) :
    (∃ f : List M → B, Serves H K (fixedMenus menu) route learn [] f) ↔
      ∀ ls, ∃ b, ∀ x, Group H act route ls x → WorksAt H act K x (menu b) := by
  constructor
  · rintro ⟨f, ok⟩
    have hrun : ∀ {x : S} {ls : List M}, Firsts H (quiet act) route x ls →
        Running H menu route learn [] f x ls ∧ Unspent H act x := by
      intro x ls hx
      induction hx with
      | start =>
        exact ⟨Reach.refl (D.root, []), fun d hd => False.elim (H.empty d hd)⟩
      | @quiet _ _ d ls _ hadd hq hold ih =>
        have hpush : pushAt route learn d ls = ls := by
          cases hrd : route d with
          | none => simp only [pushAt, hrd]
          | some m =>
            simp only [pushAt, hrd]
            rw [learn, if_pos (hold m hrd)]
        refine ⟨Reach.tail ih.1 (Or.inl ⟨d, hadd, pass (f ls) d hq, hpush.symm⟩), fun e he => ?_⟩
        rcases (hadd.seen e).mp he with hxe | rfl
        · exact ih.2 e hxe
        · exact hq
      | @fresh _ _ d ls m _ hadd hq hrd hnot ih =>
        have hpush : pushAt route learn d ls = m :: ls := by
          simp only [pushAt, hrd]
          rw [learn, if_neg hnot]
        refine ⟨Reach.tail ih.1 (Or.inl ⟨d, hadd, pass (f ls) d hq, hpush.symm⟩), fun e he => ?_⟩
        rcases (hadd.seen e).mp he with hxe | rfl
        · exact ih.2 e hxe
        · exact hq
    intro ls
    refine ⟨f ls, fun x hx => ?_⟩
    rcases hrun hx with ⟨hreach, hfresh⟩
    exact one.test pass ok hreach hfresh
  · intro h
    let f : List M → B := fun ls => Classical.choose (h ls)
    refine ⟨f, ?_⟩
    rcases learned H (quiet act) route with ⟨hobs, hrep⟩
    exact one.from_observer pass (fits := Firsts H (quiet act) route)
      Firsts.start hobs hrep (fun x ls hls => Classical.choose_spec (h ls) x hls)

/-- Under `Commands act code menu`, first-receipt memory `(learn, [])` serves a single-shot
mandate iff every first-receipt group satisfies `Handles`. -/
theorem Single.first_all
    (one : Single H act K) (full : Commands act code menu) :
    (∃ f : List M → B, Serves H K (fixedMenus menu) route learn [] f) ↔
      ∀ ls, Handles H act K code (Group H act route ls) := by
  rw [one.first_menus full.pass]
  constructor
  · intro h ls
    exact full.handles_iff.mpr (h ls)
  · intro h ls
    exact full.handles_iff.mp (h ls)

/-- The unrestricted command-subset menu family on `C : Type` satisfies `Commands` for any `act`
and `code`; setting `code = id` recovers the event-level special case. -/
theorem command_sets {E : Type u} {C : Type} (act : E → Prop) (code : E → C) :
    Commands act code (fun (P : C → Prop) d => ¬act d ∨ P (code d)) :=
  { pass := fun _ _ h => Or.inl h
    same := fun _ _ _ hd _ hcd hmd => by
      rcases hmd with hnact | hp
      · exact False.elim (hnact hd)
      · rw [← hcd]
        exact Or.inr hp
    all := fun P => ⟨P, fun _ => Iff.rfl⟩ }

end Intrinsic.Repair.Receipt.Intervention
