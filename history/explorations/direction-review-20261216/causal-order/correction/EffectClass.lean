import LiveService

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M N V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {supply : B → S → E → Prop} {K : Mandate S E}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {route' : E → Option N} {step' : N → V → V}

private theorem echoes_mono {ls ls' : List M} {v w : V}
    (hsub : ∀ m, m ∈ ls → m ∈ ls') (h : Echoes step ls v w) : Echoes step ls' v w := by
  induction h with
  | same => exact Echoes.same _
  | add _ hm ih => exact Echoes.add ih (hsub _ hm)

private theorem Burst.addSeen {x : S} {v w : V} {d : E}
    (b : Burst H route step x v w) (hd : H.seen x d) :
    Burst H route step x v (pushAt route step d w) := by
  cases hrd : route d with
  | none =>
    simp only [pushAt, hrd]
    exact b
  | some m =>
    simp only [pushAt, hrd]
    rcases b with ⟨ls, hseen, hech⟩
    refine ⟨m :: ls, ?_,
      Echoes.add (echoes_mono (fun _ hm => List.Mem.tail m hm) hech) (List.Mem.head ls)⟩
    intro m' hm'
    cases hm' with
    | head => exact ⟨d, hd, hrd⟩
    | tail _ hmls => exact hseen m' hmls

private theorem burst_of_eq (eq : pushAt route step = pushAt route' step')
    {x : S} {v w : V} (b : Burst H route step x v w) :
    Burst H route' step' x v w := by
  rcases b with ⟨ls, hseen, hech⟩
  induction hech with
  | same => exact Burst.same H route' step' x _
  | add _ hm ih =>
    rcases hseen _ hm with ⟨d, hd, hrd⟩
    have hb := Burst.addSeen ih hd
    rw [← eq] at hb
    simp only [pushAt, hrd] at hb
    exact hb

private theorem burst_eq (eq : pushAt route step = pushAt route' step') :
    Burst H route step = Burst H route' step' := by
  funext x v w
  exact propext ⟨burst_of_eq eq, burst_of_eq eq.symm⟩

private theorem driven_eq (eq : pushAt route step = pushAt route' step') :
    driven H supply route step init pick = driven H supply route' step' init pick := by
  simp only [driven, eq]

private theorem pulse_eq (eq : pushAt route step = pushAt route' step') :
    pulse H K supply route step init pick = pulse H K supply route' step' init pick := by
  have hb : Burst H route step = Burst H route' step' := burst_eq eq
  simp only [pulse, hb, eq]

private theorem serves_of_eq (eq : pushAt route step = pushAt route' step')
    (h : Serves H K supply route step init pick) :
    Serves H K supply route' step' init pick := by
  have hd : driven H supply route step init pick = driven H supply route' step' init pick :=
    driven_eq eq
  have hp : pulse H K supply route step init pick = pulse H K supply route' step' init pick :=
    pulse_eq eq
  exact
    { free := fun z hz => by
        rw [← hd] at hz
        exact h.free z hz
      safe := fun z hz => by
        rw [← hd] at hz
        exact h.safe z hz
      progress := fun z hz => by
        rw [← hd] at hz
        rw [← hp]
        exact h.progress z hz }

/-- Live reactive service depends on receipt routing and stepping only through the induced
per-event memory effect `pushAt route step`. -/
theorem serves_same_effect (eq : pushAt route step = pushAt route' step') :
    Serves H K supply route step init pick ↔ Serves H K supply route' step' init pick :=
  ⟨serves_of_eq eq, serves_of_eq eq.symm⟩

/-- Recoding routed messages through any map `code : M → N` preserves live reactive service
whenever the stepping action factors through `code`. -/
theorem serves_code_iff (code : M → N) (push : N → V → V) :
    Serves H K supply (fun e => (route e).map code) push init pick ↔
    Serves H K supply route (fun m => push (code m)) init pick := by
  apply serves_same_effect
  funext e v
  dsimp only [pushAt]
  cases route e with
  | none => rfl
  | some _ => rfl

end Intrinsic.Repair.Receipt
