import Becoming.Testing

/-!
# Carrier fit check, the hard case (row CF, scratch only, not for main)

AI-written (Claude, the session "Theorem management strategy"), 29 November 2026. Does a law stated
on processes reach a web law that turns on the web's couplings? The process law: two runs stay
related where each pair of steps keeps the relation and the moves at each step are related wherever
the runs have been related so far. The web law: `Flow.alike_within_closed`, two flows alike through
every member of a region closed under coupling, at every step.
-/

namespace Becoming
namespace CarrierFit

open Generative

/-! ## The process law -/

/-- **Two runs stay related** where each pair of steps keeps the relation and the moves at each
step are related wherever the runs have been related up to it. -/
theorem runs_related {S S' A A' : Type} {P : Process S A} {P' : Process S' A'}
    (R : S → S' → Prop) (Act : A → A' → Prop)
    (keep : ∀ s s' a a' u u', R s s' → Act a a' → P.step s a u → P'.step s' a' u' → R u u')
    (r : Run P) (r' : Run P') (start : R (r.state 0) (r'.state 0))
    (acts : ∀ n, (∀ k, k ≤ n → R (r.state k) (r'.state k)) → Act (r.act n) (r'.act n)) :
    ∀ n k, k ≤ n → R (r.state k) (r'.state k)
  | 0, k, le => match k, le with
    | 0, _ => start
    | _ + 1, le => absurd le (Nat.not_succ_le_zero _)
  | n + 1, k, le =>
    have ih := runs_related R Act keep r r' start acts n
    match Nat.lt_or_eq_of_le le with
    | .inl before => ih k (Nat.le_of_lt_succ before)
    | .inr same => same ▸
        keep _ _ _ _ _ _ (ih n (Nat.le_refl n)) (acts n ih) (r.step n) (r'.step n)

/-! ## The web law as its case -/

section Web

variable {F C : Type} {L L' : Flow F C} {W W' : Web F C} {obs : F → C → Prop} {region : F → Prop}

/-- The conditions coupled into some member of the region. -/
def Coupled (W : Web F C) (obs : F → C → Prop) (region : F → Prop) (c : C) : Prop :=
  ∃ g, region g ∧ W.CoupledInto obs g c

/-- A flow's levels across its steps, on the conditions coupled into the region, as a process
whose move at a step is the step. -/
def levelProcess (L : Flow F C) (rel : C → Prop) : Process (C → Nat) Nat :=
  ⟨fun l t l' => ∀ c, rel c → l' c + L.taken t c = l c + L.given t c⟩

/-- A flow balancing on what couples into the region is a run of that process. -/
def levelRun (rel : C → Prop) (bal : ∀ t c, rel c → L.BalancesOn W [c] t) :
    Run (levelProcess L rel) :=
  ⟨W.level, fun t => t, fun t c hc => bal t c hc c (.head _)⟩

/-- **Reach blindness where the members respond, from the law of two runs.** -/
theorem alike_within_closed_via_runs
    (balanced : ∀ t g c, region g → W.CoupledInto obs g c → L.BalancesOn W [c] t)
    (balanced' : ∀ t g c, region g → W.CoupledInto obs g c → L'.BalancesOn W' [c] t)
    (closed : ClosedUnder (L.CoupledFrom W obs) region)
    (closed' : ClosedUnder (L'.CoupledFrom W obs) region)
    (present : ∀ t, L.present t = L'.present t)
    (start : ∀ g, region g → ∀ c, W.CoupledInto obs g c → W.level 0 c = W'.level 0 c)
    (responds : ∀ h, region h → ∀ t, W.AlikeThroughUpTo obs h W.level W'.level t →
      ∀ g c, region g → W.CoupledInto obs g c →
        L.take t h c = L'.take t h c ∧ L.give t h c = L'.give t h c) :
    ∀ t g, region g → W.AlikeThrough obs g W.level W'.level t :=
  have alikeOf : ∀ t, (∀ c, Coupled W obs region c → W.level t c = W'.level t c) →
      ∀ g, region g → W.AlikeThrough obs g W.level W'.level t := fun t same g member =>
    ⟨⟨fun admits c requires => Nat.le_trans (admits c requires)
        (Nat.le_of_eq (same c ⟨g, member, .inl ⟨t, requires⟩⟩)),
      fun admits c requires => Nat.le_trans (admits c requires)
        (Nat.le_of_eq (same c ⟨g, member, .inl ⟨t, requires⟩⟩).symm)⟩,
     fun c observed => same c ⟨g, member, .inr observed⟩⟩
  let run := levelRun (L := L) (W := W) (Coupled W obs region)
    fun t c ⟨g, member, registers⟩ => balanced t g c member registers
  let run' := levelRun (L := L') (W := W') (Coupled W obs region)
    fun t c ⟨g, member, registers⟩ => balanced' t g c member registers
  have levels := runs_related (P := levelProcess L (Coupled W obs region))
    (P' := levelProcess L' (Coupled W obs region))
    (fun l l' => ∀ c, Coupled W obs region c → l c = l' c)
    (fun t t' => t = t' ∧ ∀ c, Coupled W obs region c →
      L.taken t c = L'.taken t' c ∧ L.given t c = L'.given t' c)
    (fun _ s' _ _ _ u' same ⟨rfl, agree⟩ step step' c hc =>
      add_right_cancel (L.taken _ c)
        ((step c hc).trans ((congrArg (· + _) (same c hc)).trans
          ((congrArg (s' c + ·) (agree c hc).2).trans
            ((step' c hc).symm.trans (congrArg (u' c + ·) (agree c hc).1.symm))))))
    run run' (fun c ⟨g, member, registers⟩ => start g member c registers)
    (fun n upto => ⟨rfl, fun c ⟨g, member, registers⟩ =>
      have each : ∀ h, h ∈ L.present n →
          L.take n h c = L'.take n h c ∧ L.give n h c = L'.give n h c := fun h mem =>
        Flow.exchange_agrees_within closed closed' (present n) member registers mem
          fun inside => responds h inside n (fun r le => alikeOf r (upto r le) h inside)
            g c member registers
      ⟨(total_congr_on fun h mem => (each h mem).1).trans
          (congrArg (fun as => total as fun h => L'.take n h c) (present n)),
       (total_congr_on fun h mem => (each h mem).2).trans
          (congrArg (fun as => total as fun h => L'.give n h c) (present n))⟩⟩)
  fun t g member => alikeOf t (levels t t (Nat.le_refl t)) g member

/-- The same statement, by the web law. -/
example
    (balanced : ∀ t g c, region g → W.CoupledInto obs g c → L.BalancesOn W [c] t)
    (balanced' : ∀ t g c, region g → W.CoupledInto obs g c → L'.BalancesOn W' [c] t)
    (closed : ClosedUnder (L.CoupledFrom W obs) region)
    (closed' : ClosedUnder (L'.CoupledFrom W obs) region)
    (present : ∀ t, L.present t = L'.present t)
    (start : ∀ g, region g → ∀ c, W.CoupledInto obs g c → W.level 0 c = W'.level 0 c)
    (responds : ∀ h, region h → ∀ t, W.AlikeThroughUpTo obs h W.level W'.level t →
      ∀ g c, region g → W.CoupledInto obs g c →
        L.take t h c = L'.take t h c ∧ L.give t h c = L'.give t h c) :
    ∀ t g, region g → W.AlikeThrough obs g W.level W'.level t :=
  Flow.alike_within_closed balanced balanced' closed closed' present start responds

end Web

end CarrierFit
end Becoming
