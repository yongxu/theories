import Loop

/-! Each port emits a fixed word without reading the wiring. A crossing
can only permute the two channels, including on the return journey. -/
set_option autoImplicit false
namespace Organizing.Ports
open Dao.Core.Continuation

abbrev Bank := Bool → H
def throughWire (c : Bool) (e : Event) : Event := (e.1,via c e.2)
def passive (F : Bank) : Return := fun c p => (F p).map (throughWire c)

theorem through_net (c : Bool) (w : H) :
    net (w.map (throughWire c)) = if c then -net w else net w := by
  have singleStep (e : Event) : value (throughWire c e) =
      if c then -value e else value e := by
    obtain ⟨a,b⟩ := e
    cases c <;> cases a <;> cases b <;> decide
  induction w with
  | nil => cases c <;> rfl
  | cons e w ih =>
    change net (add (w.map _) (throughWire c e)) = if c then -net (add w e) else net (add w e)
    rw [add_net, add_net, ih, singleStep]
    cases c <;> simp <;> omega

theorem passive_test (F : Bank) :
    Preserves add ask (reply (passive F)) ↔ net (F true) = -net (F false) := by
  rw [local_test]
  simp only [effect,passive,through_net,via]
  constructor
  · exact fun e => e true
  · intro e b
    cases b <;> simp [e]

/-- No gain compensation. Crossed and straight paths can have different
lengths, but equal and opposite net returns force the same step size. -/
theorem passive_opposes (F : Bank) (a b : Nat) :
    Opposing (passive F) a b ↔
      a = b ∧ net (F true) = -(a : Int) ∧ net (F false) = b := by
  simp only [Opposing,effect,passive,through_net,via]
  constructor
  · intro e
    have p : net (F true) = -(a : Int) := e false true
    have q : net (F false) = b := e false false
    have r : -net (F false) = -(a : Int) := e true true
    exact ⟨by omega,p,q⟩
  · rintro ⟨rfl,p,q⟩ c r
    cases c <;> cases r <;> simp [p,q]

def Full (R : Return) :=
  Same (extendStep add (run add (reply R))) (extendAsk ask ask)

private theorem justNet {R : Return} {h k : H} (e : Full R h k) : net h = net k :=
  (old h k).mp (extensionRefines add ask _ ask h k e)

private theorem both {R : Return} {h k : H} (eq : net h = net k) (wc : wire h = wire k) :
    Full R h k := by
  have stable (x y : H) (e : net x = net y ∧ wire x = wire y) (u : H) :
      net (u.foldl add x) = net (u.foldl add y) ∧
      wire (u.foldl add x) = wire (u.foldl add y) := by
    induction u generalizing x y with
    | nil => exact e
    | cons a u ih =>
      apply ih
      obtain ⟨en,ew⟩ := e
      exact ⟨by rw [add_net, add_net, en], by simp [wire,add] at ew ⊢; omega⟩
  apply sameOfClosed (fun x y => net x = net y ∧ wire x = wire y) _ _ h k ⟨eq,wc⟩
  · intro x y e c
    cases c <;> simp only [extendAsk, ask, role, e.1]
  · intro x y e a
    cases a with
    | inl a => exact stable x y e [a]
    | inr b =>
      have rwrd : reply R x b = reply R y b := by
        unfold reply
        rw [routing, routing]
        simp only [role, e.1, e.2]
      simp only [extendStep, run, rwrd]
      exact stable x y e _

private theorem active {F : Bank} (asym : net (F true) ≠ -net (F false))
    {h k : H} (e : Full (passive F) h k) (nz : net h ≠ 0) : wire h = wire k := by
  have v := justNet e
  have nxt := justNet (R:=passive F) (sameStep e (.inr ()))
  simp only [extendStep, run, append_net, v, Int.add_right_inj, sent, role] at nxt
  rw [v] at nz
  cases hs : sign (net k) with
  | none => exact False.elim (nz ((sign_none _).mp hs))
  | some r =>
    rw [hs] at nxt
    cases r <;> cases ch : wire h <;> cases ck : wire k <;> try rfl
    all_goals simp [ch,ck,effect,passive,via,through_net] at nxt
    all_goals omega

/-- When the returns fail to balance, all old net classes split into
exactly two. Even a silent trace can be reactivated by an external event. -/
theorem extra_bit {F : Bank} (asym : net (F true) ≠ -net (F false)) (h k : H) :
    Full (passive F) h k ↔ net h = net k ∧ wire h = wire k := by
  refine ⟨fun e => ⟨justNet e,?_⟩, fun p => both p.1 p.2⟩
  by_cases nz : net h ≠ 0
  · exact active asym e nz
  · have e' : Full (passive F) (add h (single true)) (add k (single true)) :=
      sameStep e (.inl (single true))
    have w := active asym e' (by rw [add_net]; have v : value (single true) = 1 := rfl; omega)
    simp [wire,add] at w ⊢
    omega

end Organizing.Ports
