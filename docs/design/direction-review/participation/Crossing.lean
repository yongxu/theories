import Dao.Core.Observation

/-! A single optional purchase, now, before a mandatory future obligation.
    The figure needed for that later obligation must be justified separately.
    An external analyst's ability to distinguish individual histories does
    not make their evidence available to the person making this decision. -/
set_option autoImplicit false
namespace Participation.Crossing
variable {E M Y : Type} (report : E → M) (more : E → Y)
    (goal : E → Bool) (later bill funds : E → Nat)

def viable :=
  ∃ buy : M → Bool, ∃ reply : M → Option Y → Bool, ∀ e,
    let take := buy (report e)
    later e + (if take then bill e else 0) ≤ funds e ∧
    reply (report e) (if take then some (more e) else none) = goal e

/-- Affordability and correctness are required simultaneously throughout
    each information class. If the price varies, the cheapest member of a
    class cannot decide to purchase evidence on everyone else's behalf. -/
def ways (m : M) :=
  (∃ a, ∀ e, report e = m → later e ≤ funds e ∧ a = goal e) ∨
  (∃ f : Y → Bool, ∀ e, report e = m → later e + bill e ≤ funds e ∧ f (more e) = goal e)

theorem localIff :
    viable report more goal later bill funds ↔ ∀ m, ways report more goal later bill funds m := by
  constructor
  · rintro ⟨take,reply,h⟩ m
    cases a : take m with
    | false =>
      left
      refine ⟨reply m none,fun e he => ?_⟩
      simpa [he,a] using h e
    | true =>
      right
      refine ⟨fun y => reply m (some y),fun e he => ?_⟩
      simpa [he,a] using h e
  · intro ok
    have per : ∀ m, ∃ p : Bool × (Option Y → Bool), ∀ e, report e = m →
        later e + (if p.1 then bill e else 0) ≤ funds e ∧
        p.2 (if p.1 then some (more e) else none) = goal e := by
      intro m
      rcases ok m with ⟨a,h⟩|⟨f,h⟩
      · exact ⟨(false,fun _ => a),fun e he => by simpa using h e he⟩
      · exact ⟨(true,fun y => y.elim false f),fun e he => by simpa using h e he⟩
    obtain ⟨p,spec⟩ := Classical.axiomOfChoice per
    exact ⟨fun m => (p m).1,fun m => (p m).2,fun e => spec (report e) e rfl⟩

/-- A common reserve and price. Even strategies that buy selectively
    cannot beat this threshold. The later answer can use BOTH readings. -/
theorem priceIff (live : ∃ _ : E, True) (required price cash : Nat) :
    viable report more goal (fun _ => required) (fun _ => price) (fun _ => cash) ↔
    (required ≤ cash ∧ ∃ f : M → Bool, ∀ e, f (report e) = goal e) ∨
    (required + price ≤ cash ∧ ∃ g : M → Y → Bool, ∀ e, g (report e) (more e) = goal e) := by
  constructor
  · rintro ⟨take,reply,h⟩
    by_cases yes : required + price ≤ cash
    · right
      refine ⟨yes,fun m y => reply m (if take m then some y else none),fun e => (h e).2⟩
    · left
      obtain ⟨x,_⟩ := live
      have never (e : E) : take (report e) = false := by
        cases a : take (report e) with
        | false => rfl
        | true => exact False.elim (yes (by simpa [a] using (h e).1))
      exact ⟨by simpa [never x] using (h x).1,fun m => reply m none,
        fun e => by simpa [never e] using (h e).2⟩
  · rintro (⟨afford,f,legal⟩|⟨afford,g,legal⟩)
    · exact ⟨fun _ => false,fun m _ => f m,fun e => by simpa using And.intro afford (legal e)⟩
    · exact ⟨fun _ => true,fun m y => y.elim false (g m),
        fun e => by simpa using And.intro afford (legal e)⟩

theorem conflict {a b : E} (same : report a = report b) (different : goal a ≠ goal b) :
    ¬ ∃ f : M → Bool, ∀ e, f (report e) = goal e := by
  rintro ⟨f,h⟩
  exact different ((h a).symm.trans ((congrArg f same).trans (h b)))

/-- The two outcomes in receipt 356. A confirming second batch separates
    the original pair. It costs 32 and the later review requires 64+33. -/
def sample {H : Type} (w : H → Bool) (answer : H → Bool) (cash : Nat) :=
  viable w answer answer (fun _ => 97) (fun _ => 32) (fun _ => cash)

theorem coarse (b : Nat) :
    sample (fun _ : Bool => false) id b ↔ 129 ≤ b := by
  unfold sample
  rw [priceIff _ _ _ ⟨true,trivial⟩]
  constructor
  · rintro (⟨_,f,h⟩|⟨paid,_⟩)
    · have wrong : true = false := (h true).symm.trans (h false)
      cases wrong
    · exact paid
  · intro paid
    exact .inr ⟨paid,fun _ a => a,fun _ => rfl⟩

theorem alreadyPaid (b : Nat) : sample id (id : Bool → Bool) b ↔ 97 ≤ b := by
  unfold sample
  rw [priceIff _ _ _ ⟨true,trivial⟩]
  constructor
  · rintro (⟨enough,_⟩|⟨paid,_⟩)
    · exact enough
    · omega
  · exact fun yes => .inl ⟨yes,id,fun _ => rfl⟩

/-- The same bit has the opposite interpretation after exchanging the
    two halves. No common dictionary for the two orders at zero extra price. -/
theorem flippedKey (b : Nat) :
    sample (fun e : Bool × Bool => xor e.1 e.2) Prod.fst b ↔ 129 ≤ b := by
  unfold sample
  rw [priceIff _ _ _ ⟨(true,false),trivial⟩]
  constructor
  · rintro (⟨_,f,h⟩|⟨paid,_⟩)
    · have wrong : true = false := (h (true,true)).symm.trans (h (false,false))
      cases wrong
    · exact paid
  · exact fun yes => .inr ⟨yes,fun _ a => a,fun _ => rfl⟩

end Participation.Crossing
