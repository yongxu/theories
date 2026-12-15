import SameTwoViews

/-! A record held by one party and a fresh notice from that party convey different information. Only the second can distinguish a repeated loss without a timestamp. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {n : ℕ} {allow : Call H → Bool}

def asking (s : Scene H) (e : Call H) (n : ℕ) (f : Call H) :=
  decide (incidentTo (layer s e n) f)

theorem participantsAnswer (a : Sound s) (r : Ready s e) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+1)) :
    (∃ rule : Option H → Reports H n → Bool,
      answersWithNotice allow (asking s e n) rule s e x) ↔
      ∀ f ∈ causes s x, allow f = true → incidentTo (layer s e n) f := by
  rw [thoseTheyMiss a r live far]
  constructor
  · intro test f c v
    by_contra no
    exact no (test f c (by simp [silentPart,asking,no,v])).1
  intro k f c v
  have b := (Bool.and_eq_true _ _).mp v
  have y : asking s e n f := decide_eq_true (k f c b.1)
  simp [y] at b

theorem onlyOlderOne {f : Call H} (old : f ∈ s.cuts)
    (seen : incidentTo (layer s e n) f)
    (cause : f ∈ causes s x) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+2)) : ¬Visible s f :=
  fun v => far (oneMoreLayer cause live old seen v)

theorem fromTheirOwn (a : Sound s) (r : Ready s e) (live : x ∈ s.here)
    (far : x ∉ layer s e (n+2))
    (direct : ∀ f, allow f = true → Visible s f) :
    (∃ rule : Reports H n → Bool, withdrawnBy allow rule s e x) ↔
      ∀ f ∈ causes s x, allow f = true → incidentTo (layer s e n) f := by
  have smaller : x ∉ layer s e (n+1) := fun p => far (layerMono r (Nat.le_succ _) p)
  rw [anyRule a r live smaller]
  exact ⟨fun g f c h => (g f c h).1,fun g f c h =>
    ⟨g f c h,fun old => onlyOlderOne old (g f c h) c live far (direct f h)⟩⟩

end Composite.Ties.Returns
