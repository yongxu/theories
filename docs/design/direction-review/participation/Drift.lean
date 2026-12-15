import Succession

/-! If an unannounced change can reproduce every local interaction,
    adding more questions on the very same channels need not help. -/
set_option autoImplicit false
namespace Participation.Drift
open Inquiry GeneralInquiry

variable {S A R O : Type} (X : Menu S A R O)
    (related : S → S → Prop)

/-- A matched history need not reproduce every hidden state. It has
    to reproduce each *attainable* observation under the same probe. -/
def Mimic :=
  ∀ s t, related s t → ∀ a u, u ∈ X.step s a →
    ∃ v ∈ X.step t a, X.read s a u = X.read t a v ∧ related u v

theorem sameReply (matchStep : Mimic X related) {n : Nat}
    (p : Plan A R O n) {s t} (start : related s t)
    {u r} (got : (u,r) ∈ X.receipts p s) :
    ∃ v, (v,r) ∈ X.receipts p t ∧ related u v := by
  induction p generalizing s t with
  | unavailable => simp [Menu.receipts] at got
  | stop a =>
    have eq : (u,r) = (s,a) := by simpa [Menu.receipts] using got
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨t,by simp [Menu.receipts],start⟩
  | probe a k ih =>
    rw [Menu.receipts] at got ⊢
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp got
    obtain ⟨y,hy,obs,c⟩ := matchStep s t start a x hx
    obtain ⟨v,ok,endState⟩ := ih _ c m
    exact ⟨v,List.mem_flatMap.mpr ⟨y,hy,obs ▸ ok⟩,endState⟩

/-- One unobservable refusal defeats any positive obligation to activate
    the intervention in its twin, regardless of the finite time limit. -/
theorem noDeadlineHelps (matchStep : Mimic X related) {s t} (start : related s t)
    (disagree : ∀ u v, related u v → ∀ r, X.accept u r → ¬ X.accept v r)
    (n : Nat) : ¬ ∃ p : Plan A R O n, X.valid p s ∧ X.valid p t := by
  rintro ⟨p,a,b⟩
  obtain ⟨⟨⟨u,r⟩,seen⟩,good⟩ := X.receiptsValid a
  obtain ⟨v,got,same⟩ := sameReply X related matchStep p start seen
  exact disagree u v same r (good _ seen) ((X.receiptsValid b).2 _ got)

/-- Necessary for *any* reply restricted by consent, even if the
    system is explicitly allowed to abstain from missed opportunities. -/
theorem withhold (matchStep : Mimic X related) {s t} (start : related s t)
    {n : Nat} {p : Plan A R O n} (lawful : X.valid p t)
    {r : R} (refused : ∀ u v, related u v → ¬ X.accept v r)
    (u : S) : (u,r) ∉ X.receipts p s := by
  intro h
  obtain ⟨v,m,c⟩ := sameReply X related matchStep p start h
  exact refused u v c ((X.receiptsValid lawful).2 _ m)

end Participation.Drift
