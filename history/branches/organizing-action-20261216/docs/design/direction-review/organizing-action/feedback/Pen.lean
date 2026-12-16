import FirstEvent

/-! Supply one work trace and a separate store of L units. Only
visible ports are used. One unit can be spent per beat while writing. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

structure Pen where
  text : H
  stock : H

namespace Pen

def blank (w : Work) : Pen := ⟨[],w.u⟩

def adding (p : Pen) (hint : Option Bool) :=
  port p.stock ≠ none ∧ (port p.text ≠ none ∨ hint ≠ none)

instance (p : Pen) (hint : Option Bool) : Decidable (adding p hint) := by
  unfold adding; infer_instance

/-- Once the work is active its own port supplies the next sign.
Only the first mark takes a hint from elsewhere. -/
def grow (p : Pen) (hint : Option Bool) : Pen :=
  ⟨inject p.text (single ((port p.text).getD (hint.getD false))),spend p.stock⟩

def fix (p : Pen) (target : Option Bool) : Pen :=
  if port p.text = target ∧ target ≠ none then ⟨inject p.text quiet,p.stock⟩ else p

def tick (p : Pen) (hint target : Option Bool) : Pen :=
  if adding p hint then grow p hint
  else if port p.stock = none then fix p target else p

theorem grows (p : Pen) (hint : Option Bool) :
    size (grow p hint).text = size p.text + 1 ∧
    port (grow p hint).text = some (!((port p.text).getD (hint.getD false))) := by
  by_cases z : port p.text = none
  · simp only [grow,z,Option.getD_none,(silent _).mp z]
    exact ⟨(first_mark _ _ z).2,(first_mark _ _ z).1⟩
  obtain ⟨b,e⟩ : ∃ b, port p.text = some b := Option.ne_none_iff_exists'.mp z
  have u : (grow p hint).text = write p.text := by simp [grow,write,e]
  rw [u,write_size,write_sign _ z,e]
  exact ⟨rfl,rfl⟩

theorem when_full (p : Pen) (hint target : Option Bool) (full : port p.stock = none) :
    tick p hint target = fix p target := by simp [tick,adding,full]

theorem correction (p : Pen) (a : Bool) (live : port p.text ≠ none) :
    port (fix p (some a)).text = some (!a) := by
  obtain ⟨b,e⟩ : ∃ b, port p.text = some b := Option.ne_none_iff_exists'.mp live
  unfold fix
  cases a <;> cases b <;> simp [e,turn_port]

theorem accounting (p : Pen) (hint target : Option Bool) :
    let q := tick p hint target
    size q.text + size q.stock = size p.text + size p.stock ∧
    q.stock.length + size q.stock = p.stock.length + size p.stock ∧
    size p.text ≤ size q.text ∧ q.text.length ≤ p.text.length+1 := by
  dsimp only [tick]
  split
  next act =>
    have nz : size p.stock ≠ 0 := mt (silent _).mpr act.1
    have len : (grow p hint).text.length = p.text.length + 1 := rfl
    have len' : (grow p hint).stock.length = p.stock.length + 1 := rfl
    have left : size (grow p hint).stock = size p.stock-1 := spend_size _
    rw [len,len',left,(grows ..).1]
    omega
  split
  · unfold fix
    split
    · simp [(turn _).1,show (inject p.text quiet).length = p.text.length + 1 by rfl]
    · simp
  · simp

theorem depletion (p : Pen) (hint target : Option Bool)
    (busy : port p.text ≠ none ∨ hint ≠ none) :
    size (tick p hint target).stock = size p.stock - 1 := by
  by_cases full : port p.stock = none
  · rw [when_full _ _ _ full,fix]
    split <;> simp [(silent _).mp full]
  · rw [tick,if_pos (show adding p hint from ⟨full,busy⟩)]
    exact spend_size _

/-- A revision is charged to the work trace. The cost remains bounded
only because the signal used for revision, once present, persists. -/
def Billed (p : Pen) (target : Option Bool) :=
  p.text.length = size p.text ∨
    (p.text.length = size p.text + 1 ∧ port p.stock = none ∧
      ∃ a, target = some a ∧ port p.text = some (!a))

theorem bill (p : Pen) (hint old target : Option Bool) (paid : Billed p old)
    (held : ∀ b, old = some b → target = some b) :
    Billed (tick p hint target) target := by
  rcases paid with exactSize | ⟨len,full,b,e,mark⟩
  · rw [tick]
    split
    · left
      rw [(grows ..).1,← exactSize]
      rfl
    split
    next full =>
      rw [fix]
      split
      next needs =>
        obtain ⟨a,t⟩ : ∃ a, target = some a := Option.ne_none_iff_exists'.mp needs.2
        right
        refine ⟨?_,full,a,t,?_⟩
        · dsimp only
          rw [(turn _).1,← exactSize]
          rfl
        · dsimp only
          rw [turn_port,needs.1,t]
          rfl
      next => exact .inl exactSize
    next => exact .inl exactSize
  · rw [held b e,when_full _ _ _ full,fix,if_neg (by rw [mark]; cases b <;> simp)]
    exact .inr ⟨len,full,b,rfl,mark⟩

end Pen
end Organizing.Ports.Drafts.Feedback.Arrival
