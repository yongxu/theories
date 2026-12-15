import WhoseChild

/-! Two local memories suffice without inactivity or a limit on
duration. A question is indexed by sender k, receiver c and order f.
A separate bit per such question is not a bound on total memory. -/
namespace Composite.Ties.Return.Interval
open Finset Composite.Invitation
variable {H : Type*} [Group H] [DecidableEq H]

/-- What k keeps. k need not know whether the packet was received.
It clears an old record on its own loss or on making c anew. -/
def keep (k c : H) (f : Call H) (u v : Scene H) (involved was : Bool) :=
  decide ((c,f) ∈ send k u v involved ∨
    (was = true ∧ k ∈ v.here ∧
      ¬∃ g ∈ v.parents \ u.parents, touches k g ∧ child g = c))

def senderBit (k c : H) (f : Call H) (s : Scene H) (e : Call H) (was : Bool) :=
  keep k c f (view s {k}) (view (act s e) {k}) (participated e k) was

/-- What c can read in the old private book. No test by c
inspects the book of k or checks the current environment. -/
def receiverBit (k c : H) (r : Book H) :=
  r.any (fun item => item.2 && decide (child item.1 = c ∧ touches k item.1))

variable {s : Scene H} {e f : Call H} {k c : H} {r : Book H}

theorem reads_birth : receiverBit k c r = true ↔ SeenBirth k c r := by
  simp only [receiverBit,List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨⟨g,b⟩,a,t,u,v⟩
    change b = true at t;subst b
    exact ⟨_,a,u,v⟩
  · exact fun ⟨g,a,u,v⟩ => ⟨(g,true),a,rfl,u,v⟩

theorem sender_update (was : Bool) :
    senderBit k c f s e was = true ↔
      (c,f) ∈ sends s (act s e) (participated e) k ∨
      (was = true ∧ k ∈ (act s e).here ∧ ¬NewAt s (act s e) k c) := by
  rw [senderBit,keep,decide_eq_true_iff]
  have m : k ∈ (view (act s e) {k}).here ↔ k ∈ (act s e).here := by simp [view]
  rw [m];rfl

theorem Accurate.at_the_two_ends (a : Accurate c s r) (b : Sound s) :
    ((c,f) ∈ sends s (act s e) (participated e) k ∧ SeenBirth k c (write c s e r)) ↔
    AtStep s e k c f := by
  constructor
  · exact fun ⟨p,d⟩ => ⟨p,(no_wrong_addressee p ((a.step b e).present d)).1⟩
  · rintro ⟨p,q⟩
    have u := (gets_iff.mp q).1
    obtain ⟨_,_,_,g,m,_,t,n⟩ := (sends_iff _).mp p
    have y : child g = c := congrArg Prod.fst n
    exact ⟨p,(a.remembers b k e).mpr (.inl ⟨⟨_,a.2 g m y,y,t⟩,u⟩)⟩

/-- The reference judgement uses the joint occurrence and both
survivals. Neither side is given that judgement or the other's bit. -/
theorem Accurate.two_updates (a : Accurate c s r) (b : Sound s)
    (k : H) (f e : Call H) (old : Bool) :
    (senderBit k c f s e old = true ∧ receiverBit k c (write c s e r) = true) ↔
      AtStep s e k c f ∨ (old = true ∧ receiverBit k c r = true ∧
        k ∈ (act s e).here ∧ c ∈ (act s e).here) := by
  rw [reads_birth,reads_birth,sender_update,or_and_right,a.at_the_two_ends b,a.remembers b]
  have n : SeenBirth k c r → ¬NewAt s (act s e) k c :=
    fun m u => (new_means_new b u).1 (a.present m)
  tauto

end Composite.Ties.Return.Interval
