import AfterTheNotice
import GenerativeCore

/-! A finite test of starting again. A request goes to the next
turn only. An unused request is not queued. Every source of such a
request can be disabled independently. The supplied environment
can realize a contact even when it has no request of its own. -/
namespace Composite.Ties.Return
open Finset Generative

structure Rule where
  identify : Bool
  atBreak : Bool
  tryNew : Bool
  listen : Bool
  deriving DecidableEq

def full (i : Bool) : Rule := ⟨i,true,true,true⟩
abbrev Window (H : Type*) := Scene H × Marks H
variable {H : Type*} [Group H] [DecidableEq H]

def heard (s : Scene H) (e : Call H) :=
  if enabled s.here e.1 e.2 ∧ child e ∈ s.here then released s (child e) else ∅

/-- Three mechanical sources, without access to the following
requests, the identities of future losses or the intended outcome. -/
def wake (r : Rule) (s : Scene H) (e : Call H) : Marks H :=
  (if r.atBreak then departing r.identify s e else ∅) ∪
  (if r.tryNew then options (act s e) \ s.calls else ∅) ∪
  (if r.listen then heard s e else ∅)

def go (r : Rule) (s : Scene H) (e : Call H) : Window H := (act s e,wake r s e)

def process (r : Rule) : Process (Window H) (Call H) where
  step b e t := e ∈ b.2 ∧ enabled b.1.here e.1 e.2 ∧ t = go r b.1 e

theorem real (r : Rule) (s : Scene H) (e f : Call H) (b : f ∈ wake r s e) :
    enabled (act s e).here f.1 f.2 := by
  simp only [wake,mem_union] at b
  rcases b with (u|u)|u
  · split at u
    · exact ((only_at_the_break _ ..).mp u).2.2.1
    · exact (notMem_empty _ u).elim
  · split at u
    · exact (ready_iff.mpr (mem_sdiff.mp u).1).2
    · exact (notMem_empty _ u).elim
  · split at u
    · unfold heard at u
      split at u
      next h =>
        rw [act,if_pos h.1,if_pos h.2]
        exact (report_iff.mp u).1.2
      · exact (notMem_empty _ u).elim
    · exact (notMem_empty _ u).elim

variable {r : Rule} {s : Scene H} {e f : Call H} {b t : Window H}
  {l : Script H}

theorem permits (r : Rule) (s : Scene H) (e f : Call H) :
    Enabled (process r) (go r s e) f ↔ f ∈ wake r s e :=
  ⟨fun ⟨_,k,_⟩ => k,fun k => ⟨_,k,real _ _ _ _ k,rfl⟩⟩

def Stopped (b : Window H) := b.2 = ∅

/-- A certificate for all possible orders from this state.
Entailment of a next step concerns maximal finite paths. -/
inductive Forced (r : Rule) : Window H → Script H → Window H → Prop
  | quiet {b : Window H} : Stopped b → Forced r b [] b
  | one {b : Window H} {e : Call H} {t : Window H} {l : Script H} : b.2 = {e} → enabled b.1.here e.1 e.2 →
      Forced r (go r b.1 e) l t → Forced r b (e::l) t

theorem Forced.build (g : wake r s e = {f}) (a : Forced r (go r (act s e) f) l t) :
    Forced r (go r s e) (f::l) t :=
  .one g (real _ _ _ _ (g.symm ▸ mem_singleton_self _)) a

theorem Forced.runs (a : Forced r b l t) : Trace (process r) b l t ∧ Stopped t := by
  induction a with
  | quiet h => exact ⟨.nil _,h⟩
  | one g v _ ih => exact ⟨.cons ⟨by rw [g]; simp,v,rfl⟩ ih.1,ih.2⟩

theorem Forced.extend (a : Forced r b l t) {m : Script H} {u : Window H}
    (g : Trace (process r) b m u) :
    ∃ tail, l = m ++ tail ∧ Forced r u tail t := by
  induction a generalizing m with
  | @quiet x h =>
    cases g with
    | nil => exact ⟨[],rfl,.quiet h⟩
    | @cons _ _ _ f _ p _ => exact (notMem_empty f (h ▸ p.1)).elim
  | @one x f y k p q a ih =>
    cases g with
    | nil => exact ⟨_,rfl,.one p q a⟩
    | @cons _ _ _ z _ v m =>
      obtain ⟨s,_,rfl⟩ := v
      rw [p,mem_singleton] at s
      subst z
      obtain ⟨l,o,u⟩ := ih m
      exact ⟨l,by rw [o,List.cons_append],u⟩

theorem Forced.exact (a : Forced r b l t) (m : Script H) :
    Feasible (process r) b m ↔ m <+: l := by
  constructor
  · rintro ⟨u,g⟩
    obtain ⟨l,h,_⟩ := a.extend g
    exact ⟨l,h.symm⟩
  · rintro ⟨z,rfl⟩
    exact feasible_prefix ⟨_,a.runs.1⟩

theorem Forced.finished (a : Forced r b l t) {m : Script H} {u : Window H}
    (g : Trace (process r) b m u) (q : Stopped u) : m = l ∧ u = t := by
  obtain ⟨z,h,k⟩ := a.extend g
  cases k with
  | quiet _ => exact ⟨by rw [h,List.append_nil],rfl⟩
  | one y _ _ => rw [show u.2 = ∅ from q] at y; simp at y

end Composite.Ties.Return
