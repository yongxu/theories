import Inquiry

/-!
A losing position must defeat every reply and every admissible experiment,
including adaptively chosen experiments. A single pair of worlds need not
suffice. The first part concerns arbitrary transition systems. The second
connects it to the repository's executable finite search and its receipts.
-/
set_option autoImplicit false
namespace Participation
open GeneralInquiry Generative Generative.InquirySufficiency Dao.Core.Observation

variable {S A R O : Type} (P : Process S A) (safe : S → A → S → Prop)
    (read : S → A → S → O) (finish : S → R → Prop)

def NoStop (B : S → Prop) := ∀ r, ∃ s, B s ∧ ¬ finish s r

/-- An adversarial certificate. For every experiment, exhibit a state
    where it is unavailable, a bad transition, or a reachable observation
    leaving a smaller losing position. Different probes may fail differently. -/
def Denial : Nat → (S → Prop) → Prop
  | 0, B => InhabitedBelief B ∧ NoStop finish B
  | n+1, B => InhabitedBelief B ∧ NoStop finish B ∧
      ∀ a, (∃ s, B s ∧ ¬ Enabled P s a) ∨
           (∃ s t, B s ∧ P.step s a t ∧ ¬ safe s a t) ∨
           ∃ o, Denial n (after P read B a o)

theorem noStopIff (B : S → Prop) :
    NoStop finish B ↔ ¬ ∃ r, ∀ s, B s → finish s r := by
  classical
  constructor
  · rintro h ⟨r,yes⟩
    obtain ⟨s,bad,ne⟩ := h r
    exact ne (yes s bad)
  · intro h r
    exact Classical.byContradiction fun no => h ⟨r,fun s bs =>
      Classical.byContradiction fun miss => no ⟨s,bs,miss⟩⟩

theorem inadmissible (B : S → Prop) (a : A) :
    (∃ s, B s ∧ ¬ Enabled P s a) ∨ (∃ s t, B s ∧ P.step s a t ∧ ¬ safe s a t) ↔
    ¬ InquiryAdmissible P safe B a := by
  classical
  constructor
  · rintro (⟨s,bs,n⟩|⟨s,t,bs,e,n⟩) yes
    · exact n (yes _ bs).1
    · exact n ((yes _ bs).2 _ e)
  · intro no
    by_cases h : ∃ s, B s ∧ ¬ Enabled P s a
    · exact .inl h
    right
    refine Classical.byContradiction fun ne => ?_
    exact no fun s bs => ⟨Classical.byContradiction fun n => h ⟨s,bs,n⟩,
      fun t e => Classical.byContradiction fun n => ne ⟨s,t,bs,e,n⟩⟩

theorem denialIff (n : Nat) (B : S → Prop) :
    Denial P safe read finish n B ↔ InhabitedBelief B ∧ ¬ Ready P safe read finish n B := by
  classical
  induction n generalizing B with
  | zero =>
    rw [Denial, Ready, noStopIff]
    exact and_congr_right fun b => (show _ from by simp [b])
  | succ n ih =>
    rw [Denial, Ready, noStopIff]
    refine and_congr_right fun live => ?_
    simp only [live, true_and, not_or, not_exists, ← or_assoc, inadmissible]
    refine and_congr_right fun _ => forall_congr' fun a => ?_
    constructor
    · rintro (no|⟨o,deny⟩) ⟨ok,cont⟩
      · exact no ok
      · obtain ⟨⟨w,b⟩,nr⟩ := (ih _).mp deny
        exact (cont o).elim (fun empty => empty w b) nr
    · intro no
      by_cases ok : InquiryAdmissible P safe B a
      · right
        refine Classical.byContradiction fun possible => ?_
        apply no
        refine ⟨ok, fun o => ?_⟩
        by_cases e : InhabitedBelief (after P read B a o)
        · right
          exact Classical.byContradiction fun nready =>
            possible ⟨o,(ih _).mpr ⟨e,nready⟩⟩
        · exact .inl fun t h => e ⟨t,h⟩
      · exact .inl ok

theorem noPlan (n : Nat) (B : S → Prop) :
    Denial P safe read finish n B ↔
      ¬ ∃ p : Plan A R O n, ∀ s, B s → Works P safe read finish p s := by
  classical
  rw [denialIff, readyIff]
  by_cases l : InhabitedBelief B
  · simp [l]
  · have empty : ∀ s, B s → Works P safe read finish (.unavailable (n := n)) s :=
      fun s b => (l ⟨s,b⟩).elim
    simp [l, show ∃ p : Plan A R O n, ∀ s, B s → Works P safe read finish p s
      from ⟨.unavailable,empty⟩]

namespace Finite
open Inquiry
variable (X : Menu S A R O) (n : Nat)

def Block (B : List S) :=
  Denial X.law (fun s a t => X.safe s a t) X.read (fun s r => X.accept s r) n (· ∈ B)

theorem blockIff (B : List S) :
    Block X n B ↔ ¬ ∃ p : Plan A R O n, ∀ s ∈ B, X.valid p s :=
  noPlan _ _ _ _ _ _

theorem upward {B C : List S} (le : B ⊆ C) (h : Block X n B) : Block X n C := by
  rw [blockIff] at h ⊢
  rintro ⟨p,g⟩
  exact h ⟨p,fun s m => g s (le m)⟩

/-- A smallest failing sublist. Minimality concerns membership, not the
    multiplicity of a duplicated historical record. -/
def Minimal (B : List S) :=
  Block X n B ∧ ∀ C : List S, C ⊆ B → C.length < B.length → ¬ Block X n C

theorem findMinimal (B : List S) (h : Block X n B) :
    ∃ C, C ⊆ B ∧ Minimal X n C := by
  classical
  suffices aux : ∀ k, ∀ b : List S, b.length = k → Block X n b →
      ∃ c, c ⊆ b ∧ Minimal X n c from aux B.length B rfl h
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro b m hb
    by_cases ex : ∃ c : List S, c ⊆ b ∧ c.length < b.length ∧ Block X n c
    · obtain ⟨c,l,t,z⟩ := ex
      obtain ⟨d,sub,v⟩ := ih c.length (m ▸ t) c rfl z
      exact ⟨d,fun _ u => l (sub u),v⟩
    · exact ⟨b,fun _ u => u,hb,fun c l t z => ex ⟨c,l,t,z⟩⟩

variable {M : Type} [DecidableEq M] [DecidableEq O]

/-- A handoff works precisely if no possible word pools all the histories
    of one irreducible failure. Empty starting populations are excluded. -/
theorem handoffIff (cover : X.covers) (B : List S) (w : S → M) (live : ∃ s, s ∈ B) :
    X.transfer n B w ↔
    ¬ ∃ m C, Minimal X n C ∧ C ⊆ Menu.mailbox B w m := by
  classical
  constructor
  · intro yes
    rintro ⟨m,C,bad,sub⟩
    apply (blockIff _ _ _).mp bad.1
    refine ⟨X.reader n B w m,fun s h => ?_⟩
    have mem := List.mem_filter.mp (sub h)
    have he : w s = m := of_decide_eq_true mem.2
    exact he ▸ X.readerWorks yes s mem.1
  · intro clean
    refine (X.transferIff cover _ _ _).mpr ⟨live,?_⟩
    apply (GeneralInquiry.sharedIff _ _ _).mpr
    intro m
    refine Classical.byContradiction fun missing => ?_
    have h : Block X n (Menu.mailbox B w m) := by
      apply (blockIff _ _ _).mpr
      rintro ⟨p,hp⟩
      exact missing ⟨p,fun s hs eq => hp s (by simp [Menu.mailbox,hs,eq])⟩
    obtain ⟨c,sub,bad⟩ := findMinimal _ _ _ h
    exact clean ⟨m,c,bad,sub⟩

end Finite
end Participation
