import TrialRecord
import Inquiry
import JointPoll

/-!
The old action, the requested revision and the time consumed by
investigation now concern the same physical task and the same attempts.
A revision may depend on the report, including any timing information
that actually survives. Neither local voters nor the reviser see
unreported hidden circumstances.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Hidden Inquiry
universe u v w z r
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {P : Finset Nat}
  {I : Type v} {T : Type w} {M : Type z} {O : Type r}

theorem reviewable (fr : d.Free) (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    (see : I → P → M) (gate : P → T → Team I → Prop) (mono : ∀ h t, Increasing (gate h t))
    (base : P → T → Prop) (tell : P → T → O → Prop) (left : O → Nat) :
    canWait see gate base tell (fun h _ o => reacts d P (left o) h) ↔
    ∃ teams : P → Team I,
      (∀ h t, ¬ base h t → gate h t (teams h)) ∧
      (∀ h t, called see gate base teams h t → ∃ o, tell h t o) ∧
      ∀ o, SmallCover.Small (left o)
        (fun h => ∃ t, called see gate base teams h t ∧ tell h t o) := by
  rw [resolve mono]
  constructor
  · rintro ⟨teams,must,live,ok⟩
    refine ⟨teams,must,live,fun o => ?_⟩
    obtain ⟨tree,works⟩ := ok o
    refine SmallCover.restrictTo (adapt fr missing (left o) tree) ?_
    rintro h ⟨t,hit,msg⟩
    exact works h t hit msg
  · rintro ⟨teams,must,live,few⟩
    refine ⟨teams,must,live,fun o => ?_⟩
    obtain ⟨tree,works⟩ := (realizable fr missing).mpr (few o)
    exact ⟨tree,fun h t hit msg => (works h).mpr ⟨t,hit,msg⟩⟩

open RosterRevoke OneWindow

/-- Voting takes the first c slots. Without passage the old procedure
gets k attempts. On passage a report is requested at c, with the
remaining attempt budget specified separately for each possible report. -/
def hearing (d : Two G) (P : Finset Nat) (w : T → List Notice) (c k : Nat)
    (old : Plan G) (report : P → O) (left : O → Nat) :=
  canWait (fun (_ : Nat) (h : P) => d.reading (scene d P h))
    (fun _ t => byTime late 2 (w t) c)
    (fun h _ => reacts d P k h old)
    (fun h _ o => o = report h)
    (fun h _ o => reacts d P (left o) h)

/-- Even when every voter receives the entire old scan, a single failed
default forces voting in every case. Whether a review can still succeed
depends on the schedule and the size of each report class. -/
theorem sharedScan [Nonempty T] (fr : d.Free)
    (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    (w : T → List Notice) (c k : Nat) (old : Plan G) (report : P → O) (left : O → Nat)
    (fails : ∃ h, ¬ reacts d P k h old) :
    hearing d P w c k old report left ↔
      (∀ t, byTime late 2 (w t) c JointPoll.all) ∧
      ∀ o, SmallCover.Small (left o) (fun h => o = report h) := by
  rw [hearing,reviewable fr missing _ _ (fun _ _ => grows ..)]
  obtain ⟨x,fail⟩ := fails
  let t₀ := Classical.arbitrary T
  have same (h : P) : d.reading (scene d P x) = d.reading (scene d P h) :=
    funext fun i => propext ((scan fr P x i).trans (scan fr P h i).symm)
  constructor
  · rintro ⟨teams,must,_,few⟩
    refine ⟨fun t => grows _ _ _ _ (fun _ _ => trivial) (must x t fail),fun o => ?_⟩
    apply SmallCover.restrictTo (few o)
    intro h msg
    refine ⟨t₀,?_,msg⟩
    exact grows _ _ _ _ (fun _ yes => ⟨x,⟨t₀,fail⟩,yes,same h⟩) (must x t₀ fail)
  · rintro ⟨time,few⟩
    refine ⟨fun _ => JointPoll.all,fun _ t _ => time t,fun _ _ _ => ⟨_,rfl⟩,fun o => ?_⟩
    exact SmallCover.restrictTo (few o) fun _ hit =>
      let ⟨_,_,msg⟩ := hit
      msg

end JointDecision.Attempts
