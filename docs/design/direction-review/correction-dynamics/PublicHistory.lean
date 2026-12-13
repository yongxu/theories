import StoredHandoff
import ConstructiveSynthesis.PartialObsSynthesisTheory

/-!
Recover the archived history-policy theorem on the actual paid moves.
First compare safety. Then translate both ways for renewal and
prove a strict separation under storage. Histories begin at a fixed handoff belief. The
policy on lists need not be a function of the latest message alone.
-/
namespace Correction.Course

variable {U Z Y A : Type} (s : Course U Z A)

/-- Only the information supplied to the controller changes. -/
def viewing (read : U → Y) : Course U Y A where
  read := read
  can := s.can
  move := s.move
  next := s.next
  same := s.same
  gives := s.gives

theorem copy {I : U → Prop} {π : Z → A} (read : U → Y) (τ : Y → A)
    (h : s.Produces I π) (agree : ∀ u, s.Reached I π u → τ (read u) = π (s.read u)) :
    (s.viewing read).Produces I τ := by
  have lift {u : U} (hu : (s.viewing read).Reached I τ u) : s.Reached I π u := by
    induction hu with
    | start start => exact .start start
    | @after x y _ edge ih =>
      apply Reached.after ih
      unfold step
      rw [← agree x ih]
      exact edge
  refine ⟨?_,?_,?_⟩
  · intro u hu
    change s.can u (τ (read u))
    rw [agree u (lift hu)]
    exact h.1 _ (lift hu)
  · intro u v hu edge
    change s.move u (τ (read u)) v at edge
    change ¬ s.same u v → s.gives u (τ (read u)) v
    rw [agree u (lift hu)] at edge ⊢
    exact h.2.1 u v (lift hu) edge
  · intro p init path
    apply h.2.2 p init
    intro n
    unfold step
    rw [← agree _ (lift (path.reached init n))]
    exact path n

end Correction.Course

namespace Correction.Paid.Study
open Dao.Core.Persistence ConstructiveSynthesis.PartialObs
noncomputable section

variable {I X J O A : Type} {H : ℕ → Type} [∀ n, Fintype (H n)] [Fintype J]
  (s : Study I X J O A H) (guard : Point X J H → Prop)

/-- An action with a possible interruption cannot guarantee delivery.
The old nonblocking test sees no admissible step for such an action. -/
def game : POGame (Point X J H) A (Sigma H) where
  Step x a y := s.allowed guard x a ∧ s.move.step x a y
  obs y := ⟨y.time,y.record⟩
  Guard := guard

theorem sameUpdate {B : Belief X J H} {a : A} (ok : ∀ x, B x → s.allowed guard x a)
    (z : Sigma H) : beliefNext (s.game guard) B a z = s.update B a z := by
  funext y
  apply propext
  constructor
  · rintro ⟨eq,x,hx,_,step⟩
    exact ⟨x,hx,step,eq⟩
  · rintro ⟨x,hx,step,eq⟩
    exact ⟨eq,x,hx,ok x hx,step⟩

/-- The old game ignores empty updates. The paid model also supplies
a response off support. Downward closure accounts for that difference. -/
theorem archivedSafety (B : Belief X J H) :
    s.viable guard B ↔ B ∈ WinningBelief (s.game guard) := by
  constructor
  · intro h
    apply postfixed_subset_winningBelief (W := s.viable guard) _ h
    intro C good
    obtain ⟨a,ok,more⟩ := (s.renewIff guard C).mp good
    refine ⟨fun x hx => (ok x hx).1, a, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, step⟩ := ((s.allowedIff guard x a).mp (ok x hx)).2.1
      exact ⟨y,ok x hx,step⟩
    · intro z _
      rw [sameUpdate s guard ok z]
      exact more z
  · intro h
    apply gfpGreatest (F := s.renew guard) (K := WinningBelief (s.game guard)) _ B h
    intro C good
    have more := good
    rw [winningBelief_unfold] at more
    obtain ⟨_,a,nonblocking,later⟩ := more
    have ok (x) (hx : C x) : s.allowed guard x a := by
      obtain ⟨_,can,_⟩ := nonblocking x hx
      exact can
    refine ⟨a,ok,?_⟩
    intro z
    rw [← sameUpdate s guard ok z]
    by_cases some : (beliefNext (s.game guard) C a z).Nonempty
    · exact later z some
    · exact winningBelief_downward_closed (fun x hx => (some ⟨x,hx⟩).elim) good

theorem historyIff (B : Belief X J H) :
    s.viable guard B ↔
    ∃ π : List (Sigma H) → A, SafeFrom (s.game guard) B π :=
  (s.archivedSafety guard B).trans (winningBelief_iff_exists_safe_obs_policy ..)

/-- Reconstruct the ordered list of reports since the fixed start.
The prefix already known when choosing the initial policy is omitted. -/
def history (n : Nat) : ∀ t, H t → List (Sigma H)
  | 0, _ => []
  | t+1, z => if t < n then [] else history n t (s.prev t z) ++ [⟨t+1,z⟩]

omit [Fintype J] in
theorem emptyHistory (n : Nat) (z : H n) : s.history n n z = [] := by
  cases n <;> simp [history]

theorem longer {n : Nat} {u v : Point X J H} {a : A} (le : n ≤ u.time)
    (edge : s.move.step u a v) :
    n ≤ v.time ∧ s.history n v.time v.record =
      s.history n u.time u.record ++ [notice u a v] := by
  obtain ⟨o,_,_,y,sent,rfl⟩ := edge
  exact ⟨Nat.le_succ_of_le le, by
    simp [history,Nat.not_lt.mpr le, s.extendsHistory _ _ _ o y sent,notice]⟩

variable (q : Question X J A H)
def publicList (n : Nat) (x : Node X J H) := s.history n x.2.time x.2.record

def byHistory (n : Nat) := (s.course q).viewing (s.publicList n)

/-- For a fixed starting date and shared initial record, every post-
handoff decision using a belief can instead use just the list of
delivered records, and conversely. The actual law and the requirement
at *every* infinite history remain unchanged. -/
theorem historyPassingIff (n : Nat) (z : H n) :
    (∃ π, (s.course q).Produces (fromBelief (s.belief n z)) π) ↔
      ∃ τ, (s.byHistory q n).Produces (fromBelief (s.belief n z)) τ := by
  let B := s.belief n z
  constructor
  · rintro ⟨π,h⟩
    let updateBy (b : Belief X J H) (m : Sigma H) := s.update b (π b) m
    let rebuild (ys : List (Sigma H)) := ys.foldl updateBy B
    let τ (ys : List (Sigma H)) := π (rebuild ys)
    have tracks (u : Node X J H) (hu : (s.course q).Reached (fromBelief B) π u) :
        n ≤ u.2.time ∧ rebuild (s.publicList n u) = u.1 := by
      induction hu with
      | @start u init =>
        obtain ⟨eq,i,_,e⟩ := init
        have e' : u = (B,⟨n,z,s.now i n z⟩) := Prod.ext eq e.symm
        subst u
        exact ⟨Nat.le_refl _,by simp [publicList,rebuild,emptyHistory]⟩
      | @after u v _ edge ih =>
        obtain ⟨le,append⟩ := s.longer ih.1 edge.1
        refine ⟨le,?_⟩
        change (s.history n v.2.time v.2.record).foldl updateBy B = v.1
        rw [append,List.foldl_append]
        change updateBy (rebuild (s.publicList n u)) _ = v.1
        rw [ih.2]
        exact edge.2.symm
    refine ⟨τ,(s.course q).copy (s.publicList n) τ h ?_⟩
    exact fun u hu => congrArg π (tracks u hu).2
  · rintro ⟨τ,h⟩
    classical
    let coherent (b : Belief X J H) (ys : List (Sigma H)) :=
      ∀ v, b v → s.history n v.time v.record = ys
    let π (b : Belief X J H) := if hh : ∃ ys, coherent b ys then τ hh.choose else τ []
    have agrees (u : Node X J H) (hu : (s.byHistory q n).Reached (fromBelief B) τ u) :
        π u.1 = τ (s.publicList n u) := by
      have good : u.1 u.2 ∧ coherent u.1 (s.publicList n u) := by
        induction hu with
        | @start u init =>
          obtain ⟨eq,here⟩ := init
          rw [eq]
          refine ⟨here,?_⟩
          obtain ⟨i,_,e⟩ := here
          intro v hv
          obtain ⟨j,_,rfl⟩ := hv
          rw [publicList,← e]
        | @after x y _ edge ih =>
          rw [show y.1 = (s.advance x (τ (s.publicList n x)) y.2).1 from edge.2]
          refine ⟨⟨x.2, ih.1, edge.1, rfl⟩,?_⟩
          rintro v ⟨w,_,step,eq⟩
          exact congrArg (fun m : Sigma H => s.history n m.1 m.2) eq
      have ex : ∃ ys, coherent u.1 ys := ⟨_,good.2⟩
      exact (dif_pos ex).trans (congrArg τ (ex.choose_spec _ good.1).symm)
    exact ⟨π,(s.byHistory q n).copy Prod.fst π h agrees⟩

end
#print axioms historyPassingIff
#print axioms sameUpdate
#print axioms archivedSafety
#print axioms historyIff
end Correction.Paid.Study

namespace Correction.Signal.Storage
open Correction.Paid Study ConstructiveSynthesis.PartialObs

/-- Even the full history safety theorem is strictly weaker here.
There is a safe history policy at every date. With a masked bit,
no policy observing those same histories can make the handoffs. -/
theorem separation (g : Setup) (l : 0 ≤ g.left) (r : 0 ≤ g.right)
    (hidden : g.report = false) (n : Nat) :
    (∃ π : List (Sigma H) → Act,
      SafeFrom ((stored g).game (fun _ => True)) (atDate g n) π) ∧
    (¬ ∃ π : List (Sigma H) → Act, ((stored g).byHistory (question g) n).Produces
      (fromBelief (atDate g n)) π) := by
  rw [atDate,← (stored g).historyPassingIff,← atDate]
  exact ⟨((stored g).historyIff _ _).mp (safeOnly g l r n).1,
    fun h => Bool.false_ne_true (hidden.symm.trans ((boundary g l r n).mp h).1)⟩

#print axioms separation
end Correction.Signal.Storage
