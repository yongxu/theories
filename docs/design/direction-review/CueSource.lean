import ProbeLimit
import Dao.Core.Composition

/-!
# When can the observer replace preview by waiting?

Only centre outputs matter. The source has a fixed autonomous transition
and output, both hidden. A common bound on *all* its reachable states
includes any transient before the eventual cycle.
-/

namespace CueSource

open Dao.Core.Arithmetic
open LocalPeriod (History)
open SharedCue (gap)
open AfterProbe (Late)
open ProbeChoice
open ProbeLimit (wave Simple)

variable {x y : History} {N k n q : Nat}

/-- Labels describe the actual run, not publicly observed states.
Equal labels force equal outputs and equal successor labels. Thus the
transition and output are single valued on every visited label. -/
def Source (x : History) (N : Nat) :=
  ∃ state : Nat → Nat, (∀ n, state n < N) ∧
    ∀ i j, state i = state j → x i 0 = x j 0 ∧ state (i+1) = state (j+1)

def Bounded (N : Nat) (x : History) := Late x ∧ Source x N

def FiniteSource (x : History) := Late x ∧ ∃ N, Source x N

private theorem wrap (p : Bool) : ∀ n, wave p (n % 4) = wave p n
  | 0 | 1 | 2 | 3 => rfl
  | n+4 => by rw [modAddSelf 4 (Nat.succ_pos _)]; exact wrap p n

private theorem nextTick : ∀ n : Nat, (n+1) % 4 = (n%4+1) % 4
  | 0 | 1 | 2 | 3 => rfl
  | n+4 => by
    rw [show n+4+1 = n+1+4 from Nat.add_right_comm _ _ _,
        modAddSelf 4 (Nat.succ_pos _),modAddSelf 4 (Nat.succ_pos _) n]
    exact nextTick n

/-- Each lower-bound witness has its own finite machine. No source is
allowed to wait for a decision and then change the word on the fly. -/
theorem autonomous {r : Nat} {p : Bool} (tail : ∀ n, x (r+n) 0 = wave p n) :
    Source x (r+4) := by
  let code (i : Nat) := if i < r then i else r + (i-r) % 4
  have cycle (i : Nat) : code (r+i) = r + i % 4 := by
    unfold code
    rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),addSubCancelLeft]
  refine ⟨code,?_,?_⟩
  · intro n
    rcases Nat.lt_or_ge n r with a|a
    · unfold code
      rw [if_pos a]
      exact Nat.lt_of_lt_of_le a (Nat.le_add_right _ _)
    obtain ⟨i,rfl⟩ := gap a
    rw [cycle]
    exact Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos 3)) _
  · intro i j same
    have early (a b : Nat) (h : a < r) (e : code a = code b) : a = b := by
      rcases Nat.lt_or_ge b r with f|f
      · unfold code at e
        rw [if_pos h,if_pos f] at e
        exact e
      obtain ⟨b,rfl⟩ := gap f
      rw [cycle,show code a = a from if_pos h] at e
      exact False.elim (Nat.not_le_of_lt h (e.symm ▸ Nat.le_add_right _ _))
    rcases Nat.lt_or_ge i r with a|a
    · obtain rfl := early i j a same
      exact ⟨rfl,rfl⟩
    rcases Nat.lt_or_ge j r with b|b
    · obtain rfl := early j i b same.symm
      exact ⟨rfl,rfl⟩
    obtain ⟨a₁,rfl⟩ := gap a
    obtain ⟨b₁,rfl⟩ := gap b
    rw [cycle,cycle] at same
    have e := addLeftCancel same
    constructor
    · rw [tail,tail]
      exact (wrap _ _).symm.trans ((congrArg (wave p) e).trans (wrap _ _))
    · rw [Nat.add_assoc,Nat.add_assoc,cycle,cycle,nextTick a₁,nextTick b₁,e]

theorem finite (g : Simple x) : FiniteSource x := by
  refine ⟨ProbeLimit.late g,?_⟩
  obtain ⟨_,_,r,_,tail⟩ := g
  exact ⟨r+4,autonomous tail⟩

/-- The quantifier over the size is inside the description of each
history. No one rule can succeed with eight ticks of preview. -/
theorem unbounded {f : Plan} (a : Total f FiniteSource) (w : Sound f FiniteSource)
    (h : Ahead f FiniteSource 8) : False :=
  ProbeLimit.eight (f := f) (fun _ _ z _ g => a z (finite g))
    (fun _ _ z _ g => w z (finite g))
    (fun _ _ _ _ _ _ g d => h (finite g) (finite d))

def Repeats (x : History) (N q : Nat) :=
  0 < q ∧ q ≤ N ∧ ∀ n, N ≤ n → x n 0 = x (n-q) 0

theorem repeats (h : Source x N) : ∃ q, Repeats x N q := by
  obtain ⟨state,small,step⟩ := h
  obtain ⟨i,j,lt,le,same⟩ := Dao.Core.Composition.natPigeonholeBounded N state
    (fun n _ => small n)
  have again (k : Nat) : state (i+k) = state (j+k) := by
    induction k with
    | zero => exact same
    | succ k ih => exact (step _ _ ih).2
  refine ⟨j-i,subPosOfLt lt,Nat.le_trans (Nat.sub_le _ _) le,?_⟩
  intro n e
  obtain ⟨k,rfl⟩ := gap (Nat.le_trans le e)
  have whereTo : j+k-(j-i) = i+k := by
    rw [show j + k = i+k+(j-i) by rw [Nat.add_right_comm,addSubOfLe (Nat.le_of_lt lt)],
      addSubCancel]
  rw [whereTo]
  exact (step _ _ (again k)).1.symm

/-- Test a proposed lag only against observed readings, at dates
N through N+k-1. No transition table or period is supplied. -/
def agrees (x : History) (N q : Nat) : Nat → Bool
  | 0 => true
  | k+1 => agrees x N q k && (x (N+k) 0 == x (N+k-q) 0)

private theorem test : agrees x N q k = true ↔
    ∀ i, i < k → x (N+i) 0 = x (N+i-q) 0 := by
  induction k with
  | zero => exact ⟨fun _ _ e => False.elim (Nat.not_lt_zero _ e),fun _ => rfl⟩
  | succ k ih =>
    rw [agrees]
    constructor
    · intro e i l
      obtain ⟨a,b⟩ := andTrueIff.mp e
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|d
      · exact eq_of_beq b
      · exact ih.mp a _ d
    · intro g
      exact andTrueIff.mpr ⟨ih.mpr (fun i d => g i (Nat.lt_succ_of_lt d)),
        beq_iff_eq.mpr (g _ (Nat.lt_succ_self _))⟩

/-- A successful test is enough for the entire remaining output,
even if this lag is not a period of the hidden states. -/
theorem valid (h : Source x N) (l : 0 < q) (m : q ≤ N)
    (yes : agrees x N q N = true) : Repeats x N q := by
  obtain ⟨p,a,b,z⟩ := repeats h
  refine ⟨l,m,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d
    rcases Nat.lt_or_ge n (N+N) with w|w
    · obtain ⟨i,rfl⟩ := gap d
      exact test.mp yes i (ltOfAddLtAddLeft w)
    have u : N ≤ n-p := leSubOfAddLe (Nat.le_trans (Nat.add_le_add_right b _) w)
    have v : N ≤ n-q := leSubOfAddLe (Nat.le_trans (Nat.add_le_add_right m _) w)
    exact (z n d).trans ((ih (n-p) (Nat.sub_lt_self a (Nat.le_trans b d)) u).trans
      ((congrArg (fun j => x j 0) (show n-p-q = n-q-p by
        rw [subSub,subSub,Nat.add_comm p q])).trans (z (n-q) v).symm))

/-- Scan down to 1. Zero denotes failure when the given bound is wrong. -/
def findLag (x : History) (N : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if agrees x N (k+1) N then k+1 else findLag x N k

theorem learned (h : Source x N) : Repeats x N (findLag x N N) := by
  obtain ⟨q,l,m,z⟩ := repeats h
  have good : agrees x N q N = true :=
    test.mpr fun _ _ => z _ (Nat.le_add_right _ _)
  have scan (k : Nat) (a : q ≤ k) (b : k ≤ N) : Repeats x N (findLag x N k) := by
    induction k with
    | zero => exact False.elim (Nat.not_lt_of_ge a l)
    | succ k ih =>
      rw [findLag]
      split
      · rename_i yes
        exact valid h (Nat.succ_pos _) b yes
      · rename_i no
        rcases Nat.eq_or_lt_of_le a with rfl|d
        · contradiction
        · exact ih (Nat.le_of_lt_succ d) (Nat.le_of_succ_le b)
  exact scan N m (Nat.le_refl _)

/-- Rewind to an already observed index, one whole lag at a time.
The distance into the future is a sufficient recursion bound. -/
def rewind (q t : Nat) : Nat → Nat → Nat
  | 0, n => n
  | j+1, n => if n ≤ t then n else rewind q t j (n-q)

private theorem replay {t : Nat} (a : Repeats x N q) (h : N ≤ t)
    (k n : Nat) (l : n ≤ t+k) :
    rewind q t k n ≤ t ∧ x n 0 = x (rewind q t k n) 0 := by
  induction k generalizing n with
  | zero => exact ⟨l,rfl⟩
  | succ k ih =>
    rw [rewind]
    split
    · rename_i d
      exact ⟨d,rfl⟩
    · rename_i d
      have g := Nat.le_trans h (Nat.le_of_lt (Nat.lt_of_not_ge d))
      have z : n-q ≤ t+k := by
        apply subLeOfLeAdd
        rw [Nat.add_comm q]
        exact Nat.le_trans l (Nat.add_le_add_left a.1 (t+k))
      obtain ⟨w,e⟩ := ih _ z
      exact ⟨w,(a.2.2 n g).trans e⟩

def index (x : History) (N t k : Nat) :=
  rewind (findLag x N N) t k (t+k)

/-- The permission to read the future can be dropped. The calculated
address points into the available record, for every future offset k. -/
theorem address (h : Source x N) {t : Nat} (d : N+N ≤ t+1) (k : Nat) :
    index x N t k ≤ t ∧ x (t+k) 0 = x (index x N t k) 0 := by
  have e : N ≤ t := by
    obtain ⟨state,r,_⟩ := h
    have z := r 0
    have l : N+1 ≤ t+1 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.lt_of_le_of_lt (Nat.zero_le _) z) _) d
    exact Nat.le_of_succ_le_succ l
  exact replay (learned h) e k _ (Nat.le_refl _)

private theorem sameLag {t : Nat} (d : N+N ≤ t+1) (e : SameTo x y t) :
    findLag x N N = findLag y N N := by
  have same (p k : Nat) (a : k ≤ N) : agrees x N p k = agrees y N p k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have l : N+k ≤ t := Nat.le_of_succ_le_succ
        (Nat.le_trans (Nat.add_le_add_left a N) d)
      rw [agrees,agrees,ih (Nat.le_of_succ_le a),e _ l,e _ (Nat.le_trans (Nat.sub_le _ _) l)]
  have scan (k : Nat) : findLag x N k = findLag y N k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [findLag,findLag,same _ N (Nat.le_refl _),ih]
  exact scan N

/-- Agreement of the first 2N outputs determines the entire output
on this class. Nothing here claims this many observations necessary. -/
theorem determined (a : Source x N) (b : Source y N) {t : Nat}
    (d : N+N ≤ t+1) (e : SameTo x y t) (n : Nat) : x n 0 = y n 0 := by
  rcases Nat.lt_or_ge n t with l|l
  · exact e n (Nat.le_of_lt l)
  obtain ⟨k,rfl⟩ := gap l
  obtain ⟨r,z⟩ := address a d k
  have same : index x N t k = index y N t k := by rw [index,index,sameLag d e]
  rw [z,e _ r,same,(address b d k).2]

open WornPaths (Device)
open SharedCue (signal)
open RouteMemory (memory event counter Count)
open Restart (run)

private theorem sample {s t : Nat} (l : natMax s (N+N-1) ≤ t) : N+N ≤ t+1 :=
  Nat.le_trans (leSubAddNat (N+N) 1)
    (Nat.add_le_add_right (Nat.le_trans (leNatMaxRight _ _) l) 1)

/-- At date t use the public count and issuing side saved at t-2.
Check both addresses even when the claimed bound is false. -/
def pick (N s t : Nat) (x : History) (seen : Count) (side : Option Bool) :=
  if natMax s (N+N-1) ≤ t then
    let i := index x N t 8
    let j := index x N t 9
    if i ≤ t ∧ j ≤ t then look seen side (x i 0) (x j 0) else none
  else none

def attempt (N : Nat) (u : Device) (x : History) (s : Nat) : Nat → Option Bool
  | 0 | 1 => none
  | r+2 => pick N s (r+2) x (memory counter u (signal x 0) r)
      (event (run u (signal x 0) r))

def waitFor (N : Nat) : Plan := atFirst (attempt N)

/-- Even an incorrect bound cannot cause reads from the future. -/
private theorem now (u : Device) (s : Nat) {t : Nat} (e : SameTo x y t) :
    attempt N u x s t = attempt N u y s t := by
  match t with
  | 0 | 1 => rfl
  | r+2 =>
    obtain ⟨v,c⟩ := sameWork u e r (Nat.le_add_right _ 2)
    rw [attempt,attempt,v,c]
    unfold pick
    split
    · rename_i l
      have same (k : Nat) : index x N (r+2) k = index y N (r+2) k := by
        rw [index,index,sameLag (sample l) e]
      rw [same 8,same 9]
      dsimp only
      split
      · rename_i d
        rw [e _ d.1,e _ d.2]
      · rfl
    · rfl

theorem past (N : Nat) : Ahead (waitFor N) (fun _ => True) 0 := by
  intro u x y s t p _ _ e choice
  refine ⟨(now u s e).symm.trans choice.1,?_⟩
  intro j d
  have g : SameTo x y j := fun i a => e i (Nat.le_trans a (Nat.le_of_lt d))
  exact (now u s g).symm.trans (choice.2 j d)

theorem sameTest (a : Source x N) (u : Device) (s t : Nat) :
    attempt N u x s t = candidate u x (natMax s (N+N-1)) t := by
  match t with
  | 0 | 1 => rfl
  | r+2 =>
    rw [attempt,candidate]
    unfold pick
    split
    · rename_i d
      obtain ⟨i,z⟩ := address a (sample d) 8
      obtain ⟨j,w⟩ := address a (sample d) 9
      dsimp only
      rw [if_pos (And.intro i j),← z,← w]
    · rfl

private theorem equivalent {u : Device} {s t : Nat} {p : Bool} (a : Source x N) :
    waitFor N u x s t p ↔ first u x (natMax s (N+N-1)) t p := by
  constructor
  · exact fun e => ⟨(sameTest a _ _ _).symm.trans e.1,
      fun i l => (sameTest a _ _ _).symm.trans (e.2 i l)⟩
  · exact fun e => ⟨(sameTest a _ _ _).trans e.1,
      fun i l => (sameTest a _ _ _).trans (e.2 i l)⟩

theorem willAct (N : Nat) : Total (waitFor N) (Bounded N) := by
  intro u b h x g s
  obtain ⟨t,p,e⟩ := total h g.1 (natMax s (N+N-1))
  exact ⟨t,p,(equivalent g.2).mpr e⟩

theorem correct (N : Nat) : Sound (waitFor N) (Bounded N) := by
  intro u b h x g s t p action
  obtain ⟨time,ok⟩ := sound h g.1 ((equivalent g.2).mp action)
  exact ⟨Nat.le_trans (leNatMaxLeft _ _) time,ok⟩

theorem single (N : Nat) : Unique (waitFor N) := uniqueAtFirst (attempt N)

/-- Even after waiting past any desired date, there is a second
finite source consistent with the readings (and eight extra ticks).
It violates the proposed bound and defeats the selected action. -/
theorem cannotCertify {u : WornPaths.Device} (h : Restart.Ready u true)
    (g : Simple x) (a : Source x N) (s : Nat) :
    ∃ t p y, s ≤ t ∧ waitFor N u x (natMax 4 s) t p ∧ AfterProbe.Probe x u t p ∧
      FiniteSource y ∧ SameTo x y (t+8) ∧ waitFor N u y (natMax 4 s) t p ∧
      ¬ Source y N ∧ ¬ AfterProbe.Probe y u t p := by
  have b : Bounded N x := ⟨ProbeLimit.late g,a⟩
  obtain ⟨t,p,act⟩ := willAct N h b (natMax 4 s)
  obtain ⟨d,ok⟩ := correct N h b act
  have long := Nat.le_trans (leNatMaxLeft _ _) d
  have short := Nat.le_trans (leNatMaxRight _ _) d
  have y := finite (ProbeLimit.admissible g (s := t+8)
    (Nat.le_trans (by decide : 5 ≤ 8) (Nat.le_add_left _ _)) p)
  have bad := ProbeLimit.fails g h long p
  have e := ProbeLimit.common x (t+8) p
  have v : SameTo x (ProbeLimit.extend x (t+8) p) t :=
    fun i l => e _ (Nat.le_trans l (Nat.le_add_right _ _))
  have repeatAction := past N trivial trivial v act
  exact ⟨t,p,_,short,act,ok,y,e,repeatAction,
    fun c => bad (correct N h ⟨y.1,c⟩ repeatAction).2,bad⟩

#print axioms autonomous
#print axioms finite
#print axioms unbounded
#print axioms repeats
#print axioms valid
#print axioms learned
#print axioms address
#print axioms determined
#print axioms sameTest
#print axioms willAct
#print axioms correct
#print axioms single
#print axioms past
#print axioms cannotCertify

end CueSource
