import Reversal
import Dao.Core.CommonReading
import Dao.Core.Composition

/-!
# A single local change, without resets or a shared input alphabet

A contact sends the old destination value y to 2x-y. Compare the source
reading x mod m with the two successive readings at the destination mod n.
Only a visible change marks a sample. No name for the edge, history, clock
value or target question appears in the receiver's input.
-/

namespace JumpReading

open Contact Dao.Core.CommonReading Dao.Core.Unfolding
open Dao.Core.Composition (euclidGcd bezoutEuclidGcd)
open Dao.Core.Handoff (Range)

structure Jump (n : Nat) where
  pivot : Int
  prior : Int
  changed : prior % (n : Int) ≠ (2 * pivot - prior) % (n : Int)

variable (m n : Nat)

def source (j : Jump n) := j.pivot % (m : Int)
def pair (j : Jump n) := (j.prior % (n : Int), (2 * j.pivot - j.prior) % (n : Int))
def modulus : Int := Nat.gcd (2*m) n
def signal (j : Jump n) := 2 * j.pivot % modulus m n

def fromSource (a : Int) := 2 * a % modulus m n
def fromPair (p : Int × Int) := (p.1 + p.2) % modulus m n

private theorem dividesLeft : modulus m n ∣ 2 * (m : Int) := by
  have h := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left (2*m) n)
  rw [Int.natCast_mul] at h
  exact h

private theorem dividesRight : modulus m n ∣ (n : Int) :=
  Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (2*m) n)

theorem readSource (j : Jump n) : fromSource m n (source m n j) = signal m n j := by
  unfold fromSource source signal
  rw [← Int.mul_emod_mul_of_pos _ _ (show (0:Int) < 2 by decide)]
  exact Int.emod_emod_of_dvd _ (dividesLeft m n)

theorem readPair (j : Jump n) : fromPair m n (pair n j) = signal m n j := by
  change (j.prior % (n:Int) + (2*j.pivot - j.prior) % (n:Int)) % modulus m n = _
  rw [← Int.emod_emod_of_dvd _ (dividesRight m n), ← Int.add_emod,
    Int.emod_emod_of_dvd _ (dividesRight m n)]
  exact congrArg (· % modulus m n) (show j.prior + (2*j.pivot-j.prior) = 2*j.pivot by omega)

theorem independent : Independent (source m n) (pair n) (signal m n) :=
  ⟨⟨_,readSource m n⟩,⟨_,readPair m n⟩⟩

/-- Relate the old subtraction algorithm, with its explicit fuel bound,
to the standard library's gcd. -/
theorem euclidExact : ∀ fuel a b, a + b ≤ fuel → euclidGcd fuel a b = Nat.gcd a b
  | 0, a, b, h => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a b
    rfl
  | _+1, 0, b, _ => (Nat.gcd_zero_left b).symm
  | _+1, a+1, 0, _ => (Nat.gcd_zero_right _).symm
  | fuel+1, a+1, b+1, h => by
    rw [euclidGcd]
    cases Nat.decLe (a+1) (b+1) with
    | isTrue le =>
      exact (euclidExact fuel (a+1) (b+1-(a+1)) (by omega)).trans (Nat.gcd_sub_self_right le)
    | isFalse gt =>
      exact (euclidExact fuel (a+1-(b+1)) (b+1) (by omega)).trans
        (Nat.gcd_sub_self_left (by omega))

private theorem coefficients :
    ∃ a b : Int, modulus m n = 2 * (m : Int) * a + (n : Int) * b := by
  obtain ⟨a,b,eq⟩ := bezoutEuclidGcd (2*m+n) (2*m) n (Nat.le_refl _)
  rw [euclidExact _ _ _ (Nat.le_refl _),Nat.mul_comm a,Nat.mul_comm b] at eq
  unfold modulus
  rcases eq with h | h
  · have e := congrArg Nat.cast (α := Nat) (β := Int) h
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,show ((2:Nat):Int) = 2 from rfl] at e
    refine ⟨a,-(b:Int),?_⟩
    rw [Int.mul_neg]
    omega
  · have e := congrArg Nat.cast (α := Nat) (β := Int) h
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,show ((2:Nat):Int) = 2 from rfl] at e
    refine ⟨-(a:Int),b,?_⟩
    rw [Int.mul_neg]
    omega

/-- Whenever the two signals agree, there is an actual third jump
with the first pair of readings and the second source residue. -/
theorem bridge (u v : Jump n) (eq : signal m n u = signal m n v) :
    ∃ w : Jump n, pair n u = pair n w ∧ source m n w = source m n v := by
  obtain ⟨k,h⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  obtain ⟨a,b,coef⟩ := coefficients m n
  rw [coef,Int.add_mul,Int.mul_assoc (2*(m:Int)) a,Int.mul_assoc (n:Int) b,
    Int.mul_assoc 2] at h
  let z := v.pivot + m * (a*k)
  have same : (2*u.pivot-u.prior) % (n:Int) = (2*z-u.prior) % (n:Int) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    refine ⟨b*k,?_⟩
    unfold z
    omega
  let w : Jump n := ⟨z,u.prior,fun h => u.changed (h.trans same.symm)⟩
  exact ⟨w,congrArg (fun t => (u.prior % (n:Int),t)) same,
    Int.add_mul_emod_self_left v.pivot m (a*k)⟩

theorem signalIff (u v : Jump n) :
    signal m n u = signal m n v ↔ Linked (source m n) (pair n) u v := by
  refine ⟨?_, forced _ _ (independent m n)⟩
  intro eq
  obtain ⟨w,a,b⟩ := bridge m n u v eq
  exact Reach.trans (Reach.ofStep (a := ()) (.inr a)) (Reach.ofStep (a := ()) (.inl b))

/-- A nontrivial distinction can be shared at changed contacts exactly
when the common divisor does not divide two. -/
theorem nonconstantIff :
    (∃ (Z : Type) (p : Jump n → Z), Independent (source m n) (pair n) p ∧ ∃ u v, p u ≠ p v) ↔
      ¬ modulus m n ∣ 2 := by
  constructor
  · rintro ⟨_,p,both,u,v,ne⟩ small
    apply ne
    apply forced _ _ both
    apply (signalIff m n u v).mp
    unfold signal
    rw [Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_left small),
      Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_left small)]
  · intro large
    have split {a b : Int} (sub : a-b = 2) : a % (n:Int) ≠ b % (n:Int) := by
      intro eq
      have dv := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
      exact large (Int.dvd_trans (dividesRight m n) (sub ▸ dv))
    let u : Jump n := ⟨1,0,fun e => split (by decide) e.symm⟩
    let v : Jump n := ⟨0,1,split (by decide)⟩
    refine ⟨Int,signal m n,independent m n,u,v,fun eq => large ?_⟩
    exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)

/-! ## Actual observations from a running field -/

/-- Store raw consecutive *distinct* readings. This update has no input
for a target, a contact identity, the modulus at the source or a clock. -/
def remember (p : Int × Int) (y : Int) :=
  if p.2 = y then p else (p.2,y)

variable {V : Type} [DecidableEq V] {G : V → V → Prop}

def stream (x : V → Int) (i : V) (w : List (Edge G)) :=
  (w.scanl hit x).map (fun f => f i % (n : Int))

def memory (x : V → Int) (i : V) (w : List (Edge G)) :=
  let y := x i % (n : Int)
  (stream n x i w).foldl remember (y,y)

private theorem update (x : V → Int) (i : V) (w : List (Edge G)) (e : Edge G) :
    memory n x i (w ++ [e]) = remember (memory n x i w) (hit (w.foldl hit x) e i % (n:Int)) := by
  unfold memory stream
  rw [List.scanl_append,List.map_append,List.foldl_append,List.scanl_cons,List.scanl_nil]
  rfl

theorem latest (x : V → Int) (i : V) (w : List (Edge G)) :
    (memory n x i w).2 = w.foldl hit x i % (n:Int) := by
  have aux (u : List (Edge G)) (f : V → Int) (p : Int × Int) :
      ((stream n f i u).foldl remember p).2 = u.foldl hit f i % (n:Int) := by
    induction u generalizing f p with
    | nil =>
      simp only [stream,List.scanl_nil,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]
      unfold remember
      split
      · assumption
      · rfl
    | cons a u ih =>
      unfold stream
      rw [List.scanl_cons,List.map_cons,List.foldl_cons]
      exact ih _ _
  exact aux w x _

theorem unchanged (x : V → Int) (i : V) (w : List (Edge G)) (e : Edge G)
    (same : w.foldl hit x i % (n:Int) = hit (w.foldl hit x) e i % (n:Int)) :
    memory n x i (w ++ [e]) = memory n x i w := by
  rw [update,remember,if_pos ((latest n x i w).trans same)]

/-- The changing site needs neither the sender's name nor the action
word. An observer of this one stream can read the source signal at
each visible change. No claim that the source knows a contact occurred. -/
theorem onChange (x : V → Int) (i : V) (w : List (Edge G)) (e : Edge G)
    (ne : w.foldl hit x i % (n:Int) ≠ hit (w.foldl hit x) e i % (n:Int)) :
    i = e.dst ∧ fromPair m n (memory n x i (w ++ [e])) =
      fromSource m n (w.foldl hit x e.src % (m:Int)) := by
  have here : i = e.dst := by
    by_cases h : i = e.dst
    · exact h
    · exact False.elim (ne (by rw [hit,if_neg h]))
  subst i
  refine ⟨rfl,?_⟩
  rw [update,remember,if_neg (fun eq => ne ((latest _ _ _ _).symm.trans eq)),latest]
  let f := w.foldl hit x
  simp only [hit,if_true] at ne ⊢
  let j : Jump n := ⟨f e.src,f e.dst,ne⟩
  exact (readPair m n j).trans (readSource m n j).symm

/-- Every sample used in the sharpness proof can occur on a given
non-loop edge when the initial field is allowed to vary. -/
theorem realizable (e : Edge G) (distinct : e.src ≠ e.dst) (j : Jump n) :
    ∃ x : V → Int, x e.src = j.pivot ∧ x e.dst = j.prior ∧
      x e.dst % (n:Int) ≠ hit x e e.dst % (n:Int) ∧
      stream n x e.dst [e] = [(pair n j).1,(pair n j).2] := by
  let x := fun i => if i = e.src then j.pivot else j.prior
  have l : x e.src = j.pivot := if_pos rfl
  have r : x e.dst = j.prior := if_neg (Ne.symm distinct)
  refine ⟨x,l,r,?_,?_⟩
  · rw [hit,if_pos rfl,l,r]; exact j.changed
  · simp only [stream,List.scanl_cons,List.scanl_nil,List.map_cons,List.map_nil,
      hit,if_true,l,r,pair]

/-! ## Passing the actual records to Handoff -/

def lastPair (tape : List Int) :=
  let y := tape.headD 0
  tape.foldl remember (y,y)

private theorem lastPairEq (x : V → Int) (i : V) (w : List (Edge G)) :
    lastPair (stream n x i w) = memory n x i w := by
  cases w <;> simp only [lastPair,memory,stream,List.scanl_nil,List.scanl_cons,
    List.map_cons,List.headD_cons]

/-- Histories ending in a detectable contact on e. The preceding
contacts are arbitrary, as is the initial field. -/
structure Event (n : Nat) (e : Edge G) where
  initial : V → Int
  past : List (Edge G)
  changed : past.foldl hit initial e.dst % (n:Int) ≠
    hit (past.foldl hit initial) e e.dst % (n:Int)

variable (e : Edge G)

def emits (s : Event n e) := s.past.foldl hit s.initial e.src % (m:Int)
def receives (s : Event n e) := stream n s.initial e.dst (s.past ++ [e])
def decoded (s : Event n e) := fromPair m n (lastPair (receives n e s))

theorem pairAt (s : Event n e) : lastPair (receives n e s) =
    (s.past.foldl hit s.initial e.dst % (n:Int),
     hit (s.past.foldl hit s.initial) e e.dst % (n:Int)) := by
  rw [receives,lastPairEq,update,remember,
    if_neg (fun eq => s.changed ((latest _ _ _ _).symm.trans eq)),latest]

theorem online : Independent (emits m n e) (receives n e) (decoded m n e) := by
  refine ⟨⟨fromSource m n,?_⟩,fun tape => fromPair m n (lastPair tape),fun _ => rfl⟩
  intro s
  unfold decoded receives
  rw [lastPairEq]
  exact (onChange m n s.initial e.dst s.past e s.changed).2.symm

private def sample (s : Event n e) : Jump n :=
  ⟨s.past.foldl hit s.initial e.src,s.past.foldl hit s.initial e.dst,
    by simpa only [hit,if_true] using s.changed⟩

private theorem sampled (s : Event n e) : signal m n (sample n e s) = decoded m n e s := by
  rw [← readSource,decoded,receives,lastPairEq]
  exact (onChange m n s.initial e.dst s.past e s.changed).2.symm

private theorem fresh (distinct : e.src ≠ e.dst) (j : Jump n) :
    ∃ u : Event n e, emits m n e u = source m n j ∧
      receives n e u = [(pair n j).1,(pair n j).2] := by
  obtain ⟨x,l,_,ne,tape⟩ := realizable n e distinct j
  exact ⟨⟨x,[],ne⟩,congrArg (· % (m:Int)) l,tape⟩

/-- Giving the receiver its entire stream cannot improve a uniform
decoder. Two actual one-contact histories suffice for the middle of
the chain. The local records agree on alternate links. -/
theorem onlineIff (u v : Event n e) :
    decoded m n e u = decoded m n e v ↔ Linked (emits m n e) (receives n e) u v := by
  refine ⟨?_,forced _ _ (online m n e)⟩
  intro same
  have distinct : e.src ≠ e.dst := by
    intro loop
    apply u.changed
    rw [hit,if_pos rfl,loop]
    have twice (a : Int) : 2*a-a = a := by omega
    rw [twice]
  have q := (sampled m n e u).trans (same.trans (sampled m n e v).symm)
  obtain ⟨j,eqR,eqL⟩ := bridge m n _ _ q
  obtain ⟨a,la,ra⟩ := fresh m n e distinct (sample n e u)
  obtain ⟨b,lb,rb⟩ := fresh m n e distinct j
  have tape : receives n e a = receives n e b := by rw [ra,rb,eqR]
  exact Reach.trans (Reach.ofStep (a := ()) (.inl la.symm))
    (Reach.trans (Reach.ofStep (a := ()) (.inr tape))
      (Reach.ofStep (a := ()) (.inl (lb.trans eqL))))

theorem handoff {D O : Type} (P : Process (Event n e) D)
    (start : Range (Event n e)) (q : Event n e → O) :
    Feasible (emits m n e) (receives n e) P start q ↔ Keeps P start q (decoded m n e) :=
  optimal _ _ P start q (online m n e) (fun x y => (onlineIff m n e x y).mp)

theorem eventIff (distinct : e.src ≠ e.dst) :
    (∃ u v : Event n e, decoded m n e u ≠ decoded m n e v) ↔ ¬ modulus m n ∣ 2 := by
  constructor
  · rintro ⟨u,v,ne⟩
    apply (nonconstantIff m n).mp
    exact ⟨_,_,independent m n, sample n e u,sample n e v,fun eq =>
      ne ((sampled m n e u).symm.trans (eq.trans (sampled m n e v)))⟩
  · intro h
    obtain ⟨_,p,both,u,v,diff⟩ := (nonconstantIff m n).mpr h
    obtain ⟨a,l,_⟩ := fresh m n e distinct u
    obtain ⟨b,r,_⟩ := fresh m n e distinct v
    refine ⟨a,b,fun eq => diff (forced _ _ both ((signalIff m n _ _).mp ?_))⟩
    rw [← readSource,← readSource,← l,← r]
    have recover (z : Event n e) : fromSource m n (emits m n e z) = decoded m n e z :=
      (readSource m n (sample n e z)).trans (sampled m n e z)
    exact (recover _).trans (eq.trans (recover _).symm)

/-! ## Same events, but one missing reading -/

/-- Keep the entire local past and the reading after doing e twice.
Only the intermediate reading is lost. The experimenter is even told
that the first contact changed the receiver's reading. -/
def delayed (s : Event n e) :=
  let x := s.past.foldl hit s.initial
  stream n s.initial e.dst s.past ++ [hit (hit x e) e e.dst % (n:Int)]

private theorem endpoints (s : Event n e) :
    delayed n e s = stream n s.initial e.dst s.past ++ [(sample n e s).prior % (n:Int)] := by
  unfold delayed
  dsimp only
  rw [twice]
  rfl

private theorem initial (distinct : e.src ≠ e.dst) (j : Jump n) :
    ∃ s : Event n e, delayed n e s = [j.prior % (n:Int),j.prior % (n:Int)] ∧
      emits m n e s = source m n j := by
  obtain ⟨x,l,r,ne,_⟩ := realizable n e distinct j
  let s : Event n e := ⟨x,[],ne⟩
  refine ⟨s,?_,congrArg (· % (m:Int)) l⟩
  rw [endpoints]
  change stream n x e.dst [] ++ [x e.dst % (n:Int)] = _
  simp only [stream,List.scanl_nil,List.map_cons,List.map_nil,r]
  rfl

private theorem fourImpossible (four : n ≠ 4) (j : Jump n) : ¬ (n:Int) ∣ 4 := by
  have ne2 : ¬ (n:Int) ∣ 2 := by
    intro small
    apply j.changed
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero,
      show j.prior - (2*j.pivot-j.prior) = 2*(j.prior-j.pivot) by omega]
    exact Int.dvd_mul_of_dvd_left small
  intro h
  have dv : n ∣ 4 := Int.ofNat_dvd.mp h
  have le := Nat.le_of_dvd (by decide : 0 < 4) dv
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases cases with (rfl|rfl|rfl|rfl|rfl)
  · exact (by decide : ¬ 0 ∣ (4:Nat)) dv
  · exact ne2 (by decide)
  · exact ne2 (by decide)
  · exact (by decide : ¬ 3 ∣ (4:Nat)) dv
  · exact four rfl

/-- Match any two source values to the same old receiver value.
At least one of x+1 and x-1 works for both. -/
private theorem commonPrior (ne4 : ¬ (n:Int) ∣ 4) (x y : Int) :
    ∃ z : Int, z % (n:Int) ≠ (2*x-z) % (n:Int) ∧ z % (n:Int) ≠ (2*y-z) % (n:Int) := by
  have ne2 : ¬ (n:Int) ∣ 2 := fun h => ne4 (Int.dvd_trans h (by decide))
  have dvd {a b : Int} (eq : a % (n:Int) = b % (n:Int)) : (n:Int) ∣ a-b :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  by_cases p : (x+1) % (n:Int) = (2*y-(x+1)) % (n:Int)
  · refine ⟨x-1,fun eq => ne2 ?_,fun eq => ne4 ?_⟩
    · have h := dvd eq.symm
      rwa [show 2*x-(x-1)-(x-1) = 2 by omega] at h
    · have h := Int.dvd_sub (dvd p) (dvd eq)
      rwa [show (x+1-(2*y-(x+1)))-(x-1-(2*y-(x-1))) = 4 by omega] at h
  · refine ⟨x+1,fun eq => ne2 ?_,p⟩
    have h := dvd eq
    rwa [show x+1-(2*x-(x+1)) = 2 by omega] at h

theorem delayedBlind (distinct : e.src ≠ e.dst) (four : n ≠ 4) (u v : Event n e) :
    Linked (emits m n e) (delayed n e) u v := by
  obtain ⟨z,p,q⟩ := commonPrior n (fourImpossible n four (sample n e u))
    (sample n e u).pivot (sample n e v).pivot
  obtain ⟨a,da,la⟩ := initial m n e distinct ⟨_,z,p⟩
  obtain ⟨b,db,lb⟩ := initial m n e distinct ⟨_,z,q⟩
  have same : delayed n e a = delayed n e b := da.trans db.symm
  exact Reach.trans (Reach.ofStep (a := ()) (.inl la.symm))
    (Reach.trans (Reach.ofStep (a := ()) (.inr same)) (Reach.ofStep (a := ()) (.inl lb)))

/-- Except when there is nothing to distinguish, modulus four is the
only receiver resolution at which the endpoint suffices. Knowing that
the first change was visible is essential in this exceptional case. -/
theorem delayedIff (distinct : e.src ≠ e.dst) :
    (∃ read : List Int → Int, ∀ s : Event n e, read (delayed n e s) = decoded m n e s) ↔
      modulus m n ∣ 2 ∨ n = 4 := by
  constructor
  · rintro ⟨read,ok⟩
    by_cases small : modulus m n ∣ 2
    · exact .inl small
    by_cases four : n = 4
    · exact .inr four
    obtain ⟨u,v,ne⟩ := (eventIff m n e distinct).mpr small
    have both : Independent (emits m n e) (delayed n e) (decoded m n e) :=
      ⟨(online m n e).1,read,ok⟩
    exact False.elim (ne (forced _ _ both (delayedBlind m n e distinct four u v)))
  · rintro (small|rfl)
    · refine ⟨fun _ => 0,fun s => ?_⟩
      rw [← sampled,signal,Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_left small)]
    · refine ⟨fun ys => (2 * ys.getLast?.getD 0 + 2) % modulus m 4,fun s => ?_⟩
      dsimp only
      rw [endpoints,List.getLast?_concat,← sampled]
      let j := sample 4 e s
      change (2 * (j.prior % 4) + 2) % modulus m 4 = 2 * j.pivot % modulus m 4
      have h : j.prior % 4 ≠ (2*j.pivot-j.prior) % 4 := j.changed
      have eq : (2 * (j.prior % 4) + 2) % 4 = (2 * j.pivot) % 4 := by omega
      have dvd : modulus m 4 ∣ (4:Int) := dividesRight m 4
      rw [← Int.emod_emod_of_dvd _ dvd,eq,Int.emod_emod_of_dvd _ dvd]

private theorem dropMiddle (s : Event n e) :
    delayed n e s = (receives n e s).dropLast ++ [(lastPair (receives n e s)).1] := by
  rw [endpoints,pairAt,receives]
  unfold stream
  rw [List.scanl_append,List.map_append,List.scanl_cons,List.scanl_nil]
  simp only [List.tail_cons,List.map_cons,List.map_nil,List.dropLast_concat]
  rfl

/-- Complete comparison, including all coarser readings. A modulus of
four preserves exactly the old classes. Every other modulus merges them. -/
theorem delayedClasses (distinct : e.src ≠ e.dst) (u v : Event n e) :
    Linked (emits m n e) (delayed n e) u v ↔ n ≠ 4 ∨ decoded m n e u = decoded m n e v := by
  constructor
  · intro chain
    by_cases eq : n = 4
    · obtain ⟨read,ok⟩ := (delayedIff m n e distinct).mpr (.inr eq)
      exact .inr (forced _ _ (q := decoded m n e) ⟨(online m n e).1,read,ok⟩ chain)
    · exact .inl eq
  · rintro (ne|same)
    · exact delayedBlind m n e distinct ne u v
    · apply Reach.map (P := ambiguity (emits m n e) (receives n e))
        (Q := ambiguity (emits m n e) (delayed n e)) (f := id) _ ((onlineIff m n e u v).mp same)
      intro a _ b eq
      rcases eq with l | r
      · exact .inl l
      · apply Or.inr
        change delayed n e a = delayed n e b
        rw [dropMiddle,dropMiddle n e b,r]

#print axioms readSource
#print axioms readPair
#print axioms independent
#print axioms euclidExact
#print axioms bridge
#print axioms signalIff
#print axioms nonconstantIff
#print axioms latest
#print axioms unchanged
#print axioms onChange
#print axioms realizable
#print axioms pairAt
#print axioms online
#print axioms onlineIff
#print axioms handoff
#print axioms eventIff
#print axioms delayedBlind
#print axioms delayedIff
#print axioms delayedClasses

end JumpReading
