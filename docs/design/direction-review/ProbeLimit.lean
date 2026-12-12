import ProbeChoice

/-!
# Losing the ninth preview bit

Counterexamples have only a finite prefix followed by one four-beat
cycle. The two streams are prescribed separately, before either run.
No gate, damage or maintenance state feeds back to the source.
-/

namespace ProbeLimit

open EncounterTrace (advance)
open LocalPeriod (History)
open CueOrder (fits)
open WornPaths TwoPassages Restart TrialTimes SharedCue SwitchCost AfterProbe ProbeChoice

variable {x y : History} {b p a : Bool} {u : Device} {s t : Nat}

/-- At offsets 0 and 2 this gives opposite pairs. Actual retries
that always advance by four cannot exploit both of them. -/
def wave (p : Bool) : Cue
  | 0 | 3 => p
  | 1 | 2 => !p
  | n+4 => wave p n

private theorem lap (p : Bool) (k : Nat) :
    wave p (4*k) = p ∧ wave p (4*k+1) = !p ∧
    wave p (4*k+2) = !p ∧ wave p (4*k+3) = p := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    exact ih

def Simple (x : History) :=
  CueOrder.pair x 0 true ∧ CueOrder.pair x 4 false ∧
    ∃ (r : Nat) (p : Bool), ∀ n, x (r+n) 0 = wave p n

/-- Both phases can first engage. Each can also recover after
arbitrarily late effective probes, if the dates are chosen well. -/
theorem late (g : Simple x) : Late x := by
  obtain ⟨early,other,r,p,e⟩ := g
  apply lateIff.mpr
  intro b
  constructor
  · cases b
    · refine ⟨1,?_⟩
      have z : trial false (signal x 0) 1 = 4 := by
        rw [trial,trial,jump]
        change (if x 0 0 == false then 4 else 6) = 4
        rw [early.1]
        rfl
      rw [z]
      exact other
    · exact ⟨0,early⟩
  · intro m
    have l : m ≤ r+4*m := by
      have a : m ≤ 4*m := by
        rw [Nat.succ_mul 3]
        exact Nat.le_add_left _ _
      exact Nat.le_trans a (Nat.le_add_left _ r)
    obtain ⟨a,d,f,k⟩ := lap p m
    cases z : advance b (r+4*m) with
    | false =>
      cases p
      · refine ⟨r+4*m+2,Nat.le_trans l (Nat.le_add_right _ 2),?_⟩
        unfold fits CueOrder.pair Good
        rw [advance,advance,z]
        exact ⟨(e _).trans f,(e _).trans k⟩
      · refine ⟨r+4*m,l,?_⟩
        unfold fits CueOrder.pair Good
        rw [z]
        exact ⟨(e _).trans a,(e _).trans d⟩
    | true =>
      cases p
      · refine ⟨r+4*m,l,?_⟩
        unfold fits CueOrder.pair Good
        rw [z]
        exact ⟨(e _).trans a,(e _).trans d⟩
      · refine ⟨r+4*m+2,Nat.le_trans l (Nat.le_add_right _ 2),?_⟩
        unfold fits CueOrder.pair Good
        rw [advance,advance,z]
        exact ⟨(e _).trans f,(e _).trans k⟩

def reference : History := fun t _ => if t < 4 then wave false t else wave true (t-4)

theorem simple : Simple reference := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,4,true,?_⟩
  intro n
  unfold reference
  rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Dao.Core.Arithmetic.addSubCancelLeft]

private def shift (p : Bool) : Cue
  | 0 | 1 => !p
  | n+2 => wave p n

def block (p a : Bool) : Cue := if a = p then wave p else shift p

private theorem atZero (a p : Bool) : block p a 0 = a := by
  cases a <;> cases p <;> rfl

def extend (x : History) (s : Nat) (p : Bool) : History :=
  fun t _ => if t < s then x t 0 else block p (x s 0) (t-s)

theorem common (x : History) (s : Nat) (p : Bool) :
    SameTo x (extend x s p) s := by
  intro i l
  unfold extend
  cases Nat.eq_or_lt_of_le l with
  | inl z => rw [z,if_neg (Nat.lt_irrefl _),Nat.sub_self,atZero]
  | inr z => rw [if_pos z]

private theorem suffix (x : History) (s : Nat) (p : Bool) (n : Nat) :
    extend x s p (s+n) 0 = block p (x s 0) n := by
  unfold extend
  rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Dao.Core.Arithmetic.addSubCancelLeft]

theorem admissible (h : Simple x) (e : 5 ≤ s) (p : Bool) :
    Simple (extend x s p) := by
  have a := common x s p
  refine ⟨⟨(a 0 (Nat.zero_le _)).symm.trans h.1.1,
    (a 1 (Nat.le_trans (by decide : 1 ≤ 5) e)).symm.trans h.1.2⟩,
    ⟨(a 4 (Nat.le_trans (by decide : 4 ≤ 5) e)).symm.trans h.2.1.1,
       (a 5 e).symm.trans h.2.1.2⟩,?_⟩
  by_cases z : x s 0 = p
  · refine ⟨s,p,fun n => ?_⟩
    rw [suffix,block,if_pos z]
  · refine ⟨s+2,p,fun n => ?_⟩
    rw [Nat.add_assoc,Nat.add_comm 2,suffix,block,if_neg z]
    rfl

/-- Holding the first preview bit fixed, set the next one so that the
repaired device always misses. The next trial takes four ticks if
the first bit was already wrong, six if only the second bit is wrong. -/
theorem starvation (x : History) (s : Nat) (p : Bool) :
    let c := signal (extend x s p) s
    ¬ ∃ i, Matches p c (trial p c i) := by
  let c := signal (extend x s p) s
  have read (n : Nat) : c n = block p (x s 0) n := suffix x s p n
  have bad (i : Nat) (z : c (trial p c i) = p) : ¬ Matches p c (trial p c i) := by
    intro yes
    have e := z.symm.trans yes.1
    cases p <;> contradiction
  change ¬ ∃ i, Matches p c (trial p c i)
  intro found
  obtain ⟨i,yes⟩ := found
  by_cases z : x s 0 = p
  · have bit (k : Nat) : c (4*k) = p := by
      rw [read,block,if_pos z]
      exact (lap p k).1
    have when (n : Nat) : trial p c n = 4*n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [trial,jump,ih,bit,if_pos (beq_iff_eq.mpr rfl),Nat.mul_succ]
    exact bad i (by rw [when,bit]) yes
  · have read' (n : Nat) : c n = shift p n := by rw [read,block,if_neg z]
    have bit (k : Nat) : c (4*k+2) = p := by
      rw [read']
      exact (lap p k).1
    have when (n : Nat) : trial p c (n+1) = 4*(n+1)+2 := by
      induction n with
      | zero =>
        rw [trial,trial,jump,read']
        cases p <;> rfl
      | succ n ih =>
        rw [trial,jump,ih,bit,if_pos (beq_iff_eq.mpr rfl),Nat.mul_succ 4 (n+1)]
    cases i with
    | zero =>
      have e := (read' 1).symm.trans yes.2
      cases p <;> contradiction
    | succ i => exact bad _ (by rw [when,bit]) yes

private theorem wornOut (g : Simple x) (h : Ready u true) (d : 4 ≤ t) :
    lost (run u (signal x 0) t) = 7 := by
  obtain ⟨j,rfl⟩ := SharedCue.gap d
  have e : lost (run u (signal x 0) (0+2+(j+2))) = 7 :=
    (delayed (u := u) (c := signal x 0) (t := 0) h g.1 (j+2)).2
  rw [Nat.add_comm j 2,← Nat.add_assoc] at e
  exact e

theorem fails (g : Simple x) (h : Ready u true) (d : 4 ≤ t) (p : Bool) :
    ¬ Probe (extend x (t+8) p) u t p := by
  let y := extend x (t+8) p
  have m : Simple y := admissible g (Nat.le_trans (by decide : 5 ≤ 8) (Nat.le_add_left _ t)) p
  rintro ⟨a,e⟩
  let c := signal y 0
  have f := (effect h c t p (c t)).mp a
  have back := (cost f (c t) (signal y (t+1))).1
  rw [wornOut m h d,show advance p (7+1) = p from advanceEven p 4] at back
  have good := (TrialTimes.exact back (signal y (t+8))).mp (later (t+1) 7 e)
  exact starvation x (t+8) p good

/-- Only the first probe is needed in the argument. Even if the
observer knows the complete initial device, two fixed histories can
require incompatible choices. -/
theorem eight {f : Plan} (act : Total f Simple) (win : Sound f Simple)
    (causal : Ahead f Simple 8) : False := by
  have h := WornPaths.initial false true false false false false
  obtain ⟨t,p,choice⟩ := act h simple 4
  have a := (win h simple choice).1
  have y := admissible simple (s := t+8)
    (Nat.le_trans (by decide : 5 ≤ 8) (Nat.le_add_left _ t)) p
  exact fails simple h a p (win h y (causal simple y (common _ _ _) choice)).2

theorem lower {f : Plan} (act : Total f Late) (win : Sound f Late)
    (causal : Ahead f Late 8) : False :=
  eight (f := f) (fun _ _ h _ d => act h (late d))
    (fun _ _ h _ d => win h (late d))
    (fun _ _ _ _ _ _ g h => causal (late g) (late h))

#print axioms late
#print axioms simple
#print axioms common
#print axioms admissible
#print axioms starvation
#print axioms fails
#print axioms eight
#print axioms lower

end ProbeLimit
