import AfterProbe

/-!
# A chance to restart does not tell the observer when to intervene

Here the common cue is allowed to be an arbitrary prescribed history.
A fixed finite memoryless readout of the autonomous line cannot satisfy
Late. The end of this proof keeps that distinction explicit.
-/

namespace ProbeChoice

open EncounterTrace (advance)
open LocalPeriod (History)
open CueOrder (fits)
open WornPaths TwoPassages Restart TrialTimes SharedCue SwitchCost AfterProbe

variable {x y : History} {b p : Bool} {u v : Device} {c : Cue} {s t k : Nat}

/-- The first pair must be at an actual trial. The later pairs need
only agree with the phase at their absolute date. -/
def Openings (x : History) (b : Bool) :=
  (∃ i, Matches b (signal x 0) (trial b (signal x 0) i)) ∧
  ∀ m, ∃ n, m ≤ n ∧ fits x b n

theorem required (h : Late x) (b : Bool) : Openings x b := by
  constructor
  · obtain ⟨u,t,p,a,_,e⟩ := h b 0
    obtain ⟨i,_,g⟩ := prior a ((effect a (signal x 0) t p _).mp e.1)
    exact ⟨i,g⟩
  · intro m
    obtain ⟨u,t,p,a,d,e⟩ := h b m
    obtain ⟨n,l,f⟩ := opportunity a e
    exact ⟨n,Nat.le_trans d (Nat.le_of_lt l),f⟩

private theorem entered (h : Ready u b) (g : ∃ i, Matches b c (trial b c i)) :
    ∃ r, SetBoth (run u c r) b := by
  have find (i : Nat) :
      (∃ r, SetBoth (run u c r) b) ∨ Ready (run u c (trial b c i)) b := by
    induction i with
    | zero => exact .inr h
    | succ i ih =>
      rcases ih with yes|ready
      · exact .inl yes
      by_cases f : Matches b c (trial b c i)
      · exact .inl ⟨_,(earliest ready f).1⟩
      · exact .inr (failed ready f).2
  obtain ⟨i,g⟩ := g
  rcases find i with yes|ready
  · exact yes
  · exact ⟨_,(earliest ready g).1⟩

/-- Inputs for a decision at t = r+2 are the permission to act,
the public counter and issuing side at r, and the two preview bits.
It is irrelevant which starting phase was chosen or how long it has
been since the previous failure. -/
def look : RouteMemory.Count → Option Bool → Bool → Bool → Option Bool
  | .fresh,_,_,_ => none
  | .once,_,_,_ => none
  | .twice,none,_,_ => none
  | .twice,some p,a,b => if a = !p ∧ b = p then some p else none

private theorem lookIff (count : RouteMemory.Count) (side : Option Bool) (a d : Bool) :
    look count side a d = some p ↔
      count = .twice ∧ side = some p ∧ Good p a d := by
  cases count <;> cases side
  · exact ⟨fun _ => by contradiction, fun g => by cases g.1⟩
  · exact ⟨fun _ => by contradiction, fun g => by cases g.1⟩
  · exact ⟨fun _ => by contradiction, fun g => by cases g.1⟩
  · exact ⟨fun _ => by contradiction, fun g => by cases g.1⟩
  · exact ⟨fun g => by contradiction, fun g => by cases g.2.1⟩
  · rename_i r
    change (if a = !r ∧ d = r then some r else none) = some p ↔ _
    split
    · rename_i h
      constructor
      · intro e
        have y := Option.some.inj e
        subst p
        exact ⟨rfl,rfl,h⟩
      · rintro ⟨_,q,_⟩
        exact q
    · rename_i h
      constructor
      · intro e; contradiction
      · rintro ⟨_,q,m⟩
        obtain rfl := Option.some.inj q
        exact False.elim (h m)

def candidate (u : Device) (x : History) (s : Nat) : Nat → Option Bool
  | 0 | 1 => none
  | r+2 =>
    if s ≤ r+2 then
      look (RouteMemory.memory RouteMemory.counter u (signal x 0) r)
        (RouteMemory.event (run u (signal x 0) r)) (x (r+10) 0) (x (r+11) 0)
    else none

theorem criterion (r : Nat) :
    candidate u x s (r+2) = some p ↔
      s ≤ r+2 ∧ Trigger u (signal x 0) r p ∧ CueOrder.pair x (r+10) p := by
  rw [candidate]
  split
  · rename_i e
    apply Iff.trans (lookIff _ _ _ _)
    exact ⟨fun a => ⟨e,⟨a.1,a.2.1⟩,a.2.2⟩,fun a => ⟨a.2.1.1,a.2.1.2,a.2.2⟩⟩
  · rename_i e
    exact ⟨fun _ => by contradiction,fun a => False.elim (e a.1)⟩

private theorem laterPair (h : Ready u b) (g : Openings x b) (s : Nat) :
    ∃ t p, candidate u x s t = some p := by
  obtain ⟨a,on⟩ := entered h g.1
  obtain ⟨n,l,pair⟩ := g.2 (a+s+10)
  obtain ⟨j,rfl⟩ := SharedCue.gap l
  rw [Nat.add_right_comm (a+s) 10 j] at pair
  let r := a+s+j
  obtain ⟨p,z⟩ := future on (s := r) (Nat.le_trans (Nat.le_add_right a s) (Nat.le_add_right _ _))
  refine ⟨r+2,p,(criterion r).mpr ⟨?_,(visible h _ r p).mpr z,?_⟩⟩
  · exact Nat.le_trans (Nat.le_add_left s a)
      (Nat.le_trans (Nat.le_add_right _ j) (Nat.le_add_right _ 2))
  · have e : advance b (r+10) = p :=
      (plus b r 10).trans ((advanceEven _ 5).trans (AfterProbe.phase h z).symm)
    change CueOrder.pair x (r+10) (advance b (r+10)) at pair
    rw [e] at pair
    exact pair

theorem works (h : Ready u b) (q : candidate u x s t = some p) :
    s ≤ t ∧ Probe x u t p := by
  match t with
  | 0 | 1 => contradiction
  | r+2 =>
    obtain ⟨l,e,d⟩ := (criterion r).mp q
    obtain ⟨both,z⟩ := mature ((visible h _ r p).mp e)
    let w := signal x 0
    refine ⟨l,(effect h w (r+2) p _).mpr both,?_⟩
    have back := (cost both (w (r+2)) (signal x (r+3))).1
    rw [z,show advance p (7+1) = p from advanceEven _ 4] at back
    exact success back ((convert (r+3) 7 p).mpr d)

/-- The witnesses of Late can always be selected by the same rule.
In fact each ready device works, not merely one device per deadline. -/
theorem lateIff : Late x ↔ ∀ b, Openings x b := by
  refine ⟨required,?_⟩
  intro g b s
  have h := WornPaths.initial false b false false false false
  obtain ⟨t,p,e⟩ := laterPair h (g b) s
  exact ⟨_,t,p,h,works h e⟩

/-- Each admissible history and each ready device must receive one
effective probe, after the chosen deadline, followed by sustained work. -/
abbrev Plan := Device → History → Nat → Nat → Bool → Prop

def Total (f : Plan) (domain : History → Prop) :=
  ∀ ⦃u : Device⦄ ⦃b : Bool⦄, Ready u b → ∀ ⦃x⦄, domain x → ∀ s, ∃ t p, f u x s t p

def Sound (f : Plan) (domain : History → Prop) :=
  ∀ ⦃u : Device⦄ ⦃b : Bool⦄, Ready u b → ∀ ⦃x⦄, domain x →
    ∀ ⦃s t p⦄, f u x s t p → s ≤ t ∧ Probe x u t p

def Unique (f : Plan) :=
  ∀ ⦃u x s t p j q⦄, f u x s t p → f u x s j q → t = j ∧ p = q

def SameTo (x y : History) (n : Nat) := ∀ i, i ≤ n → x i 0 = y i 0

/-- Entire past and initial device allowed. An action at t can depend
on the cue through t+k inclusive, but not on the later tail. -/
def Ahead (f : Plan) (domain : History → Prop) (k : Nat) :=
  ∀ ⦃u x y s t p⦄, domain x → domain y →
    SameTo x y (t+k) → f u x s t p → f u y s t p

def atFirst (fn : Device → History → Nat → Nat → Option Bool) : Plan := fun u x s t p =>
  fn u x s t = some p ∧ ∀ j, j < t → fn u x s j = none

theorem uniqueAtFirst (fn : Device → History → Nat → Nat → Option Bool) : Unique (atFirst fn) := by
  intro u x s t p j q a d
  have le {m n : Nat} {g r : Bool} (v : atFirst fn u x s m g) (w : atFirst fn u x s n r) :
      m ≤ n := by
    apply Nat.le_of_not_gt
    intro f
    have e := (v.2 n f).symm.trans w.1
    contradiction
  have z := Nat.le_antisymm (le a d) (le d a)
  subst j
  exact ⟨rfl,Option.some.inj (a.1.symm.trans d.1)⟩

def first : Plan := atFirst candidate

theorem total : Total first Late := by
  intro u b h x l s
  have byTime (n : Nat) : (∀ i, i < n → candidate u x s i = none) ∨
      ∃ t p, first u x s t p := by
    induction n with
    | zero => exact .inl (fun _ e => False.elim (Nat.not_lt_zero _ e))
    | succ n ih =>
      rcases ih with earlier|found
      · cases a : candidate u x s n with
        | none =>
          refine .inl ?_
          intro i d
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ d) with rfl|z
          · exact a
          · exact earlier _ z
        | some p => exact .inr ⟨n,p,a,earlier⟩
      · exact .inr found
  obtain ⟨j,p,a⟩ := laterPair h (required l b) s
  rcases byTime (j+1) with no|found
  · have e := (no j (Nat.lt_succ_self j)).symm.trans a
    contradiction
  · exact found

theorem sound : Sound first Late := by
  intro u b h x _ s t p z
  exact works h z.1

theorem unique : Unique first := uniqueAtFirst candidate

theorem sameWork (u : Device) {n : Nat} (e : SameTo x y n) (i : Nat) (h : i ≤ n) :
    run u (signal x 0) i = run u (signal y 0) i ∧
    RouteMemory.memory RouteMemory.counter u (signal x 0) i =
      RouteMemory.memory RouteMemory.counter u (signal y 0) i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have d := Nat.le_of_succ_le h
    obtain ⟨r,m⟩ := ih d
    have a : signal x 0 i = signal y 0 i := by
      unfold signal
      rw [Nat.zero_add,e i d]
    rw [run,run,RouteMemory.memory,RouteMemory.memory,r,m,a]
    exact ⟨rfl,rfl⟩

private theorem sameCandidate (u : Device) (s : Nat) (e : SameTo x y (t+9)) :
    candidate u x s t = candidate u y s t := by
  match t with
  | 0 | 1 => rfl
  | r+2 =>
    obtain ⟨a,d⟩ := sameWork u e r (Nat.le_add_right _ 11)
    rw [candidate,candidate,a,d,e (r+10) (Nat.le_succ _),e (r+11) (Nat.le_refl _)]

theorem nine : Ahead first Late 9 := by
  intro u x y s t p _ _ e a
  refine ⟨(sameCandidate u s e).symm.trans a.1,?_⟩
  intro j d
  have z : SameTo x y (j+9) :=
    fun i r => e i (Nat.le_trans r (Nat.add_le_add_right (Nat.le_of_lt d) _))
  exact (sameCandidate u s z).symm.trans (a.2 j d)

#print axioms required
#print axioms criterion
#print axioms works
#print axioms lateIff
#print axioms total
#print axioms sound
#print axioms unique
#print axioms nine

end ProbeChoice
