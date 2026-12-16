import GapResponse

/-!
# The only instrument is the running lamp

All trials start ready, including the cue in phase false. The
experimenter controls one positive contact gap g. No access to the
internal cue, stored lamp, moving track or route markers is needed.
-/

namespace ProbeReport

open GapProbe GapResponse WornPaths TwoPassages TrialTimes Restart

def seen (u : Device) (g : Nat) (m : Method) (t : Nat) :=
  onAt u (cues g m) t

def row (x y z : Bool) : Nat → Bool
  | 0 => true
  | 1 | 2 | 3 => false
  | 4 => true
  | 5 => x
  | 6 | 7 => x && !y
  | 8 => !(x && y)
  | _ => if x then !y else z

def answer (g : Nat) (m : Method) :=
  row (pattern g m 4) (pattern g m 5) (pattern g m 8)

variable {u : Device} {g : Nat}

private theorem table (h : Ready u false) (c : Cue) (z : c 0 = false)
    {t : Nat} (le : t ≤ 9) :
    onAt u c t = row (c 4) (c 5) (c 8) t := by
  obtain ⟨a,b,d,e,f⟩ := short c 0 h z
  have g : onAt u c 4 = true := reads f.1
  match t with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact d
  | 3 => exact e
  | 4 => exact g
  | n+5 =>
    have bound : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    cases x : c 4
    · obtain ⟨_,s,v,w,y⟩ := short c 4 f x
      have i : onAt u c 8 = true := reads y.1
      have j : onAt u c 9 = c 8 := by
        have k := reads (first y (c 8)).1.1
        change running (GateRepair.tick (Restart.run u c 8) (c 8)) = _
        rw [k]
        cases c 8 <;> rfl
      rcases bound with rfl|rfl|rfl|rfl|rfl
      · exact s
      · exact v
      · exact w
      · exact i
      · exact j
    · cases q : c 5
      · have go := lasting c 4 f x q
        rcases bound with rfl|rfl|rfl|rfl|rfl
        · exact go 1
        · exact go 2
        · exact go 3
        · exact go 4
        · exact go 5
      · obtain ⟨_,s,v,w,y,k,_⟩ := long c 4 f x q
        rcases bound with rfl|rfl|rfl|rfl|rfl
        · exact s
        · exact v
        · exact w
        · exact y
        · exact k

theorem startDark (g : Nat) (m : Method) : cues g m 0 = false := by
  cases m <;> rfl

theorem report (h : Ready u false) (pos : 0 < g) (m : Method)
    {t : Nat} (le : t ≤ 9) :
    seen u g m t = answer g m t := by
  unfold seen answer
  rw [table h _ (startDark _ _) le,GapResponse.exact pos _ 4,GapResponse.exact pos _ 5,
    GapResponse.exact pos _ 8]

abbrev Four := Bool × Bool × Bool × Bool
def column (u : Device) (g t : Nat) : Four :=
  (seen u g .reverse t,seen u g .delay t,seen u g .hold t,seen u g .pass t)
def calcCol (g t : Nat) : Four :=
  (answer g .reverse t,answer g .delay t,answer g .hold t,answer g .pass t)

theorem col (h : Ready u false) (pos : 0 < g) {t : Nat} (le : t ≤ 9) :
    column u g t = calcCol g t := by
  unfold column calcCol
  rw [report h pos _ le,report h pos _ le,report h pos _ le,report h pos _ le]

theorem probes (h : Ready u false) :
    column u 2 5 = (true,true,false,false) ∧
    column u 3 5 = (true,true,true,false) ∧
    column u 4 5 = (false,true,false,false) ∧
    column u 5 9 = (true,false,true,false) :=
  ⟨col h (by decide : 0 < 2) (by decide : 5 ≤ 9),
    col h (by decide : 0 < 3) (by decide : 5 ≤ 9),
    col h (by decide : 0 < 4) (by decide : 5 ≤ 9),
    col h (by decide : 0 < 5) (by decide : 9 ≤ 9)⟩

/-- Every column available through time 8. Only the last nonconstant
column splits the four mechanisms evenly. -/
def Early (r : Four) :=
  r = (true,true,true,true) ∨ r = (false,false,false,false) ∨
  r = (true,true,true,false) ∨ r = (false,true,false,false) ∨
  r = (true,false,true,true) ∨ r = (true,true,false,false)

instance (r : Four) : Decidable (Early r) := by unfold Early; infer_instance

private theorem firstEight {t : Nat} (pos : 0 < g) (le : t ≤ 8) :
    Early (calcCol g t) := by
  have k : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ 5 ≤ g := by omega
  have bound : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨
      t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases k with rfl|rfl|rfl|rfl|big
  all_goals try (rcases bound with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have eq (i : Nat) (lo : i ≤ 5) (m : Method) :
      pattern g m i = pattern 5 m i := by
    have w : i ≤ g := by omega
    cases m <;> simp +contextual [pattern,primary,w,lo,show i ≤ g+1 by omega,show i ≤ 5+1 by omega,
      show g ≠ 1 by omega]
  have same (m : Method) : answer g m t = answer 5 m t := by
    unfold answer
    rw [eq 4 (by decide),eq 5 (by decide)]
    rcases bound with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  unfold calcCol
  rw [same,same,same,same]
  rcases bound with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem early (h : Ready u false) (pos : 0 < g) {t : Nat} (le : t ≤ 8) :
    Early (column u g t) := by
  rw [col h pos (by omega : t ≤ 9)]
  exact firstEight pos le

theorem noInfo (h : Ready u false) (pos : 0 < g) (m : Method)
    {t : Nat} (le : t < 5) :
    seen u g m t = decide (t = 0 ∨ t = 4) := by
  rw [report h pos m (by omega)]
  have e : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> rfl

#print axioms report
#print axioms probes
#print axioms early
#print axioms noInfo

end ProbeReport
