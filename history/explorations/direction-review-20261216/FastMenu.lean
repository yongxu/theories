import ProbeMenu

/-!
# The cost of keeping the earliest answer available

Name all four mechanisms with two trials. Through time 7 each of the
three nodes of a successful tree has just one possible lamp column.
At time 8 the lit branch has a second choice, but neither choice lies
in the minimal menu preserving the three score curves.
-/

namespace FastMenu

open GapProbe GapResponse ProbeReport WornPaths Restart AdaptiveTrials
open NoisyTrials LampOrder ProbeMenu BranchChoices

variable {u : Device} {g t T : Nat} {a : Four} {p : Plan} {m : Menu} {q : ℝ}

private theorem excluded (h : Ready u false) (pos : 0 < g) (v : t ≤ 7) :
    column u g t ≠ otherU := by
  intro e
  by_cases lo : t < 5
  · have d := congrArg (fun a : Four => (a.1,a.2.1)) e
    change (seen u g .reverse t,seen u g .delay t) = (true,false) at d
    rw [noInfo h pos _ lo,noInfo h pos _ lo] at d
    exact Bool.noConfusion ((Prod.mk.inj d).1.symm.trans (Prod.mk.inj d).2)
  rw [col h pos (by omega)] at e
  have alt : t=5 ∨ t=6 ∨ t=7 := by omega
  by_cases eq : g=1
  · subst g
    rcases alt with rfl|rfl|rfl <;> contradiction
  have i := congrArg (fun a : Four => a.2.2.2) e
  change ProbeReport.answer g .pass t = true at i
  have x : pattern g .pass 4 = false := by simp [pattern,eq,show GapProbe.odd 4 = false by rfl]
  unfold ProbeReport.answer at i
  rw [x] at i
  rcases alt with rfl|rfl|rfl <;> contradiction

private theorem first (e : Early a) (k : mixed a) : a = A := by
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | exact (k.1 rfl).elim | exact (k.2 rfl).elim

private theorem onDark (e : Early a) (d : get a .pass ≠ get a .hold) :
    a = V := by
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact (d rfl).elim

private theorem onLight (e : Early a) (d : get a .reverse ≠ get a .delay) :
    a = U ∨ a = otherU := by
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact (d rfl).elim

theorem beforeNine (h : Ready u false) (lim : T ≤ 8)
    (ok : permits (possible u T) p) (f : full p) :
    p.first = A ∧ p.second false = V ∧ (p.second true = U ∨ p.second true = otherU) := by
  have cls {b : Four} : possible u T b → Early b := by
    rintro ⟨g,t,l,r,rfl⟩
    exact ProbeReport.early h l (r.trans lim)
  have y : ordered p.first := by
    obtain ⟨g,t,l,_,e⟩ := ok.1
    rw [← e]
    exact chain h l t
  have k := halves f (notDirect (ProbePairs.close y))
  have i := first (cls ok.1) k
  have l := differs f k true
  have r := differs f k false
  unfold BranchChoices.answer at l r
  rw [i] at l r
  exact ⟨i,onDark (cls (ok.2 false)) r,onLight (cls (ok.2 true)) l⟩

theorem throughSeven (h : Ready u false) (lim : T ≤ 7)
    (ok : permits (possible u T) p) (f : full p) :
    p = responsive := by
  obtain ⟨i,j,k⟩ := beforeNine h (by omega) ok f
  have l : p.second true = U := by
    rcases k with a|a
    · exact a
    obtain ⟨g,t,pos,v,e⟩ := ok.2 true
    exact False.elim (excluded h pos (v.trans lim) (e.trans a))
  cases p
  unfold responsive
  rw [Plan.mk.injEq]
  refine ⟨i,?_⟩
  funext b
  cases b
  · exact j
  · exact l

def quick (m : Menu) (u : Device) (T : Nat) :=
  ∃ p, permits m p ∧ permits (possible u T) p ∧ full p

def five (a : Four) : Prop := minimal a ∨ a = U

theorem fast (h : Ready u false) :
    quick m u 5 ↔ m A ∧ m U ∧ m V := by
  constructor
  · rintro ⟨p,w,z,f⟩
    rw [throughSeven h (by decide : 5 ≤ 7) z f] at w
    exact ⟨w.1,w.2 true,w.2 false⟩
  · rintro ⟨i,j,k⟩
    refine ⟨responsive,⟨i,fun b => ?_⟩,⟨⟨2,5,by decide,le_rfl,(probes h).1⟩,fun b => ?_⟩,?_⟩
    · cases b
      · exact k
      · exact j
    · cases b
      · exact ⟨3,5,by decide,le_rfl,(probes h).2.1⟩
      · exact ⟨4,5,by decide,le_rfl,(probes h).2.2.1⟩
    · intro x y
      cases x <;> cases y <;> decide

theorem exact (h : Ready u false) (e : allowed m) (l : 0 < q) (r : q < 1/2) :
    preserves m q ∧ quick m u 5 ↔ ∀ a, five a → m a := by
  rw [fast h,ProbeMenu.exact e l r]
  constructor
  · rintro ⟨⟨i,j,k,b⟩,_,d,_⟩ a (z|rfl)
    · rcases z with rfl|rfl|rfl|rfl <;> assumption
    · exact d
  · intro z
    have haveAll : keeps m := by
      unfold keeps
      refine ⟨z _ ?_,z _ ?_,z _ ?_,z _ ?_⟩ <;> simp [five,minimal]
    exact ⟨haveAll,haveAll.1,z U (Or.inr rfl),haveAll.2.2.2⟩

theorem realizes (h : Ready u false) (l : 0 < q) (r : q < 1/2) :
    preserves five q ∧ quick five u 5 := by
  have e : allowed five := by
    rintro a (z|rfl)
    · rcases z with rfl|rfl|rfl|rfl <;> decide
    · decide
  exact (exact h e l r).mpr (fun _ i => i)

theorem needsNine (h : Ready u false) (T : Nat) :
    quick minimal u T ↔ 9 ≤ T := by
  constructor
  · rintro ⟨p,i,j,k⟩
    by_contra! v
    have b := i.2 true
    rcases (beforeNine h (by omega) j k).2.2 with z|z
    · rw [z] at b
      exact (by unfold minimal; decide : ¬ minimal U) b
    · rw [z] at b
      exact (by unfold minimal; decide : ¬ minimal otherU) b
  · intro l
    refine ⟨thin,⟨by simp [minimal,thin],fun b => ?_⟩,
      ⟨⟨2,5,by decide,by omega,(probes h).1⟩,fun b => ?_⟩,?_⟩
    · cases b <;> simp [minimal,thin]
    · cases b
      · exact ⟨3,5,by decide,by omega,(probes h).2.1⟩
      · exact ⟨6,9,by decide,l,col h (by decide : 0 < 6) (by decide : 9 ≤ 9)⟩
    · intro x y
      cases x <;> cases y <;> decide

#print axioms beforeNine
#print axioms throughSeven
#print axioms fast
#print axioms exact
#print axioms realizes
#print axioms needsNine

end FastMenu
