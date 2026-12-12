import SingleGap

/-!
# Exactly which questions can be asked of one running lamp?

Emission on the passing design implies emission on the holding design,
which implies emission on the reverse design. Delay is unrestricted.
Every monotone column is realized by an explicit preparation by time 9.
-/

namespace LampOrder

open WornPaths Restart GapProbe GapResponse ProbeReport AdaptiveTrials TwoPassages

abbrev A : Four := (true,true,false,false)
abbrev B : Four := (true,false,true,false)
abbrev U : Four := (false,true,false,false)
abbrev V : Four := (true,true,true,false)
abbrev Z : Four := (true,false,false,false)
abbrev otherU : Four := (true,false,true,true)
abbrev lit : Four := (true,true,true,true)
abbrev dark : Four := (false,false,false,false)

def ordered (a : Four) :=
    (a.2.2.2 = true → a.2.2.1 = true) ∧ (a.2.2.1 = true → a.1 = true)

instance (a : Four) : Decidable (ordered a) := by unfold ordered; infer_instance

variable {u : Device} {g : Nat}

private theorem reverseNext (pos : 0 < g) (n : Nat)
    (yes : cues g .reverse (4*n) = true) : cues g .reverse (4*n+1) = false := by
  rw [GapResponse.exact pos] at yes ⊢
  have a : odd (4*n) = false := decide_eq_false (by omega)
  have b : odd (4*n+1) = true := decide_eq_true (by omega)
  unfold pattern primary at yes ⊢
  rw [a] at yes
  have gt : ¬ 4*n ≤ g := by
    intro v
    rw [if_pos v] at yes
    contradiction
  rw [b,if_neg (by omega : ¬ 4*n+1 ≤ g)]
  rfl

private theorem dominates (h : Ready u false) (pos : 0 < g) (t : Nat)
    (x : seen u g .pass t = true) : seen u g .reverse t = true := by
  by_cases e : g = 1
  · have eq : cues g .pass = cues g .reverse := by
      funext n
      rw [GapResponse.exact pos,GapResponse.exact pos]
      simp [pattern,e]
    unfold seen at *
    rwa [eq] at x
  let c := cues g .pass
  let r := cues g .reverse
  have p (n : Nat) : c (4*n) = false := by
    have z : odd (4*n) = false := decide_eq_false (by omega)
    simp [c,GapResponse.exact pos,pattern,e,z]
  have front (n : Nat) :
      (Ready (run u c (4*n)) false ∧ Ready (run u r (4*n)) false) ∨
      ∀ j, onAt u r (4*n+j) = true := by
    induction n with
    | zero => exact Or.inl ⟨h,h⟩
    | succ n ih =>
      rw [Nat.mul_succ]
      rcases ih with ⟨l,k⟩|all
      · cases y : r (4*n)
        · exact Or.inl ⟨(short c _ l (p n)).2.2.2.2,(short r _ k y).2.2.2.2⟩
        · right
          intro j
          rw [Nat.add_assoc]
          exact lasting r _ k y (reverseNext pos n y) _
      · exact Or.inr (fun j => by rw [Nat.add_assoc]; exact all _)
  let n := t/4
  change onAt u c t = true at x
  change onAt u r t = true
  rcases front n with ⟨l,k⟩|all
  · obtain ⟨_,a,b,d,_⟩ := short c _ l (p n)
    have z : t=4*n ∨ t=4*n+1 ∨ t=4*n+2 ∨ t=4*n+3 := by unfold n; omega
    rcases z with z|z|z|z
    · rw [z]
      exact reads k.1
    · rw [z,a] at x; contradiction
    · rw [z,b] at x; contradiction
    · rw [z,d] at x; contradiction
  · exact (show 4*n+t%4 = t by unfold n; omega) ▸ all (t%4)

theorem chain (h : Ready u false) (pos : 0 < g) (t : Nat) : ordered (column u g t) := by
  have p := dominates h pos t
  rcases SingleGap.pair h pos with f|f
  · exact ⟨fun v => (f t).symm.trans (p v),fun v => (f t).trans v⟩
  · exact ⟨fun v => (f t).trans v,fun v => p ((f t).symm.trans v)⟩

theorem eight (a : Four) : ordered a ↔
    a = A ∨ a = B ∨ a = U ∨ a = V ∨ a = Z ∨ a = otherU ∨ a = lit ∨ a = dark := by
  rcases a with ⟨r,d,k,p⟩
  revert r d k p
  decide

def possible (u : Device) (T : Nat) (a : Four) :=
  ∃ g t : Nat, 0 < g ∧ t ≤ T ∧ column u g t = a

theorem throughNine (h : Ready u false) (a : Four) :
    possible u 9 a ↔ ordered a := by
  constructor
  · rintro ⟨g,t,v,_,rfl⟩
    exact chain h v t
  · intro k
    rcases (eight a).mp k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨2,5,by decide,by decide,(probes h).1⟩
    · exact ⟨5,9,by decide,by decide,(probes h).2.2.2⟩
    · exact ⟨4,5,by decide,by decide,(probes h).2.2.1⟩
    · exact ⟨3,5,by decide,by decide,(probes h).2.1⟩
    · exact ⟨6,9,by decide,by decide,col h (by decide : 0 < 6) (by decide : 9 ≤ 9)⟩
    · exact ⟨5,8,by decide,by decide,col h (by decide : 0 < 5) (by decide : 8 ≤ 9)⟩
    · exact ⟨1,0,by decide,by decide,col h (by decide : 0 < 1) (by decide : 0 ≤ 9)⟩
    · exact ⟨1,1,by decide,by decide,col h (by decide : 0 < 1) (by decide : 1 ≤ 9)⟩

theorem exact (h : Ready u false) (a : Four) :
    (∃ g t : Nat, 0 < g ∧ column u g t = a) ↔ ordered a := by
  constructor
  · rintro ⟨g,t,v,rfl⟩
    exact chain h v t
  · intro k
    obtain ⟨g,t,v,_,w⟩ := (throughNine h a).mpr k
    exact ⟨g,t,v,w⟩

#print axioms chain
#print axioms eight
#print axioms throughNine
#print axioms exact

end LampOrder
