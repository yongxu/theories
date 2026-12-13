import FirstInspection

/-!
The same paid system instantiates the conditional theorem. Its prefix
stores for as long as requested. Its live mass is exactly one and the
directed information cost during storage is zero. This is not a claim
that the subsequent inspection also has zero information.
-/
namespace Correction.Signal.Storage
open Correction.Paid Study Dao.Analysis.Probability Filter Topology
noncomputable section
open Classical

variable (g : Setup) (l : 0 ≤ g.left) (r : 0 ≤ g.right)

def atDate (n : Nat) := (stored g).belief n (blank n)

private theorem blankStep (n : Nat) : Fin.cons false (blank n) = blank (n+1) := by
  funext j
  cases j using Fin.cases <;> simp [blank]

include l r

private theorem unspent (i : Bool) :
    run (stored g).law (start g i).actual .wait = some (false, (start g i).actual) := by
  apply (runIff ..).mpr
  refine ⟨bill (.marked i) false [] [], rfl, ?_, ?_⟩
  · simp [paidFor,Funded.clears,start,machine,bill,l,r]
  · simp [post,bill,start,machine]

theorem retained (i : Bool) (n : Nat) (z : H n) :
    (stored g).now i n z = (start g i).actual := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [now,ih]
    change ((run (stored g).law (start g i).actual .wait).map Prod.snd).getD _ = _
    rw [unspent g l r]
    rfl

private theorem transmission (i : Bool) (n : Nat) (z : H n) :
    (stored g).experiment.step n i (some z) = diracDist (some (Fin.cons false z)) := by
  change (stored g).channel n z ((stored g).now i n z) .wait = _
  rw [retained g l r,channel,unspent g l r]
  simp [stored,machine]

theorem records (i : Bool) (n : Nat) :
    (stored g).experiment.records i n = diracDist (some (blank n)) := by
  induction n with
  | zero =>
    have e : blank 0 = Fin.elim0 := Subsingleton.elim _ _
    rw [e]
    rfl
  | succ n ih =>
    rw [Experiment.records,ih]
    apply FinDist.ext
    intro z
    simp only [pushKernel,diracDist,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _),transmission g l r,blankStep]
    rfl

theorem persists (i : Bool) : (stored g).experiment.Persists i := by
  refine ⟨1,one_pos,fun n => ?_⟩
  simp [Experiment.lost,records g l r,diracDist]

theorem noInformation (i j : Bool) : (stored g).experiment.Budget i j 0 := by
  refine ⟨le_rfl,fun _ h => h,?_⟩
  intro n z _
  rw [transmission g l r,transmission g l r,klDivSelf,zero_mul]
  exact ⟨fun _ h => h,le_rfl⟩

theorem conditional (i : Bool) (n : Nat) (b : H n → Prop) :
    (stored g).experiment.givenLive i n b = if b (blank n) then 1 else 0 := by
  rw [Experiment.givenLive,Experiment.lost,records g l r]
  simp [mass,diracDist,ite_mul,mark]

theorem membership (n : Nat) (u : Frame) :
    atDate g n u ↔ ∃ i, u = kept g n i := by
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨i, by rw [retained g l r]; rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i, ((stored g).arrivedIff ..).mp ?_, ?_⟩
    · simp [records g l r,diracDist]
    · rw [retained g l r]
      rfl

theorem starts (n : Nat) : fromBelief (atDate g n) = pair g n (atDate g n) := by
  funext x
  apply propext
  constructor
  · rintro ⟨eq,hx⟩
    obtain ⟨i,same⟩ := (membership g l r ..).mp hx
    exact ⟨i,Prod.ext eq same⟩
  · rintro ⟨i,rfl⟩
    exact ⟨rfl,(membership g l r ..).mpr ⟨i,rfl⟩⟩

/-- Both hidden starts remain, money is intact, and waiting forever
is admissible. Nonetheless that particular policy does not renew. -/
theorem safeOnly (n : Nat) :
    (stored g).viable (fun _ => True) (atDate g n) ∧
      ¬ (loop g).Produces (fromBelief (atDate g n)) (fun _ => .wait) := by
  have h := onlyStores g l r n (atDate g n)
  rw [← starts g l r n] at h
  exact ⟨(stored g).necessary _ _ _ (((stored g).fromCell (question g)).mp h.1), h.2⟩

theorem allDates (yes : enough g) :
    ∃ π, ∀ n, (loop g).Produces (fromBelief (atDate g n)) π := by
  obtain ⟨info,permit,left,right⟩ := yes
  obtain ⟨π,good⟩ := acts g info permit
  refine ⟨π,fun n => good _ (.inl ?_)⟩
  intro u hu
  obtain ⟨i,rfl⟩ := (membership g l r n u).mp hu
  exact ⟨⟨i,rfl⟩,left,right⟩

theorem boundary (n : Nat) :
    (∃ π, (loop g).Produces (fromBelief (atDate g n)) π) ↔ enough g := by
  constructor
  · rintro ⟨π,h⟩
    rw [starts g l r n] at h
    exact necessary l r h (n := n) (B := atDate g n) (fun i => .start ⟨i,rfl⟩)
  · intro yes
    obtain ⟨π,good⟩ := allDates g l r yes
    exact ⟨π,good n⟩

/-- At *each* date, if the condition fails, some world loses its
entire conditional guarantee. That world may depend on the date. -/
theorem failsAtEveryDate (no : ¬ enough g) (π : Cell → Act) (n : Nat) :
    ∃ i, (stored g).experiment.givenLive i n
      (fun z => ¬ (loop g).succeeds π ((stored g).atHandoff n i z)) = 1 := by
  have lose : ¬ ∀ i, (loop g).succeeds π (atDate g n,kept g n i) := by
    intro h
    apply no
    apply (boundary g l r n).mp
    rw [starts g l r]
    exact ⟨π,Course.pointwise.mpr (by rintro _ ⟨i,rfl⟩; exact h i)⟩
  obtain ⟨i,hi⟩ := not_forall.mp lose
  refine ⟨i,?_⟩
  rw [conditional g l r, if_pos]
  simpa only [atHandoff,retained g l r,atDate,kept] using hi

/-- A concrete instance of the full information/termination theorem.
On this prefix, asymptotic success has the same exact boundary as
success at every date. The handoff action may change the channel. -/
theorem asymptotic :
    (∃ π, ∀ i, Tendsto (fun n => (stored g).experiment.givenLive i n
      (fun z => ¬ (loop g).succeeds π ((stored g).atHandoff n i z))) atTop (𝓝 0)) ↔
      enough g := by
  constructor
  · intro h
    obtain ⟨c,acts,rare⟩ := ((stored g).passingIff (question g)
      (noInformation g l r) (persists g l r)).mp h
    obtain ⟨π,valid⟩ := (GeneralInquiry.sharedIff c.domain Prod.fst _).mpr acts
    by_contra fails
    have outside (n : Nat) : (stored g).outside c.domain n (blank n) := by
      intro covers
      apply fails
      apply (boundary g l r n).mp
      refine ⟨π,Course.Covers.sound (c := c) ⟨?_,valid⟩⟩
      intro u hu
      have e : u = (atDate g n,u.2) := Prod.ext hu.1 rfl
      rw [e]
      exact covers _ hu.2
    have zero := rare false
    simp only [conditional g l r,outside,if_true] at zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds zero)
  · intro h
    obtain ⟨π,good⟩ := allDates g l r h
    refine ⟨π,fun i => ?_⟩
    have succeeds (n : Nat) : (loop g).succeeds π ((stored g).atHandoff n i (blank n)) := by
      have hn := good n
      rw [starts g l r] at hn
      rw [atHandoff,retained g l r]
      exact Course.pointwise.mp hn _ ⟨i,rfl⟩
    simp only [conditional g l r,succeeds,not_true_eq_false,if_false]
    exact tendsto_const_nhds

end
#print axioms records
#print axioms persists
#print axioms noInformation
#print axioms membership
#print axioms safeOnly
#print axioms allDates
#print axioms boundary
#print axioms failsAtEveryDate
#print axioms asymptotic
end Correction.Signal.Storage
