import KeepingTheWinner

/- Tie-sensitive link between the executable second decision and the
   general result. The grant can break the parity of cash balances,
   but it is paid only on a branch where the rate is zero. -/
set_option autoImplicit false
namespace Concern.Account.Episode

variable (p : Params) (s : Nat) (taken : Bool)

abbrev replies := branch p s .dated taken

theorem table (m : Mode) : (· ∈ paths p m) = can p m := by
  funext x
  exact propext (listed p m x)

theorem sameAmount (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1)
    {m : Mode} {x y : End} (hx : can p m x) (hy : can p m y)
    (tie : after (proceeds s) (loss p taken) x = after (proceeds s) (loss p taken) y) :
    proceeds s x = proceeds s y := by
  obtain ⟨g,_,rfl⟩ := hx
  obtain ⟨k,_,rfl⟩ := hy
  by_cases filter : m = .filtered
  · subst m
    simpa [after,loss,endAt] using tie
  · have no (a : Gate) : proceeds s (endAt p m a) = amount (endAt p m a) := by
      simp [proceeds,endAt,filter]
    unfold after at tie
    rw [no,no] at tie ⊢
    exact noMoneyTie p taken odd tie

theorem fulfills (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) (m : Mode) :
    can p m (replies p s taken m) ∧
    later (proceeds s) (priced damage (weight p taken)) (can p m) (replies p s taken m) := by
  rw [amountLoss]
  have h := maximizes p.reverse (after (proceeds s) (loss p taken)) (endAt p m .release)
    ((further p m).map (endAt p m))
  have feasible : can p m (replies p s taken m) := (listed p m _).mp h.1
  refine ⟨feasible,?_⟩
  intro y hy
  exact ⟨h.2 _ ((listed p m _).mpr hy),fun tie =>
    Int.le_of_eq (sameAmount p s taken odd hy feasible tie)⟩

theorem branchBest (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) (m : Mode)
    {x : End} (hx : x ∈ paths p m) :
    best (after (proceeds s) (loss p taken)) (· ∈ paths p m) x ↔
    best (onList (proceeds s) damage (weight p taken) (paths p m)) (· ∈ paths p m) x := by
  rw [listed] at hx
  rw [table]
  have eq (y : End) (hy : can p m y) :
      onList (proceeds s) damage (weight p taken) (paths p m) y =
        standing (proceeds s) (loss p taken) (can p m) y := by
    rw [onList_eq,table,localScore _ _ _ _ (oneMode p taken) hy,amountLoss]
  constructor
  · intro top y hy
    rw [eq _ hy,eq _ hx]
    apply (later_iff (proceeds s) (loss p taken) hx).mp _ y hy
    intro z hz
    exact ⟨top z hz,fun tie => Int.le_of_eq (sameAmount p s taken odd hz hx tie)⟩
  · intro top
    have laterBest : later (proceeds s) (loss p taken) (can p m) x := by
      apply (later_iff _ _ hx).mpr
      intro y hy
      rw [← eq _ hy,← eq _ hx]
      exact top _ hy
    exact fun y hy => (laterBest y hy).1

theorem sameReply (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) (scope : Scope) :
    branch p s scope taken = replies p s taken := by
  funext m
  cases scope with
  | dated => rfl
  | all | replies =>
    symm
    exact sameChoice p.reverse (fun _ h => branchBest p s taken odd m h)

theorem allOffered (available : p.fee ≤ 8) (m : Mode) :
    m ∈ Mode.noLesson :: modes p := by
  cases m <;> simp [modes,available]

theorem originally (available : p.fee ≤ 8) (odd : p.lossTwice = 0 ∨ p.lossTwice % 2 = 1) :
    ∃ i, route p s .dated taken = replies p s taken i ∧
      dated (proceeds s) (priced damage (weight p taken)) (can p) (replies p s taken) i := by
  have h := maximizes p.reverse (proceeds s) (replies p s taken .noLesson)
    ((modes p).map (replies p s taken))
  have which : ∃ i, route p s .dated taken = replies p s taken i := by
    rcases List.mem_cons.mp h.1 with e | rest
    · exact ⟨.noLesson,e⟩
    obtain ⟨m,_,eq⟩ := List.mem_map.mp rest
    exact ⟨m,eq.symm⟩
  obtain ⟨i,hi⟩ := which
  refine ⟨i,hi,fun m => (fulfills p s taken odd m).1,fun m => (fulfills p s taken odd m).2,?_⟩
  intro m
  rw [← hi]
  apply h.2
  exact List.mem_map.mpr ⟨m,allOffered p available m,rfl⟩

#print axioms originally
#print axioms sameReply
end Concern.Account.Episode
