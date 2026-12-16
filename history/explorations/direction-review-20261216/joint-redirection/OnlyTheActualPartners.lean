import WhenSomethingMustCease

/-! Which prior activities could have been retained? In a genuine
conflict every proper selection of the old partners can be kept.
Asking for all of them can fail. Nothing in the initial request
names a preferred loss, or even requires one. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s P : State G}
    {z x : G} {n : ℕ} {p : Plan G}

/-- Can any old route, avoiding z, get a new interaction partner
for z ready with two attempts to spare? -/
def newContact (s : State G) (z : G) (n : ℕ) :=
  ∃ L : Script G, L.length + 2 ≤ n ∧ z ∉ seen s L ∧ ¬actsWith (seen s L) z ⊆ s

theorem byWhatTime (out : z ∉ s) (time : sooner s {z} n) : 2 ≤ n := by
  obtain ⟨L,len,yes⟩ := time
  cases L with
  | nil => exact (out (yes (mem_singleton_self ..))).elim
  | cons c L => rw [List.length_cons] at len;omega

theorem preventsTest (sub : P ⊆ s) (out : z ∉ s) (time : 2 ≤ n) :
    ¬canExpose P s z n ↔ blockedBy s s z ∧ ¬newContact s z n ∧ actsWith s z ⊆ P := by
  constructor
  · intro no
    have first : blockedBy P s z := Classical.byContradiction fun ok =>
      no ⟨[],time,out,ok⟩
    obtain ⟨closed,all⟩ := (exactlyThese sub).mp first
    refine ⟨closed,?_,all⟩
    rintro ⟨L,b,h,new⟩
    obtain ⟨x,m,noX⟩ := not_subset.mp new
    obtain ⟨here,act⟩ := mem_filter.mp m
    exact no ⟨L,b,h,opening sub (startSub ..) here noX act⟩
  rintro ⟨closed,late,all⟩ ⟨L,b,h,probe⟩
  have old : actsWith (seen s L) z ⊆ s :=
    Classical.byContradiction (fun m => late ⟨L,b,h,m⟩)
  exact probe (fun x m d => (exactlyThese sub).mpr ⟨closed,all⟩ x
    (old (mem_filter.mpr ⟨m,d⟩)) d)

theorem rightTime (out : z ∉ s) (ok : common s z {z} n) : sooner s {z} n := by
  rcases forcedChoice out ok with ⟨L,_,h,no⟩|early
  · exact (no ((endSub ..) (h (mem_singleton_self ..)))).elim
  exact early

theorem immediateOnly (sub : P ⊆ s) (out : z ∉ s) (ok : common s z {z} n)
    (loss : ¬possibleWhile P s z n) : canMake s z :=
  Classical.byContradiction fun no =>
    loss (neededIntermediate sub out no (rightTime out ok)).weak

/-- Assuming the positive request can be met, exactly three
conditions together forbid continuous protection. -/
theorem lossExactly (sub : P ⊆ s) (out : z ∉ s) (ok : common s z {z} n) :
    ¬possibleWhile P s z n ↔
      blockedBy s s z ∧ ¬newContact s z n ∧ actsWith s z ⊆ P := by
  have early := rightTime out ok
  rw [bothNeeded sub out,and_iff_right early]
  exact preventsTest sub out (byWhatTime out early)

theorem releaseAny (sub : P ⊆ s) (out : z ∉ s) (ok : common s z {z} n)
    (free : ¬actsWith s z ⊆ P) : restores P s z n := by
  apply (mayRestore sub out).mpr
  exact Classical.byContradiction fun no => free ((lossExactly sub out ok).mp no).2.2

def disappears (s : State G) (n : ℕ) (p : Plan G) (x : G) :=
  ∃ k < n, x ∈ finish s k p ∧ x ∉ finish s (k+1) p

theorem firstDisappearance (sub : P ⊆ s) (lost : ¬keptDuring P s (path s n p)) :
    ∃ x ∈ P, disappears s n p x := by
  induction n generalizing p s with
  | zero => exact (lost sub).elim
  | succ n ih =>
    cases p with
    | stop => exact (lost sub).elim
    | ask i j yes no =>
      rw [path,keptDuring] at lost
      by_cases stays : P ⊆ step s i j
      · obtain ⟨x,m,k,b,l,r⟩ := ih stays (fun ok => lost ⟨sub,ok⟩)
        refine ⟨x,m,k+1,by omega,?_,?_⟩
        · rw [finish,path,run];exact l
        rw [finish,path,run];exact r
      obtain ⟨x,m,out⟩ := not_subset.mp stays
      exact ⟨x,m,0,by omega,sub m,out⟩

theorem oneActuallyStops (out : z ∉ s) (conflict : ¬possibleWhile s s z n)
    (l : z ∈ finish s n p) (r : z ∈ finish (insert z s) n p) :
    ∃ x ∈ actsWith s z, disappears s n p x ∨ disappears (insert z s) n p x := by
  have ok : common s z {z} n := ⟨p,singleton_subset_iff.mpr l,singleton_subset_iff.mpr r⟩
  have inc : actsWith s z ⊆ s := filter_subset ..
  obtain ⟨closed,late,_⟩ := (lossExactly (Subset.refl s) out ok).mp conflict
  have no := (lossExactly inc out ok).mpr ⟨closed,late,Subset.refl _⟩
  by_cases stays : keptDuring (actsWith s z) s (path s n p)
  · obtain ⟨x,m,gone⟩ := firstDisappearance (p := p) (n := n) (inc.trans (subset_insert z s))
      (fun good => no ⟨p,⟨l,stays⟩,⟨r,good⟩⟩)
    exact ⟨x,m,.inr gone⟩
  obtain ⟨x,m,gone⟩ := firstDisappearance inc stays
  exact ⟨x,m,.inl gone⟩

end JointDecision.Attempts.Futures
