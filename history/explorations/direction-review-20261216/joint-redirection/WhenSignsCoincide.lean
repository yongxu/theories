import TheActualHandoff
import SameInstruction

/-! Withdraw the signed reading. Even the entire function from
test amplitudes to scalar responses may fail to separate the two
outer descendants. Their proposals then admit a cancelling order. -/
set_option autoImplicit false
namespace InTime.Arrivals
open LastCrossing SharedDecision JointDecision.Raw.Four JointDecision.Attempts
open AtTheReceiver Composite JointDecision.Hidden Division.Return Division.Return.Amount
noncomputable section
open Division.Demo
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}

def probe (x : Axes → ℤ) (k : ℤ) := (fromValue k x x).y

theorem sameProbe (u : Shares) :
    probe ((whole false u).rows (place middle a)) =
    probe ((whole false u).rows (place middle b)) := by
  let r := family (lastStock false) middle u
  have h : Hub r.rows m := shape (goneAtD false) u
  have ha := h.unit a (by decide)
  have hb := h.unit b (by decide)
  simp only [Division.Return.size] at ha hb
  have e : Division.gain (r.rows a) (r.rows a) = Division.gain (r.rows b) (r.rows b) := by omega
  change probe (r.rows a) = probe (r.rows b)
  funext k
  simp only [probe,driven,(trace _ _).1,times,e]

def withoutSign (u : Shares) (n : ℕ) (i : Places) :=
  let r := whole false u
  let row := r.rows (place middle i)
  let τ := fun j => issue (r.rows j) 0 (noneRaised Entire j)
  (localView r τ n (noneRaised Entire) (place middle i),probe row)

theorem noClock (u : Shares) (n : ℕ)
    (zero : ∀ i, (family (lastStock false) middle u).data i = 0) :
    withoutSign u n a = withoutSign u n b := by
  have all (i : Places) :
      localView (whole false u) (fun _ => 0) n (noneRaised Entire) (place middle i) =
        (some false,fun _ => 0) := by
    rw [sixWrite]
    exact zeroPast zero (fun _ => 0) i (Nat.zero_le n)
  unfold withoutSign
  dsimp only
  have e : (fun j => issue ((whole false u).rows j) 0 (noneRaised Entire j)) = fun _ => 0 := by
    funext j;simp [issue,noneRaised]
  rw [e]
  exact Prod.ext ((all a).trans (all b).symm) (sameProbe u)

theorem onTime (n : ℕ) (h : 3 ≤ n) :
    inReach ((fun _ : Entire => 0) ∘ place middle) n := by
  intro i j
  simp only [Function.comp_apply,zero_add,CommonField.distance]
  split_ifs <;> omega

/-- Compare both readers on a single reachable, unopposed
instance and the very same execution interface. -/
theorem withoutDirection (fr : d.Free) (ne : p ≠ q) :
    ∃ v u, JointDecision.Field.inherits (changed d p q false true 0 0) middle v ∧
      JointDecision.Field.inherits v none u ∧
      ¬refused false (noneRaised Entire ∘ place middle) ∧
      ∀ n, 3 ≤ n →
        let s := afterTrials d p q p
        let t := both d powers p q
        let S : Finset Places := {a,b}
        inReach ((fun _ : Entire => 0) ∘ place middle) n ∧
        succeeds (orders d p q (fun _ => 0) false u (noneRaised Entire) n) s t d.a S ∧
        (∀ rule : View n × (ℤ → ℤ) → Option (Assignment G),
          let cmd := fun i => rule (withoutSign u n i)
          ∃ k w, Took cmd (beginAt cmd S s) k w ∧ ended cmd w ∧ w.stock = s ∧ s ≠ t) ∧
        (∀ k, ∀ rule : View n × (ℤ → ℤ) → Plan G,
          Weave s k (rule (withoutSign u n a)) k (rule (withoutSign u n b)) s) := by
  obtain ⟨v,u,x,y,z⟩ := noDistinction fr ne
  have eq : changed d p q false true 0 0 = lastValues d p q p false 0 := by
    have zero (u : Division.Values J) : Division.adjust u last 0 = u := by
      funext l;simp [Division.adjust,Division.spike]
    simp [LastCrossing.changed,LastCrossing.which,lastValues,zero]
  rw [← eq] at x
  have quiet : ¬refused false (noneRaised Entire ∘ place middle) := by simp [LastCrossing.refused,noneRaised]
  refine ⟨v,u,x,y,quiet,?_⟩
  intro n h s t S
  refine ⟨onTime n h,?_,?_,?_⟩
  · exact (handoff fr ne (fun _ => 0) ⟨h,onTime n h⟩ false true false 0 x y
      (noneRaised Entire) (show S.Nonempty from ⟨a,Finset.mem_insert_self ..⟩)).2 quiet
  · intro rule cmd
    obtain ⟨k,w,happened,done,unchanged⟩ := collision (cmd := cmd)
      (show a ≠ b by decide) (congrArg rule (noClock u n z)) s
    refine ⟨k,w,happened,done,unchanged,?_⟩
    have r : s = leftWith d powers p := realStart fr ne true
    rw [r]
    exact ne_of_ssubset (moreThanOne fr powers (show p.val ≠ q.val from fun e => ne (Subtype.ext e)))
  intro k rule
  rw [noClock u n z]
  exact paired ..

end
end InTime.Arrivals
