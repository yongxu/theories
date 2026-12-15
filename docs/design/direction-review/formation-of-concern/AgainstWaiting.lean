import CommonCharge
import Choice

/- A transferable refutation that does not count units of price or value.
   One indivisible outside option is available at a given time. Charges
   may vary between times. Nothing discloses the score or the runner-up. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Inquiry

variable {S X Z : Type} {r : Log S X}

/-- Choosing x over y links x to every occasion when y has to be
    strictly better than declining. Reach uses *only* observed choices. -/
inductive Reach (r : Log S X) : X → S → Prop
  | took {s l x} (e : (s,l,some x) ∈ r) : Reach r x s
  | via {s t l x y} (e : (s,l,some x) ∈ r) (here : y ∈ l) (next : Reach r y t) :
      Reach r x t

theorem Reach.more {x : X} {t : S} {q : Log S X} (h : Reach r x t)
    (inc : ∀ e ∈ r, e ∈ q) : Reach q x t := by
  induction h with
  | took e => exact .took (inc _ e)
  | via e here _ ih => exact .via (inc _ e) here ih

/-- ranks refer to the relative attractions of declining on each occasion.
    Only ordinal comparisons are used. In particular a larger rank means
    that an item must be better to be taken. -/
def obstruction (rank : S → Nat) (r : Log S X) :=
  ∃ s l, (s,l,none) ∈ r ∧ ∃ x ∈ l, ∃ t, Reach r x t ∧ rank s ≤ rank t

/-- Fixed item comparisons. On taking, all items in the menu are weakly
    below the choice, which is not weakly below the outside option.
    On leaving, all items are weakly below it. -/
def recorded (le : Z → Z → Prop) (u : X → Z) (outside : S → Z)
    (r : Log S X) : Prop :=
  (∀ s l, (s,l,none) ∈ r → ∀ y ∈ l, le (u y) (outside s)) ∧
  (∀ s l x, (s,l,some x) ∈ r →
    (∀ y ∈ l, le (u y) (u x)) ∧ ¬ le (u x) (outside s))

/-- The impossibility needs neither numbers nor a tie rule among goods.
    It does require that declining wins ties with taking. -/
theorem refutes {rank : S → Nat} {le : Z → Z → Prop}
    {u : X → Z} {outside : S → Z} (order : Concern.OrderLaw le)
    (agenda : ∀ s t, rank s ≤ rank t → le (outside s) (outside t))
    (h : recorded le u outside r) : ¬ obstruction rank r := by
  have below {x : X} {t : S} (link : Reach r x t) : ¬ le (u x) (outside t) := by
    induction link with
    | took e => exact (h.2 _ _ _ e).2
    | via e here _ ih => exact fun bad => ih (order.chain ((h.2 _ _ _ e).1 _ here) bad)
  rintro ⟨s,l,waited,x,hx,t,link,ranked⟩
  exact below link (order.chain (h.1 _ _ waited _ hx) (agenda _ _ ranked))

def byPrice (c : S → Nat) : Band S X := exactCost fun s _ => c s

variable [DecidableEq X]

theorem faithful {u : X → Nat} {c : S → Nat} (h : explains (byPrice c) u r) :
    recorded (· ≤ ·) u c r := by
  have facts := (exact_iff ..).mp h
  refine ⟨fun _ _ e => (leave_iff ..).mp (facts _ _ _ e),?_⟩
  intro s l x e
  obtain ⟨_,pos,all,_⟩ := (take_iff ..).mp (facts _ _ _ e)
  simp only [net] at pos all
  exact ⟨fun z hz => by have := all z hz; omega,by omega⟩

theorem fromEarlier (x : X) (l : List X) (y : X)
    (h : y ∈ earlier x l) : y ∈ l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [earlier] at h
    split at h
    · contradiction
    rcases List.mem_cons.mp h with e | mem
    · exact List.mem_cons.mpr (.inl e)
    exact List.mem_cons_of_mem _ (ih mem)

/-- A uniform upper bound on the charges reachable from x controls the
    value required for x. Advancing by one per row suffices for tie-breaking. -/
theorem propagated (c : S → Nat) (bound : Nat) (r : Log S X) (x : X)
    (cap : ∀ t, Reach r x t → c t ≤ bound) :
    required (byPrice c) r x ≤ bound + r.length := by
  induction r generalizing x with
  | nil => exact Nat.zero_le _
  | cons row r ih =>
    obtain ⟨s,l,a⟩ := row
    have tail := ih x fun t h => cap t (h.more (fun _ e => List.mem_cons_of_mem _ e))
    rw [List.length_cons]
    cases a with
    | none => rw [required]; omega
    | some z =>
      rw [required,raise]
      split
      · subst z
        have first := cap s (.took (List.mem_cons_self ..))
        have lim (y : X) (hy : y ∈ l) :
            net (required (byPrice c) r) (fun _ => c s) y ≤ bound + r.length - c s := by
          have aux := ih y fun t h => cap t (.via (List.mem_cons_self ..) hy
            (h.more (fun _ e => List.mem_cons_of_mem _ e)))
          dsimp only [net]; omega
        let w := net (required (byPrice c) r) (fun _ => c s)
        have a : evalSet w l ≤ bound + r.length - c s := (belowAll ..).mpr lim
        have b : evalSet w (earlier x l) ≤ bound + r.length - c s :=
          (belowAll ..).mpr fun y hy => lim y (fromEarlier x l y hy)
        change max (required (byPrice c) r x)
          (c s + max (evalSet w l) (evalSet w (earlier x l) + 1)) ≤ _
        omega
      · omega

/-- One embedding suffices for all the choices in this record. We allow
    unused ranks and repeated ranks. Only the order matters. -/
def spread (r : Log S X) (rank : S → Nat) (s : S) := rank s * (r.length + 1)

theorem realizes (rank : S → Nat) (v : valid r) (o : once r)
    (no : ¬ obstruction rank r) :
    ∃ u, explains (byPrice (spread r rank)) u r := by
  apply (refusal_iff v o).mpr
  intro s l e x hx
  have strict (t : S) (h : Reach r x t) : rank t < rank s :=
    Nat.lt_of_not_ge fun bad => no ⟨s,l,e,x,hx,t,h,bad⟩
  change required _ r x ≤ rank s * (r.length + 1)
  by_cases zero : rank s = 0
  · have noTake : ¬ usedHere r x := by
      rintro ⟨t,m,took⟩
      have := strict t (.took took)
      omega
    rw [unchosen _ noTake]
    exact Nat.zero_le _
  · let b := (rank s - 1) * (r.length + 1)
    have cap (t : S) (h : Reach r x t) : spread r rank t ≤ b :=
      Nat.mul_le_mul_right _ (by have := strict t h; omega)
    have le := propagated (spread r rank) b r x cap
    have bound : b + (r.length + 1) = rank s * (r.length + 1) := by
      unfold b
      rw [← Nat.succ_mul,show (rank s - 1).succ = rank s by omega]
    omega

/-- Recover exactly when some fixed evaluation and a common price schedule
    of the specified order give the choices. The obstruction ignores the
    arbitrary within-menu order even though the witnessing program uses it. -/
theorem byRank_iff (rank : S → Nat) (v : valid r) (o : once r) :
    (∃ u c, (∀ s t, c s ≤ c t ↔ rank s ≤ rank t) ∧ explains (byPrice c) u r) ↔
      ¬ obstruction rank r := by
  constructor
  · rintro ⟨u,c,same,h⟩
    exact refutes ⟨Nat.le_refl,Nat.le_trans⟩ (fun s t p => (same s t).mpr p) (faithful h)
  · intro no
    obtain ⟨u,h⟩ := realizes rank v o no
    refine ⟨u,spread r rank,?_,h⟩
    intro s t
    unfold spread
    exact Nat.mul_le_mul_right_iff (by omega)

/-- One fixed program for this whole adaptive experiment, using prices
    which are functions of the state. No score bits in the observation. -/
theorem byRank_run (rank : S → Nat) (t : Test S X) {p : Pick S X} (ok : mayWait p)
    (n : Nat) (s : S) (used : List X) :
    (∃ u, ∃ c : S → Nat, (∀ i j, c i ≤ c j ↔ rank i ≤ rank j) ∧
      run t (buys u (fun i _ => c i)) n s used = run t p n s used) ↔
      ¬ obstruction rank (run t p n s used) := by
  obtain ⟨v,o,_⟩ := run_once ok t n s used
  simp only [feedback]
  exact byRank_iff rank v o

/-- In the absence of independent price information even the common
    charge model fits all one-use logs. At most two distinct charges
    suffice, with the high one used on wait rows. -/
theorem twoLevels (v : valid r) (o : once r) :
    ∃ u, ∀ s l a, (s,l,a) ∈ r →
      choose u (fun _ => if a.isSome then 0 else (purchases r).length) l = a := by
  have bound : ∀ x, minimum r x ≤ (purchases r).length := by
    intro x
    have le := propagated (S := S) (fun _ => 0) 0 (purchases r) x (fun _ _ => Nat.le_refl _)
    rw [Nat.zero_add] at le
    exact le
  have admissible : valid (purchases r) :=
    fun _ _ _ e => v _ _ _ (List.mem_filter.mp e).1
  have take := (exact_iff ..).mp (sufficient (b := flat S X) admissible (stillOnce o)
    (fun _ _ e => False.elim (by have := (List.mem_filter.mp e).2; contradiction)))
  refine ⟨minimum r,?_⟩
  intro s l a e
  cases a with
  | none => exact (leave_iff ..).mpr fun x _ => bound x
  | some x => exact take _ _ _ (List.mem_filter.mpr ⟨e,rfl⟩)

#print axioms refutes
#print axioms byRank_iff
end OrbitAudit.Stock.Inquiry
