import Init

/-!
Recover the positive contributions present at a single contact. A mask
keeps the listed coordinates at their original values and zeros the others.
Each term records its positive contribution when fully present, expressed in
common units. This assumes additive readings and repeatable masking. It
does not assume that the learner knows the number, arities or locations of
the terms. Repeated supports are recovered as one contribution.

From formal/ run
lean -j1 -DwarningAsError=true ../docs/design/direction-review/learning-renewal/Support.lean
-/
namespace Support

abbrev Mask := List Nat

structure Term where
  support : Mask
  amount : Nat
  positive : 0 < amount

/-- Order and multiplicity of indices in a mask have no effect. -/
def present (a x : Mask) : Bool := a.all (fun i => x.contains i)

theorem presentIff (a x : Mask) : present a x = true ↔ a ⊆ x :=
  ⟨fun h _ hi => List.contains_iff_mem.mp (List.all_eq_true.mp h _ hi),
   fun h => List.all_eq_true.mpr fun _ hi => List.contains_iff_mem.mpr (h hi)⟩

def part (a : Mask) (n : Nat) (x : Mask) : Nat := if present a x then n else 0

def read : List Term → Mask → Nat
  | [], _ => 0
  | t :: ts, x => part t.support t.amount x + read ts x

theorem positive (ts : List Term) (x : Mask) :
    0 < read ts x ↔ ∃ t ∈ ts, t.support ⊆ x := by
  induction ts with
  | nil =>
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun ⟨_,e,_⟩ => nomatch e⟩
  | cons a ts ih =>
    rw [read]
    constructor
    · intro h
      cases e : present a.support x with
      | true => exact ⟨a, List.mem_cons_self, (presentIff _ _).mp e⟩
      | false =>
        have zero : part a.support a.amount x = 0 := if_neg (fun v => Bool.noConfusion (e.symm.trans v))
        rw [zero, Nat.zero_add] at h
        obtain ⟨t,mem,sub⟩ := ih.mp h
        exact ⟨t,List.mem_cons_of_mem _ mem,sub⟩
    · rintro ⟨t,mem,sub⟩
      cases mem with
      | head =>
        have eq : part a.support a.amount x = a.amount := if_pos ((presentIff _ _).mpr sub)
        rw [eq]
        exact Nat.lt_of_lt_of_le a.positive (Nat.le_add_right _ _)
      | tail _ mem =>
        exact Nat.lt_of_lt_of_le (ih.mpr ⟨t, mem, sub⟩) (Nat.le_add_left _ _)

/-- The deletion order of JointTrigger.reduceWith. Only the sign of a new
    reading enters each deletion decision. -/
def reduce (sample : Mask → Nat) : Mask → Mask → Mask
  | [], keep => keep
  | i :: todo, keep =>
    reduce sample todo (if 0 < sample (keep ++ todo) then keep else keep ++ [i])

def Minimal (sample : Mask → Nat) (c : Mask) :=
  0 < sample c ∧ ∀ y : Mask, y ⊆ c → 0 < sample y → c ⊆ y

private theorem search (sample : Mask → Nat)
    (up : ∀ a b : Mask, a ⊆ b → 0 < sample a → 0 < sample b)
    (todo keep : Mask) (hit : 0 < sample (keep ++ todo))
    (need : ∀ y : Mask, y ⊆ keep ++ todo → 0 < sample y → keep ⊆ y) :
    reduce sample todo keep ⊆ keep ++ todo ∧ Minimal sample (reduce sample todo keep) := by
  induction todo generalizing keep with
  | nil =>
    rw [List.append_nil] at hit need ⊢
    exact ⟨List.Subset.refl _, hit, need⟩
  | cons i rest ih =>
    rw [reduce]
    split
    next yes =>
      have sub : keep ++ rest ⊆ keep ++ (i :: rest) := by
        intro j mem
        exact List.mem_append.mpr ((List.mem_append.mp mem).imp_right (List.mem_cons_of_mem _))
      obtain ⟨h, m⟩ := ih keep yes fun y a b => need y (List.Subset.trans a sub) b
      exact ⟨List.Subset.trans h sub, m⟩
    next no =>
      have eq : (keep ++ [i]) ++ rest = keep ++ i :: rest := List.append_assoc keep [i] rest
      rw [← eq] at hit ⊢
      apply ih _ hit
      rw [eq]
      intro y sub pos j mem
      rcases List.mem_append.mp mem with old | added
      · exact need y sub pos old
      · obtain rfl := List.mem_singleton.mp added
        by_cases hy : j ∈ y
        · exact hy
        · apply False.elim
          apply no
          refine up y _ ?_ pos
          intro k hk
          rcases List.mem_append.mp (sub hk) with l | r
          · exact List.mem_append.mpr (.inl l)
          rcases List.mem_cons.mp r with rfl | r
          · exact absurd hk hy
          · exact List.mem_append.mpr (.inr r)

/-- Terms outside c, used in the proof only. -/
def outside (ts : List Term) (c : Mask) :=
  ts.filter (fun t => !(present t.support c))

private theorem outsideCons (a : Term) (ts : List Term) (c : Mask) :
    outside (a :: ts) c =
      if present a.support c then outside ts c else a :: outside ts c := by
  unfold outside
  rw [List.filter_cons]
  cases present a.support c <;> rfl

private theorem account (ts : List Term) (c x : Mask)
    (pure : ∀ t ∈ ts, t.support ⊆ c → c ⊆ t.support) :
    read ts x = part c (read ts c) x + read (outside ts c) x := by
  induction ts with
  | nil =>
    change 0 = part c 0 x + 0
    unfold part
    cases present c x <;> rfl
  | cons a ts ih =>
    specialize ih (fun t m => pure t (List.mem_cons_of_mem _ m))
    rw [read, read, outsideCons, ih]
    cases e : present a.support c with
    | false =>
      have zero : part a.support a.amount c = 0 := if_neg (fun h => Bool.noConfusion (e.symm.trans h))
      rw [zero, Nat.zero_add]
      exact Nat.add_left_comm _ _ _
    | true =>
      have sub := (presentIff _ _).mp e
      have back := pure a List.mem_cons_self sub
      have same : present a.support x = present c x := by
        apply Bool.eq_iff_iff.mpr
        exact ⟨fun h => (presentIff _ _).mpr (List.Subset.trans back ((presentIff _ _).mp h)),
          fun h => (presentIff _ _).mpr (List.Subset.trans sub ((presentIff _ _).mp h))⟩
      unfold part
      rw [e, same]
      cases present c x
      · exact Nat.zero_add _
      · exact (Nat.add_assoc _ _ _).symm

/-- At the chosen mask every active term has precisely this support.
    The last identity gives the exact residual after subtraction on *any*
    mask, including masks which were never tested. -/
theorem extract (ts : List Term) (sample : Mask → Nat)
    (model : ∀ x, sample x = read ts x) (whole : Mask) (hit : 0 < sample whole) :
    let c := reduce sample whole []
    c ⊆ whole ∧ Minimal sample c ∧
    (∃ t ∈ ts, t.support ⊆ c ∧ c ⊆ t.support) ∧
    (∀ t ∈ ts, t.support ⊆ c → c ⊆ t.support) ∧
    ∀ x, sample x = part c (sample c) x + read (outside ts c) x := by
  have fires (x : Mask) : 0 < sample x ↔ ∃ t ∈ ts, t.support ⊆ x := by
    rw [model]; exact positive ts x
  have up : ∀ a b : Mask, a ⊆ b → 0 < sample a → 0 < sample b := by
    intro a b sub p
    obtain ⟨t,h,m⟩ := (fires a).mp p
    exact (fires b).mpr ⟨t,h,List.Subset.trans m sub⟩
  let c := reduce sample whole []
  obtain ⟨small, minimal⟩ := search sample up whole [] hit (fun _ _ _ => List.nil_subset _)
  have pure : ∀ t ∈ ts, t.support ⊆ c → c ⊆ t.support :=
    fun t m s => minimal.2 _ s ((fires _).mpr ⟨t,m,List.Subset.refl _⟩)
  obtain ⟨t,m,s⟩ := (fires c).mp minimal.1
  refine ⟨small, minimal, ⟨t,m,s,pure t m s⟩, pure, ?_⟩
  intro x
  change sample x = part c (sample c) x + _
  rw [model x, model c]
  exact account ts c x pure


/-- The learner has the measurement function and a list of coordinates.
    On arbitrary inputs an inconsistent reading can stop a scan. -/
def scan (whole : Mask) : Nat → (Mask → Nat) → List Term
  | 0, _ => []
  | n + 1, sample =>
    if 0 < sample whole then
      let c := reduce sample whole []
      if h : 0 < sample c then
        ⟨c, sample c, h⟩ :: scan whole n (fun x => sample x - part c (sample c) x)
      else []
    else []

/-- Every successful pass takes at least one unit off the full reading.
    Fuel is derived from observation, never from the hidden list. -/
def learn (sample : Mask → Nat) (whole : Mask) := scan whole (sample whole) sample

def Occurs (xs : List Term) (a : Mask) :=
  ∃ t ∈ xs, t.support ⊆ a ∧ a ⊆ t.support

/-- Total contribution of terms with support exactly c (as a set). -/
def mass : List Term → Mask → Nat
  | [], _ => 0
  | t :: ts, c =>
    (if present c t.support then part t.support t.amount c else 0) + mass ts c

private theorem pureMass (ts : List Term) (c : Mask)
    (pure : ∀ t ∈ ts, t.support ⊆ c → c ⊆ t.support) :
    read ts c = mass ts c := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    rw [read, mass, ih (fun t m => pure t (List.mem_cons_of_mem _ m))]
    cases e : present c a.support with
    | true => rfl
    | false =>
      have off : ¬ present a.support c = true :=
        fun h => Bool.noConfusion (e.symm.trans ((presentIff _ _).mpr
          (pure a List.mem_cons_self ((presentIff _ _).mp h))))
      unfold part
      rw [if_neg off]
      rfl

private theorem laterMass (ts : List Term) (c x : Mask) (later : ¬ x ⊆ c) :
    mass (outside ts c) x = mass ts x := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    rw [outsideCons]
    split
    next e =>
      have off : ¬ present x a.support = true :=
        fun h => later (List.Subset.trans ((presentIff _ _).mp h) ((presentIff _ _).mp e))
      rw [ih, mass, if_neg off, Nat.zero_add]
    next => rw [mass, mass, ih]

structure Recovery (found truth : List Term) : Prop where
  values : ∀ x, read found x = read truth x
  genuine : ∀ t ∈ found, Occurs truth t.support
  complete : ∀ t ∈ truth, Occurs found t.support
  amounts : ∀ t ∈ found, t.amount = mass truth t.support
  order : found.Pairwise (fun t u => ¬ u.support ⊆ t.support)

private theorem empty (ts : List Term) (whole : Mask)
    (covers : ∀ t ∈ ts, t.support ⊆ whole) (zero : ¬ 0 < read ts whole) :
    ts = [] := by
  cases ts with
  | nil => rfl
  | cons t ts => exact absurd ((positive _ _).mpr
      ⟨t,List.mem_cons_self,covers t List.mem_cons_self⟩) zero

private theorem nothing : Recovery [] [] :=
  ⟨fun _ => rfl, (fun _ m => nomatch m), (fun _ m => nomatch m),
   (fun _ m => nomatch m), .nil⟩

private theorem completeScan (whole : Mask) (fuel : Nat) (ts : List Term)
    (sample : Mask → Nat) (model : ∀ x, sample x = read ts x)
    (covers : ∀ t ∈ ts, t.support ⊆ whole) (budget : sample whole ≤ fuel) :
    Recovery (scan whole fuel sample) ts := by
  induction fuel generalizing ts sample with
  | zero =>
    rw [model] at budget
    rw [empty ts whole covers (Nat.not_lt.mpr budget)]
    exact nothing
  | succ n ih =>
    rw [scan]
    split
    next hit =>
      obtain ⟨small, minimal, real, pure, ledger⟩ := extract ts sample model whole hit
      let c := reduce sample whole []
      have paid : 0 < sample c := minimal.1
      have exactRest (x : Mask) :
          sample x - part c (sample c) x = read (outside ts c) x := by
        exact (congrArg (fun y => y - part c (sample c) x) (ledger x)).trans
          (Nat.add_sub_cancel_left _ _)
      have drops : read (outside ts c) whole < sample whole := by
        have total : sample whole = part c (sample c) whole + read (outside ts c) whole := ledger _
        rw [total]
        exact Nat.lt_add_of_pos_left ((show part c (sample c) whole = sample c from
          if_pos ((presentIff _ _).mpr small)).symm ▸ paid)
      have smaller : sample whole - part c (sample c) whole ≤ n := by
        rw [exactRest]
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le drops budget)
      have included : outside ts c ⊆ ts := fun _ h => (List.mem_filter.mp h).1
      let rs := scan whole n (fun x => sample x - part c (sample c) x)
      have correct : Recovery rs (outside ts c) :=
        ih _ _ exactRest (fun t m => covers t (included m)) smaller
      have later (t : Term) (m : t ∈ rs) : ¬ t.support ⊆ c := by
        intro sub
        obtain ⟨u,mem,a,_⟩ := correct.genuine t m
        have on := (presentIff _ _).mpr (List.Subset.trans a sub)
        have off : (!(present u.support c)) = true := (List.mem_filter.mp mem).2
        rw [on] at off
        exact Bool.noConfusion off
      rw [dif_pos paid]
      change Recovery (⟨c, sample c, paid⟩ :: rs) ts
      constructor
      · intro x
        rw [read, correct.values]
        exact ((model x).symm.trans (ledger x)).symm
      · intro t mem
        cases mem with
        | head => exact real
        | tail _ m =>
          obtain ⟨u,m',a,b⟩ := correct.genuine t m
          exact ⟨u,included m',a,b⟩
      · intro t m
        cases h : present t.support c with
        | true =>
          have sub := (presentIff _ _).mp h
          exact ⟨_,List.mem_cons_self,pure t m sub,sub⟩
        | false =>
          have stays : t ∈ outside ts c :=
            List.mem_filter.mpr ⟨m, by change (!(present t.support c)) = true; rw [h]; rfl⟩
          obtain ⟨u,m',a,b⟩ := correct.complete t stays
          exact ⟨u,List.mem_cons_of_mem _ m',a,b⟩
      · intro t m
        cases m with
        | head => exact (model c).trans (pureMass ts c pure)
        | tail _ mem => exact (correct.amounts t mem).trans (laterMass ts c _ (later t mem))
      · exact .cons later correct.order
    next miss =>
      rw [model] at miss
      rw [empty ts whole covers miss]
      exact nothing

/-- Recover all and only true supports, and the value on every mask.
    No disjointness, common degree or upper bound on the number of
    terms is supplied. All contributing coordinates must be accessible. -/
theorem recover (ts : List Term) (sample : Mask → Nat) (whole : Mask)
    (model : ∀ x, sample x = read ts x)
    (covers : ∀ t ∈ ts, t.support ⊆ whole) :
    Recovery (learn sample whole) ts :=
  completeScan whole _ ts sample model covers (Nat.le_refl _)

#print axioms positive
#print axioms extract
#print axioms recover

end Support
