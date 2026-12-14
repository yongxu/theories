import ListedMenus
import ProductGoals

/-!
# Executable minimum and explanation certificate

For individual sources, return a contradictory pair or the least
capacity covering all denials. The de-duplicated reachability list for
each denial specifies the exact constituents for its single test.
-/
set_option autoImplicit false
namespace CheckCapacity

open ChoiceTests ListedMenus SeedHistory DisjointAssembly DisjointContext ScheduleChoice
variable {α : Type} [DecidableEq α]

def scan (es : List (α × α)) : List (α × α) → Except (α × α) Nat
  | [] => .ok 0
  | (y,x) :: rest =>
    let options := reached es y
    if x ∈ options then .error (y,x)
    else (scan es rest).map (max options.length)

def report (rows : List (Row α)) :=
  scan (positives rows) (negatives rows)

def admits (v : Except (α × α) Nat) (k : Nat) :=
  ∃ n, v = .ok n ∧ n ≤ k

theorem scanIff (es ns : List (α × α)) (k : Nat) :
    admits (scan es ns) k ↔
      ∀ y x, (y,x) ∈ ns → x ∉ reached es y ∧ (reached es y).length ≤ k := by
  induction ns with
  | nil => exact ⟨fun _ _ _ h => (List.not_mem_nil h).elim,fun _ => ⟨0,rfl,Nat.zero_le _⟩⟩
  | cons e ns ih =>
    obtain ⟨y,x⟩ := e
    have peel : (∀ a b, (a,b) ∈ (y,x)::ns →
        b ∉ reached es a ∧ (reached es a).length ≤ k) ↔
        (x ∉ reached es y ∧ (reached es y).length ≤ k) ∧
        (∀ a b, (a,b) ∈ ns → b ∉ reached es a ∧ (reached es a).length ≤ k) := by
      refine ⟨fun h => ⟨h _ _ (.head _),fun a b m => h a b (.tail _ m)⟩,?_⟩
      rintro ⟨h,t⟩ a b m
      rcases List.mem_cons.mp m with eq | n
      · cases eq
        exact h
      · exact t a b n
    rw [peel,← ih,scan]
    by_cases bad : x ∈ reached es y
    · simp [admits,bad]
    · cases h : scan es ns with
      | error => simp [admits,bad,Except.map]
      | ok n => simp [admits,bad,Except.map,Nat.max_le]

theorem failed {es ns : List (α × α)} {e : α × α}
    (err : scan es ns = .error e) :
    e ∈ ns ∧ e.2 ∈ reached es e.1 := by
  induction ns with
  | nil => cases err
  | cons a ns ih =>
    obtain ⟨y,x⟩ := a
    by_cases bad : x ∈ reached es y
    · simp only [scan,bad,if_true,Except.error.injEq] at err
      exact err ▸ (show (y,x) ∈ (y,x)::ns ∧ x ∈ reached es y from ⟨.head _,bad⟩)
    · simp only [scan,bad,if_false] at err
      cases s : scan es ns with
      | ok n => rw [s] at err; cases err
      | error other =>
        rw [s] at err
        cases err
        exact ⟨.tail _ (ih s).1,(ih s).2⟩

theorem matchesCone (rows : List (Row α)) (y : α) :
    cone (history rows) y = fun a => a ∈ reached (positives rows) y :=
  funext fun a => propext (reachedIff rows y a).symm

theorem reportIff (rows : List (Row α)) (ns : List Nat) :
    admits (report rows) (capacity ns) ↔
      Accounts (can ns seed) (history rows) := by
  rw [report,scanIff,exactIff]
  have size (y : α) : SmallCover.Small (capacity ns) (cone (history rows) y) ↔
      (reached (positives rows) y).length ≤ capacity ns := by
    rw [matchesCone]
    exact SmallCover.smallList (clean _)
  simp only [negativeIff,reachedIff,size]

theorem minimum {rows : List (Row α)} {n : Nat} (result : report rows = .ok n)
    (ns : List Nat) :
    CommonTest.Raw (can ns seed) (history rows) ↔ n ≤ capacity ns := by
  rw [ProductGoals.sources,← reportIff,result]
  simp [admits]

theorem errorPair {rows : List (Row α)} {y x : α} (h : report rows = .error (y,x)) :
    no (history rows) y x ∧ cone (history rows) y x :=
  ⟨(negativeIff rows y x).mp (failed h).1,(reachedIff rows y x).mp (failed h).2⟩

theorem impossible {rows : List (Row α)} {y x : α} (h : report rows = .error (y,x)) :
    ¬ Concern.Fits id (history rows) := by
  obtain ⟨⟨i,r,p⟩,path⟩ := errorPair h
  exact fun fit => (Concern.fits_iff _ _).mp fit ⟨_,i.property,x,y,p,r,path⟩

theorem attainable {rows : List (Row α)} {n : Nat} (result : report rows = .ok n) :
    capacity (List.replicate n 0) = n ∧
    CommonTest.Raw (can (List.replicate n 0) seed) (history rows) ∧
    Concern.Fits id (history rows) := by
  have size : capacity (List.replicate n 0) = n := by rw [fixedSize,Nat.pow_zero,Nat.mul_one]
  have raw := (minimum result _).mpr (Nat.le_of_eq size.symm)
  exact ⟨size,raw,(orderIff.mp (CommonTest.expand raw)).1⟩

def planFor (rows : List (Row α)) (ns : List Nat) (y : α) :=
  program ns (reached (positives rows) y)

/-- The computed list itself suffices. One can pack it into a single
allowed path which explains this negative comparison and respects all
positive comparisons. No search over families or trees is required. -/
theorem certificate {rows : List (Row α)} {ns : List Nat}
    (ok : admits (report rows) (capacity ns))
    {y x : α} (n : no (history rows) y x) :
    ∃ c, planFor rows ns y = some c ∧ permits ns c ∧ sides c = reached (positives rows) y ∧
      (∀ a, can ns seed a c ↔ ¬ cone (history rows) y a) ∧
      can ns seed x c ∧ ¬ can ns seed y c ∧
      ∀ a b, yes (history rows) a b → can ns seed b c → can ns seed a c := by
  have h := (scanIff _ _ _).mp ok y x ((negativeIff _ _ _).mpr n)
  have nd : (reached (positives rows) y).Nodup := clean _
  obtain ⟨c,run,p,eq⟩ := execute nd h.2
  have test (a : α) : can ns seed a c ↔ ¬ cone (history rows) y a := by
    rw [can,and_iff_right p,avoids,eq,and_iff_left nd,reachedIff]
  exact ⟨c,run,p,eq,test,(test _).mpr fun bad => h.1 ((reachedIff _ _ _).mpr bad),
    fun v => (test _).mp v (.here _),fun a b e hb => (test _).mpr fun ha =>
      (test _).mp hb ((down n).2 a b e ha)⟩

-- No explicit rejection, two linked silent offers, old contradiction,
-- a duplicate and a simultaneous pick. All computed by reduction.
#guard match report [{ first := 1, silent := [2] }] with
  | .ok 0 => true
  | _ => false
#guard match report [{ first := 0, excluded := [1] },
    { first := 1, silent := [2] }, { first := 2, silent := [3] },
    { first := 2, silent := [3] }] with
  | .ok 3 => true
  | _ => false
#guard match report [{ first := 5, further := [6], excluded := [1] },
    { first := 1, silent := [6] }] with
  | .error (1,5) => true
  | _ => false

-- Only used after checking the capacity and ruling out contradictions.
private def paths (rows : List (Row α)) (ns : List Nat) :=
  (distinct ((negatives rows).map Prod.fst)).filterMap (planFor rows ns)

/-- One path per distinct rejection. The outer option separates
failure from a successful empty family. Use report to distinguish
insufficient capacity from contradictory evidence. -/
def solve (rows : List (Row α)) (ns : List Nat) :=
  match report rows with
  | .error _ => none
  | .ok n => if n ≤ capacity ns then some (paths rows ns) else none

theorem solves (rows : List (Row α)) (ns : List Nat) :
    (∃ cs, solve rows ns = some cs) ↔ Accounts (can ns seed) (history rows) := by
  rw [← reportIff,solve]
  cases report rows with
  | error => simp [admits]
  | ok n => by_cases h : n ≤ capacity ns <;> simp [admits,h]

theorem explains {rows : List (Row α)} {ns : List Nat} {cs : List (List (Step α))}
    (done : solve rows ns = some cs) :
    EvidenceClosure.Explains (permits ns) (can ns seed)
      (yes (history rows)) (no (history rows)) (fun c => c ∈ cs) := by
  have ok := (reportIff _ _).mpr ((solves _ _).mp ⟨_,done⟩)
  obtain ⟨n,result,size⟩ := ok
  simp only [solve,result,if_pos size,Option.some.injEq] at done
  subst cs
  have ok : admits (report rows) (capacity ns) := ⟨n,result,size⟩
  have good (c : List (Step α)) (mem : c ∈ paths rows ns) :
      permits ns c ∧ ∀ a b, yes (history rows) a b → can ns seed b c → can ns seed a c := by
    obtain ⟨y,hy,hit⟩ := List.mem_filterMap.mp mem
    obtain ⟨⟨z,x⟩,hn,eq⟩ := List.mem_map.mp ((listIff _ _).mp hy)
    change z = y at eq
    subst z
    obtain ⟨d,hd,p,_,_,_,_,all⟩ := certificate ok ((negativeIff _ _ _).mp hn)
    obtain rfl := Option.some.inj (hd.symm.trans hit)
    exact ⟨p,all⟩
  refine ⟨fun _ h => (good _ h).1,fun a b e _ m => (good _ m).2 a b e,?_⟩
  intro y x den all
  obtain ⟨c,hit,_,_,_,works,miss,_⟩ := certificate ok den
  apply miss
  refine all c ?_ works
  exact List.mem_filterMap.mpr ⟨y,(listIff _ _).mpr
    (List.mem_map.mpr ⟨(y,x),(negativeIff _ _ _).mpr den,rfl⟩),hit⟩

/-- Inspect the actual composition of the partners, omitting the dummy
input overwritten by the hole. -/
def sizes (c : List (Step α)) := c.map fun e => (leaves (side e)).length

#guard (solve [{ first := 0, excluded := [1] },
    { first := 1, silent := [2,3] }] [0,1]).map (List.map sizes) == some [[1,2]]
#guard (solve [{ first := 0, excluded := [1] },
    { first := 1, silent := [2,3] }] [1]).isNone
#guard (solve [{ first := 0, excluded := [0] }] [1,2]).isNone
#guard (solve [{ first := 0 }] []).map List.length == some 0

#guard (solve ([] : List (Row Nat)) []).map List.length == some 0
#guard (solve [{ first := 0, further := [1], excluded := [2,3,2] }]
    [1,2]).map (List.map sizes) == some [[1],[1]]
#guard (solve [{ first := 0, silent := [0,1], excluded := [1] }] [0,0]).map
    (List.map sizes) == some [[1]]
#guard (solve [{ first := 3, excluded := [0] },
    { first := 0, silent := [1,2] }] [2]).map (List.map sizes) == some [[3]]
#guard match report [{ first := 0, further := [1], excluded := [1] }] with
  | .error (1,_) => true
  | _ => false

#print axioms scanIff
#print axioms failed
#print axioms matchesCone
#print axioms reportIff
#print axioms minimum
#print axioms errorPair
#print axioms impossible
#print axioms attainable
#print axioms certificate
#print axioms solves
#print axioms explains

end CheckCapacity
