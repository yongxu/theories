import Reopen

/-!
# Learning without a copy of the intervening history

Training uses controlled initial fields and one offered action a.
Each trial returns just whether a restored the old target reading.
The learner never sees the word, its counts or a desired action.
It knows the entry endpoints, the test action, and the marked inputs.
-/

namespace Trial

open Contact Remaining Influence Signal

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  (e a : Edge G)

/-- A unit contrast at either endpoint, and elsewhere a contrast
against the same reference. Even training obeys the visibility test. -/
def prepare (i : V) : Field V :=
  if i = e.src ∨ i = e.dst then unit i else bump i 1 (unit e.src)

theorem changed {n : Nat} (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst) (i : V) :
    observed n e (prepare e i) := by
  have two : ¬ (n:Int) ∣ 2 := fun h => room (Int.dvd_trans h (by decide))
  rw [visibleIff,prepare]
  split
  · rename_i h
    rcases h with rfl|rfl
    · rw [unit,if_pos rfl,unit,if_neg (Ne.symm ne)]
      exact two
    · rw [unit,if_neg ne,unit,if_pos rfl,show (2:Int)*(0-1) = -2 by decide,Int.dvd_neg]
      exact two
  · rename_i h
    rw [away _ _ _ (show e.src ≠ i from fun p => h (.inl p.symm)),
      away _ _ _ (show e.dst ≠ i from fun p => h (.inr p.symm)),unit,if_pos rfl,
      unit,if_neg (Ne.symm ne)]
    exact two

/-- No target signal is supplied. Compare the actual two endpoints
of a trial with the candidate action appended. -/
def success (w : Word G) (i : V) : Bool :=
  let x := prepare e i
  decide (hit (run (e :: w) x) a e.dst % 4 = x e.dst % 4)

def inferred (i : V) (result : Bool) : Int :=
  (2 * (prepare e i a.src + if result then 0 else 1)) % 4

theorem feedback (w : Word G) (i : V) (dst : a.dst = e.dst) :
    inferred e a i (success e a w i) = query (e :: w) e.dst 1 (prepare e i) % 4 := by
  let x := prepare e i
  let u := e :: w
  have p := parity u x e.dst
  have s := parity u x a.src
  have rev : run u x e.dst % 4 = back u x e.dst % 4 := by
    have h := ContactOrder.forgetOrderFour (List.reverse_perm u) x e.dst
    rwa [back,List.reverse_reverse] at h
  change (2 * (x a.src + if decide (hit (run u x) a e.dst % 4 = x e.dst % 4)
    then 0 else 1)) % 4 = query u e.dst 1 x % 4
  rw [query,Int.one_mul,hit,if_pos dst.symm]
  simp only [decide_eq_true_eq]
  split <;> omega

/-- Multiple trials may have different actual orders. -/
def book (sites : List V) (episode : V → Word G) : List (V × Bool) :=
  (e.src :: sites).map fun i => (i,success e a (episode i) i)

def estimate (log : List (V × Bool)) (i : V) :=
  match Seed.search (fun r => r.1 = i) log with
  | some r => inferred e a i r.2
  | none => 0

theorem sampled (sites : List V) (episode : V → Word G) (i : V)
    (mem : i ∈ e.src :: sites) :
    estimate e a (book e a sites episode) i = inferred e a i (success e a (episode i) i) := by
  unfold estimate
  cases h : Seed.search (fun r : V × Bool => r.1 = i) (book e a sites episode) with
  | none =>
    exact False.elim (Seed.missed h (i,success e a (episode i) i)
      (Seed.memMap.mpr ⟨i,mem,rfl⟩) rfl)
  | some r =>
    obtain ⟨hr,eq⟩ := Seed.found h
    obtain ⟨j,hj,atJ⟩ := Seed.memMap.mp hr
    subst r
    change j = i at eq
    subst j
    rfl

/-- Subtracting the reference isolates a previously unknown response.
Only the trial log and the experimental protocol are inputs. -/
def learned (log : List (V × Bool)) (i : V) : Int :=
  (estimate e a log i -
    if i = e.src ∨ i = e.dst then 0 else estimate e a log e.src) % 4

theorem coefficient (w : Word G) (sites : List V) (episode : V → Word G)
    (dst : a.dst = e.dst) (again : ∀ i ∈ e.src :: sites, (episode i).Perm w)
    (i : V) (mem : i ∈ sites) :
    learned e a (book e a sites episode) i = coeff (e :: w) e.dst i 1 % 4 := by
  have obs (j : V) (hj : j ∈ e.src :: sites) :
      estimate e a (book e a sites episode) j = query (e :: w) e.dst 1 (prepare e j) % 4 := by
    have eq := ContactOrder.forgetOrderFour ((again j hj).cons e) (prepare e j) e.dst
    rw [sampled _ _ _ _ _ hj,feedback _ _ _ _ dst,query,query,
      Int.add_emod (back _ _ _),eq,← Int.add_emod]
  rw [learned,obs i (.tail _ mem),obs e.src (.head _)]
  by_cases h : i = e.src ∨ i = e.dst
  · rw [if_pos h,Int.sub_zero,Int.emod_emod,prepare,if_pos h]
    rfl
  · rw [if_neg h,← Int.sub_emod,prepare,if_neg h,prepare,
      if_pos (show e.src = e.src ∨ e.src = e.dst from .inl rfl)]
    have diff := difference (e :: w) e.dst i 1 (bump i 1 (unit e.src))
      (unit e.src) (fun _ p => away i 1 _ p)
    rw [bumpAt,show unit e.src i + 1 - unit e.src i = 1 by omega,Int.mul_one] at diff
    rw [diff]

/-- Read each trained coordinate at most once, even if the input
list repeats. Unlisted sites are not consulted. -/
def evaluate (k : V → Int) : List V → Field V → Int
  | [],_ => 0
  | i :: l,z => k i * z i + evaluate k l (fun j => if j = i then 0 else z j)

theorem computed (w : Word G) (t : V) (k : V → Int) (sites : List V) (z : Field V)
    (values : ∀ i ∈ sites, k i = coeff w t i 1 % 4)
    (support : ∀ i, i ∉ sites → z i = 0) :
    evaluate k sites z % 4 = query w t 1 z % 4 := by
  induction sites generalizing z with
  | nil =>
    have zero : z = fun _ => 0 := funext fun i => support i (by intro h; cases h)
    have fixed (u : Word G) : run u (fun _ => 0) = fun _ => 0 := by
      induction u with
      | nil => rfl
      | cons b u ih =>
        have h : hit (fun _ => (0:Int)) b = fun _ => 0 := by
          funext i
          simp only [hit,Int.mul_zero,Int.sub_zero,ite_self]
        change run u (hit (fun _ => 0) b) = _
        rw [h,ih]
    rw [zero,query,back,fixed]
    rfl
  | cons i sites ih =>
    let y (j : V) := if j = i then (0:Int) else z j
    have small (j : V) (miss : j ∉ sites) : y j = 0 := by
      by_cases eq : j = i
      · exact if_pos eq
      · exact (if_neg eq).trans (support j (fun h => (List.mem_cons.mp h).elim eq miss))
    have tail := ih y (fun j h => values j (.tail _ h)) small
    have d := difference w t i 1 z y (fun _ ne => (if_neg ne).symm)
    rw [show y i = 0 from if_pos rfl,Int.sub_zero] at d
    have eq : query w t 1 z = coeff w t i 1 * z i + query w t 1 y := by omega
    change (k i * z i + evaluate k sites y) % 4 = _
    rw [eq,Int.add_emod (k i * z i),tail,Int.mul_emod (k i),values i (.head _),
      Int.emod_emod,← Int.mul_emod,← Int.add_emod]

/-- Each reported coordinate has an input for trial. The laboratory
can supply additional ones and need not know which are relevant. -/
def Covered (m : Nat) (pool : Word G) (mask : V → Int) (sites : List V) :=
  ∀ i, i ∉ sites → available m pool mask i = 1

theorem listed (m : Nat) (pool : Word G) (mask : V → Int) (sites : List V)
    (screen : ∀ i, i ∉ sites → mask i = 1) :
    Covered m pool mask (pool.map Edge.src ++ sites) := by
  intro i out
  rw [available,if_neg (fun h => out (Seed.memApp.mpr (.inl h)))]
  exact screen i (fun h => out (Seed.memApp.mpr (.inr h)))

variable (m n : Nat)

/-- The executable rule. No word, count, graph traversal or old
reading appears as an argument. -/
def choose (sites : List V) (log : List (V × Bool)) (d : Data G) :=
  Correction.select m n e.dst (evaluate (learned e a log) sites (assemble d) % 4) d.1

def Works (pool : Word G) (mask : V → Int) (allow : Word G → Prop)
    (sites : List V) (log : List (V × Bool)) :=
  ∀ v, allow v → ∀ s : JumpReading.Event n e,
    Abstain.Right m n e v pool s (choose e a m n sites log
      (readout m pool mask (Correction.current n e s v)))

theorem learns (g : JumpReading.modulus m n = 4)
    (w pool : Word G) (mask : V → Int) (allow : Word G → Prop)
    (orders : ∀ v, allow v → v.Perm w)
    (sites : List V) (covers : Covered m pool mask sites)
    (episode : V → Word G) (actual : ∀ i ∈ e.src :: sites, allow (episode i))
    (dst : a.dst = e.dst) (enough : Enough m n e w pool mask) :
    Works e a m n pool mask allow sites (book e a sites episode) := by
  intro v mem s
  let log := book e a sites episode
  let z := Correction.current n e s v
  let data := readout m pool mask z
  have calibrated := coefficient e a w sites episode dst (fun i h => orders _ (actual i h))
  have small (i : V) (h : i ∉ sites) : assemble data i = 0 := by
    rw [show data = readout m pool mask z from rfl,assembled,snapshot,covers i h,Int.emod_one]
  have eq : choose e a m n sites log data = Abstain.choose m n e w data := by
    rw [choose,Abstain.choose,ask,g,computed (e :: w) e.dst _ sites _ calibrated small]
  change Abstain.Right m n e v pool s (choose e a m n sites log data)
  rw [eq]
  apply Abstain.selectRight m n e w pool mask v s enough
  intro y
  have h := ContactOrder.forgetOrderFour ((orders v mem).symm.cons e) y e.dst
  rw [ask,ask,query,query,g,Int.add_emod (back _ _ _),h,← Int.add_emod]

/-- With one offered test action, the learned rule succeeds whenever
*any* single rule could. Necessity still allows arbitrary competitors. -/
theorem learnsIff (g : JumpReading.modulus m n = 4)
    (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (w pool : Word G) (mask : V → Int) (allow : Word G → Prop)
    (present : allow w) (orders : ∀ v, allow v → v.Perm w)
    (sites : List V) (covers : Covered m pool mask sites)
    (episode : V → Word G) (actual : ∀ i ∈ e.src :: sites, allow (episode i))
    (ha : a ∈ pool) (dst : a.dst = e.dst) :
    Works e a m n pool mask allow sites (book e a sites episode) ↔
      Abstain.Exact m n e pool mask allow := by
  constructor
  · exact fun ok => ⟨_,ok⟩
  · intro ok
    exact learns e a m n g w pool mask allow orders sites covers episode actual dst
      (Abstain.necessary m n e g room ne ⟨a,ha,dst⟩ present ok)

#print axioms changed
#print axioms feedback
#print axioms sampled
#print axioms coefficient
#print axioms computed
#print axioms listed
#print axioms learns
#print axioms learnsIff

end Trial
