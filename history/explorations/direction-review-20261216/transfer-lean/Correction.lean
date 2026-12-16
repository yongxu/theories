import JumpReading
import SeedWords

/-!
# Can a later contact correct the first change?

The chosen local aim is to restore one reading modulo the common
divisor. Allow intervening changes, a different graph, and any finite
list of available contacts, which need not contain the original one.
-/

namespace Correction

open Contact JumpReading

variable {V : Type} [DecidableEq V] {G H : V → V → Prop}
  (m n : Nat) (e : Edge G)

/-- Send just one residue to the next occasion. The raw pair and the
identity of the original source can be discarded. -/
def save (s : Event n e) :=
  let d := modulus m n
  (decoded m n e s - (lastPair (receives n e s)).2 % d) % d

def current (s : Event n e) (past : List (Edge H)) :=
  past.foldl hit (hit (s.past.foldl hit s.initial) e)

def required (s : Event n e) (past : List (Edge H)) :=
  (save m n e s + current n e s past e.dst % (n:Int) % modulus m n) % modulus m n

/-- Test the actual result of applying b, independently of the search. -/
def restores (s : Event n e) (past : List (Edge H)) (b : Edge H) :=
  b.dst = e.dst ∧
    hit (current n e s past) b e.dst % modulus m n =
      s.past.foldl hit s.initial e.dst % modulus m n

theorem saveEq (s : Event n e) :
    save m n e s = s.past.foldl hit s.initial e.dst % modulus m n := by
  have dv : modulus m n ∣ (n:Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (2*m) n)
  unfold save decoded
  rw [pairAt]
  dsimp only [fromPair]
  rw [← Int.sub_emod,Int.add_sub_cancel,Int.emod_emod_of_dvd _ dv]

theorem requiredEq (s : Event n e) (past : List (Edge H)) :
    required m n e s past =
      (s.past.foldl hit s.initial e.dst + current n e s past e.dst) % modulus m n := by
  have dv : modulus m n ∣ (n:Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (2*m) n)
  rw [required,saveEq,Int.emod_emod_of_dvd _ dv,← Int.add_emod]

theorem repairIff (s : Event n e) (past : List (Edge H)) (b : Edge H) :
    restores m n e s past b ↔ b.dst = e.dst ∧
      fromSource m n (current n e s past b.src % (m:Int)) = required m n e s past := by
  have dv : modulus m n ∣ 2 * (m:Int) := by
    have h := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left (2*m) n)
    rw [Int.natCast_mul] at h
    exact h
  let y := current n e s past
  have cond (same : b.dst = e.dst) :
      hit y b e.dst % modulus m n = s.past.foldl hit s.initial e.dst % modulus m n ↔
      fromSource m n (y b.src % (m:Int)) = required m n e s past := by
    rw [hit,if_pos same.symm,fromSource,requiredEq,← Int.mul_emod_mul_of_pos _ _ (show (0:Int)<2 by decide),
      Int.emod_emod_of_dvd _ dv,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have sub (a b c : Int) : a-b-c = a-(c+b) := by omega
    rw [sub]
  exact ⟨fun h => ⟨h.1,(cond h.1).mp h.2⟩,fun h => ⟨h.1,(cond h.1).mpr h.2⟩⟩

/-- The selector has no access to the field, history, prior receiver
value or intended result. Each candidate supplies its own residue. -/
def select (site : V) (need : Int) (reports : List (Edge H × Int)) :=
  (Seed.search (fun p => p.1.dst = site ∧ fromSource m n p.2 = need) reports).map Prod.fst

def reports (s : Event n e) (past pool : List (Edge H)) :=
  pool.map fun b => (b,current n e s past b.src % (m:Int))

def run (s : Event n e) (past pool : List (Edge H)) :=
  select m n e.dst (required m n e s past) (reports m n e s past pool)

/-- The first match is an actual correction. Failure rules out every
offered contact for this one-step aim. Reports must be current. -/
theorem result (s : Event n e) (past pool : List (Edge H)) :
    match run m n e s past pool with
    | some b => b ∈ pool ∧ restores m n e s past b
    | none => ∀ b ∈ pool, ¬ restores m n e s past b := by
  let offer (b : Edge H) := (b,current n e s past b.src % (m:Int))
  unfold run select reports
  cases h : Seed.search (fun p : Edge H × Int =>
      p.1.dst = e.dst ∧ fromSource m n p.2 = required m n e s past) (pool.map offer) with
  | none =>
    intro b mem good
    exact Seed.missed h (offer b) (Seed.memMap.mpr ⟨b,mem,rfl⟩) ((repairIff m n e s past b).mp good)
  | some p =>
    obtain ⟨mem,accept⟩ := Seed.found h
    obtain ⟨b,inPool,eq⟩ := Seed.memMap.mp mem
    subst p
    exact ⟨inPool,(repairIff m n e s past b).mpr accept⟩

/-- A record always includes the ordered, current candidate reports.
The remaining information can be as rich or as sparse as desired. -/
def record {Q : Type} (pool : List (Edge H))
    (extra : Event n e × List (Edge H) → Q) (h : Event n e × List (Edge H)) :=
  (reports m n e h.1 h.2 pool,extra h)

/-- On one occupied record, there is a single offered action that works
for every admitted history exactly when a correction exists at the
reference history and the updated requirement is unambiguous. -/
theorem commonIff {Q : Type} (pool : List (Edge H))
    (extra : Event n e × List (Edge H) → Q) (B : Event n e × List (Edge H) → Prop)
    (h : Event n e × List (Edge H)) (present : B h) :
    (∃ b, Dao.Core.Observation.Response.Common B (record m n e pool extra)
        (fun t b => b ∈ pool ∧ restores m n e t.1 t.2 b) (record m n e pool extra h) b) ↔
      (∃ b ∈ pool, restores m n e h.1 h.2 b) ∧
        ∀ t, B t → record m n e pool extra t = record m n e pool extra h →
          required m n e t.1 t.2 = required m n e h.1 h.2 := by
  have shared (t : Event n e × List (Edge H))
      (same : record m n e pool extra t = record m n e pool extra h) (b : Edge H) (mem : b ∈ pool) :
      fromSource m n (current n e t.1 t.2 b.src % (m:Int)) =
      fromSource m n (current n e h.1 h.2 b.src % (m:Int)) := by
    have eq : reports m n e t.1 t.2 pool = reports m n e h.1 h.2 pool := congrArg Prod.fst same
    exact congrArg (fromSource m n) (congrArg Prod.snd (List.map_inj_left.mp eq b mem))
  constructor
  · rintro ⟨b,ok⟩
    obtain ⟨mem,did⟩ := ok h present rfl
    refine ⟨⟨b,mem,did⟩,?_⟩
    intro t bt same
    have p := ((repairIff m n e _ _ b).mp (ok t bt same).2).2
    exact p.symm.trans ((shared t same b mem).trans ((repairIff m n e _ _ b).mp did).2)
  · rintro ⟨⟨b,mem,did⟩,agree⟩
    obtain ⟨dst,eq⟩ := (repairIff m n e _ _ b).mp did
    exact ⟨b,fun t bt same => ⟨mem,(repairIff m n e _ _ b).mpr
      ⟨dst,(shared t same b mem).trans (eq.trans (agree t bt same).symm)⟩⟩⟩

/-- When the current local reading is retained, agreement of the
required signals in commonIff is exactly agreement of what was saved. -/
theorem savedIff (s t : Event n e) (u v : List (Edge H))
    (same : current n e s u e.dst % (n:Int) = current n e t v e.dst % (n:Int)) :
    required m n e s u = required m n e t v ↔ save m n e s = save m n e t := by
  have shift (a b c k : Int) : (a+c) % k = (b+c) % k ↔ a % k = b % k := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show a+c-(b+c) = a-b by omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [required,required,same,shift,saveEq,saveEq,Int.emod_emod,Int.emod_emod]

private def quote (xs : List (Edge H × Int)) (b : Edge H) :=
  match Seed.search (fun p => p.1.src = b.src) xs with
  | some p => p.2
  | none => 0

private theorem quoteEq (s : Event n e) (past pool : List (Edge H))
    {b : Edge H} (mem : b ∈ pool) :
    quote (reports m n e s past pool) b = current n e s past b.src % (m:Int) := by
  unfold quote
  cases h : Seed.search (fun p => p.1.src = b.src) (reports m n e s past pool) with
  | none =>
    exact False.elim (Seed.missed h (b,current n e s past b.src % (m:Int))
      (Seed.memMap.mpr ⟨b,mem,rfl⟩) rfl)
  | some p =>
    obtain ⟨found,eq⟩ := Seed.found h
    obtain ⟨a,_,same⟩ := Seed.memMap.mp found
    subst p
    exact congrArg (fun i => current n e s past i % (m:Int)) eq

/-- A *single rule for all records*. It may return none on unused
records. Recovering the updated requirement needs an actual decoder,
not just pairwise agreement within each observed class. -/
theorem policyIff {Q : Type} (pool : List (Edge H))
    (extra : Event n e × List (Edge H) → Q) (B : Event n e × List (Edge H) → Prop) :
    Dao.Core.Observation.Response.Shared B (record m n e pool extra)
        (fun t answer => ∃ b ∈ pool, answer = some b ∧ restores m n e t.1 t.2 b) ↔
      (∀ t, B t → ∃ b ∈ pool, restores m n e t.1 t.2 b) ∧
      (∃ decode : List (Edge H × Int) × Q → Int, ∀ t, B t →
        decode (record m n e pool extra t) = required m n e t.1 t.2) := by
  constructor
  · rintro ⟨rule,ok⟩
    constructor
    · intro t bt
      obtain ⟨b,mem,_,fixed⟩ := ok t bt
      exact ⟨b,mem,fixed⟩
    · let value (data : List (Edge H × Int) × Q) :=
        match rule data with
        | none => 0
        | some b => fromSource m n (quote data.1 b)
      refine ⟨value,?_⟩
      intro t bt
      obtain ⟨b,mem,out,fixed⟩ := ok t bt
      unfold value
      rw [out]
      change fromSource m n (quote (reports m n e t.1 t.2 pool) b) = _
      rw [quoteEq m n e t.1 t.2 pool mem]
      exact ((repairIff m n e _ _ b).mp fixed).2
  · rintro ⟨possible,decode,exactRead⟩
    refine ⟨fun z => select m n e.dst (decode z) z.1,?_⟩
    intro t bt
    dsimp only
    rw [exactRead t bt]
    change ∃ b ∈ pool, run m n e t.1 t.2 pool = some b ∧ restores m n e t.1 t.2 b
    have verified := result m n e t.1 t.2 pool
    cases eq : run m n e t.1 t.2 pool with
    | none =>
      rw [eq] at verified
      obtain ⟨b,mem,ok⟩ := possible t bt
      exact False.elim (verified b mem ok)
    | some b =>
      rw [eq] at verified
      exact ⟨b,verified.1,rfl,verified.2⟩

/-- If the record includes the current reading, the first residue is
exactly the missing distinction for the common-action question on an
occupied fibre. A physical solution is a separate requirement. -/
theorem commonSavedIff {Q : Type} (pool : List (Edge H))
    (extra : Event n e × List (Edge H) → Q) (B : Event n e × List (Edge H) → Prop)
    (h : Event n e × List (Edge H)) (present : B h)
    (now : ∀ t, B t → record m n e pool extra t = record m n e pool extra h →
      current n e t.1 t.2 e.dst % (n:Int) = current n e h.1 h.2 e.dst % (n:Int)) :
    (∃ b, Dao.Core.Observation.Response.Common B (record m n e pool extra)
        (fun t b => b ∈ pool ∧ restores m n e t.1 t.2 b) (record m n e pool extra h) b) ↔
      (∃ b ∈ pool, restores m n e h.1 h.2 b) ∧
        ∀ t, B t → record m n e pool extra t = record m n e pool extra h →
          save m n e t.1 = save m n e h.1 := by
  apply (commonIff m n e pool extra B h present).trans
  exact and_congr Iff.rfl
    ⟨fun ok t bt eq => (savedIff m n e _ _ _ _ (now t bt eq)).mp (ok t bt eq),
     fun ok t bt eq => (savedIff m n e _ _ _ _ (now t bt eq)).mpr (ok t bt eq)⟩

/-- Recover the previous residue from the chosen action and the current
reading, or construct the required signal and use the verified selector. -/
theorem policySavedIff {Q : Type} (pool : List (Edge H))
    (extra : Event n e × List (Edge H) → Q) (B : Event n e × List (Edge H) → Prop)
    (now : List (Edge H × Int) × Q → Int)
    (known : ∀ t, B t → now (record m n e pool extra t) = current n e t.1 t.2 e.dst % (n:Int)) :
    Dao.Core.Observation.Response.Shared B (record m n e pool extra)
        (fun t answer => ∃ b ∈ pool, answer = some b ∧ restores m n e t.1 t.2 b) ↔
      (∀ t, B t → ∃ b ∈ pool, restores m n e t.1 t.2 b) ∧
      (∃ decode : List (Edge H × Int) × Q → Int, ∀ t, B t →
        decode (record m n e pool extra t) = save m n e t.1) := by
  apply (policyIff m n e pool extra B).trans
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨d,ok⟩
    refine ⟨fun z => (d z - now z % modulus m n) % modulus m n,?_⟩
    intro t bt
    dsimp only
    rw [ok t bt,known t bt,required]
    have cancel (a b k : Int) : ((a + b % k) % k - b % k) % k = a % k := by
      rw [Int.sub_emod,Int.emod_emod]
      exact (Int.sub_emod (a + b % k) (b % k) k).symm.trans (by rw [Int.add_sub_cancel])
    rw [cancel,saveEq,Int.emod_emod]
  · rintro ⟨d,ok⟩
    refine ⟨fun z => (d z + now z % modulus m n) % modulus m n,?_⟩
    intro t bt
    dsimp only
    rw [ok t bt,known t bt,required]

#print axioms saveEq
#print axioms requiredEq
#print axioms repairIff
#print axioms result
#print axioms commonIff
#print axioms savedIff
#print axioms policyIff
#print axioms commonSavedIff
#print axioms policySavedIff

end Correction
