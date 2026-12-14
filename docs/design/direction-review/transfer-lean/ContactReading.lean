import Contact
import SeedBridge
import LearnedReading

/-!
A link to the actual contact law. No finite set of sites or bound on the
integer field is required. Supply a finite list of permitted contacts,
one starting field and two local measurements. The behaviour bound follows
from the law. Only fields reached by contact words participate in chains.
-/

namespace ContactReading

open Contact Seed Dao.Core.Unfolding Dao.Core.CommonReading
open Dao.Core.Handoff (Range)
open Dao.Core.Arithmetic (upto uptoLength memUpto lengthMap)

variable {V : Type} [DecidableEq V] {G : V → V → Prop}

structure Dial (V : Type) where
  site : V
  modulus : Nat
  pos : 0 < modulus

abbrev History (G : V → V → Prop) := List (Edge G)

def read (x : V → Int) (q : Dial V) (w : History G) :=
  w.foldl hit x q.site % (q.modulus : Int)

/-- A test on the field and the graph, with no learned names in it. -/
def silent (x : V → Int) (q : Dial V) (w z : History G) :=
  ∀ i n, Path G i q.site n →
    (q.modulus : Int) ∣ (2 : Int)^n * (w.foldl hit x i - z.foldl hit x i)

variable (x : V → Int) (abc : Alphabet (Edge G)) (q r : Dial V)

/-- This includes the raw readings and arbitrary memory that cannot
change when its own reading stays fixed. There is no common clock. -/
theorem passive {X Y Z : Type} {l : History G → X} {h : History G → Y} {p : History G → Z}
    (distinct : q.site ≠ r.site)
    (left : ∀ w e, read x q w = read x q (w ++ [e]) → l w = l (w ++ [e]))
    (right : ∀ w e, read x r w = read x r (w ++ [e]) → h w = h (w ++ [e]))
    (both : Independent l h p) (w : History G) : p [] = p w := by
  let P : Process (History G) (Edge G) := ⟨fun u e v => v = u ++ [e]⟩
  have path : Reach P [] w := snocInduct (Reach P []) (Reach.refl _ _)
    (fun u e ih => Reach.trans ih (Reach.ofStep (a := e) rfl)) w
  apply oneAtATime l h P _ both path
  intro u e v step
  change v = u ++ [e] at step
  subst v
  have unaffected (d : Dial V) (out : d.site ≠ e.dst) : read x d u = read x d (u ++ [e]) := by
    unfold read
    rw [fold]
    exact congrArg (fun z => z % (d.modulus : Int)) (if_neg out).symm
  by_cases a : q.site = e.dst
  · exact .inr (right u e (unaffected r (fun b => distinct (a.trans b.symm))))
  · exact .inl (left u e (unaffected q a))

theorem silentIff (w z : History G) :
    Same (read x q) w z ↔ silent x q w z := by
  apply (recordIff (hit (G:=G)) (fun f => f q.site % (q.modulus : Int)) x w z).trans
  apply (forever (m := q.modulus) (t := q.site) (G := G)
    (x := w.foldl hit x) (y := z.foldl hit x)).trans
  exact ⟨fun h i n p => (EffectLevels.doubling _ _ _ _).mp (h i n p),
         fun h i n p => (EffectLevels.doubling _ _ _ _).mpr (h i n p)⟩

private def vectors (m : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => (upto m).flatMap (fun d : Nat => (vectors m n).map (fun u => (d : Int) :: u))

private theorem size (m n : Nat) : (vectors m n).length = m ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have aux (l : List Nat) : (l.flatMap
        (fun d : Nat => (vectors m n).map (fun u => (d : Int) :: u))).length = l.length * m^n := by
      induction l with
      | nil => exact (Nat.zero_mul _).symm
      | cons a l step =>
        rw [List.flatMap_cons,len,lengthMap,step,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [vectors,aux,uptoLength,Nat.pow_succ,Nat.mul_comm]

private def residue (m : Nat) (sites : List V) (f : V → Int) :=
  sites.map (fun i => f i % (m : Int))

omit [DecidableEq V] in
private theorem inside (m : Nat) (pos : 0 < m) (sites : List V) (f : V → Int) :
    residue m sites f ∈ vectors m sites.length := by
  induction sites with
  | nil => exact .head _
  | cons i sites ih =>
    let d := f i % (m : Int)
    have lo : 0 ≤ d := Int.emod_nonneg _ (by omega)
    have hi : d < (m : Int) := Int.emod_lt_of_pos _ (by omega)
    have eq : (d.toNat : Int) = d := by omega
    exact memFlat.mpr ⟨d.toNat, memUpto (by omega), memMap.mpr
      ⟨_, ih, congrArg (· :: residue m sites f) eq⟩⟩

omit [DecidableEq V] in
private theorem agreeAt (m : Nat) (sites : List V) (f g : V → Int) (i : V)
    (h : residue m sites f = residue m sites g) (mem : i ∈ sites) :
    f i % (m : Int) = g i % (m : Int) := by
  induction sites with
  | nil => cases mem
  | cons j sites ih =>
    obtain ⟨a,b⟩ := List.cons.inj h
    rcases memCons.mp mem with rfl | rest
    · exact a
    · exact ih b rest

/-- A site never written by an allowed contact cannot change. -/
private theorem untouched (i : V) (out : i ∉ abc.letters.map Edge.dst)
    (w : History G) : w.foldl hit x i = x i := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    have ne : i ≠ e.dst := fun h => out (memMap.mpr ⟨e,abc.covers e,h.symm⟩)
    exact (ih (hit x e)).trans (if_neg ne)

def destinations := (abc.letters.map Edge.dst).eraseDups

/-- A conservative bound independent of the initial integers. Only
distinct sites written by the supplied contacts need be counted. -/
theorem capacity :
    Cap (read (G:=G) x q) (q.modulus ^ (destinations abc).length) := by
  let sites := destinations abc
  have count : (vectors q.modulus sites.length).length = q.modulus ^ sites.length :=
    size _ _
  rw [← count]
  apply capBy _ (fun w => residue q.modulus sites (w.foldl hit x)) _
    (fun w => inside _ q.pos _ _)
  intro w z h
  apply (silentIff x q w z).mpr
  intro i n _
  have eq : w.foldl hit x i % (q.modulus : Int) = z.foldl hit x i % (q.modulus : Int) := by
    by_cases mem : i ∈ sites
    · exact agreeAt _ sites _ _ i h mem
    · have out : i ∉ abc.letters.map Edge.dst := fun h => mem (List.mem_eraseDups.mpr h)
      rw [untouched x abc i out w, untouched x abc i out z]
  exact Int.dvd_mul_of_dvd_right
    (Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq))


/-- Convert the two capacity bounds to the k+1 convention. -/
def depth := max (q.modulus ^ (destinations abc).length)
  (r.modulus ^ (destinations abc).length) - 1

private theorem leftBound :
    Cap (read (G:=G) x q) (depth abc q r + 1) := by
  apply (capacity x abc q).larger
  unfold depth
  omega

private theorem rightBound :
    Cap (read (G:=G) x r) (depth abc q r + 1) := by
  apply (capacity x abc r).larger
  unfold depth
  omega

variable [DecidableEq (Edge G)]

def notebook (k : Nat) (s : Dial V) := record abc k (read x s)

def publicName :=
  let k := depth abc q r
  LearnedReading.publicName abc k (notebook x abc k q) (notebook x abc k r)

/-- Every node in a chain is a possible word from x. No splicing in an
unreachable combination of two field coordinates. -/
def across (w z : History G) : Prop :=
  Reach (S := History G) (A := Unit)
    ⟨fun u _ v => silent x q u v ∨ silent x r u v⟩ w z

theorem publicIff (w z : History G) :
    publicName x abc q r w = publicName x abc q r z ↔ across x q r w z := by
  let k := depth abc q r
  let l := (notebook x abc k q).name abc k
  let h := (notebook x abc k r).name abc k
  let links : Process (History G) Unit := ⟨fun u _ v => silent x q u v ∨ silent x r u v⟩
  have eqL (a b : History G) : l a = l b ↔ silent x q a b :=
    (names abc (leftBound x abc q r) (recorded abc k (read x q))).trans (silentIff x q a b)
  have eqR (a b : History G) : h a = h b ↔ silent x r a b :=
    (names abc (rightBound x abc q r) (recorded abc k (read x r))).trans (silentIff x r a b)
  apply (LearnedReading.exactName abc (leftBound x abc q r) (rightBound x abc q r)
    (recorded abc k (read x q)) (recorded abc k (read x r)) w z).trans
  have eq (a b : History G) :
      (ambiguity l h).step a () b ↔ links.step a () b :=
    or_congr (eqL a b) (eqR a b)
  exact ⟨Reach.map (P := ambiguity l h) (Q := links) (f := id) (fun a _ b => (eq a b).mp),
    Reach.map (P := links) (Q := ambiguity l h) (f := id) (fun a _ b => (eq a b).mpr)⟩

open Dao.Core.Handoff

/-- For a specified process and any target reading, check only pairs
possible after the same enabled request at a reachable handoff. The
decoders must still agree on all histories in the training domain. -/
theorem atHandoffsIff {D O : Type} (P : Process (History G) D)
    (start : Range (History G)) (target : History G → O) :
    (let k := depth abc q r
     Feasible ((notebook x abc k q).name abc k) ((notebook x abc k r).name abc k)
       P start target) ↔
    ∀ I, Reach (histories (sensor P target)) start I →
      ∀ d, (∀ s, I.mem s → Enabled P s d) →
        ∀ w z, Possible P I d w → Possible P I d z → across x q r w z → target w = target z := by
  let k := depth abc q r
  let p := publicName x abc q r
  apply (LearnedReading.handoff abc P start target (leftBound x abc q r) (rightBound x abc q r)
    (recorded abc k (read x q)) (recorded abc k (read x r))).trans
  apply (handoffIff (sensor P target) (sensor P p) start).trans
  constructor
  · intro ok I h d onD w z hw hz chain
    exact (sensorIff P target p I).mp (ok I h) d onD w z hw hz
      ((publicIff x abc q r w z).mpr chain)
  · intro ok I h
    exact (sensorIff P target p I).mpr fun d onD w z hw hz eq =>
      ok I h d onD w z hw hz ((publicIff x abc q r w z).mp eq)

/-- The check uses only the two finite books. -/
def objection :=
  let k := depth abc q r
  LearnedReading.objection abc k (notebook x abc k q) (notebook x abc k r)

/-- The local calculation and the path condition have exactly the same
answer on all histories, including those longer than the training trials. -/
theorem pathsIff :
    objection x abc q r = none ↔
      ∀ w z : History G, silent x r w z → silent x q w z := by
  let k := depth abc q r
  have cf := leftBound x abc q r
  have cg := rightBound x abc q r
  have bf := recorded abc k (read x q)
  have bg := recorded abc k (read x r)
  constructor
  · intro pass w z eq
    obtain ⟨_,d,ok⟩ := LearnedReading.decoder abc cf cg bf bg pass
    have same := (silentIff x r w z).mpr eq
    apply (silentIff x q w z).mp
    intro u
    exact (ok _).symm.trans ((congrArg d ((names abc cg bg).mpr (same.after u))).trans (ok _))
  · intro path
    unfold objection
    cases e : LearnedReading.objection abc k (notebook x abc k q) (notebook x abc k r) with
    | none => rfl
    | some w =>
      have bad := LearnedReading.objectionWitness abc cg bf bg e
      exact False.elim (bad.2.2.2.1 ((silentIff x q w _).mpr
        (path _ _ ((silentIff x r w _).mp bad.2.2.1))).now)

/-- Any independent transfer of the first reading through gaps up to 2k
is possible exactly under the above physical path condition. -/
theorem transferIff :
    LearnedReading.target abc (depth abc q r) (read x q) (read x r) ↔
      ∀ w z : History G, silent x r w z → silent x q w z := by
  let k := depth abc q r
  exact (LearnedReading.decisionIff abc (leftBound x abc q r) (rightBound x abc q r)
    (recorded abc k (read x q)) (recorded abc k (read x r))).symm.trans (pathsIff x abc q r)

/-! ## When can learning give a nonconstant independent reading? -/

/-- The two tests along any two path lengths are ordered by divisibility
after clearing their respective powers of two. -/
def Nested (q r : Dial V) :=
  ∀ n m : Nat, (2:Int)^m * q.modulus ∣ (2:Int)^n * r.modulus ∨
               (2:Int)^n * r.modulus ∣ (2:Int)^m * q.modulus

omit [DecidableEq V] in
theorem nestedPowers {a b : Nat} (l : q.modulus = 2^a) (h : r.modulus = 2^b) :
    Nested q r := by
  intro n m
  have sub {i j : Nat} (le : i ≤ j) : (2:Int)^i ∣ 2^j := by
    exact ⟨2^(j-i), (congrArg (fun d => (2:Int)^d) (Nat.add_sub_of_le le).symm).trans
      (Int.pow_add _ i (j-i))⟩
  rw [l,h,Int.natCast_pow,Int.natCast_pow]
  change (2:Int)^m * 2^a ∣ 2^n * 2^b ∨ (2:Int)^n * 2^b ∣ 2^m * 2^a
  rw [← Int.pow_add,← Int.pow_add]
  exact (Nat.le_total (m+a) (n+b)).imp sub sub

private theorem weaker {p q : Int} {n m : Nat}
    (le : (2:Int)^m * p ∣ 2^n * q) {d : Int} (h : q ∣ 2^m * d) : p ∣ 2^n * d := by
  have mul := Int.dvd_trans le (Int.mul_dvd_mul_left ((2:Int)^n) h)
  rw [← Int.mul_assoc, Int.mul_comm ((2:Int)^n), Int.mul_assoc] at mul
  exact Int.dvd_of_mul_dvd_mul_left (Int.pow_ne_zero (by decide)) mul

omit [DecidableEq (Edge G)] in
private theorem through {w z : History G} (chain : across x q r w z)
    (i : V) (n : Nat) (M : Int)
    (step : ∀ u v : History G, silent x q u v ∨ silent x r u v →
      M ∣ (2:Int)^n * (u.foldl hit x i - v.foldl hit x i)) :
    M ∣ (2:Int)^n * (w.foldl hit x i - z.foldl hit x i) := by
  let links : Process (History G) Unit := ⟨fun u _ v => silent x q u v ∨ silent x r u v⟩
  let a (u : History G) := u.foldl hit x i
  have inv : Invariant links (fun v => M ∣ (2:Int)^n * (a w - a v)) := by
    intro u _ v e prev
    rw [show a w - a v = (a w - a u) + (a u - a v) by omega, Int.mul_add]
    exact Int.dvd_add prev (step u v e)
  apply inv.reach chain
  rw [Int.sub_self, Int.mul_zero]
  exact Int.dvd_zero _

omit [DecidableEq (Edge G)] in
/-- A contact changes just one site. At that site any pair of path
tests has a weaker one. Each link preserves at least that test. -/
theorem singleContact (nest : Nested q r) (e : Edge G)
    (left : ¬ silent x q [] [e]) (right : ¬ silent x r [] [e]) : ¬ across x q r [] [e] := by
  intro chain
  have out {i : V} (hi : i ≠ e.dst) (n : Nat) (M : Int) :
      M ∣ (2:Int)^n * (x i - hit x e i) := by
    rw [hit,if_neg hi,Int.sub_self,Int.mul_zero]
    exact Int.dvd_zero _
  apply left
  intro i n lp
  by_cases hi : i = e.dst
  · subst i
    by_cases l : (q.modulus : Int) ∣ (2:Int)^n * (x e.dst - hit x e e.dst)
    · exact l
    · apply False.elim
      apply right
      intro j m rp
      by_cases hj : j = e.dst
      · subst j
        rcases nest n m with h | h
        · exact False.elim (l (through x q r chain e.dst n q.modulus fun _ _ z =>
            z.elim (fun a => a _ _ lp) (fun b => weaker h (b _ _ rp))))
        · exact through x q r chain e.dst m r.modulus fun _ _ z =>
            z.elim (fun a => weaker h (a _ _ lp)) (fun b => b _ _ rp)
      · exact out hj m _
  · exact out hi n _

/-- Compare doing just e with doing nothing. The two probes may differ.
Every experiment on the right has total length at most k. -/
theorem emergenceIff (nest : Nested q r) :
    (∃ w z : History G, publicName x abc q r w ≠ publicName x abc q r z) ↔
    ∃ e : Edge G, LearnedReading.Detects (read x q) (depth abc q r) [] e ∧
                  LearnedReading.Detects (read x r) (depth abc q r) [] e := by
  let k := depth abc q r
  constructor
  · rintro ⟨w,z,ne⟩
    have bf := recorded abc k (read x q)
    have bg := recorded abc k (read x r)
    have cf := leftBound x abc q r
    have cg := rightBound x abc q r
    exact LearnedReading.commonNeeds abc cf cg bf bg
      (LearnedReading.privateUse abc cf cg bf bg) ne
  · rintro ⟨e,⟨u,_,a⟩,⟨v,_,b⟩⟩
    exact ⟨[],[e],fun eq => singleContact x q r nest e
      (fun h => a ((silentIff x q [] [e]).mpr h u))
      (fun h => b ((silentIff x r [] [e]).mpr h v))
      ((publicIff x abc q r [] [e]).mp eq)⟩

/-! ## Eliminate the learned names and the experiments from the criterion -/

omit [DecidableEq (Edge G)] in
/-- Trace an observed difference backwards through the actual suffix.
At a changed destination the difference came from the old destination,
the source, or both. This finds a path constructively. -/
private theorem traceBack (m : Int) (t : V) (u : History G) {x y : V → Int}
    (ne : u.foldl hit x t % m ≠ u.foldl hit y t % m) :
    ∃ i n, Path G i t n ∧ n ≤ u.length ∧ ¬ m ∣ (2:Int)^n * (x i - y i) := by
  induction u generalizing x y with
  | nil =>
    refine ⟨t,0,.here _,Nat.le_refl _,?_⟩
    rw [Int.pow_zero,Int.one_mul,Int.dvd_iff_emod_eq_zero,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact ne
  | cons e u ih =>
    obtain ⟨i,n,p,le,diff⟩ := ih (x := hit x e) (y := hit y e) ne
    by_cases old : m ∣ (2:Int)^n * (x i - y i)
    · by_cases eq : i = e.dst
      · subst i
        refine ⟨e.src,n+1,.cons e.permitted p,Nat.succ_le_succ le,?_⟩
        intro upstream
        apply diff
        have delta : hit x e e.dst - hit y e e.dst =
            2 * (x e.src - y e.src) - (x e.dst - y e.dst) := by
          simp only [hit,if_true]
          omega
        rw [delta,Int.mul_sub,← Int.mul_assoc,← Int.pow_succ]
        exact Int.dvd_sub upstream old
      · exact False.elim (diff (by simpa only [hit,if_neg eq] using old))
    · exact ⟨i,n,p,Nat.le.step le,old⟩

/-- A criterion on the initial field, the permitted graph and one dial. -/
def visible (x : V → Int) (q : Dial V) (e : Edge G) :=
  ∃ n, Path G e.dst q.site n ∧
    ¬ (q.modulus : Int) ∣ (2:Int)^(n+1) * (x e.dst - x e.src)

include abc in
private theorem testIff {k : Nat} (cap : Cap (read (G:=G) x q) (k+1)) (e : Edge G) :
    LearnedReading.Detects (read x q) k [] e ↔ visible x q e := by
  have delta (n : Nat) : (2:Int)^n * (x e.dst - hit x e e.dst) =
      2^(n+1) * (x e.dst - x e.src) := by
    rw [Int.pow_succ,Int.mul_assoc]
    exact congrArg ((2:Int)^n * ·) (by simp only [hit,if_true]; omega)
  constructor
  · rintro ⟨u,_,ne⟩
    obtain ⟨i,n,p,_,diff⟩ := traceBack q.modulus q.site u (x := x) (y := hit x e) ne
    by_cases eq : i = e.dst
    · subst i
      rw [delta] at diff
      exact ⟨n,p,diff⟩
    · exact False.elim (diff (by rw [hit,if_neg eq,Int.sub_self,Int.mul_zero]; exact Int.dvd_zero _))
  · rintro ⟨n,p,diff⟩
    have ok := recorded abc k (read x q)
    apply (LearnedReading.detectsIff abc cap ok [] e).mpr
    intro eq
    have impossible := (silentIff x q [] [e]).mp ((names abc cap ok).mp eq) _ _ p
    exact diff ((delta n) ▸ (show (q.modulus : Int) ∣
      (2:Int)^n * (x e.dst - hit x e e.dst) from impossible))

/-- For nested tests the *same* possible initial contact must be able
to affect both dials. No private partition, meaning or designated goal
appears on the right. The two paths may have different lengths. -/
theorem pathsFromStartIff (nest : Nested q r) :
    (∃ w z : History G, publicName x abc q r w ≠ publicName x abc q r z) ↔
    ∃ e : Edge G, visible x q e ∧ visible x r e := by
  apply (emergenceIff x abc q r nest).trans
  exact exists_congr fun e => and_congr
    (testIff x abc q (leftBound x abc q r) e) (testIff x abc r (rightBound x abc q r) e)

#print axioms passive
#print axioms silentIff
#print axioms capacity
#print axioms publicIff
#print axioms atHandoffsIff
#print axioms pathsIff
#print axioms transferIff
#print axioms nestedPowers
#print axioms singleContact
#print axioms emergenceIff
#print axioms pathsFromStartIff

end ContactReading
