import Correction
import Dao.Core.LocalDependence

/-!
# What remains of an earlier value in the field itself?

No accumulator and no past readings. First fix a word of contacts. Each
place reports its terminal value modulo its own integer. Modulus one
erases the site, modulus zero reports it exactly. The initial field
ranges freely. We will also treat the restricted domain of visible jumps.
-/

namespace Remaining

open Contact Dao.Core.LocalDependence
open JumpReading (Event modulus)
open Correction (current save)

variable {V : Type} [DecidableEq V] {G : V → V → Prop}

abbrev Field (V : Type) := V → Int
abbrev Word (G : V → V → Prop) := List (Edge G)

def run (w : Word G) (x : Field V) := w.foldl hit x
def back (w : Word G) (y : Field V) := run w.reverse y

theorem undo (w : Word G) (x : Field V) : back w (run w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    change run (e :: w).reverse (run w (hit x e)) = _
    rw [List.reverse_cons,run,List.foldl_append]
    exact (congrArg (fun z => hit z e) (ih (hit x e))).trans (twice e x)

theorem onto (w : Word G) (x : Field V) : run w (back w x) = x := by
  have h := undo w.reverse x
  rwa [back,List.reverse_reverse] at h

/-- Support is derived from the successive local writes. It need not
be minimal. It can cover infinitely many possible starting fields. -/
theorem localRun (w : Word G) : Local (run w) := by
  induction w with
  | nil => exact fun j => ⟨[j],fun _ _ h => h j (.head _)⟩
  | cons e w ih =>
    have small : Local (fun x => hit x e) := by
      intro i
      refine ⟨[i,e.src],?_⟩
      intro x y h
      dsimp only [hit]
      rw [h i (.head _), h e.src (.tail _ (.head _))]
    exact ih.comp small

def unit (i : V) : Field V := fun j => if j = i then 1 else 0

/-- The coefficient of a *terminal* coordinate in the prior reading. -/
def weight (w : Word G) (t i : V) := back w (unit i) t

private theorem delta (w : Word G) (x y z : Field V) (d : Int)
    (h : ∀ i, x i - y i = z i * d) :
    ∀ i, run w x i - run w y i = run w z i * d := by
  induction w generalizing x y z with
  | nil => exact h
  | cons e w ih =>
    refine ih (hit x e) (hit y e) (hit z e) ?_
    intro j
    unfold hit
    by_cases eq : j = e.dst
    · rw [if_pos eq,if_pos eq,if_pos eq,Int.sub_mul,Int.mul_assoc,← h,← h]
      omega
    · rw [if_neg eq,if_neg eq,if_neg eq,h]

theorem oneSite (w : Word G) (t i : V) (x y : Field V)
    (off : ∀ j, j ≠ i → x j = y j) :
    back w x t - back w y t = weight w t i * (x i - y i) := by
  refine delta w.reverse x y (unit i) (x i - y i) ?_ t
  intro j
  unfold unit
  by_cases eq : j = i
  · subst j
    rw [if_pos rfl,Int.one_mul]
  · rw [off j eq,if_neg eq,Int.zero_mul,Int.sub_self]

def snapshot (mask : V → Int) (z : Field V) := fun i => z i % mask i

def Reads (w : Word G) (t : V) (g : Int) (mask : V → Int) :=
  ∀ i, g ∣ weight w t i * mask i

/-- A decoder for the original value modulo g. It uses only the final
residues in the finite region touched in the reverse calculation. -/
def decode (w : Word G) (t : V) (g : Int) (z : Field V) := back w z t % g

/-- c = 0 asks for the old reading. c = 1 asks directly for the
signal needed to restore it, even if the current value is unavailable. -/
def query (w : Word G) (t : V) (c : Int) (z : Field V) := back w z t + c * z t

def coeff (w : Word G) (t i : V) (c : Int) := weight w t i + c * unit i t

theorem difference (w : Word G) (t i : V) (c : Int) (x y : Field V)
    (off : ∀ j, j ≠ i → x j = y j) :
    query w t c x - query w t c y = coeff w t i c * (x i - y i) := by
  have h : x t - y t = unit i t * (x i - y i) := by
    by_cases e : t = i
    · subst t
      rw [unit,if_pos rfl,Int.one_mul]
    · rw [off t e,Int.sub_self,unit,if_neg e,Int.zero_mul]
  unfold query coeff
  rw [Int.add_mul,← oneSite w t i x y off,Int.mul_assoc,← h,Int.mul_sub]
  omega

def Fits (w : Word G) (t : V) (c g : Int) (mask : V → Int) :=
  ∀ i, g ∣ coeff w t i c * mask i

theorem queryAgrees {w : Word G} {t : V} {c g : Int} {mask : V → Int}
    (enough : Fits w t c g mask) (x y : Field V)
    (same : ∀ i, snapshot mask x i = snapshot mask y i) :
    query w t c x % g = query w t c y % g := by
  let F (z : Field V) (_ : Unit) := query w t c z % g
  let target (_ : Unit) := query w t c x % g
  have loc : Local F := by
    obtain ⟨sites,use⟩ := localRun w.reverse t
    refine fun _ => ⟨t :: sites,?_⟩
    intro a b h
    have old : back w a t = back w b t := use a b (fun j m => h j (.tail _ m))
    dsimp only [F,query]
    rw [old,h t (.head _)]
  have ok : Sufficient (fun i a => a % mask i) F target := by
    apply (oneChangeIff _ loc).mpr
    intro i a b off eq good u
    have dv := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
    have hitOne : query w t c a % g = query w t c b % g := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
        ← Int.dvd_iff_emod_eq_zero,difference w t i c a b off]
      exact Int.dvd_trans (enough i) (Int.mul_dvd_mul_left _ dv)
    exact hitOne.symm.trans (good u)
  exact ((ok x y same).mp (fun _ => rfl) ()).symm

theorem agrees {w : Word G} {t : V} {g : Int} {mask : V → Int}
    (enough : Reads w t g mask) (x y : Field V)
    (same : ∀ i, snapshot mask x i = snapshot mask y i) :
    decode w t g x = decode w t g y := by
  have h : Fits w t 0 g mask := by
    intro i
    rw [coeff,Int.zero_mul,Int.add_zero]
    exact enough i
  simpa only [query,Int.zero_mul,Int.add_zero] using queryAgrees h x y same

theorem restore {w : Word G} {t : V} {g : Int} {mask : V → Int}
    (enough : Reads w t g mask) (x : Field V) :
    decode w t g (snapshot mask (run w x)) = x t % g := by
  refine (agrees enough _ (run w x) (fun i => Int.emod_emod _ _)).trans ?_
  rw [decode,undo]

/-- Changing the terminal site by its own modulus leaves all messages
fixed, and the original question changes by exactly the tested amount. -/
def bump (i : V) (d : Int) (z : Field V) := fun j => z j + unit i j * d

theorem bumpAt (i : V) (d : Int) (z : Field V) : bump i d z i = z i + d := by
  rw [bump,unit,if_pos rfl,Int.one_mul]

theorem away (i : V) (d : Int) (z : Field V) {j : V} (h : j ≠ i) :
    bump i d z j = z j := by
  rw [bump,unit,if_neg h,Int.zero_mul,Int.add_zero]

theorem shift (w : Word G) (t i : V) (d : Int) (z : Field V) :
    back w (bump i d z) t - back w z t = weight w t i * d := by
  rw [oneSite w t i _ _ (fun _ ne => away i d z ne),bumpAt,show z i + d - z i = d by omega]

theorem sameSnapshot (mask : V → Int) (i : V) (z : Field V) :
    snapshot mask (bump i (mask i) z) = snapshot mask z := by
  funext j
  by_cases eq : j = i
  · subst j
    rw [snapshot,snapshot,bumpAt,Int.add_emod,Int.emod_self,Int.add_zero,Int.emod_emod]
  · rw [snapshot,snapshot,away _ _ _ eq]

theorem readsIff (w : Word G) (t : V) (g : Int) (mask : V → Int) :
    (∃ f : Field V → Int, ∀ x, f (snapshot mask (run w x)) = x t % g) ↔ Reads w t g mask := by
  refine ⟨?_,fun ok => ⟨_,restore ok⟩⟩
  rintro ⟨f,exactRead⟩ i
  let z : Field V := fun _ => 0
  have eq := (exactRead (back w (bump i (mask i) z))).symm
  rw [onto,sameSnapshot] at eq
  have out := exactRead (back w z)
  rw [onto] at out
  rw [← shift w t i _ z,Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact eq.trans out

/-- Which terminal coordinates can still matter? The only candidates
are the site itself and sources of contacts that actually took place. -/
def candidates (w : Word G) (t : V) := t :: w.map Edge.src

theorem outside (w : Word G) (t i : V) (miss : i ∉ candidates w t) : weight w t i = 0 := by
  have aux (u : Word G) (h : ∀ e ∈ u, e.src ≠ i) (x : Field V)
      (hx : ∀ j, j ≠ i → x j = 0) : ∀ j, j ≠ i → run u x j = 0 := by
    induction u generalizing x with
    | nil => exact hx
    | cons e u ih =>
      apply ih (fun b m => h b (.tail _ m)) (hit x e)
      intro j ne
      simp only [hit,hx j ne,hx e.src (h _ (.head _)),Int.mul_zero,Int.sub_zero,ite_self]
  refine aux w.reverse ?_ (unit i) (fun _ ne => if_neg ne) t ?_
  · intro e mem eq
    exact miss (.tail _ (Seed.memMap.mpr ⟨e,List.mem_reverse.mp mem,eq⟩))
  · exact fun eq => miss (List.mem_cons.mpr (.inl eq.symm))

def missing (w : Word G) (t : V) (g : Int) (mask : V → Int) :=
  Seed.search (fun i => ¬ g ∣ weight w t i * mask i) (candidates w t)

theorem complete (w : Word G) (t : V) (g : Int) (mask : V → Int) :
    missing w t g mask = none ↔ Reads w t g mask := by
  constructor
  · intro good i
    by_cases h : i ∈ candidates w t
    · exact Decidable.of_not_not (Seed.missed good i h)
    rw [outside w t i h,Int.zero_mul]
    exact Int.dvd_zero _
  · intro ok
    cases eq : missing w t g mask with
    | none => rfl
    | some i => exact False.elim ((Seed.found eq).2 (ok i))

/-- For the entry contact the earlier work considers only histories
that changed the destination reading. This is not a full product. -/
def observed (n : Nat) (e : Edge G) (x : Field V) :=
  x e.dst % (n:Int) ≠ hit x e e.dst % (n:Int)

theorem visibleIff (n : Nat) (e : Edge G) (x : Field V) :
    observed n e x ↔ ¬ (n:Int) ∣ 2 * (x e.src - x e.dst) := by
  have subtract : hit x e e.dst - x e.dst = 2 * (x e.src - x e.dst) := by
    rw [hit,if_pos rfl]
    omega
  rw [← subtract,Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact ne_comm

theorem offsets {n : Nat} (room : ¬ (n:Int) ∣ 4) (k : Int) :
    ∃ v : Int, v % 2 = 1 ∧ (¬ (n:Int) ∣ 2*v) ∧ ¬ (n:Int) ∣ 2*(v+k) := by
  have two : ¬ (n:Int) ∣ 2 := fun h => room (Int.dvd_trans h (by decide))
  by_cases one : (n:Int) ∣ 2*(1+k)
  · refine ⟨-1,by decide,?_,?_⟩
    · rwa [show (2:Int)*(-1) = -2 by decide, Int.dvd_neg]
    · intro neg
      have h := Int.dvd_sub one neg
      rw [show 2*(1+k) - 2*(-1+k) = 4 by omega] at h
      exact room h
  · exact ⟨1,by decide,by rwa [Int.mul_one],one⟩

/-- Make a prescribed difference between two fields at the end, with
both initial fields meeting the same visible-change restriction.
All other initial values can be fixed in advance. -/
theorem realizablePair {n : Nat} (room : ¬ (n:Int) ∣ 4) (e : Edge G)
    (ne : e.src ≠ e.dst) (w : Word G) (i : V) (d : Int) (other : Field V) :
    ∃ x : Field V, let y := back (e :: w) (bump i d (run (e :: w) x))
                   observed n e x ∧ observed n e y ∧
                   x e.src % 2 = 1 ∧ x e.dst = 0 ∧
                   ∀ j, j ≠ e.src → j ≠ e.dst → x j = other j := by
  let X (v : Int) : Field V := fun j => if j = e.src then v else if j = e.dst then 0 else other j
  let Y (v : Int) := back (e :: w) (bump i d (run (e :: w) (X v)))
  let k := weight (e :: w) e.src i * d - weight (e :: w) e.dst i * d
  have a (v : Int) : X v e.src - X v e.dst = v := by
    simp only [X,if_true,if_neg (Ne.symm ne),Int.sub_zero]
  have b (v : Int) : Y v e.src - Y v e.dst = v + k := by
    have p (j : V) : Y v j - X v j = weight (e :: w) j i * d := by
      have h := shift (e :: w) j i d (run (e :: w) (X v))
      rw [undo] at h
      exact h
    have l := p e.src
    have r := p e.dst
    have start := a v
    unfold k
    omega
  obtain ⟨v,odd,hv,hy⟩ := offsets room k
  refine ⟨X v,(visibleIff _ _ _).mpr ?_,(visibleIff n e (Y v)).mpr ?_,?_,?_,?_⟩
  · rwa [a]
  · rwa [b]
  · simpa only [X,if_true] using odd
  · simp only [X,if_neg (Ne.symm ne),if_true]
  · intro j l r
    simp only [X,if_neg l,if_neg r]

def Retained (m n : Nat) (e : Edge G) (w : Word G) (mask : V → Int) :=
  ∃ f : Field V → Int, ∀ s : Event n e, f (snapshot mask (current n e s w)) = save m n e s

theorem recovered (m n : Nat) (e : Edge G) (w : Word G) (mask : V → Int)
    (ok : Reads (e :: w) e.dst (modulus m n) mask) (s : Event n e) :
    decode (e :: w) e.dst (modulus m n) (snapshot mask (current n e s w)) = save m n e s := by
  rw [Correction.saveEq]
  exact restore ok (s.past.foldl hit s.initial)

/-- Removing the local memory, with a visible entry contact. Necessity
must produce *two* realizable visible histories. At modulus four the
promise of visibility gives additional information. -/
theorem visibleReadsIff (m n : Nat) (room : ¬ (n:Int) ∣ 4) (e : Edge G)
    (ne : e.src ≠ e.dst) (w : Word G) (mask : V → Int) :
    Retained m n e w mask ↔ missing (e :: w) e.dst (modulus m n) mask = none := by
  rw [complete]
  refine ⟨?_,fun ok => ⟨_,recovered m n e w mask ok⟩⟩
  rintro ⟨read,good⟩ i
  obtain ⟨x,hx,hy,_⟩ := realizablePair room e ne w i (mask i) (fun _ => 0)
  let z := run (e :: w) x
  let y := back (e :: w) (bump i (mask i) z)
  have exactRead (a : Field V) (h : observed n e a) :
      read (snapshot mask (run (e :: w) a)) = a e.dst % modulus m n :=
    (good ⟨a,[],h⟩).trans (Correction.saveEq _ _ _ _)
  have same : snapshot mask (run (e :: w) y) = snapshot mask z := by
    unfold y
    rw [onto,sameSnapshot]
  have eq : y e.dst % modulus m n = x e.dst % modulus m n :=
    (exactRead y hy).symm.trans ((congrArg read same).trans (exactRead x hx))
  have shiftEq := shift (e :: w) e.dst i (mask i) (run (e :: w) x)
  rw [undo] at shiftEq
  rw [← shiftEq,Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact eq

#print axioms undo
#print axioms onto
#print axioms localRun
#print axioms oneSite
#print axioms difference
#print axioms queryAgrees
#print axioms agrees
#print axioms restore
#print axioms bumpAt
#print axioms away
#print axioms shift
#print axioms sameSnapshot
#print axioms readsIff
#print axioms outside
#print axioms complete
#print axioms visibleIff
#print axioms offsets
#print axioms realizablePair
#print axioms recovered
#print axioms visibleReadsIff

end Remaining
