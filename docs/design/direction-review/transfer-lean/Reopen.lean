import Marks
import SeedCapacity

/-!
# A sharp deadline for re-forming the evidence

After the history, choose a finite sequence of permitted contacts.
No new measurements are retained during that sequence. The selector
then sees only the resulting reports. Count preparatory contacts,
excluding the final correction or abstention.
-/

namespace Reopen

open Contact Remaining Marks

variable {V : Type} [DecidableEq V] {G : V → V → Prop}

private def once : List V → List V
  | [] => []
  | i :: l => if i ∈ l then once l else i :: once l

private theorem memOnce (l : List V) (i : V) : i ∈ once l ↔ i ∈ l := by
  induction l with
  | nil => exact Iff.rfl
  | cons a l ih =>
    rw [once,List.mem_cons]
    split
    · rename_i h
      rw [ih]
      exact ⟨Or.inr,fun q => q.elim (fun eq => eq.symm ▸ h) id⟩
    · rw [List.mem_cons,ih]

private theorem unique (l : List V) : (once l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [once]
    split
    · exact ih
    · rw [List.nodup_cons,memOnce]
      exact ⟨by assumption,ih⟩

def due (w : Word G) (t : V) (mask : V → Int) :=
  let book := t :: marks w t mask
  once (book.filter fun i =>
    decide ((i ≠ t ∨ ¬ (2:Int) ∣ mask t) ∧ book.count i % 2 = 1))

theorem dueIff (w : Word G) (t i : V) (mask : V → Int) :
    i ∈ due w t mask ↔
      (i ≠ t ∨ ¬ (2:Int) ∣ mask t) ∧ (t :: marks w t mask).count i % 2 = 1 := by
  dsimp only [due]
  rw [memOnce,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.count_pos_iff.mp (by have := h.2; omega),h⟩⟩

theorem onceEach (w : Word G) (t : V) (mask : V → Int) : (due w t mask).Nodup := unique _

/-- This criterion works on an actual further word, with any
additional state-dependent constraints on the word kept intact. -/
theorem afterIff (w u : Word G) (t : V) (mask : V → Int) :
    Fits (w ++ u) t 1 4 mask ↔
    ∀ i, (i ≠ t ∨ ¬ (2:Int) ∣ mask t) →
      ((marks u t mask).count i % 2 = 1 ↔ i ∈ due w t mask) := by
  rw [Marks.criterion,Marks.append]
  have h (i : V) (cond : i ≠ t ∨ ¬ (2:Int) ∣ mask t) :
      (t :: (marks w t mask ++ marks u t mask)).count i % 2 = 0 ↔
      ((marks u t mask).count i % 2 = 1 ↔ i ∈ due w t mask) := by
    rw [← List.cons_append,List.count_append,dueIff,and_iff_right cond]
    constructor
    · intro h
      exact ⟨fun _ => by omega,fun _ => by omega⟩
    · intro h
      by_cases odd : (marks u t mask).count i % 2 = 1
      · have := h.mp odd
        omega
      · have := mt h.mpr odd
        omega
  exact ⟨fun p i a => (h i a).mp (p i a),fun p i a => (h i a).mpr (p i a)⟩

/-- Every needed mark must be realized at least once, by a real
contact into t. One extra contact can supply at most one mark. -/
theorem needed (w u : Word G) (t : V) (mask : V → Int) (ok : Fits (w ++ u) t 1 4 mask) :
    (due w t mask).length ≤ u.length ∧
    ∀ i ∈ due w t mask, ∃ b ∈ u, direct t b ∧ tag t mask b.src = i := by
  have all (i : V) (h : i ∈ due w t mask) : i ∈ marks u t mask := by
    have occ := ((afterIff w u t mask).mp ok i ((dueIff _ _ _ _).mp h).1).mpr h
    exact List.count_pos_iff.mp (by omega)
  constructor
  · have len : (marks u t mask).length ≤ u.length := by
      rw [marks,List.length_map]
      exact List.length_filter_le _ _
    exact Nat.le_trans (Seed.countBy id _ all (onceEach _ _ _)) len
  · intro i h
    obtain ⟨b,mem,eq⟩ := Seed.memMap.mp (all i h)
    obtain ⟨hb,here⟩ := List.mem_filter.mp mem
    exact ⟨b,hb,of_decide_eq_true here,eq⟩

def Supply (t : V) (mask : V → Int) (permit : Edge G → Prop) (i : V) :=
  ∃ b, permit b ∧ direct t b ∧ tag t mask b.src = i

private theorem enact (l : List V) (t : V) (mask : V → Int) (permit : Edge G → Prop)
    (can : ∀ i ∈ l, Supply t mask permit i) :
    ∃ u : Word G, u.length = l.length ∧ (∀ b ∈ u, permit b) ∧ marks u t mask = l := by
  induction l with
  | nil => exact ⟨[],rfl,(fun _ h => by cases h),rfl⟩
  | cons i l ih =>
    obtain ⟨b,ok,d,eq⟩ := can i (.head _)
    obtain ⟨u,len,allowed,h⟩ := ih (fun j m => can j (.tail _ m))
    refine ⟨b :: u,congrArg Nat.succ len,?_,?_⟩
    · intro a mem
      rcases List.mem_cons.mp mem with rfl|inU
      · exact ok
      · exact allowed _ inU
    · change marks ([b] ++ u) t mask = _
      rw [Marks.append,single,if_pos d,eq,h]
      rfl

/-- Static permission, arbitrary graph and pool, no bound on the
size of the initial space. Immediate reuse of a contact is allowed. -/
theorem deadlineIff (w : Word G) (t : V) (mask : V → Int) (permit : Edge G → Prop) (k : Nat) :
    (∃ u : Word G, u.length ≤ k ∧ (∀ b ∈ u, permit b) ∧ Fits (w ++ u) t 1 4 mask) ↔
    (due w t mask).length ≤ k ∧ ∀ i ∈ due w t mask, Supply t mask permit i := by
  constructor
  · rintro ⟨u,len,allowed,ok⟩
    obtain ⟨min,must⟩ := needed w u t mask ok
    refine ⟨Nat.le_trans min len,?_⟩
    intro i h
    obtain ⟨b,mem,d,eq⟩ := must i h
    exact ⟨b,allowed _ mem,d,eq⟩
  · rintro ⟨len,can⟩
    obtain ⟨u,size,allowed,h⟩ := enact _ t mask permit can
    refine ⟨u,size.symm ▸ len,allowed,(afterIff _ _ _ _).mpr ?_⟩
    intro i _
    rw [h,List.Nodup.count (onceEach w t mask)]
    by_cases mem : i ∈ due w t mask
    · rw [if_pos mem]
      exact ⟨fun _ => mem,fun _ => rfl⟩
    · rw [if_neg mem]
      exact ⟨fun eq => False.elim (by contradiction),fun m => False.elim (mem m)⟩

open JumpReading (modulus)
open Signal (available Enough)
open Abstain (Exact HasOffer)

variable (m n : Nat) (e : Edge G)

/-- Every previously admitted order receives the same extra steps.
There is a single final rule. No earlier observations are stored. -/
def extend (allow : Word G → Prop) (u v : Word G) :=
  ∃ p, allow p ∧ v = p ++ u

theorem extendedIff (g : modulus m n = 4) (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (w pool : Word G) (mask : V → Int) (allow : Word G → Prop)
    (present : allow w) (orders : ∀ p, allow p → p.Perm w)
    (offer : HasOffer e pool) (u : Word G) :
    Exact m n e pool mask (extend allow u) ↔
      Fits ((e :: w) ++ u) e.dst 1 4 (available m pool mask) := by
  have same (v : Word G) (hv : extend allow u v) : v.Perm (w ++ u) := by
    obtain ⟨p,hp,rfl⟩ := hv
    exact (orders p hp).append_right u
  rw [Abstain.ordersIff m n e g room ne (w ++ u) pool mask (extend allow u)
    ⟨w,present,rfl⟩ same,Enough,g]
  exact ⟨fun h => h offer,fun h _ => h⟩

/-- The lower bound applies to every static plan preparing a single
new decision, even if the old order language has just one word. -/
theorem decisionBy (g : modulus m n = 4) (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (w pool : Word G) (mask : V → Int) (allow : Word G → Prop)
    (present : allow w) (orders : ∀ p, allow p → p.Perm w)
    (offer : HasOffer e pool) (permit : Edge G → Prop) (k : Nat) :
    (∃ u : Word G, u.length ≤ k ∧ (∀ b ∈ u, permit b) ∧
      Exact m n e pool mask (extend allow u)) ↔
    (due (e :: w) e.dst (available m pool mask)).length ≤ k ∧
      ∀ i ∈ due (e :: w) e.dst (available m pool mask),
        Supply e.dst (available m pool mask) permit i := by
  rw [← deadlineIff]
  exact exists_congr fun u => and_congr Iff.rfl (and_congr Iff.rfl
    (extendedIff m n e g room ne w pool mask allow present orders offer u))

#print axioms dueIff
#print axioms onceEach
#print axioms afterIff
#print axioms needed
#print axioms deadlineIff
#print axioms extendedIff
#print axioms decisionBy

end Reopen
