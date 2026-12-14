import Signal

/-!
# Choosing among physically available corrections

Admit any specified language of contact histories. Inside that language
demand one rule which selects a successful action on *every* history
where some such action exists. Both sides of a negative witness must
have an available solution. History membership is not another input.
-/

namespace Hidden

open JumpReading (modulus Event)
open Contact Remaining Influence Signal
open Correction (current required restores)
open Dao.Core.Observation.Response (Shared)

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  (m n : Nat) (e : Edge G)

def Ready (pool : Word G) (allow : Word G → Prop) (h : Event n e × Word G) :=
  allow h.2 ∧ ∃ b ∈ pool, restores m n e h.1 h.2 b

def Wins (pool : Word G) (mask : V → Int) (allow : Word G → Prop) :=
  Shared (Ready m n e pool allow) (Correction.record m n e pool (view n e mask))
    (fun h answer => ∃ b ∈ pool, answer = some b ∧ restores m n e h.1 h.2 b)

/-- Test physical availability at an actual terminal field. -/
def Possible (w pool : Word G) (z : Field V) :=
  ∃ b ∈ pool, b.dst = e.dst ∧ 2 * z b.src % modulus m n = ask m n e w z

theorem possibleIff (w pool : Word G) (s : Event n e) :
    Possible m n e w pool (current n e s w) ↔ ∃ b ∈ pool, restores m n e s w b := by
  have move (u v y g : Int) : (u - y) % g = v % g ↔ u % g = (v + y) % g := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show u - y - v = u - (v + y) by omega]
  have ok (b : Edge G) (same : b.dst = e.dst) :
      2 * current n e s w b.src % modulus m n = ask m n e w (current n e s w) ↔
      hit (current n e s w) b e.dst % modulus m n =
        s.past.foldl hit s.initial e.dst % modulus m n := by
    rw [askEq,Correction.requiredEq,hit,if_pos same.symm,move]
  constructor
  · rintro ⟨b,mem,here,eq⟩
    exact ⟨b,mem,here,(ok b here).mp eq⟩
  · rintro ⟨b,mem,here,eq⟩
    exact ⟨b,mem,here,(ok b here).mpr eq⟩

/-- Use the old verified search algorithm. Its inputs here are made
entirely from the terminal reports. -/
theorem winsIff (pool : Word G) (mask : V → Int) (allow : Word G → Prop) :
    Wins m n e pool mask allow ↔ ∃ f : Data G → Int,
      ∀ w, allow w → ∀ z : Field V, Visible n e w z → Possible m n e w pool z →
        f (readout m pool mask z) = ask m n e w z := by
  unfold Wins
  rw [Correction.policyIff]
  constructor
  · rintro ⟨_,f,ok⟩
    refine ⟨f,?_⟩
    intro w mem z vis solved
    obtain ⟨s,rfl⟩ := atEnd n e vis
    exact (ok (s,w) ⟨mem,(possibleIff m n e w pool s).mp solved⟩).trans (askEq m n e w s).symm
  · rintro ⟨f,ok⟩
    refine ⟨fun _ h => h.2,f,?_⟩
    rintro ⟨s,w⟩ ⟨mem,solved⟩
    have h : Visible n e w (current n e s w) := by
      change observed n e (back (e :: w) (run (e :: w) (s.past.foldl hit s.initial)))
      rw [undo]
      exact s.changed
    exact (ok w mem _ h ((possibleIff m n e w pool s).mpr solved)).trans (askEq m n e w s)

theorem cannot {w pool : Word G} {mask : V → Int} {allow : Word G → Prop}
    (present : allow w) {z y : Field V} (conflict : Clash m n e w pool mask z y)
    (one : Possible m n e w pool z) (two : Possible m n e w pool y) :
    ¬ Wins m n e pool mask allow := by
  intro wins
  obtain ⟨f,correct⟩ := (winsIff m n e pool mask allow).mp wins
  obtain ⟨v,u,same,diff⟩ := conflict
  exact diff ((correct w present _ v one).symm.trans
    ((congrArg f same).trans (correct w present _ u two)))

/-- A representative word is sufficient if all admitted orders demand
the same signal at the same terminal field. -/
theorem winsOfOrder {w pool : Word G} {mask : V → Int} {allow : Word G → Prop}
    (ok : Enough m n e w pool mask)
    (common : ∀ v, allow v → ∀ z, ask m n e w z = ask m n e v z) :
    Wins m n e pool mask allow := by
  refine (winsIff m n e pool mask allow).mpr ⟨fun d => ask m n e w (assemble d),?_⟩
  intro v mem z _ _
  exact (reading m n e ok z).trans (common v mem z)

/-- With only one eligible source, a solution, if present, can be
selected without reconstructing the signal on unsolvable histories. -/
theorem sole (pool : Word G) (mask : V → Int) (allow : Word G → Prop) (a : Edge G)
    (only : ∀ b ∈ pool, b.dst = e.dst → b = a) :
    Wins m n e pool mask allow := by
  refine ⟨fun _ => some a,?_⟩
  rintro h ⟨_,b,hb,ok⟩
  exact ⟨b,hb,congrArg some (only b hb ok.1).symm,ok⟩

/-- These two coordinates can vary independently of both the entry
test and the signal. This follows, for instance, if neither supplied
any previous contact and neither is one of the two entry sites. -/
def Free (w : Word G) (i : V) :=
  i ≠ e.dst ∧ weight (e :: w) e.src i = 0 ∧ weight (e :: w) e.dst i = 0

theorem unused (w : Word G) (i : V) (away : i ≠ e.dst)
    (out : ∀ b ∈ e :: w, b.src ≠ i) : Free e w i := by
  have no (t : V) (ne : i ≠ t) : i ∉ candidates (e :: w) t := by
    intro h
    rcases List.mem_cons.mp h with eq|mem
    · exact ne eq
    · obtain ⟨b,hb,eq⟩ := Seed.memMap.mp mem
      exact out b hb eq
  exact ⟨away,outside _ _ _ (no _ (Ne.symm (out e (.head _)))),outside _ _ _ (no _ away)⟩

private def put (i : V) (a : Int) (z : Field V) : Field V :=
  fun j => if j = i then a else z j

private theorem putFree {w : Word G} {i : V} (free : Free e w i) (a : Int) (z : Field V)
    (vis : Visible n e w z) :
    Visible n e w (put i a z) ∧ ask m n e w (put i a z) = ask m n e w z := by
  have same (j : V) (zero : weight (e :: w) j i = 0) :
      back (e :: w) (put i a z) j = back (e :: w) z j := by
    have eq := oneSite (e :: w) j i (put i a z) z (fun _ h => if_neg h)
    rw [zero,Int.zero_mul] at eq
    exact Int.sub_eq_zero.mp eq
  have atT := same _ free.2.2
  constructor
  · rw [Visible,visibleIff,same _ free.2.1,atT]
    exact (visibleIff _ _ _).mp vis
  · rw [ask,query,atT,show put i a z e.dst = z e.dst from if_neg (Ne.symm free.1)]
    rfl

private theorem putSame {pool : Word G} {mask : V → Int} {z y : Field V}
    (eq : readout m pool mask z = readout m pool mask y) (i : V) (v : Int) :
    readout m pool mask (put i v z) = readout m pool mask (put i v y) := by
  have left : pool.map (fun b => (b,z b.src % (m:Int))) =
      pool.map (fun b => (b,y b.src % (m:Int))) := congrArg Prod.fst eq
  have right : snapshot mask z = snapshot mask y := congrArg Prod.snd eq
  refine Prod.ext (List.map_congr_left ?_) ?_
  · intro b mem
    unfold put
    split
    · rfl
    · exact List.map_inj_left.mp left b mem
  · funext j
    change put i v z j % mask j = put i v y j % mask j
    unfold put
    split
    · rfl
    · exact congrFun right j

private theorem half (w : Word G) (z : Field V) : ∃ k, 2 * k % modulus m n = ask m n e w z := by
  have h : back (e :: w) z e.dst % 2 = z e.dst % 2 := parity _ _ _
  have dv : (2:Int) ∣ query (e :: w) e.dst 1 z := by
    rw [query,Int.one_mul]
    omega
  obtain ⟨k,hk⟩ := dv
  exact ⟨k,congrArg (· % modulus m n) hk.symm⟩

/-- Turn an ambiguity among all histories into a clash between two
histories where *both* have available solutions. Nothing requires
either of the old endpoints to be visible to the selector. -/
theorem freeConflict {w pool : Word G} {mask : V → Int} {z y : Field V}
    (clash : Clash m n e w pool mask z y) (a b : Edge G)
    (ha : a ∈ pool) (hb : b ∈ pool) (da : a.dst = e.dst) (db : b.dst = e.dst)
    (na : Free e w a.src) (nb : Free e w b.src) (diff : a.src ≠ b.src) :
    ∃ z' y', Clash m n e w pool mask z' y' ∧
      Possible m n e w pool z' ∧ Possible m n e w pool y' := by
  obtain ⟨vz,vy,eq,ne⟩ := clash
  obtain ⟨p,hp⟩ := half m n e w z
  obtain ⟨q,hq⟩ := half m n e w y
  let set (x : Field V) := put a.src p (put b.src q x)
  have both (x : Field V) (v : Visible n e w x) :
      Visible n e w (set x) ∧ ask m n e w (set x) = ask m n e w x := by
    obtain ⟨vb,sb⟩ := putFree m n e nb q x v
    obtain ⟨va,sa⟩ := putFree m n e na p _ vb
    exact ⟨va,sa.trans sb⟩
  obtain ⟨vz',ez⟩ := both z vz
  obtain ⟨vy',ey⟩ := both y vy
  refine ⟨set z,set y,⟨vz',vy',putSame m (putSame m eq b.src q) a.src p,
    fun h => ne (ez.symm.trans (h.trans ey))⟩,⟨a,ha,da,?_⟩,⟨b,hb,db,?_⟩⟩
  · rw [ez,show set z a.src = p from if_pos rfl,hp]
  · have atB : set y b.src = q := by simp only [set,put,if_neg (Ne.symm diff),if_true]
    rw [ey,atB,hq]

/-- Exact for every m,n with enough room for visibility. Even the
restriction to physically solvable histories gives no shortcut if
two independent candidates can supply different corrections. -/
theorem independentIff (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (w pool : Word G) (mask : V → Int) (a b : Edge G)
    (ha : a ∈ pool) (hb : b ∈ pool) (da : a.dst = e.dst) (db : b.dst = e.dst)
    (na : Free e w a.src) (nb : Free e w b.src) (diff : a.src ≠ b.src) :
    Wins m n e pool mask (· = w) ↔ Enough m n e w pool mask := by
  refine ⟨?_,fun ok => winsOfOrder m n e ok (fun _ eq _ => by rw [eq])⟩
  intro win i
  apply Decidable.byContradiction
  intro bad
  obtain ⟨_,x,c,_⟩ := collision m n e room ne w pool mask i bad (fun _ => 0)
  obtain ⟨_,_,h,one,two⟩ := freeConflict m n e c a b ha hb da db na nb diff
  exact cannot (allow := (· = w)) m n e rfl h one two win

#print axioms possibleIff
#print axioms winsIff
#print axioms cannot
#print axioms winsOfOrder
#print axioms sole
#print axioms unused
#print axioms freeConflict
#print axioms independentIff

end Hidden
