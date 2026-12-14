import Trial
import JointSignal
import ReturnReading

/-!
# A later decision about the correction that actually took place

An entry e is followed by the sole offered correction a. Quantify
over all exact first rules, including one trained below. Only runs
on which the rule selected a and a made a visible change are used.
The next rule can have a different pool and different sensors.
It is asked to restore the reading *immediately before a*.
-/

namespace Revise

open Contact Remaining Influence
open JumpReading (modulus Event)
open Correction (current required restores)
open Signal (available readout Data assemble)
open Abstain (Right)

/-- Read a reflection at any probe. Its action on residues is an
involution even when the modulus is zero (exact observation). -/
def reflection (g : Int) : ReturnReading.Test Int Int Int where
  act x t := 2*x-t
  back x t := 2*x-t
  read t := t % g
  accepts _ _ := True

theorem faithful (g : Int) : ReturnReading.Faithful (reflection g) := by
  have keep (x t u : Int) (eq : t % g = u % g) : (2*x-t)%g = (2*x-u)%g := by
    rw [Int.sub_emod,eq,← Int.sub_emod]
  have twice (x t : Int) : 2*x-(2*x-t) = t := by omega
  constructor
  · intro x t
    exact congrArg (· % g) (twice x t)
  · intro x t u
    refine ⟨fun e => ?_,keep x t u⟩
    have eq := keep x (2*x-t) (2*x-u) e
    rwa [twice,twice] at eq

/-- The input change is the same translation for every source.
Reading the response at zero recovers exactly the needed signal. -/
theorem returned (g x y t : Int) (ok : (2*y-(2*x-t))%g = t%g) : (2*x)%g = (2*y)%g := by
  have move (i u : Int) : ∃ f : Int → Int, ∀ a,
      ReturnReading.atInput (reflection g) a u = f (ReturnReading.atInput (reflection g) a i) := by
    refine ⟨fun z => (z+(i-u))%g,fun a => ?_⟩
    change (2*a-u)%g = ((2*a-i)%g+(i-u))%g
    rw [Int.emod_add_emod,show 2*a-i+(i-u) = 2*a-u by omega]
  have eq := ReturnReading.replay (faithful g) move ⟨x,y,t,trivial,ok⟩ 0
  change (2*x-0)%g = (2*y-0)%g at eq
  rwa [Int.sub_zero,Int.sub_zero] at eq

variable {V : Type} [DecidableEq V] {G : V → V → Prop} (m n : Nat) (e a : Edge G)

/-- Empty suffix up to the first decision. -/
def now (s : Event n e) := current n e s ([] : Word G)

def ExactFirst (f : Event n e → Option (Edge G)) :=
  ∀ s, Right m n e [] [a] s (f s)

def Next (s : Event n e) (visible : observed n a (now n e s)) : Event n a :=
  ⟨now n e s,[],visible⟩

def Revisable (f : Event n e → Option (Edge G)) (pool : Word G) (mask : V → Int) :=
  ∃ second : Data G → Option (Edge G), ∀ s, f s = some a →
    ∀ vis : observed n a (now n e s),
      Right m n a [] pool (Next n e a s vis)
        (second (readout m pool mask (hit (now n e s) a)))

/-- If both sources are unknown to the successor, a successful
choice still ties their current doubled readings together. -/
theorem passed (ne : e.src ≠ e.dst) {f : Event n e → Option (Edge G)}
    (ok : ExactFirst m n e a f) (s : Event n e) (acted : f s = some a)
    (vis : observed n a (now n e s)) (i : V) (source : i = e.src ∨ i = a.src) :
    2 * hit (now n e s) a i % modulus m n =
      required m n a (Next n e a s vis) ([] : Word G) := by
  let x := s.past.foldl hit s.initial
  let y := hit x e
  let z := hit y a
  have did := ok s
  rw [acted] at did
  have fixed : restores m n e s [] a := did.2
  have dst := fixed.1
  have success : z e.dst % modulus m n = x e.dst % modulus m n := fixed.2
  have old : y e.dst = 2*x e.src - x e.dst := if_pos rfl
  have recent : z e.dst = 2*y a.src - y e.dst := if_pos dst.symm
  rw [recent,old] at success
  have agree := returned (modulus m n) (x e.src) (y a.src) (x e.dst) success
  have needed : y e.dst + z e.dst = 2*y a.src := by rw [recent]; omega
  rw [Correction.requiredEq]
  change 2 * z i % modulus m n = (y a.dst + z a.dst) % modulus m n
  rw [dst,needed]
  rcases source with rfl|rfl
  · have seen : z e.src = x e.src :=
      (show z e.src = y e.src from if_neg (fun p => ne (p.trans dst))).trans (if_neg ne)
    rwa [seen]
  · have addr : z a.src = y a.src := by
      unfold z hit
      split <;> omega
    rw [addr]

def Joint (pool : Word G) (mask : V → Int) :=
  JointSignal.Enough (modulus m n) (available m pool mask e.src) (available m pool mask a.src)

/-- The formula reads the two source sites and the pool reports.
There is no additional target sensor. A listed source may itself
be the target. -/
def chooseAgain (pool : Word G) (mask : V → Int) (d : Data G) :=
  let read := JointSignal.decode (modulus m n)
    (available m pool mask e.src) (available m pool mask a.src)
  Correction.select m n a.dst (read (assemble d e.src) (assemble d a.src)) d.1

theorem chooseRight (ne : e.src ≠ e.dst) {f : Event n e → Option (Edge G)}
    (ok : ExactFirst m n e a f) (pool : Word G) (mask : V → Int)
    (seen : Joint m n e a pool mask) (s : Event n e) (acted : f s = some a)
    (vis : observed n a (now n e s)) :
    Right m n a [] pool (Next n e a s vis) (chooseAgain m n e a pool mask
      (readout m pool mask (hit (now n e s) a))) := by
  let read := JointSignal.decode (modulus m n)
    (available m pool mask e.src) (available m pool mask a.src)
  let select := chooseAgain m n e a pool mask
  have valid := JointSignal.combine seen
  let z := hit (now n e s) a
  let q := Next n e a s vis
  have eq : read (assemble (readout m pool mask z) e.src)
      (assemble (readout m pool mask z) a.src) = required m n a q ([] : Word G) := by
    have left := passed m n e a ne ok s acted vis e.src (.inl rfl)
    have right := passed m n e a ne ok s acted vis a.src (.inr rfl)
    rw [Signal.assembled]
    exact (valid _ _ (left.trans right.symm)).trans left
  have same : select (readout m pool mask z) = Correction.run m n a q [] pool := by
    let d := readout m pool mask z
    change Correction.select m n a.dst (read (assemble d e.src) (assemble d a.src)) d.1 = _
    unfold d
    rw [eq]
    rfl
  change Right m n a [] pool q (select (readout m pool mask z))
  rw [same]
  have r := Correction.result m n a q [] pool
  cases h : Correction.run m n a q [] pool <;> rw [h] at r <;> exact r

/-- A self-contact can help only when a visible jump can be invisible
at the coarser scale used for deciding restoration. -/
def Relevant (pool : Word G) :=
  ∃ b ∈ pool, b.dst = a.dst ∧ (b.src ≠ a.dst ∨
    ∃ k : Int, modulus m n ∣ 2*k ∧ ¬ (n:Int) ∣ 2*k)

theorem relevantOfSuccess (pool : Word G) (q : Event n a)
    (b : Edge G) (mem : b ∈ pool) (ok : restores m n a q [] b) : Relevant m n a pool := by
  refine ⟨b,mem,ok.1,?_⟩
  by_cases ne : b.src = a.dst
  · right
    let x := q.past.foldl hit q.initial
    let y := hit x a
    refine ⟨x a.src - x a.dst,?_,(visibleIff n a x).mp q.changed⟩
    have self : hit y b a.dst = y a.dst := by
      rw [hit,if_pos ok.1.symm,ne]
      omega
    have eq : hit y b a.dst % modulus m n = x a.dst % modulus m n := ok.2
    have h : y a.dst - x a.dst = 2*(x a.src - x a.dst) := by
      rw [show y a.dst = 2*x a.src - x a.dst from if_pos rfl]
      omega
    rw [self] at eq
    rw [← h,Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact eq
  · exact .inl ne

private def twin (base v t0 : Int) (i : V) : Int :=
  if i = e.src ∨ i = a.src then v else if i = e.dst then t0 else base

private theorem atT (ne : e.src ≠ e.dst) (na : a.src ≠ e.dst) (base v t0 : Int) :
    twin e a base v t0 e.dst = t0 := by
  rw [twin,if_neg (fun p => p.elim (Ne.symm ne) (Ne.symm na)),if_pos rfl]

private theorem backAgain (dst : a.dst = e.dst) (na : a.src ≠ e.dst) (base v t0 : Int) :
    hit (hit (twin e a base v t0) e) a = twin e a base v t0 := by
  have eq : hit (hit (twin e a base v t0) e) a = hit (hit (twin e a base v t0) e) e := by
    have same : hit (twin e a base v t0) e a.src = hit (twin e a base v t0) e e.src := by
      rw [hit,if_neg na,hit,twin,if_pos (Or.inr rfl),twin,if_pos (Or.inl rfl)]
      split <;> omega
    funext j
    have unfoldOne (x : Field V) (b : Edge G) :
        hit x b j = if j = b.dst then 2*x b.src - x j else x j := rfl
    rw [unfoldOne,unfoldOne (hit _ e) e,dst,same]
  exact eq.trans (twice _ _)

private theorem chosen {f : Event n e → Option (Edge G)} (ok : ExactFirst m n e a f)
    (s : Event n e) (can : restores m n e s [] a) : f s = some a := by
  have h := ok s
  cases eq : f s with
  | none =>
    rw [eq] at h
    exact False.elim (h a (.head _) can)
  | some b =>
    rw [eq] at h
    exact congrArg some (List.mem_singleton.mp h.1)

private def Correct (pool : Word G) (base v t0 : Int) (answer : Option (Edge G)) :=
  let good (b : Edge G) := b.dst = a.dst ∧
    2 * twin e a base v t0 b.src % modulus m n = 2*v % modulus m n
  match answer with
  | none => ∀ b ∈ pool, ¬ good b
  | some b => b ∈ pool ∧ good b

/-- These histories really are selected, both entries are visible,
and the entire field has returned exactly. -/
private theorem forced (ne : e.src ≠ e.dst) (dst : a.dst = e.dst) (na : a.src ≠ e.dst)
    {f : Event n e → Option (Edge G)} (ok : ExactFirst m n e a f)
    {pool : Word G} {mask : V → Int}
    (second : Data G → Option (Edge G))
    (works : ∀ s, f s = some a → ∀ vis : observed n a (now n e s),
      Right m n a [] pool (Next n e a s vis)
        (second (readout m pool mask (hit (now n e s) a))))
    (base v t0 : Int) (h : ¬ (n:Int) ∣ 2*(v-t0)) :
    Correct m n e a pool base v t0 (second (readout m pool mask (twin e a base v t0))) := by
  let x := twin e a base v t0
  have zero : x e.dst = t0 := atT e a ne na base v t0
  have src : x e.src = v := if_pos (Or.inl rfl)
  have first : observed n e x := by
    rwa [visibleIff,src,zero]
  let s : Event n e := ⟨x,[],first⟩
  have returned : hit (now n e s) a = x := backAgain e a dst na base v t0
  have fixed : restores m n e s [] a :=
    ⟨dst,congrArg (fun z : Field V => z e.dst % modulus m n) returned⟩
  have vis : observed n a (now n e s) := by
    rw [observed,returned,dst]
    exact Ne.symm first
  have r := works s (chosen m n e a ok s fixed) vis
  rw [returned] at r
  let q := Next n e a s vis
  have mid : now n e s e.dst = 2*v-t0 := by
    change hit x e e.dst = _
    rw [hit,if_pos rfl,zero,src]
  have answer (b : Edge G) :
      restores m n a q [] b ↔ b.dst = a.dst ∧ 2 * x b.src % modulus m n = 2*v % modulus m n := by
    apply and_congr_right
    intro db
    change hit (hit (now n e s) a) b a.dst % _ = now n e s a.dst % _ ↔ _
    rw [returned,hit,if_pos db.symm,dst,zero,mid,
      Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show 2*x b.src - t0 - (2*v - t0) = 2*x b.src - 2*v by omega]
  change Correct m n e a pool base v t0 (second (readout m pool mask x))
  cases eq : second (readout m pool mask x) with
  | none =>
    rw [eq] at r
    exact fun b hb good => r b hb ((answer b).mpr good)
  | some b =>
    rw [eq] at r
    exact ⟨r.1,(answer b).mp r.2⟩

omit [DecidableEq V] in
private theorem chooseBase (room : ¬ (n:Int) ∣ 4) (b : Edge G)
    (able : b.src ≠ a.dst ∨ ∃ k : Int, modulus m n ∣ 2*k ∧ ¬ (n:Int) ∣ 2*k)
    (d : Int) (gap : ¬ modulus m n ∣ 2*d) :
    ∃ v, (¬ (n:Int) ∣ 2*v) ∧ (¬ (n:Int) ∣ 2*(v+d)) ∧ (b.src = a.dst → modulus m n ∣ 2*v) := by
  rcases able with diff|⟨k,h,vis⟩
  · obtain ⟨v,_,l,r⟩ := offsets room d
    exact ⟨v,l,r,fun e => False.elim (diff e)⟩
  · refine ⟨k,vis,?_,fun _ => h⟩
    intro yes
    have dv : modulus m n ∣ (n:Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hd := Int.dvd_sub (Int.dvd_trans dv yes) h
    rw [show 2*(k+d)-2*k = 2*d by omega] at hd
    exact gap hd

private theorem hidden {pool : Word G} {mask : V → Int} {i : V} {d : Int}
    (gap : ¬ modulus m n ∣ 2*d) (same : available m pool mask i ∣ d) :
    i ∉ pool.map Edge.src ∧ mask i ∣ d := by
  unfold available at same
  split at same
  · have dv := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left (2*m) n)
    rw [Int.natCast_mul] at dv
    exact False.elim (gap (Int.dvd_trans dv (Int.mul_dvd_mul_left 2 same)))
  · exact ⟨by assumption,same⟩

/-- Necessity is witnessed by two actual successful first corrections,
not merely by two abstract pairs of compatible residues. -/
private theorem collision (ne : e.src ≠ e.dst) (dst : a.dst = e.dst) (na : a.src ≠ e.dst)
    {f : Event n e → Option (Edge G)} (ok : ExactFirst m n e a f)
    (pool : Word G) (mask : V → Int) (can : Revisable m n e a f pool mask)
    (b : Edge G) (hb : b ∈ pool) (db : b.dst = a.dst)
    (d t0 v : Int) (gap : ¬ modulus m n ∣ 2*d)
    (de : available m pool mask e.src ∣ d) (da : available m pool mask a.src ∣ d)
    (dt : t0 = 0 ∨ (available m pool mask e.dst ∣ d ∧ t0 = d))
    (first : ¬ (n:Int) ∣ 2*v) (last : ¬ (n:Int) ∣ 2*(v+d-t0))
    (self : b.src = a.dst → modulus m n ∣ 2*v) : False := by
  obtain ⟨second,works⟩ := can
  obtain ⟨missE,dvE⟩ := hidden m n gap de
  obtain ⟨missA,dvA⟩ := hidden m n gap da
  have target : e.dst ∉ pool.map Edge.src ∧ mask e.dst ∣ t0 ∨ t0 = 0 := by
    rcases dt with zero|⟨diff,rfl⟩
    · exact .inr zero
    · exact .inl (hidden m n gap diff)
  have away (c : Edge G) (h : c ∈ pool) (k r : Int) :
      twin e a v k r c.src = if c.src = e.dst then r else v := by
    unfold twin
    exact if_neg (fun either => either.elim
      (fun eq => missE (Seed.memMap.mpr ⟨c,h,eq⟩))
      (fun eq => missA (Seed.memMap.mpr ⟨c,h,eq⟩)))
  have equal (c : Edge G) (hc : c ∈ pool) :
      twin e a v (v+d) t0 c.src = twin e a v v 0 c.src := by
    rw [away c hc,away c hc]
    rcases target with h|zero
    · rw [if_neg (fun eq => h.1 (Seed.memMap.mpr ⟨c,hc,eq⟩)),
        if_neg (fun eq => h.1 (Seed.memMap.mpr ⟨c,hc,eq⟩))]
    · rw [zero]
  have same : readout m pool mask (twin e a v (v+d) t0) = readout m pool mask (twin e a v v 0) := by
    refine Prod.ext (List.map_congr_left ?_) ?_
    · intro c hc
      rw [equal c hc]
    · funext i
      change twin e a v (v+d) t0 i % mask i = twin e a v v 0 i % mask i
      rw [twin,twin]
      split
      · rename_i h
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show v+d-v = d by omega,
          ← Int.dvd_iff_emod_eq_zero]
        rcases h with rfl|rfl
        · exact dvE
        · exact dvA
      · split
        · rename_i eq
          subst i
          rw [Int.zero_emod,← Int.dvd_iff_emod_eq_zero]
          exact target.elim And.right (fun zero => zero.symm ▸ Int.dvd_zero _)
        · rfl
  have l := forced m n e a ne dst na ok second works v v 0 (by rwa [Int.sub_zero])
  have r := forced m n e a ne dst na ok second works v (v+d) t0 last
  rw [same] at r
  cases act : second (readout m pool mask (twin e a v v 0)) with
  | none =>
    rw [act] at l
    apply l b hb
    refine ⟨db,?_⟩
    rw [away b hb]
    split
    · rename_i eq
      rw [Int.mul_zero,Int.zero_emod,Int.dvd_iff_emod_eq_zero.mp (self (eq.trans dst.symm))]
    · rfl
  | some c =>
    rw [act] at l r
    have h := l.2.2
    have k := r.2.2
    rw [equal c r.1] at k
    have dv := Int.dvd_iff_emod_eq_zero.mpr
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (k.symm.trans h))
    rw [show 2*(v+d)-2*v = 2*d by omega] at dv
    exact gap dv


/-- Seeing a change modulo a divisor of four adds information. In
the nonvacuous case n = 4, the old and new readings differ by two,
so just the destination's present parity gives the required signal. -/
theorem fromTarget (small : (n:Int) ∣ 4) {f : Event n e → Option (Edge G)}
    (pool : Word G) (mask : V → Int) (seen : (2:Int) ∣ available m pool mask a.dst) :
    Revisable m n e a f pool mask := by
  let select (d : Data G) := Correction.select m n a.dst
    ((2 * assemble d a.dst + 2) % modulus m n) d.1
  refine ⟨select,?_⟩
  intro s _ vis
  let y := now n e s
  let z := hit y a
  let q := Next n e a s vis
  have par : z a.dst % 2 = y a.dst % 2 := parity [a] y _
  have diff : y a.dst % 4 ≠ z a.dst % 4 := by
    intro eq
    apply vis
    change y a.dst % (n:Int) = z a.dst % (n:Int)
    rw [← Int.emod_emod_of_dvd _ small,eq,Int.emod_emod_of_dvd _ small]
  have g4 : modulus m n ∣ 4 := Int.dvd_trans
    (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) small
  have eq : (2 * assemble (readout m pool mask z) a.dst + 2) % modulus m n =
      required m n a q ([] : Word G) := by
    rw [Signal.assembled,snapshot,Correction.requiredEq]
    have p := Int.emod_emod_of_dvd (z a.dst) seen
    have four : (2 * (z a.dst % available m pool mask a.dst) + 2) % 4 =
        (y a.dst + z a.dst) % 4 := by omega
    rw [← Int.emod_emod_of_dvd _ g4,four,Int.emod_emod_of_dvd _ g4]
    rfl
  have test : select (readout m pool mask z) = Correction.run m n a q [] pool := by
    unfold select
    rw [eq]
    rfl
  change Right m n a [] pool q (select (readout m pool mask z))
  rw [test]
  have r := Correction.result m n a q [] pool
  cases h : Correction.run m n a q [] pool <;> rw [h] at r <;> exact r

/-- All natural m and n, including exact and empty-event regimes.
Two consecutive visible changes, one offered first correction,
arbitrary finite second pool, arbitrary current sensor resolution. -/
theorem allResolutions (ne : e.src ≠ e.dst) (dst : a.dst = e.dst) (na : a.src ≠ e.dst)
    {f : Event n e → Option (Edge G)} (ok : ExactFirst m n e a f)
    (pool : Word G) (mask : V → Int) :
    Revisable m n e a f pool mask ↔ (Relevant m n a pool →
      Joint m n e a pool mask ∨ ((n:Int) ∣ 4 ∧ (2:Int) ∣ available m pool mask e.dst)) := by
  let p := available m pool mask e.src
  let q := available m pool mask a.src
  let r := available m pool mask e.dst
  let d : Int := Int.lcm p q
  have de : p ∣ d := Int.dvd_lcm_left _ _
  have da : q ∣ d := Int.dvd_lcm_right _ _
  constructor
  · intro can relevant
    by_cases enough : modulus m n ∣ 2*d
    · exact .inl enough
    obtain ⟨b,hb,db,able⟩ := relevant
    by_cases small : (n:Int) ∣ 4
    · by_cases known : (2:Int) ∣ r
      · exact .inr ⟨small,known⟩
      have divides : modulus m n ∣ 4 := Int.dvd_trans
        (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) small
      have gap : ¬ modulus m n ∣ 2*(d*r) := by
        intro h
        have odd : r % 2 = 1 := by omega
        have four : (4:Int) ∣ 2*(d*r)-2*d := by
          rw [show 2*(d*r)-2*d = d*(2*r-2) by
            rw [Int.mul_left_comm,Int.mul_sub,Int.mul_comm d 2]]
          exact Int.dvd_trans (show (4:Int) ∣ 2*r-2 by omega) (Int.dvd_mul_left _ _)
        have bad := Int.dvd_sub h (Int.dvd_trans divides four)
        rw [show 2*(d*r)-(2*(d*r)-2*d) = 2*d by omega] at bad
        exact enough bad
      have notTwo : ¬ (n:Int) ∣ 2 := by
        intro h
        exact enough (Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _))
          (Int.dvd_trans h (Int.dvd_mul_right _ _)))
      have dv : r ∣ d*r := Int.dvd_mul_left d r
      have miss := (hidden m n (pool := pool) (mask := mask) (i := e.dst) gap dv).1
      refine False.elim (collision m n e a ne dst na ok pool mask can b hb db (d*r) (d*r) 1
        gap (Int.dvd_trans de (Int.dvd_mul_right _ _))
        (Int.dvd_trans da (Int.dvd_mul_right _ _)) (.inr ⟨dv,rfl⟩) ?_ ?_ ?_)
      · rwa [Int.mul_one]
      · rwa [show 1+d*r-d*r = 1 by omega,Int.mul_one]
      · exact fun h => False.elim (miss (Seed.memMap.mpr ⟨b,hb,h.trans dst⟩))
    · obtain ⟨v,h,k,self⟩ := chooseBase m n a small b able d enough
      exact False.elim (collision m n e a ne dst na ok pool mask can b hb db d 0 v
        enough de da (.inl rfl) h (by rwa [Int.sub_zero]) self)
  · intro can
    by_cases joint : modulus m n ∣ 2*d
    · exact ⟨_,chooseRight m n e a ne ok pool mask joint⟩
    by_cases extra : (n:Int) ∣ 4 ∧ (2:Int) ∣ r
    · exact fromTarget m n e a extra.1 pool mask (by rw [dst]; exact extra.2)
    · refine ⟨fun _ => none,?_⟩
      intro s _ vis b mem did
      exact (can (relevantOfSuccess m n a pool (Next n e a s vis) b mem did)).elim joint extra

theorem revisableIff (room : ¬ (n:Int) ∣ 4) (ne : e.src ≠ e.dst)
    (dst : a.dst = e.dst) (na : a.src ≠ e.dst)
    {f : Event n e → Option (Edge G)} (ok : ExactFirst m n e a f)
    (pool : Word G) (mask : V → Int) :
    Revisable m n e a f pool mask ↔ (Relevant m n a pool → Joint m n e a pool mask) := by
  rw [allResolutions m n e a ne dst na ok]
  exact ⟨fun h p => (h p).resolve_right (fun q => room q.1),fun h p => .inl (h p)⟩

theorem binary (g : modulus 2 n = 4) (room : ¬ (n:Int) ∣ 4)
    (ne : e.src ≠ e.dst) (dst : a.dst = e.dst) (na : a.src ≠ e.dst)
    {f : Event n e → Option (Edge G)} (ok : ExactFirst 2 n e a f)
    (pool : Word G) (mask : V → Int) :
    Revisable 2 n e a f pool mask ↔
      (Abstain.HasOffer a pool →
        (2:Int) ∣ available 2 pool mask e.src ∨ (2:Int) ∣ available 2 pool mask a.src) := by
  have live : Relevant 2 n a pool ↔ Abstain.HasOffer a pool := by
    constructor
    · rintro ⟨b,hb,db,_⟩
      exact ⟨b,hb,db⟩
    · rintro ⟨b,hb,db⟩
      exact ⟨b,hb,db,.inr ⟨2,by rw [g]; decide,room⟩⟩
  rw [revisableIff 2 n e a room ne dst na ok,live,Joint,g,JointSignal.binary]

/-- Reading the two current sources at the reporting resolution m
suffices for the first step. No earlier destination value is stored. -/
def scope (i : V) : Int := if i = e.src then m else 1

theorem firstEnough :
    Signal.Enough m n e [] [a] (scope m e) := by
  intro i
  by_cases h : e.src = i
  · subst i
    rw [available,scope,if_pos rfl]
    split <;> exact Signal.offered m n _ _ _
  · have eq : coeff [e] e.dst i 1 = 2 * unit i e.src := by
      change hit (unit i) e e.dst + 1 * unit i e.dst = _
      rw [hit,if_pos rfl]
      omega
    rw [eq,unit,if_neg h,Int.mul_zero,Int.zero_mul]
    exact Int.dvd_zero _

def applyFirst (f : Data G → Option (Edge G)) (s : Event n e) :=
  f (readout m [a] (scope m e) (now n e s))

theorem directFirst : ExactFirst m n e a (applyFirst m n e a (Abstain.choose m n e [])) :=
  fun s => Abstain.selectRight m n e [] [a] (scope m e) [] s (firstEnough m n e a) (fun _ => rfl)

theorem sensors : Trial.Covered m [a] (scope m e) [a.src,e.src] := by
  apply Trial.listed m [a] (scope m e) [e.src]
  intro i h
  exact if_neg (fun p => h (List.mem_singleton.mpr p))

def trained := applyFirst 2 n e a (Trial.choose e a 2 n [a.src,e.src]
  (Trial.book e a [a.src,e.src] (fun _ => [])))

theorem trainedFirst (g : modulus 2 n = 4) (dst : a.dst = e.dst) :
    ExactFirst 2 n e a (trained n e a) := by
  have run := Trial.learns e a 2 n g [] [a] (scope 2 e) (· = [])
    (fun _ h => h ▸ List.Perm.refl _) _ (sensors 2 e a)
    (fun _ => []) (fun _ _ => rfl) dst (firstEnough 2 n e a)
  exact run [] rfl

theorem actual (ne : e.src ≠ e.dst)
    (dst : a.dst = e.dst) (na : a.src ≠ e.dst)
    {f : Event n e → Option (Edge G)} (ok : ExactFirst m n e a f) :
    (∃ s, f s = some a ∧ observed n a (now n e s)) ↔ ¬ (n:Int) ∣ 2 := by
  constructor
  · rintro ⟨s,_,vis⟩ dv
    exact (visibleIff n a _).mp vis (Int.dvd_trans dv (Int.dvd_mul_right _ _))
  intro room
  let x := twin e a 0 1 0
  have first : observed n e x := by
    have one : x e.src = 1 := if_pos (Or.inl rfl)
    have zero : x e.dst = 0 := atT e a ne na _ _ _
    rw [visibleIff,one,zero]
    exact room
  let s : Event n e := ⟨x,[],first⟩
  have returned : hit (now n e s) a = x := backAgain e a dst na _ _ _
  refine ⟨s,chosen m n e a ok s ⟨dst,congrArg (fun z : Field V => z e.dst % modulus m n) returned⟩,?_⟩
  rw [observed,returned,dst]
  exact Ne.symm first

/-- Restricting to decisions that were actually made changes what can
be inferred. For an arbitrary entry a with the same reports the very
same rule-selection problem may have no solution. -/
theorem selectionMatters (g : modulus 2 n = 4) (room : ¬ (n:Int) ∣ 4)
    (ne : e.src ≠ e.dst) (dst : a.dst = e.dst) (na : a.src ≠ e.dst)
    (pool : Word G) (mask : V → Int) (offered : Abstain.HasOffer a pool)
    (kept : (2:Int) ∣ available 2 pool mask e.src)
    (gone : ¬ (2:Int) ∣ available 2 pool mask a.src) :
    Revisable 2 n e a (trained n e a) pool mask ∧
      ¬ Abstain.Exact 2 n a pool mask (· = []) := by
  refine ⟨(binary n e a g room ne dst na (trainedFirst n e a g dst) pool mask).mpr
    (fun _ => .inl kept),?_⟩
  intro exactRule
  have diff : a.src ≠ a.dst := fun p => na (p.trans dst)
  have h := Abstain.necessary 2 n a g room diff offered (allow := (· = [])) rfl exactRule a.src
  have eq : coeff [a] a.dst a.src 1 = 2 := by
    change hit (unit a.src) a a.dst + 1 * unit a.src a.dst = _
    rw [hit,if_pos rfl,unit,if_pos rfl,unit,if_neg (Ne.symm diff)]
    rfl
  rw [eq,g] at h
  omega

#print axioms faithful
#print axioms returned
#print axioms passed
#print axioms chooseRight
#print axioms relevantOfSuccess
#print axioms fromTarget
#print axioms allResolutions
#print axioms revisableIff
#print axioms binary
#print axioms firstEnough
#print axioms directFirst
#print axioms sensors
#print axioms trainedFirst
#print axioms actual
#print axioms selectionMatters

end Revise
