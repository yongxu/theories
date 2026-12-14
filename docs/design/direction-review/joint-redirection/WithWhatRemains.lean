import NoUnitSupply

/-! Use the current amplitude, including at the first event. A proposal
is accepted only when sampling this pulse returns a nonzero signal
in the same direction. Even the holder can be offered: no identity
check is used by the switch. The old step is recovered in a theorem. -/
set_option autoImplicit false
namespace Division.Return.Amount
variable {I K : Type} [Fintype K] [DecidableEq I]

/-- The actual middle component at a successful sample is n times
the sender. Use it to identify cancellations before splitting. -/
def renew (s : Stock I K) (b i : I) (p : Packet K) : Stock I K :=
  let u := resolve (total p.w (scale p.x (s i))) (s b)
  fun j => if j = b then u else if j = i then
    (fun k => total (s b) (s i) k - u k) else s j

/-- The departing place clears its own reading. The other end only
sees the transmitted amplitude. Equality with pass will need proof. -/
def delivered (v : Values I) (b i : I) (p : Packet K) : Values I :=
  fun j => if j = b then 0 else if j = i then v i + p.x else v j

/-- Only the received packet, the new receiver row and its
old value enter this operation. No second read of the source. -/
def combineHere (p : Packet K) (after : Row K) (d : ℤ) :=
  let xy := recall p after
  sumPacket p (fromValue d xy.1 xy.2)

def arrive (s : Stock I K) (b i : I) (v : Values I) (p : Packet K) : Relay I K :=
  let t := renew s b i p
  ⟨t,i,combineHere p (t i) (v i),delivered v b i p⟩

def charged (r : Relay I K) : Relay I K :=
  { r with packet := times (r.data r.holder) r.packet }

/-- This test does not consult a prior holder, a role assignment,
a list of available edges, or an outside normalization pulse. -/
def accepts (t : Stock I K) (v : Values I) (i j : I) :=
  let p := fromValue (v i) (t i) (t j)
  0 < p.x * p.y

def contact (t : Stock I K) (v : Values I) (i j : I) : Option (Relay I K) :=
  let p := fromValue (v i) (t i) (t j)
  if 0 < p.x * p.y then some (arrive t i j v p) else none

omit [DecidableEq I] in
theorem test (s : Stock I K) (v : Values I) (i j : I) :
    accepts s v i j ↔ v i ≠ 0 ∧ 0 < gain (s i) (s j) := by
  dsimp only [accepts]
  rw [driven,(trace _ _).1]
  change 0 < v i * 1 * (v i * gain (s i) (s j)) ↔ _
  rw [mul_one,← mul_assoc]
  by_cases eq : v i = 0
  · simp [eq]
  rw [mul_pos_iff_of_pos_left (mul_self_pos.mpr eq),and_iff_right eq]

/-- Failed initial proposals keep the source in place with no packet. -/
def starts (s : Stock I K) (b i : I) (v : Values I) :=
  (contact s v b i).getD ⟨s,b,⟨0,fun _ => 0,0⟩,v⟩

theorem unstarted (s : Stock I K) (b i : I) (v : Values I) (zero : v b = 0) :
    contact s v b i = none ∧
    starts s b i v = ⟨s,b,⟨0,fun _ => 0,0⟩,v⟩ := by
  have off : ¬ accepts s v b i := fun hit => ((test ..).mp hit).1 zero
  dsimp only [accepts] at off
  simp only [starts,contact,if_neg off,Option.getD_none,and_self]

def attempt (r : Relay I K) (i : I) : Relay I K :=
  let t := r.stock
  let b := r.holder
  let u := recoverHere (t b) r.packet
  let q := sample (t i) (prepare u r.packet)
  if 0 < q.x * q.y then arrive t b i r.data ((push u)⁻¹ q)
  else ⟨t,b,undo u ((sample (t i))⁻¹ q),r.data⟩

variable {t : Stock I K} {b i : I} {v : Values I}

theorem renew_eq (n : ℤ) (ne : n ≠ 0) :
    renew t b i (times n (during (t b) (t i))) = step t b i := by
  rw [(trace _ _).1]
  have eq : resolve (total (scale n (t b)) (scale (n*1) (t i))) (t b) = back (t b) (t i) := by
    rw [mul_one,zeroPattern n ne,back,(trace _ _).1]
  funext j
  simp only [renew,times,eq,step]
  by_cases a : j = b
  · rw [if_pos a,if_pos a]
  by_cases d : j = i
  · rw [if_neg a,if_neg a,if_pos d,if_pos d]
    funext k; rw [(compute _ _ k).2];simp [total,shift]
  · simp [a,d]

theorem delivered_eq (on : Ready t b i) (v : Values I) :
    delivered v b i (times (v b) (during (t b) (t i))) = pass t v b i := by
  have e := passes_unit v on.1 on.2.1
  funext j
  by_cases a : j = b
  · subst j; rw [e.1];simp [delivered]
  by_cases u : j = i
  · subst j; rw [e.2,(trace _ _).1];simp [delivered,a,times]
  · simp [pass,effect,delivered,a,u]

theorem arrival (on : Ready t b i) (nz : v b ≠ 0) :
    arrive t b i v (times (v b) (during (t b) (t i))) = charged (landed t b i v) := by
  have atEnd : combineHere (times (v b) (during (t b) (t i)))
      (step t b i i) (v i) = times (v i + v b) (during (t b) (t i)) := by
    rw [combineHere,target _ on.1,oldBoth on.2.2 nz,driven,added,add_comm]
  simp only [arrive,delivered_eq on,renew_eq _ nz,atEnd,charged,landed,(passes_unit v on.1 on.2.1).2]

theorem first (on : Ready t b i) (nz : v b ≠ 0) :
    starts t b i v = charged (landed t b i v) := by
  have hit : accepts t v b i := (test ..).mpr ⟨nz,by rw [on.2.1];decide⟩
  dsimp only [accepts] at hit
  simp only [starts,contact,if_pos hit,Option.getD_some]
  rw [driven,arrival on nz]

theorem refused (r : Relay I K) (i : I)
    (off : let u := recoverHere (r.stock r.holder) r.packet
           let q := sample (r.stock i) (prepare u r.packet)
           ¬ 0 < q.x * q.y) : attempt r i = r := by
  have reset (p : Packet K) : (sample (r.stock i))⁻¹ (sample (r.stock i) p) = p :=
    (sample (r.stock i)).left_inv p
  simp only [attempt,if_neg off,reset,restore]

theorem empty (r : Relay I K) (i : I) (zero : r.data r.holder = 0) :
    attempt (charged r) i = charged r := by
  apply refused
  dsimp only
  change ¬ 0 < (r.data r.holder * r.packet.x) * _
  simp [zero]

end Division.Return.Amount
