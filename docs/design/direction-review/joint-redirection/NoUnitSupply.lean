import OneAtATime

/-!
The carried reading itself drives the pulse, with either sign.
No normalization, division or replacement unit pulse is supplied.
The new coupling is linear superposition of two packets on the
same pair. The second packet is driven by the local reading.
-/
set_option autoImplicit false
namespace Division.Return.Amount
variable {I K : Type} [Fintype K]

def times (n : ℤ) (p : Packet K) : Packet K := ⟨n*p.x,scale n p.w,n*p.y⟩
def sumPacket (p q : Packet K) : Packet K := ⟨p.x+q.x,total p.w q.w,p.y+q.y⟩
def fromValue (n : ℤ) (x y : Row K) := sample y (push x ⟨n,fun _ => 0,0⟩)

omit [Fintype K] in
theorem added (m n : ℤ) (p : Packet K) :
    sumPacket (times m p) (times n p) = times (m+n) p := by
  simp only [sumPacket,times,add_mul]
  congr 1
  funext k
  simp [total,shift,scale,add_mul]

omit [Fintype K] in
theorem pushLinear (n : ℤ) (x : Row K) (p : Packet K) :
    push x (times n p) = times n (push x p) := by
  change Packet.mk (n*p.x) (fun k => n*p.w k + n*p.x*x k) (n*p.y) =
    Packet.mk (n*p.x) (fun k => n*(p.w k + p.x*x k)) (n*p.y)
  congr 1;funext k;ring

omit [Fintype K] in
theorem unpushLinear (n : ℤ) (x : Row K) (p : Packet K) :
    (push x)⁻¹ (times n p) = times n ((push x)⁻¹ p) := by
  change Packet.mk (n*p.x) (fun k => n*p.w k - n*p.x*x k) (n*p.y) =
    Packet.mk (n*p.x) (fun k => n*(p.w k - p.x*x k)) (n*p.y)
  congr 1;funext k;ring

theorem sampleLinear (n : ℤ) (x : Row K) (p : Packet K) :
    sample x (times n p) = times n (sample x p) := by
  change Packet.mk (n*p.x) (scale n p.w) (n*p.y + gain (scale n p.w) x) =
    Packet.mk (n*p.x) (scale n p.w) (n*(p.y + gain p.w x))
  rw [scale_gain,mul_add]

theorem driven (n : ℤ) (x y : Row K) : fromValue n x y = times n (during x y) := by
  have e : (Packet.mk n (fun _ => 0) 0 : Packet K) = times n (input K) := by
    simp [times,input]; funext k; simp [scale]
  rw [fromValue,e,pushLinear,sampleLinear]; rfl

theorem prepareLinear (n : ℤ) (x : Row K) (p : Packet K) :
    prepare x (times n p) = times n (prepare x p) := by
  rw [prepare,sampleLinear,unpushLinear];rfl

omit [Fintype K] in
/-- Keep only the zero pattern of the scaled sum. -/
theorem zeroPattern (n : ℤ) (ne : n ≠ 0) (x y z : Row K) :
    resolve (total (scale n x) (scale n y)) z = resolve (total x y) z := by
  funext k
  simp [resolve,total,shift,scale,← mul_add,ne]

/-- At the holder. Match cancelled coordinates using the local row
with opposite sign. This also makes sense on an empty packet. -/
def recoverHere (z : Row K) (p : Packet K) :=
  resolve (total (scale p.x z) p.w) (scale (-1) z)

theorem found {x y : Row K} (g : gain x y = 1) (one : size y = 1)
    {n : ℤ} (ne : n ≠ 0) :
    recoverHere (forth x y) (times n (during x y)) = back x y := by
  rw [recoverHere,(trace x y).1]
  change resolve (total (scale (n*1) (forth x y)) (scale n x)) _ = _
  rw [mul_one,zeroPattern n ne,(returns one g).2]
  funext k
  rw [(compute x y k).1]
  simp only [resolve,total,shift,scale]
  split <;> split <;> omega

/-- The only inputs are the arriving packet and the new receiver
row. Test whether the old source is silent, agrees with that row
or points in the opposite direction, one coordinate at a time. -/
def separateAt (n w z : ℤ) : ℤ × ℤ :=
  if w = 0 then (0,z) else if w = n*z then (z,0) else (-z,z)

def recall (p : Packet K) (z : Row K) : Row K × Row K :=
  let pair := fun k => separateAt p.x (p.w k) (z k)
  (fun k => (pair k).1, fun k => (pair k).2)

theorem oldAt {x y n : ℤ} (ne : n ≠ 0) (ok : x = 0 ∨ y = 0 ∨ x+y = 0) :
    separateAt n (n*x) (x+y - (if x+y = 0 then x else 0)) = (x,y) := by
  by_cases zero : x = 0
  · simp [separateAt,zero]
  have live := mul_ne_zero ne zero
  rcases ok.resolve_left zero with e|e
  · simp [separateAt,e,live,zero]
  · have opp : y = -x := by omega
    have d : n*x ≠ -(n*x) := by omega
    simp [separateAt,opp,live,d]

theorem oldBoth {x y : Row K} (ok : Compatible x y) {n : ℤ} (ne : n ≠ 0) :
    recall (times n (during x y)) (forth x y) = (x,y) := by
  rw [(trace x y).1]
  have atK (k : K) : separateAt (n*1) (scale n x k) (forth x y k) = (x k,y k) := by
    rw [mul_one,(compute _ _ k).2,(compute _ _ k).1]
    exact oldAt ne (ok k)
  exact Prod.ext (funext fun k => congrArg Prod.fst (atK k))
    (funext fun k => congrArg Prod.snd (atK k))

end Division.Return.Amount
