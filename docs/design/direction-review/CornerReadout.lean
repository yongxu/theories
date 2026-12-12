import CornerBound

/-!
# Measurements that reach the two scalar bounds

Rotate e and b and then split the second axis against c. The unused
fourth direction is included in the centre outcome. For comparison,
combine both endpoint outcomes into a single "same" answer.
-/

namespace CornerReadout

open NoisyTrials StoredMeasurement CarrierFrame CornerBound
open scoped ComplexOrder
noncomputable section

def project (v : Vec) : Operator := Matrix.vecMulVec (cast v) (star (cast v))

theorem projectPos (v : Vec) : (project v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem projectEntry (v : Vec) (i j : Word) :
    project v i j = ((v i * v j : ℝ) : ℂ) := by
  simp [project,Matrix.vecMulVec,StoredMeasurement.cast]

theorem projectValue (x v : Vec) : bil (project x) v v = (bil 1 x v)^2 := by
  rw [identity,sq,Finset.sum_mul]
  unfold bil
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [projectEntry,Complex.ofReal_re]
  ring

def side (F : Frame) (z : ℝ) := mix F.e F.b z (y z)
def normal (F : Frame) (z : ℝ) := mix F.e F.b (y z) (-z)
def high (F : Frame) (z : ℝ) := mix (side F z) F.c r r
def low (F : Frame) (z : ℝ) := mix (side F z) F.c r (-r)

variable {z : ℝ}

theorem axesFull (F : Frame) (h : z ∈ Set.Icc (0:ℝ) 1) :
    project (high F z) + project (low F z) +
    (project (normal F z) + project F.f) = 1 := by
  have pair (u v : Vec) (i j : Word) :
      mix u v r r i * mix u v r r j + mix u v r (-r) i * mix u v r (-r) j =
        u i*u j + v i*v j := by
    unfold mix
    linear_combination 2*(u i*u j+v i*v j)*half
  have angle (i j : Word) :
      side F z i * side F z j + normal F z i * normal F z j =
        F.e i*F.e j + F.b i*F.b j := by
    unfold side normal mix
    linear_combination (F.e i*F.e j+F.b i*F.b j)*unit h
  ext i j
  simp only [Matrix.add_apply,projectEntry,← Complex.ofReal_add,high,low,pair]
  have real := angle i j
  have l := F.full i j
  rw [Matrix.one_apply]
  split <;> rename_i eq
  · rw [if_pos eq] at l
    rw [← Complex.ofReal_one]
    exact congrArg Complex.ofReal (by linarith only [real,l])
  · rw [if_neg eq] at l
    rw [← Complex.ofReal_zero]
    exact congrArg Complex.ofReal (by linarith only [real,l])

structure Three where
  X : Operator
  P : Operator
  N : Operator
  posX : X.PosSemidef
  posP : P.PosSemidef
  posN : N.PosSemidef
  full : P+N+X=1

def sample (F : Frame) (h : z ∈ Set.Icc (0:ℝ) 1) : Three where
  X := project (normal F z) + project F.f
  P := project (high F z)
  N := project (low F z)
  posX := (projectPos _).add (projectPos _)
  posP := projectPos _
  posN := projectPos _
  full := axesFull F h

def Three.asNames (M : Three) : POVM (Option Bool) where
  effect i := match i with
    | none => M.X
    | some true => M.P
    | some false => M.N
  positive i := by
    match i with
    | none => exact M.posX
    | some true => exact M.posP
    | some false => exact M.posN
  total := by
    rw [Fintype.sum_option,Fintype.sum_bool]
    exact (add_comm _ _).trans M.full

def Three.asAnswers (M : Three) : POVM Bool where
  effect i := if i then M.P+M.N else M.X
  positive i := by cases i; exact M.posX; exact M.posP.add M.posN
  total := by rw [Fintype.sum_bool]; exact M.full

theorem centre (F : Frame) (h : z ∈ Set.Icc (0:ℝ) 1) :
    bil (sample F h).X F.e F.e = 1-z^2 := by
  have tot := CarrierFrame.add ((sample F h).P + (sample F h).N) (sample F h).X F.e F.e
  rw [(sample F h).full,F.ee,CarrierFrame.add] at tot
  have be := (symmetric Matrix.PosSemidef.one F.b F.e).trans F.eb
  have ce := (symmetric Matrix.PosSemidef.one F.c F.e).trans F.ec
  simp only [sample,projectValue,high,low,side,left,be,ce,F.ee] at tot ⊢
  linear_combination -tot - 2*z^2*half

theorem projections (F : Frame) (h : z ∈ Set.Icc (0:ℝ) 1) (s d : ℝ) :
    let p := plus F s d
    let n := minus F s d
    let a := (radial s d z + d)^2/2
    let b := (radial s d z - d)^2/2
    bil (sample F h).P p p = a ∧ bil (sample F h).N n n = a ∧
    bil (sample F h).N p p = b ∧ bil (sample F h).P n n = b := by
  have be := (symmetric Matrix.PosSemidef.one F.b F.e).trans F.eb
  have ce := (symmetric Matrix.PosSemidef.one F.c F.e).trans F.ec
  have cb := (symmetric Matrix.PosSemidef.one F.c F.b).trans F.bc
  dsimp only
  simp only [sample,projectValue]
  simp only [plus,minus,high,low,side,mid,left,right,
    be,ce,cb,F.ee,F.bb,F.cc,F.eb,F.ec,F.bc,radial]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (s*z+d*y z+d)^2*half
  · linear_combination (s*z+d*y z+d)^2*half
  · linear_combination (s*z+d*y z-d)^2*half
  · linear_combination (s*z+d*y z-d)^2*half

theorem reaches (F : Frame) (h : z ∈ Set.Icc (0:ℝ) 1) (s d : ℝ) :
    let M := sample F h
    let p := plus F s d
    let n := minus F s d
    (bil M.X F.e F.e + bil M.P p p + bil M.N n n)/4 = name s d z ∧
    (2*bil M.X F.e F.e + bil (M.P + M.N) p p + bil (M.P + M.N) n n)/4 =
      agree s d z := by
  obtain ⟨p,n,v,w⟩ := projections F h s d
  dsimp only
  rw [centre,CarrierFrame.add,CarrierFrame.add,p,n,v,w]
  unfold name agree
  constructor <;> ring

#print axioms projectValue
#print axioms axesFull
#print axioms Three.asNames
#print axioms Three.asAnswers
#print axioms reaches

end
end CornerReadout
