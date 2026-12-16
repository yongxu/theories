import AllComparisons

/-!
Preserve the distinction between raw values and differences.
A change of origin is allowed on all raw values at once; it must
not be added to the outputs of a same-level comparison.
-/
set_option autoImplicit false
namespace JointDecision.Field.Currents.Relative
open Intrinsic.Formation

abbrev Value := Bool × ℤ

def raw (f : Bool → ℤ) (i : Bool) : Value := (true,f i)
def available (U : ℤ → Prop) (v : Bool → Value) := ∃ f, supply U f ∧ v = raw f

def law : Law Port Value := fun r f z =>
  (f true).1 = (f false).1 ∧ z.1 = false ∧ rule r (fun i => (f i).2) z.2

def accurate (U : ℤ → Prop) :=
  ∀ (M : Type) (D : Diagram (NamedPorts Port Bool) M), WellFounded D.Earlier →
    (MayFeed law (recombine (available U)) D ↔ MayFeed law (available U) D)

variable {U : ℤ → Prop} {f g : Bool → ℤ} {x y m n : ℤ}

theorem product (ok : ∃ x, U x) (v : Bool → Value) :
    recombine (available U) v ↔ ∃ z, v = raw z := by
  constructor
  · intro h
    refine ⟨fun i => (v i).2,?_⟩
    funext i
    obtain ⟨_,⟨f,_,rfl⟩,e⟩ := h i
    have flag : (v i).1 = true := congrArg Prod.fst e.symm
    exact Prod.ext flag rfl
  · rintro ⟨z,rfl⟩ i
    obtain ⟨w,h,e⟩ := apart ok z i
    exact ⟨_,⟨_,h,rfl⟩,Prod.ext rfl e⟩

def aligned (m n c : ℤ) (x y : Value) :=
  x.1 = y.1 ∧ m*x.2 = n*y.2 + if x.1 then c else 0

theorem sameSide (a : 0 < m) (b : 0 < n) (e : m*x = n*y) (r : Result) :
    shows r x → shows r y := by
  cases r with
  | left =>
    intro hit
    have pos : 0 < n*y := e ▸ mul_pos a (show 0 < x from hit)
    exact pos_of_mul_pos_right pos b.le
  | right =>
    intro hit
    have neg : n*y < 0 := e ▸ mul_neg_of_pos_of_neg a (show x < 0 from hit)
    exact neg_of_mul_neg_right neg b.le
  | still =>
    intro hit;change x = 0 at hit
    rw [hit,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left b.ne'

theorem changeOrigin (a : 0 < m) (b : 0 < n) (c : ℤ) :
    Simulates law law (aligned m n c) := by
  rintro r f g v ⟨type,output,eq,test⟩ h
  have kind := (h true).1.symm.trans (type.trans (h false).1)
  let y := (g true).2 - (g false).2
  have value : m * v.2 = n * y := by
    rw [eq,net,mul_sub,(h true).2,(h false).2,type]
    unfold y
    ring
  refine ⟨(false,y),⟨kind,rfl,rfl,sameSide a b value r test⟩,output,?_⟩
  simp only [output,Bool.false_eq_true,if_false,add_zero,value]

theorem identify {B : Value → Value → Prop} (h : Simulates law law B)
    (v : ∀ i, B (raw f i) (raw g i)) (r : Result) (sign : shows r (net f)) :
    shows r (net g) := by
  obtain ⟨w,⟨_,_,e,out⟩,_⟩ :=
    h r (raw f) (raw g) (false,net f) ⟨rfl,rfl,rfl,sign⟩ v
  rw [show net g = w.2 from e.symm]
  exact out

theorem relates (r : Result) (hx : shows r x) (hy : shows r y) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ m*x = n*y := by
  cases r with
  | left => exact ⟨y,x,hy,hx,mul_comm _ _⟩
  | still => exact ⟨1,1,by decide,by decide,by rw [show x = 0 from hx,show y = 0 from hy]⟩
  | right =>
    exact ⟨-y,-x,neg_pos.mpr hy,neg_pos.mpr hx,by ring⟩

/-- Affine freedom at the raw ports, linear rescaling thereafter.
One sign-preserving choice of replacement works for all diagrams. -/
theorem relativeIff (ok : ∃ x, U x) : accurate U ↔ oneUse U := by
  rw [justOnce ok,accurate,forget_iff law _ (Or.inl ⟨true⟩)]
  constructor
  · intro h r
    have test : ∃ z, shows r (net z) := by
      cases r
      · exact ⟨inputs 1 0,by change (0 : ℤ) < 1-0; decide⟩
      · exact ⟨inputs 0 0,rfl⟩
      · exact ⟨inputs 0 1,by change (0 : ℤ) - 1 < 0;decide⟩
    obtain ⟨z,sign⟩ := test
    obtain ⟨_,⟨g,real,rfl⟩,_,sim,rel⟩ := h _ ((product ok _).mpr ⟨z,rfl⟩)
    exact ⟨_,(source ..).mp real,identify sim rel r sign⟩
  · intro all v hv
    obtain ⟨f,rfl⟩ := (product ok _).mp hv
    obtain ⟨r,test⟩ := someResult (net f)
    obtain ⟨d,present,side⟩ := all r
    obtain ⟨m,n,a,b,e⟩ := relates r test side
    let g := inputs d 0
    have diff : net g = d := sub_zero _
    have actual : supply U g := (source ..).mpr (diff.symm ▸ present)
    refine ⟨_,⟨g,actual,rfl⟩,_,changeOrigin a b (m*f false - n*g false),?_⟩
    rw [← diff,net,net,mul_sub,mul_sub] at e
    rintro (_|_) <;> simp [raw,aligned]
    omega

end JointDecision.Field.Currents.Relative
