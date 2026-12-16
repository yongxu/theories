import HalfWord
import WenBridges.ExactSummaryIffFibers

/-!
# Retiring a forecast while preserving a later decision

A dormant word currently acts as zero. A future reader may price a fresh
sign and may also have to say how its sign changes the optimal prediction
elsewhere. Use the same three-model prior, conditional independence and
signed squared loss as PaidQuestions. The two tasks have different exact
quotients even when every inquiry price is available.
-/
namespace Recall
open PaidQuestions Dao.Core.Observation
open WenBridges.ExactSummaryIffFibers (daoFromWen)
noncomputable section

variable {X W : Type}
abbrev Word (X : Type) := X → Setting

def now (_ : Word X) (_ : X) : ℝ := 0

def bill (p : X × X) (f : Word X) :=
  Worth.value prior (mean (f p.1).val) (mean (f p.2).val)

def quote (c : (X × X) × ℝ) (f : Word X) :=
  0 ≤ c.2 ∧ c.2 < bill c.1 f

def answer (p : X × X) (y : Bool) (f : Word X) :=
  Worth.answer (first (f p.1).val y) (mean (f p.2).val)

def check (c : (X × X) × Bool × ℝ) (f : Word X) :=
  answer c.1 c.2.1 f = c.2.2

def size (f : Word X) (x : X) := |(f x).val|
def link (f : Word X) (p : X × X) := (f p.1).val * (f p.2).val

def Oriented (f g : Word X) :=
  (∀ x, (f x).val = (g x).val) ∨ (∀ x, (f x).val = -(g x).val)

theorem retired (f g : Word X) : now f = now g := rfl

theorem price (p : X × X) (f : Word X) :
    bill p f = ((32/75) * size f p.1 * size f p.2)^2 := by
  rw [bill, ideal, size, size]
  simp only [mul_pow, sq_abs]

theorem reconstruction (p : X × X) (y : Bool) (f : Word X) :
    answer p y f = (32/75) * side y * link f p := by
  rw [answer, posteriorMean, link]
  ring

/-- Include diagonal questions: a new read and a fresh target can have the
same setting. Both fees used in the converse are nonnegative. -/
theorem pricesIff (f g : Word X) : ContextEq quote f g ↔ size f = size g := by
  constructor
  · intro h
    funext x
    let p : X × X := (x,x)
    have order (a b : Word X) (e : ContextEq quote a b) : bill p a ≤ bill p b := by
      by_contra! lt
      have hb : 0 ≤ bill p b := by rw [price]; exact sq_nonneg _
      exact (lt_irrefl _) (((e (p, bill p b)).mp ⟨hb,lt⟩).2)
    have eq := le_antisymm (order f g h) (order g f (fun c => (h c).symm))
    rw [price, price] at eq
    change ((32/75:ℝ) * size f x * size f x)^2 =
      (32/75 * size g x * size g x)^2 at eq
    have scale : (32/75:ℝ) * size f x * size f x = 32/75 * size g x * size g x := by
      have nonneg (z : ℝ) : 0 ≤ (32/75:ℝ) * z * z := by nlinarith [sq_nonneg z]
      exact (sq_eq_sq₀ (nonneg _) (nonneg _)).mp eq
    exact (sq_eq_sq₀ (show 0 ≤ size f x from abs_nonneg _)
      (show 0 ≤ size g x from abs_nonneg _)).mp (by nlinarith only [scale])
  · intro same c
    simp only [quote, price, same]

/-- Global reversal is immaterial. Reversing different places independently
can change the answer. No inhabited input or distinguished anchor is assumed. -/
theorem linksIff (f g : Word X) : link f = link g ↔ Oriented f g := by
  constructor
  · intro equality
    have h (x y : X) : (f x).val * (f y).val = (g x).val * (g y).val :=
      congrFun equality (x,y)
    by_cases all : ∀ x, (f x).val = (g x).val
    · exact .inl all
    right
    push Not at all
    obtain ⟨x,ne⟩ := all
    have eq : (f x).val = -(g x).val := by
      have z : ((f x).val - (g x).val) * ((f x).val + (g x).val) = 0 := by
        nlinarith only [h x x]
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne))
    have nz : (g x).val ≠ 0 := by
      intro e
      exact ne (by rw [eq, e, neg_zero])
    intro y
    apply mul_left_cancel₀ nz
    have hy := h x y
    rw [eq] at hy
    linarith only [hy]
  · rintro (same|opp)
    · funext p
      simp only [link,same]
    · funext p
      simp only [link,opp,neg_mul_neg]

theorem answersIff (f g : Word X) : ContextEq check f g ↔ link f = link g := by
  constructor
  · intro h
    funext p
    have e : answer p true f = answer p true g :=
      (h (p,true,answer p true g)).mpr rfl
    rw [reconstruction,reconstruction] at e
    norm_num [side] at e
    linarith
  · intro same c
    simp only [check, reconstruction,same]

theorem pricingMemory (record : Word X → W) :
    ExactSummary quote record ↔
      ∀ f g, record f = record g → size f = size g := by
  refine (daoFromWen _ _ _ quote record).trans ?_
  simp only [pricesIff]

theorem readingMemory (record : Word X → W) :
    ExactSummary check record ↔
      ∀ f g, record f = record g → Oriented f g := by
  refine (daoFromWen _ _ _ check record).trans ?_
  simp only [answersIff,linksIff]

theorem answersCoverPrices (record : Word X → W) (h : ExactSummary check record) :
    ExactSummary quote record := by
  apply (pricingMemory _).mpr
  intro f g e
  funext x
  rcases (readingMemory record).mp h f g e with a|b
  · simp only [size,a]
  · simp only [size,b,abs_neg]

/-- Storing the products is sufficient without any choice of a representative. -/
theorem useLink :
    Response.Shared (fun _ : Word X => True) link
      (fun f (out : X × X → Bool → ℝ) => ∀ p y, out p y = answer p y f) := by
  exact ⟨fun k p y => 32/75 * side y * k p,
    fun f _ p y => (reconstruction p y f).symm⟩

def line : Word Setting := id
def fold (x : Setting) : Setting :=
  ⟨|x.val|, by
    obtain ⟨lo,hi⟩ := x.property
    exact ⟨le_trans (by norm_num) (abs_nonneg _), abs_le.mpr ⟨lo, hi⟩⟩⟩

def minus : Setting := ⟨-1, by norm_num⟩
def cross : Setting × Setting := (full,minus)

/-- Even every pair price, at every fee, is insufficient. -/
theorem samePrices :
    ContextEq quote line fold ∧
    answer cross true line = -(32/75) ∧ answer cross true fold = 32/75 := by
  refine ⟨(pricesIff ..).mpr ?_,?_,?_⟩
  · funext x
    simp [size, line, fold]
  · norm_num [reconstruction, side, link, cross, line, full, minus]
  · norm_num [reconstruction, side, link, cross, fold, full, minus]

theorem pricesLose :
    ExactSummary quote (@size Setting) ∧ ¬ ExactSummary check (@size Setting) := by
  refine ⟨(pricingMemory _).mpr fun _ _ eq => eq, ?_⟩
  intro h
  have same := (pricesIff _ _).mp samePrices.1
  have h' := (daoFromWen _ _ _ check (@size Setting)).mp h line fold same
  have bad : answer cross true line = answer cross true fold :=
    (h' (cross,true,answer cross true fold)).mpr rfl
  rw [samePrices.2.1, samePrices.2.2] at bad
  norm_num at bad

/-- Holding the read and all prices fixed, the two answers have equal
magnitude and opposite sign. Any action based on this information alone
cannot beat abstention on their equally weighted mixture. -/
theorem sharedCeiling (p : ℝ) :
    let a := answer cross true line
    let b := answer cross true fold
    (a-0)^2 - (a-p)^2 + ((b-0)^2 - (b-p)^2) ≤ 0 := by
  dsimp only
  rw [samePrices.2.1, samePrices.2.2]
  have bound := (Residual.pair_ceiling (-(32/75):ℝ) (32/75)
    (fun z => (-(32/75)-z)^2) (fun z => (32/75-z)^2)
    (fun _ _ => rfl) (fun _ _ => rfl) p).1
  norm_num at bound ⊢
  exact bound

/-- With the relation restored, two opposite half-size deliveries both help. -/
theorem restored :
    (2*answer cross true line*(-1/2)-(-1/2)^2 = 53/300) ∧
    (2*answer cross true fold*(1/2)-(1/2)^2 = 53/300) := by
  rw [samePrices.2.1,samePrices.2.2]
  norm_num

end
-- The exactness step in these consequences must come from the actual
-- exported Wen law. The analytic characterizations are supplied here.
open Lean in
run_cmd do
  let env ← getEnv
  for n in [``pricingMemory, ``readingMemory, ``answersCoverPrices, ``pricesLose] do
    let deps := WenBridges.Guard.reach env n
    unless deps.contains ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers do
      throwError "{n} omitted the exported Wen law"
    if deps.contains ``Dao.Core.Observation.exactSummaryIffFibers then
      throwError "{n} substituted the Dao proof"

#print axioms retired
#print axioms price
#print axioms reconstruction
#print axioms pricesIff
#print axioms linksIff
#print axioms answersIff
#print axioms pricingMemory
#print axioms readingMemory
#print axioms answersCoverPrices
#print axioms useLink
#print axioms samePrices
#print axioms pricesLose
#print axioms sharedCeiling
#print axioms restored
end Recall
