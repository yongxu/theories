import AlgebraicCancellation.ArithmeticCircuits
import AlgebraicCancellation.SignImpossibilityAndLowerBounds
import AlgebraicCancellation.BosonSamplingPermanent
import AlgebraicCancellation.AlgebraicBooleanFirewall

/-! Finite benchmark observations and the unbounded quantifiers in polynomial size.

**Boundary & Scope Note (Toy / Abstract Benchmark Encoding):**
`PolynomialSize`, `benchmarkPrefix`, and `AlgebraicBenchmark` encode abstract gate-count
profiles `ℕ → ℕ` and an abstract set `witnessed : Set Family`; linking them to actual
Valiant `VP` vs `VNP` circuit-size minima is external to this module. In particular,
`finite_benchmark_prefix_cannot_certify_vp_ne_vnp` instantiates `Unit` with `witnessed := Set.univ`
so that `w.vp = w.vnp ↔ PolynomialSize s`, establishing a finite-prefix firewall on that toy
model rather than proving or refuting Valiant's `VP ≠ VNP`. -/
namespace AlgebraicCancellation

/-- In the benchmark model a profile records the required number of arithmetic gates by
input dimension. Its interpretation as exact circuit minima for a VNP family is external. -/
def PolynomialSize (s : ℕ → ℕ) : Prop := ∃ a d : ℕ, ∀ n, s n ≤ a * (n+1)^d

def benchmarkPrefix (t : ℕ) (s : ℕ → ℕ) : Fin t → ℕ := fun i => s i.val

/-- Every observed prefix extends both to a polynomially bounded and to a superpolynomial
profile. The prefix projection therefore leaves polynomial boundedness of a model profile undetermined. -/
theorem finite_prefix_cannot_classify_superpolynomial_size (t : ℕ) (sample : Fin t → ℕ)
    (cert : (Fin t → ℕ) → Prop) :
    ¬ ((∀ s, benchmarkPrefix t s = sample → ¬ PolynomialSize s → cert (benchmarkPrefix t s)) ∧
       (∀ s, benchmarkPrefix t s = sample → cert (benchmarkPrefix t s) → ¬ PolynomialSize s)) := by
  let easy (n : ℕ) := if h : n < t then sample ⟨n, h⟩ else 0
  let hard (n : ℕ) := if h : n < t then sample ⟨n, h⟩ else (n+1)^(n+1)
  have he : benchmarkPrefix t easy = sample := by funext i; simp [benchmarkPrefix, easy, i.isLt]
  have hh : benchmarkPrefix t hard = sample := by funext i; simp [benchmarkPrefix, hard, i.isLt]
  have poly : PolynomialSize easy := by
    refine ⟨∑ i, sample i, 0, fun n => ?_⟩
    by_cases h : n < t
    · simpa [easy, h] using Finset.single_le_sum (f := sample) (fun i _ => Nat.zero_le (sample i))
        (Finset.mem_univ (⟨n,h⟩ : Fin t))
    · simp [easy, h]
  have super : ¬ PolynomialSize hard := by
    rintro ⟨a, d, bound⟩
    let n := t + a + d + 1
    have hn : ¬ n < t := by dsimp [n]; omega
    have bigger : a * (n+1)^d < (n+1)^(d+1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_lt_mul_of_pos_left (by dsimp [n]; omega) (by positivity)
    have atN := bound n
    simp only [hard, dif_neg hn] at atN
    exact bigger.not_ge ((Nat.pow_le_pow_right (by omega : 0 < n+1) (by dsimp [n]; omega)).trans atN)
  let domain := {s : ℕ → ℕ // benchmarkPrefix t s = sample}
  let read (x : domain) := benchmarkPrefix t x.val
  have imposs := (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b : domain => read a = read b) (TailProp := fun a => ¬ PolynomialSize a.val)
    (u₁ := ⟨hard, hh⟩) (u₂ := ⟨easy, he⟩) (hh.trans he.symm) super (fun h => h poly)
    (fun a => cert (read a)) (fun _ ha _ e => Eq.subst (motive := cert) e ha)).2.2
  exact fun ⟨complete, sound⟩ => imposs
    ⟨fun x => complete x.val x.property, fun x => sound x.val x.property⟩

/-- Toy/abstract benchmark wrapper pairing gate-size profiles `minimumSize : Family → ℕ → ℕ`
with an arbitrary set `witnessed : Set Family`. Calling its subsets `vp` and `vnp` is a
formal label only; nothing in this structure enforces Valiant's `VP`/`VNP` circuit semantics. -/
structure AlgebraicBenchmark (Family : Type*) where
  minimumSize : Family → ℕ → ℕ
  witnessed : Set Family

def AlgebraicBenchmark.vp {Family : Type*} (w : AlgebraicBenchmark Family) : Set Family :=
  {f | PolynomialSize (w.minimumSize f)}

def AlgebraicBenchmark.vnp {Family : Type*} (w : AlgebraicBenchmark Family) : Set Family :=
  w.vp ∪ w.witnessed

/-- In the one-family (`Unit`) benchmark, choosing `model s := ⟨fun _ => s, Set.univ⟩` sets
`witnessed := Set.univ`, forcing `w.vp = w.vnp ↔ PolynomialSize s` and reducing the claim
to `finite_prefix_cannot_classify_superpolynomial_size`. Thus this is a finite-prefix firewall
over a toy `Unit` carrier with `witnessed := Set.univ`, not a certificate or separation for
actual algebraic complexity classes. -/
theorem finite_benchmark_prefix_cannot_certify_vp_ne_vnp (t : ℕ) (sample : Fin t → ℕ)
    (cert : (Fin t → ℕ) → Prop) :
    ¬ ((∀ w : AlgebraicBenchmark Unit, benchmarkPrefix t (w.minimumSize ()) = sample →
          w.vp ≠ w.vnp → cert sample) ∧
       (∀ w : AlgebraicBenchmark Unit, benchmarkPrefix t (w.minimumSize ()) = sample →
          cert sample → w.vp ≠ w.vnp)) := by
  let model (s : ℕ → ℕ) : AlgebraicBenchmark Unit :=
    ⟨fun _ => s, Set.univ⟩
  have eqv (s : ℕ → ℕ) : (model s).vp = (model s).vnp ↔ PolynomialSize s := by
    constructor
    · intro eqn
      have mem : () ∈ (model s).vp := eqn.symm ▸ (show () ∈ (model s).vnp from Or.inr (Set.mem_univ ()))
      exact mem
    · intro h
      ext u
      exact ⟨fun hp => Or.inl hp, fun _ => h⟩
  rintro ⟨complete, sound⟩
  apply finite_prefix_cannot_classify_superpolynomial_size t sample cert
  constructor
  · intro s hs super
    rw [hs]
    exact complete (model s) hs (fun e => super ((eqv s).mp e))
  · intro s hs accepted poly
    exact sound (model s) hs (hs ▸ accepted) ((eqv s).mpr poly)

end AlgebraicCancellation
