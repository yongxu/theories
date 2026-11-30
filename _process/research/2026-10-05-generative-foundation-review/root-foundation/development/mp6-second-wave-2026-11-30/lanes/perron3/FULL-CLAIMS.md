# MP6 perron3 · Whole claims for the two landed records

## MP2 · Settling and the spectral gap

`every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root`

**Old statement**

Where a real square matrix has a positive eigenvector v at ρ > 0 and its division by v has every entry at least δ, every complex eigenvalue other than ρ has modulus at most (1 − nδ)ρ, and, where δ > 0, the ratios of its powers to ρ^t v settle at the rate (1 − nδ)^t.

**New statement**

Every complex eigenpair Au = λu with u ≠ 0 satisfies either λ = ρ with u a complex multiple of v, or |λ| ≤ (1−nδ)ρ, under the following premises. A is the complexification of a real square matrix M on a finite type of n kinds, v is real and positive, Mv = ρv, ρ > 0, and δ is any real lower bound on all entries Bᵢⱼ = Mᵢⱼvⱼ/(ρvᵢ). On a nonempty index type, if M is entrywise positive and Mv = ρv with v > 0, then ρ > 0 and there exists δ > 0 with δ ≤ Bᵢⱼ for every i,j and 1−nδ < 1. For this same δ, every complex λ and every nonzero complex u with Au = λu satisfy the alternative: either λ = ρ and u is a complex multiple of v, or |λ| ≤ (1−nδ)ρ. Matrix powers below use decidable equality on the index type and natural exponents.

For the same right eigenpair with ρ > 0, B has row sums one. For v > 0 and ρ > 0 alone, (Bᵗ)ᵢⱼ = (Mᵗ)ᵢⱼvⱼ/(ρᵗvᵢ). For every real x, Bᵗ applied to x/v has coordinates Rᵢ(t) = (Mᵗx)ᵢ/(ρᵗvᵢ). On any index type, v > 0, ρ > 0 and entrywise M ≥ 0 give B ≥ 0. If ρ > 0, Mᵢⱼ ≥ μ ≥ 0 and 0 < a ≤ vᵢ ≤ b throughout, every Bᵢⱼ is at least μa/(ρb). For n > 0, v > 0 and ρ > 0, B has a positive lower bound exactly when M has positive entries, in which case the least entry is attained.

On a nonempty index type with decidable equality, if Mv = ρv with v > 0 and ρ > 0, Bᵢⱼ ≥ δ ≥ 0, and real lo ≤ xᵢ/vᵢ ≤ hi throughout, one c in [lo,hi] satisfies |Rᵢ(t)−c| ≤ (1−nδ)ᵗ(hi−lo) for every t and i. If δ > 0, every real x has a common limit across coordinates. Independently, if v > 0, ρ > 0, Mᵀw = ρw for real w with w·v ≠ 0, and all Rᵢ(t) for this x converge to c, then c = (w·x)/(w·v). For M entrywise positive on a nonempty finite type with decidable equality, any positive right eigenvector has a positive left eigenvector at its eigenvalue. Such M admits ρ > 0, positive v,w at that eigenvalue and a lower bound δ > 0 on B such that, for every x,lo,hi with lo ≤ xᵢ/vᵢ ≤ hi throughout, the ratios satisfy the estimate with c = (w·x)/(w·v) and converge to c.

If v > 0, Mv = ρv, ρ > 0, Au = λu, u ≠ 0 and λ ≠ ρ, every lower bound δ on (Mᵏ)ᵢⱼvⱼ/(ρᵏvᵢ) gives |λ|ᵏ ≤ (1−nδ)ρᵏ. If Mᵏ is entrywise positive, one can take its divided matrix’s attained positive minimum and |λ| < ρ. If n > 0, M ≥ 0 and Mᵏ is entrywise positive at k > 0, every complex eigenvalue different from the rate of M acting on real profiles has strictly smaller modulus than that rate.

For v > 0, Mv = ρv, ρ > 0 and Bᵢⱼ ≥ δ > 0, every nonzero complex eigenvector at ρ is a multiple of v. If also w > 0 and Mᵀw = ρw, then for every natural m, including m = 2, (A−ρI)ᵐu = 0 implies u is a complex multiple of v. On a nonempty finite type, v,w > 0 and Mᵀw = ρw alone rule out a real solution of Mu−ρu = v and a complex solution of Au−ρu = v. For entrywise positive M on a nonempty finite type with decidable equality, a given v > 0 with Mv = ρv suffices for all of these conclusions.

For a finite real square matrix P on n kinds with row sums one and Pᵢⱼ ≥ δ, write s = 1−nδ. If lo ≤ fᵢ ≤ hi for a real profile f, every ordered coordinate difference of Pf is at most s(hi−lo), and of Pᵗf at most sᵗ(hi−lo). On a nonempty type nδ ≤ 1, and if |zⱼ−zₗ| ≤ D for all pairs of complex coordinates, all pairwise distances after one step are at most sD. On a nonempty type with decidable equality and δ ≥ 0, some c in [lo,hi] satisfies |(Pᵗf)ᵢ−c| ≤ sᵗ(hi−lo) for every t and i.

For two probability distributions p,q with nonnegative weights summing to one on a finite target Y, total variation equals 1−Σᵧ min(pᵧ,qᵧ). For a kernel from any type to such distributions, a real lower bound δ on every row weight bounds the distance between any two rows by 1−|Y|δ. A nonnegative square P with row sums one on a finite type of n kinds defines a kernel by its rows. If Pᵢⱼ ≥ δ throughout, pushing any two distributions through it gives total variation at most (1−nδ) times their original distance.

**Premises restored in the laws and hypotheses**

- `card_mul_le_one`, `spread_step`, `spread_pow` and `complex_spread_step` distinguish nonemptiness, decidable equality for powers, real coordinate bounds and a bound on every pair of complex coordinates. The spread estimates allow any real lower bound δ.
- `divided_nonneg` uses entrywise nonnegativity. `divided_entry_ge` uses ρ > 0, μ ≥ 0, Mᵢⱼ ≥ μ and 0 < a ≤ vᵢ ≤ b. `divided_rowsum` uses the right eigenvector equation. `divided_pow_apply`, `pow_mulVec_div` and `ratio_eq` need only positive v and ρ for the change of coordinates. `exists_least_entry` and `exists_gap_iff_pos` use a nonempty finite type.
- `stoch_settles` and `settling` require δ ≥ 0 and initial bounds for the uniform error estimate. `settling_tendsto` gives convergence for every real profile when δ > 0. `limit_is_left_ratio` assumes a common limit, Mᵀw = ρw and w·v ≠ 0, with v > 0 and ρ > 0. `exists_left_eigen` starts with a given positive right eigenvector of a positive matrix. `positive_settles` supplies both eigenvectors and a positive bound.
- `eigen_gap` uses Au = λu and u ≠ 0. `positive_gap` and `root_pos_of_pos` derive positivity from positive M and a given positive right eigenvector on a nonempty type. `primitive_gap` and `primitive_strict` use λ ≠ ρ and any natural k, with the lower bound taken on the divided power. `primitive_dominance` uses M ≥ 0 and an entrywise positive power at k > 0 to compare with the rate.
- `root_eigenvectors` uses a positive divided-entry lower bound. `no_chain` and `no_chain_complex` use positive v,w and the left equation on a nonempty type. `root_generalized` and `root_generalized_pow` use both eigenvector equations, ρ > 0 and the positive lower bound. `positive_simple` obtains the conclusions from entrywise positive M and its given positive right eigenvector.
- `tvDist_eq_one_sub_overlap` uses two probability distributions on a finite target. `doeblin_tv` allows any source type. `rowKernel` and `doeblin_push_contracts` use nonnegative rows summing to one, with a lower bound on every entry for the pushforward inequality.

**Validation and next step.** The scope records MP2’s independent read, its completed TR-30E landing and its passed PerronGap package binding. The next step is characteristic-polynomial simplicity for a positive matrix. The exact second-largest modulus, when present, also remains open.

## MP4 · Settling through a positive power

`every-kind-breeding-into-every-kind-in-k-steps-settles-at-every-step`

**Old statement**

For real M ≥ 0 on n > 0 kinds, entrywise M^k > 0 for k > 0 gives positive right and left eigenvectors v,w at ρ > 0. Each (M^t x)_i/(ρ^t v_i) tends to (w·x)/(w·v) within (1−nδ)^⌊t/k⌋ times the spread of x/v, δ the least divided entry of M^k. Every complex generalized eigenvector at ρ lies on ℂv.

**New statement**

The normalized coordinates of every bounded ratio profile converge along the full sequence for a nonnegative real square matrix M on a finite nonempty type of n kinds with decidable equality, provided Mᵏ is entrywise positive for a natural k > 0. There exist ρ > 0 and positive real vectors v,w with Mv = ρv and Mᵀw = ρw. For any given positive right eigenvector v at real ρ, there is a positive left eigenvector at that same ρ. For any positive v,w satisfying both equations, the entries (Mᵏ)ᵢⱼvⱼ/(ρᵏvᵢ) attain a minimum δ > 0. For every real profile x and real lo,hi with lo ≤ xᵢ/vᵢ ≤ hi for all i, put L = (w·x)/(w·v). For every natural t and every i, |(Mᵗx)ᵢ/(ρᵗvᵢ)−L| ≤ (1−nδ)^⌊t/k⌋(hi−lo), and each coordinate ratio converges to L as t tends to infinity.

On the same finite nonempty type with decidable equality, let M be any real square matrix with Mᵏ entrywise positive for some natural k, and let v > 0 satisfy Mv = ρv for real ρ. Writing A for the complexification, every complex vector u with (A−ρI)ᵐu = 0 at any natural m is a complex multiple of v.

On any finite index type, if P is a nonnegative real square matrix with row sums one and lo ≤ fᵢ ≤ hi throughout for a real profile f, then lo ≤ (Pf)ᵢ ≤ hi for each i and (Pf)ᵢ−(Pf)ⱼ ≤ hi−lo for every i,j.

**Premises restored in the laws and hypotheses**

- `range_preserved` and `spread_nonincreasing` require a finite type, nonnegative rows summing to one and coordinatewise initial bounds. Their existing law already included those premises.
- `primitive_left_eigen` starts from a given positive right eigenvector. `primitive_settles` takes positive right and left eigenvectors at the same real ρ. `exists_primitive_settling` supplies them at some ρ > 0. All three use a finite nonempty type with decidable equality, M ≥ 0, k > 0 and entrywise Mᵏ > 0. The two settling theorems quantify over every x,lo,hi satisfying the initial ratio bounds and give an attained minimum before quantifying over profiles.
- `primitive_generalized` uses the same index assumptions, any real M with an entrywise positive Mᵏ at a natural k, and a positive v with Mv = ρv. It applies at every natural m to every complex vector annihilated by (A−ρI)ᵐ. The signs of M and ρ and strict positivity of k are unnecessary here.

**Validation and next step.** The scope replaces the pending-package sentence with the completed TR-30H landing and the passed PerronPrimitive, PerronGap and Perron bindings. Characteristic-polynomial simplicity, the optimal decay rate and the exact second-largest modulus when present remain open.

## MP6 evidence and edit checks

MP6 changed only one header paragraph in each of `PerronGap.lean` and `PerronPrimitive.lean` to point to `Representation.PerronIrreducible`. No theorem statement or proof changed. MP4’s `Perron.lean` dependency is unchanged. The study log `payload-mathlib.txt` records exit 0 with warnings as errors for the placed sources. The two header edits make the compiled bytes differ from the records’ current pins. At landing the train repins MP2’s PerronGap reference and MP4’s PerronPrimitive and PerronGap references, binding each to its refreshed periphery receipt.

Each record has one merged history entry. Every replacement’s old value matches the worktree, and each field is edited once. The three edits offered to the rate record’s owner are byte-for-byte unchanged. This pass edited only the lane’s proposals and report and ran no Lean build.
