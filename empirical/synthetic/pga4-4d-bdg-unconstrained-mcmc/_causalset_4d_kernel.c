/* C99 128-bit bitmask kernel for 4D BDG & trans-dimensional causal-set MCMC.
 * Compiled on demand via /usr/bin/clang -O3 into a temporary cache directory.
 * Supports N <= 128 using uint64_t[2] (lo, hi) bitmasks.
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAX_N 128
#define MAX_REP 16
#define MAX_D 4

typedef struct {
    uint64_t lo;
    uint64_t hi;
} bm128_t;

static inline int bm_test(bm128_t b, int idx) {
    if (idx < 64) {
        return (int)((b.lo >> idx) & 1ULL);
    }
    return (int)((b.hi >> (idx - 64)) & 1ULL);
}

static inline void bm_set(bm128_t *b, int idx) {
    if (idx < 64) {
        b->lo |= (1ULL << idx);
    } else {
        b->hi |= (1ULL << (idx - 64));
    }
}

static inline void bm_clear(bm128_t *b, int idx) {
    if (idx < 64) {
        b->lo &= ~(1ULL << idx);
    } else {
        b->hi &= ~(1ULL << (idx - 64));
    }
}

static inline int bm_popcount(bm128_t b) {
    return __builtin_popcountll(b.lo) + __builtin_popcountll(b.hi);
}

static inline int bm_and_popcount(bm128_t a, bm128_t b) {
    return __builtin_popcountll(a.lo & b.lo) + __builtin_popcountll(a.hi & b.hi);
}

static inline int bm_and_nonzero(bm128_t a, bm128_t b) {
    return ((a.lo & b.lo) | (a.hi & b.hi)) != 0ULL;
}

static inline int bm_andnot_nonzero(bm128_t a, bm128_t b) {
    /* True iff (a & ~b) != 0 */
    return ((a.lo & ~b.lo) | (a.hi & ~b.hi)) != 0ULL;
}

/* Deterministic xoshiro256** PRNG seeded via splitmix64 */
typedef struct {
    uint64_t s[4];
} rng256_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng256_t *rng, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; ++i) {
        rng->s[i] = splitmix64(&x);
    }
}

static inline uint64_t rotl(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_next_u64(rng256_t *rng) {
    uint64_t *s = rng->s;
    const uint64_t result = rotl(s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = s[1] << 17;
    s[2] ^= s[0];
    s[3] ^= s[1];
    s[1] ^= s[2];
    s[0] ^= s[3];
    s[2] ^= t;
    s[3] = rotl(s[3], 45);
    return result;
}

static inline double rng_uniform01(rng256_t *rng) {
    return (double)(rng_next_u64(rng) >> 11) * 0x1.0p-53;
}

static inline int rng_randrange(rng256_t *rng, int bound) {
    return (int)(((__uint128_t)rng_next_u64(rng) * (__uint128_t)bound) >> 64);
}

/* Exact action evaluation matching Python reference bit-for-bit */
double bd4_action_c(
    int n,
    const uint64_t *out_lo,
    const uint64_t *out_hi,
    const uint64_t *in_lo,
    const uint64_t *in_hi,
    const double *f_table,
    double coeff,
    double base_offset
) {
    double total = 0.0;
    for (int u = 0; u < n; ++u) {
        bm128_t out_u = {out_lo[u], out_hi[u]};
        uint64_t lo = out_u.lo;
        while (lo) {
            int v = __builtin_ctzll(lo);
            lo &= lo - 1ULL;
            bm128_t in_v = {in_lo[v], in_hi[v]};
            int k = bm_and_popcount(out_u, in_v);
            total += f_table[k];
        }
        uint64_t hi = out_u.hi;
        while (hi) {
            int v = 64 + __builtin_ctzll(hi);
            hi &= hi - 1ULL;
            bm128_t in_v = {in_lo[v], in_hi[v]};
            int k = bm_and_popcount(out_u, in_v);
            total += f_table[k];
        }
    }
    return base_offset + coeff * total;
}

/* Exact O(N) delta_S and delta_N0 for adding Hasse link u -> v */
double delta_s_add_link_c(
    int n,
    const uint64_t *out_lo,
    const uint64_t *out_hi,
    const uint64_t *in_lo,
    const uint64_t *in_hi,
    int u,
    int v,
    const double *f_table,
    double coeff,
    int *out_dn0
) {
    (void)n;
    double df = f_table[0];
    int dn0 = 1;
    bm128_t out_u = {out_lo[u], out_hi[u]};
    bm128_t out_v = {out_lo[v], out_hi[v]};
    bm128_t in_u = {in_lo[u], in_hi[u]};
    bm128_t in_v = {in_lo[v], in_hi[v]};

    uint64_t lo = out_v.lo;
    while (lo) {
        int b = __builtin_ctzll(lo);
        lo &= lo - 1ULL;
        bm128_t in_b = {in_lo[b], in_hi[b]};
        int k = bm_and_popcount(out_u, in_b);
        df += f_table[k + 1] - f_table[k];
        if (k == 0) {
            dn0 -= 1;
        }
    }
    uint64_t hi = out_v.hi;
    while (hi) {
        int b = 64 + __builtin_ctzll(hi);
        hi &= hi - 1ULL;
        bm128_t in_b = {in_lo[b], in_hi[b]};
        int k = bm_and_popcount(out_u, in_b);
        df += f_table[k + 1] - f_table[k];
        if (k == 0) {
            dn0 -= 1;
        }
    }

    lo = in_u.lo;
    while (lo) {
        int a = __builtin_ctzll(lo);
        lo &= lo - 1ULL;
        bm128_t out_a = {out_lo[a], out_hi[a]};
        int k = bm_and_popcount(out_a, in_v);
        df += f_table[k + 1] - f_table[k];
        if (k == 0) {
            dn0 -= 1;
        }
    }
    hi = in_u.hi;
    while (hi) {
        int a = 64 + __builtin_ctzll(hi);
        hi &= hi - 1ULL;
        bm128_t out_a = {out_lo[a], out_hi[a]};
        int k = bm_and_popcount(out_a, in_v);
        df += f_table[k + 1] - f_table[k];
        if (k == 0) {
            dn0 -= 1;
        }
    }

    if (out_dn0) {
        *out_dn0 = dn0;
    }
    return coeff * df;
}

static int compute_height_from_masks(int n, const bm128_t *out_m, const bm128_t *in_m) {
    /* Longest chain in DAG via Kahn's topological sort using in-degree counts */
    int indeg[MAX_N];
    int dp[MAX_N];
    int queue[MAX_N];
    int qhead = 0, qtail = 0;
    for (int i = 0; i < n; ++i) {
        indeg[i] = bm_popcount(in_m[i]);
        dp[i] = 1;
        if (indeg[i] == 0) {
            queue[qtail++] = i;
        }
    }
    int best = (n > 0) ? 1 : 0;
    while (qhead < qtail) {
        int u = queue[qhead++];
        if (dp[u] > best) {
            best = dp[u];
        }
        int cand = dp[u] + 1;
        uint64_t lo = out_m[u].lo;
        while (lo) {
            int v = __builtin_ctzll(lo);
            lo &= lo - 1ULL;
            if (cand > dp[v]) {
                dp[v] = cand;
            }
            if (--indeg[v] == 0) {
                queue[qtail++] = v;
            }
        }
        uint64_t hi = out_m[u].hi;
        while (hi) {
            int v = 64 + __builtin_ctzll(hi);
            hi &= hi - 1ULL;
            if (cand > dp[v]) {
                dp[v] = cand;
            }
            if (--indeg[v] == 0) {
                queue[qtail++] = v;
            }
        }
    }
    return best;
}

static inline double f2_dim(double d) {
    return exp(lgamma(d + 1.0) + lgamma(0.5 * d) - lgamma(1.5 * d)) * 0.5;
}

static double myrheim_meyer_dim_c(double ordering_fraction) {
    if (ordering_fraction >= 1.0) {
        return 1.0;
    }
    if (ordering_fraction <= 0.0) {
        return 10.0;
    }
    double lo = 1.0, hi = 10.0;
    for (int i = 0; i < 48; ++i) {
        double mid = 0.5 * (lo + hi);
        if (f2_dim(mid) > ordering_fraction) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return 0.5 * (lo + hi);
}

void measure_poset_c(
    int n,
    const uint64_t *out_lo,
    const uint64_t *out_hi,
    const uint64_t *in_lo,
    const uint64_t *in_hi,
    int *out_height,
    int *out_comp,
    int *out_n0,
    int *out_n1,
    int *out_n2,
    int *out_n3,
    double *out_sum_k,
    double *out_sum_k2
) {
    bm128_t out_m[MAX_N];
    bm128_t in_m[MAX_N];
    for (int i = 0; i < n; ++i) {
        out_m[i].lo = out_lo[i];
        out_m[i].hi = out_hi[i];
        in_m[i].lo = in_lo[i];
        in_m[i].hi = in_hi[i];
    }
    int comp = 0, n0 = 0, n1 = 0, n2 = 0, n3 = 0;
    double sk = 0.0, sk2 = 0.0;
    for (int u = 0; u < n; ++u) {
        bm128_t ou = out_m[u];
        uint64_t lo = ou.lo;
        while (lo) {
            int v = __builtin_ctzll(lo);
            lo &= lo - 1ULL;
            int k = bm_and_popcount(ou, in_m[v]);
            comp += 1;
            if (k == 0) n0 += 1;
            else if (k == 1) n1 += 1;
            else if (k == 2) n2 += 1;
            else if (k == 3) n3 += 1;
            sk += (double)k;
            sk2 += (double)k * (double)k;
        }
        uint64_t hi = ou.hi;
        while (hi) {
            int v = 64 + __builtin_ctzll(hi);
            hi &= hi - 1ULL;
            int k = bm_and_popcount(ou, in_m[v]);
            comp += 1;
            if (k == 0) n0 += 1;
            else if (k == 1) n1 += 1;
            else if (k == 2) n2 += 1;
            else if (k == 3) n3 += 1;
            sk += (double)k;
            sk2 += (double)k * (double)k;
        }
    }
    *out_height = compute_height_from_masks(n, out_m, in_m);
    *out_comp = comp;
    *out_n0 = n0;
    *out_n1 = n1;
    *out_n2 = n2;
    *out_n3 = n3;
    *out_sum_k = sk;
    *out_sum_k2 = sk2;
}

typedef struct {
    double sum_height;
    double sum_h_norm;
    double sum_kr_like;
    double sum_ordering_fraction;
    double sum_d_mm;
    double sum_link_to_comp;
    double sum_link_to_pairs;
    double sum_n0;
    double sum_n1;
    double sum_n2;
    double sum_n3;
    double sum_mean_k;
    double sum_var_k;
    double sum_action;
    double sum_dim;
    double dim_counts[MAX_D];
    int64_t accepted;
    int64_t proposed;
    int64_t dim_accepted;
    int64_t dim_proposed;
    int64_t pt_accepted;
    int64_t pt_proposed;
    int samples;
} rep_stats_t;

static void record_sample(
    int n,
    int dim,
    const bm128_t *out_m,
    const bm128_t *in_m,
    double cur_s,
    rep_stats_t *st
) {
    uint64_t olo[MAX_N], ohi[MAX_N], ilo[MAX_N], ihi[MAX_N];
    for (int i = 0; i < n; ++i) {
        olo[i] = out_m[i].lo;
        ohi[i] = out_m[i].hi;
        ilo[i] = in_m[i].lo;
        ihi[i] = in_m[i].hi;
    }
    int h, comp, n0, n1, n2, n3;
    double sk, sk2;
    measure_poset_c(n, olo, ohi, ilo, ihi, &h, &comp, &n0, &n1, &n2, &n3, &sk, &sk2);
    int total_pairs = n * (n - 1) / 2;
    double f2 = total_pairs > 0 ? (double)comp / (double)total_pairs : 0.0;
    double d_mm = myrheim_meyer_dim_c(f2);
    double h_norm = n > 0 ? (double)h / pow((double)n, 0.25) : 0.0;
    double ltc = comp > 0 ? (double)n0 / (double)comp : 0.0;
    double ltp = total_pairs > 0 ? (double)n0 / (double)total_pairs : 0.0;
    double mk = comp > 0 ? sk / (double)comp : 0.0;
    double vk = comp > 0 ? (sk2 / (double)comp) - (mk * mk) : 0.0;
    if (vk < 0.0) vk = 0.0;

    st->sum_height += (double)h;
    st->sum_h_norm += h_norm;
    st->sum_kr_like += (h <= 3) ? 1.0 : 0.0;
    st->sum_ordering_fraction += f2;
    st->sum_d_mm += d_mm;
    st->sum_link_to_comp += ltc;
    st->sum_link_to_pairs += ltp;
    st->sum_n0 += (double)n0;
    st->sum_n1 += (double)n1;
    st->sum_n2 += (double)n2;
    st->sum_n3 += (double)n3;
    st->sum_mean_k += mk;
    st->sum_var_k += vk;
    st->sum_action += cur_s;
    st->sum_dim += (double)dim;
    if (dim >= 1 && dim <= MAX_D) {
        st->dim_counts[dim - 1] += 1.0;
    }
    st->samples += 1;
}

/* Compute exact action for any action_mode:
 * mode 0: BDG4 (sign_mult * (base_offset + coeff * sum f_table[k]))
 * mode 1: Loomis-Carlip link action I_link = w0 * N0 - wcomp * comp
 */
static double eval_action_mode(
    int n,
    const bm128_t *out_m,
    const bm128_t *in_m,
    int action_mode,
    const double *f_table,
    double coeff,
    double base_offset,
    double sign_mult,
    double w0,
    double wcomp,
    int *out_n0,
    int *out_comp
) {
    uint64_t olo[MAX_N], ohi[MAX_N], ilo[MAX_N], ihi[MAX_N];
    for (int i = 0; i < n; ++i) {
        olo[i] = out_m[i].lo;
        ohi[i] = out_m[i].hi;
        ilo[i] = in_m[i].lo;
        ihi[i] = in_m[i].hi;
    }
    int h, comp, n0, n1, n2, n3;
    double sk, sk2;
    measure_poset_c(n, olo, ohi, ilo, ihi, &h, &comp, &n0, &n1, &n2, &n3, &sk, &sk2);
    if (out_n0) *out_n0 = n0;
    if (out_comp) *out_comp = comp;
    if (action_mode == 1) {
        return w0 * (double)n0 - wcomp * (double)comp;
    }
    return sign_mult * bd4_action_c(n, olo, ohi, ilo, ihi, f_table, coeff, base_offset);
}

static double delta_s_add_link_mode(
    int n,
    const bm128_t *out_m,
    const bm128_t *in_m,
    int u,
    int v,
    int action_mode,
    const double *f_table,
    double coeff,
    double sign_mult,
    double w0,
    double wcomp
) {
    uint64_t olo[MAX_N], ohi[MAX_N], ilo[MAX_N], ihi[MAX_N];
    for (int i = 0; i < n; ++i) {
        olo[i] = out_m[i].lo;
        ohi[i] = out_m[i].hi;
        ilo[i] = in_m[i].lo;
        ihi[i] = in_m[i].hi;
    }
    int dn0 = 0;
    if (action_mode == 1) {
        /* Adding a Hasse link u->v increases comp by exactly 1 and changes N0 by dn0 */
        delta_s_add_link_c(n, olo, ohi, ilo, ihi, u, v, f_table, 0.0, &dn0);
        return w0 * (double)dn0 - wcomp;
    }
    double ds = delta_s_add_link_c(n, olo, ohi, ilo, ihi, u, v, f_table, coeff, &dn0);
    return sign_mult * ds;
}

/* Pack rep_stats_t into flat double array (22 doubles per replica):
 * 0:height, 1:h_norm, 2:kr_like, 3:ordering_fraction, 4:d_mm, 5:link_to_comp,
 * 6:link_to_pairs, 7:n0, 8:n1, 9:n2, 10:n3, 11:mean_k, 12:var_k, 13:action,
 * 14:accept_rate, 15:pt_swap_rate, 16:mean_dim, 17..20:dim_frac[0..3],
 * 21:dim_accept_rate
 */
static void export_stats(int n_rep, const rep_stats_t *stats, double *out_flat) {
    for (int r = 0; r < n_rep; ++r) {
        const rep_stats_t *st = &stats[r];
        double inv_s = 1.0 / (double)(st->samples > 0 ? st->samples : 1);
        double *o = out_flat + r * 22;
        o[0] = st->sum_height * inv_s;
        o[1] = st->sum_h_norm * inv_s;
        o[2] = st->sum_kr_like * inv_s;
        o[3] = st->sum_ordering_fraction * inv_s;
        o[4] = st->sum_d_mm * inv_s;
        o[5] = st->sum_link_to_comp * inv_s;
        o[6] = st->sum_link_to_pairs * inv_s;
        o[7] = st->sum_n0 * inv_s;
        o[8] = st->sum_n1 * inv_s;
        o[9] = st->sum_n2 * inv_s;
        o[10] = st->sum_n3 * inv_s;
        o[11] = st->sum_mean_k * inv_s;
        o[12] = st->sum_var_k * inv_s;
        o[13] = st->sum_action * inv_s;
        o[14] = st->proposed > 0 ? (double)st->accepted / (double)st->proposed : 0.0;
        o[15] = st->pt_proposed > 0 ? (double)st->pt_accepted / (double)st->pt_proposed : 0.0;
        o[16] = st->sum_dim * inv_s;
        for (int d = 0; d < MAX_D; ++d) {
            o[17 + d] = st->dim_counts[d] * inv_s;
        }
        o[21] = st->dim_proposed > 0 ? (double)st->dim_accepted / (double)st->dim_proposed : 0.0;
    }
}

int run_unconstrained_pt_c(
    int n,
    int n_rep,
    const double *betas,
    int action_mode,
    const double *f_table,
    double coeff,
    double base_offset,
    double sign_mult,
    double w0,
    double wcomp,
    const uint64_t *init_out_lo,
    const uint64_t *init_out_hi,
    const uint64_t *init_in_lo,
    const uint64_t *init_in_hi,
    int burn_in,
    int sweeps,
    int sample_stride,
    int steps_per_sweep,
    uint64_t seed,
    double *out_stats
) {
    if (n <= 0 || n > MAX_N || n_rep <= 0 || n_rep > MAX_REP) {
        return -1;
    }
    bm128_t out_m[MAX_REP][MAX_N];
    bm128_t in_m[MAX_REP][MAX_N];
    double cur_s[MAX_REP];
    rep_stats_t stats[MAX_REP];
    memset(stats, 0, sizeof(stats));

    for (int r = 0; r < n_rep; ++r) {
        for (int i = 0; i < n; ++i) {
            out_m[r][i].lo = init_out_lo[i];
            out_m[r][i].hi = init_out_hi[i];
            in_m[r][i].lo = init_in_lo[i];
            in_m[r][i].hi = init_in_hi[i];
        }
        cur_s[r] = eval_action_mode(
            n, out_m[r], in_m[r], action_mode, f_table, coeff, base_offset, sign_mult, w0, wcomp, NULL, NULL
        );
    }

    rng256_t rng;
    rng_seed(&rng, seed);

    for (int sw = 0; sw < burn_in + sweeps; ++sw) {
        for (int r = 0; r < n_rep; ++r) {
            double beta = betas[r];
            for (int st = 0; st < steps_per_sweep; ++st) {
                int u = rng_randrange(&rng, n);
                int v = rng_randrange(&rng, n - 1);
                if (v >= u) v += 1;
                stats[r].proposed += 1;

                if (bm_test(out_m[r][u], v)) {
                    if (bm_and_nonzero(out_m[r][u], in_m[r][v])) {
                        continue;
                    }
                    bm_clear(&out_m[r][u], v);
                    bm_clear(&in_m[r][v], u);
                    double ds = -delta_s_add_link_mode(
                        n, out_m[r], in_m[r], u, v, action_mode, f_table, coeff, sign_mult, w0, wcomp
                    );
                    double de = beta * ds;
                    if (de <= 0.0 || rng_uniform01(&rng) < exp(-de)) {
                        cur_s[r] += ds;
                        stats[r].accepted += 1;
                    } else {
                        bm_set(&out_m[r][u], v);
                        bm_set(&in_m[r][v], u);
                    }
                } else {
                    if (bm_test(out_m[r][v], u) ||
                        bm_andnot_nonzero(in_m[r][u], in_m[r][v]) ||
                        bm_andnot_nonzero(out_m[r][v], out_m[r][u])) {
                        continue;
                    }
                    double ds = delta_s_add_link_mode(
                        n, out_m[r], in_m[r], u, v, action_mode, f_table, coeff, sign_mult, w0, wcomp
                    );
                    double de = beta * ds;
                    if (de <= 0.0 || rng_uniform01(&rng) < exp(-de)) {
                        bm_set(&out_m[r][u], v);
                        bm_set(&in_m[r][v], u);
                        cur_s[r] += ds;
                        stats[r].accepted += 1;
                    }
                }
            }
        }

        if (n_rep > 1) {
            int parity = sw & 1;
            for (int r = parity; r < n_rep - 1; r += 2) {
                stats[r].pt_proposed += 1;
                double d_exp = (betas[r + 1] - betas[r]) * (cur_s[r + 1] - cur_s[r]);
                if (d_exp >= 0.0 || rng_uniform01(&rng) < exp(d_exp)) {
                    for (int i = 0; i < n; ++i) {
                        bm128_t tmp_o = out_m[r][i];
                        out_m[r][i] = out_m[r + 1][i];
                        out_m[r + 1][i] = tmp_o;
                        bm128_t tmp_i = in_m[r][i];
                        in_m[r][i] = in_m[r + 1][i];
                        in_m[r + 1][i] = tmp_i;
                    }
                    double tmp_s = cur_s[r];
                    cur_s[r] = cur_s[r + 1];
                    cur_s[r + 1] = tmp_s;
                    stats[r].pt_accepted += 1;
                }
            }
        }

        if (sw >= burn_in && ((sw - burn_in) % sample_stride) == 0) {
            for (int r = 0; r < n_rep; ++r) {
                record_sample(n, 0, out_m[r], in_m[r], cur_s[r], &stats[r]);
            }
        }
    }

    export_stats(n_rep, stats, out_stats);
    return 0;
}

static void rebuild_masks_from_ranks(
    int n,
    int dim,
    const int ranks[MAX_D][MAX_N],
    bm128_t *out_m,
    bm128_t *in_m
) {
    for (int i = 0; i < n; ++i) {
        out_m[i].lo = 0ULL;
        out_m[i].hi = 0ULL;
        in_m[i].lo = 0ULL;
        in_m[i].hi = 0ULL;
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            int lt = 1;
            for (int c = 0; c < dim; ++c) {
                if (ranks[c][i] >= ranks[c][j]) {
                    lt = 0;
                    break;
                }
            }
            if (lt) {
                bm_set(&out_m[i], j);
                bm_set(&in_m[j], i);
            }
        }
    }
}

typedef struct {
    int dim;
    int order[MAX_D][MAX_N];
    int rank[MAX_D][MAX_N];
    bm128_t out_m[MAX_N];
    bm128_t in_m[MAX_N];
    double cur_s;
} omega_rep_t;

int run_omega_d_pt_c(
    int n,
    int n_rep,
    const double *betas,
    int init_dim,
    int allow_dim_change,
    int dim_moves_per_sweep,
    int action_mode,
    const double *f_table,
    double coeff,
    double base_offset,
    double sign_mult,
    double w0,
    double wcomp,
    const int *init_orders_flat,
    int burn_in,
    int sweeps,
    int sample_stride,
    int steps_per_sweep,
    uint64_t seed,
    double *out_stats
) {
    if (n <= 0 || n > MAX_N || n_rep <= 0 || n_rep > MAX_REP || init_dim < 1 || init_dim > MAX_D) {
        return -1;
    }
    omega_rep_t *reps = (omega_rep_t *)calloc((size_t)n_rep, sizeof(omega_rep_t));
    if (!reps) {
        return -2;
    }
    rep_stats_t stats[MAX_REP];
    memset(stats, 0, sizeof(stats));

    for (int r = 0; r < n_rep; ++r) {
        reps[r].dim = init_dim;
        for (int c = 0; c < init_dim; ++c) {
            for (int pos = 0; pos < n; ++pos) {
                int el = init_orders_flat[c * n + pos];
                reps[r].order[c][pos] = el;
                reps[r].rank[c][el] = pos;
            }
        }
        rebuild_masks_from_ranks(n, init_dim, reps[r].rank, reps[r].out_m, reps[r].in_m);
        reps[r].cur_s = eval_action_mode(
            n, reps[r].out_m, reps[r].in_m, action_mode, f_table, coeff, base_offset, sign_mult, w0, wcomp, NULL, NULL
        );
    }

    rng256_t rng;
    rng_seed(&rng, seed);

    for (int sw = 0; sw < burn_in + sweeps; ++sw) {
        for (int r = 0; r < n_rep; ++r) {
            omega_rep_t *rep = &reps[r];
            double beta = betas[r];

            for (int st = 0; st < steps_per_sweep; ++st) {
                int c = rng_randrange(&rng, rep->dim);
                int pos = rng_randrange(&rng, n - 1);
                int a = rep->order[c][pos];
                int b = rep->order[c][pos + 1];
                stats[r].proposed += 1;

                if (rep->dim == 1) {
                    rep->order[0][pos] = b;
                    rep->order[0][pos + 1] = a;
                    rep->rank[0][a] = pos + 1;
                    rep->rank[0][b] = pos;
                    stats[r].accepted += 1;
                    continue;
                }

                int all_a_lt_b = 1;
                int all_b_lt_a = 1;
                for (int oc = 0; oc < rep->dim; ++oc) {
                    if (oc == c) continue;
                    if (rep->rank[oc][a] >= rep->rank[oc][b]) all_a_lt_b = 0;
                    if (rep->rank[oc][b] >= rep->rank[oc][a]) all_b_lt_a = 0;
                }

                if (all_a_lt_b) {
                    /* Currently a < b is a Hasse link; swapping removes it */
                    bm_clear(&rep->out_m[a], b);
                    bm_clear(&rep->in_m[b], a);
                    double ds = -delta_s_add_link_mode(
                        n, rep->out_m, rep->in_m, a, b, action_mode, f_table, coeff, sign_mult, w0, wcomp
                    );
                    double de = beta * ds;
                    if (de <= 0.0 || rng_uniform01(&rng) < exp(-de)) {
                        rep->order[c][pos] = b;
                        rep->order[c][pos + 1] = a;
                        rep->rank[c][a] = pos + 1;
                        rep->rank[c][b] = pos;
                        rep->cur_s += ds;
                        stats[r].accepted += 1;
                    } else {
                        bm_set(&rep->out_m[a], b);
                        bm_set(&rep->in_m[b], a);
                    }
                } else if (all_b_lt_a) {
                    /* Currently incomparable; swapping adds Hasse link b -> a */
                    double ds = delta_s_add_link_mode(
                        n, rep->out_m, rep->in_m, b, a, action_mode, f_table, coeff, sign_mult, w0, wcomp
                    );
                    double de = beta * ds;
                    if (de <= 0.0 || rng_uniform01(&rng) < exp(-de)) {
                        bm_set(&rep->out_m[b], a);
                        bm_set(&rep->in_m[a], b);
                        rep->order[c][pos] = b;
                        rep->order[c][pos + 1] = a;
                        rep->rank[c][a] = pos + 1;
                        rep->rank[c][b] = pos;
                        rep->cur_s += ds;
                        stats[r].accepted += 1;
                    }
                } else {
                    /* Poset unchanged: always accept */
                    rep->order[c][pos] = b;
                    rep->order[c][pos + 1] = a;
                    rep->rank[c][a] = pos + 1;
                    rep->rank[c][b] = pos;
                    stats[r].accepted += 1;
                }
            }

            if (allow_dim_change) {
                for (int dm = 0; dm < dim_moves_per_sweep; ++dm) {
                    int go_up = rng_randrange(&rng, 2);
                    stats[r].dim_proposed += 1;
                    if (go_up) {
                        if (rep->dim >= MAX_D) {
                            continue;
                        }
                        int new_dim = rep->dim + 1;
                        int slot = rng_randrange(&rng, new_dim);
                        int new_ord[MAX_N];
                        int new_rnk[MAX_N];
                        for (int i = 0; i < n; ++i) new_ord[i] = i;
                        for (int i = n - 1; i > 0; --i) {
                            int j = rng_randrange(&rng, i + 1);
                            int tmp = new_ord[i];
                            new_ord[i] = new_ord[j];
                            new_ord[j] = tmp;
                        }
                        for (int pos = 0; pos < n; ++pos) {
                            new_rnk[new_ord[pos]] = pos;
                        }
                        int cand_rank[MAX_D][MAX_N];
                        for (int c = 0; c < slot; ++c) {
                            memcpy(cand_rank[c], rep->rank[c], (size_t)n * sizeof(int));
                        }
                        memcpy(cand_rank[slot], new_rnk, (size_t)n * sizeof(int));
                        for (int c = slot; c < rep->dim; ++c) {
                            memcpy(cand_rank[c + 1], rep->rank[c], (size_t)n * sizeof(int));
                        }
                        bm128_t cand_out[MAX_N], cand_in[MAX_N];
                        rebuild_masks_from_ranks(n, new_dim, cand_rank, cand_out, cand_in);
                        double new_s = eval_action_mode(
                            n, cand_out, cand_in, action_mode, f_table, coeff, base_offset, sign_mult, w0, wcomp, NULL, NULL
                        );
                        double de = beta * (new_s - rep->cur_s);
                        if (de <= 0.0 || rng_uniform01(&rng) < exp(-de)) {
                            for (int c = rep->dim; c > slot; --c) {
                                memcpy(rep->order[c], rep->order[c - 1], (size_t)n * sizeof(int));
                                memcpy(rep->rank[c], rep->rank[c - 1], (size_t)n * sizeof(int));
                            }
                            memcpy(rep->order[slot], new_ord, (size_t)n * sizeof(int));
                            memcpy(rep->rank[slot], new_rnk, (size_t)n * sizeof(int));
                            rep->dim = new_dim;
                            memcpy(rep->out_m, cand_out, (size_t)n * sizeof(bm128_t));
                            memcpy(rep->in_m, cand_in, (size_t)n * sizeof(bm128_t));
                            rep->cur_s = new_s;
                            stats[r].dim_accepted += 1;
                        }
                    } else {
                        if (rep->dim <= 1) {
                            continue;
                        }
                        int new_dim = rep->dim - 1;
                        int slot = rng_randrange(&rng, rep->dim);
                        int cand_rank[MAX_D][MAX_N];
                        int idx = 0;
                        for (int c = 0; c < rep->dim; ++c) {
                            if (c == slot) continue;
                            memcpy(cand_rank[idx++], rep->rank[c], (size_t)n * sizeof(int));
                        }
                        bm128_t cand_out[MAX_N], cand_in[MAX_N];
                        rebuild_masks_from_ranks(n, new_dim, cand_rank, cand_out, cand_in);
                        double new_s = eval_action_mode(
                            n, cand_out, cand_in, action_mode, f_table, coeff, base_offset, sign_mult, w0, wcomp, NULL, NULL
                        );
                        double de = beta * (new_s - rep->cur_s);
                        if (de <= 0.0 || rng_uniform01(&rng) < exp(-de)) {
                            for (int c = slot; c < new_dim; ++c) {
                                memcpy(rep->order[c], rep->order[c + 1], (size_t)n * sizeof(int));
                                memcpy(rep->rank[c], rep->rank[c + 1], (size_t)n * sizeof(int));
                            }
                            rep->dim = new_dim;
                            memcpy(rep->out_m, cand_out, (size_t)n * sizeof(bm128_t));
                            memcpy(rep->in_m, cand_in, (size_t)n * sizeof(bm128_t));
                            rep->cur_s = new_s;
                            stats[r].dim_accepted += 1;
                        }
                    }
                }
            }
        }

        if (n_rep > 1) {
            int parity = sw & 1;
            for (int r = parity; r < n_rep - 1; r += 2) {
                stats[r].pt_proposed += 1;
                double d_exp = (betas[r + 1] - betas[r]) * (reps[r + 1].cur_s - reps[r].cur_s);
                if (d_exp >= 0.0 || rng_uniform01(&rng) < exp(d_exp)) {
                    omega_rep_t tmp = reps[r];
                    reps[r] = reps[r + 1];
                    reps[r + 1] = tmp;
                    stats[r].pt_accepted += 1;
                }
            }
        }

        if (sw >= burn_in && ((sw - burn_in) % sample_stride) == 0) {
            for (int r = 0; r < n_rep; ++r) {
                record_sample(n, reps[r].dim, reps[r].out_m, reps[r].in_m, reps[r].cur_s, &stats[r]);
            }
        }
    }

    export_stats(n_rep, stats, out_stats);
    free(reps);
    return 0;
}
