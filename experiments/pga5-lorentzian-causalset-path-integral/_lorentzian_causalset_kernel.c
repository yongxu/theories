/* Self-contained C99 128-bit bitmask + complex double kernel for PGA5 Track 2:
 * Lorentzian Causal-Set Path Integral (Wall B).
 *
 * Compiled on demand via /usr/bin/clang -O3 -std=c99 -Wall -Wextra -Werror.
 * Zero external dependencies. Supports N <= 128 via bm128_t (lo, hi).
 */
#include <complex.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAX_N 128
#define MAX_ENUM_N 8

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

static inline int bm_and_popcount(bm128_t a, bm128_t b) {
    return __builtin_popcountll(a.lo & b.lo) + __builtin_popcountll(a.hi & b.hi);
}

static inline int bm_and_nonzero(bm128_t a, bm128_t b) {
    return ((a.lo & b.lo) | (a.hi & b.hi)) != 0ULL;
}

static inline int bm_andnot_nonzero(bm128_t a, bm128_t b) {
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

static inline int rng_randrange(rng256_t *rng, int bound) {
    return (int)(((__uint128_t)rng_next_u64(rng) * (__uint128_t)bound) >> 64);
}

/* Exact BDG action (2D or 4D, bare or eps-smeared) */
double bdg_action_c(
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

static double bdg_action_bm(
    int n,
    const bm128_t *out_m,
    const bm128_t *in_m,
    const double *f_table,
    double coeff,
    double base_offset
) {
    double total = 0.0;
    for (int u = 0; u < n; ++u) {
        bm128_t out_u = out_m[u];
        uint64_t lo = out_u.lo;
        while (lo) {
            int v = __builtin_ctzll(lo);
            lo &= lo - 1ULL;
            int k = bm_and_popcount(out_u, in_m[v]);
            total += f_table[k];
        }
        uint64_t hi = out_u.hi;
        while (hi) {
            int v = 64 + __builtin_ctzll(hi);
            hi &= hi - 1ULL;
            int k = bm_and_popcount(out_u, in_m[v]);
            total += f_table[k];
        }
    }
    return base_offset + coeff * total;
}

/* Exact O(N) delta_S for adding Hasse link u -> v */
static double delta_s_add_link_bm(
    const bm128_t *out_m,
    const bm128_t *in_m,
    int u,
    int v,
    const double *f_table,
    double coeff
) {
    if (coeff == 0.0) {
        return 0.0;
    }
    double df = f_table[0];
    bm128_t out_u = out_m[u];
    bm128_t out_v = out_m[v];
    bm128_t in_u = in_m[u];
    bm128_t in_v = in_m[v];

    uint64_t lo = out_v.lo;
    while (lo) {
        int b = __builtin_ctzll(lo);
        lo &= lo - 1ULL;
        int k = bm_and_popcount(out_u, in_m[b]);
        df += f_table[k + 1] - f_table[k];
    }
    uint64_t hi = out_v.hi;
    while (hi) {
        int b = 64 + __builtin_ctzll(hi);
        hi &= hi - 1ULL;
        int k = bm_and_popcount(out_u, in_m[b]);
        df += f_table[k + 1] - f_table[k];
    }

    lo = in_u.lo;
    while (lo) {
        int a = __builtin_ctzll(lo);
        lo &= lo - 1ULL;
        int k = bm_and_popcount(out_m[a], in_v);
        df += f_table[k + 1] - f_table[k];
    }
    hi = in_u.hi;
    while (hi) {
        int a = 64 + __builtin_ctzll(hi);
        hi &= hi - 1ULL;
        int k = bm_and_popcount(out_m[a], in_v);
        df += f_table[k + 1] - f_table[k];
    }
    return coeff * df;
}

double delta_s_add_link_c(
    int n,
    const uint64_t *out_lo,
    const uint64_t *out_hi,
    const uint64_t *in_lo,
    const uint64_t *in_hi,
    int u,
    int v,
    const double *f_table,
    double coeff
) {
    bm128_t out_m[MAX_N], in_m[MAX_N];
    for (int i = 0; i < n; ++i) {
        out_m[i].lo = out_lo[i];
        out_m[i].hi = out_hi[i];
        in_m[i].lo = in_lo[i];
        in_m[i].hi = in_hi[i];
    }
    return delta_s_add_link_bm(out_m, in_m, u, v, f_table, coeff);
}

static int compute_height_bm(int n, const bm128_t *out_m, const bm128_t *in_m) {
    int in_deg[MAX_N];
    int dp[MAX_N];
    int queue[MAX_N];
    int head = 0, tail = 0;
    for (int i = 0; i < n; ++i) {
        in_deg[i] = __builtin_popcountll(in_m[i].lo) + __builtin_popcountll(in_m[i].hi);
        dp[i] = 1;
        if (in_deg[i] == 0) {
            queue[tail++] = i;
        }
    }
    int best = 0;
    while (head < tail) {
        int u = queue[head++];
        if (dp[u] > best) best = dp[u];
        bm128_t ou = out_m[u];
        uint64_t lo = ou.lo;
        while (lo) {
            int v = __builtin_ctzll(lo);
            lo &= lo - 1ULL;
            if (dp[u] + 1 > dp[v]) dp[v] = dp[u] + 1;
            if (--in_deg[v] == 0) queue[tail++] = v;
        }
        uint64_t hi = ou.hi;
        while (hi) {
            int v = 64 + __builtin_ctzll(hi);
            hi &= hi - 1ULL;
            if (dp[u] + 1 > dp[v]) dp[v] = dp[u] + 1;
            if (--in_deg[v] == 0) queue[tail++] = v;
        }
    }
    return best;
}

static inline double f2_dim(double d) {
    return exp(lgamma(d + 1.0) + lgamma(0.5 * d) - lgamma(1.5 * d)) * 0.5;
}

static double myrheim_meyer_dim_c(double ordering_fraction) {
    if (ordering_fraction >= 1.0) return 1.0;
    if (ordering_fraction <= 0.0) return 10.0;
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
    double *out_d_mm
) {
    bm128_t out_m[MAX_N], in_m[MAX_N];
    for (int i = 0; i < n; ++i) {
        out_m[i].lo = out_lo[i];
        out_m[i].hi = out_hi[i];
        in_m[i].lo = in_lo[i];
        in_m[i].hi = in_hi[i];
    }
    int comp = 0, n0 = 0, n1 = 0, n2 = 0, n3 = 0;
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
        }
    }
    int total_pairs = n * (n - 1) / 2;
    double f2 = total_pairs > 0 ? (double)comp / (double)total_pairs : 0.0;
    *out_height = compute_height_bm(n, out_m, in_m);
    *out_comp = comp;
    *out_n0 = n0;
    *out_n1 = n1;
    *out_n2 = n2;
    *out_n3 = n3;
    *out_d_mm = myrheim_meyer_dim_c(f2);
}

/* =========================================================================
 * PART 1: Exact Unlabeled Poset Enumeration & Automorphism Weighting (N <= 8)
 * plus Direct Labeled Enumeration (N <= 7)
 * ========================================================================= */

typedef struct {
    uint8_t out_m[MAX_ENUM_N];
    uint8_t in_m[MAX_ENUM_N];
    uint32_t code;
    uint32_t aut;
} iso_poset_t;

typedef struct {
    int old_color;
    int sz;
    int n_in;
    int in_cols[MAX_ENUM_N];
    int n_out;
    int out_cols[MAX_ENUM_N];
    int orig_idx;
} ref_key_t;

static void sort_int_arr(int *a, int len) {
    for (int i = 1; i < len; ++i) {
        int key = a[i];
        int j = i - 1;
        while (j >= 0 && a[j] > key) {
            a[j + 1] = a[j];
            --j;
        }
        a[j + 1] = key;
    }
}

static int cmp_ref_key(const ref_key_t *a, const ref_key_t *b) {
    if (a->old_color != b->old_color) return (a->old_color < b->old_color) ? -1 : 1;
    if (a->sz != b->sz) return (a->sz < b->sz) ? -1 : 1;
    if (a->n_in != b->n_in) return (a->n_in < b->n_in) ? -1 : 1;
    for (int i = 0; i < a->n_in; ++i) {
        if (a->in_cols[i] != b->in_cols[i]) return (a->in_cols[i] < b->in_cols[i]) ? -1 : 1;
    }
    if (a->n_out != b->n_out) return (a->n_out < b->n_out) ? -1 : 1;
    for (int i = 0; i < a->n_out; ++i) {
        if (a->out_cols[i] != b->out_cols[i]) return (a->out_cols[i] < b->out_cols[i]) ? -1 : 1;
    }
    return 0;
}

typedef struct {
    int n;
    int b;
    int sz[MAX_ENUM_N];
    uint8_t q_out[MAX_ENUM_N];
    uint8_t q_in[MAX_ENUM_N];
    uint32_t best_code;
    uint32_t q_aut;
} canon_ctx_t;

static int refine_colors(const canon_ctx_t *ctx, int *color) {
    int b = ctx->b;
    int prev_num = -1;
    for (;;) {
        ref_key_t keys[MAX_ENUM_N];
        for (int i = 0; i < b; ++i) {
            keys[i].old_color = color[i];
            keys[i].sz = ctx->sz[i];
            keys[i].orig_idx = i;
            int ni = 0, no = 0;
            uint8_t mi = ctx->q_in[i];
            while (mi) {
                int j = __builtin_ctz((unsigned)mi);
                mi &= (uint8_t)(mi - 1);
                keys[i].in_cols[ni++] = color[j];
            }
            sort_int_arr(keys[i].in_cols, ni);
            keys[i].n_in = ni;

            uint8_t mo = ctx->q_out[i];
            while (mo) {
                int j = __builtin_ctz((unsigned)mo);
                mo &= (uint8_t)(mo - 1);
                keys[i].out_cols[no++] = color[j];
            }
            sort_int_arr(keys[i].out_cols, no);
            keys[i].n_out = no;
        }
        /* Insertion sort keys[0..b-1] */
        for (int i = 1; i < b; ++i) {
            ref_key_t tmp = keys[i];
            int j = i - 1;
            while (j >= 0 && cmp_ref_key(&keys[j], &tmp) > 0) {
                keys[j + 1] = keys[j];
                --j;
            }
            keys[j + 1] = tmp;
        }
        int num_cols = 0;
        color[keys[0].orig_idx] = 0;
        for (int i = 1; i < b; ++i) {
            if (cmp_ref_key(&keys[i - 1], &keys[i]) != 0) {
                ++num_cols;
            }
            color[keys[i].orig_idx] = num_cols;
        }
        ++num_cols;
        if (num_cols == b || num_cols == prev_num) {
            return num_cols;
        }
        prev_num = num_cols;
    }
}

static uint32_t build_code_from_perm(const canon_ctx_t *ctx, const int *perm) {
    int n = ctx->n;
    int b = ctx->b;
    uint8_t exp_out[MAX_ENUM_N];
    int block_start[MAX_ENUM_N];
    int cur = 0;
    for (int t = 0; t < b; ++t) {
        block_start[t] = cur;
        cur += ctx->sz[perm[t]];
    }
    for (int t = 0; t < b; ++t) {
        int q = perm[t];
        uint8_t mask = 0;
        for (int u = t + 1; u < b; ++u) {
            if ((ctx->q_out[q] >> perm[u]) & 1) {
                int s = ctx->sz[perm[u]];
                int st = block_start[u];
                for (int k = 0; k < s; ++k) {
                    mask |= (uint8_t)(1U << (st + k));
                }
            }
        }
        for (int k = 0; k < ctx->sz[q]; ++k) {
            exp_out[block_start[t] + k] = mask;
        }
    }
    uint32_t code = 0U;
    int bit = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if ((exp_out[i] >> j) & 1) {
                code |= (1U << bit);
            }
            ++bit;
        }
    }
    return code;
}

static void search_ir(canon_ctx_t *ctx, int *color, int num_cols) {
    int b = ctx->b;
    if (num_cols == b) {
        int perm[MAX_ENUM_N];
        for (int i = 0; i < b; ++i) {
            perm[color[i]] = i;
        }
        uint32_t code = build_code_from_perm(ctx, perm);
        if (code < ctx->best_code) {
            ctx->best_code = code;
            ctx->q_aut = 1U;
        } else if (code == ctx->best_code) {
            ctx->q_aut += 1U;
        }
        return;
    }
    /* Find smallest non-singleton color class */
    int counts[MAX_ENUM_N];
    for (int c = 0; c < num_cols; ++c) counts[c] = 0;
    for (int i = 0; i < b; ++i) counts[color[i]] += 1;
    int target_c = -1;
    for (int c = 0; c < num_cols; ++c) {
        if (counts[c] > 1) {
            target_c = c;
            break;
        }
    }
    for (int v = 0; v < b; ++v) {
        if (color[v] != target_c) continue;
        int next_col[MAX_ENUM_N];
        for (int i = 0; i < b; ++i) {
            if (color[i] > target_c) {
                next_col[i] = color[i] + 1;
            } else if (color[i] == target_c) {
                next_col[i] = (i == v) ? target_c : (target_c + 1);
            } else {
                next_col[i] = color[i];
            }
        }
        int next_num = refine_colors(ctx, next_col);
        search_ir(ctx, next_col, next_num);
    }
}

static void canonicalize_poset(
    int n,
    const uint8_t *out_m,
    const uint8_t *in_m,
    uint32_t *out_code,
    uint32_t *out_aut
) {
    static const uint32_t fact[9] = {1, 1, 2, 6, 24, 120, 720, 5040, 40320};
    int tc[MAX_ENUM_N];
    int rep[MAX_ENUM_N];
    int sz[MAX_ENUM_N];
    int b = 0;
    for (int i = 0; i < n; ++i) tc[i] = -1;
    for (int i = 0; i < n; ++i) {
        if (tc[i] >= 0) continue;
        tc[i] = b;
        rep[b] = i;
        sz[b] = 1;
        for (int j = i + 1; j < n; ++j) {
            if (out_m[i] == out_m[j] && in_m[i] == in_m[j]) {
                tc[j] = b;
                sz[b] += 1;
            }
        }
        ++b;
    }

    canon_ctx_t ctx;
    ctx.n = n;
    ctx.b = b;
    for (int r = 0; r < b; ++r) {
        ctx.sz[r] = sz[r];
        uint8_t qo = 0, qi = 0;
        for (int s = 0; s < b; ++s) {
            if ((out_m[rep[r]] >> rep[s]) & 1) qo |= (uint8_t)(1U << s);
            if ((in_m[rep[r]] >> rep[s]) & 1) qi |= (uint8_t)(1U << s);
        }
        ctx.q_out[r] = qo;
        ctx.q_in[r] = qi;
    }

    /* Height below in Q */
    int q_hbelow[MAX_ENUM_N];
    int in_deg[MAX_ENUM_N];
    int queue[MAX_ENUM_N];
    int head = 0, tail = 0;
    for (int r = 0; r < b; ++r) {
        in_deg[r] = __builtin_popcount((unsigned)ctx.q_in[r]);
        q_hbelow[r] = 0;
        if (in_deg[r] == 0) queue[tail++] = r;
    }
    while (head < tail) {
        int u = queue[head++];
        uint8_t mo = ctx.q_out[u];
        while (mo) {
            int v = __builtin_ctz((unsigned)mo);
            mo &= (uint8_t)(mo - 1);
            if (q_hbelow[u] + 1 > q_hbelow[v]) q_hbelow[v] = q_hbelow[u] + 1;
            if (--in_deg[v] == 0) queue[tail++] = v;
        }
    }

    /* Initial colors ordered by q_hbelow (so every refinement order is topological) */
    int color[MAX_ENUM_N];
    int order[MAX_ENUM_N];
    for (int r = 0; r < b; ++r) order[r] = r;
    for (int i = 1; i < b; ++i) {
        int r = order[i];
        int j = i - 1;
        while (j >= 0 && q_hbelow[order[j]] > q_hbelow[r]) {
            order[j + 1] = order[j];
            --j;
        }
        order[j + 1] = r;
    }
    int num_cols = 0;
    color[order[0]] = 0;
    for (int i = 1; i < b; ++i) {
        if (q_hbelow[order[i]] != q_hbelow[order[i - 1]]) ++num_cols;
        color[order[i]] = num_cols;
    }
    num_cols = refine_colors(&ctx, color);

    ctx.best_code = 0xFFFFFFFFU;
    ctx.q_aut = 0U;
    search_ir(&ctx, color, num_cols);

    uint32_t prod_fact = 1U;
    for (int r = 0; r < b; ++r) {
        prod_fact *= fact[sz[r]];
    }
    *out_code = ctx.best_code;
    *out_aut = ctx.q_aut * prod_fact;
}

static void decode_poset_u8(int n, uint32_t code, uint8_t *out_m, uint8_t *in_m) {
    for (int i = 0; i < n; ++i) {
        out_m[i] = 0;
        in_m[i] = 0;
    }
    int bit = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if ((code >> bit) & 1U) {
                out_m[i] |= (uint8_t)(1U << j);
                in_m[j] |= (uint8_t)(1U << i);
            }
            ++bit;
        }
    }
}

/* Build all isomorphism classes for N <= 8 into out_list (capacity >= 17000).
 * Returns number of isomorphism classes, or -1 on error.
 */
static int generate_iso_classes(int target_n, iso_poset_t *out_list, int max_cap) {
    if (target_n < 1 || target_n > MAX_ENUM_N) return -1;
    iso_poset_t *prev = (iso_poset_t *)malloc(2100 * sizeof(iso_poset_t));
    iso_poset_t *curr = out_list;
    if (!prev) return -1;

    /* N = 1 */
    prev[0].out_m[0] = 0;
    prev[0].in_m[0] = 0;
    prev[0].code = 0U;
    prev[0].aut = 1U;
    int prev_cnt = 1;

    if (target_n == 1) {
        curr[0] = prev[0];
        free(prev);
        return 1;
    }

    const int ht_size = 1 << 17; /* 131072 slots */
    uint32_t *ht_code = (uint32_t *)malloc((size_t)ht_size * sizeof(uint32_t));
    uint8_t *ht_used = (uint8_t *)malloc((size_t)ht_size * sizeof(uint8_t));
    if (!ht_code || !ht_used) {
        free(prev);
        free(ht_code);
        free(ht_used);
        return -1;
    }

    iso_poset_t *scratch = (target_n == MAX_ENUM_N) ? curr : (iso_poset_t *)malloc(2100 * sizeof(iso_poset_t));
    if (!scratch) {
        free(prev);
        free(ht_code);
        free(ht_used);
        return -1;
    }

    for (int n = 2; n <= target_n; ++n) {
        memset(ht_used, 0, (size_t)ht_size);
        iso_poset_t *dst = (n == target_n) ? curr : scratch;
        int dst_cnt = 0;
        int n_prev = n - 1;
        unsigned full_masks = 1U << n_prev;

        for (int p = 0; p < prev_cnt; ++p) {
            const uint8_t *q_out = prev[p].out_m;
            const uint8_t *q_in = prev[p].in_m;
            for (unsigned d = 0; d < full_masks; ++d) {
                /* Check if d is a down-set of prev[p] */
                int valid = 1;
                unsigned tmp = d;
                while (tmp) {
                    int u = __builtin_ctz(tmp);
                    tmp &= tmp - 1U;
                    if (((unsigned)q_in[u] & ~d) != 0U) {
                        valid = 0;
                        break;
                    }
                }
                if (!valid) continue;

                uint8_t new_out[MAX_ENUM_N];
                uint8_t new_in[MAX_ENUM_N];
                for (int i = 0; i < n_prev; ++i) {
                    new_out[i] = q_out[i];
                    new_in[i] = q_in[i];
                    if ((d >> i) & 1U) {
                        new_out[i] |= (uint8_t)(1U << n_prev);
                    }
                }
                new_out[n_prev] = 0;
                new_in[n_prev] = (uint8_t)d;

                uint32_t code = 0U, aut = 0U;
                canonicalize_poset(n, new_out, new_in, &code, &aut);

                /* Open-addressing lookup */
                uint32_t h = (code * 2654435761U) & (uint32_t)(ht_size - 1);
                int found = 0;
                while (ht_used[h]) {
                    if (ht_code[h] == code) {
                        found = 1;
                        break;
                    }
                    h = (h + 1U) & (uint32_t)(ht_size - 1);
                }
                if (!found) {
                    if (dst_cnt >= max_cap) {
                        free(prev);
                        free(ht_code);
                        free(ht_used);
                        if (scratch != curr) free(scratch);
                        return -2;
                    }
                    ht_used[h] = 1;
                    ht_code[h] = code;
                    decode_poset_u8(n, code, dst[dst_cnt].out_m, dst[dst_cnt].in_m);
                    dst[dst_cnt].code = code;
                    dst[dst_cnt].aut = aut;
                    ++dst_cnt;
                }
            }
        }
        if (n < target_n) {
            memcpy(prev, dst, (size_t)dst_cnt * sizeof(iso_poset_t));
            prev_cnt = dst_cnt;
        } else {
            prev_cnt = dst_cnt;
        }
    }

    free(prev);
    free(ht_code);
    free(ht_used);
    if (scratch != curr) free(scratch);
    return prev_cnt;
}

/* Compute exact partition functions (Lorentzian complex & Euclidean) over ALL
 * labeled posets via isomorphism classes and N!/|Aut(P)| weights.
 *
 * out_summary (length 8):
 *   [0] n_classes
 *   [1] total_labeled
 *   [2] count_kr_le3
 *   [3] count_kr_h23
 *   [4] count_manifold_like
 *   [5] count_diamond_ge3
 *   [6] count_chain
 *   [7] count_antichain
 *
 * For each (variant v, coupling c) pair idx = v * n_couplings + c (row stride 26):
 *   0: Z_total.re, 1: Z_total.im,
 *   2: Z_kr_le3.re, 3: Z_kr_le3.im,
 *   4: Z_kr_h23.re, 5: Z_kr_h23.im,
 *   6: Z_nonkr_ge4.re, 7: Z_nonkr_ge4.im,
 *   8: Z_manifold.re, 9: Z_manifold.im,
 *  10: Z_diamond_ge3.re, 11: Z_diamond_ge3.im,
 *  12: Z_chain.re, 13: Z_chain.im,
 *  14: Z_antichain.re, 15: Z_antichain.im,
 *  16: Euc_total (log-sum-exp shifted by min_S; ratios invariant!),
 *  17: Euc_kr_le3_prob,
 *  18: Euc_kr_h23_prob,
 *  19: Euc_nonkr_ge4_prob,
 *  20: Euc_manifold_prob,
 *  21: Euc_diamond_ge3_prob,
 *  22: Euc_chain_prob,
 *  23: Euc_antichain_prob,
 *  24: Z_sign_flipped_abs_diff (max ||Z(+S)| - |Z(-S)|| check),
 *  25: mean_S_uniform
 */
static inline void neumaier_add(double *sum, double *comp, double x) {
    double t = *sum + x;
    if (fabs(*sum) >= fabs(x)) {
        *comp += (*sum - t) + x;
    } else {
        *comp += (x - t) + *sum;
    }
    *sum = t;
}

static inline void neumaier_cadd(double *re_sum, double *re_comp, double *im_sum, double *im_comp, double complex z) {
    neumaier_add(re_sum, re_comp, creal(z));
    neumaier_add(im_sum, im_comp, cimag(z));
}

int exact_iso_partition_c(
    int n,
    int n_variants,
    const double *f_tables,   /* n_variants * (n + 1) */
    const double *coeffs,     /* n_variants */
    const double *offsets,    /* n_variants */
    int n_couplings,
    const double *couplings,  /* 1/hbar or beta */
    double *out_summary,      /* len 8 */
    double *out_grid          /* n_variants * n_couplings * 26 */
) {
    static const double fact[9] = {1.0, 1.0, 2.0, 6.0, 24.0, 120.0, 720.0, 5040.0, 40320.0};
    if (n < 1 || n > MAX_ENUM_N) return -1;
    iso_poset_t *classes = (iso_poset_t *)malloc(17500 * sizeof(iso_poset_t));
    if (!classes) return -2;

    int n_cls = generate_iso_classes(n, classes, 17500);
    if (n_cls < 0) {
        free(classes);
        return -3;
    }

    int n_pairs = n_variants * n_couplings;
    memset(out_grid, 0, (size_t)(n_pairs * 26) * sizeof(double));

    double total_lab = 0.0;
    double cnt_kr_le3 = 0.0, cnt_kr_h23 = 0.0, cnt_man = 0.0, cnt_diam = 0.0;
    double cnt_chain = 0.0, cnt_anti = 0.0;

    /* Precompute S values and structural flags per class */
    double *weights = (double *)malloc((size_t)n_cls * sizeof(double));
    uint8_t *flags = (uint8_t *)malloc((size_t)n_cls * sizeof(uint8_t));
    double *s_vals = (double *)malloc((size_t)n_cls * (size_t)n_variants * sizeof(double));
    double *min_s = (double *)malloc((size_t)n_variants * sizeof(double));
    if (!weights || !flags || !s_vals || !min_s) {
        free(classes); free(weights); free(flags); free(s_vals); free(min_s);
        return -4;
    }
    for (int v = 0; v < n_variants; ++v) min_s[v] = 1e30;

    for (int idx = 0; idx < n_cls; ++idx) {
        double w = fact[n] / (double)classes[idx].aut;
        weights[idx] = w;
        total_lab += w;

        bm128_t om[MAX_ENUM_N], im[MAX_ENUM_N];
        for (int i = 0; i < n; ++i) {
            om[i].lo = (uint64_t)classes[idx].out_m[i];
            om[i].hi = 0ULL;
            im[i].lo = (uint64_t)classes[idx].in_m[i];
            im[i].hi = 0ULL;
        }
        int h = compute_height_bm(n, om, im);
        int comp = 0;
        for (int i = 0; i < n; ++i) {
            comp += __builtin_popcount((unsigned)classes[idx].out_m[i]);
        }
        int total_pairs = n * (n - 1) / 2;
        double f2 = total_pairs > 0 ? (double)comp / (double)total_pairs : 0.0;
        double d_mm = myrheim_meyer_dim_c(f2);

        uint8_t fl = 0;
        if (h <= 3) { fl |= 1U; cnt_kr_le3 += w; }
        if (h == 2 || h == 3) { fl |= 2U; cnt_kr_h23 += w; }
        if (h >= 4 && h < n && d_mm >= 1.4 && d_mm <= 4.6) { fl |= 4U; cnt_man += w; }
        if (h >= 3 && h < n && d_mm >= 1.4 && d_mm <= 4.6) { fl |= 8U; cnt_diam += w; }
        if (h == n) { fl |= 16U; cnt_chain += w; }
        if (h == 1) { fl |= 32U; cnt_anti += w; }
        flags[idx] = fl;

        for (int v = 0; v < n_variants; ++v) {
            const double *ft = f_tables + v * (n + 1);
            double sv = bdg_action_bm(n, om, im, ft, coeffs[v], offsets[v]);
            s_vals[idx * n_variants + v] = sv;
            if (sv < min_s[v]) min_s[v] = sv;
        }
    }

    out_summary[0] = (double)n_cls;
    out_summary[1] = total_lab;
    out_summary[2] = cnt_kr_le3;
    out_summary[3] = cnt_kr_h23;
    out_summary[4] = cnt_man;
    out_summary[5] = cnt_diam;
    out_summary[6] = cnt_chain;
    out_summary[7] = cnt_anti;

    for (int v = 0; v < n_variants; ++v) {
        double mean_s = 0.0;
        for (int idx = 0; idx < n_cls; ++idx) {
            mean_s += weights[idx] * s_vals[idx * n_variants + v];
        }
        mean_s /= total_lab;

        for (int c = 0; c < n_couplings; ++c) {
            double k_val = couplings[c];
            double z_tot_re = 0.0, z_tot_rc = 0.0, z_tot_im = 0.0, z_tot_ic = 0.0;
            double z_flip_re = 0.0, z_flip_rc = 0.0, z_flip_im = 0.0, z_flip_ic = 0.0;
            double complex z_kr_le3 = 0.0, z_kr_h23 = 0.0, z_nonkr = 0.0;
            double complex z_man = 0.0, z_diam = 0.0, z_chain = 0.0, z_anti = 0.0;
            double e_tot = 0.0, e_kr_le3 = 0.0, e_kr_h23 = 0.0, e_nonkr = 0.0;
            double e_man = 0.0, e_diam = 0.0, e_chain = 0.0, e_anti = 0.0;

            for (int idx = 0; idx < n_cls; ++idx) {
                double w = weights[idx];
                double sv = s_vals[idx * n_variants + v];
                double angle = k_val * sv;
                double cs = cos(angle);
                double sn = sin(angle);
                double complex phase = cs + I * sn;
                double complex wz = w * phase;
                neumaier_cadd(&z_tot_re, &z_tot_rc, &z_tot_im, &z_tot_ic, wz);
                neumaier_cadd(&z_flip_re, &z_flip_rc, &z_flip_im, &z_flip_ic, w * (cs - I * sn));

                double ew = w * exp(-k_val * (sv - min_s[v]));
                e_tot += ew;

                uint8_t fl = flags[idx];
                if (fl & 1U) { z_kr_le3 += wz; e_kr_le3 += ew; }
                else { z_nonkr += wz; e_nonkr += ew; }
                if (fl & 2U) { z_kr_h23 += wz; e_kr_h23 += ew; }
                if (fl & 4U) { z_man += wz; e_man += ew; }
                if (fl & 8U) { z_diam += wz; e_diam += ew; }
                if (fl & 16U) { z_chain += wz; e_chain += ew; }
                if (fl & 32U) { z_anti += wz; e_anti += ew; }
            }
            double complex z_tot = (z_tot_re + z_tot_rc) + I * (z_tot_im + z_tot_ic);
            double complex z_flip = (z_flip_re + z_flip_rc) + I * (z_flip_im + z_flip_ic);

            double *row = out_grid + (v * n_couplings + c) * 26;
            row[0] = creal(z_tot); row[1] = cimag(z_tot);
            row[2] = creal(z_kr_le3); row[3] = cimag(z_kr_le3);
            row[4] = creal(z_kr_h23); row[5] = cimag(z_kr_h23);
            row[6] = creal(z_nonkr); row[7] = cimag(z_nonkr);
            row[8] = creal(z_man); row[9] = cimag(z_man);
            row[10] = creal(z_diam); row[11] = cimag(z_diam);
            row[12] = creal(z_chain); row[13] = cimag(z_chain);
            row[14] = creal(z_anti); row[15] = cimag(z_anti);
            row[16] = e_tot;
            row[17] = e_kr_le3 / e_tot;
            row[18] = e_kr_h23 / e_tot;
            row[19] = e_nonkr / e_tot;
            row[20] = e_man / e_tot;
            row[21] = e_diam / e_tot;
            row[22] = e_chain / e_tot;
            row[23] = e_anti / e_tot;
            row[24] = fabs(cabs(z_tot) - cabs(z_flip));
            row[25] = mean_s;
        }
    }

    free(classes); free(weights); free(flags); free(s_vals); free(min_s);
    return 0;
}

/* Direct labeled poset enumeration via exact minimal-layer (M, Q, U(x)) bijection
 * for N <= 7 (cross-check against isomorphism-weighted sum!).
 */
typedef struct {
    uint8_t out_m[7];
    uint8_t in_m[7];
    uint8_t min_mask;
    uint8_t upsets[128];
    int n_upsets;
} labeled_q_t;

typedef struct {
    int n;
    int n_variants;
    const double *f_tables;
    const double *coeffs;
    const double *offsets;
    int n_couplings;
    const double *couplings;
    double *out_z; /* n_variants * n_couplings * 2 */
    double total_count;
} direct_ctx_t;

static void build_labeled_posets_le6(
    int target_k,
    labeled_q_t **levels_out,
    int *level_counts
) {
    /* levels_out[k] stores all labeled posets on {0..k-1} for k=0..target_k */
    static const int max_cnt[7] = {1, 1, 3, 19, 219, 4231, 130023};
    for (int k = 0; k <= target_k; ++k) {
        levels_out[k] = (labeled_q_t *)malloc((size_t)max_cnt[k] * sizeof(labeled_q_t));
        level_counts[k] = 0;
    }
    /* k = 0 */
    memset(&levels_out[0][0], 0, sizeof(labeled_q_t));
    levels_out[0][0].upsets[0] = 0;
    levels_out[0][0].n_upsets = 1;
    level_counts[0] = 1;

    for (int k = 1; k <= target_k; ++k) {
        unsigned full = (1U << k) - 1U;
        for (unsigned m_mask = 1U; m_mask <= full; ++m_mask) {
            int m_verts[7], r_verts[7];
            int m = 0, r = 0;
            for (int i = 0; i < k; ++i) {
                if ((m_mask >> i) & 1U) m_verts[m++] = i;
                else r_verts[r++] = i;
            }
            int q_cnt = level_counts[r];
            for (int qi = 0; qi < q_cnt; ++qi) {
                const labeled_q_t *q = &levels_out[r][qi];
                /* Enumerate m-tuples of upsets of q whose union covers q->min_mask */
                int idx_stack[7];
                uint8_t cov_stack[8];
                for (int i = 0; i < 7; ++i) idx_stack[i] = 0;
                cov_stack[0] = 0;
                int depth = 0;
                for (;;) {
                    if (depth == m) {
                        if ((cov_stack[m] & q->min_mask) == q->min_mask) {
                            labeled_q_t *dst = &levels_out[k][level_counts[k]++];
                            memset(dst, 0, sizeof(labeled_q_t));
                            dst->min_mask = (uint8_t)m_mask;
                            /* Copy Q relations mapped through r_verts */
                            for (int a = 0; a < r; ++a) {
                                uint8_t mo = q->out_m[a];
                                while (mo) {
                                    int b = __builtin_ctz((unsigned)mo);
                                    mo &= (uint8_t)(mo - 1);
                                    int ga = r_verts[a], gb = r_verts[b];
                                    dst->out_m[ga] |= (uint8_t)(1U << gb);
                                    dst->in_m[gb] |= (uint8_t)(1U << ga);
                                }
                            }
                            /* Add M -> Q relations */
                            for (int mi = 0; mi < m; ++mi) {
                                int gm = m_verts[mi];
                                uint8_t um = q->upsets[idx_stack[mi]];
                                while (um) {
                                    int b = __builtin_ctz((unsigned)um);
                                    um &= (uint8_t)(um - 1);
                                    int gb = r_verts[b];
                                    dst->out_m[gm] |= (uint8_t)(1U << gb);
                                    dst->in_m[gb] |= (uint8_t)(1U << gm);
                                }
                            }
                            /* Compute upsets of dst for all k <= target_k */
                            {
                                unsigned ufull = 1U << k;
                                int nu = 0;
                                for (unsigned u = 0; u < ufull; ++u) {
                                    int ok = 1;
                                    unsigned tmp = u;
                                    while (tmp) {
                                        int x = __builtin_ctz(tmp);
                                        tmp &= tmp - 1U;
                                        if (((unsigned)dst->out_m[x] & ~u) != 0U) {
                                            ok = 0;
                                            break;
                                        }
                                    }
                                    if (ok) dst->upsets[nu++] = (uint8_t)u;
                                }
                                dst->n_upsets = nu;
                            }
                        }
                        --depth;
                        if (depth < 0) break;
                        idx_stack[depth] += 1;
                    } else {
                        if (idx_stack[depth] >= q->n_upsets) {
                            idx_stack[depth] = 0;
                            --depth;
                            if (depth < 0) break;
                            idx_stack[depth] += 1;
                        } else {
                            cov_stack[depth + 1] = (uint8_t)(cov_stack[depth] | q->upsets[idx_stack[depth]]);
                            ++depth;
                            if (depth < m) idx_stack[depth] = 0;
                        }
                    }
                }
            }
        }
    }
}

int exact_direct_labeled_partition_c(
    int n,
    int n_variants,
    const double *f_tables,
    const double *coeffs,
    const double *offsets,
    int n_couplings,
    const double *couplings,
    double *out_count,
    double *out_z /* n_variants * n_couplings * 2 */
) {
    if (n < 1 || n > 7) return -1;
    labeled_q_t *levels[7];
    int counts[7];
    build_labeled_posets_le6(n - 1, levels, counts);

    int n_pairs = n_variants * n_couplings;
    memset(out_z, 0, (size_t)(n_pairs * 2) * sizeof(double));
    double *out_c = (double *)calloc((size_t)(n_pairs * 2), sizeof(double));
    if (!out_c) {
        for (int k = 0; k < n; ++k) free(levels[k]);
        return -2;
    }
    double total_cnt = 0.0;

    unsigned full = (1U << n) - 1U;
    for (unsigned m_mask = 1U; m_mask <= full; ++m_mask) {
        int m_verts[7], r_verts[7];
        int m = 0, r = 0;
        for (int i = 0; i < n; ++i) {
            if ((m_mask >> i) & 1U) m_verts[m++] = i;
            else r_verts[r++] = i;
        }
        int q_cnt = counts[r];
        for (int qi = 0; qi < q_cnt; ++qi) {
            const labeled_q_t *q = &levels[r][qi];
            int idx_stack[7];
            uint8_t cov_stack[8];
            for (int i = 0; i < 7; ++i) idx_stack[i] = 0;
            cov_stack[0] = 0;
            int depth = 0;
            for (;;) {
                if (depth == m) {
                    if ((cov_stack[m] & q->min_mask) == q->min_mask) {
                        total_cnt += 1.0;
                        bm128_t om[7], im[7];
                        for (int i = 0; i < n; ++i) {
                            om[i].lo = 0ULL; om[i].hi = 0ULL;
                            im[i].lo = 0ULL; im[i].hi = 0ULL;
                        }
                        for (int a = 0; a < r; ++a) {
                            uint8_t mo = q->out_m[a];
                            while (mo) {
                                int b = __builtin_ctz((unsigned)mo);
                                mo &= (uint8_t)(mo - 1);
                                int ga = r_verts[a], gb = r_verts[b];
                                om[ga].lo |= (1ULL << gb);
                                im[gb].lo |= (1ULL << ga);
                            }
                        }
                        for (int mi = 0; mi < m; ++mi) {
                            int gm = m_verts[mi];
                            uint8_t um = q->upsets[idx_stack[mi]];
                            while (um) {
                                int b = __builtin_ctz((unsigned)um);
                                um &= (uint8_t)(um - 1);
                                int gb = r_verts[b];
                                om[gm].lo |= (1ULL << gb);
                                im[gb].lo |= (1ULL << gm);
                            }
                        }
                        for (int v = 0; v < n_variants; ++v) {
                            const double *ft = f_tables + v * (n + 1);
                            double sv = bdg_action_bm(n, om, im, ft, coeffs[v], offsets[v]);
                            for (int c = 0; c < n_couplings; ++c) {
                                double angle = couplings[c] * sv;
                                double complex ph = cos(angle) + I * sin(angle);
                                int oidx = (v * n_couplings + c) * 2;
                                neumaier_cadd(&out_z[oidx], &out_c[oidx], &out_z[oidx + 1], &out_c[oidx + 1], ph);
                            }
                        }
                    }
                    --depth;
                    if (depth < 0) break;
                    idx_stack[depth] += 1;
                } else {
                    if (idx_stack[depth] >= q->n_upsets) {
                        idx_stack[depth] = 0;
                        --depth;
                        if (depth < 0) break;
                        idx_stack[depth] += 1;
                    } else {
                        cov_stack[depth + 1] = (uint8_t)(cov_stack[depth] | q->upsets[idx_stack[depth]]);
                        ++depth;
                        if (depth < m) idx_stack[depth] = 0;
                    }
                }
            }
        }
    }

    for (int i = 0; i < n_pairs * 2; ++i) {
        out_z[i] += out_c[i];
    }
    free(out_c);
    for (int k = 0; k < n; ++k) free(levels[k]);
    *out_count = total_cnt;
    return 0;
}

/* =========================================================================
 * PART 2: Sign-Problem Wall Scaling (Omega_2D i.i.d. vs Unconstrained MCMC)
 * ========================================================================= */

static void build_omega2d_sample(
    int n,
    rng256_t *rng,
    bm128_t *out_m,
    bm128_t *in_m
) {
    int p1[MAX_N], p2[MAX_N], r1[MAX_N], r2[MAX_N];
    for (int i = 0; i < n; ++i) {
        p1[i] = i;
        p2[i] = i;
    }
    for (int i = n - 1; i > 0; --i) {
        int j1 = rng_randrange(rng, i + 1);
        int t1 = p1[i]; p1[i] = p1[j1]; p1[j1] = t1;
        int j2 = rng_randrange(rng, i + 1);
        int t2 = p2[i]; p2[i] = p2[j2]; p2[j2] = t2;
    }
    for (int pos = 0; pos < n; ++pos) {
        r1[p1[pos]] = pos;
        r2[p2[pos]] = pos;
    }
    for (int i = 0; i < n; ++i) {
        out_m[i].lo = 0ULL; out_m[i].hi = 0ULL;
        in_m[i].lo = 0ULL; in_m[i].hi = 0ULL;
    }
    for (int i = 0; i < n; ++i) {
        int r1i = r1[i], r2i = r2[i];
        for (int j = 0; j < n; ++j) {
            if (i != j && r1i < r1[j] && r2i < r2[j]) {
                bm_set(&out_m[i], j);
                bm_set(&in_m[j], i);
            }
        }
    }
}

/* Measure phase-quenched <exp(i * S_BD / hbar)>_pq on Omega_2D or Unconstrained P_N.
 *
 * For each variant v:
 *   out_var_s[v] = Var(S_v), out_mean_s[v] = E[S_v]
 * For each (v, c): (stride 4 doubles):
 *   0: mean_re, 1: mean_im, 2: mc_se_abs (standard error accounting for chain means),
 *   3: unbiased_abs2 (|<z>|^2 - sigma^2 unbiased estimator)
 */
int sample_phase_scaling_c(
    int n,
    int ensemble_type,        /* 0: Omega_2D iid, 1: Unconstrained beta=0 MCMC */
    int n_samples_per_chain,
    int n_chains,
    int burn_in_sweeps,
    int steps_per_sweep,
    int n_variants,
    const double *f_tables,
    const double *coeffs,
    const double *offsets,
    int n_couplings,
    const double *couplings,
    uint64_t seed,
    double *out_mean_s,       /* len n_variants */
    double *out_var_s,        /* len n_variants */
    double *out_kr_frac,      /* len 1 */
    double *out_phase_grid    /* n_variants * n_couplings * 4 */
) {
    if (n < 2 || n > MAX_N || n_chains < 1 || n_samples_per_chain < 1) return -1;
    int n_pairs = n_variants * n_couplings;

    double *sum_s = (double *)calloc((size_t)n_variants, sizeof(double));
    double *sum_s2 = (double *)calloc((size_t)n_variants, sizeof(double));
    double *tot_re = (double *)calloc((size_t)n_pairs, sizeof(double));
    double *tot_im = (double *)calloc((size_t)n_pairs, sizeof(double));
    double *chain_re = (double *)calloc((size_t)(n_chains * n_pairs), sizeof(double));
    double *chain_im = (double *)calloc((size_t)(n_chains * n_pairs), sizeof(double));
    if (!sum_s || !sum_s2 || !tot_re || !tot_im || !chain_re || !chain_im) {
        free(sum_s); free(sum_s2); free(tot_re); free(tot_im); free(chain_re); free(chain_im);
        return -2;
    }

    rng256_t rng;
    rng_seed(&rng, seed);

    double kr_cnt = 0.0;
    long long total_samples = (long long)n_chains * (long long)n_samples_per_chain;

    for (int ch = 0; ch < n_chains; ++ch) {
        bm128_t out_m[MAX_N], in_m[MAX_N];
        if (ensemble_type == 1) {
            /* Diverse initializations across chains: antichain, kr2, chain_1d, random 2D */
            for (int i = 0; i < n; ++i) {
                out_m[i].lo = 0ULL; out_m[i].hi = 0ULL;
                in_m[i].lo = 0ULL; in_m[i].hi = 0ULL;
            }
            int mode = ch % 4;
            if (mode == 1) {
                int half = n / 2;
                for (int i = 0; i < half; ++i) {
                    for (int j = half; j < n; ++j) {
                        bm_set(&out_m[i], j);
                        bm_set(&in_m[j], i);
                    }
                }
            } else if (mode == 2) {
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        bm_set(&out_m[i], j);
                        bm_set(&in_m[j], i);
                    }
                }
            } else if (mode == 3) {
                build_omega2d_sample(n, &rng, out_m, in_m);
            }
            /* Burn-in at beta = 0 */
            for (int sw = 0; sw < burn_in_sweeps; ++sw) {
                for (int st = 0; st < steps_per_sweep; ++st) {
                    int u = rng_randrange(&rng, n);
                    int v = rng_randrange(&rng, n - 1);
                    if (v >= u) v += 1;
                    if (bm_test(out_m[u], v)) {
                        if (!bm_and_nonzero(out_m[u], in_m[v])) {
                            bm_clear(&out_m[u], v);
                            bm_clear(&in_m[v], u);
                        }
                    } else {
                        if (!bm_test(out_m[v], u) &&
                            !bm_andnot_nonzero(in_m[u], in_m[v]) &&
                            !bm_andnot_nonzero(out_m[v], out_m[u])) {
                            bm_set(&out_m[u], v);
                            bm_set(&in_m[v], u);
                        }
                    }
                }
            }
        }

        for (int sp = 0; sp < n_samples_per_chain; ++sp) {
            if (ensemble_type == 0) {
                build_omega2d_sample(n, &rng, out_m, in_m);
            } else {
                for (int st = 0; st < steps_per_sweep; ++st) {
                    int u = rng_randrange(&rng, n);
                    int v = rng_randrange(&rng, n - 1);
                    if (v >= u) v += 1;
                    if (bm_test(out_m[u], v)) {
                        if (!bm_and_nonzero(out_m[u], in_m[v])) {
                            bm_clear(&out_m[u], v);
                            bm_clear(&in_m[v], u);
                        }
                    } else {
                        if (!bm_test(out_m[v], u) &&
                            !bm_andnot_nonzero(in_m[u], in_m[v]) &&
                            !bm_andnot_nonzero(out_m[v], out_m[u])) {
                            bm_set(&out_m[u], v);
                            bm_set(&in_m[v], u);
                        }
                    }
                }
            }

            int h = compute_height_bm(n, out_m, in_m);
            if (h <= 3) kr_cnt += 1.0;

            for (int v = 0; v < n_variants; ++v) {
                const double *ft = f_tables + v * (n + 1);
                double sv = bdg_action_bm(n, out_m, in_m, ft, coeffs[v], offsets[v]);
                sum_s[v] += sv;
                sum_s2[v] += sv * sv;
                for (int c = 0; c < n_couplings; ++c) {
                    double angle = couplings[c] * sv;
                    double re = cos(angle);
                    double im = sin(angle);
                    int pidx = v * n_couplings + c;
                    tot_re[pidx] += re;
                    tot_im[pidx] += im;
                    chain_re[ch * n_pairs + pidx] += re;
                    chain_im[ch * n_pairs + pidx] += im;
                }
            }
        }
    }

    double inv_tot = 1.0 / (double)total_samples;
    double inv_ch = 1.0 / (double)n_samples_per_chain;
    *out_kr_frac = kr_cnt * inv_tot;

    for (int v = 0; v < n_variants; ++v) {
        double ms = sum_s[v] * inv_tot;
        double vs = (sum_s2[v] * inv_tot) - (ms * ms);
        out_mean_s[v] = ms;
        out_var_s[v] = vs > 0.0 ? vs : 0.0;

        for (int c = 0; c < n_couplings; ++c) {
            int pidx = v * n_couplings + c;
            double mre = tot_re[pidx] * inv_tot;
            double mim = tot_im[pidx] * inv_tot;
            double var_between = 0.0;
            if (n_chains > 1) {
                double s2_re = 0.0, s2_im = 0.0;
                for (int ch = 0; ch < n_chains; ++ch) {
                    double cre = chain_re[ch * n_pairs + pidx] * inv_ch - mre;
                    double cim = chain_im[ch * n_pairs + pidx] * inv_ch - mim;
                    s2_re += cre * cre;
                    s2_im += cim * cim;
                }
                var_between = (s2_re + s2_im) / (double)(n_chains * (n_chains - 1));
            } else {
                var_between = (1.0 - (mre * mre + mim * mim)) * inv_tot;
                if (var_between < 0.0) var_between = 0.0;
            }
            double *o = out_phase_grid + pidx * 4;
            o[0] = mre;
            o[1] = mim;
            o[2] = sqrt(var_between);
            double abs2_unbiased = (mre * mre + mim * mim) - var_between;
            o[3] = abs2_unbiased > 0.0 ? abs2_unbiased : 0.0;
        }
    }

    free(sum_s); free(sum_s2); free(tot_re); free(tot_im); free(chain_re); free(chain_im);
    return 0;
}

/* =========================================================================
 * PART 3: Discrete Steepest-Descent Phase Damping & Local Hasse Ball
 * ========================================================================= */

/* Evaluate exact local Hasse neighborhood <|Delta S|^2>_Hasse and 1-step
 * local interference coherence for a given poset.
 */
static void eval_hasse_grad_bm(
    int n,
    const bm128_t *out_m,
    const bm128_t *in_m,
    const double *f_table,
    double coeff,
    double cur_s,
    double inv_hbar,
    double *out_mean_ds2,
    double complex *out_ball_avg,
    int *out_deg
) {
    double sum_ds2 = 0.0;
    double complex sum_ball = cexp(I * (inv_hbar * cur_s));
    int deg = 0;

    bm128_t work_out[MAX_N], work_in[MAX_N];
    for (int i = 0; i < n; ++i) {
        work_out[i] = out_m[i];
        work_in[i] = in_m[i];
    }

    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < n; ++v) {
            if (u == v) continue;
            if (bm_test(out_m[u], v)) {
                if (!bm_and_nonzero(out_m[u], in_m[v])) {
                    /* Valid Hasse link removal u -> v */
                    bm_clear(&work_out[u], v);
                    bm_clear(&work_in[v], u);
                    double ds = -delta_s_add_link_bm(work_out, work_in, u, v, f_table, coeff);
                    bm_set(&work_out[u], v);
                    bm_set(&work_in[v], u);
                    sum_ds2 += ds * ds;
                    sum_ball += cexp(I * (inv_hbar * (cur_s + ds)));
                    deg += 1;
                }
            } else if (!bm_test(out_m[v], u)) {
                if (!bm_andnot_nonzero(in_m[u], in_m[v]) &&
                    !bm_andnot_nonzero(out_m[v], out_m[u])) {
                    /* Valid Hasse link addition u -> v */
                    double ds = delta_s_add_link_bm(out_m, in_m, u, v, f_table, coeff);
                    sum_ds2 += ds * ds;
                    sum_ball += cexp(I * (inv_hbar * (cur_s + ds)));
                    deg += 1;
                }
            }
        }
    }

    *out_deg = deg;
    *out_mean_ds2 = deg > 0 ? sum_ds2 / (double)deg : 0.0;
    *out_ball_avg = sum_ball / (double)(deg + 1);
}

/* Exact isomorphism-weighted steepest-descent damping test on N <= 8.
 *
 * out_grid (n_variants * n_alphas * 12):
 *   0: Z_all.re, 1: Z_all.im,
 *   2: Z_kr_h23.re, 3: Z_kr_h23.im,
 *   4: Z_diam_ge3.re, 5: Z_diam_ge3.im,
 *   6: mean_weight_all,
 *   7: mean_weight_kr_h23,
 *   8: mean_weight_diam_ge3,
 *   9: mean_ds2_kr_h23,
 *  10: mean_ds2_diam_ge3,
 *  11: max_sign_flip_diff (|Z(+S)| - |Z(-S)|)
 */
int exact_steepest_descent_c(
    int n,
    int n_variants,
    const double *f_tables,
    const double *coeffs,
    const double *offsets,
    double inv_hbar,
    int n_alphas,
    const double *alphas,
    double *out_grid
) {
    static const double fact[9] = {1.0, 1.0, 2.0, 6.0, 24.0, 120.0, 720.0, 5040.0, 40320.0};
    if (n < 2 || n > MAX_ENUM_N) return -1;
    iso_poset_t *classes = (iso_poset_t *)malloc(17500 * sizeof(iso_poset_t));
    if (!classes) return -2;

    int n_cls = generate_iso_classes(n, classes, 17500);
    if (n_cls < 0) {
        free(classes);
        return -3;
    }

    memset(out_grid, 0, (size_t)(n_variants * n_alphas * 12) * sizeof(double));

    double total_w = 0.0, kr_w = 0.0, diam_w = 0.0;
    double *weights = (double *)malloc((size_t)n_cls * sizeof(double));
    uint8_t *flags = (uint8_t *)malloc((size_t)n_cls * sizeof(uint8_t));
    if (!weights || !flags) {
        free(classes); free(weights); free(flags);
        return -4;
    }

    for (int idx = 0; idx < n_cls; ++idx) {
        double w = fact[n] / (double)classes[idx].aut;
        weights[idx] = w;
        total_w += w;
        bm128_t om[MAX_ENUM_N], im[MAX_ENUM_N];
        for (int i = 0; i < n; ++i) {
            om[i].lo = (uint64_t)classes[idx].out_m[i]; om[i].hi = 0ULL;
            im[i].lo = (uint64_t)classes[idx].in_m[i]; im[i].hi = 0ULL;
        }
        int h = compute_height_bm(n, om, im);
        int comp = 0;
        for (int i = 0; i < n; ++i) comp += __builtin_popcount((unsigned)classes[idx].out_m[i]);
        int tp = n * (n - 1) / 2;
        double d_mm = myrheim_meyer_dim_c(tp > 0 ? (double)comp / (double)tp : 0.0);
        uint8_t fl = 0;
        if (h == 2 || h == 3) { fl |= 1U; kr_w += w; }
        if (h >= 3 && h < n && d_mm >= 1.4 && d_mm <= 4.6) { fl |= 2U; diam_w += w; }
        flags[idx] = fl;
    }

    for (int v = 0; v < n_variants; ++v) {
        const double *ft = f_tables + v * (n + 1);
        double coeff = coeffs[v];
        double offset = offsets[v];

        double *s_arr = (double *)malloc((size_t)n_cls * sizeof(double));
        double *ds2_arr = (double *)malloc((size_t)n_cls * sizeof(double));
        if (!s_arr || !ds2_arr) {
            free(s_arr); free(ds2_arr); free(classes); free(weights); free(flags);
            return -5;
        }
        double mean_ds2_kr = 0.0, mean_ds2_diam = 0.0;

        for (int idx = 0; idx < n_cls; ++idx) {
            bm128_t om[MAX_ENUM_N], im[MAX_ENUM_N];
            for (int i = 0; i < n; ++i) {
                om[i].lo = (uint64_t)classes[idx].out_m[i]; om[i].hi = 0ULL;
                im[i].lo = (uint64_t)classes[idx].in_m[i]; im[i].hi = 0ULL;
            }
            double sv = bdg_action_bm(n, om, im, ft, coeff, offset);
            double ds2 = 0.0;
            double complex ball = 0.0;
            int deg = 0;
            eval_hasse_grad_bm(n, om, im, ft, coeff, sv, inv_hbar, &ds2, &ball, &deg);
            s_arr[idx] = sv;
            ds2_arr[idx] = ds2;
            if (flags[idx] & 1U) mean_ds2_kr += weights[idx] * ds2;
            if (flags[idx] & 2U) mean_ds2_diam += weights[idx] * ds2;
        }
        if (kr_w > 0.0) mean_ds2_kr /= kr_w;
        if (diam_w > 0.0) mean_ds2_diam /= diam_w;

        for (int a = 0; a < n_alphas; ++a) {
            double alpha = alphas[a];
            double complex z_all = 0.0, z_kr = 0.0, z_diam = 0.0, z_flip = 0.0;
            double mw_all = 0.0, mw_kr = 0.0, mw_diam = 0.0;
            for (int idx = 0; idx < n_cls; ++idx) {
                double w = weights[idx];
                double sv = s_arr[idx];
                double damp = exp(-alpha * ds2_arr[idx] * inv_hbar * inv_hbar);
                double complex wz = w * damp * cexp(I * (inv_hbar * sv));
                z_all += wz;
                z_flip += w * damp * cexp(-I * (inv_hbar * sv));
                mw_all += w * damp;
                if (flags[idx] & 1U) { z_kr += wz; mw_kr += w * damp; }
                if (flags[idx] & 2U) { z_diam += wz; mw_diam += w * damp; }
            }
            double *row = out_grid + (v * n_alphas + a) * 12;
            row[0] = creal(z_all); row[1] = cimag(z_all);
            row[2] = creal(z_kr); row[3] = cimag(z_kr);
            row[4] = creal(z_diam); row[5] = cimag(z_diam);
            row[6] = mw_all / total_w;
            row[7] = kr_w > 0.0 ? mw_kr / kr_w : 0.0;
            row[8] = diam_w > 0.0 ? mw_diam / diam_w : 0.0;
            row[9] = mean_ds2_kr;
            row[10] = mean_ds2_diam;
            row[11] = fabs(cabs(z_all) - cabs(z_flip));
        }

        free(s_arr);
        free(ds2_arr);
    }

    free(classes);
    free(weights);
    free(flags);
    return 0;
}

/* Batch evaluate action + Hasse gradient <|Delta S|^2>_Hasse + 1-step ball amplitude
 * on a list of provided posets (for N in {12, 16, 24} stratified ensembles).
 *
 * out_arr (stride 6 per poset):
 *   0: S, 1: ds2_mean, 2: ball.re, 3: ball.im, 4: deg, 5: phase.re (cos),
 *   plus out_phase_im in separate or stride 7: 0: S, 1: ds2_mean, 2: ball.re, 3: ball.im,
 *   4: deg, 5: cos(S/hbar), 6: sin(S/hbar)
 */
int eval_poset_batch_grad_c(
    int n,
    int m_posets,
    const uint64_t *out_lo,
    const uint64_t *out_hi,
    const uint64_t *in_lo,
    const uint64_t *in_hi,
    const double *f_table,
    double coeff,
    double base_offset,
    double inv_hbar,
    double *out_arr /* m_posets * 7 */
) {
    if (n < 2 || n > MAX_N || m_posets < 1) return -1;
    for (int p = 0; p < m_posets; ++p) {
        bm128_t om[MAX_N], im[MAX_N];
        const uint64_t *olo = out_lo + p * n;
        const uint64_t *ohi = out_hi + p * n;
        const uint64_t *ilo = in_lo + p * n;
        const uint64_t *ihi = in_hi + p * n;
        for (int i = 0; i < n; ++i) {
            om[i].lo = olo[i]; om[i].hi = ohi[i];
            im[i].lo = ilo[i]; im[i].hi = ihi[i];
        }
        double sv = bdg_action_bm(n, om, im, f_table, coeff, base_offset);
        double ds2 = 0.0;
        double complex ball = 0.0;
        int deg = 0;
        eval_hasse_grad_bm(n, om, im, f_table, coeff, sv, inv_hbar, &ds2, &ball, &deg);
        double complex ph = cexp(I * (inv_hbar * sv));
        double *o = out_arr + p * 7;
        o[0] = sv;
        o[1] = ds2;
        o[2] = creal(ball);
        o[3] = cimag(ball);
        o[4] = (double)deg;
        o[5] = creal(ph);
        o[6] = cimag(ph);
    }
    return 0;
}

/* Generate m_posets samples from Omega_2D (ensemble_type=0) or unconstrained
 * beta=0 MCMC (ensemble_type=1) into flat uint64_t buffers (m_posets * n).
 */
int generate_poset_samples_c(
    int n,
    int ensemble_type,
    int m_posets,
    int burn_in_sweeps,
    int steps_per_sweep,
    uint64_t seed,
    uint64_t *out_lo,
    uint64_t *out_hi,
    uint64_t *in_lo,
    uint64_t *in_hi
) {
    if (n < 2 || n > MAX_N || m_posets < 1) return -1;
    rng256_t rng;
    rng_seed(&rng, seed);

    bm128_t om[MAX_N], im[MAX_N];
    for (int i = 0; i < n; ++i) {
        om[i].lo = 0ULL; om[i].hi = 0ULL;
        im[i].lo = 0ULL; im[i].hi = 0ULL;
    }
    if (ensemble_type == 1) {
        for (int sw = 0; sw < burn_in_sweeps; ++sw) {
            for (int st = 0; st < steps_per_sweep; ++st) {
                int u = rng_randrange(&rng, n);
                int v = rng_randrange(&rng, n - 1);
                if (v >= u) v += 1;
                if (bm_test(om[u], v)) {
                    if (!bm_and_nonzero(om[u], im[v])) {
                        bm_clear(&om[u], v);
                        bm_clear(&im[v], u);
                    }
                } else {
                    if (!bm_test(om[v], u) &&
                        !bm_andnot_nonzero(im[u], im[v]) &&
                        !bm_andnot_nonzero(om[v], om[u])) {
                        bm_set(&om[u], v);
                        bm_set(&im[v], u);
                    }
                }
            }
        }
    }

    for (int p = 0; p < m_posets; ++p) {
        if (ensemble_type == 0) {
            build_omega2d_sample(n, &rng, om, im);
        } else {
            for (int st = 0; st < steps_per_sweep; ++st) {
                int u = rng_randrange(&rng, n);
                int v = rng_randrange(&rng, n - 1);
                if (v >= u) v += 1;
                if (bm_test(om[u], v)) {
                    if (!bm_and_nonzero(om[u], im[v])) {
                        bm_clear(&om[u], v);
                        bm_clear(&im[v], u);
                    }
                } else {
                    if (!bm_test(om[v], u) &&
                        !bm_andnot_nonzero(im[u], im[v]) &&
                        !bm_andnot_nonzero(om[v], om[u])) {
                        bm_set(&om[u], v);
                        bm_set(&im[v], u);
                    }
                }
            }
        }
        uint64_t *olo = out_lo + p * n;
        uint64_t *ohi = out_hi + p * n;
        uint64_t *ilo = in_lo + p * n;
        uint64_t *ihi = in_hi + p * n;
        for (int i = 0; i < n; ++i) {
            olo[i] = om[i].lo;
            ohi[i] = om[i].hi;
            ilo[i] = im[i].lo;
            ihi[i] = im[i].hi;
        }
    }
    return 0;
}
