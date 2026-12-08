/* Self-contained C99 MPS / 2-site DMRG / 2nd-order TEBD / Exact ED kernel
 * for PGA4 Track 1 (Interacting Many-Body Emergent Metric & Null-Sheet QNEC).
 * Compiles cleanly with:
 *   /usr/bin/clang -O3 -std=c99 -Wall -Wextra -Werror -shared -fPIC _mps_tebd_kernel.c -lm
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    double re;
    double im;
} cpx;

static inline cpx c_mk(double r, double i) { cpx z = {r, i}; return z; }
static inline cpx c_add(cpx a, cpx b) { return c_mk(a.re + b.re, a.im + b.im); }
static inline cpx c_sub(cpx a, cpx b) { return c_mk(a.re - b.re, a.im - b.im); }
static inline cpx c_mul(cpx a, cpx b) {
    return c_mk(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re);
}
static inline cpx c_conj(cpx a) { return c_mk(a.re, -a.im); }
static inline double c_abs2(cpx a) { return a.re * a.re + a.im * a.im; }
static inline double c_abs(cpx a) { return sqrt(c_abs2(a)); }

/* ---------- Dense Hermitian Eigensolver (Jacobi, n x n row-major interleaved re/im) ---------- */
int herm_eigh_c(int n, double *a_ri, double *evals, double *v_ri) {
    /* a_ri: 2*n*n (overwritten), evals: n (sorted ascending), v_ri: 2*n*n (columns = eigenvectors) */
    if (n <= 0) return -1;
    cpx *A = (cpx *)malloc((size_t)n * (size_t)n * sizeof(cpx));
    cpx *V = (cpx *)malloc((size_t)n * (size_t)n * sizeof(cpx));
    if (!A || !V) { free(A); free(V); return -2; }

    for (int i = 0; i < n * n; i++) {
        A[i] = c_mk(a_ri[2 * i], a_ri[2 * i + 1]);
        V[i] = c_mk(0.0, 0.0);
    }
    for (int i = 0; i < n; i++) {
        A[i * n + i].im = 0.0;
        V[i * n + i] = c_mk(1.0, 0.0);
    }
    /* Symmetrize Hermitian */
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            cpx avg = c_mk(0.5 * (A[i * n + j].re + A[j * n + i].re),
                           0.5 * (A[i * n + j].im - A[j * n + i].im));
            A[i * n + j] = avg;
            A[j * n + i] = c_conj(avg);
        }
    }

    int max_sweeps = 60;
    for (int sweep = 0; sweep < max_sweeps; sweep++) {
        double off_norm = 0.0;
        for (int p = 0; p < n; p++) {
            for (int q = p + 1; q < n; q++) {
                off_norm += c_abs2(A[p * n + q]);
            }
        }
        if (off_norm < 1e-28 * (double)(n * n)) break;

        double thresh = (sweep < 4) ? 0.2 * sqrt(off_norm) / (double)(n * n) : 0.0;
        for (int p = 0; p < n - 1; p++) {
            for (int q = p + 1; q < n; q++) {
                cpx apq = A[p * n + q];
                double mag = c_abs(apq);
                if (mag <= 1e-16 || (sweep < 4 && mag < thresh)) continue;

                cpx phase = c_mk(apq.re / mag, apq.im / mag); /* apq = mag * phase */
                cpx phase_conj = c_conj(phase);
                double app = A[p * n + p].re;
                double aqq = A[q * n + q].re;
                double tau = (aqq - app) / (2.0 * mag);
                double t;
                if (tau >= 0.0) {
                    t = 1.0 / (tau + sqrt(1.0 + tau * tau));
                } else {
                    t = -1.0 / (-tau + sqrt(1.0 + tau * tau));
                }
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                cpx s_p = c_mk(s * phase.re, s * phase.im);
                cpx s_pc = c_mk(s * phase_conj.re, s * phase_conj.im);

                A[p * n + p].re = app - t * mag;
                A[q * n + q].re = aqq + t * mag;
                A[p * n + q] = c_mk(0.0, 0.0);
                A[q * n + p] = c_mk(0.0, 0.0);

                for (int r = 0; r < n; r++) {
                    if (r == p || r == q) continue;
                    cpx arp = A[r * n + p];
                    cpx arq = A[r * n + q];
                    cpx new_rp = c_sub(c_mk(c * arp.re, c * arp.im), c_mul(s_pc, arq));
                    cpx new_rq = c_add(c_mul(s_p, arp), c_mk(c * arq.re, c * arq.im));
                    A[r * n + p] = new_rp;
                    A[p * n + r] = c_conj(new_rp);
                    A[r * n + q] = new_rq;
                    A[q * n + r] = c_conj(new_rq);
                }
                for (int r = 0; r < n; r++) {
                    cpx vrp = V[r * n + p];
                    cpx vrq = V[r * n + q];
                    V[r * n + p] = c_sub(c_mk(c * vrp.re, c * vrp.im), c_mul(s_pc, vrq));
                    V[r * n + q] = c_add(c_mul(s_p, vrp), c_mk(c * vrq.re, c * vrq.im));
                }
            }
        }
    }

    int *idx = (int *)malloc((size_t)n * sizeof(int));
    if (!idx) { free(A); free(V); return -2; }
    for (int i = 0; i < n; i++) idx[i] = i;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (A[idx[j] * n + idx[j]].re < A[idx[i] * n + idx[i]].re) {
                int tmp = idx[i]; idx[i] = idx[j]; idx[j] = tmp;
            }
        }
    }
    for (int j = 0; j < n; j++) {
        int cidx = idx[j];
        evals[j] = A[cidx * n + cidx].re;
        if (v_ri) {
            for (int r = 0; r < n; r++) {
                v_ri[2 * (r * n + j)] = V[r * n + cidx].re;
                v_ri[2 * (r * n + j) + 1] = V[r * n + cidx].im;
            }
        }
    }
    free(idx);
    free(A);
    free(V);
    return 0;
}

/* ---------- Complex One-Sided Jacobi Thin SVD: A (m x n) = U (m x r) diag(S) V^H (r x n) ---------- */
static int svd_cplx_thin(int m, int n, const cpx *A_in, cpx *U_out, double *S_out, cpx *Vh_out, int *out_r) {
    /* Always orthogonalizes columns of working matrix (tall/square via transpose if m < n). */
    int transposed = (m < n) ? 1 : 0;
    int rows = transposed ? n : m;
    int cols = transposed ? m : n;
    int r = cols;

    cpx *W = (cpx *)malloc((size_t)rows * (size_t)cols * sizeof(cpx));
    cpx *V = (cpx *)malloc((size_t)cols * (size_t)cols * sizeof(cpx));
    double *col_norm2 = (double *)malloc((size_t)cols * sizeof(double));
    int *perm = (int *)malloc((size_t)cols * sizeof(int));
    if (!W || !V || !col_norm2 || !perm) {
        free(W); free(V); free(col_norm2); free(perm);
        return -2;
    }

    if (!transposed) {
        memcpy(W, A_in, (size_t)rows * (size_t)cols * sizeof(cpx));
    } else {
        for (int i = 0; i < rows; i++) {
            for (int j = 0; j < cols; j++) {
                W[i * cols + j] = c_conj(A_in[j * rows + i]);
            }
        }
    }
    memset(V, 0, (size_t)cols * (size_t)cols * sizeof(cpx));
    for (int i = 0; i < cols; i++) V[i * cols + i] = c_mk(1.0, 0.0);

    double frob2 = 0.0;
    for (int j = 0; j < cols; j++) {
        double s2 = 0.0;
        for (int i = 0; i < rows; i++) s2 += c_abs2(W[i * cols + j]);
        col_norm2[j] = s2;
        frob2 += s2;
    }
    for (int sweep = 0; sweep < 60; sweep++) {
        int changed = 0;
        for (int p = 0; p < cols - 1; p++) {
            for (int q = p + 1; q < cols; q++) {
                double app = 0.0, aqq = 0.0;
                cpx apq = c_mk(0.0, 0.0);
                for (int i = 0; i < rows; i++) {
                    cpx wp = W[i * cols + p];
                    cpx wq = W[i * cols + q];
                    app += c_abs2(wp);
                    aqq += c_abs2(wq);
                    apq = c_add(apq, c_mul(c_conj(wp), wq));
                }
                if (app <= 1e-300 || aqq <= 1e-300) {
                    continue;
                }
                double mag2 = c_abs2(apq);
                if (mag2 <= 1e-28 * app * aqq) {
                    continue;
                }
                changed = 1;
                double mag = sqrt(mag2);
                cpx phase = c_mk(apq.re / mag, apq.im / mag);
                cpx phase_conj = c_conj(phase);
                double tau = (aqq - app) / (2.0 * mag);
                double t = (tau >= 0.0) ? (1.0 / (tau + sqrt(1.0 + tau * tau)))
                                        : (-1.0 / (-tau + sqrt(1.0 + tau * tau)));
                double c = 1.0 / sqrt(1.0 + t * t);
                double s = t * c;
                cpx s_p = c_mk(s * phase.re, s * phase.im);
                cpx s_pc = c_mk(s * phase_conj.re, s * phase_conj.im);

                for (int i = 0; i < rows; i++) {
                    cpx wp = W[i * cols + p];
                    cpx wq = W[i * cols + q];
                    W[i * cols + p] = c_sub(c_mk(c * wp.re, c * wp.im), c_mul(s_pc, wq));
                    W[i * cols + q] = c_add(c_mul(s_p, wp), c_mk(c * wq.re, c * wq.im));
                }
                for (int i = 0; i < cols; i++) {
                    cpx vp = V[i * cols + p];
                    cpx vq = V[i * cols + q];
                    V[i * cols + p] = c_sub(c_mk(c * vp.re, c * vp.im), c_mul(s_pc, vq));
                    V[i * cols + q] = c_add(c_mul(s_p, vp), c_mk(c * vq.re, c * vq.im));
                }
            }
        }
        if (!changed) break;
    }

    for (int j = 0; j < cols; j++) {
        double s2 = 0.0;
        for (int i = 0; i < rows; i++) s2 += c_abs2(W[i * cols + j]);
        col_norm2[j] = sqrt(s2);
        perm[j] = j;
    }
    for (int i = 0; i < cols; i++) {
        for (int j = i + 1; j < cols; j++) {
            if (col_norm2[perm[j]] > col_norm2[perm[i]]) {
                int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
            }
        }
    }

    (void)frob2;
    /* Extract orthonormal columns; replace near-null singular columns via modified Gram-Schmidt */
    *out_r = r;
    double sig_max = (r > 0) ? col_norm2[perm[0]] : 0.0;
    double sig_cut = 1e-13 * (sig_max > 1e-30 ? sig_max : 1.0);
    for (int k = 0; k < r; k++) {
        int ck = perm[k];
        double sig = col_norm2[ck];
        S_out[k] = sig;
        if (sig > sig_cut) {
            double inv = 1.0 / sig;
            if (!transposed) {
                for (int i = 0; i < rows; i++) {
                    cpx val = W[i * cols + ck];
                    U_out[i * r + k] = c_mk(val.re * inv, val.im * inv);
                }
                for (int pass = 0; pass < 2; pass++) {
                    for (int prev = 0; prev < k; prev++) {
                        cpx dot = c_mk(0.0, 0.0);
                        for (int i = 0; i < rows; i++) dot = c_add(dot, c_mul(c_conj(U_out[i * r + prev]), U_out[i * r + k]));
                        for (int i = 0; i < rows; i++) U_out[i * r + k] = c_sub(U_out[i * r + k], c_mul(dot, U_out[i * r + prev]));
                    }
                }
                double u2 = 0.0;
                for (int i = 0; i < rows; i++) u2 += c_abs2(U_out[i * r + k]);
                if (u2 > 1e-24) {
                    double invu = 1.0 / sqrt(u2);
                    for (int i = 0; i < rows; i++) U_out[i * r + k] = c_mk(U_out[i * r + k].re * invu, U_out[i * r + k].im * invu);
                }
                for (int j = 0; j < cols; j++) {
                    Vh_out[k * cols + j] = c_conj(V[j * cols + ck]);
                }
            } else {
                /* W = U_adj (n x m) * Sigma, V = V_adj (m x m); original A = V_adj * Sigma * W_norm^H */
                for (int i = 0; i < cols; i++) {
                    U_out[i * r + k] = V[i * cols + ck];
                }
                for (int j = 0; j < rows; j++) {
                    cpx val = W[j * cols + ck];
                    Vh_out[k * rows + j] = c_mk(val.re * inv, -val.im * inv);
                }
                for (int pass = 0; pass < 2; pass++) {
                    for (int prev = 0; prev < k; prev++) {
                        cpx dot = c_mk(0.0, 0.0);
                        for (int j = 0; j < rows; j++) dot = c_add(dot, c_mul(Vh_out[prev * rows + j], c_conj(Vh_out[k * rows + j])));
                        for (int j = 0; j < rows; j++) Vh_out[k * rows + j] = c_sub(Vh_out[k * rows + j], c_mul(c_conj(dot), Vh_out[prev * rows + j]));
                    }
                }
                double v2 = 0.0;
                for (int j = 0; j < rows; j++) v2 += c_abs2(Vh_out[k * rows + j]);
                if (v2 > 1e-24) {
                    double invv = 1.0 / sqrt(v2);
                    for (int j = 0; j < rows; j++) Vh_out[k * rows + j] = c_mk(Vh_out[k * rows + j].re * invv, Vh_out[k * rows + j].im * invv);
                }
            }
        } else {
            /* Zero singular value: orthogonalize a canonical unit basis vector for safety */
            if (!transposed) {
                for (int i = 0; i < rows; i++) U_out[i * r + k] = c_mk(0.0, 0.0);
                for (int c_try = 0; c_try < rows; c_try++) {
                    for (int i = 0; i < rows; i++) U_out[i * r + k] = c_mk(i == c_try ? 1.0 : 0.0, 0.0);
                    for (int prev = 0; prev < k; prev++) {
                        cpx dot = c_mk(0.0, 0.0);
                        for (int i = 0; i < rows; i++) dot = c_add(dot, c_mul(c_conj(U_out[i * r + prev]), U_out[i * r + k]));
                        for (int i = 0; i < rows; i++) U_out[i * r + k] = c_sub(U_out[i * r + k], c_mul(dot, U_out[i * r + prev]));
                    }
                    double n2 = 0.0;
                    for (int i = 0; i < rows; i++) n2 += c_abs2(U_out[i * r + k]);
                    if (n2 > 1e-12) {
                        double invn = 1.0 / sqrt(n2);
                        for (int i = 0; i < rows; i++) U_out[i * r + k] = c_mk(U_out[i * r + k].re * invn, U_out[i * r + k].im * invn);
                        break;
                    }
                }
                for (int j = 0; j < cols; j++) Vh_out[k * cols + j] = c_conj(V[j * cols + ck]);
            } else {
                for (int i = 0; i < cols; i++) U_out[i * r + k] = V[i * cols + ck];
                for (int j = 0; j < rows; j++) Vh_out[k * rows + j] = c_mk(0.0, 0.0);
                for (int c_try = 0; c_try < rows; c_try++) {
                    for (int j = 0; j < rows; j++) Vh_out[k * rows + j] = c_mk(j == c_try ? 1.0 : 0.0, 0.0);
                    for (int prev = 0; prev < k; prev++) {
                        cpx dot = c_mk(0.0, 0.0);
                        for (int j = 0; j < rows; j++) dot = c_add(dot, c_mul(c_conj(Vh_out[prev * rows + j]), Vh_out[k * rows + j]));
                        for (int j = 0; j < rows; j++) Vh_out[k * rows + j] = c_sub(Vh_out[k * rows + j], c_mul(dot, Vh_out[prev * rows + j]));
                    }
                    double n2 = 0.0;
                    for (int j = 0; j < rows; j++) n2 += c_abs2(Vh_out[k * rows + j]);
                    if (n2 > 1e-12) {
                        double invn = 1.0 / sqrt(n2);
                        for (int j = 0; j < rows; j++) Vh_out[k * rows + j] = c_mk(Vh_out[k * rows + j].re * invn, Vh_out[k * rows + j].im * invn);
                        break;
                    }
                }
            }
        }
    }

    free(W); free(V); free(col_norm2); free(perm);
    return 0;
}

/* ---------- MPS Container ---------- */
typedef struct {
    int L;
    int chi_max;
    int *dims;     /* L + 1 bond dimensions: dims[0] = dims[L] = 1 */
    cpx **tensors; /* dims[i] * 2 * dims[i+1] stored [aL][s][aR] */
} MPS;

static MPS *mps_alloc(int L, int chi_max) {
    MPS *m = (MPS *)malloc(sizeof(MPS));
    if (!m) return NULL;
    m->L = L;
    m->chi_max = chi_max;
    m->dims = (int *)calloc((size_t)(L + 1), sizeof(int));
    m->tensors = (cpx **)calloc((size_t)L, sizeof(cpx *));
    if (!m->dims || !m->tensors) { free(m->dims); free(m->tensors); free(m); return NULL; }
    for (int i = 0; i < L; i++) {
        m->tensors[i] = (cpx *)calloc((size_t)chi_max * 2 * (size_t)chi_max, sizeof(cpx));
        if (!m->tensors[i]) {
            for (int j = 0; j < i; j++) free(m->tensors[j]);
            free(m->dims); free(m->tensors); free(m);
            return NULL;
        }
    }
    return m;
}

static void mps_free(MPS *m) {
    if (!m) return;
    for (int i = 0; i < m->L; i++) free(m->tensors[i]);
    free(m->tensors);
    free(m->dims);
    free(m);
}

static void mps_init_product(MPS *m, const int *spins) {
    int L = m->L;
    for (int i = 0; i <= L; i++) m->dims[i] = 1;
    for (int i = 0; i < L; i++) {
        memset(m->tensors[i], 0, (size_t)m->chi_max * 2 * (size_t)m->chi_max * sizeof(cpx));
        int s = spins[i] ? 1 : 0;
        m->tensors[i][s] = c_mk(1.0, 0.0); /* dims[i]=1, dims[i+1]=1 -> index s */
    }
}

/* Tensor indexing helper: M[i] has shape (dL, 2, dR) packed tightly with stride 2*dR, dR */
static inline cpx mps_get(const MPS *m, int site, int aL, int s, int aR) {
    int dR = m->dims[site + 1];
    return m->tensors[site][(aL * 2 + s) * dR + aR];
}
static inline void mps_set(MPS *m, int site, int aL, int s, int aR, cpx v) {
    int dR = m->dims[site + 1];
    m->tensors[site][(aL * 2 + s) * dR + aR] = v;
}

/* Right-canonicalize MPS from right to left using SVD (no truncation if keep_all) */
static int mps_right_canonicalize(MPS *m) {
    int L = m->L;
    int cap = 2 * m->chi_max;
    cpx *A = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *U = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    double *S = (double *)malloc((size_t)cap * sizeof(double));
    cpx *Vh = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *tmp = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    if (!A || !U || !S || !Vh || !tmp) {
        free(A); free(U); free(S); free(Vh); free(tmp); return -2;
    }

    for (int i = L - 1; i >= 1; i--) {
        int dL = m->dims[i];
        int dR = m->dims[i + 1];
        int rows = dL;
        int cols = 2 * dR;
        /* Reshape M[i] as (dL) x (2 * dR) */
        for (int a = 0; a < dL; a++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < dR; b++) {
                    A[a * cols + (s * dR + b)] = mps_get(m, i, a, s, b);
                }
            }
        }
        int r = 0;
        if (svd_cplx_thin(rows, cols, A, U, S, Vh, &r) != 0) {
            free(A); free(U); free(S); free(Vh); free(tmp); return -2;
        }
        int new_d = (r < m->chi_max) ? r : m->chi_max;
        if (new_d < 1) new_d = 1;

        /* Absorb U * S into site i - 1 */
        int dLL = m->dims[i - 1];
        for (int a0 = 0; a0 < dLL; a0++) {
            for (int s0 = 0; s0 < 2; s0++) {
                for (int k = 0; k < new_d; k++) {
                    cpx acc = c_mk(0.0, 0.0);
                    for (int a = 0; a < dL; a++) {
                        acc = c_add(acc, c_mul(mps_get(m, i - 1, a0, s0, a), U[a * r + k]));
                    }
                    tmp[(a0 * 2 + s0) * new_d + k] = c_mk(acc.re * S[k], acc.im * S[k]);
                }
            }
        }
        m->dims[i] = new_d;
        for (int a0 = 0; a0 < dLL; a0++) {
            for (int s0 = 0; s0 < 2; s0++) {
                for (int k = 0; k < new_d; k++) {
                    mps_set(m, i - 1, a0, s0, k, tmp[(a0 * 2 + s0) * new_d + k]);
                }
            }
        }
        for (int k = 0; k < new_d; k++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < dR; b++) {
                    mps_set(m, i, k, s, b, Vh[k * cols + (s * dR + b)]);
                }
            }
        }
    }

    /* Normalize site 0 */
    int dR0 = m->dims[1];
    double n2 = 0.0;
    for (int s = 0; s < 2; s++) {
        for (int b = 0; b < dR0; b++) {
            n2 += c_abs2(mps_get(m, 0, 0, s, b));
        }
    }
    if (n2 > 1e-30) {
        double inv = 1.0 / sqrt(n2);
        for (int s = 0; s < 2; s++) {
            for (int b = 0; b < dR0; b++) {
                cpx v = mps_get(m, 0, 0, s, b);
                mps_set(m, 0, 0, s, b, c_mk(v.re * inv, v.im * inv));
            }
        }
    }

    free(A); free(U); free(S); free(Vh); free(tmp);
    return 0;
}

/* ---------- 2-Site DMRG with Arbitrary Complex/Real MPO ---------- */
/* MPO layout: W_ri[site] has shape (Dw[site], Dw[site+1], 2, 2, 2) -> [wL][wR][s_out][s_in][re/im] */
typedef struct {
    int L;
    int *dw;
    cpx **W;
} MPO;

static inline cpx mpo_get(const MPO *h, int site, int wL, int wR, int so, int si) {
    int dR = h->dw[site + 1];
    return h->W[site][(((wL * dR + wR) * 2 + so) * 2 + si)];
}

/* Contract L_env[site+1] from L_env[site] and MPS tensor M[site] (left-canonical):
 * L_env[site] has shape (dM, dW, dM) stored [aBra][w][aKet] */
static void update_left_env(const MPS *m, const MPO *h, int site, const cpx *L_cur, cpx *L_next) {
    int dL = m->dims[site];
    int dR = m->dims[site + 1];
    int dwL = h->dw[site];
    int dwR = h->dw[site + 1];

    /* T1[bL, wL, s_in, aR] = sum_{aL} L_cur[bL, wL, aL] * M[aL, s_in, aR] */
    cpx *T1 = (cpx *)calloc((size_t)dL * (size_t)dwL * 2 * (size_t)dR, sizeof(cpx));
    cpx *T2 = (cpx *)calloc((size_t)dL * (size_t)dwR * 2 * (size_t)dR, sizeof(cpx));
    for (int bL = 0; bL < dL; bL++) {
        for (int wL = 0; wL < dwL; wL++) {
            for (int aL = 0; aL < dL; aL++) {
                cpx lv = L_cur[(bL * dwL + wL) * dL + aL];
                if (c_abs2(lv) == 0.0) continue;
                for (int si = 0; si < 2; si++) {
                    for (int aR = 0; aR < dR; aR++) {
                        cpx mv = mps_get(m, site, aL, si, aR);
                        int idx = (((bL * dwL + wL) * 2 + si) * dR + aR);
                        T1[idx] = c_add(T1[idx], c_mul(lv, mv));
                    }
                }
            }
        }
    }
    /* T2[bL, wR, s_out, aR] = sum_{wL, s_in} W[wL, wR, s_out, s_in] * T1[bL, wL, s_in, aR] */
    for (int bL = 0; bL < dL; bL++) {
        for (int wL = 0; wL < dwL; wL++) {
            for (int wR = 0; wR < dwR; wR++) {
                for (int so = 0; so < 2; so++) {
                    for (int si = 0; si < 2; si++) {
                        cpx wv = mpo_get(h, site, wL, wR, so, si);
                        if (c_abs2(wv) == 0.0) continue;
                        int base1 = ((bL * dwL + wL) * 2 + si) * dR;
                        int base2 = ((bL * dwR + wR) * 2 + so) * dR;
                        for (int aR = 0; aR < dR; aR++) {
                            T2[base2 + aR] = c_add(T2[base2 + aR], c_mul(wv, T1[base1 + aR]));
                        }
                    }
                }
            }
        }
    }
    /* L_next[bR, wR, aR] = sum_{bL, s_out} conj(M[bL, s_out, bR]) * T2[bL, wR, s_out, aR] */
    memset(L_next, 0, (size_t)dR * (size_t)dwR * (size_t)dR * sizeof(cpx));
    for (int bL = 0; bL < dL; bL++) {
        for (int so = 0; so < 2; so++) {
            for (int bR = 0; bR < dR; bR++) {
                cpx mc = c_conj(mps_get(m, site, bL, so, bR));
                if (c_abs2(mc) == 0.0) continue;
                for (int wR = 0; wR < dwR; wR++) {
                    int base2 = ((bL * dwR + wR) * 2 + so) * dR;
                    int baseN = (bR * dwR + wR) * dR;
                    for (int aR = 0; aR < dR; aR++) {
                        L_next[baseN + aR] = c_add(L_next[baseN + aR], c_mul(mc, T2[base2 + aR]));
                    }
                }
            }
        }
    }
    free(T1);
    free(T2);
}

/* Contract R_env[site] from R_env[site+1] and MPS tensor M[site] (right-canonical) */
static void update_right_env(const MPS *m, const MPO *h, int site, const cpx *R_cur, cpx *R_prev) {
    int dL = m->dims[site];
    int dR = m->dims[site + 1];
    int dwL = h->dw[site];
    int dwR = h->dw[site + 1];

    /* T1[aL, s_in, bR, wR] = sum_{aR} M[aL, s_in, aR] * R_cur[bR, wR, aR] */
    cpx *T1 = (cpx *)calloc((size_t)dL * 2 * (size_t)dR * (size_t)dwR, sizeof(cpx));
    cpx *T2 = (cpx *)calloc((size_t)dL * 2 * (size_t)dR * (size_t)dwL, sizeof(cpx));
    for (int aL = 0; aL < dL; aL++) {
        for (int si = 0; si < 2; si++) {
            for (int aR = 0; aR < dR; aR++) {
                cpx mv = mps_get(m, site, aL, si, aR);
                if (c_abs2(mv) == 0.0) continue;
                for (int bR = 0; bR < dR; bR++) {
                    for (int wR = 0; wR < dwR; wR++) {
                        cpx rv = R_cur[(bR * dwR + wR) * dR + aR];
                        int idx = (((aL * 2 + si) * dR + bR) * dwR + wR);
                        T1[idx] = c_add(T1[idx], c_mul(mv, rv));
                    }
                }
            }
        }
    }
    /* T2[aL, s_out, bR, wL] = sum_{wR, s_in} W[wL, wR, s_out, s_in] * T1[aL, s_in, bR, wR] */
    for (int wL = 0; wL < dwL; wL++) {
        for (int wR = 0; wR < dwR; wR++) {
            for (int so = 0; so < 2; so++) {
                for (int si = 0; si < 2; si++) {
                    cpx wv = mpo_get(h, site, wL, wR, so, si);
                    if (c_abs2(wv) == 0.0) continue;
                    for (int aL = 0; aL < dL; aL++) {
                        for (int bR = 0; bR < dR; bR++) {
                            int idx1 = (((aL * 2 + si) * dR + bR) * dwR + wR);
                            int idx2 = (((aL * 2 + so) * dR + bR) * dwL + wL);
                            T2[idx2] = c_add(T2[idx2], c_mul(wv, T1[idx1]));
                        }
                    }
                }
            }
        }
    }
    /* R_prev[bL, wL, aL] = sum_{s_out, bR} conj(M[bL, s_out, bR]) * T2[aL, s_out, bR, wL] */
    memset(R_prev, 0, (size_t)dL * (size_t)dwL * (size_t)dL * sizeof(cpx));
    for (int bL = 0; bL < dL; bL++) {
        for (int so = 0; so < 2; so++) {
            for (int bR = 0; bR < dR; bR++) {
                cpx mc = c_conj(mps_get(m, site, bL, so, bR));
                if (c_abs2(mc) == 0.0) continue;
                for (int aL = 0; aL < dL; aL++) {
                    for (int wL = 0; wL < dwL; wL++) {
                        int idx2 = (((aL * 2 + so) * dR + bR) * dwL + wL);
                        int idxP = (bL * dwL + wL) * dL + aL;
                        R_prev[idxP] = c_add(R_prev[idxP], c_mul(mc, T2[idx2]));
                    }
                }
            }
        }
    }
    free(T1);
    free(T2);
}

/* Effective 2-site matvec: y = H_eff * x, where x has shape (dL, 2, 2, dR) */
static void apply_heff_2site(
    int dL, int dR, int dwL, int dwM, int dwR,
    const cpx *L_env, const cpx *W1, const cpx *W2, const cpx *R_env,
    const cpx *x, cpx *y
) {
    /* Step 1: A1[bL, wL, s1, s2, aR] = sum_{aL} L_env[bL, wL, aL] * x[aL, s1, s2, aR] */
    int sz1 = dL * dwL * 4 * dR;
    int sz2 = dL * dwM * 4 * dR;
    int sz3 = dL * dwR * 4 * dR;
    cpx *A1 = (cpx *)calloc((size_t)sz1, sizeof(cpx));
    cpx *A2 = (cpx *)calloc((size_t)sz2, sizeof(cpx));
    cpx *A3 = (cpx *)calloc((size_t)sz3, sizeof(cpx));

    for (int bL = 0; bL < dL; bL++) {
        for (int wL = 0; wL < dwL; wL++) {
            for (int aL = 0; aL < dL; aL++) {
                cpx lv = L_env[(bL * dwL + wL) * dL + aL];
                if (c_abs2(lv) == 0.0) continue;
                for (int s12 = 0; s12 < 4; s12++) {
                    const cpx *xp = &x[(aL * 4 + s12) * dR];
                    cpx *ap = &A1[((bL * dwL + wL) * 4 + s12) * dR];
                    for (int aR = 0; aR < dR; aR++) {
                        ap[aR] = c_add(ap[aR], c_mul(lv, xp[aR]));
                    }
                }
            }
        }
    }
    /* Step 2: A2[bL, wM, so1, si2, aR] = sum_{wL, si1} W1[wL, wM, so1, si1] * A1[bL, wL, si1, si2, aR] */
    for (int wL = 0; wL < dwL; wL++) {
        for (int wM = 0; wM < dwM; wM++) {
            for (int so1 = 0; so1 < 2; so1++) {
                for (int si1 = 0; si1 < 2; si1++) {
                    cpx wv = W1[(((wL * dwM + wM) * 2 + so1) * 2 + si1)];
                    if (c_abs2(wv) == 0.0) continue;
                    for (int bL = 0; bL < dL; bL++) {
                        for (int si2 = 0; si2 < 2; si2++) {
                            const cpx *ap1 = &A1[((bL * dwL + wL) * 4 + (si1 * 2 + si2)) * dR];
                            cpx *ap2 = &A2[((bL * dwM + wM) * 4 + (so1 * 2 + si2)) * dR];
                            for (int aR = 0; aR < dR; aR++) {
                                ap2[aR] = c_add(ap2[aR], c_mul(wv, ap1[aR]));
                            }
                        }
                    }
                }
            }
        }
    }
    /* Step 3: A3[bL, wR, so1, so2, aR] = sum_{wM, si2} W2[wM, wR, so2, si2] * A2[bL, wM, so1, si2, aR] */
    for (int wM = 0; wM < dwM; wM++) {
        for (int wR = 0; wR < dwR; wR++) {
            for (int so2 = 0; so2 < 2; so2++) {
                for (int si2 = 0; si2 < 2; si2++) {
                    cpx wv = W2[(((wM * dwR + wR) * 2 + so2) * 2 + si2)];
                    if (c_abs2(wv) == 0.0) continue;
                    for (int bL = 0; bL < dL; bL++) {
                        for (int so1 = 0; so1 < 2; so1++) {
                            const cpx *ap2 = &A2[((bL * dwM + wM) * 4 + (so1 * 2 + si2)) * dR];
                            cpx *ap3 = &A3[((bL * dwR + wR) * 4 + (so1 * 2 + so2)) * dR];
                            for (int aR = 0; aR < dR; aR++) {
                                ap3[aR] = c_add(ap3[aR], c_mul(wv, ap2[aR]));
                            }
                        }
                    }
                }
            }
        }
    }
    /* Step 4: y[bL, so1, so2, bR] = sum_{wR, aR} A3[bL, wR, so1, so2, aR] * conj(R_env) -> wait:
     * R_env[bR, wR, aR] contracts bra bR and ket aR! So multiply A3(..., aR) * R_env[bR, wR, aR] */
    memset(y, 0, (size_t)(dL * 4 * dR) * sizeof(cpx));
    for (int bL = 0; bL < dL; bL++) {
        for (int wR = 0; wR < dwR; wR++) {
            for (int s12 = 0; s12 < 4; s12++) {
                const cpx *ap3 = &A3[((bL * dwR + wR) * 4 + s12) * dR];
                cpx *yp = &y[(bL * 4 + s12) * dR];
                for (int bR = 0; bR < dR; bR++) {
                    const cpx *rp = &R_env[(bR * dwR + wR) * dR];
                    cpx acc = c_mk(0.0, 0.0);
                    for (int aR = 0; aR < dR; aR++) {
                        acc = c_add(acc, c_mul(ap3[aR], rp[aR]));
                    }
                    yp[bR] = c_add(yp[bR], acc);
                }
            }
        }
    }
    free(A1); free(A2); free(A3);
}

/* Lanczos ground state solver for 2-site effective tensor Theta of dimension N = 4 * dL * dR */
static double lanczos_2site(
    int dL, int dR, int dwL, int dwM, int dwR,
    const cpx *L_env, const cpx *W1, const cpx *W2, const cpx *R_env,
    cpx *theta, int max_krylov
) {
    int N = dL * 4 * dR;
    int K = (N < max_krylov) ? N : max_krylov;
    if (K < 1) K = 1;

    /* Exact diagonalization when N <= 40 for ultra-clean small-bond accuracy */
    if (N <= 40) {
        double *H_ri = (double *)calloc((size_t)2 * (size_t)N * (size_t)N, sizeof(double));
        double *evals = (double *)malloc((size_t)N * sizeof(double));
        double *evecs = (double *)malloc((size_t)2 * (size_t)N * (size_t)N * sizeof(double));
        cpx *ej = (cpx *)calloc((size_t)N, sizeof(cpx));
        cpx *col = (cpx *)calloc((size_t)N, sizeof(cpx));
        for (int j = 0; j < N; j++) {
            memset(ej, 0, (size_t)N * sizeof(cpx));
            ej[j] = c_mk(1.0, 0.0);
            apply_heff_2site(dL, dR, dwL, dwM, dwR, L_env, W1, W2, R_env, ej, col);
            for (int i = 0; i < N; i++) {
                H_ri[2 * (i * N + j)] = col[i].re;
                H_ri[2 * (i * N + j) + 1] = col[i].im;
            }
        }
        herm_eigh_c(N, H_ri, evals, evecs);
        double e0 = evals[0];
        for (int i = 0; i < N; i++) {
            theta[i] = c_mk(evecs[2 * (i * N)], evecs[2 * (i * N) + 1]);
        }
        free(H_ri); free(evals); free(evecs); free(ej); free(col);
        return e0;
    }

    cpx *Q = (cpx *)calloc((size_t)K * (size_t)N, sizeof(cpx));
    cpx *w = (cpx *)malloc((size_t)N * sizeof(cpx));
    double *alpha = (double *)calloc((size_t)K, sizeof(double));
    double *beta = (double *)calloc((size_t)K, sizeof(double));

    double n2 = 0.0;
    for (int i = 0; i < N; i++) n2 += c_abs2(theta[i]);
    if (n2 < 1e-30) {
        theta[0] = c_mk(1.0, 0.0);
        n2 = 1.0;
    }
    double invn = 1.0 / sqrt(n2);
    for (int i = 0; i < N; i++) Q[i] = c_mk(theta[i].re * invn, theta[i].im * invn);

    int actual_K = 0;
    for (int k = 0; k < K; k++) {
        cpx *qk = &Q[(size_t)k * (size_t)N];
        apply_heff_2site(dL, dR, dwL, dwM, dwR, L_env, W1, W2, R_env, qk, w);
        double a_k = 0.0;
        for (int i = 0; i < N; i++) {
            a_k += qk[i].re * w[i].re + qk[i].im * w[i].im;
        }
        alpha[k] = a_k;
        for (int i = 0; i < N; i++) {
            w[i].re -= a_k * qk[i].re;
            w[i].im -= a_k * qk[i].im;
        }
        if (k > 0) {
            cpx *qkm1 = &Q[(size_t)(k - 1) * (size_t)N];
            double bk = beta[k - 1];
            for (int i = 0; i < N; i++) {
                w[i].re -= bk * qkm1[i].re;
                w[i].im -= bk * qkm1[i].im;
            }
        }
        /* Full reorthogonalization (K <= 32, negligible cost, prevents ghost evals) */
        for (int j = 0; j <= k; j++) {
            cpx *qj = &Q[(size_t)j * (size_t)N];
            cpx ov = c_mk(0.0, 0.0);
            for (int i = 0; i < N; i++) ov = c_add(ov, c_mul(c_conj(qj[i]), w[i]));
            for (int i = 0; i < N; i++) w[i] = c_sub(w[i], c_mul(ov, qj[i]));
        }
        actual_K = k + 1;
        if (k + 1 < K) {
            double bn2 = 0.0;
            for (int i = 0; i < N; i++) bn2 += c_abs2(w[i]);
            double bn = sqrt(bn2);
            beta[k] = bn;
            if (bn < 1e-13) break;
            double invb = 1.0 / bn;
            cpx *qkp1 = &Q[(size_t)(k + 1) * (size_t)N];
            for (int i = 0; i < N; i++) qkp1[i] = c_mk(w[i].re * invb, w[i].im * invb);
        }
    }

    double *T_ri = (double *)calloc((size_t)2 * (size_t)actual_K * (size_t)actual_K, sizeof(double));
    double *evals = (double *)malloc((size_t)actual_K * sizeof(double));
    double *evecs = (double *)malloc((size_t)2 * (size_t)actual_K * (size_t)actual_K * sizeof(double));
    for (int k = 0; k < actual_K; k++) {
        T_ri[2 * (k * actual_K + k)] = alpha[k];
        if (k + 1 < actual_K) {
            T_ri[2 * (k * actual_K + (k + 1))] = beta[k];
            T_ri[2 * ((k + 1) * actual_K + k)] = beta[k];
        }
    }
    herm_eigh_c(actual_K, T_ri, evals, evecs);
    double e0 = evals[0];
    memset(theta, 0, (size_t)N * sizeof(cpx));
    for (int k = 0; k < actual_K; k++) {
        cpx ck = c_mk(evecs[2 * (k * actual_K)], evecs[2 * (k * actual_K) + 1]);
        cpx *qk = &Q[(size_t)k * (size_t)N];
        for (int i = 0; i < N; i++) {
            theta[i] = c_add(theta[i], c_mul(ck, qk[i]));
        }
    }
    double fn2 = 0.0;
    for (int i = 0; i < N; i++) fn2 += c_abs2(theta[i]);
    if (fn2 > 1e-30) {
        double invf = 1.0 / sqrt(fn2);
        for (int i = 0; i < N; i++) theta[i] = c_mk(theta[i].re * invf, theta[i].im * invf);
    }

    free(Q); free(w); free(alpha); free(beta); free(T_ri); free(evals); free(evecs);
    return e0;
}

/* Exposed 2-site DMRG driver:
 * mpo_dw[L+1], mpo_ri[sum dw[i]*dw[i+1]*4*2], init_spins[L],
 * out_mps_dims[L+1], out_mps_ri[L * chi_max*2*chi_max*2], out_entropies[L-1]
 */
double run_dmrg_2site_c(
    int L, int chi_max, int n_sweeps, int max_krylov,
    const int *mpo_dw, const double *mpo_ri, const int *init_spins,
    int *out_dims, double *out_mps_ri, double *out_entropies
) {
    MPO h;
    h.L = L;
    h.dw = (int *)malloc((size_t)(L + 1) * sizeof(int));
    h.W = (cpx **)malloc((size_t)L * sizeof(cpx *));
    memcpy(h.dw, mpo_dw, (size_t)(L + 1) * sizeof(int));
    size_t off = 0;
    int max_dw = 1;
    for (int i = 0; i <= L; i++) { if (h.dw[i] > max_dw) max_dw = h.dw[i]; }
    for (int i = 0; i < L; i++) {
        size_t cnt = (size_t)h.dw[i] * (size_t)h.dw[i + 1] * 4;
        h.W[i] = (cpx *)malloc(cnt * sizeof(cpx));
        for (size_t k = 0; k < cnt; k++) {
            h.W[i][k] = c_mk(mpo_ri[2 * (off + k)], mpo_ri[2 * (off + k) + 1]);
        }
        off += cnt;
    }

    MPS *m = mps_alloc(L, chi_max);
    mps_init_product(m, init_spins);
    /* Warm-up bond expansion via tiny deterministic perturbation if needed? Wait:
     * 2-site DMRG naturally expands bonds from product state via H_eff! */
    mps_right_canonicalize(m);

    size_t env_cap = (size_t)chi_max * (size_t)max_dw * (size_t)chi_max;
    cpx **L_envs = (cpx **)malloc((size_t)(L + 1) * sizeof(cpx *));
    cpx **R_envs = (cpx **)malloc((size_t)(L + 1) * sizeof(cpx *));
    for (int i = 0; i <= L; i++) {
        L_envs[i] = (cpx *)calloc(env_cap, sizeof(cpx));
        R_envs[i] = (cpx *)calloc(env_cap, sizeof(cpx));
    }
    L_envs[0][0] = c_mk(1.0, 0.0);
    R_envs[L][0] = c_mk(1.0, 0.0);

    for (int i = L - 1; i >= 1; i--) {
        update_right_env(m, &h, i, R_envs[i + 1], R_envs[i]);
    }

    int svd_cap = 2 * chi_max;
    cpx *theta = (cpx *)malloc((size_t)svd_cap * (size_t)svd_cap * sizeof(cpx));
    cpx *U = (cpx *)malloc((size_t)svd_cap * (size_t)svd_cap * sizeof(cpx));
    double *S = (double *)malloc((size_t)svd_cap * sizeof(double));
    cpx *Vh = (cpx *)malloc((size_t)svd_cap * (size_t)svd_cap * sizeof(cpx));

    double E_cur = 0.0;
    for (int sweep = 0; sweep < n_sweeps; sweep++) {
        /* Left-to-right sweep: bonds i = 0 .. L - 2 */
        for (int i = 0; i <= L - 2; i++) {
            int dL = m->dims[i], dM = m->dims[i + 1], dR = m->dims[i + 2];
            /* Build initial theta[aL, s1, s2, aR] = sum_{aM} M[i][aL,s1,aM] * M[i+1][aM,s2,aR] */
            for (int aL = 0; aL < dL; aL++) {
                for (int s1 = 0; s1 < 2; s1++) {
                    for (int s2 = 0; s2 < 2; s2++) {
                        for (int aR = 0; aR < dR; aR++) {
                            cpx acc = c_mk(0.0, 0.0);
                            for (int aM = 0; aM < dM; aM++) {
                                acc = c_add(acc, c_mul(mps_get(m, i, aL, s1, aM), mps_get(m, i + 1, aM, s2, aR)));
                            }
                            theta[(aL * 4 + (s1 * 2 + s2)) * dR + aR] = acc;
                        }
                    }
                }
            }
            E_cur = lanczos_2site(dL, dR, h.dw[i], h.dw[i + 1], h.dw[i + 2],
                                  L_envs[i], h.W[i], h.W[i + 1], R_envs[i + 2],
                                  theta, max_krylov);

            /* Reshape theta to (2*dL) x (2*dR) */
            int rows = 2 * dL, cols = 2 * dR, r = 0;
            svd_cplx_thin(rows, cols, theta, U, S, Vh, &r);
            int new_d = (r < chi_max) ? r : chi_max;
            /* Keep at least 1 state, trim tiny noise < 1e-13 unless 1 state */
            int k_keep = 0;
            double norm_keep = 0.0;
            double s_rel = 1e-12 * ((r > 0 && S[0] > 1e-30) ? S[0] : 1.0);
            for (int k = 0; k < new_d; k++) {
                if (S[k] > s_rel || k == 0) {
                    k_keep++;
                    norm_keep += S[k] * S[k];
                } else break;
            }
            double inv_norm = (norm_keep > 1e-30) ? (1.0 / sqrt(norm_keep)) : 1.0;

            m->dims[i + 1] = k_keep;
            /* Left tensor M[i] = U[:, :k_keep] */
            for (int aL = 0; aL < dL; aL++) {
                for (int s1 = 0; s1 < 2; s1++) {
                    for (int k = 0; k < k_keep; k++) {
                        mps_set(m, i, aL, s1, k, U[(aL * 2 + s1) * r + k]);
                    }
                }
            }
            /* Right tensor M[i+1] = diag(S) * Vh[:k_keep, :] */
            for (int k = 0; k < k_keep; k++) {
                double sk = S[k] * inv_norm;
                for (int s2 = 0; s2 < 2; s2++) {
                    for (int aR = 0; aR < dR; aR++) {
                        cpx v = Vh[k * cols + (s2 * dR + aR)];
                        mps_set(m, i + 1, k, s2, aR, c_mk(v.re * sk, v.im * sk));
                    }
                }
            }
            if (out_entropies && sweep == n_sweeps - 1) {
                double ent = 0.0;
                for (int k = 0; k < k_keep; k++) {
                    double p = (S[k] * inv_norm) * (S[k] * inv_norm);
                    if (p > 1e-15) ent -= p * log(p);
                }
                out_entropies[i] = ent;
            }
            update_left_env(m, &h, i, L_envs[i], L_envs[i + 1]);
        }

        /* Right-to-left sweep: bonds i = L - 2 .. 0 */
        for (int i = L - 2; i >= 0; i--) {
            int dL = m->dims[i], dM = m->dims[i + 1], dR = m->dims[i + 2];
            for (int aL = 0; aL < dL; aL++) {
                for (int s1 = 0; s1 < 2; s1++) {
                    for (int s2 = 0; s2 < 2; s2++) {
                        for (int aR = 0; aR < dR; aR++) {
                            cpx acc = c_mk(0.0, 0.0);
                            for (int aM = 0; aM < dM; aM++) {
                                acc = c_add(acc, c_mul(mps_get(m, i, aL, s1, aM), mps_get(m, i + 1, aM, s2, aR)));
                            }
                            theta[(aL * 4 + (s1 * 2 + s2)) * dR + aR] = acc;
                        }
                    }
                }
            }
            E_cur = lanczos_2site(dL, dR, h.dw[i], h.dw[i + 1], h.dw[i + 2],
                                  L_envs[i], h.W[i], h.W[i + 1], R_envs[i + 2],
                                  theta, max_krylov);

            int rows = 2 * dL, cols = 2 * dR, r = 0;
            svd_cplx_thin(rows, cols, theta, U, S, Vh, &r);
            int new_d = (r < chi_max) ? r : chi_max;
            int k_keep = 0;
            double norm_keep = 0.0;
            double s_rel = 1e-12 * ((r > 0 && S[0] > 1e-30) ? S[0] : 1.0);
            for (int k = 0; k < new_d; k++) {
                if (S[k] > s_rel || k == 0) {
                    k_keep++;
                    norm_keep += S[k] * S[k];
                } else break;
            }
            double inv_norm = (norm_keep > 1e-30) ? (1.0 / sqrt(norm_keep)) : 1.0;

            m->dims[i + 1] = k_keep;
            for (int aL = 0; aL < dL; aL++) {
                for (int s1 = 0; s1 < 2; s1++) {
                    for (int k = 0; k < k_keep; k++) {
                        double sk = S[k] * inv_norm;
                        cpx v = U[(aL * 2 + s1) * r + k];
                        mps_set(m, i, aL, s1, k, c_mk(v.re * sk, v.im * sk));
                    }
                }
            }
            for (int k = 0; k < k_keep; k++) {
                for (int s2 = 0; s2 < 2; s2++) {
                    for (int aR = 0; aR < dR; aR++) {
                        mps_set(m, i + 1, k, s2, aR, Vh[k * cols + (s2 * dR + aR)]);
                    }
                }
            }
            if (out_entropies) {
                double ent = 0.0;
                for (int k = 0; k < k_keep; k++) {
                    double p = (S[k] * inv_norm) * (S[k] * inv_norm);
                    if (p > 1e-15) ent -= p * log(p);
                }
                out_entropies[i] = ent;
            }
            update_right_env(m, &h, i + 1, R_envs[i + 2], R_envs[i + 1]);
        }
    }

    memcpy(out_dims, m->dims, (size_t)(L + 1) * sizeof(int));
    size_t stride = (size_t)chi_max * 2 * (size_t)chi_max;
    for (int i = 0; i < L; i++) {
        for (size_t k = 0; k < stride; k++) {
            out_mps_ri[2 * ((size_t)i * stride + k)] = m->tensors[i][k].re;
            out_mps_ri[2 * ((size_t)i * stride + k) + 1] = m->tensors[i][k].im;
        }
    }

    free(theta); free(U); free(S); free(Vh);
    for (int i = 0; i <= L; i++) { free(L_envs[i]); free(R_envs[i]); }
    free(L_envs); free(R_envs);
    for (int i = 0; i < L; i++) free(h.W[i]);
    free(h.W); free(h.dw);
    mps_free(m);
    return E_cur;
}

/* ---------- Helper to wrap raw python buffers into MPS and write back ---------- */
static void mps_load_raw(MPS *m, const int *dims, const double *ri) {
    memcpy(m->dims, dims, (size_t)(m->L + 1) * sizeof(int));
    size_t stride = (size_t)m->chi_max * 2 * (size_t)m->chi_max;
    for (int i = 0; i < m->L; i++) {
        for (size_t k = 0; k < stride; k++) {
            m->tensors[i][k] = c_mk(ri[2 * ((size_t)i * stride + k)], ri[2 * ((size_t)i * stride + k) + 1]);
        }
    }
}

static void mps_save_raw(const MPS *m, int *dims, double *ri) {
    memcpy(dims, m->dims, (size_t)(m->L + 1) * sizeof(int));
    size_t stride = (size_t)m->chi_max * 2 * (size_t)m->chi_max;
    for (int i = 0; i < m->L; i++) {
        for (size_t k = 0; k < stride; k++) {
            ri[2 * ((size_t)i * stride + k)] = m->tensors[i][k].re;
            ri[2 * ((size_t)i * stride + k) + 1] = m->tensors[i][k].im;
        }
    }
}

/* Apply an MPO to an MPS and right-canonicalize + SVD compress back to chi_max */
int mps_apply_mpo_c(
    int L, int chi_max,
    const int *in_dims, const double *in_mps_ri,
    const int *mpo_dw, const double *mpo_ri,
    int *out_dims, double *out_mps_ri, double *out_norm
) {
    int max_dw = 1;
    for (int i = 0; i <= L; i++) { if (mpo_dw[i] > max_dw) max_dw = mpo_dw[i]; }
    int big_chi = chi_max * max_dw;
    MPS *big = mps_alloc(L, big_chi);
    if (!big) return -2;

    size_t mpo_off = 0;
    size_t in_stride = (size_t)chi_max * 2 * (size_t)chi_max;
    for (int i = 0; i < L; i++) {
        int dL = in_dims[i], dR = in_dims[i + 1];
        int dwL = mpo_dw[i], dwR = mpo_dw[i + 1];
        big->dims[i] = dL * dwL;
        big->dims[i + 1] = dR * dwR;
        const double *in_t = &in_mps_ri[2 * ((size_t)i * in_stride)];
        const double *w_t = &mpo_ri[2 * mpo_off];
        for (int aL = 0; aL < dL; aL++) {
            for (int wL = 0; wL < dwL; wL++) {
                int newL = aL * dwL + wL;
                for (int aR = 0; aR < dR; aR++) {
                    for (int wR = 0; wR < dwR; wR++) {
                        int newR = aR * dwR + wR;
                        for (int so = 0; so < 2; so++) {
                            cpx acc = c_mk(0.0, 0.0);
                            for (int si = 0; si < 2; si++) {
                                size_t m_idx = (size_t)((aL * 2 + si) * dR + aR);
                                size_t w_idx = (size_t)(((wL * dwR + wR) * 2 + so) * 2 + si);
                                cpx mv = c_mk(in_t[2 * m_idx], in_t[2 * m_idx + 1]);
                                cpx wv = c_mk(w_t[2 * w_idx], w_t[2 * w_idx + 1]);
                                acc = c_add(acc, c_mul(wv, mv));
                            }
                            mps_set(big, i, newL, so, newR, acc);
                        }
                    }
                }
            }
        }
        mpo_off += (size_t)dwL * (size_t)dwR * 4;
    }

    /* Right-canonicalize big without truncating to chi_max yet? No: clamp to chi_max on left-to-right! */
    int cap = 2 * big_chi;
    cpx *A = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *U = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    double *S = (double *)malloc((size_t)cap * sizeof(double));
    cpx *Vh = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *tmp = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));

    /* Sweep R -> L keeping up to chi_max * 2, then L -> R truncating to chi_max, then R -> L */
    for (int i = L - 1; i >= 1; i--) {
        int dL = big->dims[i], dR = big->dims[i + 1];
        int rows = dL, cols = 2 * dR;
        for (int a = 0; a < dL; a++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < dR; b++) A[a * cols + s * dR + b] = mps_get(big, i, a, s, b);
            }
        }
        int r = 0;
        svd_cplx_thin(rows, cols, A, U, S, Vh, &r);
        int k_keep = (r < big_chi) ? r : big_chi;
        int actual_k = 0;
        for (int k = 0; k < k_keep; k++) {
            if (S[k] > 1e-13 || k == 0) actual_k++; else break;
        }
        int dLL = big->dims[i - 1];
        for (int a0 = 0; a0 < dLL; a0++) {
            for (int s0 = 0; s0 < 2; s0++) {
                for (int k = 0; k < actual_k; k++) {
                    cpx acc = c_mk(0.0, 0.0);
                    for (int a = 0; a < dL; a++) acc = c_add(acc, c_mul(mps_get(big, i - 1, a0, s0, a), U[a * r + k]));
                    tmp[(a0 * 2 + s0) * actual_k + k] = c_mk(acc.re * S[k], acc.im * S[k]);
                }
            }
        }
        big->dims[i] = actual_k;
        for (int a0 = 0; a0 < dLL; a0++) {
            for (int s0 = 0; s0 < 2; s0++) {
                for (int k = 0; k < actual_k; k++) mps_set(big, i - 1, a0, s0, k, tmp[(a0 * 2 + s0) * actual_k + k]);
            }
        }
        for (int k = 0; k < actual_k; k++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < dR; b++) mps_set(big, i, k, s, b, Vh[k * cols + s * dR + b]);
            }
        }
    }

    double n2 = 0.0;
    for (int s = 0; s < 2; s++) {
        for (int b = 0; b < big->dims[1]; b++) n2 += c_abs2(mps_get(big, 0, 0, s, b));
    }
    double norm_val = sqrt(n2);
    if (out_norm) *out_norm = norm_val;
    if (norm_val > 1e-30) {
        double inv = 1.0 / norm_val;
        for (int s = 0; s < 2; s++) {
            for (int b = 0; b < big->dims[1]; b++) {
                cpx v = mps_get(big, 0, 0, s, b);
                mps_set(big, 0, 0, s, b, c_mk(v.re * inv, v.im * inv));
            }
        }
    }

    /* Sweep L -> R truncating to chi_max */
    for (int i = 0; i < L - 1; i++) {
        int dL = big->dims[i], dR = big->dims[i + 1];
        int rows = 2 * dL, cols = dR;
        for (int a = 0; a < dL; a++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < dR; b++) A[(a * 2 + s) * dR + b] = mps_get(big, i, a, s, b);
            }
        }
        int r = 0;
        svd_cplx_thin(rows, cols, A, U, S, Vh, &r);
        int k_keep = 0;
        double nk = 0.0;
        for (int k = 0; k < r && k < chi_max; k++) {
            if (S[k] > 1e-13 || k == 0) { k_keep++; nk += S[k] * S[k]; } else break;
        }
        double invn = (nk > 1e-30) ? (1.0 / sqrt(nk)) : 1.0;
        int dRR = big->dims[i + 2];
        for (int k = 0; k < k_keep; k++) {
            double sk = S[k] * invn;
            for (int s2 = 0; s2 < 2; s2++) {
                for (int b2 = 0; b2 < dRR; b2++) {
                    cpx acc = c_mk(0.0, 0.0);
                    for (int b = 0; b < dR; b++) acc = c_add(acc, c_mul(Vh[k * dR + b], mps_get(big, i + 1, b, s2, b2)));
                    tmp[(k * 2 + s2) * dRR + b2] = c_mk(acc.re * sk, acc.im * sk);
                }
            }
        }
        big->dims[i + 1] = k_keep;
        for (int a = 0; a < dL; a++) {
            for (int s = 0; s < 2; s++) {
                for (int k = 0; k < k_keep; k++) mps_set(big, i, a, s, k, U[(a * 2 + s) * r + k]);
            }
        }
        for (int k = 0; k < k_keep; k++) {
            for (int s2 = 0; s2 < 2; s2++) {
                for (int b2 = 0; b2 < dRR; b2++) mps_set(big, i + 1, k, s2, b2, tmp[(k * 2 + s2) * dRR + b2]);
            }
        }
    }

    MPS *out_m = mps_alloc(L, chi_max);
    memcpy(out_m->dims, big->dims, (size_t)(L + 1) * sizeof(int));
    for (int i = 0; i < L; i++) {
        for (int a = 0; a < out_m->dims[i]; a++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < out_m->dims[i + 1]; b++) {
                    mps_set(out_m, i, a, s, b, mps_get(big, i, a, s, b));
                }
            }
        }
    }
    mps_right_canonicalize(out_m);
    mps_save_raw(out_m, out_dims, out_mps_ri);

    free(A); free(U); free(S); free(Vh); free(tmp);
    mps_free(big);
    mps_free(out_m);
    return 0;
}

/* ---------- 2-Site TEBD Helper: Apply single 2-site gate (4x4) at bond i ---------- */
/* Requires center of orthogonality to be at site i or i+1; sweeps handle canonical form cleanly! */
static void tebd_apply_bond_lr(
    MPS *m, int i, const cpx *U4, int chi_max,
    cpx *theta, cpx *U, double *S, cpx *Vh, double *out_entropy
) {
    int dL = m->dims[i], dM = m->dims[i + 1], dR = m->dims[i + 2];
    /* Form Theta[aL, so1, so2, aR] = sum_{si1, si2} U4[(so1,so2), (si1,si2)] * sum_{aM} M[i] M[i+1] */
    cpx *raw = (cpx *)malloc((size_t)dL * 4 * (size_t)dR * sizeof(cpx));
    for (int aL = 0; aL < dL; aL++) {
        for (int s1 = 0; s1 < 2; s1++) {
            for (int s2 = 0; s2 < 2; s2++) {
                for (int aR = 0; aR < dR; aR++) {
                    cpx acc = c_mk(0.0, 0.0);
                    for (int aM = 0; aM < dM; aM++) {
                        acc = c_add(acc, c_mul(mps_get(m, i, aL, s1, aM), mps_get(m, i + 1, aM, s2, aR)));
                    }
                    raw[(aL * 4 + (s1 * 2 + s2)) * dR + aR] = acc;
                }
            }
        }
    }
    for (int aL = 0; aL < dL; aL++) {
        for (int so = 0; so < 4; so++) {
            for (int aR = 0; aR < dR; aR++) {
                cpx acc = c_mk(0.0, 0.0);
                for (int si = 0; si < 4; si++) {
                    acc = c_add(acc, c_mul(U4[so * 4 + si], raw[(aL * 4 + si) * dR + aR]));
                }
                theta[(aL * 4 + so) * dR + aR] = acc;
            }
        }
    }
    free(raw);

    int rows = 2 * dL, cols = 2 * dR, r = 0;
    svd_cplx_thin(rows, cols, theta, U, S, Vh, &r);
    int k_keep = 0;
    double nk = 0.0;
    for (int k = 0; k < r && k < chi_max; k++) {
        if (S[k] > 1e-12 || k == 0) { k_keep++; nk += S[k] * S[k]; } else break;
    }
    double invn = (nk > 1e-30) ? (1.0 / sqrt(nk)) : 1.0;

    m->dims[i + 1] = k_keep;
    for (int aL = 0; aL < dL; aL++) {
        for (int s1 = 0; s1 < 2; s1++) {
            for (int k = 0; k < k_keep; k++) {
                mps_set(m, i, aL, s1, k, U[(aL * 2 + s1) * r + k]);
            }
        }
    }
    for (int k = 0; k < k_keep; k++) {
        double sk = S[k] * invn;
        for (int s2 = 0; s2 < 2; s2++) {
            for (int aR = 0; aR < dR; aR++) {
                cpx v = Vh[k * cols + (s2 * dR + aR)];
                mps_set(m, i + 1, k, s2, aR, c_mk(v.re * sk, v.im * sk));
            }
        }
    }
    if (out_entropy) {
        double ent = 0.0;
        for (int k = 0; k < k_keep; k++) {
            double p = (S[k] * invn) * (S[k] * invn);
            if (p > 1e-15) ent -= p * log(p);
        }
        *out_entropy = ent;
    }
}

/* Move orthogonality center one site left (i+1 -> i) via SVD without gate */
static void move_center_right(MPS *m, int i, cpx *A, cpx *U, double *S, cpx *Vh, cpx *tmp) {
    int dL = m->dims[i], dR = m->dims[i + 1];
    int rows = 2 * dL, cols = dR, r = 0;
    for (int a = 0; a < dL; a++) {
        for (int s = 0; s < 2; s++) {
            for (int b = 0; b < dR; b++) A[(a * 2 + s) * dR + b] = mps_get(m, i, a, s, b);
        }
    }
    svd_cplx_thin(rows, cols, A, U, S, Vh, &r);
    int dRR = m->dims[i + 2];
    for (int k = 0; k < r; k++) {
        for (int s2 = 0; s2 < 2; s2++) {
            for (int b2 = 0; b2 < dRR; b2++) {
                cpx acc = c_mk(0.0, 0.0);
                for (int b = 0; b < dR; b++) acc = c_add(acc, c_mul(Vh[k * dR + b], mps_get(m, i + 1, b, s2, b2)));
                tmp[(k * 2 + s2) * dRR + b2] = c_mk(acc.re * S[k], acc.im * S[k]);
            }
        }
    }
    m->dims[i + 1] = r;
    for (int a = 0; a < dL; a++) {
        for (int s = 0; s < 2; s++) {
            for (int k = 0; k < r; k++) mps_set(m, i, a, s, k, U[(a * 2 + s) * r + k]);
        }
    }
    for (int k = 0; k < r; k++) {
        for (int s2 = 0; s2 < 2; s2++) {
            for (int b2 = 0; b2 < dRR; b2++) mps_set(m, i + 1, k, s2, b2, tmp[(k * 2 + s2) * dRR + b2]);
        }
    }
}

static void move_center_left(MPS *m, int i, cpx *A, cpx *U, double *S, cpx *Vh, cpx *tmp) {
    /* center at i -> i - 1 */
    int dL = m->dims[i], dR = m->dims[i + 1];
    int rows = dL, cols = 2 * dR, r = 0;
    for (int a = 0; a < dL; a++) {
        for (int s = 0; s < 2; s++) {
            for (int b = 0; b < dR; b++) A[a * cols + (s * dR + b)] = mps_get(m, i, a, s, b);
        }
    }
    svd_cplx_thin(rows, cols, A, U, S, Vh, &r);
    int dLL = m->dims[i - 1];
    for (int a0 = 0; a0 < dLL; a0++) {
        for (int s0 = 0; s0 < 2; s0++) {
            for (int k = 0; k < r; k++) {
                cpx acc = c_mk(0.0, 0.0);
                for (int a = 0; a < dL; a++) acc = c_add(acc, c_mul(mps_get(m, i - 1, a0, s0, a), U[a * r + k]));
                tmp[(a0 * 2 + s0) * r + k] = c_mk(acc.re * S[k], acc.im * S[k]);
            }
        }
    }
    m->dims[i] = r;
    for (int a0 = 0; a0 < dLL; a0++) {
        for (int s0 = 0; s0 < 2; s0++) {
            for (int k = 0; k < r; k++) mps_set(m, i - 1, a0, s0, k, tmp[(a0 * 2 + s0) * r + k]);
        }
    }
    for (int k = 0; k < r; k++) {
        for (int s = 0; s < 2; s++) {
            for (int b = 0; b < dR; b++) mps_set(m, i, k, s, b, Vh[k * cols + (s * dR + b)]);
        }
    }
}

/* Compute exact all-bond entropies by sweeping center R -> L then L -> R? Even simpler:
 * In canonical sweep across bonds, SVD gives exact S[i]! Here compute directly on right-canonical MPS. */
static void compute_all_bond_entropies(MPS *m, double *out_S, cpx *A, cpx *U, double *S, cpx *Vh, cpx *tmp) {
    int L = m->L;
    /* Start right-canonical at site 0: sweep L -> R computing singular values at every bond i = 0..L-2 */
    for (int i = 0; i < L - 1; i++) {
        int dL = m->dims[i], dR = m->dims[i + 1];
        int rows = 2 * dL, cols = dR, r = 0;
        for (int a = 0; a < dL; a++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < dR; b++) A[(a * 2 + s) * dR + b] = mps_get(m, i, a, s, b);
            }
        }
        svd_cplx_thin(rows, cols, A, U, S, Vh, &r);
        double nk = 0.0;
        for (int k = 0; k < r; k++) nk += S[k] * S[k];
        double invn = (nk > 1e-30) ? (1.0 / nk) : 1.0;
        double ent = 0.0;
        for (int k = 0; k < r; k++) {
            double p = (S[k] * S[k]) * invn;
            if (p > 1e-15) ent -= p * log(p);
        }
        out_S[i] = ent;

        int dRR = m->dims[i + 2];
        double invs = sqrt(invn);
        for (int k = 0; k < r; k++) {
            double sk = S[k] * invs;
            for (int s2 = 0; s2 < 2; s2++) {
                for (int b2 = 0; b2 < dRR; b2++) {
                    cpx acc = c_mk(0.0, 0.0);
                    for (int b = 0; b < dR; b++) acc = c_add(acc, c_mul(Vh[k * dR + b], mps_get(m, i + 1, b, s2, b2)));
                    tmp[(k * 2 + s2) * dRR + b2] = c_mk(acc.re * sk, acc.im * sk);
                }
            }
        }
        m->dims[i + 1] = r;
        for (int a = 0; a < dL; a++) {
            for (int s = 0; s < 2; s++) {
                for (int k = 0; k < r; k++) mps_set(m, i, a, s, k, U[(a * 2 + s) * r + k]);
            }
        }
        for (int k = 0; k < r; k++) {
            for (int s2 = 0; s2 < 2; s2++) {
                for (int b2 = 0; b2 < dRR; b2++) mps_set(m, i + 1, k, s2, b2, tmp[(k * 2 + s2) * dRR + b2]);
            }
        }
    }
    /* Return center back to site 0 (right-canonical) */
    for (int i = L - 1; i >= 1; i--) move_center_left(m, i, A, U, S, Vh, tmp);
}

/* Measure 2-site observables (<O_2site> for bonds 0..L-2) and 3-site observables (<O_3site> for 1..L-2)
 * Assume MPS is RIGHT-CANONICAL (center at site 0), so left-canonical sweep gives exact local tensors! */
void mps_measure_bonds_and_triples_c(
    int L, int chi_max,
    const int *dims, const double *mps_ri,
    int n_op2, const double *op2_ri, /* [L-1][16 * 2] if per_bond else [16 * 2] -> pass per_bond_op2[L-1][16*2] */
    int n_op3, const double *op3_ri, /* [L-2][64 * 2] */
    double *out_op2_re, double *out_op3_re
) {
    MPS *m = mps_alloc(L, chi_max);
    mps_load_raw(m, dims, mps_ri);
    int cap = 2 * chi_max;
    cpx *A = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *U = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    double *S = (double *)malloc((size_t)cap * sizeof(double));
    cpx *Vh = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *tmp = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    mps_right_canonicalize(m);

    for (int i = 0; i <= L - 2; i++) {
        int dL = m->dims[i], dM = m->dims[i + 1], dR = m->dims[i + 2];
        /* Since center is at i and sites > i are right-canonical, contracting i..i+1 (or i..i+2) gives exact expval */
        if (n_op2 > 0) {
            cpx *th2 = (cpx *)malloc((size_t)dL * 4 * (size_t)dR * sizeof(cpx));
            for (int aL = 0; aL < dL; aL++) {
                for (int s1 = 0; s1 < 2; s1++) {
                    for (int s2 = 0; s2 < 2; s2++) {
                        for (int aR = 0; aR < dR; aR++) {
                            cpx acc = c_mk(0.0, 0.0);
                            for (int aM = 0; aM < dM; aM++) {
                                acc = c_add(acc, c_mul(mps_get(m, i, aL, s1, aM), mps_get(m, i + 1, aM, s2, aR)));
                            }
                            th2[(aL * 4 + (s1 * 2 + s2)) * dR + aR] = acc;
                        }
                    }
                }
            }
            const double *op = &op2_ri[2 * (size_t)i * 16];
            cpx ev = c_mk(0.0, 0.0);
            for (int aL = 0; aL < dL; aL++) {
                for (int aR = 0; aR < dR; aR++) {
                    for (int s_b = 0; s_b < 4; s_b++) {
                        cpx bra = c_conj(th2[(aL * 4 + s_b) * dR + aR]);
                        for (int s_k = 0; s_k < 4; s_k++) {
                            cpx opv = c_mk(op[2 * (s_b * 4 + s_k)], op[2 * (s_b * 4 + s_k) + 1]);
                            if (c_abs2(opv) == 0.0) continue;
                            ev = c_add(ev, c_mul(bra, c_mul(opv, th2[(aL * 4 + s_k) * dR + aR])));
                        }
                    }
                }
            }
            out_op2_re[i] = ev.re;
            free(th2);
        }

        if (n_op3 > 0 && i <= L - 3) {
            int dR2 = m->dims[i + 3];
            cpx *th3 = (cpx *)malloc((size_t)dL * 8 * (size_t)dR2 * sizeof(cpx));
            for (int aL = 0; aL < dL; aL++) {
                for (int s1 = 0; s1 < 2; s1++) {
                    for (int s2 = 0; s2 < 2; s2++) {
                        for (int s3 = 0; s3 < 2; s3++) {
                            int s123 = (s1 * 2 + s2) * 2 + s3;
                            for (int aR2 = 0; aR2 < dR2; aR2++) {
                                cpx acc = c_mk(0.0, 0.0);
                                for (int aM = 0; aM < dM; aM++) {
                                    cpx m1 = mps_get(m, i, aL, s1, aM);
                                    for (int aR = 0; aR < dR; aR++) {
                                        acc = c_add(acc, c_mul(m1, c_mul(mps_get(m, i + 1, aM, s2, aR),
                                                                         mps_get(m, i + 2, aR, s3, aR2))));
                                    }
                                }
                                th3[(aL * 8 + s123) * dR2 + aR2] = acc;
                            }
                        }
                    }
                }
            }
            const double *op = &op3_ri[2 * (size_t)i * 64];
            cpx ev = c_mk(0.0, 0.0);
            for (int aL = 0; aL < dL; aL++) {
                for (int aR2 = 0; aR2 < dR2; aR2++) {
                    for (int sb = 0; sb < 8; sb++) {
                        cpx bra = c_conj(th3[(aL * 8 + sb) * dR2 + aR2]);
                        for (int sk = 0; sk < 8; sk++) {
                            cpx opv = c_mk(op[2 * (sb * 8 + sk)], op[2 * (sb * 8 + sk) + 1]);
                            if (c_abs2(opv) == 0.0) continue;
                            ev = c_add(ev, c_mul(bra, c_mul(opv, th3[(aL * 8 + sk) * dR2 + aR2])));
                        }
                    }
                }
            }
            out_op3_re[i] = ev.re;
            free(th3);
        }

        if (i < L - 2) {
            move_center_right(m, i, A, U, S, Vh, tmp);
        }
    }

    free(A); free(U); free(S); free(Vh); free(tmp);
    mps_free(m);
}

/* 2nd-order TEBD time evolution recording bond entropies and observables at scheduled sample steps.
 * gates_half_even_ri: [L-1][16*2] (even bonds i=0,2,4... use dt/2)
 * gates_full_odd_ri:  [L-1][16*2] (odd bonds i=1,3,5... use dt)
 */
int run_tebd2_c(
    int L, int chi_max, int n_steps,
    const int *init_dims, const double *init_mps_ri,
    const double *gates_half_even_ri, const double *gates_full_odd_ri,
    int n_samples, const int *sample_steps,
    const double *op2_ri, const double *op3_ri,
    double *out_entropies,   /* [n_samples][L - 1] */
    double *out_op2_re,      /* [n_samples][L - 1] */
    double *out_op3_re,      /* [n_samples][L - 2] */
    int *out_final_dims, double *out_final_mps_ri
) {
    MPS *m = mps_alloc(L, chi_max);
    mps_load_raw(m, init_dims, init_mps_ri);

    int cap = 2 * chi_max;
    cpx *A = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *theta = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *U = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    double *S = (double *)malloc((size_t)cap * sizeof(double));
    cpx *Vh = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *tmp = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));

    mps_right_canonicalize(m);

    int next_sample = 0;
    /* Check step 0 */
    if (next_sample < n_samples && sample_steps[next_sample] == 0) {
        compute_all_bond_entropies(m, &out_entropies[next_sample * (L - 1)], A, U, S, Vh, tmp);
        mps_save_raw(m, out_final_dims, out_final_mps_ri);
        mps_measure_bonds_and_triples_c(
            L, chi_max, out_final_dims, out_final_mps_ri,
            op2_ri ? 1 : 0, op2_ri, op3_ri ? 1 : 0, op3_ri,
            &out_op2_re[next_sample * (L - 1)], &out_op3_re[next_sample * (L - 2)]
        );
        next_sample++;
    }

    cpx U4[16];
    for (int step = 1; step <= n_steps; step++) {
        /* 1. Even half-step (L -> R sweep across i = 0, 2, 4...) */
        for (int i = 0; i < L - 1; i++) {
            if (i % 2 == 0) {
                for (int k = 0; k < 16; k++) {
                    U4[k] = c_mk(gates_half_even_ri[2 * ((size_t)i * 16 + k)],
                                 gates_half_even_ri[2 * ((size_t)i * 16 + k) + 1]);
                }
                tebd_apply_bond_lr(m, i, U4, chi_max, theta, U, S, Vh, NULL);
            } else {
                move_center_right(m, i, A, U, S, Vh, tmp);
            }
        }
        /* Return center from L-1 back to 1 (or sweep R -> L applying odd full step!) */
        for (int i = L - 2; i >= 0; i--) {
            if (i % 2 == 1) {
                /* Center is currently at i + 1; apply gate at (i, i+1) and leave center at i */
                int dL = m->dims[i], dM = m->dims[i + 1], dR = m->dims[i + 2];
                for (int k = 0; k < 16; k++) {
                    U4[k] = c_mk(gates_full_odd_ri[2 * ((size_t)i * 16 + k)],
                                 gates_full_odd_ri[2 * ((size_t)i * 16 + k) + 1]);
                }
                cpx *raw = (cpx *)malloc((size_t)dL * 4 * (size_t)dR * sizeof(cpx));
                for (int aL = 0; aL < dL; aL++) {
                    for (int s1 = 0; s1 < 2; s1++) {
                        for (int s2 = 0; s2 < 2; s2++) {
                            for (int aR = 0; aR < dR; aR++) {
                                cpx acc = c_mk(0.0, 0.0);
                                for (int aM = 0; aM < dM; aM++) {
                                    acc = c_add(acc, c_mul(mps_get(m, i, aL, s1, aM), mps_get(m, i + 1, aM, s2, aR)));
                                }
                                raw[(aL * 4 + (s1 * 2 + s2)) * dR + aR] = acc;
                            }
                        }
                    }
                }
                for (int aL = 0; aL < dL; aL++) {
                    for (int so = 0; so < 4; so++) {
                        for (int aR = 0; aR < dR; aR++) {
                            cpx acc = c_mk(0.0, 0.0);
                            for (int si = 0; si < 4; si++) {
                                acc = c_add(acc, c_mul(U4[so * 4 + si], raw[(aL * 4 + si) * dR + aR]));
                            }
                            theta[(aL * 4 + so) * dR + aR] = acc;
                        }
                    }
                }
                free(raw);
                int rows = 2 * dL, cols = 2 * dR, r = 0;
                svd_cplx_thin(rows, cols, theta, U, S, Vh, &r);
                int k_keep = 0;
                double nk = 0.0;
                for (int k = 0; k < r && k < chi_max; k++) {
                    if (S[k] > 1e-12 || k == 0) { k_keep++; nk += S[k] * S[k]; } else break;
                }
                double invn = (nk > 1e-30) ? (1.0 / sqrt(nk)) : 1.0;
                m->dims[i + 1] = k_keep;
                for (int aL = 0; aL < dL; aL++) {
                    for (int s1 = 0; s1 < 2; s1++) {
                        for (int k = 0; k < k_keep; k++) {
                            double sk = S[k] * invn;
                            cpx v = U[(aL * 2 + s1) * r + k];
                            mps_set(m, i, aL, s1, k, c_mk(v.re * sk, v.im * sk));
                        }
                    }
                }
                for (int k = 0; k < k_keep; k++) {
                    for (int s2 = 0; s2 < 2; s2++) {
                        for (int aR = 0; aR < dR; aR++) {
                            mps_set(m, i + 1, k, s2, aR, Vh[k * cols + (s2 * dR + aR)]);
                        }
                    }
                }
            } else {
                move_center_left(m, i + 1, A, U, S, Vh, tmp);
            }
        }
        /* 2. Final even half-step (L -> R across i = 0, 2, 4...), then return to site 0 */
        for (int i = 0; i < L - 1; i++) {
            if (i % 2 == 0) {
                for (int k = 0; k < 16; k++) {
                    U4[k] = c_mk(gates_half_even_ri[2 * ((size_t)i * 16 + k)],
                                 gates_half_even_ri[2 * ((size_t)i * 16 + k) + 1]);
                }
                tebd_apply_bond_lr(m, i, U4, chi_max, theta, U, S, Vh, NULL);
            } else {
                move_center_right(m, i, A, U, S, Vh, tmp);
            }
        }
        for (int i = L - 1; i >= 1; i--) move_center_left(m, i, A, U, S, Vh, tmp);

        if (next_sample < n_samples && sample_steps[next_sample] == step) {
            compute_all_bond_entropies(m, &out_entropies[next_sample * (L - 1)], A, U, S, Vh, tmp);
            mps_save_raw(m, out_final_dims, out_final_mps_ri);
            mps_measure_bonds_and_triples_c(
                L, chi_max, out_final_dims, out_final_mps_ri,
                op2_ri ? 1 : 0, op2_ri, op3_ri ? 1 : 0, op3_ri,
                &out_op2_re[next_sample * (L - 1)], &out_op3_re[next_sample * (L - 2)]
            );
            next_sample++;
        }
    }

    mps_save_raw(m, out_final_dims, out_final_mps_ri);
    free(A); free(theta); free(U); free(S); free(Vh); free(tmp);
    mps_free(m);
    return 0;
}

/* ---------- Exact All-Pairs 1-site & 2-site Mutual Information I(i:j) from Right-Canonical MPS ---------- */
static double entropy_from_herm_matrix(int n, cpx *rho) {
    double *a_ri = (double *)malloc((size_t)2 * (size_t)n * (size_t)n * sizeof(double));
    double *evals = (double *)malloc((size_t)n * sizeof(double));
    for (int i = 0; i < n * n; i++) {
        a_ri[2 * i] = rho[i].re;
        a_ri[2 * i + 1] = rho[i].im;
    }
    herm_eigh_c(n, a_ri, evals, NULL);
    double sum_pos = 0.0;
    for (int i = 0; i < n; i++) { if (evals[i] > 0.0) sum_pos += evals[i]; }
    double inv = (sum_pos > 1e-15) ? (1.0 / sum_pos) : 1.0;
    double ent = 0.0;
    for (int i = 0; i < n; i++) {
        double p = evals[i] * inv;
        if (p > 1e-15) ent -= p * log(p);
    }
    free(a_ri); free(evals);
    return ent;
}

int mps_all_pairs_mi_c(
    int L, int chi_max, const int *dims, const double *mps_ri,
    double *out_S1,       /* [L] */
    double *out_mi_matrix /* [L * L] */
) {
    MPS *m = mps_alloc(L, chi_max);
    mps_load_raw(m, dims, mps_ri);
    int cap = 2 * chi_max;
    cpx *A = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *U = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    double *S = (double *)malloc((size_t)cap * sizeof(double));
    cpx *Vh = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *tmp = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    mps_right_canonicalize(m); /* Center at 0, all i>=1 right-canonical! */

    /* First compute 1-site RDMs by walking left-to-right (moving orthogonality center 0 -> L-1) */
    for (int i = 0; i < L; i++) {
        int dL = m->dims[i], dR = m->dims[i + 1];
        cpx rho1[4];
        memset(rho1, 0, sizeof(rho1));
        for (int so = 0; so < 2; so++) {
            for (int si = 0; si < 2; si++) {
                cpx acc = c_mk(0.0, 0.0);
                for (int a = 0; a < dL; a++) {
                    for (int b = 0; b < dR; b++) {
                        acc = c_add(acc, c_mul(c_conj(mps_get(m, i, a, so, b)), mps_get(m, i, a, si, b)));
                    }
                }
                rho1[so * 2 + si] = acc;
            }
        }
        out_S1[i] = entropy_from_herm_matrix(2, rho1);
        if (i < L - 1) move_center_right(m, i, A, U, S, Vh, tmp);
    }
    /* Restore center to site 0 so all sites >= 1 are right-canonical, then walk i = 0 .. L-2 */
    for (int i = L - 1; i >= 1; i--) move_center_left(m, i, A, U, S, Vh, tmp);

    memset(out_mi_matrix, 0, (size_t)L * (size_t)L * sizeof(double));
    size_t chi2 = (size_t)chi_max * (size_t)chi_max;
    /* L_open[s_b * 2 + s_k][b * dCur + a] represents ket (a) & bra (b) transfer matrix */
    cpx *L_open = (cpx *)malloc(4 * chi2 * sizeof(cpx));
    cpx *L_next = (cpx *)malloc(4 * chi2 * sizeof(cpx));

    for (int i = 0; i < L - 1; i++) {
        int dL = m->dims[i], dM = m->dims[i + 1];
        /* Open at site i: L_open[sb, sk][bM, aM] = sum_{aL} conj(M[i][aL, sb, bM]) * M[i][aL, sk, aM] */
        for (int sb = 0; sb < 2; sb++) {
            for (int sk = 0; sk < 2; sk++) {
                cpx *blk = &L_open[(size_t)(sb * 2 + sk) * chi2];
                for (int bM = 0; bM < dM; bM++) {
                    for (int aM = 0; aM < dM; aM++) {
                        cpx acc = c_mk(0.0, 0.0);
                        for (int aL = 0; aL < dL; aL++) {
                            acc = c_add(acc, c_mul(c_conj(mps_get(m, i, aL, sb, bM)),
                                                   mps_get(m, i, aL, sk, aM)));
                        }
                        blk[bM * dM + aM] = acc;
                    }
                }
            }
        }

        for (int j = i + 1; j < L; j++) {
            int dC = m->dims[j], dR = m->dims[j + 1];
            /* Close at site j (right-canonical for >= j): rho2[(sb1,sb2), (sk1,sk2)] = sum_{bC,aC,s,aR} ... */
            cpx rho2[16];
            for (int sb1 = 0; sb1 < 2; sb1++) {
                for (int sk1 = 0; sk1 < 2; sk1++) {
                    const cpx *blk = &L_open[(size_t)(sb1 * 2 + sk1) * chi2];
                    for (int sb2 = 0; sb2 < 2; sb2++) {
                        for (int sk2 = 0; sk2 < 2; sk2++) {
                            cpx acc = c_mk(0.0, 0.0);
                            for (int bC = 0; bC < dC; bC++) {
                                for (int aC = 0; aC < dC; aC++) {
                                    cpx lv = blk[bC * dC + aC];
                                    if (c_abs2(lv) == 0.0) continue;
                                    cpx inner = c_mk(0.0, 0.0);
                                    for (int aR = 0; aR < dR; aR++) {
                                        inner = c_add(inner, c_mul(c_conj(mps_get(m, j, bC, sb2, aR)),
                                                                   mps_get(m, j, aC, sk2, aR)));
                                    }
                                    acc = c_add(acc, c_mul(lv, inner));
                                }
                            }
                            rho2[(sb1 * 2 + sb2) * 4 + (sk1 * 2 + sk2)] = acc;
                        }
                    }
                }
            }
            double s12 = entropy_from_herm_matrix(4, rho2);
            double mi = out_S1[i] + out_S1[j] - s12;
            if (mi < 0.0 && mi > -1e-12) mi = 0.0;
            out_mi_matrix[i * L + j] = mi;
            out_mi_matrix[j * L + i] = mi;

            if (j < L - 1) {
                /* Propagate L_open across identity at site j:
                 * L_next[bR, aR] = sum_{s, bC, aC} conj(M[j][bC,s,bR]) * L_open[bC,aC] * M[j][aC,s,aR] */
                for (int s1_pair = 0; s1_pair < 4; s1_pair++) {
                    const cpx *src = &L_open[(size_t)s1_pair * chi2];
                    cpx *dst = &L_next[(size_t)s1_pair * chi2];
                    memset(dst, 0, (size_t)dR * (size_t)dR * sizeof(cpx));
                    for (int s = 0; s < 2; s++) {
                        /* T[bC, aR] = sum_{aC} src[bC, aC] * M[j][aC, s, aR] */
                        for (int bC = 0; bC < dC; bC++) {
                            for (int aR = 0; aR < dR; aR++) {
                                cpx acc = c_mk(0.0, 0.0);
                                for (int aC = 0; aC < dC; aC++) {
                                    acc = c_add(acc, c_mul(src[bC * dC + aC], mps_get(m, j, aC, s, aR)));
                                }
                                tmp[bC * dR + aR] = acc;
                            }
                        }
                        for (int bR = 0; bR < dR; bR++) {
                            for (int aR = 0; aR < dR; aR++) {
                                cpx acc = c_mk(0.0, 0.0);
                                for (int bC = 0; bC < dC; bC++) {
                                    acc = c_add(acc, c_mul(c_conj(mps_get(m, j, bC, s, bR)), tmp[bC * dR + aR]));
                                }
                                dst[bR * dR + aR] = c_add(dst[bR * dR + aR], acc);
                            }
                        }
                    }
                }
                memcpy(L_open, L_next, 4 * chi2 * sizeof(cpx));
            }
        }
        /* Advance orthogonality center i -> i + 1 for the next starting site */
        move_center_right(m, i, A, U, S, Vh, tmp);
    }

    free(L_open); free(L_next);
    free(A); free(U); free(S); free(Vh); free(tmp);
    mps_free(m);
    return 0;
}

/* ---------- Sparse CSR Hermitian Matvec, Sequential Deflated Lanczos, & Krylov expmv ---------- */
static void csr_matvec(
    int n, const int *row_ptr, const int *col_idx, const double *vals_ri,
    const cpx *x, cpx *y
) {
    for (int i = 0; i < n; i++) {
        cpx acc = c_mk(0.0, 0.0);
        int end = row_ptr[i + 1];
        for (int p = row_ptr[i]; p < end; p++) {
            int j = col_idx[p];
            cpx hij = c_mk(vals_ri[2 * p], vals_ri[2 * p + 1]);
            acc = c_add(acc, c_mul(hij, x[j]));
        }
        y[i] = acc;
    }
}

static cpx vec_dot(int n, const cpx *a, const cpx *b) {
    cpx acc = c_mk(0.0, 0.0);
    for (int i = 0; i < n; i++) {
        acc = c_add(acc, c_mul(c_conj(a[i]), b[i]));
    }
    return acc;
}

static double vec_norm2(int n, const cpx *a) {
    double s = 0.0;
    for (int i = 0; i < n; i++) s += c_abs2(a[i]);
    return s;
}

int sparse_herm_lanczos_c(
    int n, const int *row_ptr, const int *col_idx, const double *vals_ri,
    const double *init_ri, int max_iter, int n_restarts, int n_eigs,
    double *out_evals, double *out_vecs_ri
) {
    if (n <= 0 || max_iter <= 0 || n_eigs <= 0) return -1;
    if (n_eigs > n) n_eigs = n;
    int m_cap = max_iter < n ? max_iter : n;
    if (m_cap < 1) m_cap = 1;

    cpx *V = (cpx *)malloc((size_t)(m_cap + 1) * (size_t)n * sizeof(cpx));
    cpx *found = (cpx *)malloc((size_t)n_eigs * (size_t)n * sizeof(cpx));
    cpx *w = (cpx *)malloc((size_t)n * sizeof(cpx));
    double *T_ri = (double *)malloc((size_t)2 * m_cap * m_cap * sizeof(double));
    double *t_evals = (double *)malloc((size_t)m_cap * sizeof(double));
    double *t_evecs = (double *)malloc((size_t)2 * m_cap * m_cap * sizeof(double));
    if (!V || !found || !w || !T_ri || !t_evals || !t_evecs) {
        free(V); free(found); free(w); free(T_ri); free(t_evals); free(t_evecs);
        return -2;
    }

    for (int eig = 0; eig < n_eigs; eig++) {
        /* Deterministic seeded non-sparse starting vector orthogonalized against prior eigenvectors */
        for (int i = 0; i < n; i++) {
            if (eig == 0 && init_ri != NULL) {
                V[i] = c_mk(init_ri[2 * i], init_ri[2 * i + 1]);
            } else {
                uint64_t x = (uint64_t)(i + 1) * 0x9E3779B97F4A7C15ULL + (uint64_t)(eig + 1) * 0xBF58476D1CE4E5B9ULL;
                x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
                double r1 = (double)((int64_t)(x >> 11) % 200001 - 100000) / 100000.0;
                double r2 = (double)((int64_t)((x * 6364136223846793005ULL) >> 13) % 200001 - 100000) / 100000.0;
                V[i] = c_mk(r1 + 0.13, 0.05 * r2);
            }
        }
        double best_eval = 0.0;
        for (int rst = 0; rst <= n_restarts; rst++) {
            /* Deflate previously found eigenvectors (2 passes) */
            for (int pass = 0; pass < 2; pass++) {
                for (int prev = 0; prev < eig; prev++) {
                    cpx ov = vec_dot(n, &found[(size_t)prev * (size_t)n], V);
                    for (int i = 0; i < n; i++) {
                        V[i] = c_sub(V[i], c_mul(ov, found[(size_t)prev * (size_t)n + i]));
                    }
                }
            }
            double nrm = sqrt(vec_norm2(n, V));
            if (nrm < 1e-14) {
                for (int i = 0; i < n; i++) V[i] = c_mk((i == (eig + rst) % n) ? 1.0 : 0.0, 0.0);
                for (int pass = 0; pass < 2; pass++) {
                    for (int prev = 0; prev < eig; prev++) {
                        cpx ov = vec_dot(n, &found[(size_t)prev * (size_t)n], V);
                        for (int i = 0; i < n; i++) V[i] = c_sub(V[i], c_mul(ov, found[(size_t)prev * (size_t)n + i]));
                    }
                }
                nrm = sqrt(vec_norm2(n, V));
            }
            double invn = (nrm > 1e-30) ? (1.0 / nrm) : 1.0;
            for (int i = 0; i < n; i++) V[i] = c_mk(V[i].re * invn, V[i].im * invn);

            double *alpha = (double *)calloc((size_t)m_cap, sizeof(double));
            double *beta = (double *)calloc((size_t)m_cap, sizeof(double));
            int m = 0;
            for (int j = 0; j < m_cap; j++) {
                cpx *vj = &V[(size_t)j * (size_t)n];
                csr_matvec(n, row_ptr, col_idx, vals_ri, vj, w);
                /* Project out found eigenvectors so orthogonal subspace stays clean */
                for (int prev = 0; prev < eig; prev++) {
                    cpx ov = vec_dot(n, &found[(size_t)prev * (size_t)n], w);
                    for (int i = 0; i < n; i++) {
                        w[i] = c_sub(w[i], c_mul(ov, found[(size_t)prev * (size_t)n + i]));
                    }
                }
                if (j > 0) {
                    cpx *vjm1 = &V[(size_t)(j - 1) * (size_t)n];
                    for (int i = 0; i < n; i++) {
                        w[i] = c_sub(w[i], c_mk(beta[j - 1] * vjm1[i].re, beta[j - 1] * vjm1[i].im));
                    }
                }
                double aj = vec_dot(n, vj, w).re;
                alpha[j] = aj;
                for (int i = 0; i < n; i++) {
                    w[i] = c_sub(w[i], c_mk(aj * vj[i].re, aj * vj[i].im));
                }
                /* Two-pass full reorthogonalization against V[0..j] and found[0..eig-1] */
                for (int pass = 0; pass < 2; pass++) {
                    for (int prev = 0; prev < eig; prev++) {
                        cpx ov = vec_dot(n, &found[(size_t)prev * (size_t)n], w);
                        for (int i = 0; i < n; i++) {
                            w[i] = c_sub(w[i], c_mul(ov, found[(size_t)prev * (size_t)n + i]));
                        }
                    }
                    for (int k = 0; k <= j; k++) {
                        cpx ov = vec_dot(n, &V[(size_t)k * (size_t)n], w);
                        cpx *vk = &V[(size_t)k * (size_t)n];
                        for (int i = 0; i < n; i++) w[i] = c_sub(w[i], c_mul(ov, vk[i]));
                    }
                }
                m = j + 1;
                double b = sqrt(vec_norm2(n, w));
                if (j + 1 < m_cap) {
                    if (b < 1e-13) break;
                    beta[j] = b;
                    double invb = 1.0 / b;
                    cpx *vjp1 = &V[(size_t)(j + 1) * (size_t)n];
                    for (int i = 0; i < n; i++) vjp1[i] = c_mk(w[i].re * invb, w[i].im * invb);
                }
            }
            memset(T_ri, 0, (size_t)2 * m * m * sizeof(double));
            for (int r = 0; r < m; r++) {
                T_ri[2 * (r * m + r)] = alpha[r];
                if (r + 1 < m) {
                    T_ri[2 * (r * m + r + 1)] = beta[r];
                    T_ri[2 * ((r + 1) * m + r)] = beta[r];
                }
            }
            herm_eigh_c(m, T_ri, t_evals, t_evecs);
            best_eval = t_evals[0];
            cpx *dst = &found[(size_t)eig * (size_t)n];
            memset(dst, 0, (size_t)n * sizeof(cpx));
            for (int k = 0; k < m; k++) {
                cpx ck = c_mk(t_evecs[2 * (k * m + 0)], t_evecs[2 * (k * m + 0) + 1]);
                cpx *vk = &V[(size_t)k * (size_t)n];
                for (int i = 0; i < n; i++) dst[i] = c_add(dst[i], c_mul(ck, vk[i]));
            }
            double dnorm = sqrt(vec_norm2(n, dst));
            double invd = (dnorm > 1e-30) ? (1.0 / dnorm) : 1.0;
            for (int i = 0; i < n; i++) dst[i] = c_mk(dst[i].re * invd, dst[i].im * invd);
            /* Residual check ||H dst - E dst|| */
            csr_matvec(n, row_ptr, col_idx, vals_ri, dst, w);
            best_eval = vec_dot(n, dst, w).re;
            double res2 = 0.0;
            for (int i = 0; i < n; i++) {
                cpx diff = c_sub(w[i], c_mk(best_eval * dst[i].re, best_eval * dst[i].im));
                res2 += c_abs2(diff);
            }
            free(alpha); free(beta);
            if (sqrt(res2) < 1e-11 || m >= n) break;
            memcpy(V, dst, (size_t)n * sizeof(cpx));
        }
        out_evals[eig] = best_eval;
        if (out_vecs_ri) {
            cpx *dst = &found[(size_t)eig * (size_t)n];
            for (int i = 0; i < n; i++) {
                out_vecs_ri[2 * ((size_t)eig * (size_t)n + i)] = dst[i].re;
                out_vecs_ri[2 * ((size_t)eig * (size_t)n + i) + 1] = dst[i].im;
            }
        }
    }

    free(V); free(found); free(w); free(T_ri); free(t_evals); free(t_evecs);
    return 0;
}

int sparse_herm_expmv_c(
    int n, const int *row_ptr, const int *col_idx, const double *vals_ri,
    double dt_re, double dt_im, int krylov_m,
    const double *psi_in_ri, double *psi_out_ri
) {
    if (n <= 0 || krylov_m <= 0) return -1;
    int m_cap = krylov_m < n ? krylov_m : n;
    cpx *V = (cpx *)malloc((size_t)(m_cap + 1) * (size_t)n * sizeof(cpx));
    cpx *w = (cpx *)malloc((size_t)n * sizeof(cpx));
    double *alpha = (double *)calloc((size_t)m_cap, sizeof(double));
    double *beta = (double *)calloc((size_t)m_cap, sizeof(double));
    if (!V || !w || !alpha || !beta) {
        free(V); free(w); free(alpha); free(beta);
        return -2;
    }

    for (int i = 0; i < n; i++) V[i] = c_mk(psi_in_ri[2 * i], psi_in_ri[2 * i + 1]);
    double psi_nrm = sqrt(vec_norm2(n, V));
    if (psi_nrm < 1e-30) {
        memset(psi_out_ri, 0, (size_t)2 * n * sizeof(double));
        free(V); free(w); free(alpha); free(beta);
        return 0;
    }
    double inv_nrm = 1.0 / psi_nrm;
    for (int i = 0; i < n; i++) V[i] = c_mk(V[i].re * inv_nrm, V[i].im * inv_nrm);

    int m = 0;
    for (int j = 0; j < m_cap; j++) {
        cpx *vj = &V[(size_t)j * (size_t)n];
        csr_matvec(n, row_ptr, col_idx, vals_ri, vj, w);
        if (j > 0) {
            cpx *vjm1 = &V[(size_t)(j - 1) * (size_t)n];
            for (int i = 0; i < n; i++) w[i] = c_sub(w[i], c_mk(beta[j - 1] * vjm1[i].re, beta[j - 1] * vjm1[i].im));
        }
        alpha[j] = vec_dot(n, vj, w).re;
        for (int i = 0; i < n; i++) w[i] = c_sub(w[i], c_mk(alpha[j] * vj[i].re, alpha[j] * vj[i].im));
        for (int pass = 0; pass < 2; pass++) {
            for (int k = 0; k <= j; k++) {
                cpx ov = vec_dot(n, &V[(size_t)k * (size_t)n], w);
                cpx *vk = &V[(size_t)k * (size_t)n];
                for (int i = 0; i < n; i++) w[i] = c_sub(w[i], c_mul(ov, vk[i]));
            }
        }
        m = j + 1;
        double b = sqrt(vec_norm2(n, w));
        if (j + 1 < m_cap) {
            if (b < 1e-13) break;
            beta[j] = b;
            double invb = 1.0 / b;
            cpx *vjp1 = &V[(size_t)(j + 1) * (size_t)n];
            for (int i = 0; i < n; i++) vjp1[i] = c_mk(w[i].re * invb, w[i].im * invb);
        }
    }

    double *T_ri = (double *)calloc((size_t)2 * m * m, sizeof(double));
    double *t_evals = (double *)malloc((size_t)m * sizeof(double));
    double *t_evecs = (double *)malloc((size_t)2 * m * m * sizeof(double));
    for (int r = 0; r < m; r++) {
        T_ri[2 * (r * m + r)] = alpha[r];
        if (r + 1 < m) {
            T_ri[2 * (r * m + r + 1)] = beta[r];
            T_ri[2 * ((r + 1) * m + r)] = beta[r];
        }
    }
    herm_eigh_c(m, T_ri, t_evals, t_evecs);

    cpx *coeff = (cpx *)calloc((size_t)m, sizeof(cpx));
    for (int r = 0; r < m; r++) {
        double lr = dt_re * t_evals[r], li = dt_im * t_evals[r];
        double er = exp(lr);
        cpx ex = c_mk(er * cos(li), er * sin(li));
        cpx v0r_conj = c_mk(t_evecs[2 * (0 * m + r)], -t_evecs[2 * (0 * m + r) + 1]);
        cpx weight = c_mul(ex, v0r_conj);
        for (int k = 0; k < m; k++) {
            cpx vkr = c_mk(t_evecs[2 * (k * m + r)], t_evecs[2 * (k * m + r) + 1]);
            coeff[k] = c_add(coeff[k], c_mul(vkr, weight));
        }
    }
    for (int i = 0; i < n; i++) {
        cpx acc = c_mk(0.0, 0.0);
        for (int k = 0; k < m; k++) acc = c_add(acc, c_mul(coeff[k], V[(size_t)k * (size_t)n + i]));
        psi_out_ri[2 * i] = acc.re * psi_nrm;
        psi_out_ri[2 * i + 1] = acc.im * psi_nrm;
    }

    free(coeff); free(T_ri); free(t_evals); free(t_evecs);
    free(V); free(w); free(alpha); free(beta);
    return 0;
}

typedef struct {
    uint64_t env;
    uint32_t s2;
    cpx amp;
} EnvAmp;

static int cmp_env_amp(const void *pa, const void *pb) {
    const EnvAmp *a = (const EnvAmp *)pa;
    const EnvAmp *b = (const EnvAmp *)pb;
    if (a->env < b->env) return -1;
    if (a->env > b->env) return 1;
    return (a->s2 < b->s2) ? -1 : ((a->s2 > b->s2) ? 1 : 0);
}

int basis_state_1_and_2site_mi_c(
    int L, int n_basis, const uint64_t *basis_masks, const double *psi_ri,
    double *out_S1, double *out_mi
) {
    if (L <= 0 || L > 63 || n_basis <= 0) return -1;
    /* Compute exact 1-site RDMs diagonal + off-diagonal over full basis */
    for (int site = 0; site < L; site++) {
        uint64_t bit = 1ULL << (L - 1 - site);
        EnvAmp *ea = (EnvAmp *)malloc((size_t)n_basis * sizeof(EnvAmp));
        for (int r = 0; r < n_basis; r++) {
            uint64_t st = basis_masks[r];
            ea[r].env = st & ~bit;
            ea[r].s2 = (uint32_t)((st & bit) ? 1 : 0);
            ea[r].amp = c_mk(psi_ri[2 * r], psi_ri[2 * r + 1]);
        }
        qsort(ea, (size_t)n_basis, sizeof(EnvAmp), cmp_env_amp);
        cpx rho1[4] = {{0.0, 0.0}, {0.0, 0.0}, {0.0, 0.0}, {0.0, 0.0}};
        int p = 0;
        while (p < n_basis) {
            uint64_t cur_env = ea[p].env;
            cpx v[2] = {{0.0, 0.0}, {0.0, 0.0}};
            while (p < n_basis && ea[p].env == cur_env) {
                v[ea[p].s2] = c_add(v[ea[p].s2], ea[p].amp);
                p++;
            }
            for (int sb = 0; sb < 2; sb++) {
                for (int sk = 0; sk < 2; sk++) {
                    rho1[sb * 2 + sk] = c_add(rho1[sb * 2 + sk], c_mul(c_conj(v[sb]), v[sk]));
                }
            }
        }
        out_S1[site] = entropy_from_herm_matrix(2, rho1);
        free(ea);
    }

    memset(out_mi, 0, (size_t)L * (size_t)L * sizeof(double));
    EnvAmp *ea2 = (EnvAmp *)malloc((size_t)n_basis * sizeof(EnvAmp));
    for (int i = 0; i < L - 1; i++) {
        uint64_t bi = 1ULL << (L - 1 - i);
        for (int j = i + 1; j < L; j++) {
            uint64_t bj = 1ULL << (L - 1 - j);
            uint64_t keep = bi | bj;
            for (int r = 0; r < n_basis; r++) {
                uint64_t st = basis_masks[r];
                ea2[r].env = st & ~keep;
                ea2[r].s2 = (uint32_t)(((st & bi) ? 2 : 0) | ((st & bj) ? 1 : 0));
                ea2[r].amp = c_mk(psi_ri[2 * r], psi_ri[2 * r + 1]);
            }
            qsort(ea2, (size_t)n_basis, sizeof(EnvAmp), cmp_env_amp);
            cpx rho2[16];
            memset(rho2, 0, sizeof(rho2));
            int p = 0;
            while (p < n_basis) {
                uint64_t cur_env = ea2[p].env;
                cpx v[4] = {{0.0, 0.0}, {0.0, 0.0}, {0.0, 0.0}, {0.0, 0.0}};
                while (p < n_basis && ea2[p].env == cur_env) {
                    v[ea2[p].s2] = c_add(v[ea2[p].s2], ea2[p].amp);
                    p++;
                }
                for (int sb = 0; sb < 4; sb++) {
                    for (int sk = 0; sk < 4; sk++) {
                        rho2[sb * 4 + sk] = c_add(rho2[sb * 4 + sk], c_mul(c_conj(v[sb]), v[sk]));
                    }
                }
            }
            double s12 = entropy_from_herm_matrix(4, rho2);
            double mi = out_S1[i] + out_S1[j] - s12;
            if (mi < 0.0 && mi > -1e-12) mi = 0.0;
            out_mi[i * L + j] = mi;
            out_mi[j * L + i] = mi;
        }
    }
    free(ea2);
    return 0;
}

