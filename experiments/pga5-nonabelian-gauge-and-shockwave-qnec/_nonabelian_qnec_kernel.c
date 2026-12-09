/* Self-contained C99 MPS / 2-site DMRG / 2nd-order TEBD / Sparse Lanczos ED /
 * Fast Householder Symmetric Eigensolver kernel for PGA5 Track 1
 * (Non-Abelian SU(2)/S_3 Gauge Entanglement, Pinned XXZ Metric & Shockwave QNEC).
 *
 * Compiles cleanly with zero warnings and zero external dependencies:
 *   /usr/bin/clang -O3 -std=c99 -Wall -Wextra -Werror -shared -fPIC _nonabelian_qnec_kernel.c -lm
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

/* ---------- Fast Real Symmetric Eigensolver (Householder Tridiagonal + Implicit QL) ---------- */
static double pythag_d(double a, double b) {
    double aa = fabs(a), ab = fabs(b);
    if (aa > ab) {
        double r = ab / aa;
        return aa * sqrt(1.0 + r * r);
    }
    if (ab == 0.0) return 0.0;
    double r = aa / ab;
    return ab * sqrt(1.0 + r * r);
}

int real_sym_eigh_c(int n, double *a, double *evals, double *v_out) {
    /* a: n*n row-major symmetric matrix (overwritten if v_out == NULL, preserved in v_out if non-NULL). */
    if (n <= 0) return -1;
    double *z = (double *)malloc((size_t)n * (size_t)n * sizeof(double));
    double *d = (double *)malloc((size_t)n * sizeof(double));
    double *e = (double *)malloc((size_t)n * sizeof(double));
    if (!z || !d || !e) {
        free(z); free(d); free(e);
        return -2;
    }
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            z[i * n + j] = 0.5 * (a[i * n + j] + a[j * n + i]);
        }
    }
    if (n == 1) {
        evals[0] = z[0];
        if (v_out) v_out[0] = 1.0;
        free(z); free(d); free(e);
        return 0;
    }

    /* Householder reduction to tridiagonal form */
    for (int i = n - 1; i >= 1; i--) {
        int l = i - 1;
        double h = 0.0, scale = 0.0;
        if (l > 0) {
            for (int k = 0; k <= l; k++) scale += fabs(z[i * n + k]);
            if (scale == 0.0) {
                e[i] = z[i * n + l];
            } else {
                for (int k = 0; k <= l; k++) {
                    z[i * n + k] /= scale;
                    h += z[i * n + k] * z[i * n + k];
                }
                double f = z[i * n + l];
                double g = (f >= 0.0) ? -sqrt(h) : sqrt(h);
                e[i] = scale * g;
                h -= f * g;
                z[i * n + l] = f - g;
                f = 0.0;
                for (int j = 0; j <= l; j++) {
                    if (v_out) z[j * n + i] = z[i * n + j] / h;
                    double g2 = 0.0;
                    for (int k = 0; k <= j; k++) g2 += z[j * n + k] * z[i * n + k];
                    for (int k = j + 1; k <= l; k++) g2 += z[k * n + j] * z[i * n + k];
                    e[j] = g2 / h;
                    f += e[j] * z[i * n + j];
                }
                double hh = f / (h + h);
                for (int j = 0; j <= l; j++) {
                    f = z[i * n + j];
                    double g2 = e[j] - hh * f;
                    e[j] = g2;
                    for (int k = 0; k <= j; k++) {
                        z[j * n + k] -= (f * e[k] + g2 * z[i * n + k]);
                    }
                }
            }
        } else {
            e[i] = z[i * n + l];
        }
        d[i] = h;
    }
    d[0] = 0.0;
    e[0] = 0.0;

    if (v_out) {
        for (int i = 0; i < n; i++) {
            int l = i - 1;
            if (d[i] != 0.0) {
                for (int j = 0; j <= l; j++) {
                    double g = 0.0;
                    for (int k = 0; k <= l; k++) g += z[i * n + k] * z[k * n + j];
                    for (int k = 0; k <= l; k++) z[k * n + j] -= g * z[k * n + i];
                }
            }
            d[i] = z[i * n + i];
            z[i * n + i] = 1.0;
            for (int j = 0; j <= l; j++) {
                z[j * n + i] = 0.0;
                z[i * n + j] = 0.0;
            }
        }
    } else {
        for (int i = 0; i < n; i++) d[i] = z[i * n + i];
    }

    /* Implicit QL with shifts */
    for (int i = 1; i < n; i++) e[i - 1] = e[i];
    e[n - 1] = 0.0;

    for (int l = 0; l < n; l++) {
        int iter = 0;
        while (1) {
            int m = l;
            for (; m < n - 1; m++) {
                double dd = fabs(d[m]) + fabs(d[m + 1]);
                if (fabs(e[m]) + dd == dd) break;
            }
            if (m == l) break;
            if (iter++ >= 60) break;
            double g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            double r = pythag_d(g, 1.0);
            g = d[m] - d[l] + e[l] / (g + ((g >= 0.0) ? fabs(r) : -fabs(r)));
            double s = 1.0, c = 1.0, p = 0.0;
            int i;
            for (i = m - 1; i >= l; i--) {
                double f = s * e[i];
                double b = c * e[i];
                r = pythag_d(f, g);
                e[i + 1] = r;
                if (r == 0.0) {
                    d[i + 1] -= p;
                    e[m] = 0.0;
                    break;
                }
                s = f / r;
                c = g / r;
                g = d[i + 1] - p;
                r = (d[i] - g) * s + 2.0 * c * b;
                p = s * r;
                d[i + 1] = g + p;
                g = c * r - b;
                if (v_out) {
                    for (int k = 0; k < n; k++) {
                        f = z[k * n + i + 1];
                        z[k * n + i + 1] = s * z[k * n + i] + c * f;
                        z[k * n + i] = c * z[k * n + i] - s * f;
                    }
                }
            }
            if (r == 0.0 && i >= l) continue;
            d[l] -= p;
            e[l] = g;
            e[m] = 0.0;
        }
    }

    int *perm = (int *)malloc((size_t)n * sizeof(int));
    if (!perm) { free(z); free(d); free(e); return -2; }
    for (int i = 0; i < n; i++) perm[i] = i;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (d[perm[j]] < d[perm[i]]) {
                int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
            }
        }
    }
    for (int j = 0; j < n; j++) {
        int cj = perm[j];
        evals[j] = d[cj];
        if (v_out) {
            for (int r = 0; r < n; r++) v_out[r * n + j] = z[r * n + cj];
        }
    }
    free(perm);
    free(z); free(d); free(e);
    return 0;
}

/* ---------- Dense Hermitian Eigensolver (Jacobi, n x n row-major interleaved re/im) ---------- */
int herm_eigh_c(int n, double *a_ri, double *evals, double *v_ri) {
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

                cpx phase = c_mk(apq.re / mag, apq.im / mag);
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

/* ---------- Fast Complex Householder Bidiagonalization + Real Golub-Kahan Thin SVD ---------- */
static int bidiag_svd_real(int n, double *d, double *rv1, double *Ub, double *Vb) {
    double anorm = 0.0;
    for (int i = 0; i < n; i++) {
        double tmp = fabs(d[i]) + fabs(rv1[i]);
        if (tmp > anorm) anorm = tmp;
    }
    if (anorm == 0.0) return 0;
    for (int k = n - 1; k >= 0; k--) {
        for (int its = 0; its < 50; its++) {
            int flag = 1, l = k, nm = k - 1;
            for (l = k; l >= 0; l--) {
                nm = l - 1;
                if (l == 0 || fabs(rv1[l]) <= 1e-15 * anorm || fabs(rv1[l]) + anorm == anorm) {
                    flag = 0;
                    break;
                }
                if (fabs(d[nm]) <= 1e-15 * anorm || fabs(d[nm]) + anorm == anorm) break;
            }
            if (flag) {
                double c = 0.0, s = 1.0;
                for (int i = l; i <= k; i++) {
                    double f = s * rv1[i];
                    rv1[i] = c * rv1[i];
                    if (fabs(f) <= 1e-15 * anorm || fabs(f) + anorm == anorm) break;
                    double g = d[i], h = pythag_d(f, g);
                    d[i] = h;
                    h = 1.0 / h;
                    c = g * h;
                    s = -f * h;
                    if (Ub) {
                        for (int j = 0; j < n; j++) {
                            double y = Ub[j * n + nm], z = Ub[j * n + i];
                            Ub[j * n + nm] = y * c + z * s;
                            Ub[j * n + i] = z * c - y * s;
                        }
                    }
                }
            }
            double z = d[k];
            if (l == k) {
                if (z < 0.0) {
                    d[k] = -z;
                    if (Vb) {
                        for (int j = 0; j < n; j++) Vb[j * n + k] = -Vb[j * n + k];
                    }
                }
                break;
            }
            if (its == 49) return -1;
            double x = d[l];
            nm = k - 1;
            double y = d[nm], g = rv1[nm], h = rv1[k];
            double f = ((y - z) * (y + z) + (g - h) * (g + h)) / (2.0 * h * y);
            g = pythag_d(f, 1.0);
            f = ((x - z) * (x + z) + h * ((y / (f + (f >= 0.0 ? fabs(g) : -fabs(g)))) - h)) / x;
            double c = 1.0, s = 1.0;
            for (int j = l; j <= nm; j++) {
                int i = j + 1;
                g = rv1[i];
                y = d[i];
                h = s * g;
                g = c * g;
                z = pythag_d(f, h);
                rv1[j] = z;
                if (z > 0.0) { c = f / z; s = h / z; } else { c = 1.0; s = 0.0; }
                f = x * c + g * s;
                g = g * c - x * s;
                h = y * s;
                y *= c;
                if (Vb) {
                    for (int jj = 0; jj < n; jj++) {
                        double vx = Vb[jj * n + j], vz = Vb[jj * n + i];
                        Vb[jj * n + j] = vx * c + vz * s;
                        Vb[jj * n + i] = vz * c - vx * s;
                    }
                }
                z = pythag_d(f, h);
                d[j] = z;
                if (z != 0.0) { z = 1.0 / z; c = f * z; s = h * z; }
                f = c * g + s * y;
                x = c * y - s * g;
                if (Ub) {
                    for (int jj = 0; jj < n; jj++) {
                        double uy = Ub[jj * n + j], uz = Ub[jj * n + i];
                        Ub[jj * n + j] = uy * c + uz * s;
                        Ub[jj * n + i] = uz * c - uy * s;
                    }
                }
            }
            rv1[l] = 0.0;
            rv1[k] = f;
            d[k] = x;
        }
    }
    return 0;
}

static int svd_cplx_thin_k(int m, int n, int max_k, const cpx *A_in, cpx *U_out, double *S_out, cpx *Vh_out, int *out_r) {
    int transposed = (m < n) ? 1 : 0;
    int rows = transposed ? n : m;
    int cols = transposed ? m : n;
    int r = cols;
    int k_out = (max_k > 0 && max_k < r) ? max_k : r;
    int need_uv = (U_out != NULL && Vh_out != NULL);

    static int cap_r = 0, cap_c = 0;
    static cpx *W = NULL, *U0 = NULL, *V0 = NULL, *Tmat = NULL, *house_u = NULL, *house_v = NULL;
    static cpx *phase_u = NULL, *phase_v = NULL;
    static double *Ub = NULL, *Vb = NULL, *Ub_perm = NULL, *Vb_perm = NULL;
    static double *d = NULL, *rv1 = NULL, *u_tau = NULL, *v_tau = NULL;
    static int *perm = NULL;

    if (rows > cap_r || cols > cap_c) {
        int nr = (rows > cap_r) ? rows : cap_r;
        int nc = (cols > cap_c) ? cols : cap_c;
        if (nr < 128) nr = 128;
        if (nc < 128) nc = 128;
        free(W); free(U0); free(V0); free(Tmat); free(house_u); free(house_v);
        free(phase_u); free(phase_v);
        free(Ub); free(Vb); free(Ub_perm); free(Vb_perm);
        free(d); free(rv1); free(u_tau); free(v_tau); free(perm);
        size_t rc = (size_t)nr * (size_t)nc;
        size_t cc = (size_t)nc * (size_t)nc;
        W = (cpx *)malloc(rc * sizeof(cpx));
        U0 = (cpx *)malloc(rc * sizeof(cpx));
        V0 = (cpx *)malloc(cc * sizeof(cpx));
        Tmat = (cpx *)malloc(rc * sizeof(cpx));
        house_u = (cpx *)malloc(rc * sizeof(cpx));
        house_v = (cpx *)malloc(cc * sizeof(cpx));
        phase_u = (cpx *)malloc((size_t)nc * sizeof(cpx));
        phase_v = (cpx *)malloc((size_t)nc * sizeof(cpx));
        Ub = (double *)malloc(cc * sizeof(double));
        Vb = (double *)malloc(cc * sizeof(double));
        Ub_perm = (double *)malloc(cc * sizeof(double));
        Vb_perm = (double *)malloc(cc * sizeof(double));
        d = (double *)malloc((size_t)nc * sizeof(double));
        rv1 = (double *)malloc((size_t)nc * sizeof(double));
        u_tau = (double *)malloc((size_t)nc * sizeof(double));
        v_tau = (double *)malloc((size_t)nc * sizeof(double));
        perm = (int *)malloc((size_t)nc * sizeof(int));
        cap_r = nr;
        cap_c = nc;
    }

    size_t rc_cur = (size_t)rows * (size_t)cols;
    size_t cc_cur = (size_t)cols * (size_t)cols;
    memset(d, 0, (size_t)cols * sizeof(double));
    memset(rv1, 0, (size_t)cols * sizeof(double));
    if (need_uv) {
        memset(U0, 0, rc_cur * sizeof(cpx));
        memset(V0, 0, cc_cur * sizeof(cpx));
        memset(Ub, 0, cc_cur * sizeof(double));
        memset(Vb, 0, cc_cur * sizeof(double));
        memset(u_tau, 0, (size_t)cols * sizeof(double));
        memset(v_tau, 0, (size_t)cols * sizeof(double));
        memset(house_u, 0, rc_cur * sizeof(cpx));
        memset(house_v, 0, cc_cur * sizeof(cpx));
        for (int i = 0; i < cols; i++) {
            Ub[i * cols + i] = 1.0;
            Vb[i * cols + i] = 1.0;
            phase_u[i] = c_mk(1.0, 0.0);
            phase_v[i] = c_mk(1.0, 0.0);
        }
    } else {
        memset(u_tau, 0, (size_t)cols * sizeof(double));
        memset(v_tau, 0, (size_t)cols * sizeof(double));
        memset(house_u, 0, rc_cur * sizeof(cpx));
        memset(house_v, 0, cc_cur * sizeof(cpx));
    }

    if (!transposed) {
        memcpy(W, A_in, rc_cur * sizeof(cpx));
    } else {
        for (int i = 0; i < rows; i++) {
            for (int j = 0; j < cols; j++) W[i * cols + j] = c_conj(A_in[j * rows + i]);
        }
    }

    for (int k = 0; k < cols; k++) {
        double n2 = 0.0;
        for (int i = k; i < rows; i++) n2 += c_abs2(W[i * cols + k]);
        double norm = sqrt(n2);
        if (norm > 1e-300) {
            cpx x0 = W[k * cols + k];
            double ax0 = c_abs(x0);
            cpx ph = (ax0 > 1e-300) ? c_mk(x0.re / ax0, x0.im / ax0) : c_mk(1.0, 0.0);
            cpx alpha = c_mk(-ph.re * norm, -ph.im * norm);
            cpx v0 = c_sub(x0, alpha);
            double v2 = c_abs2(v0);
            for (int i = k + 1; i < rows; i++) v2 += c_abs2(W[i * cols + k]);
            if (v2 > 1e-300) {
                double beta = 2.0 / v2;
                u_tau[k] = beta;
                house_u[k * rows + k] = v0;
                for (int i = k + 1; i < rows; i++) house_u[k * rows + i] = W[i * cols + k];
                for (int j = k + 1; j < cols; j++) {
                    cpx dot = c_mul(c_conj(v0), W[k * cols + j]);
                    for (int i = k + 1; i < rows; i++) dot = c_add(dot, c_mul(c_conj(house_u[k * rows + i]), W[i * cols + j]));
                    cpx sc = c_mk(beta * dot.re, beta * dot.im);
                    W[k * cols + j] = c_sub(W[k * cols + j], c_mul(sc, v0));
                    for (int i = k + 1; i < rows; i++) W[i * cols + j] = c_sub(W[i * cols + j], c_mul(sc, house_u[k * rows + i]));
                }
            }
            d[k] = norm;
            phase_u[k] = c_mk(-ph.re, -ph.im);
        }

        if (k + 1 < cols) {
            double r2 = 0.0;
            for (int j = k + 1; j < cols; j++) r2 += c_abs2(W[k * cols + j]);
            double rnorm = sqrt(r2);
            if (rnorm > 1e-300) {
                cpx z0 = c_conj(W[k * cols + (k + 1)]);
                double az0 = c_abs(z0);
                cpx ph = (az0 > 1e-300) ? c_mk(z0.re / az0, z0.im / az0) : c_mk(1.0, 0.0);
                cpx alpha = c_mk(-ph.re * rnorm, -ph.im * rnorm);
                cpx v0 = c_sub(z0, alpha);
                double v2 = c_abs2(v0);
                for (int j = k + 2; j < cols; j++) v2 += c_abs2(W[k * cols + j]);
                if (v2 > 1e-300) {
                    double beta = 2.0 / v2;
                    v_tau[k] = beta;
                    house_v[k * cols + (k + 1)] = v0;
                    for (int j = k + 2; j < cols; j++) house_v[k * cols + j] = c_conj(W[k * cols + j]);
                    for (int i = k + 1; i < rows; i++) {
                        cpx dot = c_mul(W[i * cols + (k + 1)], v0);
                        for (int j = k + 2; j < cols; j++) dot = c_add(dot, c_mul(W[i * cols + j], house_v[k * cols + j]));
                        cpx sc = c_mk(beta * dot.re, beta * dot.im);
                        W[i * cols + (k + 1)] = c_sub(W[i * cols + (k + 1)], c_mul(sc, c_conj(v0)));
                        for (int j = k + 2; j < cols; j++) W[i * cols + j] = c_sub(W[i * cols + j], c_mul(sc, c_conj(house_v[k * cols + j])));
                    }
                }
                rv1[k + 1] = rnorm;
                phase_v[k + 1] = c_mk(-ph.re, ph.im);
            }
        }
    }

    if (!need_uv) {
        bidiag_svd_real(cols, d, rv1, NULL, NULL);
        for (int i = 0; i < cols; i++) perm[i] = i;
        for (int i = 0; i < cols; i++) {
            for (int j = i + 1; j < cols; j++) {
                if (d[perm[j]] > d[perm[i]]) { int t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
            }
        }
        for (int k = 0; k < k_out; k++) S_out[k] = d[perm[k]];
        *out_r = k_out;
        return 0;
    }

    for (int i = 0; i < cols; i++) U0[i * cols + i] = c_mk(1.0, 0.0);
    for (int k = cols - 1; k >= 0; k--) {
        if (u_tau[k] > 0.0) {
            double beta = u_tau[k];
            for (int j = k; j < cols; j++) {
                cpx dot = c_mk(0.0, 0.0);
                for (int i = k; i < rows; i++) dot = c_add(dot, c_mul(c_conj(house_u[k * rows + i]), U0[i * cols + j]));
                cpx sc = c_mk(beta * dot.re, beta * dot.im);
                for (int i = k; i < rows; i++) U0[i * cols + j] = c_sub(U0[i * cols + j], c_mul(sc, house_u[k * rows + i]));
            }
        }
    }
    for (int i = 0; i < cols; i++) V0[i * cols + i] = c_mk(1.0, 0.0);
    for (int k = cols - 2; k >= 0; k--) {
        if (v_tau[k] > 0.0) {
            double beta = v_tau[k];
            for (int j = k + 1; j < cols; j++) {
                cpx dot = c_mk(0.0, 0.0);
                for (int i = k + 1; i < cols; i++) dot = c_add(dot, c_mul(c_conj(house_v[k * cols + i]), V0[i * cols + j]));
                cpx sc = c_mk(beta * dot.re, beta * dot.im);
                for (int i = k + 1; i < cols; i++) V0[i * cols + j] = c_sub(V0[i * cols + j], c_mul(sc, house_v[k * cols + i]));
            }
        }
    }

    cpx du = c_mk(1.0, 0.0), dv = c_mk(1.0, 0.0);
    for (int k = 0; k < cols; k++) {
        du = c_mul(phase_u[k], dv);
        for (int i = 0; i < rows; i++) U0[i * cols + k] = c_mul(U0[i * cols + k], du);
        for (int i = 0; i < cols; i++) V0[i * cols + k] = c_mul(V0[i * cols + k], dv);
        if (k + 1 < cols) dv = c_mul(du, c_conj(phase_v[k + 1]));
    }

    bidiag_svd_real(cols, d, rv1, Ub, Vb);

    for (int i = 0; i < cols; i++) perm[i] = i;
    for (int i = 0; i < cols; i++) {
        for (int j = i + 1; j < cols; j++) {
            if (d[perm[j]] > d[perm[i]]) { int t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
        }
    }
    for (int k = 0; k < k_out; k++) {
        int pk = perm[k];
        S_out[k] = d[pk];
        for (int q = 0; q < cols; q++) {
            Ub_perm[q * k_out + k] = Ub[q * cols + pk];
            Vb_perm[k * cols + q] = Vb[q * cols + pk];
        }
    }

    *out_r = k_out;
    if (!transposed) {
        memset(U_out, 0, (size_t)rows * (size_t)k_out * sizeof(cpx));
        for (int i = 0; i < rows; i++) {
            const cpx *ui = &U0[i * cols];
            cpx *uo = &U_out[i * k_out];
            for (int q = 0; q < cols; q++) {
                cpx u0iq = ui[q];
                const double *ubq = &Ub_perm[q * k_out];
                for (int k = 0; k < k_out; k++) {
                    uo[k].re += u0iq.re * ubq[k];
                    uo[k].im += u0iq.im * ubq[k];
                }
            }
        }
        for (int q = 0; q < cols; q++) {
            cpx *tq = &Tmat[q * cols];
            for (int j = 0; j < cols; j++) {
                cpx v = V0[j * cols + q];
                tq[j] = c_mk(v.re, -v.im);
            }
        }
        memset(Vh_out, 0, (size_t)k_out * (size_t)cols * sizeof(cpx));
        for (int k = 0; k < k_out; k++) {
            const double *vbk = &Vb_perm[k * cols];
            cpx *vhk = &Vh_out[k * cols];
            for (int q = 0; q < cols; q++) {
                double sc = vbk[q];
                const cpx *tq = &Tmat[q * cols];
                for (int j = 0; j < cols; j++) {
                    vhk[j].re += sc * tq[j].re;
                    vhk[j].im += sc * tq[j].im;
                }
            }
        }
    } else {
        memset(U_out, 0, (size_t)cols * (size_t)k_out * sizeof(cpx));
        for (int i = 0; i < cols; i++) {
            const cpx *v0i = &V0[i * cols];
            cpx *uo = &U_out[i * k_out];
            for (int k = 0; k < k_out; k++) {
                const double *vbk = &Vb_perm[k * cols];
                double re = 0.0, im = 0.0;
                for (int q = 0; q < cols; q++) {
                    re += v0i[q].re * vbk[q];
                    im += v0i[q].im * vbk[q];
                }
                uo[k] = c_mk(re, im);
            }
        }
        for (int q = 0; q < cols; q++) {
            cpx *tq = &Tmat[q * rows];
            for (int j = 0; j < rows; j++) {
                cpx v = U0[j * cols + q];
                tq[j] = c_mk(v.re, -v.im);
            }
        }
        memset(Vh_out, 0, (size_t)k_out * (size_t)rows * sizeof(cpx));
        for (int k = 0; k < k_out; k++) {
            cpx *vhk = &Vh_out[k * rows];
            for (int q = 0; q < cols; q++) {
                double uq = Ub_perm[q * k_out + k];
                const cpx *tq = &Tmat[q * rows];
                for (int j = 0; j < rows; j++) {
                    vhk[j].re += uq * tq[j].re;
                    vhk[j].im += uq * tq[j].im;
                }
            }
        }
    }
    return 0;
}

static int svd_cplx_thin(int m, int n, const cpx *A_in, cpx *U_out, double *S_out, cpx *Vh_out, int *out_r) {
    return svd_cplx_thin_k(m, n, 0, A_in, U_out, S_out, Vh_out, out_r);
}

/* ---------- Complex Modified Gram-Schmidt Thin QR & LQ (2-pass, exact orthogonality) ---------- */
static void qr_cplx_thin(int rows, int cols, const cpx *A, cpx *Q, cpx *R) {
    /* A (rows x cols, rows >= cols) = Q (rows x cols) * R (cols x cols) */
    static cpx *W = NULL;
    static size_t w_cap = 0;
    size_t need = (size_t)rows * (size_t)cols;
    if (need > w_cap) {
        free(W);
        w_cap = (need < 16384) ? 16384 : need;
        W = (cpx *)malloc(w_cap * sizeof(cpx));
    }
    memcpy(W, A, need * sizeof(cpx));
    memset(R, 0, (size_t)cols * (size_t)cols * sizeof(cpx));

    for (int j = 0; j < cols; j++) {
        for (int pass = 0; pass < 2; pass++) {
            for (int k = 0; k < j; k++) {
                cpx dot = c_mk(0.0, 0.0);
                for (int i = 0; i < rows; i++) {
                    dot = c_add(dot, c_mul(c_conj(Q[i * cols + k]), W[i * cols + j]));
                }
                R[k * cols + j] = c_add(R[k * cols + j], dot);
                for (int i = 0; i < rows; i++) {
                    W[i * cols + j] = c_sub(W[i * cols + j], c_mul(dot, Q[i * cols + k]));
                }
            }
        }
        double n2 = 0.0;
        for (int i = 0; i < rows; i++) n2 += c_abs2(W[i * cols + j]);
        double nrm = sqrt(n2);
        R[j * cols + j] = c_mk(nrm, 0.0);
        if (nrm > 1e-13) {
            double inv = 1.0 / nrm;
            for (int i = 0; i < rows; i++) {
                Q[i * cols + j] = c_mk(W[i * cols + j].re * inv, W[i * cols + j].im * inv);
            }
        } else {
            for (int try_r = 0; try_r < rows; try_r++) {
                for (int i = 0; i < rows; i++) Q[i * cols + j] = c_mk(i == try_r ? 1.0 : 0.0, 0.0);
                for (int pass = 0; pass < 2; pass++) {
                    for (int k = 0; k < j; k++) {
                        cpx dot = c_mk(0.0, 0.0);
                        for (int i = 0; i < rows; i++) dot = c_add(dot, c_mul(c_conj(Q[i * cols + k]), Q[i * cols + j]));
                        for (int i = 0; i < rows; i++) Q[i * cols + j] = c_sub(Q[i * cols + j], c_mul(dot, Q[i * cols + k]));
                    }
                }
                double q2 = 0.0;
                for (int i = 0; i < rows; i++) q2 += c_abs2(Q[i * cols + j]);
                if (q2 > 1e-12) {
                    double invq = 1.0 / sqrt(q2);
                    for (int i = 0; i < rows; i++) Q[i * cols + j] = c_mk(Q[i * cols + j].re * invq, Q[i * cols + j].im * invq);
                    break;
                }
            }
        }
    }
}

static void lq_cplx_thin(int rows, int cols, const cpx *A, cpx *L_mat, cpx *Q) {
    /* A (rows x cols, cols >= rows) = L_mat (rows x rows) * Q (rows x cols), Q * Q^H = I */
    static cpx *W = NULL;
    static size_t w_cap = 0;
    size_t need = (size_t)rows * (size_t)cols;
    if (need > w_cap) {
        free(W);
        w_cap = (need < 16384) ? 16384 : need;
        W = (cpx *)malloc(w_cap * sizeof(cpx));
    }
    memcpy(W, A, need * sizeof(cpx));
    memset(L_mat, 0, (size_t)rows * (size_t)rows * sizeof(cpx));

    for (int i = 0; i < rows; i++) {
        for (int pass = 0; pass < 2; pass++) {
            for (int k = 0; k < i; k++) {
                cpx dot = c_mk(0.0, 0.0);
                for (int j = 0; j < cols; j++) {
                    dot = c_add(dot, c_mul(W[i * cols + j], c_conj(Q[k * cols + j])));
                }
                L_mat[i * rows + k] = c_add(L_mat[i * rows + k], dot);
                for (int j = 0; j < cols; j++) {
                    W[i * cols + j] = c_sub(W[i * cols + j], c_mul(dot, Q[k * cols + j]));
                }
            }
        }
        double n2 = 0.0;
        for (int j = 0; j < cols; j++) n2 += c_abs2(W[i * cols + j]);
        double nrm = sqrt(n2);
        L_mat[i * rows + i] = c_mk(nrm, 0.0);
        if (nrm > 1e-13) {
            double inv = 1.0 / nrm;
            for (int j = 0; j < cols; j++) {
                Q[i * cols + j] = c_mk(W[i * cols + j].re * inv, W[i * cols + j].im * inv);
            }
        } else {
            for (int try_c = 0; try_c < cols; try_c++) {
                for (int j = 0; j < cols; j++) Q[i * cols + j] = c_mk(j == try_c ? 1.0 : 0.0, 0.0);
                for (int pass = 0; pass < 2; pass++) {
                    for (int k = 0; k < i; k++) {
                        cpx dot = c_mk(0.0, 0.0);
                        for (int j = 0; j < cols; j++) dot = c_add(dot, c_mul(Q[i * cols + j], c_conj(Q[k * cols + j])));
                        for (int j = 0; j < cols; j++) Q[i * cols + j] = c_sub(Q[i * cols + j], c_mul(dot, Q[k * cols + j]));
                    }
                }
                double q2 = 0.0;
                for (int j = 0; j < cols; j++) q2 += c_abs2(Q[i * cols + j]);
                if (q2 > 1e-12) {
                    double invq = 1.0 / sqrt(q2);
                    for (int j = 0; j < cols; j++) Q[i * cols + j] = c_mk(Q[i * cols + j].re * invq, Q[i * cols + j].im * invq);
                    break;
                }
            }
        }
    }
}

/* ---------- MPS Container ---------- */
typedef struct {
    int L;
    int chi_max;
    int *dims;
    cpx **tensors;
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
        m->tensors[i][s] = c_mk(1.0, 0.0);
    }
}

static inline cpx mps_get(const MPS *m, int site, int aL, int s, int aR) {
    int dR = m->dims[site + 1];
    return m->tensors[site][(aL * 2 + s) * dR + aR];
}
static inline void mps_set(MPS *m, int site, int aL, int s, int aR, cpx v) {
    int dR = m->dims[site + 1];
    m->tensors[site][(aL * 2 + s) * dR + aR] = v;
}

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
        int rows = dL, cols = 2 * dR;
        for (int a = 0; a < dL; a++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < dR; b++) A[a * cols + (s * dR + b)] = mps_get(m, i, a, s, b);
            }
        }
        int r = 0;
        if (svd_cplx_thin(rows, cols, A, U, S, Vh, &r) != 0) {
            free(A); free(U); free(S); free(Vh); free(tmp); return -2;
        }
        int new_d = (r < m->chi_max) ? r : m->chi_max;
        if (new_d < 1) new_d = 1;

        int dLL = m->dims[i - 1];
        for (int a0 = 0; a0 < dLL; a0++) {
            for (int s0 = 0; s0 < 2; s0++) {
                for (int k = 0; k < new_d; k++) {
                    cpx acc = c_mk(0.0, 0.0);
                    for (int a = 0; a < dL; a++) acc = c_add(acc, c_mul(mps_get(m, i - 1, a0, s0, a), U[a * r + k]));
                    tmp[(a0 * 2 + s0) * new_d + k] = c_mk(acc.re * S[k], acc.im * S[k]);
                }
            }
        }
        m->dims[i] = new_d;
        for (int a0 = 0; a0 < dLL; a0++) {
            for (int s0 = 0; s0 < 2; s0++) {
                for (int k = 0; k < new_d; k++) mps_set(m, i - 1, a0, s0, k, tmp[(a0 * 2 + s0) * new_d + k]);
            }
        }
        for (int k = 0; k < new_d; k++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < dR; b++) mps_set(m, i, k, s, b, Vh[k * cols + (s * dR + b)]);
            }
        }
    }

    int dR0 = m->dims[1];
    double n2 = 0.0;
    for (int s = 0; s < 2; s++) {
        for (int b = 0; b < dR0; b++) n2 += c_abs2(mps_get(m, 0, 0, s, b));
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
typedef struct {
    int L;
    int *dw;
    cpx **W;
} MPO;

static inline cpx mpo_get(const MPO *h, int site, int wL, int wR, int so, int si) {
    int dR = h->dw[site + 1];
    return h->W[site][(((wL * dR + wR) * 2 + so) * 2 + si)];
}

static void update_left_env(const MPS *m, const MPO *h, int site, const cpx *L_cur, cpx *L_next) {
    int dL = m->dims[site];
    int dR = m->dims[site + 1];
    int dwL = h->dw[site];
    int dwR = h->dw[site + 1];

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

static void update_right_env(const MPS *m, const MPO *h, int site, const cpx *R_cur, cpx *R_prev) {
    int dL = m->dims[site];
    int dR = m->dims[site + 1];
    int dwL = h->dw[site];
    int dwR = h->dw[site + 1];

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

static void apply_heff_2site(
    int dL, int dR, int dwL, int dwM, int dwR,
    const cpx *L_env, const cpx *W1, const cpx *W2, const cpx *R_env,
    const cpx *x, cpx *y, cpx *work
) {
    size_t sz1 = (size_t)dL * (size_t)dwL * 4 * (size_t)dR;
    size_t sz2 = (size_t)dL * (size_t)dwM * 4 * (size_t)dR;
    size_t sz3 = (size_t)dL * (size_t)dwR * 4 * (size_t)dR;
    memset(work, 0, (sz1 + sz2 + sz3) * sizeof(cpx));
    cpx *A1 = work;
    cpx *A2 = work + sz1;
    cpx *A3 = A2 + sz2;

    for (int bL = 0; bL < dL; bL++) {
        for (int wL = 0; wL < dwL; wL++) {
            for (int aL = 0; aL < dL; aL++) {
                cpx lv = L_env[(bL * dwL + wL) * dL + aL];
                double lr = lv.re, li = lv.im;
                if (lr == 0.0 && li == 0.0) continue;
                const cpx *xp0 = &x[(aL * 4 + 0) * dR];
                const cpx *xp1 = xp0 + dR;
                const cpx *xp2 = xp1 + dR;
                const cpx *xp3 = xp2 + dR;
                cpx *ap0 = &A1[((bL * dwL + wL) * 4 + 0) * dR];
                cpx *ap1 = ap0 + dR;
                cpx *ap2 = ap1 + dR;
                cpx *ap3 = ap2 + dR;
                for (int aR = 0; aR < dR; aR++) {
                    ap0[aR].re += lr * xp0[aR].re - li * xp0[aR].im;
                    ap0[aR].im += lr * xp0[aR].im + li * xp0[aR].re;
                    ap1[aR].re += lr * xp1[aR].re - li * xp1[aR].im;
                    ap1[aR].im += lr * xp1[aR].im + li * xp1[aR].re;
                    ap2[aR].re += lr * xp2[aR].re - li * xp2[aR].im;
                    ap2[aR].im += lr * xp2[aR].im + li * xp2[aR].re;
                    ap3[aR].re += lr * xp3[aR].re - li * xp3[aR].im;
                    ap3[aR].im += lr * xp3[aR].im + li * xp3[aR].re;
                }
            }
        }
    }
    for (int wL = 0; wL < dwL; wL++) {
        for (int wM = 0; wM < dwM; wM++) {
            for (int so1 = 0; so1 < 2; so1++) {
                for (int si1 = 0; si1 < 2; si1++) {
                    cpx wv = W1[(((wL * dwM + wM) * 2 + so1) * 2 + si1)];
                    double wr = wv.re, wi = wv.im;
                    if (wr == 0.0 && wi == 0.0) continue;
                    for (int bL = 0; bL < dL; bL++) {
                        for (int si2 = 0; si2 < 2; si2++) {
                            const cpx *ap1 = &A1[((bL * dwL + wL) * 4 + (si1 * 2 + si2)) * dR];
                            cpx *ap2 = &A2[((bL * dwM + wM) * 4 + (so1 * 2 + si2)) * dR];
                            for (int aR = 0; aR < dR; aR++) {
                                ap2[aR].re += wr * ap1[aR].re - wi * ap1[aR].im;
                                ap2[aR].im += wr * ap1[aR].im + wi * ap1[aR].re;
                            }
                        }
                    }
                }
            }
        }
    }
    for (int wM = 0; wM < dwM; wM++) {
        for (int wR = 0; wR < dwR; wR++) {
            for (int so2 = 0; so2 < 2; so2++) {
                for (int si2 = 0; si2 < 2; si2++) {
                    cpx wv = W2[(((wM * dwR + wR) * 2 + so2) * 2 + si2)];
                    double wr = wv.re, wi = wv.im;
                    if (wr == 0.0 && wi == 0.0) continue;
                    for (int bL = 0; bL < dL; bL++) {
                        for (int so1 = 0; so1 < 2; so1++) {
                            const cpx *ap2 = &A2[((bL * dwM + wM) * 4 + (so1 * 2 + si2)) * dR];
                            cpx *ap3 = &A3[((bL * dwR + wR) * 4 + (so1 * 2 + so2)) * dR];
                            for (int aR = 0; aR < dR; aR++) {
                                ap3[aR].re += wr * ap2[aR].re - wi * ap2[aR].im;
                                ap3[aR].im += wr * ap2[aR].im + wi * ap2[aR].re;
                            }
                        }
                    }
                }
            }
        }
    }
    memset(y, 0, (size_t)(dL * 4 * dR) * sizeof(cpx));
    for (int bL = 0; bL < dL; bL++) {
        cpx *yp0 = &y[(bL * 4 + 0) * dR];
        cpx *yp1 = yp0 + dR;
        cpx *yp2 = yp1 + dR;
        cpx *yp3 = yp2 + dR;
        for (int wR = 0; wR < dwR; wR++) {
            const cpx *ap0 = &A3[((bL * dwR + wR) * 4 + 0) * dR];
            const cpx *ap1 = ap0 + dR;
            const cpx *ap2 = ap1 + dR;
            const cpx *ap3 = ap2 + dR;
            for (int bR = 0; bR < dR; bR++) {
                const cpx *rp = &R_env[(bR * dwR + wR) * dR];
                double r0 = 0.0, i0 = 0.0, r1 = 0.0, i1 = 0.0, r2 = 0.0, i2 = 0.0, r3 = 0.0, i3 = 0.0;
                for (int aR = 0; aR < dR; aR++) {
                    double rr = rp[aR].re, ri = rp[aR].im;
                    r0 += ap0[aR].re * rr - ap0[aR].im * ri;
                    i0 += ap0[aR].re * ri + ap0[aR].im * rr;
                    r1 += ap1[aR].re * rr - ap1[aR].im * ri;
                    i1 += ap1[aR].re * ri + ap1[aR].im * rr;
                    r2 += ap2[aR].re * rr - ap2[aR].im * ri;
                    i2 += ap2[aR].re * ri + ap2[aR].im * rr;
                    r3 += ap3[aR].re * rr - ap3[aR].im * ri;
                    i3 += ap3[aR].re * ri + ap3[aR].im * rr;
                }
                yp0[bR].re += r0; yp0[bR].im += i0;
                yp1[bR].re += r1; yp1[bR].im += i1;
                yp2[bR].re += r2; yp2[bR].im += i2;
                yp3[bR].re += r3; yp3[bR].im += i3;
            }
        }
    }
}

static double sym_tridiag_min_eval_c(int n, const double *d_in, const double *e_in) {
    double d_buf[128], e_buf[128];
    double *dp = d_buf, *ep = e_buf;
    int heap = 0;
    if (n > 128) {
        dp = (double *)malloc((size_t)n * sizeof(double));
        ep = (double *)malloc((size_t)n * sizeof(double));
        heap = 1;
    }
    for (int i = 0; i < n; i++) dp[i] = d_in[i];
    for (int i = 0; i < n - 1; i++) ep[i] = e_in[i];
    ep[n - 1] = 0.0;

    for (int l = 0; l < n; l++) {
        int iter = 0;
        for (;;) {
            int m = l;
            for (; m < n - 1; m++) {
                double dd = fabs(dp[m]) + fabs(dp[m + 1]);
                if (fabs(ep[m]) + dd == dd) break;
            }
            if (m == l) break;
            if (iter++ == 60) break;
            double g = (dp[l + 1] - dp[l]) / (2.0 * ep[l]);
            double r = pythag_d(g, 1.0);
            g = dp[m] - dp[l] + ep[l] / (g + ((g >= 0.0) ? fabs(r) : -fabs(r)));
            double s = 1.0, c = 1.0, p = 0.0;
            int i;
            for (i = m - 1; i >= l; i--) {
                double f = s * ep[i];
                double b = c * ep[i];
                r = pythag_d(f, g);
                ep[i + 1] = r;
                if (r == 0.0) {
                    dp[i + 1] -= p;
                    ep[m] = 0.0;
                    break;
                }
                s = f / r;
                c = g / r;
                g = dp[i + 1] - p;
                r = (dp[i] - g) * s + 2.0 * c * b;
                p = s * r;
                dp[i + 1] = g + p;
                g = c * r - b;
            }
            if (r == 0.0 && i >= l) continue;
            dp[l] -= p;
            ep[l] = g;
            ep[m] = 0.0;
        }
    }
    double mn = dp[0];
    for (int i = 1; i < n; i++) {
        if (dp[i] < mn) mn = dp[i];
    }
    if (heap) { free(dp); free(ep); }
    return mn;
}

static double lanczos_2site(
    int dL, int dR, int dwL, int dwM, int dwR,
    const cpx *L_env, const cpx *W1, const cpx *W2, const cpx *R_env,
    cpx *theta, int max_krylov, cpx *Q, cpx *w, cpx *heff_work
) {
    int N = dL * 4 * dR;
    int K = (N < max_krylov) ? N : max_krylov;
    if (K < 1) K = 1;

    if (N <= 40) {
        double *H_ri = (double *)calloc((size_t)2 * (size_t)N * (size_t)N, sizeof(double));
        double *evals = (double *)malloc((size_t)N * sizeof(double));
        double *evecs = (double *)malloc((size_t)2 * (size_t)N * (size_t)N * sizeof(double));
        cpx *ej = (cpx *)calloc((size_t)N, sizeof(cpx));
        cpx *col = (cpx *)calloc((size_t)N, sizeof(cpx));
        for (int j = 0; j < N; j++) {
            memset(ej, 0, (size_t)N * sizeof(cpx));
            ej[j] = c_mk(1.0, 0.0);
            apply_heff_2site(dL, dR, dwL, dwM, dwR, L_env, W1, W2, R_env, ej, col, heff_work);
            for (int i = 0; i < N; i++) {
                H_ri[2 * (i * N + j)] = col[i].re;
                H_ri[2 * (i * N + j) + 1] = col[i].im;
            }
        }
        herm_eigh_c(N, H_ri, evals, evecs);
        double e0 = evals[0];
        for (int i = 0; i < N; i++) theta[i] = c_mk(evecs[2 * (i * N)], evecs[2 * (i * N) + 1]);
        free(H_ri); free(evals); free(evecs); free(ej); free(col);
        return e0;
    }

    double *alpha = (double *)calloc((size_t)K, sizeof(double));
    double *beta = (double *)calloc((size_t)K, sizeof(double));

    double n2 = 0.0;
    for (int i = 0; i < N; i++) n2 += c_abs2(theta[i]);
    if (n2 < 1e-30) { theta[0] = c_mk(1.0, 0.0); n2 = 1.0; }
    double invn = 1.0 / sqrt(n2);
    for (int i = 0; i < N; i++) Q[i] = c_mk(theta[i].re * invn, theta[i].im * invn);

    int actual_K = 0;
    int have_prev = 0;
    double prev_e = 0.0;
    for (int k = 0; k < K; k++) {
        cpx *qk = &Q[(size_t)k * (size_t)N];
        apply_heff_2site(dL, dR, dwL, dwM, dwR, L_env, W1, W2, R_env, qk, w, heff_work);
        double a_k = 0.0;
        for (int i = 0; i < N; i++) a_k += qk[i].re * w[i].re + qk[i].im * w[i].im;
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
        for (int j = 0; j <= k; j++) {
            cpx *qj = &Q[(size_t)j * (size_t)N];
            cpx ov = c_mk(0.0, 0.0);
            for (int i = 0; i < N; i++) ov = c_add(ov, c_mul(c_conj(qj[i]), w[i]));
            for (int i = 0; i < N; i++) w[i] = c_sub(w[i], c_mul(ov, qj[i]));
        }
        actual_K = k + 1;
        if (actual_K >= 5 && (actual_K == 5 || (actual_K - 5) % 2 == 0)) {
            double cur_e = sym_tridiag_min_eval_c(actual_K, alpha, beta);
            if (have_prev && fabs(cur_e - prev_e) < 1e-11) break;
            prev_e = cur_e;
            have_prev = 1;
        }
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
        for (int i = 0; i < N; i++) theta[i] = c_add(theta[i], c_mul(ck, qk[i]));
    }
    double fn2 = 0.0;
    for (int i = 0; i < N; i++) fn2 += c_abs2(theta[i]);
    if (fn2 > 1e-30) {
        double invf = 1.0 / sqrt(fn2);
        for (int i = 0; i < N; i++) theta[i] = c_mk(theta[i].re * invf, theta[i].im * invf);
    }

    free(alpha); free(beta); free(T_ri); free(evals); free(evecs);
    return e0;
}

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
        for (size_t k = 0; k < cnt; k++) h.W[i][k] = c_mk(mpo_ri[2 * (off + k)], mpo_ri[2 * (off + k) + 1]);
        off += cnt;
    }

    MPS *m = mps_alloc(L, chi_max);
    mps_init_product(m, init_spins);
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

    for (int i = L - 1; i >= 1; i--) update_right_env(m, &h, i, R_envs[i + 1], R_envs[i]);

    int svd_cap = 2 * chi_max;
    cpx *theta = (cpx *)malloc((size_t)svd_cap * (size_t)svd_cap * sizeof(cpx));
    cpx *U = (cpx *)malloc((size_t)svd_cap * (size_t)svd_cap * sizeof(cpx));
    double *S = (double *)malloc((size_t)svd_cap * sizeof(double));
    cpx *Vh = (cpx *)malloc((size_t)svd_cap * (size_t)svd_cap * sizeof(cpx));
    int k_alloc = (max_krylov > 1) ? max_krylov : 1;
    size_t n_max = (size_t)chi_max * 4 * (size_t)chi_max;
    cpx *lanc_Q = (cpx *)malloc((size_t)k_alloc * n_max * sizeof(cpx));
    cpx *lanc_w = (cpx *)malloc(n_max * sizeof(cpx));
    cpx *heff_work = (cpx *)malloc(3 * (size_t)max_dw * n_max * sizeof(cpx));

    double E_cur = 0.0;
    for (int sweep = 0; sweep < n_sweeps; sweep++) {
        for (int i = 0; i <= L - 2; i++) {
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
                                  theta, max_krylov, lanc_Q, lanc_w, heff_work);

            int rows = 2 * dL, cols = 2 * dR, r = 0;
            svd_cplx_thin_k(rows, cols, chi_max, theta, U, S, Vh, &r);
            int new_d = (r < chi_max) ? r : chi_max;
            int k_keep = 0;
            double norm_keep = 0.0;
            double s_rel = 1e-12 * ((r > 0 && S[0] > 1e-30) ? S[0] : 1.0);
            for (int k = 0; k < new_d; k++) {
                if (S[k] > s_rel || k == 0) { k_keep++; norm_keep += S[k] * S[k]; } else break;
            }
            double inv_norm = (norm_keep > 1e-30) ? (1.0 / sqrt(norm_keep)) : 1.0;

            m->dims[i + 1] = k_keep;
            for (int aL = 0; aL < dL; aL++) {
                for (int s1 = 0; s1 < 2; s1++) {
                    for (int k = 0; k < k_keep; k++) mps_set(m, i, aL, s1, k, U[(aL * 2 + s1) * r + k]);
                }
            }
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
                                  theta, max_krylov, lanc_Q, lanc_w, heff_work);

            int rows = 2 * dL, cols = 2 * dR, r = 0;
            svd_cplx_thin_k(rows, cols, chi_max, theta, U, S, Vh, &r);
            int new_d = (r < chi_max) ? r : chi_max;
            int k_keep = 0;
            double norm_keep = 0.0;
            double s_rel = 1e-12 * ((r > 0 && S[0] > 1e-30) ? S[0] : 1.0);
            for (int k = 0; k < new_d; k++) {
                if (S[k] > s_rel || k == 0) { k_keep++; norm_keep += S[k] * S[k]; } else break;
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
    free(lanc_Q); free(lanc_w); free(heff_work);
    for (int i = 0; i <= L; i++) { free(L_envs[i]); free(R_envs[i]); }
    free(L_envs); free(R_envs);
    for (int i = 0; i < L; i++) free(h.W[i]);
    free(h.W); free(h.dw);
    mps_free(m);
    return E_cur;
}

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

    int cap = 2 * big_chi;
    cpx *A = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *U = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    double *S = (double *)malloc((size_t)cap * sizeof(double));
    cpx *Vh = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));
    cpx *tmp = (cpx *)malloc((size_t)cap * (size_t)cap * sizeof(cpx));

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

static void tebd_apply_bond(
    MPS *m, int i, const cpx *U4, int chi_max, int s_on_left,
    cpx *raw, cpx *theta, cpx *U, double *S, cpx *Vh, double *out_trunc_err
) {
    int dL = m->dims[i], dM = m->dims[i + 1], dR = m->dims[i + 2];
    memset(raw, 0, (size_t)dL * 4 * (size_t)dR * sizeof(cpx));
    for (int aL = 0; aL < dL; aL++) {
        for (int s1 = 0; s1 < 2; s1++) {
            for (int s2 = 0; s2 < 2; s2++) {
                cpx *rp = &raw[(aL * 4 + (s1 * 2 + s2)) * dR];
                for (int aM = 0; aM < dM; aM++) {
                    cpx l = mps_get(m, i, aL, s1, aM);
                    double lr = l.re, li = l.im;
                    if (lr == 0.0 && li == 0.0) continue;
                    const cpx *mp = &m->tensors[i + 1][(size_t)(aM * 2 + s2) * (size_t)dR];
                    for (int aR = 0; aR < dR; aR++) {
                        rp[aR].re += lr * mp[aR].re - li * mp[aR].im;
                        rp[aR].im += lr * mp[aR].im + li * mp[aR].re;
                    }
                }
            }
        }
    }
    for (int aL = 0; aL < dL; aL++) {
        for (int so = 0; so < 4; so++) {
            cpx *tp = &theta[(aL * 4 + so) * dR];
            memset(tp, 0, (size_t)dR * sizeof(cpx));
            for (int si = 0; si < 4; si++) {
                cpx u = U4[so * 4 + si];
                double ur = u.re, ui = u.im;
                if (ur == 0.0 && ui == 0.0) continue;
                const cpx *rp = &raw[(aL * 4 + si) * dR];
                for (int aR = 0; aR < dR; aR++) {
                    tp[aR].re += ur * rp[aR].re - ui * rp[aR].im;
                    tp[aR].im += ur * rp[aR].im + ui * rp[aR].re;
                }
            }
        }
    }

    int rows = 2 * dL, cols = 2 * dR, r = 0;
    svd_cplx_thin_k(rows, cols, chi_max, theta, U, S, Vh, &r);
    int k_keep = 0;
    double nk = 0.0;
    for (int k = 0; k < r && k < chi_max; k++) {
        if (S[k] > 1e-12 || k == 0) { k_keep++; nk += S[k] * S[k]; } else break;
    }
    double invn = (nk > 1e-30) ? (1.0 / sqrt(nk)) : 1.0;
    if (out_trunc_err) {
        double err = fabs(1.0 - sqrt(nk));
        if (err > *out_trunc_err) *out_trunc_err = err;
    }

    m->dims[i + 1] = k_keep;
    if (!s_on_left) {
        for (int aL = 0; aL < dL; aL++) {
            for (int s1 = 0; s1 < 2; s1++) {
                for (int k = 0; k < k_keep; k++) mps_set(m, i, aL, s1, k, U[(aL * 2 + s1) * r + k]);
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
    } else {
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
                for (int aR = 0; aR < dR; aR++) mps_set(m, i + 1, k, s2, aR, Vh[k * cols + (s2 * dR + aR)]);
            }
        }
    }
}

static void move_center_right(MPS *m, int i, cpx *A, cpx *U, double *S, cpx *Vh, cpx *tmp) {
    int dL = m->dims[i], dR = m->dims[i + 1];
    int rows = 2 * dL, cols = dR;
    for (int a = 0; a < dL; a++) {
        for (int s = 0; s < 2; s++) {
            for (int b = 0; b < dR; b++) A[(a * 2 + s) * dR + b] = mps_get(m, i, a, s, b);
        }
    }
    int dRR = m->dims[i + 2];
    if (rows >= cols) {
        /* Fast QR: A = U (rows x cols) * Vh (R: cols x cols) */
        qr_cplx_thin(rows, cols, A, U, Vh);
        for (int k = 0; k < cols; k++) {
            for (int s2 = 0; s2 < 2; s2++) {
                for (int b2 = 0; b2 < dRR; b2++) {
                    cpx acc = c_mk(0.0, 0.0);
                    for (int b = 0; b < dR; b++) acc = c_add(acc, c_mul(Vh[k * cols + b], mps_get(m, i + 1, b, s2, b2)));
                    tmp[(k * 2 + s2) * dRR + b2] = acc;
                }
            }
        }
        for (int a = 0; a < dL; a++) {
            for (int s = 0; s < 2; s++) {
                for (int k = 0; k < cols; k++) mps_set(m, i, a, s, k, U[(a * 2 + s) * cols + k]);
            }
        }
        for (int k = 0; k < cols; k++) {
            for (int s2 = 0; s2 < 2; s2++) {
                for (int b2 = 0; b2 < dRR; b2++) mps_set(m, i + 1, k, s2, b2, tmp[(k * 2 + s2) * dRR + b2]);
            }
        }
        return;
    }
    int r = 0;
    svd_cplx_thin(rows, cols, A, U, S, Vh, &r);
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
    int dL = m->dims[i], dR = m->dims[i + 1];
    int rows = dL, cols = 2 * dR;
    for (int a = 0; a < dL; a++) {
        for (int s = 0; s < 2; s++) {
            for (int b = 0; b < dR; b++) A[a * cols + (s * dR + b)] = mps_get(m, i, a, s, b);
        }
    }
    int dLL = m->dims[i - 1];
    if (cols >= rows) {
        /* Fast LQ: A = U (L: rows x rows) * Vh (Q: rows x cols) */
        lq_cplx_thin(rows, cols, A, U, Vh);
        for (int a0 = 0; a0 < dLL; a0++) {
            for (int s0 = 0; s0 < 2; s0++) {
                for (int k = 0; k < rows; k++) {
                    cpx acc = c_mk(0.0, 0.0);
                    for (int a = 0; a < dL; a++) acc = c_add(acc, c_mul(mps_get(m, i - 1, a0, s0, a), U[a * rows + k]));
                    tmp[(a0 * 2 + s0) * rows + k] = acc;
                }
            }
        }
        for (int a0 = 0; a0 < dLL; a0++) {
            for (int s0 = 0; s0 < 2; s0++) {
                for (int k = 0; k < rows; k++) mps_set(m, i - 1, a0, s0, k, tmp[(a0 * 2 + s0) * rows + k]);
            }
        }
        for (int k = 0; k < rows; k++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < dR; b++) mps_set(m, i, k, s, b, Vh[k * cols + (s * dR + b)]);
            }
        }
        return;
    }
    int r = 0;
    svd_cplx_thin(rows, cols, A, U, S, Vh, &r);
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

static void compute_all_bond_entropies(MPS *m, double *out_S, cpx *A, cpx *U, double *S, cpx *Vh, cpx *tmp) {
    int L = m->L;
    for (int i = 0; i < L - 1; i++) {
        int dL = m->dims[i], dR = m->dims[i + 1];
        int rows = 2 * dL, cols = dR, r = 0;
        for (int a = 0; a < dL; a++) {
            for (int s = 0; s < 2; s++) {
                for (int b = 0; b < dR; b++) A[(a * 2 + s) * dR + b] = mps_get(m, i, a, s, b);
            }
        }
        svd_cplx_thin_k(rows, cols, 0, A, NULL, S, NULL, &r);
        double nk = 0.0;
        for (int k = 0; k < r; k++) nk += S[k] * S[k];
        double invn = (nk > 1e-30) ? (1.0 / nk) : 1.0;
        double ent = 0.0;
        for (int k = 0; k < r; k++) {
            double p = (S[k] * S[k]) * invn;
            if (p > 1e-15) ent -= p * log(p);
        }
        out_S[i] = ent;

        if (i < L - 2) move_center_right(m, i, A, U, S, Vh, tmp);
    }
    for (int i = L - 2; i >= 1; i--) move_center_left(m, i, A, U, S, Vh, tmp);
}

static void mps_measure_bonds_and_triples_internal(
    MPS *m, int do_canon, int restore_left,
    int n_op2, const double *op2_ri,
    int n_op3, const double *op3_ri,
    double *out_op2_re, double *out_op3_re,
    cpx *A, cpx *U, double *S, cpx *Vh, cpx *tmp
) {
    int L = m->L;
    if (do_canon) mps_right_canonicalize(m);

    cpx *th2 = (cpx *)malloc((size_t)m->chi_max * 4 * (size_t)m->chi_max * sizeof(cpx));
    cpx *th3 = (cpx *)malloc((size_t)m->chi_max * 8 * (size_t)m->chi_max * sizeof(cpx));

    for (int i = 0; i <= L - 2; i++) {
        int dL = m->dims[i], dM = m->dims[i + 1], dR = m->dims[i + 2];
        int need_th2 = (n_op2 > 0) || (n_op3 > 0 && i <= L - 3);
        if (need_th2) {
            memset(th2, 0, (size_t)dL * 4 * (size_t)dR * sizeof(cpx));
            for (int aL = 0; aL < dL; aL++) {
                for (int s1 = 0; s1 < 2; s1++) {
                    for (int s2 = 0; s2 < 2; s2++) {
                        cpx *tp = &th2[(aL * 4 + (s1 * 2 + s2)) * dR];
                        for (int aM = 0; aM < dM; aM++) {
                            cpx l = mps_get(m, i, aL, s1, aM);
                            double lr = l.re, li = l.im;
                            if (lr == 0.0 && li == 0.0) continue;
                            const cpx *mp = &m->tensors[i + 1][(size_t)(aM * 2 + s2) * (size_t)dR];
                            for (int aR = 0; aR < dR; aR++) {
                                tp[aR].re += lr * mp[aR].re - li * mp[aR].im;
                                tp[aR].im += lr * mp[aR].im + li * mp[aR].re;
                            }
                        }
                    }
                }
            }
        }
        if (n_op2 > 0) {
            const double *op = &op2_ri[2 * (size_t)i * 16];
            cpx ev = c_mk(0.0, 0.0);
            for (int aL = 0; aL < dL; aL++) {
                for (int sb = 0; sb < 4; sb++) {
                    const cpx *tbp = &th2[(aL * 4 + sb) * dR];
                    for (int sk = 0; sk < 4; sk++) {
                        cpx opv = c_mk(op[2 * (sb * 4 + sk)], op[2 * (sb * 4 + sk) + 1]);
                        if (c_abs2(opv) == 0.0) continue;
                        const cpx *tkp = &th2[(aL * 4 + sk) * dR];
                        double re = 0.0, im = 0.0;
                        for (int aR = 0; aR < dR; aR++) {
                            double xr = tbp[aR].re * tkp[aR].re + tbp[aR].im * tkp[aR].im;
                            double xi = tbp[aR].re * tkp[aR].im - tbp[aR].im * tkp[aR].re;
                            re += xr;
                            im += xi;
                        }
                        ev.re += opv.re * re - opv.im * im;
                        ev.im += opv.re * im + opv.im * re;
                    }
                }
            }
            out_op2_re[i] = ev.re;
        }

        if (n_op3 > 0 && i <= L - 3) {
            int dR2 = m->dims[i + 3];
            memset(th3, 0, (size_t)dL * 8 * (size_t)dR2 * sizeof(cpx));
            for (int aL = 0; aL < dL; aL++) {
                for (int s12 = 0; s12 < 4; s12++) {
                    const cpx *t2p = &th2[(aL * 4 + s12) * dR];
                    for (int s3 = 0; s3 < 2; s3++) {
                        cpx *t3p = &th3[(aL * 8 + (s12 * 2 + s3)) * dR2];
                        for (int aR = 0; aR < dR; aR++) {
                            cpx lv = t2p[aR];
                            double lr = lv.re, li = lv.im;
                            if (lr == 0.0 && li == 0.0) continue;
                            const cpx *mp = &m->tensors[i + 2][(size_t)(aR * 2 + s3) * (size_t)dR2];
                            for (int aR2 = 0; aR2 < dR2; aR2++) {
                                t3p[aR2].re += lr * mp[aR2].re - li * mp[aR2].im;
                                t3p[aR2].im += lr * mp[aR2].im + li * mp[aR2].re;
                            }
                        }
                    }
                }
            }
            const double *op = &op3_ri[2 * (size_t)i * 64];
            cpx ev = c_mk(0.0, 0.0);
            for (int aL = 0; aL < dL; aL++) {
                for (int sb = 0; sb < 8; sb++) {
                    const cpx *tbp = &th3[(aL * 8 + sb) * dR2];
                    for (int sk = 0; sk < 8; sk++) {
                        cpx opv = c_mk(op[2 * (sb * 8 + sk)], op[2 * (sb * 8 + sk) + 1]);
                        if (c_abs2(opv) == 0.0) continue;
                        const cpx *tkp = &th3[(aL * 8 + sk) * dR2];
                        double re = 0.0, im = 0.0;
                        for (int aR2 = 0; aR2 < dR2; aR2++) {
                            double xr = tbp[aR2].re * tkp[aR2].re + tbp[aR2].im * tkp[aR2].im;
                            double xi = tbp[aR2].re * tkp[aR2].im - tbp[aR2].im * tkp[aR2].re;
                            re += xr;
                            im += xi;
                        }
                        ev.re += opv.re * re - opv.im * im;
                        ev.im += opv.re * im + opv.im * re;
                    }
                }
            }
            out_op3_re[i] = ev.re;
        }

        if (i < L - 2) move_center_right(m, i, A, U, S, Vh, tmp);
    }

    if (restore_left) {
        for (int i = L - 2; i >= 1; i--) move_center_left(m, i, A, U, S, Vh, tmp);
    }
    free(th2);
    free(th3);
}

void mps_measure_bonds_and_triples_c(
    int L, int chi_max,
    const int *dims, const double *mps_ri,
    int n_op2, const double *op2_ri,
    int n_op3, const double *op3_ri,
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
    mps_measure_bonds_and_triples_internal(m, 1, 0, n_op2, op2_ri, n_op3, op3_ri, out_op2_re, out_op3_re, A, U, S, Vh, tmp);
    free(A); free(U); free(S); free(Vh); free(tmp);
    mps_free(m);
}

int run_tebd2_c(
    int L, int chi_max, int n_steps,
    const int *init_dims, const double *init_mps_ri,
    const double *gates_half_even_ri, const double *gates_full_odd_ri,
    int n_samples, const int *sample_steps,
    const double *op2_ri, const double *op3_ri,
    double *out_entropies,
    double *out_op2_re,
    double *out_op3_re,
    int *out_final_dims, double *out_final_mps_ri,
    double *out_max_trunc_err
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
    double max_trunc_err = 0.0;

    int next_sample = 0;
    if (next_sample < n_samples && sample_steps[next_sample] == 0) {
        compute_all_bond_entropies(m, &out_entropies[next_sample * (L - 1)], A, U, S, Vh, tmp);
        if (op2_ri || op3_ri) {
            mps_measure_bonds_and_triples_internal(
                m, 0, (n_steps > 0),
                op2_ri ? 1 : 0, op2_ri, op3_ri ? 1 : 0, op3_ri,
                &out_op2_re[next_sample * (L - 1)], &out_op3_re[next_sample * (L - 2)],
                A, U, S, Vh, tmp
            );
        }
        next_sample++;
    }

    cpx U4[16];
    int half_pending = 0;
    for (int step = 1; step <= n_steps; step++) {
        for (int i = 0; i < L - 1; i++) {
            if (i % 2 == 0) {
                const double *g = &gates_half_even_ri[2 * (size_t)i * 16];
                if (!half_pending) {
                    for (int k = 0; k < 16; k++) {
                        U4[k] = c_mk(g[2 * k], g[2 * k + 1]);
                    }
                } else {
                    cpx H[16];
                    for (int k = 0; k < 16; k++) {
                        H[k] = c_mk(g[2 * k], g[2 * k + 1]);
                    }
                    for (int r0 = 0; r0 < 4; r0++) {
                        for (int c0 = 0; c0 < 4; c0++) {
                            cpx acc = c_mk(0.0, 0.0);
                            for (int m0 = 0; m0 < 4; m0++) {
                                acc = c_add(acc, c_mul(H[r0 * 4 + m0], H[m0 * 4 + c0]));
                            }
                            U4[r0 * 4 + c0] = acc;
                        }
                    }
                }
                tebd_apply_bond(m, i, U4, chi_max, 0, A, theta, U, S, Vh, &max_trunc_err);
            } else {
                move_center_right(m, i, A, U, S, Vh, tmp);
            }
        }
        for (int i = L - 2; i >= 0; i--) {
            if (i % 2 == 1) {
                for (int k = 0; k < 16; k++) {
                    U4[k] = c_mk(gates_full_odd_ri[2 * ((size_t)i * 16 + k)],
                                 gates_full_odd_ri[2 * ((size_t)i * 16 + k) + 1]);
                }
                tebd_apply_bond(m, i, U4, chi_max, 1, A, theta, U, S, Vh, &max_trunc_err);
            } else {
                move_center_left(m, i + 1, A, U, S, Vh, tmp);
            }
        }
        int is_sample = (next_sample < n_samples && sample_steps[next_sample] == step);
        if (is_sample || step == n_steps) {
            for (int i = 0; i < L - 1; i++) {
                if (i % 2 == 0) {
                    for (int k = 0; k < 16; k++) {
                        U4[k] = c_mk(gates_half_even_ri[2 * ((size_t)i * 16 + k)],
                                     gates_half_even_ri[2 * ((size_t)i * 16 + k) + 1]);
                    }
                    tebd_apply_bond(m, i, U4, chi_max, 0, A, theta, U, S, Vh, &max_trunc_err);
                } else {
                    move_center_right(m, i, A, U, S, Vh, tmp);
                }
            }
            for (int i = L - 1; i >= 1; i--) move_center_left(m, i, A, U, S, Vh, tmp);
            half_pending = 0;

            if (is_sample) {
                compute_all_bond_entropies(m, &out_entropies[next_sample * (L - 1)], A, U, S, Vh, tmp);
                if (op2_ri || op3_ri) {
                    mps_measure_bonds_and_triples_internal(
                        m, 0, (step < n_steps),
                        op2_ri ? 1 : 0, op2_ri, op3_ri ? 1 : 0, op3_ri,
                        &out_op2_re[next_sample * (L - 1)], &out_op3_re[next_sample * (L - 2)],
                        A, U, S, Vh, tmp
                    );
                }
                next_sample++;
            }
        } else {
            half_pending = 1;
        }
    }

    if (out_max_trunc_err) *out_max_trunc_err = max_trunc_err;
    mps_save_raw(m, out_final_dims, out_final_mps_ri);
    free(A); free(theta); free(U); free(S); free(Vh); free(tmp);
    mps_free(m);
    return 0;
}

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
    double *out_S1, double *out_mi_matrix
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
    for (int i = L - 1; i >= 1; i--) move_center_left(m, i, A, U, S, Vh, tmp);

    memset(out_mi_matrix, 0, (size_t)L * (size_t)L * sizeof(double));
    size_t chi2 = (size_t)chi_max * (size_t)chi_max;
    cpx *L_open = (cpx *)malloc(4 * chi2 * sizeof(cpx));
    cpx *L_next = (cpx *)malloc(4 * chi2 * sizeof(cpx));
    cpx *R_all = (cpx *)malloc((size_t)L * 4 * chi2 * sizeof(cpx));
    for (int j = 1; j < L; j++) {
        int dC = m->dims[j], dR = m->dims[j + 1];
        for (int sb2 = 0; sb2 < 2; sb2++) {
            for (int sk2 = 0; sk2 < 2; sk2++) {
                cpx *rblk = &R_all[((size_t)j * 4 + (sb2 * 2 + sk2)) * chi2];
                for (int bC = 0; bC < dC; bC++) {
                    for (int aC = 0; aC < dC; aC++) {
                        cpx inner = c_mk(0.0, 0.0);
                        for (int aR = 0; aR < dR; aR++) {
                            inner = c_add(inner, c_mul(c_conj(mps_get(m, j, bC, sb2, aR)),
                                                       mps_get(m, j, aC, sk2, aR)));
                        }
                        rblk[bC * dC + aC] = inner;
                    }
                }
            }
        }
    }

    for (int i = 0; i < L - 1; i++) {
        int dL = m->dims[i], dM = m->dims[i + 1];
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
            cpx rho2[16];
            int nn = dC * dC;
            for (int p1 = 0; p1 < 4; p1++) {
                const cpx *lblk = &L_open[(size_t)p1 * chi2];
                int sb1 = p1 >> 1, sk1 = p1 & 1;
                for (int p2 = 0; p2 < 4; p2++) {
                    const cpx *rblk = &R_all[((size_t)j * 4 + p2) * chi2];
                    int sb2 = p2 >> 1, sk2 = p2 & 1;
                    cpx acc = c_mk(0.0, 0.0);
                    for (int idx = 0; idx < nn; idx++) {
                        acc = c_add(acc, c_mul(lblk[idx], rblk[idx]));
                    }
                    rho2[(sb1 * 2 + sb2) * 4 + (sk1 * 2 + sk2)] = acc;
                }
            }
            double s12 = entropy_from_herm_matrix(4, rho2);
            double mi = out_S1[i] + out_S1[j] - s12;
            if (mi < 0.0 && mi > -1e-12) mi = 0.0;
            out_mi_matrix[i * L + j] = mi;
            out_mi_matrix[j * L + i] = mi;

            if (j < L - 1) {
                for (int s1_pair = 0; s1_pair < 4; s1_pair++) {
                    const cpx *src = &L_open[(size_t)s1_pair * chi2];
                    cpx *dst = &L_next[(size_t)s1_pair * chi2];
                    memset(dst, 0, (size_t)dR * (size_t)dR * sizeof(cpx));
                    for (int s = 0; s < 2; s++) {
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
        move_center_right(m, i, A, U, S, Vh, tmp);
    }

    free(L_open); free(L_next); free(R_all);
    free(A); free(U); free(S); free(Vh); free(tmp);
    mps_free(m);
    return 0;
}

/* ---------- Sparse CSR Hermitian Matvec & Sequential Deflated Lanczos ---------- */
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
    for (int i = 0; i < n; i++) acc = c_add(acc, c_mul(c_conj(a[i]), b[i]));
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
            for (int pass = 0; pass < 2; pass++) {
                for (int prev = 0; prev < eig; prev++) {
                    cpx ov = vec_dot(n, &found[(size_t)prev * (size_t)n], V);
                    for (int i = 0; i < n; i++) V[i] = c_sub(V[i], c_mul(ov, found[(size_t)prev * (size_t)n + i]));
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
                for (int prev = 0; prev < eig; prev++) {
                    cpx ov = vec_dot(n, &found[(size_t)prev * (size_t)n], w);
                    for (int i = 0; i < n; i++) w[i] = c_sub(w[i], c_mul(ov, found[(size_t)prev * (size_t)n + i]));
                }
                if (j > 0) {
                    cpx *vjm1 = &V[(size_t)(j - 1) * (size_t)n];
                    for (int i = 0; i < n; i++) {
                        w[i] = c_sub(w[i], c_mk(beta[j - 1] * vjm1[i].re, beta[j - 1] * vjm1[i].im));
                    }
                }
                double aj = vec_dot(n, vj, w).re;
                alpha[j] = aj;
                for (int i = 0; i < n; i++) w[i] = c_sub(w[i], c_mk(aj * vj[i].re, aj * vj[i].im));
                for (int pass = 0; pass < 2; pass++) {
                    for (int prev = 0; prev < eig; prev++) {
                        cpx ov = vec_dot(n, &found[(size_t)prev * (size_t)n], w);
                        for (int i = 0; i < n; i++) w[i] = c_sub(w[i], c_mul(ov, found[(size_t)prev * (size_t)n + i]));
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

/* ---------- Exact Extended-Space & 3-Term Edge-Mode Entropy Calculator ---------- */
static void apply_pw4_to_row(const double *W6, double *row1296) {
    /* Apply 6x6 orthogonal W6 to each of the 4 axes of shape (6, 6, 6, 6) in-place. */
    double tmp[1296];
    /* Axis 3 (stride 1) */
    for (int i012 = 0; i012 < 216; i012++) {
        const double *src = &row1296[i012 * 6];
        double *dst = &tmp[i012 * 6];
        for (int p = 0; p < 6; p++) {
            double acc = 0.0;
            for (int g = 0; g < 6; g++) acc += W6[p * 6 + g] * src[g];
            dst[p] = acc;
        }
    }
    /* Axis 2 (stride 6) */
    for (int i01 = 0; i01 < 36; i01++) {
        for (int i3 = 0; i3 < 6; i3++) {
            for (int p = 0; p < 6; p++) {
                double acc = 0.0;
                for (int g = 0; g < 6; g++) acc += W6[p * 6 + g] * tmp[(i01 * 6 + g) * 6 + i3];
                row1296[(i01 * 6 + p) * 6 + i3] = acc;
            }
        }
    }
    /* Axis 1 (stride 36) */
    for (int i0 = 0; i0 < 6; i0++) {
        for (int i23 = 0; i23 < 36; i23++) {
            for (int p = 0; p < 6; p++) {
                double acc = 0.0;
                for (int g = 0; g < 6; g++) acc += W6[p * 6 + g] * row1296[(i0 * 6 + g) * 36 + i23];
                tmp[(i0 * 6 + p) * 36 + i23] = acc;
            }
        }
    }
    /* Axis 0 (stride 216) */
    for (int i123 = 0; i123 < 216; i123++) {
        for (int p = 0; p < 6; p++) {
            double acc = 0.0;
            for (int g = 0; g < 6; g++) acc += W6[p * 6 + g] * tmp[g * 216 + i123];
            row1296[p * 216 + i123] = acc;
        }
    }
}

static void apply_pw4_to_mat_rows(int nA, int nB, const double *W6, const double *C_in, double *C_out) {
    /* C_out[a, b] = sum_{a'} (W6^{\otimes 4})[a, a'] * C_in[a', b] for nA == 1296 */
    (void)nA;
    double col[1296];
    for (int b = 0; b < nB; b++) {
        for (int a = 0; a < 1296; a++) col[a] = C_in[(size_t)a * (size_t)nB + b];
        apply_pw4_to_row(W6, col);
        for (int a = 0; a < 1296; a++) C_out[(size_t)a * (size_t)nB + b] = col[a];
    }
}

int gram_and_sector_entropies_c(
    int nA, int nB, const double *C_mat,
    int n_secs, const int *sec_k, const int *sec_d_edge, const double *V_all,
    const double *W_pw6,
    double *out_S_ext, double *out_H_center, double *out_S_nonabelian, double *out_S_distill
) {
    double *C_work = (double *)malloc((size_t)nA * (size_t)nB * sizeof(double));
    double *rhoA = (double *)calloc((size_t)nA * (size_t)nA, sizeof(double));
    double *rhoA_copy = (double *)malloc((size_t)nA * (size_t)nA * sizeof(double));
    double *evals = (double *)malloc((size_t)nA * sizeof(double));
    if (!C_work || !rhoA || !rhoA_copy || !evals) {
        free(C_work); free(rhoA); free(rhoA_copy); free(evals);
        return -2;
    }
    if (W_pw6 != NULL && nA == 1296) {
        apply_pw4_to_mat_rows(nA, nB, W_pw6, C_mat, C_work);
    } else {
        memcpy(C_work, C_mat, (size_t)nA * (size_t)nB * sizeof(double));
    }

    /* Compute rhoA = C_work * C_work^T with SIMD-friendly contiguous inner loop */
    for (int i = 0; i < nA; i++) {
        const double *ci = &C_work[(size_t)i * (size_t)nB];
        for (int j = i; j < nA; j++) {
            const double *cj = &C_work[(size_t)j * (size_t)nB];
            double acc = 0.0;
            for (int b = 0; b < nB; b++) acc += ci[b] * cj[b];
            rhoA[(size_t)i * (size_t)nA + j] = acc;
            rhoA[(size_t)j * (size_t)nA + i] = acc;
        }
    }
    free(C_work);

    memcpy(rhoA_copy, rhoA, (size_t)nA * (size_t)nA * sizeof(double));
    real_sym_eigh_c(nA, rhoA_copy, evals, NULL);
    double sum_pos = 0.0, c_sum = 0.0;
    for (int i = 0; i < nA; i++) {
        if (evals[i] > 1e-14) {
            double y = evals[i] - c_sum;
            double t = sum_pos + y;
            c_sum = (t - sum_pos) - y;
            sum_pos = t;
        }
    }
    double inv_tr = (sum_pos > 1e-15) ? (1.0 / sum_pos) : 1.0;
    double s_ext = 0.0, c_ent = 0.0;
    for (int i = 0; i < nA; i++) {
        if (evals[i] > 1e-14) {
            double p = evals[i] * inv_tr;
            double term = -p * log(p);
            double y = term - c_ent;
            double t = s_ext + y;
            c_ent = (t - s_ext) - y;
            s_ext = t;
        }
    }
    *out_S_ext = s_ext;

    double h_c = 0.0, s_na = 0.0, s_dist = 0.0;
    double c_hc = 0.0, c_na = 0.0, c_sd = 0.0;
    double p_tot = 0.0;
    size_t v_off = 0;
    double *p_arr = (double *)calloc((size_t)n_secs, sizeof(double));
    double *s_int_arr = (double *)calloc((size_t)n_secs, sizeof(double));
    if (!p_arr || !s_int_arr) {
        free(p_arr); free(s_int_arr);
        free(rhoA); free(rhoA_copy); free(evals);
        return -2;
    }
    for (int s = 0; s < n_secs; s++) {
        int k = sec_k[s];
        int d_edge = sec_d_edge[s];
        if (k <= 0) continue;
        const double *Vs = &V_all[v_off * (size_t)nA];
        v_off += (size_t)k;

        double *Vs_pw = (double *)malloc((size_t)k * (size_t)nA * sizeof(double));
        double *T = (double *)calloc((size_t)k * (size_t)nA, sizeof(double));
        double *M = (double *)calloc((size_t)k * (size_t)k, sizeof(double));
        double *ev_blk = (double *)malloc((size_t)k * sizeof(double));
        if (!Vs_pw || !T || !M || !ev_blk) {
            free(Vs_pw); free(T); free(M); free(ev_blk);
            free(p_arr); free(s_int_arr);
            free(rhoA); free(rhoA_copy); free(evals);
            return -2;
        }
        memcpy(Vs_pw, Vs, (size_t)k * (size_t)nA * sizeof(double));
        if (W_pw6 != NULL && nA == 1296) {
            for (int r = 0; r < k; r++) apply_pw4_to_row(W_pw6, &Vs_pw[(size_t)r * (size_t)nA]);
        }
        for (int r = 0; r < k; r++) {
            const double *vr = &Vs_pw[(size_t)r * (size_t)nA];
            double *tr = &T[(size_t)r * (size_t)nA];
            for (int i = 0; i < nA; i++) {
                double vri = vr[i];
                if (vri == 0.0) continue;
                const double *ri = &rhoA[(size_t)i * (size_t)nA];
                for (int j = 0; j < nA; j++) tr[j] += vri * ri[j];
            }
        }
        for (int r = 0; r < k; r++) {
            const double *tr = &T[(size_t)r * (size_t)nA];
            for (int c = r; c < k; c++) {
                const double *vc = &Vs_pw[(size_t)c * (size_t)nA];
                double acc = 0.0;
                for (int j = 0; j < nA; j++) acc += tr[j] * vc[j];
                double val = acc * (double)d_edge;
                M[r * k + c] = val;
                M[c * k + r] = val;
            }
        }
        double pR = 0.0;
        for (int r = 0; r < k; r++) pR += M[r * k + r];
        if (pR > 1e-14) {
            p_arr[s] = pR;
            p_tot += pR;
            double inv_p = 1.0 / pR;
            for (int i = 0; i < k * k; i++) M[i] *= inv_p;
            real_sym_eigh_c(k, M, ev_blk, NULL);
            double bsum = 0.0;
            for (int i = 0; i < k; i++) { if (ev_blk[i] > 1e-14) bsum += ev_blk[i]; }
            double inv_b = (bsum > 1e-15) ? (1.0 / bsum) : 1.0;
            double s_int = 0.0;
            for (int i = 0; i < k; i++) {
                if (ev_blk[i] > 1e-14) {
                    double pb = ev_blk[i] * inv_b;
                    s_int -= pb * log(pb);
                }
            }
            s_int_arr[s] = s_int;
        }
        free(Vs_pw); free(T); free(M); free(ev_blk);
    }
    double inv_ptot = (p_tot > 1e-15) ? (1.0 / p_tot) : 1.0;
    for (int s = 0; s < n_secs; s++) {
        if (p_arr[s] <= 1e-14) continue;
        double pR = p_arr[s] * inv_ptot;
        {
            double y = (-pR * log(pR)) - c_hc;
            double t = h_c + y;
            c_hc = (t - h_c) - y;
            h_c = t;
        }
        {
            double y = (pR * log((double)sec_d_edge[s])) - c_na;
            double t = s_na + y;
            c_na = (t - s_na) - y;
            s_na = t;
        }
        {
            double y = (pR * s_int_arr[s]) - c_sd;
            double t = s_dist + y;
            c_sd = (t - s_dist) - y;
            s_dist = t;
        }
    }
    free(p_arr); free(s_int_arr);

    *out_H_center = h_c;
    *out_S_nonabelian = s_na;
    *out_S_distill = s_dist;
    free(rhoA); free(rhoA_copy); free(evals);
    return 0;
}

