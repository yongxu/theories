"""Row OE2, lane oe2-steps: the zero-gap chain of a Kraus channel, by null spaces.
iterZeroGap k = {A : gap(adj^j A) = 0 for j < k}; gap(B) = 0 iff B K_i = K_i adj(B) for every i.
dims(K) returns (dim step 0, dim step 1, ...) up to the first repeated dimension; the computed stopping step
is the least k with d[k] == d[k+1], counting from step zero."""
import numpy as np
TOL = 1e-8
def isqrt(S):
    w, V = np.linalg.eigh(S); return V @ np.diag(w ** -0.5) @ V.conj().T
def normalize(B):
    """right-normalize: K_i = B_i (sum B^* B)^(-1/2); None if the sum is singular"""
    S = sum(b.conj().T @ b for b in B)
    if np.linalg.matrix_rank(S, tol=1e-9) < S.shape[0]: return None
    T = isqrt(S); return [b @ T for b in B]
def null(M):
    if M.shape[1] == 0: return np.zeros((0, 0))
    u, s, vh = np.linalg.svd(M)
    r = int((s > TOL * max(1.0, s[0] if len(s) else 1.0)).sum())
    return vh[r:].conj().T
def maps(K):
    n = K[0].shape[0]; I = np.eye(n)
    Adj = sum(np.kron(k.conj().T, k.T) for k in K)            # row-major vec: vec(AXB) = (A (x) B^T) vec X
    G = np.vstack([np.kron(I, k.T) - np.kron(k, I) @ Adj for k in K])
    return Adj, G
def chain(K, kmax=60):
    """bases Z_k (columns, vectorized) of the steps, until constant"""
    n = K[0].shape[0]; Adj, G = maps(K)
    Z = np.eye(n * n, dtype=complex); out = [Z]; P = np.eye(n * n, dtype=complex)
    for k in range(kmax):
        Nk = null(G @ P @ Z)
        Z2 = Z @ Nk
        out.append(Z2)
        if Z2.shape[1] == Z.shape[1]: break
        Z = Z2; P = Adj @ P
    return out
def dims(K, kmax=60):
    return tuple(z.shape[1] for z in chain(K, kmax))
def L(K):
    d = dims(K); return len(d) - 2
def is_channel(K):
    n = K[0].shape[0]
    return np.allclose(sum(k.conj().T @ k for k in K), np.eye(n), atol=1e-9)
