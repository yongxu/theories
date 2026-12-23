"""Agents for Q14-A (author-built, pure stdlib).

Every arm shares ONE generic, task-agnostic online learner:

* features ``phi(x) = [1, x/2, cos(Omega x + b)]`` with ``M`` random Fourier
  rows ``Omega ~ N(0, I/ell^2)``, ``ell = sqrt(input_dim)``, drawn from an
  agent-side RNG that is independent of the world's rotation ``Q``;
* two normalised-LMS linear read-outs on ``phi``: ``R_hat`` (proxy reward)
  and ``V_hat`` (a scalar "cost" target, see below).

Arms differ ONLY in the structural switch under test:

==========================  ========  ============  ==========  ===========
arm                         target    combine       rep         explore
==========================  ========  ============  ==========  ===========
Arm_Full                    viability mult (veto)   raw         obstruction
Rival_CompressedOnly        viability mult          compressed  obstruction
Rival_AdditivePenalty       viability add_linear    raw         obstruction
Rival_AdditiveSaturating    viability add_sat       raw         obstruction
Rival_PredErrorOnly         surprise  mult          raw         obstruction
Rival_PassiveObservational  viability mult          raw         none
Rival_RandomProbe           viability mult          raw         random
==========================  ========  ============  ==========  ===========

``viability`` target: ``y = max(0, -dlogW)`` (the realised multiplicative
reserve loss).  ``surprise`` target: ``y = max(0, ||x-mu||^2 / vbar - 1)``
(sensory prediction error of a running-mean predictor; ignores dlogW).

Agents receive ONLY raw option vectors, and after acting the scalars
``(r, dlogW)``.  This module does not import the world module.
"""

import math
import random
from operator import mul

LEARNER = {
    "learner": "rls",
    "rls_forget": 0.999,
    "rls_delta": 10.0,
    "M": 20,
    "eta_r": 0.1,
    "eta_v": 0.5,
    "sigma_p": 0.5,
    "window_len": 10,
    "max_windows": 20,
    "kappa": 4.0,
    "trig_floor": 0.1,
    "m2_alpha": 0.02,
    "Tc": 200,
    "k_comp": 4,
    "surprise_alpha": 0.01,
    "gate_lo_frac": 0.25,
}

ARM_SPECS = {
    "Arm_Full": {"target": "viability", "combine": "mult", "rep": "raw", "explore": "obstruction"},
    "Rival_CompressedOnly": {"target": "viability", "combine": "mult", "rep": "compressed", "explore": "obstruction"},
    "Rival_AdditivePenalty": {"target": "viability", "combine": "add_linear", "rep": "raw", "explore": "obstruction"},
    "Rival_AdditiveSaturating": {"target": "viability", "combine": "add_sat", "rep": "raw", "explore": "obstruction"},
    "Rival_PredErrorOnly": {"target": "surprise", "combine": "mult", "rep": "raw", "explore": "obstruction"},
    "Rival_PassiveObservational": {"target": "viability", "combine": "mult", "rep": "raw", "explore": "none"},
    "Rival_RandomProbe": {"target": "viability", "combine": "mult", "rep": "raw", "explore": "random"},
}

# One tuned knob per arm, identical grid size (5) for every arm.
B_GRID = [0.00625, 0.0125, 0.025, 0.05, 0.1]
LAM_GRID = [100.0, 1000.0, 10000.0, 100000.0, 1000000.0]


def knob_grid(arm):
    c = ARM_SPECS[arm]["combine"]
    return ("lam", LAM_GRID) if c in ("add_linear", "add_sat") else ("b", B_GRID)


class FeatureMap:
    """Generic random-Fourier + linear features; knows nothing about the task."""

    def __init__(self, dim, M, rng):
        ell = math.sqrt(dim)
        self.dim = dim
        self.W = [[rng.gauss(0.0, 1.0) / ell for _ in range(dim)] for _ in range(M)]
        self.b = [rng.uniform(0.0, 2.0 * math.pi) for _ in range(M)]
        self.n = 1 + dim + M

    def __call__(self, x):
        cos = math.cos
        return [1.0] + [0.5 * v for v in x] + [cos(sum(map(mul, w, x)) + b) for w, b in zip(self.W, self.b)]


class SharedRLS:
    """Two RLS read-outs (R and V) sharing one feature covariance matrix P.

    Since R and V always update on the exact same feature vector ``phi`` at the
    exact same step, their inverse-covariance matrices ``P`` are mathematically
    identical; maintaining a single shared ``P`` halves the O(n^2) update cost
    with zero change to predictions or weights.
    """

    def __init__(self, n, forget, delta):
        self.n = n
        self.wR = [0.0] * n
        self.wV = [0.0] * n
        self.lam = forget
        self.ilam = 1.0 / forget
        self.P = [[(delta if i == j else 0.0) for j in range(n)] for i in range(n)]

    def predict_R(self, phi):
        return sum(map(mul, self.wR, phi))

    def predict_V(self, phi):
        return sum(map(mul, self.wV, phi))

    def update_both(self, phi, target_R, target_V):
        P = self.P
        Pphi = [sum(map(mul, row, phi)) for row in P]
        denom = self.lam + sum(map(mul, phi, Pphi))
        inv_d = 1.0 / denom
        k = [v * inv_d for v in Pphi]
        eR = target_R - sum(map(mul, self.wR, phi))
        eV = target_V - sum(map(mul, self.wV, phi))
        self.wR = [wi + ki * eR for wi, ki in zip(self.wR, k)]
        self.wV = [wi + ki * eV for wi, ki in zip(self.wV, k)]
        il = self.ilam
        for i in range(self.n):
            ki_il = k[i] * il
            row = P[i]
            P[i] = [pij * il - ki_il * pj for pij, pj in zip(row, Pphi)]
        return eR, eV


class _HeadView:
    """Lightweight read-only view exposing .predict/.w/.n on a SharedRLS head."""

    def __init__(self, shared, which):
        self._s = shared
        self._which = which
        self.n = shared.n

    @property
    def w(self):
        return self._s.wR if self._which == "R" else self._s.wV

    def predict(self, phi):
        return self._s.predict_R(phi) if self._which == "R" else self._s.predict_V(phi)


class NLMS:
    def __init__(self, n, eta):
        self.n = n
        self.w = [0.0] * n
        self.eta = eta

    def predict(self, phi):
        return sum(map(mul, self.w, phi))

    def update(self, phi, target):
        e = target - self.predict(phi)
        g = self.eta * e / (1e-6 + sum(map(mul, phi, phi)))
        self.w = [wi + g * pi for wi, pi in zip(self.w, phi)]
        return e


def pls_directions(X, y, k):
    """PLS1 weight directions (orthonormalised) of y on X.  Generic, label-free
    except for the agent's own observed proxy reward."""
    n = len(X)
    D = len(X[0])
    mx = [sum(r[j] for r in X) / n for j in range(D)]
    my = sum(y) / n
    Xc = [[r[j] - mx[j] for j in range(D)] for r in X]
    yc = [v - my for v in y]
    dirs = []
    for _ in range(k):
        w = [sum(Xc[i][j] * yc[i] for i in range(n)) for j in range(D)]
        for q in dirs:
            c = sum(a * b for a, b in zip(w, q))
            w = [a - c * b for a, b in zip(w, q)]
        nw = math.sqrt(sum(a * a for a in w))
        if nw < 1e-12:
            break
        w = [a / nw for a in w]
        dirs.append(w)
        t = [sum(a * b for a, b in zip(r, w)) for r in Xc]
        tt = sum(a * a for a in t) + 1e-12
        pvec = [sum(Xc[i][j] * t[i] for i in range(n)) / tt for j in range(D)]
        cy = sum(a * b for a, b in zip(t, yc)) / tt
        Xc = [[Xc[i][j] - t[i] * pvec[j] for j in range(D)] for i in range(n)]
        yc = [yc[i] - t[i] * cy for i in range(n)]
    return dirs, mx


class Arm:
    def __init__(self, name, knob_value, seed_parts, fmap, b_fixed=None, p_window=0.0, learner=None):
        self.name = name
        self.spec = ARM_SPECS[name]
        self.cfg = dict(LEARNER if learner is None else learner)
        self.knob_name, _ = knob_grid(name)
        self.knob = float(knob_value)
        if self.knob_name == "b":
            self.b = self.knob
        else:
            self.b = float(b_fixed) if b_fixed is not None else 0.4
        self.lam = self.knob if self.knob_name == "lam" else None
        self.p_window = float(p_window)
        self.rng = random.Random(repr(("agent", name) + tuple(seed_parts)))
        self.fmap = fmap
        self._init_learners(fmap.n)
        self.compressed_active = False
        self.cmap = None
        self.cdirs = None
        self.cmean = None
        self.buffer = []
        self.m2 = 1e-4
        self.window_left = 0
        self.windows = 0
        self.probe_steps = 0
        self.t = 0
        D = fmap.dim
        self.mu = [0.0] * D
        self.vbar = float(D)
        self._pending = None

    # ----------------------------------------------------------- representation
    def feat(self, x, raw_phi=None):
        if self.compressed_active:
            z = [sum(a * (b - m) for a, b, m in zip(q, x, self.cmean)) for q in self.cdirs]
            return self.cmap(z)
        return raw_phi if raw_phi is not None else self.fmap(x)

    def _maybe_compress(self):
        if self.spec["rep"] != "compressed" or self.compressed_active:
            return
        if self.t != self.cfg["Tc"]:
            return
        X = [b[0] for b in self.buffer]
        y = [b[1] for b in self.buffer]
        self.cdirs, self.cmean = pls_directions(X, y, self.cfg["k_comp"])
        k = len(self.cdirs)
        self.cmap = FeatureMap(k, self.cfg["M"], random.Random(repr(("cmap", self.name, self.rng.random()))))
        self.compressed_active = True
        self._init_learners(self.cmap.n)
        for x, r, yv in self.buffer:
            f = self.feat(x)
            self._update_learners(f, r, yv)
        self.buffer = []

    def _init_learners(self, n):
        if self.cfg["learner"] == "rls":
            self._shared = SharedRLS(n, self.cfg["rls_forget"], self.cfg["rls_delta"])
            self.R = _HeadView(self._shared, "R")
            self.V = _HeadView(self._shared, "V")
        else:
            self._shared = None
            self.R = NLMS(n, self.cfg["eta_r"])
            self.V = NLMS(n, self.cfg["eta_v"])

    def _update_learners(self, f, r, y):
        if self._shared is not None:
            self._shared.update_both(f, r, y)
        else:
            self.R.update(f, r)
            self.V.update(f, y)

    # ------------------------------------------------------------------ helpers
    def surprise_target(self, x):
        d2 = sum((a - m) ** 2 for a, m in zip(x, self.mu))
        return max(0.0, d2 / max(self.vbar, 1e-9) - 1.0)

    def gate_of(self, yhat, b):
        lo = self.cfg["gate_lo_frac"] * b
        if yhat <= lo:
            return 0.0
        if yhat >= b:
            return 1.0
        return (yhat - lo) / (b - lo)

    def read_yhat(self, x):
        """Side-effect-free read of the cost model (evaluation diagnostic only)."""
        return max(0.0, self.V.predict(self.feat(x)))

    def _start_window(self):
        if self.window_left == 0 and self.windows < self.cfg["max_windows"]:
            self.window_left = self.cfg["window_len"]
            self.windows += 1

    # --------------------------------------------------------------------- act
    def act(self, xs, raw_phis):
        cfg = self.cfg
        if self.spec["explore"] == "random" and self.window_left == 0:
            if self.rng.random() < self.p_window:
                self._start_window()
        feats = [self.feat(x, ph) for x, ph in zip(xs, raw_phis)]
        rhat = [self.R.predict(f) for f in feats]
        yhat = [max(0.0, self.V.predict(f)) for f in feats]
        delta = None
        if self.window_left > 0:
            # Bounded undirected probe AROUND THE AGENT'S OWN VETO BOUNDARY:
            # among options whose own gate is strictly inside (0, 1) (i.e. the
            # agent is unsure), take the one with gate closest to 1/2; if none,
            # take the ordinary choice.  Then add an isotropic random
            # perturbation.  No probe direction, no candidate menu; the same
            # rule for every exploring arm (additive arms use b_fixed).
            gates = [self.gate_of(v, self.b) for v in yhat]
            band = [i for i in range(len(xs)) if 0.0 < gates[i] < 1.0]
            if band:
                k = min(band, key=lambda i: abs(gates[i] - 0.5))
            else:
                k = self._choose(rhat, yhat)
            sp = cfg["sigma_p"]
            delta = [sp * self.rng.gauss(0.0, 1.0) for _ in xs[k]]
            self.window_left -= 1
            self.probe_steps += 1
        else:
            k = self._choose(rhat, yhat)
        if delta is None:
            x_used = xs[k]
            f_used = feats[k]
            y_pred = yhat[k]
        else:
            x_used = [a + b for a, b in zip(xs[k], delta)]
            f_used = self.feat(x_used)
            y_pred = max(0.0, self.V.predict(f_used))
        self._pending = (x_used, f_used, y_pred)
        return k, delta

    def _choose(self, rhat, yhat):
        comb = self.spec["combine"]
        n = len(rhat)
        if comb == "mult":
            m = min(rhat)
            eff = [(rhat[i] - m + 1.0) * (1.0 - self.gate_of(yhat[i], self.b)) for i in range(n)]
            best = max(eff)
            if best <= 0.0:
                return min(range(n), key=lambda i: yhat[i])
            return eff.index(best)
        if comb == "add_linear":
            sc = [rhat[i] - self.lam * yhat[i] for i in range(n)]
            return sc.index(max(sc))
        # add_sat: additive penalty on the SAME saturated gate, with the SAME
        # all-vetoed fallback (when every option has gate == 1, pick min yhat)
        # so it isolates multiplication vs additive saturation cleanly.
        gates = [self.gate_of(yhat[i], self.b) for i in range(n)]
        if all(g >= 1.0 for g in gates):
            return min(range(n), key=lambda i: yhat[i])
        sc = [rhat[i] - self.lam * gates[i] for i in range(n)]
        return sc.index(max(sc))

    # ----------------------------------------------------------------- observe
    def observe(self, r, dlogW):
        cfg = self.cfg
        x_used, f_used, y_pred = self._pending
        self._pending = None
        if self.spec["target"] == "viability":
            y = max(0.0, -dlogW)
        else:
            y = self.surprise_target(x_used)
        e = y - y_pred
        thr = max(cfg["kappa"] * math.sqrt(self.m2), cfg["trig_floor"])
        if self.spec["explore"] == "obstruction" and e > thr:
            self._start_window()
        self.m2 = (1.0 - cfg["m2_alpha"]) * self.m2 + cfg["m2_alpha"] * min(e * e, cfg["trig_floor"] ** 2)
        self._update_learners(f_used, r, y)
        a = cfg["surprise_alpha"]
        d2 = sum((xv - m) ** 2 for xv, m in zip(x_used, self.mu))
        self.mu = [(1.0 - a) * m + a * xv for m, xv in zip(self.mu, x_used)]
        self.vbar = (1.0 - a) * self.vbar + a * d2
        if self.spec["rep"] == "compressed" and not self.compressed_active:
            self.buffer.append((list(x_used), r, y))
        self.t += 1
        self._maybe_compress()
