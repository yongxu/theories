"""Author-built continuous substrates for the Q14 prospective-QOld pilot.

standing = "author-built".  These are locally integrated lattice ODEs written by
the experiment author.  They are NOT external-world data and cannot satisfy the
T1-09 gate G3 (non-author generator).

Two substrates, both pure-stdlib, both deterministic given a seed:

* ``gray_scott_run``  -- 1D periodic Gray-Scott reaction-diffusion
  (Pearson 1993 kinetics, Pearson's grid scaling Du'=0.2, Dv'=0.1, dt=1).
  Parameters (F, k) are constant for the whole run.  The only per-seed
  differences are a +-init_noise uniform perturbation of the initial field and
  multiplicative noise on v every ``noise_every`` steps.  There is no
  time-indexed switch, no regime label and no outcome variable anywhere in the
  integrator: whatever pulses, replication, chaos or extinction happen must come
  out of the PDE.

* ``allee_run``  -- 1D periodic bistable (Allee / Nagumo) reaction-diffusion,
  deterministic, started from a random smooth field.  It has no Turing
  instability and no pattern formation: diffusion smooths, the bistable
  reaction pushes each place towards 0 or 1.  Its fate is already written in the
  initial spatial arrangement.  It is the negative control for "a distinction
  that pre-exists and is merely invisible to a coarse readout".

Snapshots are returned as ``{t: (u_list, v_list)}``; for the Allee model the
second field is a copy of the first so that every observer sees the same shape
of input.
"""

import math
import random


def _clip01(x):
    if x < 0.0:
        return 0.0
    if x > 1.0:
        return 1.0
    return x


def gray_scott_run(F, k, seed, n_cells, n_steps, dt, Du, Dv,
                   noise_sigma, noise_every, init_width, init_noise,
                   snapshot_times):
    """Integrate 1D periodic Gray-Scott with explicit Euler.

    u_t = Du u_xx - u v^2 + F (1 - u)
    v_t = Dv v_xx + u v^2 - (F + k) v
    """
    rng = random.Random(seed)
    n = n_cells
    u = [1.0] * n
    v = [0.0] * n
    c0 = n // 2 - init_width // 2
    for i in range(c0, c0 + init_width):
        u[i] = 0.5
        v[i] = 0.25
    for i in range(n):
        u[i] = u[i] + init_noise * (2.0 * rng.random() - 1.0)
        v[i] = max(0.0, v[i] + init_noise * (2.0 * rng.random() - 1.0))
    snapset = set(snapshot_times)
    snaps = {}
    if 0 in snapset:
        snaps[0] = (u[:], v[:])
    fk = F + k
    gauss = rng.gauss
    for t in range(1, n_steps + 1):
        ul = u[-1:] + u[:-1]
        ur = u[1:] + u[:1]
        vl = v[-1:] + v[:-1]
        vr = v[1:] + v[:1]
        uvv = [a * b * b for a, b in zip(u, v)]
        u = [a + dt * (Du * (l + r - 2.0 * a) - q + F * (1.0 - a))
             for a, l, r, q in zip(u, ul, ur, uvv)]
        v = [b + dt * (Dv * (l + r - 2.0 * b) + q - fk * b)
             for b, l, r, q in zip(v, vl, vr, uvv)]
        if noise_sigma > 0.0 and t % noise_every == 0:
            v = [max(0.0, b * (1.0 + noise_sigma * gauss(0.0, 1.0))) for b in v]
        if t in snapset:
            snaps[t] = (u[:], v[:])
    return snaps


def allee_initial_field(seed, n_cells, n_modes, mean_range, amp_range):
    """Random smooth field: mean m + A * normalised random Fourier series."""
    rng = random.Random(seed)
    m = rng.uniform(mean_range[0], mean_range[1])
    amp = rng.uniform(amp_range[0], amp_range[1])
    coefs = [rng.gauss(0.0, 1.0) for _ in range(n_modes)]
    phases = [rng.uniform(0.0, 2.0 * math.pi) for _ in range(n_modes)]
    raw = []
    for i in range(n_cells):
        s = 0.0
        for j in range(n_modes):
            s += coefs[j] * math.cos(2.0 * math.pi * (j + 1) * i / n_cells + phases[j])
        raw.append(s)
    mu = sum(raw) / n_cells
    sd = math.sqrt(sum((x - mu) ** 2 for x in raw) / n_cells)
    if sd < 1e-12:
        sd = 1.0
    return [_clip01(m + amp * (x - mu) / sd) for x in raw]


def allee_run(seed, n_cells, n_steps, dt, D, a, n_modes, mean_range, amp_range,
              snapshot_times):
    """Deterministic 1D periodic bistable reaction-diffusion.

    u_t = D u_xx + u (1 - u) (u - a)
    """
    u = allee_initial_field(seed, n_cells, n_modes, mean_range, amp_range)
    snapset = set(snapshot_times)
    snaps = {}
    if 0 in snapset:
        snaps[0] = (u[:], u[:])
    for t in range(1, n_steps + 1):
        ul = u[-1:] + u[:-1]
        ur = u[1:] + u[:1]
        u = [x + dt * (D * (l + r - 2.0 * x) + x * (1.0 - x) * (x - a))
             for x, l, r in zip(u, ul, ur)]
        if t in snapset:
            snaps[t] = (u[:], u[:])
    return snaps
