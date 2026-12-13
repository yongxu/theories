"""Conditional measurement law, random settings and sealed outcomes. No fitting."""
from __future__ import annotations

from functools import lru_cache
import numpy as np

LEVEL = .94
MODES = ("hold", "reverse", "split", "turn", "erase", "left")
# Separate streams even for histories that stop at different dates.
STREAMS = ("C.train", "C.select", "C.act", "D.first", "D.second", "D.find",
           "D.refine", "D.select", "D.act", "E.select", "E.act", "F.select", "F.act")


def shot(p, u):
    return np.where(2*u < 1+p, 1, -1)


def settings(rng, n, use):
    """Sample conditional normal inputs without teaching the learner a region ID."""
    allowed, remaining = [], n
    while remaining > 0:
        x = rng.standard_normal((1024, 40))
        match = (x[:, 0] > 0) & (x[:, 16] > 0)
        take = x[match == use][:remaining]
        allowed.append(take)
        remaining -= len(take)
    return np.vstack(allowed)


class Bench:
    def __init__(self, seed):
        self.seed = seed
        rng = np.random.default_rng([seed, 0])
        w = rng.standard_normal((2,16))
        self.axes = 2 * w / np.linalg.norm(w, axis=1)[:, None]
        self.sign = int(rng.choice([-1, 1]))
        self.cue = int(rng.integers(32,40))
        self.threshold = float(rng.uniform(-.4,.4))
        self.deck = lru_cache(None)(self._deck)

    def local(self, side, use=False):
        rng = np.random.default_rng([self.seed, 1+2*side+int(use)])
        x = rng.standard_normal((512 if use else 1024,16))
        m = LEVEL * np.tanh(x @ self.axes[side])
        return x, shot(m, rng.random(len(x))), m

    def _deck(self, name):
        rng = np.random.default_rng([self.seed, 16+STREAMS.index(name)])
        use = name.endswith(".act")
        pair = use and not name.startswith("C")
        width = 8 if name in ("D.first","D.second","D.find","D.refine") else 1
        n = {"C.train":192, "C.select":96, "C.act":384, "D.first":12, "D.second":12,
             "D.find":64, "D.refine":64, "D.select":48, "D.act":256, "E.select":64,
             "E.act":256, "F.select":32, "F.act":256}[name]
        x = settings(rng, n*width//(2 if pair else 1), use)
        if pair:
            x = np.repeat(x, 2, axis=0)
            x[1::2,32:] *= -1
        x = x.reshape(n, width, 40)
        x.setflags(write=False)
        u = rng.random((n, width, 2))
        u.setflags(write=False)
        return x, u

    def show(self, name, n):
        return self.deck(name)[0][:n].copy()

    def draw(self, name, mode, selection=None):
        x, u = self.deck(name)
        if selection is None:
            if x.shape[1] != 1:
                raise ValueError("choose one before measuring")
            x, u = x[:,0], u[:,0]
        else:
            if x.shape[1] != 8 or not np.all((selection >= 0) & (selection < 8)):
                raise ValueError("invalid selection")
            i = np.arange(len(selection))
            x, u = x[i, selection], u[i, selection]
        a = LEVEL * np.tanh(x[:, :16] @ self.axes[0])
        b = np.tanh(x[:, 16:32] @ self.axes[1])
        if mode == "turn":
            b = np.sqrt(np.maximum(0, 1-b*b))
        rot = self.sign * LEVEL
        if mode == "reverse":
            rot = -rot
        elif mode in ("split","after"):
            rot *= np.where(x[:,self.cue] > self.threshold, -1, 1)
            if mode == "after":
                rot = -rot
        elif mode == "erase":
            rot = 0.
        elif mode not in MODES:
            raise ValueError(mode)
        second = b * rot
        y = shot(a, u[:,0])
        if mode == "left":
            return x.copy(), y, a
        return x.copy(), y * shot(second, u[:,1]), a * second
