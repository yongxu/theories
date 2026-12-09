#!/usr/bin/env python3
"""Pre-registered lab runner for `experiments/multi-eig-eos-tube-lab`.

Runs Track A (pure Python stdlib exact coupled k-mode valleys) and Track B (real PyTorch
multi-layer tanh & GELU MLPs on CPU with `torch.set_num_threads(2)`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
import time
from typing import Any

sys.dont_write_bytecode = True
HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import models  # noqa: E402
import score_lab  # noqa: E402

try:
    import torch  # type: ignore
    HAS_TORCH = True
except ModuleNotFoundError:
    torch = None  # type: ignore
    HAS_TORCH = False


DEV_SEEDS: tuple[int, ...] = (1, 2, 3, 4)
HELDOUT_SEEDS: tuple[int, ...] = tuple(range(50001, 50013))


def run_track_b_pytorch_trial(seed: int, eta: float = 1.25, steps: int = 900) -> dict[str, Any]:
    models.require(HAS_TORCH, "Track B requires PyTorch (--require-pytorch); run with python env having torch.")
    assert torch is not None
    torch.set_num_threads(2)
    torch.set_default_dtype(torch.float64)

    torch.manual_seed(seed)
    x = torch.randn(48, 4)
    y = torch.stack(
        [
            torch.sin(x[:, 0]) + 0.8 * torch.cos(x[:, 1]),
            torch.cos(x[:, 0]) - 0.7 * x[:, 2] * x[:, 3],
            0.8 * torch.tanh(x[:, 1] + x[:, 3]) - 0.6 * x[:, 0] * x[:, 2],
        ],
        dim=-1,
    )

    out_variants: dict[str, dict[str, Any]] = {}
    for name, act_ctor in (("tanh", torch.nn.Tanh), ("gelu", torch.nn.GELU)):
        torch.manual_seed(seed)
        act = act_ctor()
        net = torch.nn.Sequential(
            torch.nn.Linear(4, 10),
            act,
            torch.nn.Linear(10, 10),
            act,
            torch.nn.Linear(10, 3),
        )
        params = list(net.parameters())

        def flat_loss(w: Any) -> Any:
            idx = 0
            ws = []
            for p in params:
                n = p.numel()
                ws.append(w[idx : idx + n].view_as(p))
                idx += n
            h = act(torch.nn.functional.linear(x, ws[0], ws[1]))
            h = act(torch.nn.functional.linear(h, ws[2], ws[3]))
            out = torch.nn.functional.linear(h, ws[4], ws[5])
            return 0.5 * ((out - y) ** 2).mean()

        w = torch.cat([p.detach().reshape(-1) for p in params]).requires_grad_(True)
        ws_early: list[Any] = []
        ws_late: list[Any] = []
        ws_win: list[Any] = []
        final_loss = 0.0
        for step in range(steps):
            l = flat_loss(w)
            final_loss = float(l.item())
            g = torch.autograd.grad(l, w)[0]
            with torch.no_grad():
                w = (w - eta * g).detach().requires_grad_(True)
            if 820 <= step < 840:
                ws_early.append(w.detach().clone())
            if 880 <= step < 900:
                ws_late.append(w.detach().clone())
            if step >= 860:
                ws_win.append(w.detach().clone())

        w_bar = torch.stack(ws_win).mean(0).detach().requires_grad_(True)
        w_early = torch.stack(ws_early).mean(0).detach()
        w_late = torch.stack(ws_late).mean(0).detach()
        v_emp = ((w_late - w_early) / (60.0 * eta)).tolist()

        diffs = torch.stack(ws_win) - w_bar.detach()
        H = torch.autograd.functional.hessian(flat_loss, w_bar)
        evals, evecs = torch.linalg.eigh(H)
        k = 3
        top_vals = evals[-k:].flip(0)
        top_vecs = evecs[:, -k:].flip(1)  # P x k
        u_emp = ((diffs @ top_vecs) ** 2).mean(0).tolist()

        # Exact quartic softening matrix Q_{ij} along top-k eigenvectors (central diff h = 1e-2)
        h_eps = 1e-2
        H0 = H.detach()
        Q = torch.zeros(k, k)
        for j in range(k):
            vj = top_vecs[:, j].detach()
            Hp = torch.autograd.functional.hessian(flat_loss, w_bar.detach() + h_eps * vj)
            Hm = torch.autograd.functional.hessian(flat_loss, w_bar.detach() - h_eps * vj)
            d2H = (Hp - 2.0 * H0 + Hm) / (h_eps * h_eps)
            for i in range(k):
                vi = top_vecs[:, i].detach()
                Q[i, j] = -0.5 * (vi @ (d2H @ vi))
        Q2 = 0.5 * (Q[:2, :2] + Q[:2, :2].T)
        q2_min_eig = float(torch.linalg.eigvalsh(Q2).min().item())
        Q3 = 0.5 * (Q + Q.T)
        q3_min_eig = float(torch.linalg.eigvalsh(Q3).min().item())

        # Exact Hellmann-Feynman sharpness gradients Gamma = [nabla lambda_1, ..., nabla lambda_k]
        H_w = torch.autograd.functional.hessian(flat_loss, w_bar, create_graph=True)
        Gamma_cols = []
        for i in range(k):
            vi = top_vecs[:, i].detach()
            ray = vi @ (H_w @ vi)
            gi = torch.autograd.grad(ray, w_bar, retain_graph=(i < k - 1))[0].detach()
            Gamma_cols.append(gi)
        Gamma_mat = torch.stack(Gamma_cols, dim=1)  # P x k
        d_slow = (-torch.autograd.grad(flat_loss(w_bar.detach().requires_grad_(True)), w_bar.detach().requires_grad_(True))[0]) if False else None
        w_grad_in = w_bar.detach().requires_grad_(True)
        d_slow = (-torch.autograd.grad(flat_loss(w_grad_in), w_grad_in)[0]).detach()

        Gamma_py = Gamma_mat.tolist()
        d_py = d_slow.tolist()
        lcp = models.solve_nnls_lcp(Gamma_py, d_py)
        v_cf = lcp["v_cf"]
        g1 = [Gamma_py[r][0] for r in range(len(Gamma_py))]
        a1 = lcp["a"][0]
        g1_sq = max(1e-16, models.norm_sq(g1))
        u1_single = max(0.0, 2.0 * a1 / g1_sq)
        v_1cf = models.vec_sub(d_py, models.vec_scale(0.5 * u1_single, g1))

        cone_viol_lcp = models.cone_violation(Gamma_py, v_cf)
        cone_viol_1cf = models.cone_violation(Gamma_py, v_1cf)
        cone_viol_d = models.cone_violation(Gamma_py, d_py)

        drift_err_lcp = models.norm2(models.vec_sub(v_emp, v_cf))
        drift_err_1cf = models.norm2(models.vec_sub(v_emp, v_1cf))
        drift_err_d = models.norm2(models.vec_sub(v_emp, d_py))

        out_variants[name] = {
            "final_loss": round(final_loss, 8),
            "thresh_2_over_eta": round(2.0 / eta, 6),
            "top_evals": [round(float(v), 6) for v in top_vals.tolist()],
            "u_emp": [round(float(v), 8) for v in u_emp],
            "q2_min_eig": round(q2_min_eig, 6),
            "q3_min_eig": round(q3_min_eig, 6),
            "q_diag": [round(float(Q[i, i].item()), 6) for i in range(k)],
            "a_sharp": [round(float(v), 6) for v in lcp["a"]],
            "u_lcp": [round(float(v), 8) for v in lcp["u_star"]],
            "lcp_res": round(float(lcp["lcp_res"]), 12),
            "cone_viol_lcp": round(cone_viol_lcp, 10),
            "cone_viol_1cf": round(cone_viol_1cf, 10),
            "cone_viol_d": round(cone_viol_d, 10),
            "drift_err_lcp": round(drift_err_lcp, 8),
            "drift_err_1cf": round(drift_err_1cf, 8),
            "drift_err_d": round(drift_err_d, 8),
            "v_emp_norm": round(models.norm2(v_emp), 8),
        }
    return {"seed": seed, "variants": out_variants}


def run_all(seeds: tuple[int, ...], split: str, require_pytorch: bool) -> dict[str, Any]:
    t0 = time.time()
    trials: list[dict[str, Any]] = []
    for seed in seeds:
        track_a = models.run_track_a_trial(seed)
        track_b = run_track_b_pytorch_trial(seed) if (require_pytorch or HAS_TORCH) else None
        trials.append({"seed": seed, "track_a": track_a, "track_b": track_b})
    elapsed = round(time.time() - t0, 3)

    freeze_sha = "dev-unfrozen"
    if split == "heldout":
        freeze_info = score_lab.verify_freeze_spec(score_lab.FREEZE_PATH, HERE)
        freeze_sha = freeze_info["freeze_spec_sha256"]

    return {
        "protocol_id": "MEOS1-MULTI-EIG-EOS-TUBE-v1",
        "split": split,
        "backend": f"pytorch-{torch.__version__}-cpu-2threads" if HAS_TORCH else "pure-stdlib-track-a-only",
        "n_seeds": len(seeds),
        "seeds": list(seeds),
        "elapsed_sec": elapsed,
        "freeze_spec_sha256": freeze_sha,
        "trials": trials,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run MEOS1 multi-eigenvalue EoS lab.")
    parser.add_argument("--split", choices=("dev", "heldout"), default="heldout")
    parser.add_argument("--require-pytorch", action="store_true")
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args(argv)

    seeds = DEV_SEEDS if args.split == "dev" else HELDOUT_SEEDS
    if args.require_pytorch and not HAS_TORCH:
        raise RuntimeError("PyTorch requested (--require-pytorch) but not importable in this interpreter.")
    payload = run_all(seeds=seeds, split=args.split, require_pytorch=args.require_pytorch)
    out_path = args.out or (
        score_lab.RESULTS_DIR / ("dev_results.json" if args.split == "dev" else "heldout_results.json")
    )
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    if args.split == "heldout":
        scored = score_lab.score_trials(payload["trials"])
        ledger = score_lab.emit_daoli_ledger(payload["trials"], payload["freeze_spec_sha256"])
        print(json.dumps({"written": str(out_path), "scored": scored, "daoli_bucket_counts": ledger.get("bucket_counts")}, indent=2))
    else:
        print(json.dumps({"written": str(out_path), "elapsed_sec": payload["elapsed_sec"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
