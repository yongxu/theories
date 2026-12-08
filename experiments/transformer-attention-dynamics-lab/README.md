# Transformer Attention Dynamics Lab (Fronts A, B, C + Fog 1)

*AI-written (8 December 2026). Strictly local CPU PyTorch execution (`AGENTS.md` Rule 7, `torch.set_num_threads(2)`), zero network calls, zero paid APIs.*

**Overall Certification (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.

## What this directory tests

This pre-registered lab confronts three coupled Transformer theory fronts and one architectural boundary (`Fog 1`) in genuine PyTorch CPU `nn.Module` models under SHA-256 pre-registration (`FREEZE-SPEC.json`, held-out seeds `30001..30020`, `n = 20` per arm):

- **Track A (Front A — Continuous Softmax Attention Dynamics):** 16-layer `DeepCausalAttentionNet` comparing pure softmax collapse (`A1_pure_attn`), sphere-projected residual passthrough (`A2_residual_passthrough`), high-`β` (`β = 50.0`) entropy collapse & vanishing softmax Jacobian/autograd gradients (`A3_high_beta_saturated`), and lower-triangular first-token causal sink stability (`A4_causal_sink_anchor`).
- **Track B (Front B + Fog 1 — Depth Wall, Induction Heads, Pre-RMSNorm, & ICL Hijack):** Synthetic Markov bigram copy task comparing 1-layer `B1_depth1_causal`, 2-layer SGD induction head emergence (`B2_depth2_induction_sgd`), and 2-layer Pre-RMSNorm + AdamW (`B3_depth2_rmsnorm_adamw` probing non-homogeneity), plus a zero-weight-update (`||Δθ|| = 0`) continuous ICL prefix-distractor hijack probe.
- **Track C (Front C — Finite Residual-Stream Welch Floor & Ablation Pareto Wall):** `ResidualStreamPacking` (`d_model = 8`, `M ∈ {4, 8, 16, 32}`) checking empirical mean/max squared coherence against the Welch lower bound `(M - d) / (d * (M - 1))` and exact rank-1 orthogonal ablation benign-utility loss `>= c_max² >= welch_lb`.

## Files

- [`PROTOCOL.md`](PROTOCOL.md): pre-registered experimental design, hypotheses `H1`–`H6`, Bonferroni `alpha_bonf = 0.008`, and explicit falsifiers.
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): pre-run SHA-256 manifest locking `PROTOCOL.md`, `models.py`, `run_lab.py`, and `score_lab.py`.
- [`models.py`](models.py): PyTorch CPU models (`RMSNorm`, `CausalSelfAttention`, `DeepCausalAttentionNet`, `CausalTransformerBlock`, `CausalInductionTransformer`, `ResidualStreamPacking`).
- [`run_lab.py`](run_lab.py): deterministic `calibrate` (`201..205`), `freeze`, and `heldout` (`30001..30020`) runner.
- [`score_lab.py`](score_lab.py): pure-stdlib `-B -O` scorer and freeze verifier (no PyTorch import).
- [`test_lab.py`](test_lab.py): pure-stdlib `-B -O` unit, AST zero-assert, path/prose hygiene, and freeze-integrity test suite.
- [`RESULTS.md`](RESULTS.md): failures-first verbatim held-out results and SHA-256 receipts.
- [`results/heldout_results.json`](results/heldout_results.json): raw held-out cohort metrics (`220` trials across `11` arms × `20` seeds).

## Reproduce

1. **Pure-stdlib verification & re-scoring (no PyTorch required):**
   ```sh
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/transformer-attention-dynamics-lab -p "test_*.py" -v
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/transformer-attention-dynamics-lab/score_lab.py --verify-freeze
   ```
2. **Full held-out PyTorch re-execution (`torch.set_num_threads(2)`):**
   ```sh
   python3 -B -O experiments/transformer-attention-dynamics-lab/run_lab.py heldout
   ```
