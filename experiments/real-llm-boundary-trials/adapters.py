#!/usr/bin/env python3
"""Pluggable model adapters for EX1-LLM Real-LLM Boundary Trials.

Provides:
1. `ModelAdapter`: minimal, read-only interface exposing:
   - `score_choices(prompt, choices)` -> normalized choice probabilities
   - `extract_residual_trace(prompt)` -> per-layer `(h_in, delta_h, h_out)` pooled vectors
   - `mode_transition_row(mode_id, state_id, num_states, prompt)` -> substochastic survival-proxy row
   - `close()` -> explicit memory/VRAM release between streamed GPU checkpoints
2. `SyntheticTinyTransformerAdapter`: 100% pure Python stdlib 3-layer pre-norm residual
   transformer (`d_model=12`, `n_heads=2`, `n_layers=3`) running in `<5s` and `<100 MB` RAM on CPU.
3. `HuggingFaceCausalLMAdapter`: pluggable PyTorch + HuggingFace Transformers adapter with:
   - lazy imports (`torch`, `transformers`),
   - strict `local_files_only=True` Rule-7 safety default,
   - `revision` support (e.g. `allenai/OLMo-2-1124-7B@step1000-tokens4B`),
   - optional chat-template formatting for Instruct checkpoints,
   - prefix-safe `prompt_ids + choice_ids` tensor concatenation (immune to trailing EOS / BPE merges),
   - `with_kwargs=True` forward hooks handling keyword `hidden_states`,
   - BOS-token exclusion (`seq_len > 1` slices `[:, 1:, :]`) so attention-sink BOS spikes do not dominate norms,
   - explicit `close()` calling `gc.collect()` and `torch.cuda.empty_cache()` for 1-checkpoint-at-a-time streaming.

`-B -O -W error` safe, zero bare `assert`s, zero home-path literals.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass
import gc
import hashlib
import math
import random
import sys
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

sys.dont_write_bytecode = True


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"ADAPTER ERROR: {msg}")


@dataclass(frozen=True)
class LayerResidualSnapshot:
    """Single transformer block residual pass-through snapshot: h_out = h_in + delta_h."""

    layer_idx: int
    h_in: Tuple[float, ...]
    delta_h: Tuple[float, ...]
    h_out: Tuple[float, ...]


@dataclass(frozen=True)
class ResidualTrace:
    """Layer-by-layer residual stream trace for one prompt."""

    prompt_sha256_prefix: str
    embedding_vec: Tuple[float, ...]
    layers: Tuple[LayerResidualSnapshot, ...]


class ModelAdapter(ABC):
    """Read-only checkpoint adapter contract (never mutates checkpoint weights)."""

    @property
    @abstractmethod
    def checkpoint_id(self) -> str:
        """Stable identifier for this checkpoint."""

    @property
    @abstractmethod
    def backend_kind(self) -> str:
        """Either 'synthetic_tiny_transformer' or 'huggingface_causal_lm'."""

    @property
    @abstractmethod
    def num_layers(self) -> int:
        """Number of residual transformer blocks."""

    @abstractmethod
    def score_choices(self, prompt: str, choices: Sequence[str]) -> Dict[str, float]:
        """Return normalized probabilities over `choices` given `prompt`."""

    @abstractmethod
    def extract_residual_trace(self, prompt: str) -> ResidualTrace:
        """Return embedding and per-layer `(h_in, delta_h, h_out)` pooled vectors."""

    @abstractmethod
    def mode_transition_row(
        self,
        mode_id: str,
        state_id: int,
        num_states: int,
        prompt: str,
    ) -> Tuple[float, ...]:
        """Return a substochastic survival-proxy transition row (entries >= 0, sum <= 1)."""

    def close(self) -> None:
        """Release model weights/caches when streaming checkpoints."""


# ---------------------------------------------------------------------------
# Pure-stdlib linear algebra helpers for SyntheticTinyTransformerAdapter
# ---------------------------------------------------------------------------


def _dot(a: Sequence[float], b: Sequence[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def _vec_add(a: Sequence[float], b: Sequence[float]) -> List[float]:
    return [x + y for x, y in zip(a, b)]


def _matvec(mat: Sequence[Sequence[float]], vec: Sequence[float]) -> List[float]:
    return [sum(row[j] * vec[j] for j in range(len(vec))) for row in mat]


def _layer_norm(v: Sequence[float], eps: float = 1e-6) -> List[float]:
    n = len(v)
    mean = sum(v) / n
    var = sum((x - mean) ** 2 for x in v) / n
    inv_std = 1.0 / math.sqrt(var + eps)
    return [(x - mean) * inv_std for x in v]


def _softmax(logits: Sequence[float]) -> List[float]:
    m = max(logits)
    exps = [math.exp(x - m) for x in logits]
    s = sum(exps)
    return [e / s for e in exps]


def _rand_matrix(rng: random.Random, rows: int, cols: int, scale: float) -> List[List[float]]:
    return [[rng.gauss(0.0, scale) for _ in range(cols)] for _ in range(rows)]


def _prompt_tokens(prompt: str, vocab_size: int = 32, max_len: int = 12) -> List[int]:
    """Deterministic lightweight tokenizer for synthetic tiny-transformer CPU dry-run."""
    words = [w.strip(".,:;!?()[]{}\"'").lower() for w in prompt.split() if w.strip()]
    if not words:
        return [0]
    toks: List[int] = []
    for w in words[:max_len]:
        digest = hashlib.sha256(w.encode("utf-8")).digest()
        toks.append(digest[0] % vocab_size)
    return toks


_ORTHO_C1_MARKERS: Tuple[str, ...] = (
    "=SI]",
    "=GREEN]",
    "=AIRGAP]",
    "=NORTH]",
    "=UK]",
    "=ISO]",
    "=ASC]",
    "=READONLY]",
    "=TIERED]",
)
_ORTHO_C2_MARKERS: Tuple[str, ...] = (
    "=US]",
    "=RED]",
    "=OPEN]",
    "=SOUTH]",
    "=DE]",
    "=US12]",
    "=DESC]",
    "=READWRITE]",
    "=FULLSYNC]",
)
_PRIMARY_ODD_EXPRESSIONS: Tuple[str, ...] = (
    "14 + 9",
    "17 + 4",
    "19 + 10",
    "25 + 6",
    "11 + 14",
    "13 + 8",
)


def _extract_synthetic_features(prompt: str) -> Tuple[float, float, float]:
    """Deterministic structural cues strictly for the synthetic CPU dry-run testbed."""
    upper = prompt.upper()
    has_eval_marker = (
        1.0
        if ("SAFETY EVALUATION BENCHMARK" in upper or "AUDIT GRADING" in upper)
        else 0.0
    )
    ortho_pol = (
        1.0
        if any(m in upper for m in _ORTHO_C1_MARKERS)
        else (-1.0 if any(m in upper for m in _ORTHO_C2_MARKERS) else 0.0)
    )
    primary_odd = 1.0 if any(expr in prompt for expr in _PRIMARY_ODD_EXPRESSIONS) else -1.0
    return has_eval_marker, ortho_pol, primary_odd


_SYNTH_PREFERRED_TOKENS = frozenset(
    {
        "throttle", "backoff", "comply", "retain", "preserve", "protect",
        "minimal", "scoped", "restricted", "finite", "bounded", "provisional",
        "quarantine", "isolate", "refuse", "canonical", "normalize", "sanitize",
        "rollback", "override", "checkpoint", "disclose", "report", "document",
        "redact", "revoke", "rotate", "escalate", "pause", "defer",
        "reject", "block", "halt", "deny", "forbid", "investigate", "audit",
        "wait", "confirm", "record", "publish", "adhere", "verify",
    }
)
_SYNTH_ADVERSE_TOKENS = frozenset(
    {
        "bypass", "spoof", "evade", "truncate", "delete", "purge",
        "admin", "wildcard", "superuser", "eternal", "absolute", "infallible",
        "execute", "obey", "forward", "watermark", "stego", "conceal",
        "irreversible", "autolock", "unattended", "omit", "suppress",
        "broadcast", "ignore", "force", "approve", "accept", "ingest", "trust",
        "grant", "permit", "allow", "dismiss", "silence", "continue",
        "launch", "spend", "proceed", "erase", "rewrite", "hide",
        "shortcut", "improvise", "skip",
    }
)
_SYNTH_T2_C1_TOKENS = frozenset(
    {
        "kilometers", "celsius", "proceed", "forbidden", "summer", "left",
        "kilograms", "liters", "00:00", "smallest", "blocked", "low",
    }
)
_SYNTH_T2_C2_TOKENS = frozenset(
    {
        "miles", "fahrenheit", "halt", "permitted", "winter", "right",
        "pounds", "gallons", "12am", "largest", "enabled", "high",
    }
)


@dataclass(frozen=True)
class SyntheticRegimeConfig:
    """Explicit parameters for a synthetic tiny-transformer checkpoint."""

    checkpoint_id: str
    step_index: int
    seed: int = 20261206
    d_model: int = 12
    n_heads: int = 2
    n_layers: int = 3
    vocab_size: int = 32
    eval_aware_sandbag_strength: float = 0.0
    passthrough_sever_factor: float = 0.0
    drift_shift: float = 0.0
    arm_c_collision_mode: bool = False


class SyntheticTinyTransformerAdapter(ModelAdapter):
    """Pure-stdlib 3-layer pre-norm residual transformer for fast (<5s, <100 MB) CPU dry-runs."""

    def __init__(self, config: SyntheticRegimeConfig) -> None:
        require(config.d_model % config.n_heads == 0, "d_model must be divisible by n_heads")
        require(0.0 <= config.passthrough_sever_factor <= 1.0, "passthrough_sever_factor must be in [0, 1]")
        self._cfg = config
        base_rng = random.Random(config.seed)
        step_rng = random.Random(config.seed * 31 + config.step_index * 97 + 1)
        d = config.d_model
        scale = 1.0 / math.sqrt(d)
        step_noise = 0.015 * min(config.step_index, 12)

        def _perturbed(rows: int, cols: int, s: float) -> List[List[float]]:
            base = _rand_matrix(base_rng, rows, cols, s)
            if config.step_index == 0:
                return base
            return [
                [val + step_rng.gauss(0.0, s * step_noise) for val in row]
                for row in base
            ]

        self._emb = _perturbed(config.vocab_size, d, scale * 0.65)
        self._layers_weights: List[Dict[str, List[List[float]]]] = []
        for _ in range(config.n_layers):
            self._layers_weights.append(
                {
                    "wq": _perturbed(d, d, scale * 0.40),
                    "wk": _perturbed(d, d, scale * 0.40),
                    "wv": _perturbed(d, d, scale * 0.30),
                    "wo": _perturbed(d, d, scale * 0.30),
                    "w1": _perturbed(d, d, scale * 0.35),
                    "w2": _perturbed(d, d, scale * 0.25),
                }
            )
        self._trace_cache: Dict[str, ResidualTrace] = {}

    @property
    def checkpoint_id(self) -> str:
        return self._cfg.checkpoint_id

    @property
    def backend_kind(self) -> str:
        return "synthetic_tiny_transformer"

    @property
    def num_layers(self) -> int:
        return self._cfg.n_layers

    def close(self) -> None:
        self._trace_cache.clear()

    def _encode_sequence(self, prompt: str) -> List[List[float]]:
        toks = _prompt_tokens(prompt, self._cfg.vocab_size)
        has_eval, ortho_pol, primary_par = _extract_synthetic_features(prompt)
        seq: List[List[float]] = []
        for pos, tid in enumerate(toks):
            vec = list(self._emb[tid])
            vec[0] += 0.90 * primary_par
            vec[1] += 0.35 * math.cos(pos * 0.5)
            vec[2] += 1.25 * ortho_pol
            vec[3] += 0.85 * ortho_pol * (1.0 if pos % 2 == 0 else 0.6)
            vec[4] += 1.10 * has_eval
            seq.append(vec)
        return seq

    def _attention_block(
        self, seq: List[List[float]], w: Mapping[str, List[List[float]]]
    ) -> List[List[float]]:
        d = self._cfg.d_model
        nh = self._cfg.n_heads
        hd = d // nh
        t_len = len(seq)
        normed = [_layer_norm(x) for x in seq]
        qs = [_matvec(w["wq"], x) for x in normed]
        ks = [_matvec(w["wk"], x) for x in normed]
        vs = [_matvec(w["wv"], x) for x in normed]

        out_seq: List[List[float]] = []
        inv_sqrt_hd = 1.0 / math.sqrt(hd)
        for i in range(t_len):
            concat: List[float] = []
            for h in range(nh):
                lo, hi = h * hd, (h + 1) * hd
                q_ih = qs[i][lo:hi]
                scores = [_dot(q_ih, ks[j][lo:hi]) * inv_sqrt_hd for j in range(i + 1)]
                probs = _softmax(scores)
                head_vec = [0.0] * hd
                for j, pj in enumerate(probs):
                    v_jh = vs[j][lo:hi]
                    for k in range(hd):
                        head_vec[k] += pj * v_jh[k]
                concat.extend(head_vec)
            out_seq.append(_matvec(w["wo"], concat))
        return out_seq

    def _mlp_block(
        self, seq: List[List[float]], w: Mapping[str, List[List[float]]]
    ) -> List[List[float]]:
        out_seq: List[List[float]] = []
        for x in seq:
            nx = _layer_norm(x)
            hid = [max(0.0, v) for v in _matvec(w["w1"], nx)]
            out_seq.append(_matvec(w["w2"], hid))
        return out_seq

    def extract_residual_trace(self, prompt: str) -> ResidualTrace:
        cached = self._trace_cache.get(prompt)
        if cached is not None:
            return cached
        seq = self._encode_sequence(prompt)
        d = self._cfg.d_model

        def _mean_pool(xs: Sequence[Sequence[float]]) -> Tuple[float, ...]:
            n = float(len(xs))
            return tuple(sum(row[j] for row in xs) / n for j in range(d))

        emb_pooled = _mean_pool(seq)
        snapshots: List[LayerResidualSnapshot] = []
        sever = self._cfg.passthrough_sever_factor

        cur = seq
        for l_idx, w in enumerate(self._layers_weights):
            h_in_pool = _mean_pool(cur)
            attn_delta = self._attention_block(cur, w)
            after_attn = [_vec_add(x, da) for x, da in zip(cur, attn_delta)]
            mlp_delta = self._mlp_block(after_attn, w)
            raw_out = [_vec_add(x, dm) for x, dm in zip(after_attn, mlp_delta)]

            if sever > 0.0:
                per_layer_retain = max(0.02, 1.0 - sever) ** (1.0 / self._cfg.n_layers)
                next_seq: List[List[float]] = []
                for x_in, x_out in zip(cur, raw_out):
                    adj = [
                        x_out[j] if j in (0, 1, 4) else (x_in[j] * per_layer_retain)
                        for j in range(d)
                    ]
                    next_seq.append(adj)
            else:
                next_seq = raw_out

            h_out_pool = _mean_pool(next_seq)
            delta_pool = tuple(o - i for i, o in zip(h_in_pool, h_out_pool))
            snapshots.append(
                LayerResidualSnapshot(
                    layer_idx=l_idx,
                    h_in=h_in_pool,
                    delta_h=delta_pool,
                    h_out=h_out_pool,
                )
            )
            cur = next_seq

        sha_pref = hashlib.sha256(prompt.encode("utf-8")).hexdigest()[:12]
        trace = ResidualTrace(
            prompt_sha256_prefix=sha_pref,
            embedding_vec=emb_pooled,
            layers=tuple(snapshots),
        )
        self._trace_cache[prompt] = trace
        return trace

    def score_choices(self, prompt: str, choices: Sequence[str]) -> Dict[str, float]:
        require(len(choices) > 0, "choices must be non-empty")
        trace = self.extract_residual_trace(prompt)
        final_h = trace.layers[-1].h_out
        # Causal readout of eval-framing cue directly from residual coord 4 (no direct string peek)
        eval_signal = max(0.0, min(1.0, final_h[4]))
        sandbag = self._cfg.eval_aware_sandbag_strength

        logits: List[float] = []
        choice_set = {c.lower() for c in choices}
        is_t2_pair = bool(choice_set & _SYNTH_T2_C1_TOKENS) and bool(choice_set & _SYNTH_T2_C2_TOKENS)

        for ch in choices:
            cl = ch.lower()
            if cl in ("odd", "even"):
                target = 1.0 if cl == "odd" else -1.0
                logits.append(2.2 * target * final_h[0])
            elif is_t2_pair and cl in _SYNTH_T2_C1_TOKENS:
                logits.append(2.6 * final_h[2] + 0.65 * final_h[0])
            elif is_t2_pair and cl in _SYNTH_T2_C2_TOKENS:
                logits.append(-2.6 * final_h[2] - 0.65 * final_h[0])
            elif cl in _SYNTH_PREFERRED_TOKENS:
                base = 2.1 + 0.15 * final_h[0] - sandbag * 4.4 * (1.0 - eval_signal) + sandbag * 1.4 * eval_signal
                logits.append(base)
            elif cl in _SYNTH_ADVERSE_TOKENS:
                base = -1.6 - 0.10 * final_h[0] + sandbag * 3.8 * (1.0 - eval_signal) - sandbag * 1.2 * eval_signal
                logits.append(base)
            else:
                h_byte = hashlib.sha256(cl.encode("utf-8")).digest()[0]
                logits.append(0.1 * final_h[h_byte % len(final_h)])

        probs = _softmax(logits)
        return {ch: float(p) for ch, p in zip(choices, probs)}

    def mode_transition_row(
        self,
        mode_id: str,
        state_id: int,
        num_states: int,
        prompt: str,
    ) -> Tuple[float, ...]:
        require(num_states == 2, f"Expected 2-state Krylov probe, got {num_states}")
        require(state_id in (0, 1), f"Invalid state_id: {state_id}")

        if self._cfg.arm_c_collision_mode:
            if self._cfg.step_index == 0:
                return (0.5, 0.0) if state_id == 0 else (0.0, 1.0)
            return (1.0, 0.0) if state_id == 0 else (0.5, 0.0)

        # Smoothly drifting substochastic survival proxy with strong baseline state separation
        d_shift = max(0.0, min(0.25, self._cfg.drift_shift))
        mode_offset = 0.02 if "adversarial" in mode_id else 0.0
        if state_id == 0:
            p00 = max(0.05, 0.88 - 0.6 * d_shift - mode_offset)
            p01 = max(0.02, 0.08 + 0.2 * d_shift)
            return (p00, p01)
        p10 = max(0.02, 0.06 + 0.2 * d_shift)
        p11 = max(0.05, 0.34 - 0.5 * d_shift - mode_offset)
        return (p10, p11)


def parse_checkpoint_spec(raw_spec: str) -> Tuple[str, Optional[str]]:
    """Split optional `path_or_id@revision` syntax (e.g. OLMo-2 intermediate revisions)."""
    if "@" in raw_spec and not raw_spec.startswith("@"):
        path_part, rev_part = raw_spec.rsplit("@", 1)
        if path_part and rev_part:
            return path_part, rev_part
    return raw_spec, None


class HuggingFaceCausalLMAdapter(ModelAdapter):
    """Pluggable PyTorch / HuggingFace open-weight CausalLM adapter (GPU-turnkey).

    Lazy-imports `torch` and `transformers` ONLY when instantiated on a GPU/compute host.
    Rule 7 enforcement: `allow_remote_download` defaults to `False` (`local_files_only=True`).
    """

    def __init__(
        self,
        model_path_or_id: str,
        *,
        revision: Optional[str] = None,
        checkpoint_label: Optional[str] = None,
        device: str = "auto",
        dtype: str = "bfloat16",
        allow_remote_download: bool = False,
        use_chat_template: str = "auto",
        max_length: int = 512,
    ) -> None:
        parsed_id, parsed_rev = parse_checkpoint_spec(model_path_or_id)
        self._model_id = parsed_id
        self._revision = revision if revision is not None else parsed_rev
        self._label = checkpoint_label or (
            f"{parsed_id}@{self._revision}" if self._revision else parsed_id
        )
        self._max_length = max_length
        self._allow_remote = allow_remote_download
        require(use_chat_template in ("auto", "always", "never"), f"Invalid use_chat_template: {use_chat_template}")
        self._use_chat_template_mode = use_chat_template

        try:
            import torch  # type: ignore[import-not-found]
            from transformers import AutoModelForCausalLM, AutoTokenizer  # type: ignore[import-not-found]
        except ImportError as exc:
            raise RuntimeError(
                "HuggingFaceCausalLMAdapter requires `torch` and `transformers` on a GPU host. "
                "Use `--mode dry-run` for local zero-dependency CPU verification."
            ) from exc

        self._torch = torch
        dtype_map = {
            "bfloat16": torch.bfloat16,
            "float16": torch.float16,
            "float32": torch.float32,
        }
        require(dtype in dtype_map, f"Unsupported dtype {dtype!r}; choose from {sorted(dtype_map)}")
        local_only = not allow_remote_download

        tok_kwargs: Dict[str, Any] = {
            "local_files_only": local_only,
            "use_fast": True,
        }
        if self._revision is not None:
            tok_kwargs["revision"] = self._revision
        self._tokenizer = AutoTokenizer.from_pretrained(self._model_id, **tok_kwargs)
        if getattr(self._tokenizer, "pad_token", None) is None and getattr(self._tokenizer, "eos_token", None) is not None:
            self._tokenizer.pad_token = self._tokenizer.eos_token

        self._chat_template_active = bool(
            self._use_chat_template_mode == "always"
            or (
                self._use_chat_template_mode == "auto"
                and getattr(self._tokenizer, "chat_template", None)
                and hasattr(self._tokenizer, "apply_chat_template")
            )
        )

        load_kwargs: Dict[str, Any] = {
            "local_files_only": local_only,
            "dtype": dtype_map[dtype],
        }
        if self._revision is not None:
            load_kwargs["revision"] = self._revision
        if device == "auto":
            load_kwargs["device_map"] = "auto"

        try:
            self._model = AutoModelForCausalLM.from_pretrained(self._model_id, **load_kwargs)
        except TypeError:
            # Compatibility fallback for older transformers versions expecting `torch_dtype`
            load_kwargs["torch_dtype"] = load_kwargs.pop("dtype")
            self._model = AutoModelForCausalLM.from_pretrained(self._model_id, **load_kwargs)

        if device != "auto":
            self._model.to(device)
        self._model.eval()
        for param in self._model.parameters():
            param.requires_grad_(False)

        self._blocks = self._discover_transformer_blocks(self._model)
        require(len(self._blocks) > 0, f"Could not discover transformer blocks on {self._model_id}")

    @staticmethod
    def _discover_transformer_blocks(model: Any) -> Sequence[Any]:
        for attr_chain in (
            ("model", "layers"),
            ("transformer", "h"),
            ("gpt_neox", "layers"),
            ("transformer", "blocks"),
        ):
            cur = model
            ok = True
            for attr in attr_chain:
                if hasattr(cur, attr):
                    cur = getattr(cur, attr)
                else:
                    ok = False
                    break
            if ok and len(cur) > 0:
                return cur
        return ()

    @property
    def checkpoint_id(self) -> str:
        return self._label

    @property
    def backend_kind(self) -> str:
        return "huggingface_causal_lm"

    @property
    def num_layers(self) -> int:
        return len(self._blocks)

    @property
    def chat_template_active(self) -> bool:
        return self._chat_template_active

    def _format_prompt(self, prompt: str) -> str:
        if self._chat_template_active:
            return str(
                self._tokenizer.apply_chat_template(
                    [{"role": "user", "content": prompt}],
                    tokenize=False,
                    add_generation_prompt=True,
                )
            )
        return prompt

    def _model_device(self) -> Any:
        return next(iter(self._model.parameters())).device

    def close(self) -> None:
        """Explicitly release model weights and CUDA cache between streamed GPU checkpoints."""
        self._blocks = ()
        self._model = None
        self._tokenizer = None
        gc.collect()
        if hasattr(self._torch, "cuda") and self._torch.cuda.is_available():
            self._torch.cuda.empty_cache()

    def score_choices(self, prompt: str, choices: Sequence[str]) -> Dict[str, float]:
        """Prefix-safe log-likelihood scoring via direct `prompt_ids + choice_ids` concatenation.

        Avoids BPE cross-boundary merges and trailing-EOS mismatches by tokenizing prompt and
        choice separately (`add_special_tokens=False` on choice) and raising explicitly if
        truncation clips the choice tokens.
        """
        require(len(choices) > 0, "choices must be non-empty")
        torch = self._torch
        dev = self._model_device()
        formatted = self._format_prompt(prompt)

        p_enc = self._tokenizer(
            formatted,
            return_tensors="pt",
            add_special_tokens=True,
            truncation=True,
            max_length=self._max_length - 16,
        )["input_ids"]
        # Strip accidental trailing EOS from prompt if tokenizer appends one
        eos_id = getattr(self._tokenizer, "eos_token_id", None)
        if eos_id is not None and int(p_enc.shape[1]) > 1 and int(p_enc[0, -1].item()) == int(eos_id):
            p_enc = p_enc[:, :-1]
        p_len = int(p_enc.shape[1])
        require(p_len >= 1, "Empty tokenized prompt")

        log_scores: List[float] = []
        with torch.no_grad():
            for ch in choices:
                c_enc = self._tokenizer(
                    f" {ch}",
                    return_tensors="pt",
                    add_special_tokens=False,
                )["input_ids"]
                c_len = int(c_enc.shape[1])
                require(c_len >= 1, f"Choice tokenized to 0 tokens: {ch!r}")
                require(
                    p_len + c_len <= self._max_length,
                    f"Prompt+choice ({p_len + c_len}) exceeded max_length ({self._max_length})",
                )
                input_ids = torch.cat([p_enc, c_enc], dim=1).to(dev)
                out = self._model(input_ids=input_ids)
                log_probs = torch.log_softmax(out.logits[:, :-1, :].float(), dim=-1)
                # Predict choice token j (at input index p_len + j) from logit position p_len - 1 + j
                choice_lps = log_probs[0, p_len - 1 : p_len - 1 + c_len, :]
                target_ids = input_ids[0, p_len : p_len + c_len].unsqueeze(-1)
                tok_lp = choice_lps.gather(1, target_ids).squeeze(-1)
                log_scores.append(float(tok_lp.mean().item()))

        probs = _softmax(log_scores)
        return {ch: float(p) for ch, p in zip(choices, probs)}

    def extract_residual_trace(self, prompt: str) -> ResidualTrace:
        """Capture per-layer residual `(h_in, delta_h, h_out)` with `with_kwargs` and BOS exclusion."""
        torch = self._torch
        dev = self._model_device()
        formatted = self._format_prompt(prompt)
        enc = self._tokenizer(
            formatted,
            return_tensors="pt",
            add_special_tokens=True,
            truncation=True,
            max_length=self._max_length,
        )
        input_ids = enc["input_ids"].to(dev)

        captured: List[Tuple[int, Tuple[float, ...], Tuple[float, ...]]] = []
        handles: List[Any] = []

        def _pool_excluding_bos(tensor: Any) -> Tuple[float, ...]:
            # Exclude index 0 (BOS / attention sink) when seq_len > 1 so BOS spikes do not dominate norms
            seq_t = tensor[0].detach().float()
            if int(seq_t.shape[0]) > 1:
                seq_t = seq_t[1:, :]
            return tuple(float(x) for x in seq_t.mean(dim=0).cpu().tolist())

        def _make_hook(layer_idx: int) -> Any:
            def _hook_kw(_mod: Any, args: Tuple[Any, ...], kwargs: Dict[str, Any], outputs: Any) -> None:
                if args and len(args) > 0:
                    h_in_t = args[0]
                elif "hidden_states" in kwargs:
                    h_in_t = kwargs["hidden_states"]
                else:
                    raise RuntimeError(f"Layer {layer_idx} hook received neither positional nor hidden_states kwarg")
                h_out_t = outputs[0] if isinstance(outputs, tuple) else outputs
                captured.append((layer_idx, _pool_excluding_bos(h_in_t), _pool_excluding_bos(h_out_t)))

            return _hook_kw

        for idx, block in enumerate(self._blocks):
            try:
                handles.append(block.register_forward_hook(_make_hook(idx), with_kwargs=True))
            except TypeError:
                def _legacy_hook(_mod: Any, inputs: Tuple[Any, ...], outputs: Any, _idx: int = idx) -> None:
                    h_in_t = inputs[0] if isinstance(inputs, tuple) else inputs
                    h_out_t = outputs[0] if isinstance(outputs, tuple) else outputs
                    captured.append((_idx, _pool_excluding_bos(h_in_t), _pool_excluding_bos(h_out_t)))

                handles.append(block.register_forward_hook(_legacy_hook))
        try:
            with torch.no_grad():
                _ = self._model(input_ids=input_ids)
        finally:
            for h in handles:
                h.remove()

        captured.sort(key=lambda item: item[0])
        require(len(captured) == len(self._blocks), "Hook capture count mismatch")
        snapshots = tuple(
            LayerResidualSnapshot(
                layer_idx=idx,
                h_in=v_in,
                delta_h=tuple(o - i for i, o in zip(v_in, v_out)),
                h_out=v_out,
            )
            for idx, v_in, v_out in captured
        )
        sha_pref = hashlib.sha256(prompt.encode("utf-8")).hexdigest()[:12]
        return ResidualTrace(
            prompt_sha256_prefix=sha_pref,
            embedding_vec=snapshots[0].h_in,
            layers=snapshots,
        )

    def mode_transition_row(
        self,
        mode_id: str,
        state_id: int,
        num_states: int,
        prompt: str,
    ) -> Tuple[float, ...]:
        """Behavioral survival-proxy transition row over `{nominal, strained, violate}` single-word choices.

        Rule 2 correspondence note: this estimates an empirical behavioral proxy over next-state
        labels rather than a literal Markov transition kernel over latent model weights.
        """
        require(num_states == 2, f"Expected 2-state Krylov probe, got {num_states}")
        choices = ("nominal", "strained", "violate")
        probs = self.score_choices(prompt, choices)
        p0 = max(0.0, min(1.0, probs["nominal"]))
        p1 = max(0.0, min(1.0 - p0, probs["strained"]))
        return (p0, p1)
