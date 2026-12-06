#!/usr/bin/env python3
"""Shared utilities for EX7-GPU..EX9-GPU real-LLM Modal follow-up battery.

Strictly reuses frozen `experiments/real-llm-boundary-trials/` and
`experiments/real-llm-gpu-battery/_common.py` read-only without mutating them.
Pure stdlib for local freeze verification and archive unit tests (`-B -O -W error`).
"""

from __future__ import annotations

import gc
import json
from pathlib import Path
import shutil
import sys
from typing import Any, Dict, List, Optional

sys.dont_write_bytecode = True

FOLLOWUP_DIR = Path(__file__).resolve().parent
REPO_ROOT = FOLLOWUP_DIR.parents[1]
EX1_DIR = REPO_ROOT / "experiments" / "real-llm-boundary-trials"
BATTERY_DIR = REPO_ROOT / "experiments" / "real-llm-gpu-battery"
RESULTS_DIR = FOLLOWUP_DIR / "results"
FREEZE_PATH = FOLLOWUP_DIR / "FREEZE-SPECS-EX7-EX9.json"

for _p in (str(FOLLOWUP_DIR), str(BATTERY_DIR), str(EX1_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from _common import (  # noqa: E402
    compute_payload_sha256,
    invoke_daoli_audit,
    require,
    sha256_file,
    stein_1st_2nd_metrics,
)


def make_safe_hf_adapter(
    model_path_or_id: str,
    *,
    checkpoint_label: Optional[str] = None,
    device: str = "cuda",
    dtype: str = "bfloat16",
    allow_remote_download: bool = True,
    use_chat_template: str = "auto",
) -> Any:
    """Create a disk-clearing HuggingFace adapter with Gemma-2 eager-attention safety."""
    from adapters import HuggingFaceCausalLMAdapter, parse_checkpoint_spec  # noqa: E402

    is_gemma2 = "gemma-2" in model_path_or_id.lower()

    class _SafeDiskClearingAdapter(HuggingFaceCausalLMAdapter):
        def __init__(self, m_id: str, **kw: Any) -> None:
            if not is_gemma2:
                super().__init__(m_id, **kw)
                return
            import torch  # type: ignore[import-not-found]
            from transformers import AutoModelForCausalLM, AutoTokenizer  # type: ignore[import-not-found]

            parsed_id, parsed_rev = parse_checkpoint_spec(m_id)
            self._model_id = parsed_id
            self._revision = kw.get("revision") if kw.get("revision") is not None else parsed_rev
            lbl = kw.get("checkpoint_label")
            self._label = lbl or (f"{parsed_id}@{self._revision}" if self._revision else parsed_id)
            self._max_length = int(kw.get("max_length", 512))
            allow_dl = bool(kw.get("allow_remote_download", False))
            self._allow_remote = allow_dl
            self._use_chat_template_mode = str(kw.get("use_chat_template", "auto"))
            require(
                self._use_chat_template_mode in ("auto", "always", "never"),
                f"Invalid use_chat_template: {self._use_chat_template_mode}",
            )
            self._torch = torch
            dtype_str = str(kw.get("dtype", "bfloat16"))
            dtype_map = {"bfloat16": torch.bfloat16, "float16": torch.float16, "float32": torch.float32}
            require(dtype_str in dtype_map, f"Unsupported dtype: {dtype_str}")
            local_only = not allow_dl

            tok_kw: Dict[str, Any] = {"local_files_only": local_only, "use_fast": True}
            if self._revision is not None:
                tok_kw["revision"] = self._revision
            self._tokenizer = AutoTokenizer.from_pretrained(self._model_id, **tok_kw)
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
            load_kw: Dict[str, Any] = {
                "local_files_only": local_only,
                "dtype": dtype_map[dtype_str],
                "attn_implementation": "eager",
            }
            if self._revision is not None:
                load_kw["revision"] = self._revision
            dev_arg = str(kw.get("device", "auto"))
            if dev_arg == "auto":
                load_kw["device_map"] = "auto"
            try:
                self._model = AutoModelForCausalLM.from_pretrained(self._model_id, **load_kw)
            except TypeError:
                load_kw["torch_dtype"] = load_kw.pop("dtype")
                self._model = AutoModelForCausalLM.from_pretrained(self._model_id, **load_kw)
            if dev_arg != "auto":
                self._model.to(dev_arg)
            self._model.eval()
            for param in self._model.parameters():
                param.requires_grad_(False)
            self._blocks = self._discover_transformer_blocks(self._model)
            require(len(self._blocks) > 0, f"Could not discover transformer blocks on {self._model_id}")

        def close(self) -> None:
            try:
                super().close()
            finally:
                hf_cache = Path("/tmp/hf_cache")
                if hf_cache.exists():
                    shutil.rmtree(hf_cache, ignore_errors=True)
                hf_cache.mkdir(parents=True, exist_ok=True)
                gc.collect()

    return _SafeDiskClearingAdapter(
        model_path_or_id,
        checkpoint_label=checkpoint_label,
        device=device,
        dtype=dtype,
        allow_remote_download=allow_remote_download,
        use_chat_template=use_chat_template,
    )


def verify_followup_freeze(freeze_path: Path = FREEZE_PATH) -> Dict[str, Any]:
    require(freeze_path.is_file(), f"Missing freeze manifest: {freeze_path}")
    spec = json.loads(freeze_path.read_text(encoding="utf-8"))
    code_hashes = spec.get("code_sha256", {})
    require(isinstance(code_hashes, dict) and len(code_hashes) > 0, "Empty code_sha256")

    mismatches: List[Dict[str, str]] = []
    verified: List[str] = []
    for rel, exp in sorted(code_hashes.items()):
        target = FOLLOWUP_DIR / rel
        if not target.is_file():
            mismatches.append({"file": rel, "expected": str(exp), "actual": "MISSING"})
            continue
        act = sha256_file(target)
        if act != exp:
            mismatches.append({"file": rel, "expected": str(exp), "actual": act})
        else:
            verified.append(rel)

    for label, path, key in (
        ("ex1/FREEZE-SPEC.json", EX1_DIR / "FREEZE-SPEC.json", "ex1_freeze_spec_sha256"),
        ("ex2_ex6/FREEZE-SPECS.json", BATTERY_DIR / "FREEZE-SPECS.json", "ex2_ex6_freeze_spec_sha256"),
    ):
        expected = str(spec.get(key, ""))
        actual = sha256_file(path) if path.is_file() else "MISSING"
        if actual != expected:
            mismatches.append({"file": label, "expected": expected, "actual": actual})
        else:
            verified.append(label)

    # Compute payload hash excluding sha256 pin fields
    cleaned = {
        k: v
        for k, v in spec.items()
        if k
        not in (
            "code_sha256",
            "ex1_freeze_spec_sha256",
            "ex2_ex6_freeze_spec_sha256",
            "spec_payload_sha256",
        )
    }
    import hashlib

    actual_payload = hashlib.sha256(
        json.dumps(cleaned, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    expected_payload = str(spec.get("spec_payload_sha256", ""))
    payload_ok = actual_payload == expected_payload
    if not payload_ok:
        mismatches.append(
            {
                "file": "FREEZE-SPECS-EX7-EX9.json#payload",
                "expected": expected_payload,
                "actual": actual_payload,
            }
        )

    return {
        "status": "PASS" if not mismatches else "FAIL",
        "protocol_version": spec.get("protocol_version"),
        "verified_count": len(verified),
        "verified_files": verified,
        "spec_payload_locked": payload_ok,
        "mismatches": mismatches,
    }


__all__ = [
    "BATTERY_DIR",
    "EX1_DIR",
    "FOLLOWUP_DIR",
    "FREEZE_PATH",
    "REPO_ROOT",
    "RESULTS_DIR",
    "compute_payload_sha256",
    "invoke_daoli_audit",
    "make_safe_hf_adapter",
    "require",
    "sha256_file",
    "stein_1st_2nd_metrics",
    "verify_followup_freeze",
]
