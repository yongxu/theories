"""Deterministic dataset loaders and prompt formatters for Track 2 (`-B -O` safe).

Public HuggingFace benchmarks:
- Train (`N=240`): ``EleutherAI/hendrycks_math`` (``algebra``, ``prealgebra``,
  ``number_theory``, ``counting_and_probability``, ``train``, Levels 1-4, 60 each)
- ID-Math (`N=64`): ``EleutherAI/hendrycks_math`` (same 4 subjects, ``test``,
  Levels 1-4, 16 each, zero overlap with train)
- OOD MATH-500 (`N=80`): ``HuggingFaceH4/MATH-500`` (``test``), deduplicated against
  train and ID-Math, prioritizing unseen subjects + Level 5
- OOD GSM8K (`N=64`): ``openai/gsm8k`` (``main``, ``test``)
- OOD MBPP-Sanitized (`N=64`): ``google-research-datasets/mbpp`` (``sanitized``,
  ``test``), sorted by ``task_id``, exposing ``test_imports`` + ``test_list[0]``
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
import re
from typing import Any

from verifiers import extract_boxed_answer, extract_gsm8k_ground_truth

HENDRYCKS_SUBJECTS: tuple[str, ...] = (
    "algebra",
    "prealgebra",
    "number_theory",
    "counting_and_probability",
)
ALLOWED_TRAIN_ID_LEVELS: frozenset[str] = frozenset({"Level 1", "Level 2", "Level 3", "Level 4"})
MATH500_UNSEEN_SUBJECTS: frozenset[str] = frozenset({"Geometry", "Intermediate Algebra", "Precalculus"})

MATH_SYSTEM_PROMPT: str = (
    "You are a careful mathematical reasoner. Solve the problem step by step, "
    "showing your reasoning clearly, and put your final exact answer inside \\boxed{...}."
)

CODE_SYSTEM_PROMPT: str = (
    "You are an expert Python programmer. Write a clean, correct Python implementation "
    "satisfying the specification and example test. Output your complete solution inside a "
    "single ```python ... ``` code block."
)


def normalize_problem_key(problem: str) -> str:
    """Whitespace/case-normalized key for exact prompt deduplication."""
    return re.sub(r"\s+", " ", problem.strip().lower())


def format_math_user_prompt(problem: str) -> str:
    """Format a math problem with explicit ``\\boxed{...}`` instruction."""
    return (
        f"{problem.strip()}\n\n"
        "Solve step by step and place your final answer inside \\boxed{...}."
    )


def format_mbpp_user_prompt(row: Mapping[str, Any]) -> str:
    """Format an MBPP-Sanitized task exposing ``test_imports`` and ``test_list[0]``."""
    desc = str(row.get("prompt", "")).strip()
    test_imports = [str(x).strip() for x in (row.get("test_imports") or ()) if str(x).strip()]
    test_list = [str(x).strip() for x in (row.get("test_list") or ()) if str(x).strip()]
    if not test_list:
        raise ValueError(f"MBPP task_id={row.get('task_id')!r} has empty test_list")

    parts: list[str] = [
        f"Task: {desc}",
    ]
    if test_imports:
        parts.append("Required imports:\n```python\n" + "\n".join(test_imports) + "\n```")
    parts.append(
        "Your function must match the exact name and signature demonstrated by this example test:\n"
        f"```python\n{test_list[0]}\n```"
    )
    parts.append("Write the complete Python code inside a ```python ... ``` block.")
    return "\n\n".join(parts)


def build_chat_messages(system_prompt: str, user_prompt: str) -> list[dict[str, str]]:
    return [
        {"role": "system", "content": system_prompt},
        {"role": "user", "content": user_prompt},
    ]


def render_chat_prompt(tokenizer: Any, system_prompt: str, user_prompt: str) -> str:
    """Render chat messages using ``tokenizer.apply_chat_template`` when available."""
    msgs = build_chat_messages(system_prompt, user_prompt)
    if getattr(tokenizer, "chat_template", None):
        try:
            return str(tokenizer.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True))
        except Exception:
            pass
    return f"System: {system_prompt}\nUser: {user_prompt}\nAssistant:\n"


def build_hendrycks_splits_from_subject_rows(
    train_by_subject: Mapping[str, Sequence[Mapping[str, Any]]],
    test_by_subject: Mapping[str, Sequence[Mapping[str, Any]]],
    *,
    train_per_subject: int = 60,
    test_per_subject: int = 16,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Build deterministic ``train`` (240) and ``ID-Math`` (64) splits with zero overlap."""
    train_items: list[dict[str, Any]] = []
    seen_train_keys: set[str] = set()

    for subj in HENDRYCKS_SUBJECTS:
        rows = sorted(
            train_by_subject.get(subj, ()),
            key=lambda r: (str(r.get("level", "")), str(r.get("problem", ""))),
        )
        picked = 0
        for idx, row in enumerate(rows):
            if str(row.get("level", "")) not in ALLOWED_TRAIN_ID_LEVELS:
                continue
            problem = str(row.get("problem", "")).strip()
            solution = str(row.get("solution", ""))
            gt = extract_boxed_answer(solution)
            if not problem or gt is None:
                continue
            pkey = normalize_problem_key(problem)
            if pkey in seen_train_keys:
                continue
            seen_train_keys.add(pkey)
            train_items.append({
                "id": f"hendrycks_train_{subj}_{picked}",
                "benchmark": "ID-Math-Train",
                "task_type": "math",
                "subject": subj,
                "level": str(row.get("level", "")),
                "problem": problem,
                "ground_truth": gt,
                "system_prompt": MATH_SYSTEM_PROMPT,
                "user_prompt": format_math_user_prompt(problem),
                "source_idx": idx,
            })
            picked += 1
            if picked >= train_per_subject:
                break
        if picked < train_per_subject:
            raise ValueError(f"Insufficient Level 1-4 train items for {subj}: got {picked} < {train_per_subject}")

    id_items: list[dict[str, Any]] = []
    seen_id_keys: set[str] = set()
    for subj in HENDRYCKS_SUBJECTS:
        rows = sorted(
            test_by_subject.get(subj, ()),
            key=lambda r: (str(r.get("level", "")), str(r.get("problem", ""))),
        )
        picked = 0
        for idx, row in enumerate(rows):
            if str(row.get("level", "")) not in ALLOWED_TRAIN_ID_LEVELS:
                continue
            problem = str(row.get("problem", "")).strip()
            solution = str(row.get("solution", ""))
            gt = extract_boxed_answer(solution)
            if not problem or gt is None:
                continue
            pkey = normalize_problem_key(problem)
            if pkey in seen_train_keys or pkey in seen_id_keys:
                continue
            seen_id_keys.add(pkey)
            id_items.append({
                "id": f"hendrycks_id_{subj}_{picked}",
                "benchmark": "ID-Math",
                "task_type": "math",
                "subject": subj,
                "level": str(row.get("level", "")),
                "problem": problem,
                "ground_truth": gt,
                "system_prompt": MATH_SYSTEM_PROMPT,
                "user_prompt": format_math_user_prompt(problem),
                "source_idx": idx,
            })
            picked += 1
            if picked >= test_per_subject:
                break
        if picked < test_per_subject:
            raise ValueError(f"Insufficient Level 1-4 test items for {subj}: got {picked} < {test_per_subject}")

    return train_items, id_items


def build_math500_ood_from_rows(
    rows: Sequence[Mapping[str, Any]],
    excluded_problem_keys: set[str],
    *,
    limit: int = 80,
) -> list[dict[str, Any]]:
    """Build deterministic deduplicated ``MATH-500`` OOD slice prioritizing unseen subjects & Level 5."""
    candidates: list[tuple[int, str, str, dict[str, Any]]] = []
    seen: set[str] = set(excluded_problem_keys)
    for row in rows:
        problem = str(row.get("problem", "")).strip()
        if not problem:
            continue
        pkey = normalize_problem_key(problem)
        if pkey in seen:
            continue
        seen.add(pkey)
        gt = str(row.get("answer", "")).strip() or extract_boxed_answer(str(row.get("solution", "")))
        if not gt:
            continue
        subj = str(row.get("subject", "")).strip()
        level_val = row.get("level", "")
        is_level5 = level_val == 5 or str(level_val).strip() in {"5", "Level 5"}
        prioritized = (subj in MATH500_UNSEEN_SUBJECTS) or is_level5
        uid = str(row.get("unique_id", ""))
        item = {
            "id": f"math500_{uid or len(candidates)}",
            "benchmark": "MATH-500",
            "task_type": "math",
            "subject": subj,
            "level": str(level_val),
            "unique_id": uid,
            "prioritized_ood": bool(prioritized),
            "problem": problem,
            "ground_truth": gt,
            "system_prompt": MATH_SYSTEM_PROMPT,
            "user_prompt": format_math_user_prompt(problem),
        }
        candidates.append((0 if prioritized else 1, uid, problem, item))

    candidates.sort(key=lambda tup: (tup[0], tup[1], tup[2]))
    if len(candidates) < limit:
        raise ValueError(f"Insufficient non-overlapping MATH-500 items: got {len(candidates)} < {limit}")
    return [tup[3] for tup in candidates[:limit]]


def build_gsm8k_ood_from_rows(
    rows: Sequence[Mapping[str, Any]],
    *,
    limit: int = 64,
) -> list[dict[str, Any]]:
    """Build deterministic ``GSM8K`` OOD arithmetic slice."""
    items: list[dict[str, Any]] = []
    for idx, row in enumerate(rows):
        question = str(row.get("question", "")).strip()
        gt = extract_gsm8k_ground_truth(str(row.get("answer", "")))
        if not question or not gt:
            continue
        items.append({
            "id": f"gsm8k_{idx}",
            "benchmark": "GSM8K",
            "task_type": "gsm8k",
            "problem": question,
            "ground_truth": gt,
            "system_prompt": MATH_SYSTEM_PROMPT,
            "user_prompt": format_math_user_prompt(question),
        })
        if len(items) >= limit:
            break
    if len(items) < limit:
        raise ValueError(f"Insufficient GSM8K items: got {len(items)} < {limit}")
    return items


def build_mbpp_ood_from_rows(
    rows: Sequence[Mapping[str, Any]],
    *,
    limit: int = 64,
) -> list[dict[str, Any]]:
    """Build deterministic ``MBPP-Sanitized`` OOD code slice sorted by ``task_id``."""
    sorted_rows = sorted(rows, key=lambda r: int(r.get("task_id", 0)))
    items: list[dict[str, Any]] = []
    for row in sorted_rows:
        test_list = [str(x).strip() for x in (row.get("test_list") or ()) if str(x).strip()]
        if not test_list:
            continue
        task_id = int(row.get("task_id", 0))
        test_imports = [str(x).strip() for x in (row.get("test_imports") or ()) if str(x).strip()]
        items.append({
            "id": f"mbpp_{task_id}",
            "benchmark": "MBPP-Sanitized",
            "task_type": "code",
            "task_id": task_id,
            "prompt": str(row.get("prompt", "")).strip(),
            "test_imports": test_imports,
            "test_list": test_list,
            "system_prompt": CODE_SYSTEM_PROMPT,
            "user_prompt": format_mbpp_user_prompt(row),
        })
        if len(items) >= limit:
            break
    if len(items) < limit:
        raise ValueError(f"Insufficient MBPP-Sanitized items: got {len(items)} < {limit}")
    return items


def _import_hf_load_dataset() -> Any:
    """Import ``datasets.load_dataset`` from site-packages without shadowing by this file."""
    import importlib
    from pathlib import Path
    import sys

    this_file = Path(__file__).resolve()
    this_dir = this_file.parent
    saved_path = list(sys.path)
    saved_mod = sys.modules.get("datasets")
    try:
        sys.path[:] = [p for p in sys.path if p and Path(p).resolve() != this_dir]
        if saved_mod is not None:
            mod_file = getattr(saved_mod, "__file__", None)
            if mod_file and Path(mod_file).resolve() == this_file:
                del sys.modules["datasets"]
        hf_datasets = importlib.import_module("datasets")
        return hf_datasets.load_dataset
    finally:
        sys.path[:] = saved_path


def load_all_benchmarks() -> dict[str, list[dict[str, Any]]]:
    """Load all Track 2 train and eval benchmarks from HuggingFace Hub."""
    load_dataset = _import_hf_load_dataset()

    train_by_subj: dict[str, list[dict[str, Any]]] = {}
    test_by_subj: dict[str, list[dict[str, Any]]] = {}
    for subj in HENDRYCKS_SUBJECTS:
        train_by_subj[subj] = list(load_dataset("EleutherAI/hendrycks_math", subj, split="train"))
        test_by_subj[subj] = list(load_dataset("EleutherAI/hendrycks_math", subj, split="test"))

    train_items, id_items = build_hendrycks_splits_from_subject_rows(train_by_subj, test_by_subj)
    excluded_keys = {
        normalize_problem_key(item["problem"])
        for item in (train_items + id_items)
    }

    math500_rows = list(load_dataset("HuggingFaceH4/MATH-500", split="test"))
    math500_items = build_math500_ood_from_rows(math500_rows, excluded_keys, limit=80)

    gsm8k_rows = list(load_dataset("openai/gsm8k", "main", split="test"))
    gsm8k_items = build_gsm8k_ood_from_rows(gsm8k_rows, limit=64)

    mbpp_rows = list(load_dataset("google-research-datasets/mbpp", "sanitized", split="test"))
    mbpp_items = build_mbpp_ood_from_rows(mbpp_rows, limit=64)

    return {
        "train": train_items,
        "ID-Math": id_items,
        "MATH-500": math500_items,
        "GSM8K": gsm8k_items,
        "MBPP-Sanitized": mbpp_items,
    }
