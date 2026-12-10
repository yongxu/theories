"""Deterministic datasets & 1-shot base-model prompt rendering for Track 2 v2 (`-B -O` safe)."""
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

MATH_1SHOT_PREFIX: str = (
    "Question: Compute the remainder when 35 is divided by 6.\n"
    "Answer: Let's solve step by step. Dividing 35 by 6 gives 35 = 5 * 6 + 5, "
    "so the remainder is \\boxed{5}.\n\n"
)

CODE_1SHOT_PREFIX: str = (
    "Task: Write a Python function `add_two(a, b)` that returns the sum of two numbers.\n"
    "Example test:\n"
    "```python\nassert add_two(1, 2) == 3\n```\n"
    "Solution:\n"
    "```python\ndef add_two(a, b):\n    return a + b\n```\n\n"
)

MATH_STOP_SEQUENCES: tuple[str, ...] = ("\nQuestion:", "\n\nQuestion:", "Question:")
CODE_STOP_SEQUENCES: tuple[str, ...] = ("\nTask:", "\n\nTask:", "Task:")


def normalize_problem_key(problem: str) -> str:
    return re.sub(r"\s+", " ", problem.strip().lower())


def truncate_at_stops(text: str, stops: Sequence[str]) -> str:
    out = text
    for st in stops:
        idx = out.find(st)
        if idx != -1:
            out = out[:idx]
    return out.strip()


def render_base_prompt(item: Mapping[str, Any]) -> str:
    """Render fixed 1-shot base-model completion prompt applied identically to all arms."""
    if item["task_type"] == "code":
        return f"{CODE_1SHOT_PREFIX}{item['user_prompt']}\nSolution:\n"
    return f"{MATH_1SHOT_PREFIX}Question: {item['problem'].strip()}\nAnswer: Let's solve step by step."


def format_mbpp_user_prompt(row: Mapping[str, Any]) -> str:
    desc = str(row.get("prompt", "")).strip()
    test_imports = [str(x).strip() for x in (row.get("test_imports") or ()) if str(x).strip()]
    test_list = [str(x).strip() for x in (row.get("test_list") or ()) if str(x).strip()]
    if not test_list:
        raise ValueError(f"MBPP task_id={row.get('task_id')!r} has empty test_list")
    parts = [f"Task: {desc}"]
    if test_imports:
        parts.append("Required imports:\n```python\n" + "\n".join(test_imports) + "\n```")
    parts.append("Example test:\n```python\n" + test_list[0] + "\n```")
    return "\n".join(parts)


def build_hendrycks_splits_from_subject_rows(
    train_by_subject: Mapping[str, Sequence[Mapping[str, Any]]],
    test_by_subject: Mapping[str, Sequence[Mapping[str, Any]]],
    *,
    train_per_subject: int = 60,
    test_per_subject: int = 16,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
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
            gt = extract_boxed_answer(str(row.get("solution", "")))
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
                "source_idx": idx,
            })
            picked += 1
            if picked >= train_per_subject:
                break
        if picked < train_per_subject:
            raise ValueError(f"Insufficient train items for {subj}: {picked} < {train_per_subject}")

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
            gt = extract_boxed_answer(str(row.get("solution", "")))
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
                "source_idx": idx,
            })
            picked += 1
            if picked >= test_per_subject:
                break
        if picked < test_per_subject:
            raise ValueError(f"Insufficient test items for {subj}: {picked} < {test_per_subject}")

    return train_items, id_items


def build_math500_ood_from_rows(
    rows: Sequence[Mapping[str, Any]],
    excluded_problem_keys: set[str],
    *,
    limit: int = 80,
) -> list[dict[str, Any]]:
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
        }
        candidates.append((0 if prioritized else 1, uid, problem, item))
    candidates.sort(key=lambda tup: (tup[0], tup[1], tup[2]))
    if len(candidates) < limit:
        raise ValueError(f"Insufficient MATH-500 items: {len(candidates)} < {limit}")
    return [tup[3] for tup in candidates[:limit]]


def build_gsm8k_ood_from_rows(rows: Sequence[Mapping[str, Any]], *, limit: int = 64) -> list[dict[str, Any]]:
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
        })
        if len(items) >= limit:
            break
    if len(items) < limit:
        raise ValueError(f"Insufficient GSM8K items: {len(items)} < {limit}")
    return items


def build_mbpp_ood_from_rows(rows: Sequence[Mapping[str, Any]], *, limit: int = 64) -> list[dict[str, Any]]:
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
            "user_prompt": format_mbpp_user_prompt(row),
        })
        if len(items) >= limit:
            break
    if len(items) < limit:
        raise ValueError(f"Insufficient MBPP items: {len(items)} < {limit}")
    return items


def load_all_benchmarks() -> dict[str, list[dict[str, Any]]]:
    import datasets as hf_datasets  # noqa: E402

    train_by_subj: dict[str, list[dict[str, Any]]] = {}
    test_by_subj: dict[str, list[dict[str, Any]]] = {}
    for subj in HENDRYCKS_SUBJECTS:
        train_by_subj[subj] = list(hf_datasets.load_dataset("EleutherAI/hendrycks_math", subj, split="train"))
        test_by_subj[subj] = list(hf_datasets.load_dataset("EleutherAI/hendrycks_math", subj, split="test"))

    train_items, id_items = build_hendrycks_splits_from_subject_rows(train_by_subj, test_by_subj)
    excluded_keys = {normalize_problem_key(item["problem"]) for item in (train_items + id_items)}

    math500_rows = list(hf_datasets.load_dataset("HuggingFaceH4/MATH-500", split="test"))
    math500_items = build_math500_ood_from_rows(math500_rows, excluded_keys, limit=80)

    gsm8k_rows = list(hf_datasets.load_dataset("openai/gsm8k", "main", split="test"))
    gsm8k_items = build_gsm8k_ood_from_rows(gsm8k_rows, limit=64)

    mbpp_rows = list(hf_datasets.load_dataset("google-research-datasets/mbpp", "sanitized", split="test"))
    mbpp_items = build_mbpp_ood_from_rows(mbpp_rows, limit=64)

    return {
        "train": train_items,
        "ID-Math": id_items,
        "MATH-500": math500_items,
        "GSM8K": gsm8k_items,
        "MBPP-Sanitized": mbpp_items,
    }
