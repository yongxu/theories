"""Dataset extraction and atlas loading for compositional-disambiguation-v1.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(zero bare ``assert`` statements). Reuses the pinned corpus blobs, cleaning,
folding, and 12-character overlap mask of ``shared-roots-code-v1/build_inputs.py``
so zero text is copied into ``empirical/``.
"""
from __future__ import annotations

import hashlib
import json
import os
import sys
from collections import Counter
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent.parent
SRC_V1 = REPO / "empirical" / "linguistic" / "shared-roots-code-v1"
ATLAS_DIR = REPO / "wen" / "atlas"
INPUTS_PATH = HERE / "INPUTS.json"

MIN_PAIR_COUNT = 20

# 26 classical Chinese particles (folded; matches resolve_wen.py + core classical finals/pronouns)
RAW_PARTICLES = "不与为之乎也于於以凡则及哉可必所故无未焉矣者而若莫非其"


def _import_v1_build_inputs():
    src = str(SRC_V1)
    if src not in sys.path:
        sys.path.insert(0, src)
    import build_inputs as bi  # type: ignore
    return bi


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def atlas_glyph_files() -> list[Path]:
    return sorted((ATLAS_DIR / "glyphs").glob("*.json"))


def load_folded_particles(fold: dict[int, str]) -> frozenset[str]:
    return frozenset(ch for ch in RAW_PARTICLES.translate(fold) if ch.strip())


def build_inputs_manifest() -> dict[str, Any]:
    """Write INPUTS.json pinning the archive/v1-final blobs and v1 dependency hashes."""
    bi = _import_v1_build_inputs()
    v1_inputs = json.loads((SRC_V1 / "INPUTS.json").read_text(encoding="utf-8"))
    manifest = {
        "experiment_id": "compositional-disambiguation-v1",
        "tag": v1_inputs["tag"],
        "tag_commit": v1_inputs["tag_commit"],
        "shared_roots_v1_inputs_sha256": sha256_file(SRC_V1 / "INPUTS.json"),
        "shared_roots_v1_build_inputs_sha256": sha256_file(SRC_V1 / "build_inputs.py"),
        "shared_roots_v1_fold_tsv_sha256": sha256_file(SRC_V1 / "fold.tsv"),
        "min_pair_count": MIN_PAIR_COUNT,
        "raw_particles": RAW_PARTICLES,
        "inputs_count": len(v1_inputs["inputs"]),
        "inputs": v1_inputs["inputs"],
    }
    INPUTS_PATH.write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    return manifest


def extract_spans(
    folded: str,
    break_char: str,
    mask: bytearray | None = None,
) -> list[tuple[str, str, str, str]]:
    """Return list of (a, b, l, r) for every adjacent 2-char span inside runs.

    When ``mask`` is supplied (length == number of Han characters in ``folded``),
    strict 4-character overlap filtering drops a span if ANY non-boundary
    character in ``(l, a, b, r)`` is masked.
    """
    out: list[tuple[str, str, str, str]] = []
    k = 0
    for run in folded.split(break_char):
        n = len(run)
        for i in range(n - 1):
            if mask is not None:
                if mask[k + i] or mask[k + i + 1]:
                    continue
                if i > 0 and mask[k + i - 1]:
                    continue
                if i + 2 < n and mask[k + i + 2]:
                    continue
            l = run[i - 1] if i > 0 else "^"
            r = run[i + 2] if i + 2 < n else "$"
            out.append((run[i], run[i + 1], l, r))
        k += n
    return out


def load_atlas_h1_tables(
    fold: dict[int, str],
    train_unfolded_forms: dict[str, Counter[str]],
) -> dict[str, Any]:
    """Load deterministic Pre-Qin H1 slot and family labels over A_slot.

    A_slot = all folded glyphs in wen/atlas/glyphs/*.json with at least one H1 sense.
    Fold collisions (e.g. 着/著) are broken deterministically by higher unfolded TRAIN
    token count, then lexicographically by unfolded glyph char.
    """
    by_folded: dict[str, list[dict[str, Any]]] = {}
    for path in atlas_glyph_files():
        data = json.loads(path.read_text(encoding="utf-8"))
        for g in data.get("glyphs", []):
            h1s = [s for s in g.get("senses", []) if s.get("era") == "H1"]
            if not h1s:
                continue
            ch = g["char"].translate(fold)
            by_folded.setdefault(ch, []).append(g)

    w_slot: dict[str, str] = {}
    w_fam: dict[str, str] = {}
    chosen_entry: dict[str, str] = {}
    collisions: dict[str, list[str]] = {}

    for ch in sorted(by_folded):
        cands = by_folded[ch]
        if len(cands) > 1:
            collisions[ch] = sorted(g["char"] for g in cands)
        forms_c = train_unfolded_forms.get(ch, Counter())
        chosen = max(
            cands,
            key=lambda g: (forms_c.get(g["char"], 0), g["char"]),
        )
        h1s = [s for s in chosen["senses"] if s.get("era") == "H1"]
        w_slot[ch] = h1s[0]["slot"]
        w_fam[ch] = chosen["family"]
        chosen_entry[ch] = chosen["char"]

    return {
        "a_slot": sorted(w_slot.keys()),
        "w_slot": w_slot,
        "w_fam": w_fam,
        "chosen_entry": chosen_entry,
        "collisions": collisions,
    }


def load_all_data() -> dict[str, Any]:
    """Load corpus splits, selected reversible pairs, instances, and atlas tables."""
    bi = _import_v1_build_inputs()
    if not bi.tag_present():
        raise RuntimeError(f"Required git tag {bi.TAG!r} is missing in {REPO}")

    fold = bi.load_fold()
    particles = load_folded_particles(fold)
    corpus = bi.load_corpus(fold)
    blocks = bi.blocks_of(corpus["READ"])
    train_blocks, tune_blocks = bi.split_blocks(blocks)
    windows = bi.read_windows(corpus["READ"])

    # Unfolded form counts in TRAIN (for fold collision resolution) and folded char counts
    train_unfolded_forms: dict[str, Counter[str]] = {}
    train_char_counts: Counter[str] = Counter()
    train_bigram_counts: Counter[tuple[str, str]] = Counter()

    for folded_blk, raw_blk in train_blocks:
        for fch, rch in zip(folded_blk, raw_blk):
            if fch == bi.BREAK:
                continue
            train_char_counts[fch] += 1
            train_unfolded_forms.setdefault(fch, Counter())[rch] += 1
        for run in folded_blk.split(bi.BREAK):
            for i in range(len(run) - 1):
                train_bigram_counts[(run[i], run[i + 1])] += 1

    atlas = load_atlas_h1_tables(fold, train_unfolded_forms)

    # Extract TRAIN spans and select reversible pairs strictly from TRAIN
    raw_train_spans: list[tuple[str, str, str, str]] = []
    bg_counts: Counter[str] = Counter()
    for folded_blk, _ in train_blocks:
        for a, b, l, r in extract_spans(folded_blk, bi.BREAK, mask=None):
            raw_train_spans.append((a, b, l, r))
            bg_counts[a + b] += 1

    selected_pairs: dict[tuple[str, str], tuple[int, int]] = {}
    for bg, c1 in sorted(bg_counts.items()):
        a, b = bg[0], bg[1]
        if a >= b:
            continue
        c2 = bg_counts.get(b + a, 0)
        if c1 >= MIN_PAIR_COUNT and c2 >= MIN_PAIR_COUNT:
            selected_pairs[(a, b)] = (c1, c2)

    def to_instances(spans: list[tuple[str, str, str, str]]) -> list[tuple[tuple[str, str], int, str, str]]:
        insts: list[tuple[tuple[str, str], int, str, str]] = []
        for a, b, l, r in spans:
            if a == b:
                continue
            if a < b:
                pk, z = (a, b), 1
            else:
                pk, z = (b, a), 0
            if pk in selected_pairs:
                insts.append((pk, z, l, r))
        return insts

    train_insts = to_instances(raw_train_spans)
    train_seen_frames = frozenset((pk, l, r) for pk, _, l, r in train_insts)

    tune_spans: list[tuple[str, str, str, str]] = []
    for folded_blk, _ in tune_blocks:
        tune_spans.extend(extract_spans(folded_blk, bi.BREAK, mask=None))
    tune_insts = to_instances(tune_spans)

    held_out: dict[str, list[tuple[tuple[str, str], int, str, str]]] = {}
    for role in ("H1", "H2", "H3"):
        role_spans: list[tuple[str, str, str, str]] = []
        for _, folded_doc, _ in corpus[role]:
            mask = bi.overlap_mask(folded_doc, windows)
            role_spans.extend(extract_spans(folded_doc, bi.BREAK, mask=mask))
        held_out[role] = to_instances(role_spans)

    return {
        "particles": particles,
        "atlas": atlas,
        "selected_pairs": selected_pairs,
        "train_char_counts": train_char_counts,
        "train_bigram_counts": train_bigram_counts,
        "train_seen_frames": train_seen_frames,
        "splits": {
            "TRAIN": train_insts,
            "TUNE": tune_insts,
            "H1": held_out["H1"],
            "H2": held_out["H2"],
            "H3": held_out["H3"],
        },
    }


def main() -> None:
    if len(sys.argv) < 2 or sys.argv[1] not in ("inputs", "counts"):
        print("Usage: python3 -B build_dataset.py [inputs|counts]", file=sys.stderr)
        sys.exit(2)
    if sys.argv[1] == "inputs":
        m = build_inputs_manifest()
        print(f"Wrote {INPUTS_PATH} ({m['inputs_count']} blobs pinned)")
        return
    data = load_all_data()
    a_set = set(data["atlas"]["a_slot"])
    particles = data["particles"]
    seen = data["train_seen_frames"]
    print(f"A_slot={len(a_set)}, selected_pairs={len(data['selected_pairs'])}, collisions={data['atlas']['collisions']}")
    for name in ("TRAIN", "TUNE", "H1", "H2", "H3"):
        insts = data["splits"][name]
        interior = [x for x in insts if x[2] != "^" and x[3] != "$"]
        int_unseen = [x for x in interior if (x[0], x[2], x[3]) not in seen]
        both_a = [x for x in interior if x[2] in a_set and x[3] in a_set]
        both_a_np = [x for x in both_a if x[2] not in particles and x[3] not in particles]
        print(
            f"{name:5s}: ALL={len(insts):6d}, INT={len(interior):6d}, "
            f"INT_UNSEEN={len(int_unseen):6d}, BOTH_ATLAS={len(both_a):5d}, "
            f"BOTH_ATLAS_NONPART={len(both_a_np):5d}"
        )


if __name__ == "__main__":
    main()
