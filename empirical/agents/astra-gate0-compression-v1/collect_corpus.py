#!/usr/bin/env python3
"""Collect N=24 real public external data streams (6 domains x 4 streams).

Strictly disjoint from q11-real-oss-v1 repos. Pure Python 3 stdlib only.
Zero bare `assert` statements; zero float literals or `float()` calls.
Slices each stream into:
  D_vis  = raw[0:8192]      (8,192 bytes, visible to producers & reviewers)
  gap    = raw[8192:12288]  (4,096 bytes, discarded)
  D_seal = raw[12288:28672] (16,384 bytes, sealed for mechanical scoring only)
"""

from __future__ import annotations

from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
import urllib.error
import urllib.request

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
BLOCKS_DIR = HERE / "blocks"
CORPUS_PATH = HERE / "corpus.json"

VIS_LEN = 8192
GAP_LEN = 4096
SEAL_LEN = 16384
MIN_RAW_LEN = VIS_LEN + GAP_LEN + SEAL_LEN
PREVIEW_LEN = 1024
USER_AGENT = "theories-astra-gate0-collector/1.0 (research archive)"

# 6 distinct domains, each with candidate public URLs (selects first 4 valid per domain).
# All GitHub repos below are strictly disjoint from q11-real-oss-v1.
DOMAIN_CANDIDATES: list[tuple[str, str, list[str]]] = [
    (
        "rfc_text",
        "Structured ASCII internet technical specification prose",
        [
            "https://www.rfc-editor.org/rfc/rfc9110.txt",
            "https://www.rfc-editor.org/rfc/rfc9111.txt",
            "https://www.rfc-editor.org/rfc/rfc9114.txt",
            "https://www.rfc-editor.org/rfc/rfc9000.txt",
            "https://www.rfc-editor.org/rfc/rfc8446.txt",
            "https://www.rfc-editor.org/rfc/rfc7540.txt",
        ],
    ),
    (
        "json_metadata",
        "Real-world nested JSON package release metadata record",
        [
            "https://pypi.org/pypi/numpy/json",
            "https://pypi.org/pypi/scipy/json",
            "https://pypi.org/pypi/pandas/json",
            "https://pypi.org/pypi/pytest/json",
            "https://pypi.org/pypi/sphinx/json",
            "https://pypi.org/pypi/torch/json",
        ],
    ),
    (
        "c_source",
        "Production systems C source code with headers and comments",
        [
            "https://raw.githubusercontent.com/sqlite/sqlite/master/src/btree.c",
            "https://raw.githubusercontent.com/sqlite/sqlite/master/src/vdbe.c",
            "https://raw.githubusercontent.com/redis/redis/unstable/src/server.c",
            "https://raw.githubusercontent.com/git/git/master/builtin/log.c",
            "https://raw.githubusercontent.com/nginx/nginx/master/src/core/ngx_string.c",
            "https://raw.githubusercontent.com/madler/zlib/develop/deflate.c",
        ],
    ),
    (
        "go_source",
        "Production Go standard library or compiler source code",
        [
            "https://raw.githubusercontent.com/golang/go/master/src/net/http/server.go",
            "https://raw.githubusercontent.com/golang/go/master/src/encoding/json/decode.go",
            "https://raw.githubusercontent.com/golang/go/master/src/crypto/tls/conn.go",
            "https://raw.githubusercontent.com/golang/go/master/src/fmt/print.go",
            "https://raw.githubusercontent.com/golang/go/master/src/strconv/atof.go",
            "https://raw.githubusercontent.com/golang/go/master/src/regexp/regexp.go",
        ],
    ),
    (
        "tabular_csv",
        "Real-world tabular CSV dataset with headers and numeric/text columns",
        [
            "https://raw.githubusercontent.com/vega/vega-datasets/main/data/airports.csv",
            "https://raw.githubusercontent.com/vega/vega-datasets/main/data/seattle-weather.csv",
            "https://raw.githubusercontent.com/vega/vega-datasets/main/data/zipcodes.csv",
            "https://raw.githubusercontent.com/mwaskom/seaborn-data/master/diamonds.csv",
            "https://raw.githubusercontent.com/mwaskom/seaborn-data/master/taxis.csv",
            "https://raw.githubusercontent.com/datasets/world-cities/main/data/world-cities.csv",
        ],
    ),
    (
        "markup_or_prose",
        "Public-domain English literary prose or structured XML/HTML markup",
        [
            "https://www.gutenberg.org/cache/epub/1342/pg1342.txt",
            "https://www.gutenberg.org/cache/epub/84/pg84.txt",
            "https://www.gutenberg.org/cache/epub/11/pg11.txt",
            "https://www.gutenberg.org/cache/epub/1661/pg1661.txt",
            "https://raw.githubusercontent.com/w3c/html/main/index.html",
            "https://www.gutenberg.org/cache/epub/2701/pg2701.txt",
        ],
    ),
]


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _fetch_url(url: str, timeout_s: int = 20) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout_s) as resp:
        return resp.read(MIN_RAW_LEN + 65536)


def _compute_vis_stats(vis: bytes) -> dict[str, object]:
    counts = Counter(vis)
    printable = sum(1 for b in vis if (32 <= b <= 126) or b in (9, 10, 13))
    ratio = Fraction(printable, len(vis))
    top_bytes = [
        {"byte": int(b), "count": int(cnt)}
        for b, cnt in counts.most_common(8)
    ]
    return {
        "total_bytes": len(vis),
        "unique_bytes": len(counts),
        "printable_ascii_ratio": f"{ratio.numerator}/{ratio.denominator}",
        "newline_count": vis.count(b"\n"),
        "null_byte_count": vis.count(b"\x00"),
        "top_bytes": top_bytes,
    }


def _make_preview(vis: bytes) -> tuple[str, str]:
    head = vis[:PREVIEW_LEN]
    try:
        text = head.decode("utf-8")
        return ("utf8_text", text)
    except UnicodeDecodeError:
        return ("hex", head.hex())


def main() -> int:
    BLOCKS_DIR.mkdir(parents=True, exist_ok=True)
    # Remove any old .bin files before collecting fresh corpus.
    for old in BLOCKS_DIR.glob("*.bin"):
        old.unlink()

    fetched_at = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    items: list[dict[str, object]] = []
    seen_raw_hashes: set[str] = set()
    seen_seal_hashes: set[str] = set()
    idx = 0

    for domain, description, urls in DOMAIN_CANDIDATES:
        collected_in_domain = 0
        for url in urls:
            if collected_in_domain >= 4:
                break
            try:
                raw = _fetch_url(url)
            except (urllib.error.URLError, TimeoutError, OSError) as exc:
                print(f"[skip] {domain} {url}: {exc}", file=sys.stderr)
                continue
            if len(raw) < MIN_RAW_LEN:
                print(f"[skip] {domain} {url}: too short ({len(raw)} < {MIN_RAW_LEN})", file=sys.stderr)
                continue
            raw_sha = _sha256_bytes(raw)
            vis = raw[:VIS_LEN]
            seal = raw[VIS_LEN + GAP_LEN : VIS_LEN + GAP_LEN + SEAL_LEN]
            vis_sha = _sha256_bytes(vis)
            seal_sha = _sha256_bytes(seal)
            if vis_sha == seal_sha:
                print(f"[skip] {domain} {url}: vis == seal", file=sys.stderr)
                continue
            if len(set(vis)) < 8 or len(set(seal)) < 8:
                print(f"[skip] {domain} {url}: low byte diversity", file=sys.stderr)
                continue
            if raw_sha in seen_raw_hashes or seal_sha in seen_seal_hashes:
                print(f"[skip] {domain} {url}: duplicate hash", file=sys.stderr)
                continue

            idx += 1
            collected_in_domain += 1
            seen_raw_hashes.add(raw_sha)
            seen_seal_hashes.add(seal_sha)

            item_id = f"S{idx:02d}"
            vis_path = BLOCKS_DIR / f"{item_id}_vis.bin"
            seal_path = BLOCKS_DIR / f"{item_id}_seal.bin"
            vis_path.write_bytes(vis)
            seal_path.write_bytes(seal)

            preview_mode, preview_content = _make_preview(vis)
            items.append(
                {
                    "id": item_id,
                    "domain": domain,
                    "description": description,
                    "vis_bytes": VIS_LEN,
                    "seal_bytes": SEAL_LEN,
                    "vis_stats": _compute_vis_stats(vis),
                    "preview_mode": preview_mode,
                    "vis_preview": preview_content,
                    "vis_rel_path": f"blocks/{item_id}_vis.bin",
                    "seal_rel_path": f"blocks/{item_id}_seal.bin",
                    "provenance": {
                        "source_url": url,
                        "fetched_at_utc": fetched_at,
                        "raw_bytes_read": len(raw),
                        "raw_sha256": raw_sha,
                        "vis_sha256": vis_sha,
                        "seal_sha256": seal_sha,
                    },
                }
            )
            print(f"[ok] {item_id} {domain} {len(raw)}B vis_uniq={len(set(vis))} seal_uniq={len(set(seal))}")

        if collected_in_domain < 4:
            print(f"[FAIL] domain {domain} only collected {collected_in_domain}/4 streams", file=sys.stderr)
            return 1

    corpus = {
        "schema": "astra-gate0-compression-corpus/v1",
        "created_at_utc": fetched_at,
        "slice_spec": {
            "vis_bytes": VIS_LEN,
            "gap_bytes": GAP_LEN,
            "seal_bytes": SEAL_LEN,
        },
        "total_streams": len(items),
        "domains": [d for d, _, _ in DOMAIN_CANDIDATES],
        "items": items,
    }
    CORPUS_PATH.write_text(
        json.dumps(corpus, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"[DONE] Wrote {len(items)} streams to {CORPUS_PATH.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
