"""Pure-stdlib local Chinese corpus loader for CP1 (Character Polymorphism).

Loads real local Chinese corpora from the repository checkout across five
register/domain strata without network access or third-party dependencies:
  - classical_philosophy
  - classical_medicine_history
  - classical_poetry_lit
  - modern_formal_alignment
  - vernacular_dialogue

Dual-script hygiene:
  - Preserves raw occurrences for Traditional/Simplified confounder ablations
    (specifically separating raw '干', '乾', and '幹').
  - Provides a canonical Simplified view mapping affected target variants:
    開 -> 开, 別 -> 别, 乾 -> 干, 幹 -> 干.

Rule 2 ('unmapped_yet' / '依然未知') discipline:
  - Enforces min_domain_count = 5. Any (character, domain) stratum with
    count < min_domain_count (including 0-hit strata) is explicitly tagged
    as 'unmapped_yet' / 'insufficient_sample', never 'deadwood'.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import pathlib
import re
import sys
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple

DOMAINS: Tuple[str, ...] = (
    "classical_philosophy",
    "classical_medicine_history",
    "classical_poetry_lit",
    "modern_formal_alignment",
    "vernacular_dialogue",
)

POLYMORPHIC_CHARS: Tuple[str, ...] = ("通", "理", "生", "打", "开", "合", "道")
HOMONYM_CHARS: Tuple[str, ...] = ("花", "白", "干", "别")
TARGET_CHARS: Tuple[str, ...] = POLYMORPHIC_CHARS + HOMONYM_CHARS
BOUNDARY_PROBE_CHARS: Tuple[str, ...] = ("如",)
ALL_TRACKED_CHARS: Tuple[str, ...] = TARGET_CHARS + BOUNDARY_PROBE_CHARS

TRAD_TO_SIMP_TARGET: Dict[str, str] = {
    "開": "开",
    "別": "别",
    "乾": "干",
    "幹": "干",
}
GAN_VARIANTS: Tuple[str, ...] = ("干", "乾", "幹")
MIN_DOMAIN_COUNT: int = 5

_CJK_RE = re.compile(r"[\u4e00-\u9fff]")
_CLAUSE_SPLIT_RE = re.compile(r"[。！？；!?;.\n\r]+")
_CSS_MEDIA_RE = re.compile(r"@media\s+[^{]+\{(?:[^{}]|\{[^{}]*\})*\}", flags=re.S)
_HTML_COMMENT_RE = re.compile(r"<!--.*?-->", flags=re.S)
_REF_TAG_RE = re.compile(r"<ref[^>]*>.*?</ref>", flags=re.S | re.I)
_HTML_TAG_RE = re.compile(r"<[^>]+>")
_WIKI_TEMPLATE_RE = re.compile(r"\{\{[^{}]*\}\}")
_WIKI_LANGCONV_RE = re.compile(r"-\{([^}]+)\}-")
_WIKI_LINK_RE = re.compile(r"\[\[(?:[^|\]]*\|)?([^\]]+)\]\]")
_WIKI_HEADING_RE = re.compile(r"={2,}\s*([^=\n]+?)\s*={2,}")
_WIKI_NAV_RE = re.compile(
    r"(?:姊妹计划|姐妹计划|版本信息|参阅维基百科|維基文庫，自由的圖書館|跳至內容|主選單|移至側邊欄|隱藏|導覽|隨機作品|隨機作者|隨機原本|所有頁面|虚阁网[^\n]*|\[编辑\s*\]|\[編輯\s*\])"
)
_MD_CODE_BLOCK_RE = re.compile(r"```.*?```", flags=re.S)
_MD_INLINE_CODE_RE = re.compile(r"`[^`]*`")
_MD_YAML_FRONTMATTER_RE = re.compile(r"\A---\n.*?\n---\n", flags=re.S)
_MD_LINK_RE = re.compile(r"\[([^\]]+)\]\([^)]+\)")
_URL_RE = re.compile(r"https?://\S+")

# Domain routing sets for multi-domain source folders
_WIKISOURCE_POETRY_LIT = frozenset({
    "詩經__文王.json",
    "詩經__木瓜.json",
    "詩經__蕩.json",
    "病梅館記.json",
    "焚書__卷3.json",
    "訓儉示康.json",
    "退溪先生文集__卷之七.json",
    "栗谷先生全書__卷九.json",
})

_WIKISOURCE_MED_HIST = frozenset({
    "傷寒論.json",
    "難經本義__卷下.json",
    "黃帝內經__素問第一卷.json",
    "黃帝內經__素問第十九卷.json",
    "黃帝內經__靈樞第十卷.json",
    "讀通鑒論__卷01.json",
    "鹽鐵論__卷一.json",
    "封建論_(柳宗元).json",
    "日知錄集釋__13.json",
    "管子__第80篇輕重甲.json",
})

_CLASSICAL_MED_HIST_FILES = frozenset({
    "P06.txt",
    "P07.txt",
    "V4DA002.txt",
    "LS07.txt",
    "LS08.txt",
    "V3M04.txt",
    "V3Q02.txt",
    "春秋左氏傳__宣公.json",
})

_CLASSICAL_POETRY_LIT_FILES = frozenset({
    "V7AE01.txt",
    "XS07.txt",
    "DS05.txt",
    "DS06.txt",
    "R5DY001.txt",
    "R5DY002.txt",
    "V3D06.txt",
    "XS04.txt",
    "莊子__天下.json",
})


@dataclass(frozen=True)
class CorpusDocument:
    """Single cleaned corpus document with both raw and canonical CJK views."""

    rel_path: str
    domain: str
    source_group: str
    raw_text: str
    canonical_text: str
    cjk_count: int


def probe_environment() -> Dict[str, object]:
    """Probe Python runtime and third-party ML/numeric package availability."""
    checked = ("numpy", "torch", "transformers", "sklearn", "scipy")
    pkg_status = {
        name: ("installed" if importlib.util.find_spec(name) is not None else "absent")
        for name in checked
    }
    return {
        "python_version": sys.version.split()[0],
        "python_executable_basename": pathlib.Path(sys.executable).name,
        "optimize_flag": int(sys.flags.optimize),
        "stdlib_only_verified": all(v == "absent" for v in pkg_status.values()),
        "third_party_packages": pkg_status,
    }


def is_cjk(ch: str) -> bool:
    """Return True if ch is a CJK Unified Ideograph."""
    return "\u4e00" <= ch <= "\u9fff"


def count_cjk(text: str) -> int:
    """Count CJK Unified Ideographs in text."""
    return len(_CJK_RE.findall(text))


def canonicalize_targets(text: str) -> str:
    """Map Traditional variants of target characters to canonical Simplified forms."""
    out = text
    for trad, simp in TRAD_TO_SIMP_TARGET.items():
        if trad in out:
            out = out.replace(trad, simp)
    return out


def clean_mediawiki(text: str) -> str:
    """Strip MediaWiki templates, links, HTML/ref tags, and section chrome."""
    cleaned = _HTML_COMMENT_RE.sub("", text)
    cleaned = _REF_TAG_RE.sub("", cleaned)
    cleaned = _HTML_TAG_RE.sub("", cleaned)
    for _ in range(8):
        updated = _WIKI_TEMPLATE_RE.sub("", cleaned)
        if updated == cleaned:
            break
        cleaned = updated
    cleaned = _WIKI_LANGCONV_RE.sub(lambda m: m.group(1).split(";")[0].split(":")[-1], cleaned)
    cleaned = _WIKI_LINK_RE.sub(r"\1", cleaned)
    cleaned = _WIKI_HEADING_RE.sub(r"\1", cleaned)
    cleaned = _WIKI_NAV_RE.sub(" ", cleaned)
    return cleaned.strip()


def clean_scraped_text(text: str) -> str:
    """Strip occasional CSS/Wikisource chrome from plain-text classical dumps."""
    cleaned = _CSS_MEDIA_RE.sub(" ", text)
    cleaned = _HTML_TAG_RE.sub(" ", cleaned)
    cleaned = _WIKI_LANGCONV_RE.sub(lambda m: m.group(1).split(";")[0].split(":")[-1], cleaned)
    cleaned = _WIKI_LINK_RE.sub(r"\1", cleaned)
    cleaned = _WIKI_NAV_RE.sub(" ", cleaned)
    return cleaned.strip()


def clean_markdown(text: str) -> str:
    """Strip YAML frontmatter, fenced/inline code, and URLs from Markdown."""
    cleaned = _MD_YAML_FRONTMATTER_RE.sub("", text)
    cleaned = _MD_CODE_BLOCK_RE.sub(" ", cleaned)
    cleaned = _MD_INLINE_CODE_RE.sub(" ", cleaned)
    cleaned = _MD_LINK_RE.sub(r"\1", cleaned)
    cleaned = _URL_RE.sub(" ", cleaned)
    cleaned = _HTML_TAG_RE.sub(" ", cleaned)
    return cleaned.strip()


def extract_cjk_clauses(text: str) -> List[str]:
    """Split text on clause/sentence punctuation and retain pure CJK character runs."""
    clauses: List[str] = []
    for raw_clause in _CLAUSE_SPLIT_RE.split(text):
        cjk_only = "".join(ch for ch in raw_clause if is_cjk(ch))
        if cjk_only:
            clauses.append(cjk_only)
    return clauses


def _extract_mediawiki_json(path: pathlib.Path) -> str:
    data = json.loads(path.read_text(encoding="utf-8"))
    parts: List[str] = []
    if "query" in data and isinstance(data["query"], dict) and "pages" in data["query"]:
        pages = data["query"]["pages"]
        page_iter = pages.values() if isinstance(pages, dict) else pages
        for page in page_iter:
            if not isinstance(page, dict):
                continue
            for rev in page.get("revisions", []):
                if not isinstance(rev, dict):
                    continue
                slots_main = rev.get("slots", {}).get("main", {}) if isinstance(rev.get("slots"), dict) else {}
                raw = slots_main.get("content") or slots_main.get("*") or rev.get("*") or ""
                if raw:
                    parts.append(clean_mediawiki(str(raw)))
    elif "revisions" in data and isinstance(data["revisions"], list):
        for rev in data["revisions"]:
            if not isinstance(rev, dict):
                continue
            slots_main = rev.get("slots", {}).get("main", {}) if isinstance(rev.get("slots"), dict) else {}
            raw = slots_main.get("content") or slots_main.get("*") or rev.get("*") or ""
            if raw:
                parts.append(clean_mediawiki(str(raw)))
    return "\n".join(parts)


def _make_doc(rel_path: str, domain: str, source_group: str, raw_text: str) -> CorpusDocument:
    canon = canonicalize_targets(raw_text)
    return CorpusDocument(
        rel_path=rel_path,
        domain=domain,
        source_group=source_group,
        raw_text=raw_text,
        canonical_text=canon,
        cjk_count=count_cjk(raw_text),
    )


def _route_wikisource(filename: str) -> str:
    if filename in _WIKISOURCE_POETRY_LIT:
        return "classical_poetry_lit"
    if (
        filename in _WIKISOURCE_MED_HIST
        or filename.startswith("史記__")
        or filename.startswith("漢書__")
    ):
        return "classical_medicine_history"
    return "classical_philosophy"


def load_local_corpus(
    corpus_root: pathlib.Path,
    min_domain_count: int = MIN_DOMAIN_COUNT,
) -> Tuple[List[CorpusDocument], Dict[str, object]]:
    """Load all local Chinese corpus documents and compute Rule-2-compliant counts."""
    root = pathlib.Path(corpus_root).resolve()
    if not root.is_dir():
        raise FileNotFoundError(f"Corpus root directory not found: {corpus_root}")

    docs: List[CorpusDocument] = []

    def rel(p: pathlib.Path) -> str:
        return p.resolve().relative_to(root).as_posix()

    # 1. sources/world-traditions-texts/zh.wikisource.org/*.json
    ws_dir = root / "sources" / "world-traditions-texts" / "zh.wikisource.org"
    if ws_dir.is_dir():
        for path in sorted(ws_dir.glob("*.json")):
            txt = _extract_mediawiki_json(path)
            if count_cjk(txt) > 0:
                docs.append(_make_doc(rel(path), _route_wikisource(path.name), "zh_wikisource", txt))

    # 2. sources/zhou-texts/*.json
    zhou_dir = root / "sources" / "zhou-texts"
    if zhou_dir.is_dir():
        for path in sorted(zhou_dir.glob("*.json")):
            if path.name == "PROVENANCE.json":
                continue
            txt = _extract_mediawiki_json(path)
            if count_cjk(txt) > 0:
                docs.append(_make_doc(rel(path), "classical_medicine_history", "zhou_texts", txt))

    # 3. sources/wang-yangming/*.json and sources/daxue/*.json
    for sub, group in (("wang-yangming", "wang_yangming"), ("daxue", "daxue")):
        sdir = root / "sources" / sub
        if sdir.is_dir():
            for path in sorted(sdir.glob("*.json")):
                if path.name == "PROVENANCE.json":
                    continue
                txt = _extract_mediawiki_json(path)
                if count_cjk(txt) > 0:
                    docs.append(_make_doc(rel(path), "classical_philosophy", group, txt))

    # 4. sources/zhouyi-yizhuan/
    zy_dir = root / "sources" / "zhouyi-yizhuan"
    if zy_dir.is_dir():
        for path in sorted(zy_dir.rglob("*.json")):
            if path.name == "PROVENANCE.json":
                continue
            txt = _extract_mediawiki_json(path)
            if count_cjk(txt) > 0:
                docs.append(_make_doc(rel(path), "classical_philosophy", "zhouyi_yizhuan", txt))

    # 5. sources/chinese-classical-texts/
    cct_dir = root / "sources" / "chinese-classical-texts"
    if cct_dir.is_dir():
        for path in sorted(cct_dir.rglob("*")):
            if not path.is_file() or path.name in {"PROVENANCE.json", "README.md"}:
                continue
            if path.suffix == ".json":
                txt = _extract_mediawiki_json(path)
            elif path.suffix == ".txt":
                txt = clean_scraped_text(path.read_text(encoding="utf-8", errors="ignore"))
            else:
                continue
            if count_cjk(txt) == 0:
                continue
            if path.name in _CLASSICAL_MED_HIST_FILES:
                dom = "classical_medicine_history"
            elif path.name in _CLASSICAL_POETRY_LIT_FILES:
                dom = "classical_poetry_lit"
            else:
                dom = "classical_philosophy"
            docs.append(_make_doc(rel(path), dom, "chinese_classical_texts", txt))

    # 6. sources/civilization-thought-v1.0/evidence/additions/
    add_dir = root / "sources" / "civilization-thought-v1.0" / "evidence" / "additions"
    if add_dir.is_dir():
        for path in sorted(add_dir.rglob("*.txt")):
            txt = clean_scraped_text(path.read_text(encoding="utf-8", errors="ignore"))
            if count_cjk(txt) == 0:
                continue
            subname = path.parent.name
            if subname == "zhuang":
                dom = "classical_poetry_lit"
            elif subname in {"bing", "fa"}:
                dom = "classical_medicine_history"
            else:
                dom = "classical_philosophy"
            docs.append(_make_doc(rel(path), dom, "civilization_thought_additions", txt))

    # 7. sources/wenli-shengsheng-v0.4/research/corpus/corpus.json
    wenli_path = root / "sources" / "wenli-shengsheng-v0.4" / "research" / "corpus" / "corpus.json"
    if wenli_path.is_file():
        wdata = json.loads(wenli_path.read_text(encoding="utf-8"))
        wtxt = "\n".join(str(u.get("text", "")) for u in wdata.get("units", []) if isinstance(u, dict))
        if count_cjk(wtxt) > 0:
            docs.append(_make_doc(rel(wenli_path), "classical_philosophy", "wenli_shengsheng", wtxt))

    # 8. experiments/cgg-empirical-falsification/bf1_nl_corpus.json
    bf1_path = root / "experiments" / "cgg-empirical-falsification" / "bf1_nl_corpus.json"
    if bf1_path.is_file():
        bdata = json.loads(bf1_path.read_text(encoding="utf-8"))
        grouped: Dict[str, List[str]] = {
            "classical_philosophy": [],
            "vernacular_dialogue": [],
            "modern_formal_alignment": [],
        }
        for passage in bdata.get("passages", []):
            if not isinstance(passage, dict):
                continue
            raw_p = str(passage.get("raw_text", ""))
            cat = str(passage.get("category", ""))
            if cat == "classical_chinese":
                grouped["classical_philosophy"].append(raw_p)
            elif cat == "real_dialogue":
                grouped["vernacular_dialogue"].append(raw_p)
            else:
                grouped["modern_formal_alignment"].append(raw_p)
        base_rel = rel(bf1_path)
        for dom, segs in grouped.items():
            joined = "\n".join(segs)
            if count_cjk(joined) > 0:
                docs.append(_make_doc(f"{base_rel}#{dom}", dom, "bf1_nl_corpus", joined))

    # 9. experiments/formal-chinese-contract/eval/unseen_16_corpus.json
    u16_path = root / "experiments" / "formal-chinese-contract" / "eval" / "unseen_16_corpus.json"
    if u16_path.is_file():
        udata = json.loads(u16_path.read_text(encoding="utf-8"))
        grouped_u: Dict[str, List[str]] = {
            "classical_philosophy": [],
            "modern_formal_alignment": [],
        }
        for passage in udata.get("passages", []):
            if not isinstance(passage, dict):
                continue
            raw_p = str(passage.get("raw_text", ""))
            grp = str(passage.get("group", ""))
            if grp == "classical_chinese_unseen":
                grouped_u["classical_philosophy"].append(raw_p)
            else:
                grouped_u["modern_formal_alignment"].append(raw_p)
        base_rel = rel(u16_path)
        for dom, segs in grouped_u.items():
            joined = "\n".join(segs)
            if count_cjk(joined) > 0:
                docs.append(_make_doc(f"{base_rel}#{dom}", dom, "unseen_16_corpus", joined))

    # 10. theories/becoming/*.zh.md & daoli/*.zh.md & topics/*.zh.md & papers/*/*-zh.md & sources/08-jian-wen-language
    becoming_dir = root / "theories" / "becoming"
    if becoming_dir.is_dir():
        for subdir in (becoming_dir, becoming_dir / "daoli", becoming_dir / "topics"):
            if not subdir.is_dir():
                continue
            for path in sorted(subdir.glob("*.zh.md")):
                # Exclude CP1's own placement doc to prevent self-ingestion / metric drift
                if path.name.startswith("CHARACTER-POLYMORPHISM"):
                    continue
                txt = clean_markdown(path.read_text(encoding="utf-8", errors="ignore"))
                if count_cjk(txt) >= 50:
                    docs.append(_make_doc(rel(path), "modern_formal_alignment", "theories_becoming_zh", txt))

    papers_dir = root / "papers"
    if papers_dir.is_dir():
        for path in sorted(papers_dir.glob("*/*-zh.md")):
            txt = clean_markdown(path.read_text(encoding="utf-8", errors="ignore"))
            if count_cjk(txt) >= 50:
                docs.append(_make_doc(rel(path), "modern_formal_alignment", "papers_zh", txt))

    jw_dir = root / "sources" / "08-jian-wen-language"
    if jw_dir.is_dir():
        for path in sorted(jw_dir.rglob("*.md")):
            txt = clean_markdown(path.read_text(encoding="utf-8", errors="ignore"))
            if count_cjk(txt) >= 50:
                docs.append(_make_doc(rel(path), "modern_formal_alignment", "jian_wen_language", txt))

    # 11. Vernacular / dialogue sources: sources/02-wamotopia, sources/15-codex-theory-conversations
    wamo_dir = root / "sources" / "02-wamotopia"
    if wamo_dir.is_dir():
        for path in sorted(wamo_dir.rglob("*")):
            if path.is_file() and path.suffix in {".md", ".txt"}:
                txt = clean_markdown(path.read_text(encoding="utf-8", errors="ignore"))
                if count_cjk(txt) >= 50:
                    docs.append(_make_doc(rel(path), "vernacular_dialogue", "wamotopia", txt))

    conv_dir = root / "sources" / "15-codex-theory-conversations"
    if conv_dir.is_dir():
        for path in sorted(conv_dir.rglob("*.md")):
            txt = clean_markdown(path.read_text(encoding="utf-8", errors="ignore"))
            if count_cjk(txt) >= 50:
                docs.append(_make_doc(rel(path), "vernacular_dialogue", "codex_conversations", txt))

    summary = summarize_corpus(docs, min_domain_count=min_domain_count)
    return docs, summary


def summarize_corpus(
    docs: Sequence[CorpusDocument],
    min_domain_count: int = MIN_DOMAIN_COUNT,
) -> Dict[str, object]:
    """Compute exact file, CJK, per-(char, domain), Rule-2 unmapped_yet, and 干/乾/幹 counts."""
    domain_stats: Dict[str, Dict[str, int]] = {
        dom: {"documents": 0, "cjk_chars": 0} for dom in DOMAINS
    }
    source_group_stats: Dict[str, Dict[str, int]] = {}
    canonical_counts: Dict[str, Dict[str, int]] = {
        ch: {dom: 0 for dom in DOMAINS} for ch in ALL_TRACKED_CHARS
    }
    raw_counts: Dict[str, Dict[str, int]] = {
        ch: {dom: 0 for dom in DOMAINS}
        for ch in list(ALL_TRACKED_CHARS) + list(TRAD_TO_SIMP_TARGET.keys())
    }

    for doc in docs:
        domain_stats[doc.domain]["documents"] += 1
        domain_stats[doc.domain]["cjk_chars"] += doc.cjk_count
        if doc.source_group not in source_group_stats:
            source_group_stats[doc.source_group] = {"documents": 0, "cjk_chars": 0}
        source_group_stats[doc.source_group]["documents"] += 1
        source_group_stats[doc.source_group]["cjk_chars"] += doc.cjk_count

        for ch in ALL_TRACKED_CHARS:
            canonical_counts[ch][doc.domain] += doc.canonical_text.count(ch)
        for ch in raw_counts:
            raw_counts[ch][doc.domain] += doc.raw_text.count(ch)

    stratum_status: Dict[str, Dict[str, Dict[str, object]]] = {}
    unmapped_yet_strata: List[Dict[str, object]] = []
    for ch in ALL_TRACKED_CHARS:
        stratum_status[ch] = {}
        for dom in DOMAINS:
            cnt = canonical_counts[ch][dom]
            if cnt < min_domain_count:
                status = "unmapped_yet"
                note = (
                    "依然未知 (0 hits in local corpus stratum; Rule 2 prohibits deadwood inference)"
                    if cnt == 0
                    else f"insufficient_sample / unmapped_yet (count={cnt} < min_domain_count={min_domain_count})"
                )
                unmapped_yet_strata.append({
                    "char": ch,
                    "domain": dom,
                    "count": cnt,
                    "status": status,
                    "rule2_note": note,
                })
            else:
                status = "eligible"
                note = "meets min_domain_count"
            stratum_status[ch][dom] = {
                "canonical_count": cnt,
                "status": status,
                "note": note,
            }

    gan_ablation_counts = {
        dom: {
            "raw_干": raw_counts["干"][dom],
            "raw_乾": raw_counts["乾"][dom],
            "raw_幹": raw_counts["幹"][dom],
            "canonical_干_merged": canonical_counts["干"][dom],
        }
        for dom in DOMAINS
    }

    return {
        "total_documents": len(docs),
        "total_cjk_chars": sum(d.cjk_count for d in docs),
        "min_domain_count": min_domain_count,
        "domains": domain_stats,
        "source_groups": dict(sorted(source_group_stats.items())),
        "canonical_counts": canonical_counts,
        "raw_counts": raw_counts,
        "stratum_status": stratum_status,
        "unmapped_yet_strata": unmapped_yet_strata,
        "gan_variant_counts": gan_ablation_counts,
        "trad_to_simp_mapping": dict(TRAD_TO_SIMP_TARGET),
    }


def _parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Inspect local Chinese corpora for CP1.")
    parser.add_argument(
        "--corpus-root",
        default=".",
        help="Path to repository root (default: current working directory).",
    )
    parser.add_argument(
        "--min-domain-count",
        type=int,
        default=MIN_DOMAIN_COUNT,
        help="Minimum occurrences per (char, domain) stratum (default: 5).",
    )
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = _parse_args(argv)
    env = probe_environment()
    _, summary = load_local_corpus(
        pathlib.Path(args.corpus_root),
        min_domain_count=args.min_domain_count,
    )
    print(json.dumps({"environment": env, "corpus_summary": summary}, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
