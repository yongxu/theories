"""Locate [`name`](relative/file.lean#L12) in the cited formal/Dao source.

Only single-line inline links and ordinary, line-oriented Lean declarations are
in scope. A unique full name or dotted suffix identifies a source line, without
checking elaboration, the statement's meaning, or its continuity across edits.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from mirror import second_checker as lean  # noqa: E402


# Match a whole link before its inner code span. Skip escapes, images, comments
# and literal examples while retaining the bracket's original character offset.
_INLINE = re.compile(
    r"\\.|!\[|<!--|(?P<ticks>`+)|"
    r"\[`(?P<label>[^`]*)`\]\((?P<path>[^()]*?\.lean)#L(?P<line>[0-9]+)\)"
)
_FENCE = re.compile(r"^\s*(?:>\s*)*(`{3,}|~{3,})(.*)$")


def _links(text: str):
    fence = ticks = ""
    comment = False
    for number, line in enumerate(text.split("\n"), 1):
        mark = _FENCE.match(line)
        if fence:
            if mark and mark[1].startswith(fence) and not mark[2].strip():
                fence = ""
            continue
        if mark and not comment:
            fence, ticks = mark[1], ""
            continue
        if not line.strip():
            ticks = ""
        if line.startswith(("    ", "\t")):
            continue
        pos = 0
        while pos < len(line):
            if comment:
                end = line.find("-->", pos)
                if end < 0:
                    break
                pos, comment = end + 3, False
                continue
            token = _INLINE.search(line, pos)
            if not token:
                break
            pos = token.end()
            if token["ticks"]:
                if not ticks or ticks == token[0]:
                    ticks = "" if ticks else token[0]
            elif not ticks and token[0] == "<!--":
                comment = True
            elif not ticks and token["label"] is not None:
                yield number, token


def _read(root: Path, relative: Path) -> str:
    path = root / relative
    if (relative.is_absolute() or ".." in relative.parts
            or path.resolve(strict=True) != path or not path.is_file()):
        raise ValueError(f"需要仓库内的普通文件，{relative}")
    text = path.read_text(encoding="utf-8")
    if "\x00" in text or "\ufffd" in text:
        raise ValueError(f"文本含损坏字符，{relative}")
    return text


def _source(document: Path, raw: str) -> Path | None:
    # Only leading '..' components may ascend. Never simplify a symlink/.. pair.
    path = Path(raw)
    if path.is_absolute() or not re.fullmatch(r"[\w./-]+", raw):
        return None
    base = document.parent
    for i, part in enumerate(path.parts):
        if part != "..":
            relative = base.joinpath(*path.parts[i:])
            if ".." not in relative.parts and relative.is_relative_to("formal/Dao"):
                return relative
            break
        if base == Path("."):
            break
        base = base.parent
    return None


def declarations(text: str) -> list[tuple[str, int]]:
    """Return (qualified name, 1-based start line), retaining duplicate names.

    Only the declaration opening is read, even for structures. Sections add no
    prefix. Unsupported scopes or declaration syntax raise ValueError.
    """
    scopes = []
    found = []
    for number, raw in enumerate(lean._lean_code_lines(text), 1):
        line = raw.strip()
        if "«" in line or "»" in line or "`(" in line:
            raise ValueError("不支持带引号的标识符或语法引用")
        if scope := lean._LEAN_SCOPE_RE.fullmatch(line):
            kind, name = scope.groups()
            if (kind == "namespace" and not name) or (name and not re.fullmatch(lean._LEAN_NAME, name)):
                raise ValueError("无法识别作用域")
            parts = (name or "").split(".")
            if kind == "end":
                for part in reversed(parts):
                    if not scopes or scopes.pop()[0] != part:
                        raise ValueError("作用域不匹配")
            else:
                scopes.extend((part, kind == "namespace") for part in parts)
        elif decl := lean._DECL_HEADER_RE.match(line):
            name = decl[1]
            if name.startswith("_root_."):
                name = name.removeprefix("_root_.")
            else:
                prefix = [part for part, namespace in scopes if namespace]
                name = ".".join([*prefix, name])
            found.append((name, number))
            line = line[decl.end():]
        if re.search(r"\b(?:theorem|lemma|def|abbrev|structure|inductive|class)\b", line):
            raise ValueError("不支持的声明写法")
    return found


def inspect_links(root: Path, document: Path) -> list[dict]:
    """Inspect one repository-relative Markdown file, in source order."""
    if not root.is_absolute() or document.suffix.lower() != ".md":
        raise ValueError("需要仓库绝对路径和相对 Markdown 文件名")
    root = root.resolve(strict=True)
    rows = []
    sources = {}
    for number, token in _links(_read(root, document)):
        label = token["label"]
        path = _source(document, token["path"])
        cited = int(token["line"])
        row = dict(doc=document.as_posix(), line=number, column=token.start() + 1,
                   label=label, path=path.as_posix() if path else None, cited=cited,
                   target=None, status="unknown")
        rows.append(row)
        if path is None:
            row["reason"] = "需要仓库内 formal/Dao 下的相对路径"
        elif not cited:
            row["reason"] = "行号须从 1 起"
        elif label.lower().endswith(".lean") or not re.fullmatch(lean._LEAN_NAME, label):
            row["reason"] = "标签须为单个 Lean 声明名"
        else:
            if path not in sources:
                try:
                    sources[path] = declarations(_read(root, path))
                except (OSError, ValueError, RuntimeError):
                    sources[path] = None
            if sources[path] is None:
                row["reason"] = "原文件不可读或无法可靠辨认声明"
                continue
            matches = [n for name, n in sources[path] if name == label or name.endswith("." + label)]
            if len(matches) == 1:
                same = matches[0] == cited
                row.update(status="same" if same else "moved", target=matches[0],
                           reason="原行唯一匹配" if same else "唯一匹配在原文件的另一行")
            else:
                row["reason"] = "原文件内有多个匹配" if matches else "原文件内未找到匹配"
    return rows


def main(args=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("documents", type=Path, nargs="+")
    rows = []
    for document in parser.parse_args(args).documents:
        try:
            found = inspect_links(ROOT, document)
        except (OSError, ValueError, RuntimeError) as exc:
            parser.error(f"{document} — {exc}")
        if not found:
            print(f"{document} 未找到适用的链接", file=sys.stderr)
        rows.extend(found)
    if not rows:
        parser.error("没有可检查的链接")
    print(json.dumps(rows, ensure_ascii=False, indent=2))
    return int(any(row["status"] != "same" for row in rows))


if __name__ == "__main__":
    sys.exit(main())
