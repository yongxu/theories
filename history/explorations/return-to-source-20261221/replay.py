"""Reconstruct old citations. No input outside the snapshots in PLAN.zh.md."""
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import posixpath
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PLAN = (HERE / "PLAN.zh.md").read_bytes()
if hashlib.sha256(PLAN).hexdigest() != (HERE / "PLAN.sha256").read_text().split()[0]:
    raise ValueError("PLAN.zh.md changed")
REVS = re.findall(r"\b[a-f0-9]{40}\b", PLAN.decode())
IDENT = r"[A-Za-z][A-Za-z0-9_-]*"
LINK = re.compile(r"(?<!!)\[([^\[\]]*)\]\(([^():#\s]+\.md)#(" + IDENT + r")\)")
ANCHOR = re.compile(r'^[ \t]*<a id="(' + IDENT + r')"></a>[ \t]*\r?$', re.M)
TITLE = re.compile(r"^ {0,3}#{1,6}[ \t]+(.+)$", re.M)
WIDTH = 96


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data, cwd=ROOT)


def references(rev):
    paths = git("ls-tree", "--name-only", "-rz", rev, "docs/design", "docs/README.md")
    docs = sorted(p.decode() for p in paths.split(b"\0") if p.endswith(b".md"))
    batch = "".join(f"{rev}:{p}\n" for p in docs).encode()
    raw = git("cat-file", "--batch", data=batch)
    offset, refs = 0, defaultdict(list)
    for doc in docs:
        start = raw.index(b"\n", offset) + 1
        end = start + int(raw[offset:start].split()[-1])
        for line, text in enumerate(raw[start:end].decode().splitlines(), 1):
            for label, path, anchor in LINK.findall(text):
                target = posixpath.normpath(posixpath.join(posixpath.dirname(doc), path))
                if path.startswith("/") or target == doc or target.startswith("../"):
                    continue
                if not re.fullmatch("L[0-9]+(?:-L?[0-9]+)?", anchor):
                    refs[target, label, anchor].append(f"{doc}:{line}")
        offset = end + 1
    if offset != len(raw):
        raise ValueError("incomplete git batch")
    return refs


@lru_cache(None)
def source(rev, path):
    if not git("ls-tree", "-z", rev, "--", path):
        return None
    return git("show", f"{rev}:{path}").decode()


def sections(raw):
    marks = list(ANCHOR.finditer(raw))
    ends = [m.start() for m in marks[1:]] + [len(raw)]
    return [(m[1], raw[m.end():end]) for m, end in zip(marks, ends)]


def norm(text):
    return "".join(c for c in text.casefold() if c.isalnum())


def terms(text):
    if len(text) < 2:
        return {text} if text else set()
    return {text[i:i+2] for i in range(len(text) - 1)}


def blocks(text):
    s = norm(text)
    for i in range(0, len(s), WIDTH):
        yield terms(s[i:i + WIDTH])


def packed(table):
    return len(json.dumps(table, ensure_ascii=False, separators=(",", ":")).encode())


def prepare(raw):
    titles, leads, postings = [], [], defaultdict(list)
    for i, (_, paragraph) in enumerate(sections(raw)):
        title = TITLE.search(paragraph)
        titles.append(norm(title[1])[:WIDTH] if title else "")
        leads.append(norm(paragraph)[:WIDTH])
        for j, block in enumerate(blocks(paragraph)):
            for term in block:
                postings[term].append((i, j))
    return titles, leads, postings


def ask(raw, label):
    # One independent replay per method. No answer, source of query or later text.
    titles, leads, postings = prepare(raw)
    q = terms(norm(label))
    ids, bodies = zip(*sections(raw))
    n = len(ids)
    scores = {"first": [1] + [0] * (n - 1)}
    for key, excerpts in (("title", titles), ("lead", leads)):
        scores[key] = [len(q & terms(s)) for s in excerpts]
    late, chunks = [], 0
    for body in bodies:
        overlap = [len(q & words) for words in blocks(body)]
        chunks += len(overlap)
        late.append(max(overlap, default=0))
    scores["late"] = late
    hits = Counter(pos for w in q for pos in postings.get(w, ()))
    index = [0] * n
    for (i, _), count in hits.items():
        index[i] = max(index[i], count)
    if index != late:
        raise ValueError("passage index disagrees with direct scan")

    def size(parts):
        return sum(len(s.encode()) for s in parts)

    costs = dict(source_bytes=len(raw.encode()), id_bytes=size(ids), sections=n,
                 id_wire=packed(ids), title_wire=packed(titles), lead_wire=packed(leads),
                 title_bytes=size(titles), lead_bytes=size(leads), chunks=chunks,
                 index_bytes=packed(postings), cap=4 * WIDTH * n,
                 pairs=sum(map(len, postings.values())), probes=len(q),
                 read_pairs=sum(hits.values()))
    choices = {k: ids[v.index(max(v))] for k, v in scores.items()}
    return dict(ids=ids, scores=scores, choices=choices, costs=costs)


def replay():
    prev = references(REVS[0])
    seen = set(prev)
    for before, after in zip(REVS, REVS[1:]):
        now = references(after)
        for target, label, key in sorted(now.keys() - seen):
            places = now[target, label, key]
            row = dict(rev=after[:10], via=places[0], copies=len(places), target=target,
                       label=label, key=key,
                       former=sorted(k for t, l, k in prev if (target, label) == (t, l)))
            old, new = source(before, target), source(after, target)
            if old is None or new is None:
                status = "no_old_file" if old is None else "no_new_file"
            else:
                a, b = sections(old), sections(new)
                ids = [i for i, _ in a]
                if ids.count(key) != 1:
                    status = "old_anchor_not_unique_or_absent"
                elif sum(i == key for i, _ in b) != 1:
                    status = "new_anchor_not_unique_or_absent"
                elif len(ids) < 2 or len(set(ids)) != len(ids):
                    status = "no_competition_or_duplicate"
                elif not norm(label) or any(i.casefold() in label.casefold() for i in ids):
                    status = "empty_or_id_in_label"
                else:
                    status = ("same" if old == new else
                              "elsewhere" if dict(a)[key] == dict(b)[key] else "changed")
                    row.update(ask(old, label))
            yield dict(row, status=status)
        seen.update(now)
        prev = now


if __name__ == "__main__":
    for item in replay():
        print(json.dumps(item, ensure_ascii=False))
