"""Corpus handling for shared-roots-code-v1: pinned blobs, cleaning, tables, overlap.

Nothing here scores any arm. Texts are read from git blobs under the tag
archive/v1-final and are never written into empirical/.

    python3 -B build_inputs.py inputs     # write INPUTS.json
    python3 -B build_inputs.py fold       # write fold.tsv (macOS ICU)
    python3 -B build_inputs.py radicals   # write radicals.tsv (node ICU)
    python3 -B build_inputs.py report     # cleaned samples, counts, coverage, overlap
"""

import hashlib
import html
import json
import os
import re
import subprocess
import sys
import tempfile
import unicodedata
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
TAG = "archive/v1-final"
INPUTS_PATH = os.path.join(HERE, "INPUTS.json")
FOLD_PATH = os.path.join(HERE, "fold.tsv")
RADICALS_PATH = os.path.join(HERE, "radicals.tsv")
KANGXI_SPEC = os.path.join(REPO, "wen", "spec", "kangxi_214_operators.json")

ATLAS_DIR = "sources/chinese-classical-texts/atlas-v9.1/evidence/texts"
# BS01 is held out as H3. P07 and S10 repeat held-out works, so READ drops them.
SOURCES = [
    (ATLAS_DIR, ".txt", "READ"),
    ("sources/zhou-texts", ".json", "H1"),
    ("sources/zhouyi-yizhuan", ".json", "H2"),
    ("sources/wang-yangming", ".json", "H2"),
]
ATLAS_ROLES = {"BS01.txt": "H3", "P07.txt": None, "S10.txt": None}

BLOCK = 2000
WINDOW = 12
BREAK = " "

HAN_CLASS = "\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff\U00020000-\U0003ffff"
HAN_RUN = re.compile("[" + HAN_CLASS + "]+")

# Templates whose first argument is the running text itself. All others go.
TEXT_TEMPLATES = {"另", "另2", "yw", "YL", "!"}

# Sentences by modern editors that stand in the running text of a plain-text
# dump with no mark around them. Exact strings, each found once in the inputs.
EDITOR_SENTENCES = (
    "一说该章的句读应作“礼之用，和为贵；先王之道，斯为美。小大由之，有所不行，知和而和，不以礼节之，亦不可行也。”",
    "也有点作“《书》云：‘孝乎惟孝，友于兄弟，施于有政。’”的。今本《尚书·周书·君陈篇》有“惟孝友于兄弟，克施有政”的文字，"
    "但通常认为这是后人作的伪古文。由于原典早已失传，此处无法判定引用究竟在何处终止。",
    "部分版本两句之间有“曰”字。",
    "一作“车马衣轻裘”。“轻”字系后人所加。",
    "尚有1926年刊行之鸾本大学 --礼记/大学 (证释本)，另见宋代朱熹所撰之四书章句集注/大学章句\u00a0版本信息",
    "礼记:礼运，其中首段最有名，称为礼运大同篇，台湾高中国文课纲称之为大同与小康。",
    "《四库全书》本作“两铭”。",
)


# ---------------------------------------------------------------- git

def git(*args, cwd=REPO):
    return subprocess.check_output(["git", "-C", cwd] + list(args))


def tag_present():
    return subprocess.call(
        ["git", "-C", REPO, "rev-parse", "--verify", "--quiet", TAG + "^{tree}"],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) == 0


def cat_blob(blob):
    return git("cat-file", "blob", blob)


def list_inputs():
    out = []
    for folder, suffix, role in SOURCES:
        listing = git("ls-tree", "-r", TAG, "--", folder).decode("utf-8")
        for line in listing.splitlines():
            meta, path = line.split("\t", 1)
            name = path.rsplit("/", 1)[1]
            if not name.endswith(suffix) or name == "PROVENANCE.json":
                continue
            this = ATLAS_ROLES.get(name, role) if folder == ATLAS_DIR else role
            if this is None:
                continue
            blob = meta.split()[2]
            out.append({"path": path, "blob": blob, "role": this,
                        "sha256": hashlib.sha256(cat_blob(blob)).hexdigest()})
    return sorted(out, key=lambda e: e["path"])


# ---------------------------------------------------------------- cleaning

def _contents(obj):
    if isinstance(obj, dict):
        for key, value in obj.items():
            if key == "content" and isinstance(value, str):
                yield value
            else:
                yield from _contents(value)
    elif isinstance(obj, list):
        for value in obj:
            yield from _contents(value)


def body_of(raw, path):
    text = raw.decode("utf-8")
    if path.endswith(".json"):
        parts = list(_contents(json.loads(text)))
        if not parts:
            raise ValueError("no wikitext in " + path)
        text = "\n".join(parts)
    return text


def _template(match):
    fields = match.group(1).split("|")
    if fields[0].strip() in TEXT_TEMPLATES and len(fields) > 1:
        return fields[1]
    return ""


def _fixed_point(pattern, repl, text):
    while True:
        new = pattern.sub(repl, text)
        if new == text:
            return new
        text = new


def strip_markup(text):
    text = re.sub(r"<!--.*?-->", "", text, flags=re.S)
    text = re.sub(r"<ref[^>/]*/>", "", text)
    text = re.sub(r"<ref[^>]*>.*?</ref>", "", text, flags=re.S)
    text = re.sub(r"-\{T\|.*?\}-", "", text)
    text = re.sub(r"-\{(?:[A-Za-z]\|)?(.*?)\}-", r"\1", text, flags=re.S)
    text = re.sub(r"\[\[(?:File|Image|Category|文件|分类|分類):[^\[\]]*\]\]", "", text)
    text = _fixed_point(re.compile(r"\[\[(?:[^\[\]|]*\|)?([^\[\]|]*)\]\]"), r"\1", text)
    text = _fixed_point(re.compile(r"\{\{((?:(?!\{\{|\}\}).)*)\}\}", re.S), _template, text)
    text = re.sub(r"(?m)^\s*=+[^\n]*=+\s*$", "", text)
    text = re.sub(r"<br\s*/?>", "\n", text)
    text = re.sub(r"</?[A-Za-z][^<>]*>", "", text)
    return html.unescape(text)


HEADER_MARK = re.compile("姊妹计划|姊妹計劃|姊妹計畫")
FOOTER_MARK = re.compile("返回顶部|返回頂部|公有领域|公有領域|Public ?domain|汉语普通话朗读|^取自「|^分[类類]：")
ARROW = re.compile("[◄►←→]")
NAV_LINE = re.compile(
    "[◄►←→]|^↑|维基|維基|作者[:：]|收錄於|收录于|^[一二三四五六七八九十百零〇之\\s]+$"
    "|返回[页頁]首|[上下]一[篇卷]|全[书書][始终終]|^另[见見]|^四[书書](?:[\\s　]+大[学學]|$)|^大学 \\| 中庸")
EDIT_MARK = re.compile(r"\[(?:编辑|編輯)\]")


def strip_chrome(text):
    """Cut page navigation, headings and footnote lines from a plain text dump."""
    lines = [ln.strip() for ln in text.split("\n")]
    lines = [ln for ln in lines if ln]
    head = [i for i, ln in enumerate(lines) if HEADER_MARK.search(ln)]
    if not head:
        head = [i for i, ln in enumerate(lines[:20]) if "→" in ln or "►" in ln]
    if head:
        lines = lines[head[-1] + 1:]
    for i, ln in enumerate(lines):
        if FOOTER_MARK.search(ln):
            lines = lines[:i]
            break
    for i in range(max(0, len(lines) - 4), len(lines)):
        if "◄" in lines[i] or "←" in lines[i]:
            lines = lines[:max(0, i - 1)]
            break
    kept = []
    for ln in lines:
        if EDIT_MARK.search(ln):
            if not EDIT_MARK.sub("", ln).strip() and kept:
                kept.pop()
            continue
        if not NAV_LINE.search(ln):
            kept.append(ln)
    return re.sub(r"\[(?:注\s*)?\d+\]", "", "\n".join(kept))


def _note(match):
    inner = match.group(1)
    return "" if re.search("[。，；：]", inner) or len(inner) > 8 else match.group(0)


def strip_notes(text):
    """Drop editors' matter: notes in angle brackets, anything in round brackets, and
    variant notes of the form 一作“X”. Short angle brackets (titles, characters) stay."""
    text = re.sub("〉[\\s\u200b]*\n\\s*〈", "", text)  # one note wrapped over several lines
    text = re.sub("〈([^〈〉]*)〉", _note, text)
    text = re.sub("（[^（）]*）", "", text)
    return re.sub("一作[“「『][^”」』]*[”」』]", "", text)


def clean_text(text):
    """Han characters only; each run of anything else between them is one BREAK."""
    text = unicodedata.normalize("NFC", text)
    for sentence in EDITOR_SENTENCES:
        text = text.replace(sentence, "")
    text = strip_notes(strip_chrome(strip_markup(text)))
    return BREAK.join(HAN_RUN.findall(text))


# ---------------------------------------------------------------- fold

def load_fold(path=FOLD_PATH):
    table = {}
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            if line.startswith("#"):
                continue
            a, b = line.rstrip("\n").split("\t")
            table[ord(a)] = ord(b)
    return table


def atlas_files():
    base = os.path.join(REPO, "wen", "atlas")
    names = sorted(n for n in os.listdir(os.path.join(base, "glyphs")) if n.endswith(".json"))
    return [os.path.join(base, "glyphs", n) for n in names] + [
        os.path.join(base, "edges", "sense_to_dynamic.json")]


def all_han():
    chars = set()
    for entry in json.load(open(INPUTS_PATH, encoding="utf-8"))["inputs"]:
        text = unicodedata.normalize("NFC", body_of(cat_blob(entry["blob"]), entry["path"]))
        chars.update("".join(HAN_RUN.findall(text)))
    for path in atlas_files():
        with open(path, encoding="utf-8") as fh:
            chars.update("".join(HAN_RUN.findall(fh.read())))
    return sorted(chars)


def _run_on_file(cmd_for_path, payload):
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "chars.json")
        with open(path, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, ensure_ascii=False)
        return subprocess.check_output(cmd_for_path(path)).decode("utf-8")


def build_fold():
    chars = all_han()
    script = (
        'ObjC.import("Foundation");'
        'function run(argv){'
        'var s=$.NSString.stringWithContentsOfFileEncodingError(argv[0],$.NSUTF8StringEncoding,null);'
        'var a=JSON.parse(ObjC.unwrap(s));'
        'return JSON.stringify(a.map(function(c){return ObjC.unwrap('
        '$.NSString.alloc.initWithString(c).stringByApplyingTransformReverse("Hant-Hans",false));}));}')
    out = json.loads(_run_on_file(
        lambda p: ["osascript", "-l", "JavaScript", "-e", script, p], chars))
    version = subprocess.check_output(["sw_vers", "-productVersion"]).decode().strip()
    with open(FOLD_PATH, "w", encoding="utf-8") as fh:
        fh.write("# Hant-Hans by macOS %s ICU, one Han character to one; unchanged characters omitted\n" % version)
        for a, b in zip(chars, out):
            b = unicodedata.normalize("NFC", b or "")
            if len(b) == 1 and b != a and HAN_RUN.fullmatch(b):
                fh.write("%s\t%s\n" % (a, b))
    print("fold.tsv from", len(chars), "Han characters")


# ---------------------------------------------------------------- radicals

NODE_SCRIPT = r"""
const fs = require('fs');
const chars = JSON.parse(fs.readFileSync(process.argv[1], 'utf8'));
const coll = new Intl.Collator('zh-u-co-unihan');
const rad = [];
for (let i = 0; i < 214; i++) rad.push(String.fromCodePoint(0x2F00 + i).normalize('NFKC'));
for (let i = 1; i < 214; i++) if (coll.compare(rad[i - 1], rad[i]) >= 0) throw new Error('radicals out of order ' + i);
const out = chars.map(c => {
  let lo = 0, hi = 213;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (coll.compare(rad[mid], c) <= 0) lo = mid; else hi = mid - 1; }
  return lo + 1;
});
process.stdout.write(JSON.stringify({node: process.version, icu: process.versions.icu,
  locale: coll.resolvedOptions(), radicals: out}));
"""


def load_radicals(path=RADICALS_PATH):
    table = {}
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            if not line.startswith("#"):
                c, r = line.rstrip("\n").split("\t")
                table[c] = int(r)
    return table


def spot_check(table):
    spec = json.load(open(KANGXI_SPEC, encoding="utf-8"))
    total, agree, misses = 0, 0, []
    for rad in spec["radicals"]:
        for c in rad["examples"]:
            if len(c) == 1 and c in table:
                total += 1
                if table[c] == rad["id"]:
                    agree += 1
                else:
                    misses.append((c, rad["id"], table[c]))
    return agree, total, misses


def build_radicals():
    chars = sorted(set(all_han()) | {
        c for rad in json.load(open(KANGXI_SPEC, encoding="utf-8"))["radicals"]
        for c in rad["examples"] if len(c) == 1 and HAN_RUN.fullmatch(c)})
    chars = sorted(set(chars) | {c.translate(load_fold()) for c in chars})
    res = json.loads(_run_on_file(lambda p: ["node", "-e", NODE_SCRIPT, p], chars))
    if not res["locale"]["locale"].startswith("zh") or res["locale"]["collation"] != "unihan":
        raise SystemExit("node has no unihan collation: %r" % res["locale"])
    table = dict(zip(chars, res["radicals"]))
    agree, total, _ = spot_check(table)
    with open(RADICALS_PATH, "w", encoding="utf-8") as fh:
        fh.write("# Kangxi radical number by node %s, ICU %s, Intl.Collator zh-u-co-unihan\n"
                 % (res["node"], res["icu"]))
        fh.write("# spot check against wen/spec/kangxi_214_operators.json examples: %d of %d agree\n"
                 % (agree, total))
        for c in chars:
            fh.write("%s\t%d\n" % (c, table[c]))
    print("radicals.tsv:", len(chars), "characters; examples agree", agree, "of", total)


# ---------------------------------------------------------------- corpus

def load_corpus(fold, inputs=None):
    """{role: [(path, folded, unfolded)]}; verifies every blob's sha256."""
    if inputs is None:
        inputs = json.load(open(INPUTS_PATH, encoding="utf-8"))["inputs"]
    out = {}
    for entry in inputs:
        raw = cat_blob(entry["blob"])
        if hashlib.sha256(raw).hexdigest() != entry["sha256"]:
            raise SystemExit("sha256 mismatch: " + entry["path"])
        unfolded = clean_text(body_of(raw, entry["path"]))
        out.setdefault(entry["role"], []).append(
            (entry["path"], unfolded.translate(fold), unfolded))
    return out


def blocks_of(docs, size=BLOCK):
    """Cut the READ stream into blocks of `size` Han characters.

    docs: [(path, folded, unfolded)]. Returns [(folded, unfolded)]; a file end
    and a block end are both breaks.
    """
    out, fa, ua, count = [], [], [], 0
    for _, folded, unfolded in docs:
        for f, u in zip(folded, unfolded):
            fa.append(f)
            ua.append(u)
            if f != BREAK:
                count += 1
                if count == size:
                    out.append(("".join(fa).strip(), "".join(ua).strip()))
                    fa, ua, count = [], [], 0
        fa.append(BREAK)
        ua.append(BREAK)
    if count:
        out.append(("".join(fa).strip(), "".join(ua).strip()))
    return out


def split_blocks(blocks):
    """Every tenth block is TUNE, the rest TRAIN."""
    train = [b for i, b in enumerate(blocks) if i % 10 != 9]
    tune = [b for i, b in enumerate(blocks) if i % 10 == 9]
    return train, tune


def read_windows(docs, width=WINDOW):
    out = set()
    for _, folded, _ in docs:
        s = folded.replace(BREAK, "")
        out.update(s[i:i + width] for i in range(len(s) - width + 1))
    return out


def overlap_mask(folded, windows, width=WINDOW):
    """One flag per Han character: True if it lies in a window that READ also has."""
    s = folded.replace(BREAK, "")
    mask = bytearray(len(s))
    for i in range(len(s) - width + 1):
        if s[i:i + width] in windows:
            mask[i:i + width] = b"\x01" * width
    return mask


# ---------------------------------------------------------------- report

HELD_OUT_NAMES = ("左传", "左氏", "尚书", "国语", "周易", "《易", "系辞", "传习录", "大学问", "阳明")


def repeats(docs, width=WINDOW):
    """One flag per Han character: it lies in a window that came earlier in the same set."""
    earlier, out = set(), []
    for _, folded, _ in docs:
        s = folded.replace(BREAK, "")
        mask = bytearray(len(s))
        for i in range(len(s) - width + 1):
            if s[i:i + width] in earlier:
                mask[i:i + width] = b"\x01" * width
            else:
                earlier.add(s[i:i + width])
        out.append(mask)
    return out


def label_sources(atlas, fold):
    """(character, atlas entry, mapped senses, sense used, edges by sense) for each label of W."""
    edges = {}
    for edge in json.load(open(atlas_files()[-1], encoding="utf-8"))["mappings"]:
        edges.setdefault(edge["sense_id"], []).append(edge)
    for path in atlas_files()[:-1]:
        for glyph in json.load(open(path, encoding="utf-8"))["glyphs"]:
            c = glyph["char"].translate(fold)
            if atlas["entry"].get(c) == glyph["char"]:
                mapped = [s for s in glyph["senses"] if s["id"] in edges]
                yield c, glyph, mapped, next(s for s in mapped if s["id"] == atlas["sense"][c]), edges


def names_work(obj):
    """Whether an atlas entry, sense or edge names one of the held-out works."""
    return any(n in json.dumps(obj, ensure_ascii=False) for n in HELD_OUT_NAMES)


def naming_characters(atlas, fold):
    """Characters of A with a mapped sense that names a held-out work."""
    return {c for c, _, mapped, _, edges in label_sources(atlas, fold)
            if any(names_work([s, edges[s["id"]]]) for s in mapped)}


def load_atlas(fold, forms):
    """Every labelling and list of characters that run.compute needs."""
    import reader

    atlas = reader.atlas_groups(atlas_files(), fold, forms)
    old = reader.atlas_groups(atlas_files(), fold, forms, without_eras=("H4",))
    return {"dyn": atlas["dyn"], "fam": atlas["fam"],
            "older": {c: d for c, d in old["dyn"].items() if old["entry"][c] == atlas["entry"][c]},
            "naming": naming_characters(atlas, fold),
            "particles": {c for c, family in atlas["fam"].items() if family.startswith("07")}}


def atlas_facts(atlas, forms, fold):
    """Where the labels of W come from: era and status of the sense used, works named."""
    tokens = {c: sum(forms.get(c, {}).values()) for c in atlas["dyn"]}
    era, era_tokens, status = Counter(), Counter(), Counter()
    older = named_entry = named_used = 0
    named_mapped = len(naming_characters(atlas, fold))
    for c, glyph, mapped, used, edges in label_sources(atlas, fold):
        era[used["era"]] += 1
        era_tokens[used["era"]] += tokens[c]
        status[used["status"]] += 1
        older += any(s["era"] != "H4" for s in mapped)
        named_entry += names_work(glyph)
        named_used += names_work([used, edges[used["id"]]])
    total = sum(tokens.values())
    print("era of the sense used", dict(era), "share of TRAIN tokens in A",
          {k: round(v / total, 3) for k, v in era_tokens.items()})
    print("characters with a mapped sense older than H4", older, "| status of the sense used", dict(status))
    print("held-out works named: in the entry", named_entry, "in a mapped sense", named_mapped,
          "in the sense used", named_used)
    top = sorted(atlas["dyn"], key=lambda c: (-tokens[c], c))
    print("commonest 50 of A: share of A tokens %.3f" % (sum(tokens[c] for c in top[:50]) / total),
          "from %d to %d," % (tokens[top[49]], tokens[top[0]]),
          "in family 07:", sum(atlas["fam"][c].startswith("07") for c in top[:50]))


def report():
    """What may be seen before the freeze: samples, counts, coverage, overlap. No scores."""
    import reader

    fold, radicals = load_fold(), load_radicals()
    corpus = load_corpus(fold)
    blocks = blocks_of(corpus["READ"])
    train, tune = split_blocks(blocks)
    forms = reader.written_forms(train)
    atlas = reader.atlas_groups(atlas_files(), fold, forms)
    a_chars = sorted(atlas["dyn"])
    windows = read_windows(corpus["READ"])
    n = lambda s: len(s) - s.count(BREAK)

    print("== samples (first 60 and last 60 of each cleaned file, H files and a few READ)")
    for role, docs in sorted(corpus.items()):
        for i, (path, folded, _) in enumerate(docs):
            if role != "READ" or i % 9 == 0:
                print(role, path.rsplit("/", 1)[1], n(folded), "|", folded[:60], "|", folded[-60:])
    print("== characters")
    print("READ files", len(corpus["READ"]), "chars", sum(n(d[1]) for d in corpus["READ"]),
          "TRAIN", sum(n(b[0]) for b in train), "TUNE", sum(n(b[0]) for b in tune), "blocks", len(blocks))
    train_text = BREAK.join(b[0] for b in train)
    seen_pairs = {train_text[i:i + 2] for i in range(len(train_text) - 1)}
    a = set(a_chars)

    def new_pairs(folded, mask):
        """(pair, position) at each S1 position; pairs inside A as (None, position) if not new."""
        k, prev = 0, None
        for ch in folded:
            if ch == BREAK:
                prev = None
                continue
            if prev is not None and not mask[k] and prev in a and ch in a:
                yield (prev + ch if prev + ch not in seen_pairs else None), k
            prev = ch
            k += 1

    sets = {"TUNE": [("tune", BREAK.join(b[0] for b in tune), "")]}
    sets.update({r: corpus[r] for r in ("H1", "H2", "H3")})
    for role, docs in sets.items():
        total = removed = kept_a = inside = again = again_s1 = 0
        per, pairs = [], Counter()
        for (path, folded, _), twice in zip(docs, repeats(docs)):
            mask = overlap_mask(folded, windows) if role != "TUNE" else bytearray(n(folded))
            flat = folded.replace(BREAK, "")
            total += len(flat)
            removed += sum(mask)
            kept_a += sum(1 for ch, m in zip(flat, mask) if ch in a and not m)
            again += sum(twice)
            for pair, k in new_pairs(folded, mask):
                inside += 1
                if pair is not None:
                    pairs[pair] += 1
                    again_s1 += twice[k]
            per.append((path.rsplit("/", 1)[-1], len(flat), sum(mask)))
        s1 = sum(pairs.values())
        print(role, "chars", total, "removed", removed, "in A %.4f" % (kept_a / max(1, total - removed)),
              "pairs inside A", inside, "S1 positions", s1, "distinct", len(pairs),
              "weigh like %.0f equal ones" % (s1 * s1 / max(1, sum(x * x for x in pairs.values()))),
              "| repeat of earlier text in the set", again, "S1 positions there", again_s1)
        if role != "TUNE":
            for name, size, gone in per:
                if gone:
                    print("    overlap %s: %d of %d" % (name, gone, size))
    in_train = read_windows([("", b[0], "") for b in train])
    print("TUNE characters in a window that TRAIN also has", sum(sum(overlap_mask(b[0], in_train)) for b in tune))
    flat = train_text.replace(BREAK, "")
    print("TRAIN share in A %.4f" % (sum(ch in a for ch in flat) / len(flat)), "distinct", len(set(flat)))
    print("== groups")
    print("A", len(a_chars), "merged by fold", atlas["merged"], "A not in TRAIN", len(a - set(flat)))
    r = reader.radical_labels(a_chars, forms, radicals)
    print("K dyn", len(set(atlas["dyn"].values())), "fam", len(set(atlas["fam"].values())),
          "R", len(set(r.values())))
    print("radical spot check (agree, total):", spot_check(radicals)[:2])
    for name in ("dyn", "fam"):
        lab, k = reader.as_vector(a_chars, atlas[name])
        print("table bits", name, "%.0f" % reader.table_bits(lab, k))
    print("bits to list A among the TRAIN characters %.0f" % reader.log2_choose(len(set(flat)), len(a_chars)))
    atlas_facts(atlas, forms, fold)
    print("== S1 positions of the side lines (weigh like so many equal pairs)")
    side_line_counts(load_atlas(fold, forms), train_text, BREAK.join(b[0] for b in tune),
                     {h: [(d[1], overlap_mask(d[1], windows)) for d in corpus[h]] for h in ("H1", "H2", "H3")})


def side_line_counts(atlas, train_text, tune_text, held_masked):
    import numpy as np

    import run

    desk = run.Desk(sorted(atlas["dyn"]), train_text, tune_text, held_masked)
    n1 = desk.reader.n1
    common = np.zeros(desk.vocab.size, dtype=bool)
    common[np.lexsort((np.arange(desk.vocab.size), -n1))[:run.PARAMS["a3_top"]]] = True
    old = run.Desk(sorted(atlas["older"]), train_text, tune_text, held_masked)
    lines = {"A3": desk.new_pairs(desk.reader, common),
             "A6": desk.new_pairs(desk.reader, desk.flags(atlas["naming"])),
             "A7": desk.new_pairs(desk.reader, desk.flags(atlas["particles"])),
             "A8": (old.tune, old.held)}
    for name, (tune, held) in lines.items():
        print(name, {h: (pairs.n, round(pairs.weight()["effective_pairs"]))
                     for h, pairs in {"TUNE": tune, **held}.items()})
    print("characters: A6 leaves out", len(atlas["naming"]), "A7 leaves out", len(atlas["particles"]),
          "A8 has", len(old.a), "in", len(set(atlas["older"].values())), "groups")


if __name__ == "__main__":
    step = sys.argv[1] if len(sys.argv) > 1 else ""
    if step == "inputs":
        entries = list_inputs()
        with open(INPUTS_PATH, "w", encoding="utf-8") as fh:
            json.dump({"tag": TAG, "tag_commit": git("rev-parse", TAG + "^{commit}").decode().strip(),
                       "inputs": entries}, fh, ensure_ascii=False, indent=1)
            fh.write("\n")
        print(len(entries), "inputs")
    elif step == "fold":
        build_fold()
    elif step == "radicals":
        build_radicals()
    elif step == "report":
        report()
    else:
        sys.exit(__doc__)
