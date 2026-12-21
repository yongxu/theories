"""Read a bounded, local research collection from the pre-cutover Git tag.

The index contains private working material. Keep it outside the repository.
No archived code is executed or added to the live build.
"""
import argparse
from hashlib import sha1
from html import escape
from pathlib import Path
import subprocess
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
REF = "archive/v1-final"
COMMIT = "51a1415c6735e7d335ae750331a5ea5ef3d6c4eb"
BASE = "experiments/integrated-correction/general-framework/generative-basis/"
TALK = "sources/15-codex-theory-conversations/"


def paths(prefix, names):
    return tuple(prefix + name + "/" for name in names.split())


TREES = (
    "sources/06-zhishan/shengsheng/生生不息论v1/",
    "sources/07-shengsheng-buxi/ssbx-repo/义理/",
    "sources/03-meta-attractor/",
    "sources/15-user-provided-2026-09-06/",
    "_process/research/2026-10-05-concern-theory/",
    "_process/research/2026-10-05-generative-foundation-review/history/root-foundation/",
    "_process/research/2026-10-05-generative-foundation-review/root-foundation/",
    "drafts/2026-12-05-dl-neuroscience-roadmap/",
    "drafts/2026-10-04-soi-si-lom-5-2/",
    *paths("theories/", """
        drives-narrative-attractors-and-mind meta-attractor alignment-selection-on-cognition
        selfishness-spiral-and-narrative-value-frames relational-self-and-datong
        zhishan-intelligence-must-be-good becoming/history becoming/topics becoming/chapters
        becoming/results/atlas/crosswalk becoming/results/atlas/entries"""),
    *paths("papers/", """
        affective-attractors-and-moral-alignment beyond-instrumental-convergence-and-meta-attractor
        cognitive-attractors-and-theory-of-mind from-affective-attractors-to-interconnected-becoming
        living-mind-full-map mind-genesis-chain-and-persuasive-framing
        seeing-to-counting-and-awakening compression-spillover-and-scope-genesis
        attention-commons-and-concurrent-framing intersubjective-scope-widening"""),
    *paths("experiments/", """
        history shared-renewal-capability valuation-development recipient-cue-grounding
        recipient-harm-valuation recipient-value-learning shaping-what-comes-back
        cognitive-attractors-lab affective-attractors-lab computational-neuro-mechanisms
        concern-emergence-lab emp1-e3-neuro-public-blind emp1-e3-v2-diagnostic
        emp1-e3-v3-reconsolidation living-mind-map-lab mind-genesis-framing-lab
        motor-learning-cost neural-alignment-stress-lab neuro-boundary-bridges-lab
        neuro-executive-allostasis-lab rlhf-nonmarkov-drift-lab symbolic-flow-lab
        human-ai-colearning-lab horizon-and-system institutional-dynamics-lab"""),
    *paths(BASE, "noninstrumental-concern inquiry-correspondence"),
    *paths(BASE + "lean/", """
        acquired-perspective affective-attractors attention-commons-framing becoming
        cognitive-attractors compression-spillover concern-emergence endogenous-discovery
        epistemic-concern-unification evaluative-legitimacy free-energy generative-viability
        human-ai-colearning inquiry-root institutional-dynamics interconnected-becoming
        internal-model intersubjective-scope-widening learning living-mind-map mind-genesis-chain
        neural-cognitive-dynamics neuro-boundary-bridges observational-channels order-condensation
        probabilistic-learning probability-closure probability-core proto-valence-genesis
        representation robust-internal-model-stability scope-order-formation societal-allostasis
        statistical-learning-bounds symbolic-flow world-model-language"""),
)
DIALOGUES = """
    attractor affective cognitive neural prediction inherited-evidence recurrent-inquiry
    conscience-and-universal-morality generated-i-and-owner-independent-ethics
    goodness-without-return-to-self future-whole-generativity no-absolute-good
    situational-and-the-whole fep-integral representation-to-eight what-a-law-is-and-the-words
    within-becoming-no-should live-duality-symbolic lmm1-living-mind
""".split()


def selected(name):
    if name.startswith(TALK):
        return name.endswith(".md") and any(word in name for word in DIALOGUES)
    if not name.startswith(TREES):
        return False
    if name.startswith(("theories/becoming/results/atlas/entries/",
                        BASE + "inquiry-correspondence/situated-recovery/memory-updating-")):
        return name.endswith((".json", ".md"))
    return name.endswith((".md", ".lean", ".py", ".toml", "/lean-toolchain",
                          "/FREEZE-SPEC.json", "/TESTS_ENTRY.json", "-results.json"))


def inventory():
    commit = subprocess.check_output(["git", "rev-parse", REF + "^{commit}"], cwd=ROOT)
    if commit.decode().strip() != COMMIT:
        raise ValueError("Unexpected archive version")
    tree = subprocess.check_output(["git", "ls-tree", "-rz", COMMIT], cwd=ROOT)
    for record in tree.decode().split("\0"):
        if record:
            info, name = record.split("\t", 1)
            mode, _, oid = info.split()
            if mode in ("100644", "100755") and selected(name):
                yield name, oid


def restore(folder):
    if folder.is_relative_to(ROOT):
        raise ValueError("Choose a new private directory outside the project")
    records = list(inventory())
    missing = [p for p in TREES if not any(n.startswith(p) for n, _ in records)]
    if missing:
        raise ValueError(missing)
    folder.mkdir(parents=True, mode=0o700)
    highlights = {
        "drives-narrative-attractors-and-mind/README.md": "辨认、预测误差与情绪的原话",
        "生生不息论4.md": "痛苦与可能性空间",
        "2026-11-13-what-a-law-is-and-the-words.md": "辨认以后，下一次怎样触发",
        "PREDICTION-ACTION.md": "改判与能否行动",
        "MEMORY-UPDATING.md": "24 人的运动学习重分析",
        "revisable-inheritance/model.py": "情境变动和旧记录",
        "inquiry-root/ModelRevision.lean": "两种修订何时分开",
        "2026-10-08-meta-attractor-generative-integration.md": "元吸引子的定义",
        "Becoming/ReadInTime.lean": "晚一步读到损失",
    }
    leads = {}
    rows = []
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as git:
        for name, oid in records:
            target = folder / name
            if not target.resolve().is_relative_to(folder):
                raise ValueError(name)
            git.stdin.write((oid + "\n").encode())
            git.stdin.flush()
            obj, kind, size = git.stdout.readline().split()
            data = git.stdout.read(int(size))
            if (obj.decode() != oid or kind != b"blob" or len(data) != int(size)
                    or git.stdout.read(1) != b"\n"):
                raise ValueError(name)
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as dst:
                dst.write(data)
            if sha1(b"blob " + size + b"\0" + target.read_bytes()).hexdigest() != oid:
                raise ValueError(name)
            title = next((s[2:].strip() for s in data[:2000].decode(errors="ignore").splitlines()
                          if s.startswith("# ")), "") if name.endswith(".md") else ""
            for suffix in highlights:
                if name.endswith("/" + suffix) and not name.startswith("_process/"):
                    leads[suffix] = name
            rows.append(f'<li><a href="{quote(name)}">{escape(title or target.name)}</a>'
                        f'<br><small>{escape(name.removeprefix(BASE))}</small></li>')
        git.stdin.close()
        if git.wait():
            raise RuntimeError("Archive read failed")
    (folder / "MANIFEST.tsv").write_text("".join(f"{o}\t{n}\n" for n, o in records), encoding="utf8")
    guides = " · ".join(f'<a href="{quote(leads[key])}">{title}</a>'
                        for key, title in highlights.items())
    (folder / "index.html").write_text("""<!doctype html><html lang="zh"><meta charset="utf-8">
<title>心智、学习与元吸引子 · 旧稿阅览</title>
<style>body{max-width:60rem;margin:2rem auto;font:17px/1.55 system-ui;padding:0 1rem}
header{position:sticky;top:0;background:white;padding:.6rem 0}a{color:#04665c}
small{color:#516079;overflow-wrap:anywhere}li{margin:.65rem 0}input{font:inherit;width:73%}</style>
<h1>心智、学习与元吸引子</h1>
<p>本机私阅 · archive/v1-final · 51a1415c67 · <a href="MANIFEST.tsv">原路径和 Git 对象</a></p>
<p>""" + guides + """</p>
<p>先试试 ReadInTime、PREDICTION-ACTION、Memory-Updating、情绪或 ModelRevision。
标题和路径支持多词筛选。材料按原样保留，有些相对链接指向选集之外。旧结果仍须按当时的前提阅读。</p>
<header><input type="search" aria-label="筛选标题和路径" placeholder="输入标题或路径中的词" id="term">
<span id="count"></span></header><ul>""" + "\n".join(rows) + r"""</ul>
<script>
const term=document.querySelector('#term'), count=document.querySelector('#count');
const items=Array.from(document.querySelectorAll('li'),el=>[el,el.textContent.toLowerCase()]);
function search(){
 const words=term.value.toLowerCase().trim().split(/\s+/u);
 let n=0;
 for(const [el,t] of items){el.hidden=!words.every(w=>t.includes(w));if(!el.hidden)n++}
 count.textContent=n+' / '+items.length+' 件';
}
term.oninput=search;search();
</script></html>""", encoding="utf8")
    print(len(records), "verified files in", folder)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("destination", type=Path)
    restore(cli.parse_args().destination.expanduser().resolve())
