"""Reassemble the archived mind workspace outside the current build, without running it.

Include every Lean file from restore_cognition plus additional subject directories,
the old Lake configuration and local import sources. Neither a path nor a line in
the search index certifies a theorem. Ask Lean for the targets under examination.
"""
import argparse
from hashlib import sha1
from pathlib import Path
import posixpath
import re
import subprocess
import tomllib

from restore_cognition import BASE, COMMIT, REF, ROOT, selected

G = BASE + "lean/"
SUBJECTS = """
    seeing-the-way reflexive-epistemic-game evolutionary-way alignment-limits
    open-ontology conditional deeper regime acquired-perspective open-carrier-identity
    open-carrier-emergence universal-ethics universal-kernel real-dynamics
    generative-viability attention-commons-framing constructive-synthesis
    structural-recurrence overlapping-boundaries operational-space alignment-reals
    survival-distinguishability scale-irreducibility cross-scale-unification
    intersubjective-scope-widening endogenous-order-escape moving-feature-cone
    language-emergence-grounding living-language-dynamics aesthetic-cognition-mirror
    human-ai-colearning immanent-chain transition-escape order-condensation
    history systems-complexity alignment-deep-frontiers alignment-frontiers
    coalignment-grand-unification naturalism daoli-grammar daoli-l2 open-frontier
    finite-sample-nonlinear-discovery lightweight-runtime-theory aesthetic-mirror-deepening
    aesthetic-mirror-ha4 corpus-coevolution consequence-duality structural-basis
    continuous-concept-emergence encounter-entry exchange-law-representation
    scale-renormalization warning item12-scope-phase-boundary native-structural-bridges
""".split()
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.']+)", re.M)
DECL = re.compile(r"^\s*(?:(?:private|protected|noncomputable|partial)\s+)*"
                  r"(theorem|lemma|def|structure|inductive|abbrev)\s+([^\s({:\[]+)")


# Each entry is a real Lake module. These are selected checks, not build results.
READINGS = [
    ("甲乙同意需要知道什么", "CognitiveAttractorsCore", 885),
    ("读出对方的反应能否保证关切", "CognitiveAttractorsCore", 1388),
    ("每个人都无损的检查漏了谁", "LivingLanguageDynamics.PerspectiveShift", 45),
    ("问到第几层才够", "SeeingTheWay.MindAndContext", 405),
    ("公开预测也会改变对方", "Becoming.ReflexivePrediction", 64),
    ("同伴的示范能纠错也能传错", "Becoming.ResponseLearning", 596),
    ("相对地位的评分和选择", "CognitiveAttractorsPhaseTransitions", 291),
    ("威胁下的反应如何指定", "AffectiveAttractorsCore", 91),
    ("两人是否真的互相放大", "AffectiveAttractorsPhaseTransitions", 148),
    ("对方失去补给时我会怎样", "InterconnectedBecomingCore", 932),
    ("缺水与缺食的不同处境", "ProtoValenceGenesis.MultiChannelAndBudget", 117),
    ("预期、信号与趋避", "ProtoValenceGenesis", 1),
    ("调节、记忆与学习", "NeuroBoundaryBridges", 1),
    ("神经网络与预测更新", "NeuralCognitiveDynamics", 1),
    ("心智生成的边界", "MindGenesisChain", 1),
    ("教养、注意与情绪", "LivingMindMap", 1),
    ("分段承受与恢复条件", "IntersubjectiveScopeWidening.AestheticHeadroomFerry", 295),
    ("心智形成与工具趋同", "ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation", 337),
    ("计数如何锁住习惯", "Becoming.ChoiceCountCapture", 26),
    ("何时读到损失才有用", "Becoming.ReadInTime", 667),
    ("被清除的人不再参与评判", "Becoming.ReadingsPersist", 1318),
    ("预测都对仍可合力耗竭", "Becoming.UnifiedDrawdownBridges", 238),
]


def guide(folder, sources, manifest):
    rows = ["# 心智、关系和改变判断的条件", "",
            "可从下面的问题直达旧证明。每行对应一个选读位置，"
            "并非对原稿中所有解释的认可。仅供本地查阅。", "",
            "[原件清单](MANIFEST.tsv) · [按名称查声明](DECLARATIONS.tsv) · "
            f"[旧构建配置]({G}lakefile.toml)", "",
            "| 从问题找原件 | 旧模块与起始行 |", "|---|---|"]
    for question, module, line in READINGS:
        rel = module.replace(".", "/") + ".lean"
        matches = [src + rel for src in sources if src + rel in manifest]
        if len(matches) != 1:
            raise ValueError((module, matches))
        rows.append(f"| [{question}]({matches[0]}#L{line}) | {module} · {line} |")
    targets = dict.fromkeys(m for _, m, _ in READINGS)
    rows.extend(["", "旧版本按原目录保留。声明索引仅作检索，含历史副本。"
                 "以下命令只用于已配好同版依赖的独立旧工作区，按所需选取目标。", "",
                 "```sh", "cd " + G, "lake build " +
                 " ".join("+" + m + ":olean" for m in targets), "```", ""])
    (folder / "START.zh.md").write_text("\n".join(rows), encoding="utf8")


def tree():
    if subprocess.check_output(["git", "rev-parse", REF + "^{commit}"], cwd=ROOT).decode().strip() != COMMIT:
        raise ValueError("Pre-cutover tag changed")
    listing = subprocess.check_output(["git", "ls-tree", "-rz", COMMIT], cwd=ROOT)
    for entry in listing.decode().split("\0"):
        if entry:
            info, name = entry.split("\t", 1)
            mode, _, oid = info.split()
            if mode in ("100644", "100755"):
                yield name, oid


def read_blob(git, oid):
    git.stdin.write((oid + "\n").encode())
    git.stdin.flush()
    obj, kind, size = git.stdout.readline().split()
    data = git.stdout.read(int(size))
    if (obj.decode() != oid or kind != b"blob" or len(data) != int(size)
            or git.stdout.read(1) != b"\n"):
        raise ValueError(oid)
    return data


def restore(folder):
    if folder.is_relative_to(ROOT) or folder.exists():
        raise ValueError("Choose a new private directory outside the project")
    files = dict(tree())
    folder.mkdir(parents=True, mode=0o700)
    lakefile = subprocess.check_output(["git", "show", COMMIT + ":" + G + "lakefile.toml"], cwd=ROOT)
    sources = {posixpath.normpath(G + lib.get("srcDir", ".")) + "/"
               for lib in tomllib.loads(lakefile.decode())["lean_lib"]}
    dirs = {G + name + "/" for name in SUBJECTS}
    dirs.update(src for src in sources if selected(src + "candidate.lean"))
    dirs.add("experiments/shared-encounter/lean/")
    extra = ("experiments/continuation-after-handoff/", "experiments/shared-grammar-coordination/",
             "experiments/empirical-closed-loop/", "experiments/market-generativity/",
             "sources/20-codex-theory-sessions-2026-10-05/", "formal/Dao/")
    config = {G + f for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
    pending = {p for p in files if p.endswith(".lean") and (
        selected(p) or p.startswith(tuple(dirs)) or p.startswith(extra)
        or (p.startswith("experiments/integrated-correction/") and not p.startswith(G))
        or posixpath.dirname(p) + "/" == G)}
    pending |= config
    pending.update(p for p in files if p.startswith(tuple(dirs)) and p.endswith("verification.json"))
    manifest, index = {}, []
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as git:
        while pending:
            name = pending.pop()
            if name in manifest:
                continue
            data = read_blob(git, files[name])
            dst = folder / name
            if not dst.resolve().is_relative_to(folder):
                raise ValueError(name)
            dst.parent.mkdir(parents=True, exist_ok=True)
            with dst.open("xb") as out:
                out.write(data)
            blob = b"blob %d\0" % len(data) + dst.read_bytes()
            if sha1(blob).hexdigest() != files[name]:
                raise ValueError(name)
            manifest[name] = files[name]
            if not name.endswith(".lean"):
                continue
            text = data.decode()
            for i, line in enumerate(text.splitlines(), 1):
                m = DECL.match(line)
                if m:
                    index.append(f"{m[2]}\t{m[1]}\t{name}:{i}\n")
            if name.startswith(G):
                for module in IMPORT.findall(text):
                    rel = module.replace(".", "/") + ".lean"
                    pending.update(src + rel for src in sources if src + rel in files)
        git.stdin.close()
        if git.wait():
            raise RuntimeError("Archive read failed")
    (folder / "MANIFEST.tsv").write_text("".join(
        f"{oid}\t{p}\n" for p, oid in sorted(manifest.items())), encoding="utf8")
    (folder / "DECLARATIONS.tsv").write_text("".join(sorted(index)), encoding="utf8")
    guide(folder, sources, manifest)
    print("Verified", len(manifest), "paths including",
          sum(p.endswith(".lean") for p in manifest), "Lean files")
    print("Lake workspace:", folder / G)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    restore(parser.parse_args().destination.expanduser().resolve())
