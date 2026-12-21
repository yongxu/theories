"""Compile inputs, never expected answers. Check the native replies a second way."""
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from .take_replay import HERE, WEN, assignments, check, num, path, predicate
else:
    from take_replay import HERE, WEN, assignments, check, num, path, predicate

SOURCES = (HERE / "take.wenz", HERE / "take_handoff.wenz")
ROOT = HERE.parents[2]


def label(plan):
    # Match ALLOCATION.zh.md at the human boundary. Native IDs start at 0.
    return "".join(str(i + 1) for i in plan)


def matrix(rows, position):
    """An eligibility test indexed by world w and physical ticket x."""
    expr = "假然"
    for i, (_, pile, word) in enumerate(rows):
        eligible = predicate(j for j, t in enumerate(pile) if word[position] in t)
        expr = f"(然或 (然合 (数判同 w {num(i)}) ({eligible} x)) {expr})"
    return expr


def questions(rows, first_only=False):
    """All worlds have the same reading. Report a triple or commit only the first move."""
    if not rows:
        raise ValueError("空组没有要作的决定。")
    n, length = len(rows[0][1]), len(rows[0][2])
    if not 1 <= n <= 3 or not 1 <= len(rows) <= 6 or length not in (2, 3):
        raise ValueError("只收一至六个处境，每处一至三张票，两步或三步。")
    if len({name for name, _, _ in rows}) != len(rows):
        raise ValueError("处境名重复。")
    for _, pile, word in rows:
        if (len(pile) != n or any(set(t) - set("ABC") for t in pile)
                or len(word) != length or set(word) - set("ABC")):
            raise ValueError("请核对票数、资格与请求串。")
    N, M = num(n), num(len(rows))
    declarations = ["(子 TICKET-READING"]
    for i, (_, pile, word) in enumerate(rows):
        declarations.append(f"; 境{i} 票面依次为 {' / '.join(pile)}，请求为 {word}")
    declarations.append("(出 用 透 在堆 (理) ([_ : 数]) : (箭 数 然否) := 数全堆)")
    names = []

    def ask(name, term):
        names.append(name)
        declarations.append(f"(出 用 透 {name} (理) () : 然否 := {term})")

    for k in range(length):
        declarations.append(
            f"(出 用 透 资格{k} (理) ([w : 数] [x : 数]) : 然否 := {matrix(rows, k)})")
    first = first_only or length == 2
    if first:
        later = path([f"(数取 {N} (资格{k} w))" for k in range(1, length)])
        tail = f"(函 ([w : 数]) {later})"
        params = f"{N} {M} 资格0 在堆 {tail}"
        ask("逐境可行", f"(数逐可 {params})")
        ask("可先决定", f"(数同首 {params})")
        for x in range(n):
            ask(f"共用{x+1}", f"(数守首 {params} {num(x)})")
    else:
        params = f"{N} {M} 资格0 资格1 资格2 在堆"
        ask("逐境可行", f"(数逐三 {params})")
        ask("可先决定", f"(数共报 {params})")
        for plan in product(range(n), repeat=3):
            ids = " ".join(map(num, plan))
            ask("共用" + label(plan), f"(数核报 {params} {ids})")

    # Read every complete path, including repeated IDs. A first move may
    # admit different completions once the second request is known.
    for i in range(len(rows)):
        for plan in product(range(n), repeat=length):
            steps = [f"(数钉票 {N} (资格{k} {num(i)}) {num(x)})" for k, x in enumerate(plan)]
            ask(f"境{i}路{label(plan)}", f"(数可 {path(steps)} 数全堆)")
    return "\n".join([*declarations, ")", ""]), names


def require(condition, message):
    if not condition:
        raise ValueError(message)


def native(source, names, *, sources=SOURCES):
    sources, names = tuple(sources), tuple(names)
    files = [arg for path in sources for arg in ("--wenz", path)]
    items = [arg for name in names for arg in ("--item", name)]
    cmd = [WEN, "read-bools", *files, "--wenz", "-", *items]
    run = subprocess.run(cmd, input=source, text=True, capture_output=True, timeout=90)
    if run.returncode:
        raise RuntimeError(run.stderr.strip() or "原生取票未完成。")
    result = json.loads(run.stdout)
    expected = [sha256(p.read_bytes()).hexdigest() for p in sources] + [sha256(source.encode()).hexdigest()]
    require(result["schema"] == "m0-read-bools/v1" and result["source_sha256"] == expected,
            "读到的原生稿与本次问题不符。")
    values = result["values"]
    require(set(values) == set(names) and all(type(x) is bool for x in values.values()),
            "原生回答缺项、增项或有未定值。")
    return result


def routes(rows, values, first_only=False):
    """Compare the observed paths to an independent enumeration of tuples."""
    plans = {}
    for i, (name, pile, word) in enumerate(rows):
        prefix = f"境{i}路"
        live = {key[len(prefix):] for key, ok in values.items() if ok and key.startswith(prefix)}
        expected = {label(chosen) for chosen, _ in assignments(pile, word)}
        require(live == expected, f"{name} 的原生路径与按票号复算不符。")
        plans[name] = sorted(live)
    width = 1 if first_only or len(rows[0][2]) == 2 else 3
    options = {key: {p[:width] for p in choices} for key, choices in plans.items()}
    common = set.intersection(*options.values())
    pinned = {key[2:] for key, ok in values.items() if key.startswith("共用") and ok}
    require(values["逐境可行"] == all(options.values()), "逐境可行性与分法不符。")
    require(values["可先决定"] == bool(common) and common == pinned, "共同决定与逐境分法不符。")
    return plans, options


def policy_source(rows, decision, first_only=False):
    """Compile a receiver using just the answers. Only its checker can inspect a world."""
    if decision["kind"] == "rule":
        asks, replies = (), {"": decision["choices"][0]}
    elif decision["kind"] == "needsSignal" and decision["supplement"]:
        asks, replies = (decision["supplement"][k] for k in ("ask", "reply"))
    else:
        raise ValueError("没有可以交出的办法。")
    n, length = len(rows[0][1]), len(rows[0][2])
    N, M = num(n), num(len(rows))
    width = 1 if first_only or length == 2 else 3
    source = [questions(rows, first_only)[0], "(子 TICKET-POLICY",
              "; 原生票号从零起。核验范围仅为所列各处境。"]
    if width == 1 and asks:
        source.append("; 此选法要求先知道下面的答案。原时序下甲先领票，届时还没有这些消息。")
    inputs = []
    for i, q in enumerate(asks):
        source.append(f"; 答{i} 问{q}吗" if q == "下一位是乙" else
                      f"; 答{i} 问{q[0]}在此表可用第{q[1]}张吗")
        if q == "下一位是乙":
            yes = predicate(i for i, (_, _, word) in enumerate(rows) if word[1] == "B")
            inputs.append(f"({yes} w)")
        else:
            inputs.append(f"(资格{'ABC'.index(q[0])} w {num(int(q[1]) - 1)})")
    params = " ".join(f"[答{i} : 然否]" for i in range(len(asks)))

    def choose(k, prefix=""):
        if len(prefix) == len(asks):
            # An unoccupied code cannot silently select a real ticket.
            return num(int(replies[prefix][k])-1) if prefix in replies else N
        return (f"(析 答{len(prefix)} : (函 ([_ : 然否]) 数) "
                f"[真然 () => {choose(k, prefix+'是')}] [假然 () => {choose(k, prefix+'否')}])")

    steps = []
    for k in range(length):
        if k < width:
            source.append(f"(出 用 透 交第{k+1}票 (理) ({params}) : 数 := {choose(k)})")
            call = f"(交第{k+1}票 {' '.join(inputs)})" if asks else f"交第{k+1}票"
            steps.append(f"(数钉票 {N} (资格{k} w) {call})")
        else:
            steps.append(f"(数取 {N} (资格{k} w))")
    term = f"(数各境 {M} (函 ([w : 数]) (数可 {path(steps)} (在堆 w))))"
    source.extend([f"(出 用 透 交后可行 (理) () : 然否 := {term})",
                   check("接手律", "交后可行", True), ")", ""])
    return "\n".join(source)


def lean_diagnoses(tables):
    """Ask Dao to diagnose action matrices. No state labels or expected choices supplied."""
    formal = ROOT / "formal"
    proof = ROOT / "wen/proofs/TicketHandoff.lean"
    with tempfile.TemporaryDirectory(prefix="ticket-") as folder:
        src, dst = Path(folder) / "jobs.json", Path(folder) / "reply.json"
        src.write_text(json.dumps(tables), encoding="utf-8")
        run = subprocess.run([os.environ.get("WEN_LEAN", "lean"), "-j1", "-DwarningAsError=true",
                              "--run", proof, src, dst], cwd=formal, encoding="utf-8",
                             env={**os.environ, "LEAN_PATH": str(formal / ".lake/build/lib/lean")},
                             capture_output=True, timeout=90)
        if run.returncode:
            raise RuntimeError("请先在 formal 下构建 Dao.Core.Kernel.ResponseDiagnosis。\n"
                               + run.stdout + run.stderr)
        replies = json.loads(dst.read_text(encoding="utf-8"))
        require(len(replies) == len(tables), "Lean 返回了不同数量的诊断。")
        return replies, run.stdout
