#!/usr/bin/env python3
"""撤去临时副本中的一个部件，检查三条现有调用路径还能否复算旧例。

只检查这三张图的两项判别。需已构建的 VerdictKernel、VerdictWasmModule、两个 WASM 和 Node。
这是已知答案的工程对照，不签发凭据，也不检查全部可行的替代加载方式。
"""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "wen/scripts"))
import verify_verified_verdict_wasm as parity  # noqa: E402


# mirror/tests/test_wen4_bridge.py 中的 non_bc。前两例两列同答，第三例分答。
NON_BC = {"name": "non_bc", "payload": {"num_nodes": 4, "anchor": 2,
          "policy_mask": 1, "shield_mask": 12, "edges": [[1, 3]]}}
EXPECTED = {"golden": (True, True), "crossing": (False, False), "non_bc": (False, True)}


def read_route(cmd, payload, cases, missing, env=None):
    proc = subprocess.run(cmd, cwd=parity.REPO_ROOT / "formal", env=env, input=payload,
                          capture_output=True, text=True, timeout=90)
    if missing is not None:
        code = "ERR_MODULE_NOT_FOUND" if missing.suffix == ".mjs" else "ENOENT"
        if (proc.returncode != 1 or proc.stdout or code not in proc.stderr
                or str(missing) not in proc.stderr):
            raise RuntimeError(f"未复现指定缺件 {missing.name} 的错误 {code}。\n{proc.stderr}")
        return code
    if proc.returncode:
        raise RuntimeError(proc.stderr)
    rows = json.loads(proc.stdout)["wire_certs"]
    if len(rows) != len(cases):
        raise ValueError("接线图结果数不符。")
    answers = []
    for row, case in zip(rows, cases):
        cut, path = row["check_cut_mask"], row["check_taint_path"]
        want_cut, want_path = EXPECTED[case["name"]]
        if row["ok"] is not True or cut is not want_cut or path is not want_path:
            raise ValueError(f"{case['name']} 与历史判别不符，得到 {row}")
        answers.append(f"{int(cut)}{int(path)}")
    return ",".join(answers)


def replay(tmp, dist):
    node = parity.emitter._resolve_node_bin()
    lean, env = parity.vkp._find_lean_env()
    source = tmp / "Run.lean"
    host = Path(shutil.copyfile(parity.HOST_MJS_PATH, tmp / parity.HOST_MJS_PATH.name))
    routes = []
    for label, runner, name in (
        ("Rust", parity._RUST_NODE_RUNNER_JS, parity.vkp.WASM_PATH.name),
        ("Lean", parity._VERIFIED_NODE_RUNNER_JS, parity.VERIFIED_WASM_DEFAULT.name),
    ):
        js = tmp / f"{label}.mjs"
        js.write_text(runner, encoding="utf-8")
        wasm = tmp / name
        shutil.copyfile(dist / name, wasm)
        routes.append((wasm, [node, "--no-maglev", js, host, wasm]))

    def run(label, cases, missing=None):
        batch = dict(scalars=[], wire_certs=cases, verdicts=[], cut_cases=[])
        payload = json.dumps(parity._stringify_batch_for_node(batch))
        source.write_text(parity.vkp._build_lean_script(batch), encoding="utf-8")
        results = [read_route(cmd, payload, cases, missing if missing in (host, wasm) else None)
                   for wasm, cmd in routes]
        results.append(read_route(lean + ["--run", source], None, cases, None, env))
        print(label, *results, sep="\t")

    old = {row["name"]: row for row in parity.vkp._build_cases()["wire_certs"]}
    cases = [old["golden"], old["crossing"]]
    print("每对依次是 check_cut_mask、check_taint_path。先读 golden、crossing，随后加读 non_bc。")
    print("部件变化\tRust WASM\tLean WASM\t原生 Lean")
    run("起初", cases)
    cases.append(NON_BC)
    rust, verified = (wasm for wasm, _ in routes)
    for part in (rust, verified, host):
        saved = part.rename(tmp / "saved")
        run(f"撤去 {part.name}", cases, part)
        if part == verified:
            # Generate from the surviving Lean module. The old binary is only
            # read afterwards for comparison, never used to produce the new one.
            verified.write_bytes(parity.emitter.emit_wasm_bytes_from_lean())
            if verified.read_bytes() != saved.read_bytes():
                raise ValueError("从 Lean 重新生成的 WASM 与原件不同。")
            run("从 Lean 重新生成", cases)
            saved.rename(tmp / "reference.wasm")
        else:
            saved.rename(part)
            run(f"恢复 {part.name}", cases)
    # The regenerated version is now the only WASM implementation left.
    rust.rename(tmp / "saved_rust")
    run("重建后再撤去 Rust", cases, rust)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dist", type=Path, default=parity.VERIFIED_WASM_DEFAULT.parent,
                        help="两个现成 WASM 所在的目录，默认 wen/web/dist")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="replay_routes_") as name:
        replay(Path(name).resolve(), args.dist)
