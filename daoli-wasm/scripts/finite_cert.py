"""Construct the compact finite-witness DCERT-v1 grammar and check its seven templates."""
from hashlib import sha256
from heapq import heappop, heappush
from pathlib import Path
from tempfile import TemporaryDirectory

from finite_rows import load_rows
from phase4b_wire import C, V, Wire, app, elaborate, lam, pi, prop

SOURCE = Path(__file__).with_name("cert_sources") / "Finite.lean"
ROOT = "FW.target_b_replay_and_kernel_soundness"
HEADER = b"DCERT\x01\x01\x00\x00\x00"
ARITIES = (3, 2, 4, 5, 8, 4, 4)


def compress(streams):
    """Replace recurring adjacent byte pairs by a shared, acyclic substring dictionary."""
    cells, prev, following, heads = [], [], [], []
    locations = {}

    def register(i):
        if i >= 0 and following[i] >= 0:
            pair = cells[i], cells[following[i]]
            locations.setdefault(pair, set()).add(i)

    def unregister(i):
        if i >= 0 and following[i] >= 0:
            locations[cells[i], cells[following[i]]].discard(i)

    for stream in streams:
        head = len(cells)
        heads.append(head)
        for b in stream:
            index = len(cells)
            prev.append(index - 1 if index > head else -1)
            following.append(index + 1)
            cells.append(b)
        following[-1] = -1
        for i in range(head, len(cells)):
            register(i)

    heap = []
    for pair, occurrences in locations.items():
        heappush(heap, (-len(occurrences), pair))
    segments = []
    while heap:
        minus_count, pair = heappop(heap)
        matches = locations[pair]
        if -minus_count != len(matches):
            continue
        if len(matches) < 2:
            break
        code = 256 + len(segments)
        segments.append(pair)
        touched = set()
        for i in sorted(matches):
            j = following[i]
            if j < 0 or (cells[i], cells[j]) != pair:
                continue
            before, after = prev[i], following[j]
            for pos in (before, i, j):
                unregister(pos)
            cells[i] = code
            following[i] = after
            if after >= 0:
                prev[after] = i
            following[j] = prev[j] = -1
            for pos in (before, i):
                register(pos)
                if pos >= 0 and following[pos] >= 0:
                    touched.add((cells[pos], cells[following[pos]]))
        for key in touched:
            heappush(heap, (-len(locations[key]), key))

    result = []
    for i in heads:
        row = []
        while i >= 0:
            row.append(cells[i])
            i = following[i]
        result.append(row)
    # Check the optimizer independently against every input before emitting terms.
    dictionary = [bytes([i]) for i in range(256)]
    for a, b in segments:
        dictionary.append(dictionary[a] + dictionary[b])
    for raw, row in zip(streams, result, strict=True):
        if raw != b"".join(dictionary[i] for i in row):
            raise ValueError("corrupt compressed witness payload")
    return segments, result


def rope(seq):
    groups = []
    for token in reversed(seq):
        if token >= 256:
            groups.append((0, f"seg{token}"))
        else:
            depth, rest = groups.pop() if groups and groups[-1][0] < 4 else (0, "Rope.empty")
            groups.append((depth + 1, f"(Rope.byte Digit.x{token >> 4:x} Digit.x{token & 15:x} {rest})"))

    def join(parts):
        if len(parts) == 1:
            return parts[0]
        mid = len(parts) // 2
        return f"(Rope.join {join(parts[:mid])} {join(parts[mid:])})"

    return join([term for _, term in reversed(groups)])


def table_source(rows):
    # Factor each checked row at DCERT grammar boundaries. The independent
    # goal supplies the closed proposition. The witness is constructed from
    # that type and the measured Boolean arguments, without a proof-byte ROM.
    streams = {}
    keys = set()
    clean = b"\x01" + bytes(8)
    binder = lambda tag: bytes([tag, 4]) + clean * 2
    var0 = bytes([1]) + bytes(4)
    prop_bytes = bytes(2)
    false_ty = binder(3) + prop_bytes + var0
    true_proof = binder(4) + prop_bytes + binder(4) + var0 * 2
    stem = b"finite_refutation_"
    for kind, mask, raw, goal in rows:
        width = ARITIES[kind - 5]
        bits = [(mask >> i) & 1 for i in range(width)]
        profile = bytes(48 + bit for bit in bits)
        frame, goal = bytes(raw), bytes(goal)
        for data in (frame, goal):
            if not data.startswith(HEADER + kind.to_bytes(4, "little")) or data[-32:] != sha256(data[:-32]).digest():
                raise ValueError(f"invalid checked row {(kind, mask)}")
        prelude, rest = goal[14:-32].split(stem + profile, 1)
        declaration = bytes(8) + clean + bytes(5)
        prefix = declaration + binder(3)
        suffix = false_ty + prop_bytes
        if not rest.startswith(prefix) or not rest.endswith(suffix):
            raise ValueError("unexpected goal declaration")
        closed = rest[len(prefix):-len(suffix)]
        args = b"".join(bytes([2]) + (bit + 2).to_bytes(4, "little") + bytes(8) for bit in bits)
        call = bytes([5]) * (width + 1) + var0
        body = binder(4) + closed + call + args + true_proof
        if frame[:-32] != goal[:-34] + body:
            raise ValueError(f"witness differs from the closed goal / measured argument layout {(kind,mask)}")
        streams.update({f"prelude{kind}": prelude + stem, f"call{kind}": call,
                        f"domain{kind}x{mask}": closed, f"digest{kind}x{mask}": frame[-32:]})
        keys.add((kind,mask))
    if len(keys) != 73 or len(rows) != 73:
        raise ValueError("expected 73 distinct witness rows")
    streams.update(piHead=declaration + binder(3), falseTy=false_ty, lamHead=binder(4), trueProof=true_proof,
                   off=bytes([2,2])+bytes(11), on=bytes([2,3])+bytes(11))
    segments, compressed = compress(list(streams.values()))
    lines = ["namespace FW", "noncomputable section"]
    for i, pair in enumerate(segments, 256):
        lines.append(f"def seg{i} : Rope := {rope(pair)}")
    for name, sequence in zip(streams, compressed, strict=True):
        lines.append(f"def {name} : Rope := {rope(sequence)}")

    def trie(field, kind, width, bit=0, mask=0):
        if bit == width:
            return f"(Trie.entry {field}{kind}x{mask})" if (kind, mask) in keys else "Trie.absent"
        lo = trie(field, kind, width, bit+1, mask)
        hi = trie(field, kind, width, bit+1, mask | (1 << bit))
        return "Trie.absent" if lo == hi == "Trie.absent" else f"(Trie.split {lo} {hi})"

    for field in ("domain", "digest"):
        for k, width in enumerate(ARITIES, 5):
            lines.append(f"def {field}Trie{k} : Trie := {trie(field,k,width)}")
        lines.append(f"def {field} (cl : ClaimCore) := findRow (Kind.rec " +
                     " ".join(f"{field}Trie{k}" for k in range(5,12)) + " (kind cl)) (profile cl)")
    for field in ("prelude", "call"):
        lines.append(f"def {field} (cl : ClaimCore) : Rope := Kind.rec " +
                     " ".join(f"{field}{k}" for k in range(5,12)) + " (kind cl)")
    lines.append("""
def arguments : List Bool → Rope :=
  List.rec .empty (fun b _ tail => Rope.join (Bool.rec off on b) tail)

-- Check magic/version/root, both declarations, the independently expected
-- domain, lambda and witness arguments, then the pinned digest and EOF.
def layout (cl : ClaimCore) : List Rope :=
  [octets header, octets (rootWord cl), prelude cl, octets (measurement (profile cl)),
   piHead, domain cl, falseTy, lamHead, domain cl, call cl, arguments (profile cl), trueProof, digest cl]

-- Prove the framing lemma once with the layout abstract, then specialize
-- both public algorithms to the concrete wire grammar above.
def emitWith (fields : ClaimCore → List Rope) (m : FinModel) (cl : ClaimCore) :=
  emitRow (fields cl) m cl
def checkWith (fields : ClaimCore → List Rope) (budget : Nat) (goal : Goal) (bytes : Bytes) : Result Effect :=
  Goal.rec (fun cl => acceptRow (fields cl) (violation cl) budget bytes) goal
def boundWith (fields : ClaimCore → List Rope) (_m : FinModel) (cl : ClaimCore) :=
  byteBudget (fields cl)

theorem framing (fields : ClaimCore → List Rope) (m : FinModel) (cl : ClaimCore)
    (hn : NonDegenerate m cl) (hi : IndicesInBounds m) (hr : b1_replay m cl = true) :
    ∃ bytes, emitWith fields m cl = .ok bytes ∧
      checkWith fields (boundWith fields m cl) (negated_closed_goal cl) bytes = .ok .cleanS1 :=
  ⟨emitParts (fields cl), emitOK (fields cl) m cl hn hi hr,
   acceptOK (fields cl) (violation cl) (firstOfBoth _ _ hr)⟩

def emit_dcert_bytes := emitWith layout
def budget_for := boundWith layout
def kernel_check_bytes := checkWith layout

theorem target_b_replay_and_kernel_soundness (m : FinModel) (cl : ClaimCore)
    (hn : NonDegenerate m cl) (hi : IndicesInBounds m) (hr : b1_replay m cl = true) :
    ∃ bytes, emit_dcert_bytes m cl = .ok bytes ∧
      kernel_check_bytes (budget_for m cl) (negated_closed_goal cl) bytes = .ok .cleanS1 :=
  framing layout m cl hn hi hr
end
end FW
""")
    return "\n".join(lines)


def expected_goal():
    model, claim, raw, effect = map(C, ["FW.FinModel", "FW.ClaimCore", "FW.Bytes", "FW.Effect"])
    boolean, yes = C("Bool"), C("Bool.true")
    result = lambda ty: app(C("FW.Result"), ty)
    ok = lambda ty, val: app(C("FW.Result.ok"), ty, val)
    eq = lambda ty, l, r: app(C("Eq", 1), ty, l, r)
    # Inside Exists: bytes, hr, hi, hn, cl, m.
    emitted = app(C("FW.emit_dcert_bytes"), V(5), V(4))
    budget = app(C("FW.budget_for"), V(5), V(4))
    checked = app(C("FW.kernel_check_bytes"), budget, app(C("FW.negated_closed_goal"), V(4)), V(0))
    both = app(C("And"), eq(result(raw), emitted, ok(raw, V(0))),
               eq(result(effect), checked, ok(effect, C("FW.Effect.cleanS1"))))
    witness = app(C("Exists", 1), raw, lam(raw, both))
    replay = eq(boolean, app(C("FW.b1_replay"), V(3), V(2)), yes)
    bounds = app(C("FW.IndicesInBounds"), V(2))
    regular = app(C("FW.NonDegenerate"), V(1), V(0))
    return pi(model, pi(claim, pi(regular, pi(bounds, pi(replay, witness)))))


def certificates(rows=None):
    with TemporaryDirectory(prefix="finite-proof-") as directory:
        source = Path(directory) / "FiniteCertificate.lean"
        source.write_text(SOURCE.read_text() + "\n" + table_source(load_rows() if rows is None else rows))
        declarations = elaborate(source, [ROOT])
    wire = Wire()
    for decl in declarations:
        wire.add_elaborated(decl)
    wrong = pi(prop, V(0))
    return wire.bundle(ROOT), wire.goal(expected_goal()), wire.goal(wrong), ROOT


def audit_export(exported, rows):
    """Reduce the *op 2 output*, comparing each refuting mask's complete certificate."""
    import json
    import subprocess
    from phase4b_wire import LEAN

    row_bytes = {(kind, mask): bytes(data) for kind, mask, data, _ in rows}
    expected = []
    calls = []
    names = ("modal", "enriched", "gfp", "clocks", "coupled", "param", "anti")
    for kind, (name, width) in enumerate(zip(names, ARITIES, strict=True), 5):
        for mask in range(1 << width):
            fields = ["DaoliKernelExport.Bool." + ("true" if (mask >> bit) & 1 else "false")
                      for bit in range(width)]
            calls.append(f"#auditFinite DaoliKernelExport.FW.ClaimCore.{name} {' '.join(fields)}")
            expected.append((kind, mask, row_bytes.get((kind, mask))))
    with TemporaryDirectory(prefix="finite-row-audit-") as work:
        path = Path(work) / "Audit.lean"
        host = SOURCE.parent.parent / "phase4b_audit_rows.lean"
        path.write_text("import Lean\n" + Path(exported).read_text() + "\n"
                        + host.read_text() + "\nset_option maxHeartbeats 0\nset_option maxRecDepth 50000\n"
                        + "\n".join(calls))
        result = subprocess.run([LEAN, "-DwarningAsError=true", path], check=False,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        lines = result.stdout.splitlines()
        if result.returncode:
            errors = [line for line in lines if "error:" in line or "warning:" in line]
            raise RuntimeError("\n".join(errors[:10]) or result.stdout[-1000:])
        report = f"'DaoliKernelExport.{ROOT}' does not depend on any axioms"
        if not lines or lines[0] != report or len(lines) != len(expected) + 1:
            raise RuntimeError("incomplete finite row reports from the exported program")
        for (kind, mask, data), line in zip(expected, lines[1:], strict=True):
            if data is None:
                if line != "REFUSED":
                    raise ValueError(f"unexpected acceptance of {(kind, mask)}")
            elif line == "REFUSED" or bytes(json.loads(line)) != data:
                raise ValueError(f"emitter divergence on {(kind, mask)}")
    print(f"PASS exported T3 replay/emission: {len(expected)} masks, "
          f"{len(row_bytes)} byte-exact DCERTs, {len(expected) - len(row_bytes)} refusals")


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-export", type=Path, required=True)
    parser.add_argument("rows", nargs="?", type=Path)
    args = parser.parse_args()
    audit_export(args.audit_export, json.loads(args.rows.read_text()) if args.rows else load_rows())
