#!/usr/bin/env python3
"""Multi-engine bit-exact differential verification for `daoli_verified_dcert_parser.wasm`.

Compares ALL 23 real `.dcert` fixtures, synthetic valid vectors (all 5 decl kinds, all 7
term tags 0..6, all 5 level tags 0..4, multi-byte UTF-8, non-zero `in_ptr`, boundary
`out_ptr`), and adversarial fail-closed negative vectors (bounds overflow, truncation,
bad magic/version, trailing bytes, invalid UTF-8 / overlong / surrogate / >U+10FFFF,
unsorted/duplicate taint sets, arity > 256, bad role > 7, unknown tags) across 3 engines:

  1. Lean-compiled `daoli_verified_dcert_parser.wasm` on Node/V8 (`--no-maglev`),
     including full 64 KiB linear-memory framing and zero-write verification on rejection;
  2. `#[]` zero-axiom Lean 4 specification `Dao.Alignment.Runtime.DcertWasmParser.parseDcertSpec`
     via `lean --run`;
  3. Standalone independent pure-Python 3 reference decoder (`struct` + CPython strict
     UTF-8 decoder + `hashlib.sha256`, zero dependency on `history/`).

Pure Python 3 standard library only. Zero floats, zero bare `assert` statements,
zero semicolons, <= 100 columns, and zero host-path leaks in JSON outputs.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from typing import Any, Sequence


REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "wen" / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "wen" / "scripts"))

import emit_verified_dcert_parser_wasm as emitter  # noqa: E402


HOST_MJS_PATH = REPO_ROOT / "wen" / "runtime" / "daoli_host.mjs"
VERIFIED_WASM_DEFAULT = REPO_ROOT / "wen" / "web" / "dist" / "daoli_verified_dcert_parser.wasm"
FIXTURES_DIR = REPO_ROOT / "wen" / "tests" / "fixtures"

_NODE_DIFF_JS = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [hostPath, wasmPath] = process.argv.slice(2);
const cases = JSON.parse(readFileSync(0, 'utf8'));
const { scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);

const wasmBytes = new Uint8Array(readFileSync(wasmPath));
if (!WebAssembly.validate(wasmBytes)) {
  throw new Error('daoli_verified_dcert_parser.wasm failed WebAssembly.validate');
}
scanZeroFloatWasm(wasmBytes, 'daoli_verified_dcert_parser.wasm');
const mod = new WebAssembly.Module(wasmBytes);
const imports = WebAssembly.Module.imports(mod);
if (imports.length !== 0) {
  throw new Error(`Expected 0 imports, got ${imports.length}`);
}

const inst = await WebAssembly.instantiate(mod, {});
const e = inst.exports;
if (!(e.memory instanceof WebAssembly.Memory) || e.memory.buffer.byteLength !== 65536) {
  throw new Error(`Expected 1-page (65536B) memory, got ${e.memory?.buffer?.byteLength}`);
}

const SENTINEL = 0xA5;

function hexToBytes(hex) {
  const n = Math.trunc(hex.length / 2);
  const out = new Uint8Array(n);
  for (let i = 0; i < n; i += 1) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

const results = [];
for (const c of cases) {
  const memU8 = new Uint8Array(e.memory.buffer);
  memU8.fill(SENTINEL);
  const data = hexToBytes(c.hex);
  const inPtr = c.in_ptr;
  const len = c.len;
  const outPtr = c.out_ptr;
  if (inPtr >= 0 && inPtr + data.length <= 65536) {
    memU8.set(data, inPtr);
  }
  const before = new Uint8Array(memU8);
  const rc = e.parse_dcert_bin(inPtr, len, outPtr);
  const after = new Uint8Array(e.memory.buffer);

  let framingOk = true;
  if (rc === 0) {
    for (let i = 0; i < 65536; i += 1) {
      if (after[i] !== before[i]) {
        framingOk = false;
        break;
      }
    }
    results.push({ name: c.name, rc, framing_ok: framingOk, summary: null });
  } else {
    for (let i = 0; i < 65536; i += 1) {
      if (i >= outPtr && i < outPtr + 40) {
        continue;
      }
      if (after[i] !== before[i]) {
        framingOk = false;
        break;
      }
    }
    const dv = new DataView(e.memory.buffer);
    const summary = {
      version: dv.getUint32(outPtr + 0, true),
      root_id: dv.getUint32(outPtr + 4, true),
      decl_count: dv.getUint32(outPtr + 8, true),
      payload_bytes: dv.getUint32(outPtr + 12, true),
      trailer_offset: dv.getUint32(outPtr + 16, true),
      def_count: dv.getUint32(outPtr + 20, true),
      thm_count: dv.getUint32(outPtr + 24, true),
      ind_count: dv.getUint32(outPtr + 28, true),
      offer_count: dv.getUint32(outPtr + 32, true),
      reading_count: dv.getUint32(outPtr + 36, true),
    };
    results.push({ name: c.name, rc, framing_ok: framingOk, summary });
  }
}

process.stdout.write(JSON.stringify({ ok: true, results }));
"""

_LEAN_SPEC_DRIVER = r"""import Dao.Alignment.Runtime.DcertWasmParser

open Dao.Alignment.Runtime.DcertWasmParser

private def hexNib (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

private def parseHexChars : List Char → List Nat → List Nat
  | c1 :: c2 :: rest, acc => parseHexChars rest ((hexNib c1 * 16 + hexNib c2) :: acc)
  | _, acc => acc.reverse

private def parseHex (s : String) : List Nat :=
  parseHexChars s.toList []

private def fmtSummary (s : DcertSummary) : String :=
  s!"{s.version},{s.rootId},{s.declCount},{s.payloadBytes},{s.trailerOffset}," ++
  s!"{s.defCount},{s.thmCount},{s.indCount},{s.offerCount},{s.readingCount}"

def main (args : List String) : IO Unit := do
  match args with
  | [inPath] =>
    let txt ← IO.FS.readFile inPath
    for line in txt.splitOn "\n" do
      if !line.isEmpty then
        let parts := line.splitOn "\t"
        match parts with
        | [name, hexStr] =>
          let bs := parseHex hexStr
          match parseDcertSpec bs with
          | none => IO.println s!"{name}\tNONE"
          | some s => IO.println s!"{name}\tSOME\t{fmtSummary s}"
        | _ => pure ()
  | _ => throw (IO.userError "usage: LeanDcertSpecDriver <tsv_path>")
"""


def _u32(v: int) -> bytes:
    return struct.pack("<I", v)


def _u64(v: int) -> bytes:
    return struct.pack("<Q", v)


def _wstr_raw(raw: bytes) -> bytes:
    return _u32(len(raw)) + raw


def _wstr(text: str) -> bytes:
    return _wstr_raw(text.encode("utf-8"))


def _taint(
    stratum: int = 1,
    offers: Sequence[int] = (),
    eff_vars: Sequence[int] = (),
) -> bytes:
    out = bytes([stratum])
    out += _u32(len(offers)) + b"".join(_u32(x) for x in offers)
    out += _u32(len(eff_vars)) + b"".join(_u32(x) for x in eff_vars)
    return out


def _lvl_zero() -> bytes:
    return bytes([0])


def _lvl_succ(a: bytes) -> bytes:
    return bytes([1]) + a


def _lvl_max(a: bytes, b: bytes) -> bytes:
    return bytes([2]) + a + b


def _lvl_imax(a: bytes, b: bytes) -> bytes:
    return bytes([3]) + a + b


def _lvl_param(idx: int) -> bytes:
    return bytes([4]) + _u32(idx)


def _wrap_dcert(
    decls_bytes: bytes,
    decl_count: int,
    *,
    root_id: int = 1,
    magic: bytes = b"DCERT\x01",
    version: int = 1,
    extra_payload: bytes = b"",
) -> bytes:
    payload = magic + _u32(version) + _u32(root_id) + _u32(decl_count)
    payload += decls_bytes + extra_payload
    digest = hashlib.sha256(payload).digest()
    return payload + digest


def _mk_offer_decl(
    decl_id: int,
    name_bytes: bytes,
    summary_bytes: bytes,
    *,
    revocable_byte: int = 1,
) -> bytes:
    return (
        bytes([4])
        + _u32(decl_id)
        + _wstr_raw(name_bytes)
        + _wstr_raw(summary_bytes)
        + bytes([revocable_byte])
    )


def _mk_reading_decl(decl_id: int, name_bytes: bytes, summary_bytes: bytes) -> bytes:
    return bytes([5]) + _u32(decl_id) + _wstr_raw(name_bytes) + _wstr_raw(summary_bytes)


def _mk_def_decl(
    decl_id: int,
    name: str,
    ty: bytes,
    val: bytes,
    *,
    univ_arity: int = 0,
    eff_arity: int = 0,
    taint: bytes | None = None,
    constraints: Sequence[tuple[int, bytes]] = (),
) -> bytes:
    ef = taint if taint is not None else _taint(1)
    cs = _u32(len(constraints)) + b"".join(_u32(p) + lv for p, lv in constraints)
    return (
        bytes([1])
        + _u32(decl_id)
        + _wstr(name)
        + _u32(univ_arity)
        + _u32(eff_arity)
        + ef
        + bytes([0, 0])
        + cs
        + ty
        + val
    )


def _mk_thm_decl(
    decl_id: int,
    name: str,
    ty: bytes,
    val: bytes,
    *,
    taint: bytes | None = None,
) -> bytes:
    ef = taint if taint is not None else _taint(1)
    return (
        bytes([2])
        + _u32(decl_id)
        + _wstr(name)
        + _u32(0)
        + _u32(0)
        + ef
        + bytes([0])
        + _u32(0)
        + ty
        + val
    )


def _mk_ind_decl(decl_id: int, name: str, ctors: Sequence[tuple[int, str, bytes]]) -> bytes:
    cbytes = _u32(len(ctors)) + b"".join(_u32(cid) + _wstr(cn) + cty for cid, cn, cty in ctors)
    return (
        bytes([3])
        + _u32(decl_id)
        + _wstr(name)
        + _u32(0)
        + _u32(0)
        + _taint(1)
        + _u32(0)
        + _u64(0)
        + _wstr("rec_" + name)
        + _u32(0)
        + bytes([0]) + _lvl_zero()
        + cbytes
    )


def _build_all_terms_exerciser() -> bytes:
    """Build a syntactically valid term tree exercising ALL 7 Daoli-uCIC term tags (0..6)."""
    t_var = bytes([1]) + _u32(0)
    t_sort = bytes([0]) + _lvl_imax(_lvl_max(_lvl_succ(_lvl_zero()), _lvl_param(0)), _lvl_zero())
    t_const = (
        bytes([2])
        + _u32(1)
        + _u32(1) + _lvl_zero()
        + _u32(1) + _taint(2, offers=(10, 20), eff_vars=(0,))
    )
    t_pi = bytes([3, 7]) + _taint(1) + _taint(2, offers=(10,)) + t_sort + t_var
    t_lam = bytes([4, 0]) + _taint(1) + _taint(1) + t_const + t_pi
    t_app = bytes([5]) + t_lam + t_var
    t_let = bytes([6]) + t_sort + t_app + t_var
    return t_let


def collect_test_vectors() -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Return `(differential_cases, wasm_only_bounds_cases)`."""
    cases: list[dict[str, Any]] = []

    # 1. All 23 real `.dcert` fixtures at both (0, 32768) and shifted (137, 65496).
    fixture_files = sorted(FIXTURES_DIR.glob("*.dcert")) + sorted(
        (FIXTURES_DIR / "step5b").glob("*.dcert")
    )
    for fp in fixture_files:
        rel = fp.relative_to(FIXTURES_DIR).as_posix()
        raw = fp.read_bytes()
        cases.append({
            "name": f"fixture:{rel}:base0",
            "bytes": raw,
            "in_ptr": 0,
            "len": len(raw),
            "out_ptr": 32768,
            "expect_accept": True,
            "check_referee": True,
        })
        cases.append({
            "name": f"fixture:{rel}:shifted137",
            "bytes": raw,
            "in_ptr": 137,
            "len": len(raw),
            "out_ptr": 65496,
            "expect_accept": True,
            "check_referee": True,
        })

    # 2. Synthetic valid vectors covering all 5 decl kinds, all 7 terms, all 5 levels, UTF-8.
    empty_cert = _wrap_dcert(b"", 0, root_id=7)
    cases.append({
        "name": "synth:empty_min50",
        "bytes": empty_cert,
        "in_ptr": 0,
        "len": len(empty_cert),
        "out_ptr": 32768,
        "expect_accept": True,
        "check_referee": True,
    })
    cases.append({
        "name": "synth:empty_exact_32768_end",
        "bytes": empty_cert,
        "in_ptr": 32768 - len(empty_cert),
        "len": len(empty_cert),
        "out_ptr": 65496,
        "expect_accept": True,
        "check_referee": True,
    })

    big_term = _build_all_terms_exerciser()
    all5_decls = (
        _mk_def_decl(
            1,
            "def_α",
            bytes([0]) + _lvl_zero(),
            big_term,
            univ_arity=1,
            eff_arity=1,
            taint=_taint(2, offers=(10, 20), eff_vars=(0,)),
            constraints=((0, _lvl_zero()),),
        )
        + _mk_thm_decl(2, "thm_β", bytes([0]) + _lvl_zero(), bytes([1]) + _u32(0))
        + _mk_ind_decl(
            3,
            "Ind_γ",
            (
                (100, "c0", bytes([0]) + _lvl_zero()),
                (101, "c1", bytes([1]) + _u32(0)),
            ),
        )
        + _mk_offer_decl(4, "off_中".encode("utf-8"), "earth🌍ok".encode("utf-8"))
        + _mk_reading_decl(5, "rd_é".encode("utf-8"), "U-reading-✓".encode("utf-8"))
    )
    all5_cert = _wrap_dcert(all5_decls, 5, root_id=1)
    cases.append({
        "name": "synth:all5_decls_all7_terms_utf8",
        "bytes": all5_cert,
        "in_ptr": 64,
        "len": len(all5_cert),
        "out_ptr": 40000,
        "expect_accept": True,
        "check_referee": True,
    })

    # 3. Adversarial fail-closed negative vectors.
    neg_specs: list[tuple[str, bytes]] = [
        ("neg:empty_0b", b""),
        ("neg:truncated_49b", empty_cert[:49]),
        ("neg:bad_magic", _wrap_dcert(b"", 0, magic=b"DCERT\x02")),
        ("neg:bad_version_0", _wrap_dcert(b"", 0, version=0)),
        ("neg:bad_version_2", _wrap_dcert(b"", 0, version=2)),
        ("neg:trailing_byte", _wrap_dcert(b"", 0, extra_payload=b"\x00")),
        ("neg:unknown_decl_tag_0", _wrap_dcert(bytes([0]) + _u32(1), 1)),
        ("neg:unknown_decl_tag_6", _wrap_dcert(bytes([6]) + _u32(1), 1)),
        ("neg:unknown_term_tag_7", _wrap_dcert(
            _mk_thm_decl(1, "t", bytes([7]), bytes([0]) + _lvl_zero()), 1
        )),
        ("neg:bad_role_slot_8", _wrap_dcert(
            _mk_thm_decl(
                1,
                "t",
                bytes([3, 8]) + _taint(1) + _taint(1) + bytes([0, 0, 0, 0]),
                bytes([0, 0]),
            ),
            1,
        )),
        ("neg:unknown_level_tag_5", _wrap_dcert(
            _mk_thm_decl(1, "t", bytes([0, 5]), bytes([0]) + _lvl_zero()), 1
        )),
        ("neg:unknown_stratum_0", _wrap_dcert(
            _mk_thm_decl(1, "t", bytes([0, 0]), bytes([0, 0]), taint=_taint(0)), 1
        )),
        ("neg:unknown_stratum_5", _wrap_dcert(
            _mk_thm_decl(1, "t", bytes([0, 0]), bytes([0, 0]), taint=_taint(5)), 1
        )),
        ("neg:bad_bool_2", _wrap_dcert(
            _mk_offer_decl(1, b"o", b"s", revocable_byte=2), 1
        )),
        ("neg:unsorted_taint_set", _wrap_dcert(
            _mk_thm_decl(1, "t", bytes([0, 0]), bytes([0, 0]), taint=_taint(2, offers=(5, 3))), 1
        )),
        ("neg:duplicate_taint_set", _wrap_dcert(
            _mk_thm_decl(1, "t", bytes([0, 0]), bytes([0, 0]), taint=_taint(2, offers=(4, 4))), 1
        )),
        ("neg:arity_257", _wrap_dcert(
            _mk_def_decl(1, "d", bytes([0, 0]), bytes([0, 0]), univ_arity=257), 1
        )),
        ("neg:utf8_lone_cont", _wrap_dcert(_mk_reading_decl(1, b"\x80", b"ok"), 1)),
        ("neg:utf8_overlong_2", _wrap_dcert(_mk_reading_decl(1, b"\xc0\xaf", b"ok"), 1)),
        ("neg:utf8_overlong_3", _wrap_dcert(_mk_reading_decl(1, b"\xe0\x80\xaf", b"ok"), 1)),
        ("neg:utf8_surrogate", _wrap_dcert(_mk_reading_decl(1, b"\xed\xa0\x80", b"ok"), 1)),
        ("neg:utf8_overlong_4", _wrap_dcert(_mk_reading_decl(1, b"\xf0\x80\x80\x80", b"ok"), 1)),
        ("neg:utf8_gt_10ffff", _wrap_dcert(_mk_reading_decl(1, b"\xf4\x90\x80\x80", b"ok"), 1)),
        ("neg:utf8_trunc_3", _wrap_dcert(_mk_reading_decl(1, b"\xe4\xb8", b"ok"), 1)),
        ("neg:fixture_payload_trunc", _wrap_dcert(all5_decls[:-1], 5, root_id=1)),
    ]
    for name, raw in neg_specs:
        cases.append({
            "name": name,
            "bytes": raw,
            "in_ptr": 0,
            "len": len(raw),
            "out_ptr": 32768,
            "expect_accept": False,
            "check_referee": True,
        })

    # 4. WASM ABI bounds/overflow fail-closed probes (must return 0 with zero writes).
    bounds_cases = [
        {"name": "bounds:in_ptr_gt_max", "bytes": empty_cert, "in_ptr": 32769,
         "len": 50, "out_ptr": 32768},
        {"name": "bounds:len_gt_max", "bytes": b"", "in_ptr": 0,
         "len": 32769, "out_ptr": 32768},
        {"name": "bounds:sum_gt_max", "bytes": b"", "in_ptr": 20000,
         "len": 12769, "out_ptr": 32768},
        {"name": "bounds:out_ptr_lt_min", "bytes": empty_cert, "in_ptr": 0,
         "len": 50, "out_ptr": 32767},
        {"name": "bounds:out_ptr_gt_max", "bytes": empty_cert, "in_ptr": 0,
         "len": 50, "out_ptr": 65497},
        {"name": "bounds:in_ptr_u32_max", "bytes": b"", "in_ptr": 0xFFFFFFFF,
         "len": 50, "out_ptr": 32768},
    ]
    return cases, bounds_cases


def _run_node_wasm(
    wasm_path: Path,
    cases: Sequence[dict[str, Any]],
    *,
    node_bin: str | Path | None = None,
    timeout_s: int = 60,
) -> dict[str, dict[str, Any]]:
    resolved_node = emitter._resolve_node_bin(node_bin)
    payload = [
        {
            "name": c["name"],
            "hex": c["bytes"].hex(),
            "in_ptr": int(c["in_ptr"]),
            "len": int(c["len"]),
            "out_ptr": int(c["out_ptr"]),
        }
        for c in cases
    ]
    with tempfile.TemporaryDirectory(prefix="diff_dcert_wasm_node_") as tmp:
        js_file = Path(tmp) / "run_diff.mjs"
        js_file.write_text(_NODE_DIFF_JS, encoding="utf-8")
        proc = subprocess.run(
            [resolved_node, "--no-maglev", str(js_file), str(HOST_MJS_PATH), str(wasm_path)],
            input=json.dumps(payload),
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip()[:400]
            raise RuntimeError(f"Node WASM runner failed ({proc.returncode}): {detail}")
        out = json.loads(proc.stdout)
        return {str(item["name"]): item for item in out["results"]}


def _run_lean_spec(
    cases: Sequence[dict[str, Any]],
    *,
    timeout_s: int = 120,
) -> dict[str, dict[str, int] | None]:
    lean_cmd, lean_env = emitter._find_lean_env(REPO_ROOT)
    with tempfile.TemporaryDirectory(prefix="diff_dcert_lean_") as tmp:
        tmp_dir = Path(tmp)
        lean_src = tmp_dir / "LeanDcertSpecDriver.lean"
        tsv_in = tmp_dir / "vectors.tsv"
        lean_src.write_text(_LEAN_SPEC_DRIVER, encoding="utf-8")
        lines = [f"{c['name']}\t{c['bytes'].hex()}" for c in cases]
        tsv_in.write_text("\n".join(lines) + "\n", encoding="utf-8")
        proc = subprocess.run(
            lean_cmd + ["--run", str(lean_src), str(tsv_in)],
            cwd=str(REPO_ROOT / "formal"),
            env=lean_env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            detail = (proc.stderr or proc.stdout or "").strip()[:400]
            raise RuntimeError(f"Lean spec driver failed ({proc.returncode}): {detail}")
        parsed: dict[str, dict[str, int] | None] = {}
        for line in proc.stdout.splitlines():
            if not line.strip():
                continue
            parts = line.split("\t")
            name = parts[0]
            if parts[1] == "NONE":
                parsed[name] = None
            elif parts[1] == "SOME" and len(parts) == 3:
                nums = [int(x) for x in parts[2].split(",")]
                parsed[name] = {
                    "version": nums[0],
                    "root_id": nums[1],
                    "decl_count": nums[2],
                    "payload_bytes": nums[3],
                    "trailer_offset": nums[4],
                    "def_count": nums[5],
                    "thm_count": nums[6],
                    "ind_count": nums[7],
                    "offer_count": nums[8],
                    "reading_count": nums[9],
                }
            else:
                raise RuntimeError(f"Malformed Lean spec output line: {line}")
        return parsed


class _PyDecodeError(Exception):
    pass


class _PyReader:
    """Standalone byte-slice cursor mirroring the canonical DCERT v1 wire format."""

    def __init__(self, buf: bytes) -> None:
        self.buf = buf
        self.pos = 0

    def remaining(self) -> int:
        return len(self.buf) - self.pos

    def read_u8(self) -> int:
        if self.pos >= len(self.buf):
            raise _PyDecodeError("eof_u8")
        v = self.buf[self.pos]
        self.pos += 1
        return v

    def read_u32(self) -> int:
        if self.pos + 4 > len(self.buf):
            raise _PyDecodeError("eof_u32")
        v = struct.unpack_from("<I", self.buf, self.pos)[0]
        self.pos += 4
        return int(v)

    def read_u64(self) -> int:
        if self.pos + 8 > len(self.buf):
            raise _PyDecodeError("eof_u64")
        v = struct.unpack_from("<Q", self.buf, self.pos)[0]
        self.pos += 8
        return int(v)

    def read_bool(self) -> bool:
        b = self.read_u8()
        if b not in (0, 1):
            raise _PyDecodeError("bad_bool")
        return b == 1

    def read_arity(self) -> int:
        v = self.read_u32()
        if v > 256:
            raise _PyDecodeError("arity_gt_256")
        return v

    def read_str(self) -> str:
        slen = self.read_u32()
        if slen > self.remaining():
            raise _PyDecodeError("eof_str")
        chunk = self.buf[self.pos : self.pos + slen]
        self.pos += slen
        try:
            return chunk.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            raise _PyDecodeError("bad_utf8") from exc


def _py_skip_taint_set(r: _PyReader) -> None:
    cnt = r.read_u32()
    if cnt * 4 > r.remaining():
        raise _PyDecodeError("eof_taint_set")
    prev: int | None = None
    for _ in range(cnt):
        x = r.read_u32()
        if prev is not None and x <= prev:
            raise _PyDecodeError("unsorted_taint_set")
        prev = x


def _py_skip_taint(r: _PyReader) -> None:
    st = r.read_u8()
    if st not in (1, 2, 3, 4):
        raise _PyDecodeError("bad_stratum")
    _py_skip_taint_set(r)
    _py_skip_taint_set(r)


def _py_skip_level(r: _PyReader) -> None:
    pending = 1
    while pending > 0:
        pending -= 1
        tag = r.read_u8()
        if tag == 0:
            continue
        if tag == 1:
            pending += 1
        elif tag in (2, 3):
            pending += 2
        elif tag == 4:
            r.read_u32()
        else:
            raise _PyDecodeError("bad_level_tag")


def _py_skip_constraints(r: _PyReader) -> None:
    cnt = r.read_u32()
    if cnt > r.remaining():
        raise _PyDecodeError("eof_constraints")
    for _ in range(cnt):
        r.read_u32()
        _py_skip_level(r)


def _py_skip_term(r: _PyReader) -> None:
    pending = 1
    while pending > 0:
        pending -= 1
        tag = r.read_u8()
        if tag == 0:
            _py_skip_level(r)
        elif tag == 1:
            r.read_u32()
        elif tag == 2:
            r.read_u32()
            lvl_cnt = r.read_u32()
            if lvl_cnt > r.remaining():
                raise _PyDecodeError("eof_const_lvls")
            for _ in range(lvl_cnt):
                _py_skip_level(r)
            eff_cnt = r.read_u32()
            if eff_cnt > r.remaining():
                raise _PyDecodeError("eof_const_effs")
            for _ in range(eff_cnt):
                _py_skip_taint(r)
        elif tag in (3, 4):
            role = r.read_u8()
            if role > 7:
                raise _PyDecodeError("bad_role")
            _py_skip_taint(r)
            _py_skip_taint(r)
            pending += 2
        elif tag == 5:
            pending += 2
        elif tag == 6:
            pending += 3
        else:
            raise _PyDecodeError("bad_term_tag")


def _run_python_referee(raw: bytes, in_ptr: int) -> dict[str, int] | None:
    """Independent pure-Python reference decoder (including SHA-256 trailer check)."""
    if len(raw) < 50 or len(raw) > 32768 or in_ptr + len(raw) > 32768:
        return None
    if raw[:6] != b"DCERT\x01":
        return None
    payload_bytes = len(raw) - 32
    payload = raw[:payload_bytes]
    if hashlib.sha256(payload).digest() != raw[payload_bytes:]:
        return None
    r = _PyReader(payload[6:])
    try:
        version = r.read_u32()
        if version != 1:
            return None
        root_id = r.read_u32()
        decl_count = r.read_u32()
        def_c = 0
        thm_c = 0
        ind_c = 0
        off_c = 0
        rd_c = 0
        for _ in range(decl_count):
            tag = r.read_u8()
            r.read_u32()
            r.read_str()
            if tag == 4:
                r.read_str()
                r.read_bool()
                off_c += 1
            elif tag == 5:
                r.read_str()
                rd_c += 1
            elif tag in (1, 2, 3):
                r.read_arity()
                r.read_arity()
                _py_skip_taint(r)
                if tag == 1:
                    r.read_bool()
                    r.read_bool()
                    _py_skip_constraints(r)
                    _py_skip_term(r)
                    _py_skip_term(r)
                    def_c += 1
                elif tag == 2:
                    r.read_bool()
                    _py_skip_constraints(r)
                    _py_skip_term(r)
                    _py_skip_term(r)
                    thm_c += 1
                else:
                    r.read_arity()
                    r.read_u64()
                    r.read_str()
                    _py_skip_constraints(r)
                    _py_skip_term(r)
                    ctor_cnt = r.read_arity()
                    for _ in range(ctor_cnt):
                        r.read_u32()
                        r.read_str()
                        _py_skip_term(r)
                    ind_c += 1
            else:
                return None
        if r.remaining() != 0:
            return None
    except _PyDecodeError:
        return None
    return {
        "version": version,
        "root_id": root_id,
        "decl_count": decl_count,
        "payload_bytes": payload_bytes,
        "trailer_offset": int(in_ptr + payload_bytes),
        "def_count": def_c,
        "thm_count": thm_c,
        "ind_count": ind_c,
        "offer_count": off_c,
        "reading_count": rd_c,
    }


def run_differential_verification(
    *,
    wasm_path: Path | None = None,
    node_bin: str | Path | None = None,
    run_lean: bool = True,
) -> dict[str, Any]:
    target_wasm = (wasm_path or VERIFIED_WASM_DEFAULT).resolve()
    if not target_wasm.is_file():
        raise RuntimeError(f"Missing WASM binary: {target_wasm.name}")

    cases, bounds_cases = collect_test_vectors()
    node_map = _run_node_wasm(target_wasm, cases + bounds_cases, node_bin=node_bin)
    lean_map = _run_lean_spec(cases) if run_lean else {}

    mismatches: list[dict[str, Any]] = []
    accept_count = 0
    reject_count = 0

    for c in cases:
        name = str(c["name"])
        in_ptr = int(c["in_ptr"])
        expect_accept = bool(c["expect_accept"])
        node_res = node_map.get(name)
        if node_res is None:
            mismatches.append({"case": name, "error": "missing_node_result"})
            continue
        if not bool(node_res["framing_ok"]):
            mismatches.append({"case": name, "error": "wasm_memory_framing_violation"})
            continue
        wasm_summary = node_res["summary"] if int(node_res["rc"]) == 1 else None
        if expect_accept and wasm_summary is None:
            mismatches.append({"case": name, "error": "unexpected_wasm_reject"})
            continue
        if (not expect_accept) and wasm_summary is not None:
            mismatches.append({"case": name, "error": "unexpected_wasm_accept"})
            continue

        if run_lean:
            lean_raw = lean_map.get(name)
            lean_shifted = (
                None
                if lean_raw is None
                else {**lean_raw, "trailer_offset": int(in_ptr + lean_raw["payload_bytes"])}
            )
            if wasm_summary != lean_shifted:
                mismatches.append({
                    "case": name,
                    "error": "wasm_vs_lean_mismatch",
                    "wasm": wasm_summary,
                    "lean": lean_shifted,
                })
                continue

        if bool(c["check_referee"]):
            ref_summary = _run_python_referee(c["bytes"], in_ptr)
            if wasm_summary != ref_summary:
                mismatches.append({
                    "case": name,
                    "error": "wasm_vs_referee_mismatch",
                    "wasm": wasm_summary,
                    "referee": ref_summary,
                })
                continue

        if expect_accept:
            accept_count += 1
        else:
            reject_count += 1

    bounds_checked = 0
    for bc in bounds_cases:
        name = str(bc["name"])
        node_res = node_map.get(name)
        if node_res is None:
            mismatches.append({"case": name, "error": "missing_bounds_node_result"})
            continue
        if int(node_res["rc"]) != 0 or not bool(node_res["framing_ok"]):
            mismatches.append({
                "case": name,
                "error": "bounds_probe_failed_open_or_mutated",
                "rc": node_res["rc"],
                "framing_ok": node_res["framing_ok"],
            })
            continue
        bounds_checked += 1

    return {
        "ok": len(mismatches) == 0,
        "engines": (
            ["node_v8_wasm", "lean_parseDcertSpec", "python_independent_decoder"]
            if run_lean
            else ["node_v8_wasm", "python_independent_decoder"]
        ),
        "total_differential_cases": len(cases),
        "accepted_cases": accept_count,
        "rejected_cases": reject_count,
        "bounds_probes_checked": bounds_checked,
        "mismatches": mismatches,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="verify-verified-dcert-parser-wasm",
        description="3-way bit-exact differential verification for daoli_verified_dcert_parser.",
    )
    parser.add_argument("--wasm", default=None, help="Optional custom WASM path.")
    parser.add_argument("--no-lean", action="store_true", help="Skip Lean spec engine.")
    parser.add_argument("--json", action="store_true", dest="as_json", help="Print JSON output.")
    args = parser.parse_args(argv)

    wasm_p = Path(args.wasm).resolve() if args.wasm else None
    try:
        report = run_differential_verification(
            wasm_path=wasm_p,
            run_lean=not bool(args.no_lean),
        )
    except Exception as exc:
        if args.as_json:
            print(json.dumps({"ok": False, "error": str(exc)}, ensure_ascii=False))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.as_json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        status = "PASS" if report["ok"] else "FAIL"
        print(
            f"VERIFIED_DCERT_PARSER_DIFF_{status}: "
            f"cases={report['total_differential_cases']} "
            f"(accept={report['accepted_cases']}, reject={report['rejected_cases']}), "
            f"bounds_probes={report['bounds_probes_checked']}, "
            f"engines={','.join(report['engines'])}, "
            f"mismatches={len(report['mismatches'])}"
        )
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
