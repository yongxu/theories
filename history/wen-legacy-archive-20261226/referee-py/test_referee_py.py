"""Independent & differential tests for the pure-Python 3.11 .dcert referee.

Must pass under `python3 -B -O -m unittest` (zero `assert` statements, zero floats).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

REFEREE_DIR = Path(__file__).resolve().parent
DAOLI_WASM_DIR = REFEREE_DIR.parent
FIXTURES_DIR = DAOLI_WASM_DIR / "tests" / "fixtures"
STEP5B_DIR = FIXTURES_DIR / "step5b"
SCRIPTS_DIR = DAOLI_WASM_DIR / "scripts"
KERNEL_WASM = (
    DAOLI_WASM_DIR
    / "target"
    / "wasm32-unknown-unknown"
    / "release"
    / "daoli_kernel_wasm.wasm"
)
PINNED_NODE = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")

if str(REFEREE_DIR) not in sys.path:
    sys.path.insert(0, str(REFEREE_DIR))

from dcert_referee import (  # noqa: E402
    DCERT_MAGIC,
    DCERT_VERSION,
    CtorInput,
    DeclDef,
    DeclInductive,
    Env,
    InductiveInput,
    KernelBudget,
    KernelError,
    Level,
    RoleSlot,
    Stratum,
    TaintEffect,
    Term,
    Totality,
    check_constraints_acyclic,
    decode_dcert,
    level_can_be_zero,
    level_eq,
    level_leq,
    verify_dcert_against_goal_bundle,
    verify_dcert_bundle,
    verify_dcert_clean_s1,
    verify_kernel_op1_frame,
    verify_kernel_op2_export_gate,
    verify_kernel_op5_frame,
    verify_kernel_op6_frame,
    is_def_eq_with_ctx,
)


def _node_bin() -> str:
    if PINNED_NODE.is_file():
        return str(PINNED_NODE)
    found = shutil.which("node")
    if found is None:
        raise RuntimeError("Node binary not found")
    return found


def _pack_u32(v: int) -> bytes:
    return struct.pack("<I", v)


def _pack_str(s: str) -> bytes:
    b = s.encode("utf-8")
    return _pack_u32(len(b)) + b


def _pack_taint_raw(stratum_u8: int, offers: list[int], eff_vars: list[int]) -> bytes:
    out = bytearray([stratum_u8])
    out.extend(_pack_u32(len(offers)))
    for o in offers:
        out.extend(_pack_u32(o))
    out.extend(_pack_u32(len(eff_vars)))
    for e in eff_vars:
        out.extend(_pack_u32(e))
    return bytes(out)


def _pack_level(lvl: Level) -> bytes:
    if lvl.kind == 0:
        return b"\x00"
    if lvl.kind == 1 and lvl.a is not None:
        return b"\x01" + _pack_level(lvl.a)
    if lvl.kind == 2 and lvl.a is not None and lvl.b is not None:
        return b"\x02" + _pack_level(lvl.a) + _pack_level(lvl.b)
    if lvl.kind == 3 and lvl.a is not None and lvl.b is not None:
        return b"\x03" + _pack_level(lvl.a) + _pack_level(lvl.b)
    return b"\x04" + _pack_u32(lvl.param)


def _pack_term(t: Term) -> bytes:
    if t.kind == 0 and t.level is not None:
        return b"\x00" + _pack_level(t.level)
    if t.kind == 1:
        return b"\x01" + _pack_u32(t.index)
    if t.kind == 2:
        out = bytearray([2])
        out.extend(_pack_u32(t.cid))
        out.extend(_pack_u32(len(t.levels)))
        for l in t.levels:
            out.extend(_pack_level(l))
        out.extend(_pack_u32(len(t.effs)))
        for e in t.effs:
            out.extend(
                _pack_taint_raw(
                    int(e.stratum), sorted(e.offers), sorted(e.eff_vars)
                )
            )
        return bytes(out)
    if t.kind in (3, 4) and t.eff1 is not None and t.eff2 is not None and t.t1 is not None and t.t2 is not None:
        out = bytearray([t.kind, int(t.role)])
        out.extend(
            _pack_taint_raw(
                int(t.eff1.stratum),
                sorted(t.eff1.offers),
                sorted(t.eff1.eff_vars),
            )
        )
        out.extend(
            _pack_taint_raw(
                int(t.eff2.stratum),
                sorted(t.eff2.offers),
                sorted(t.eff2.eff_vars),
            )
        )
        out.extend(_pack_term(t.t1))
        out.extend(_pack_term(t.t2))
        return bytes(out)
    if t.kind == 5 and t.t1 is not None and t.t2 is not None:
        return b"\x05" + _pack_term(t.t1) + _pack_term(t.t2)
    if t.t1 is not None and t.t2 is not None and t.t3 is not None:
        return b"\x06" + _pack_term(t.t1) + _pack_term(t.t2) + _pack_term(t.t3)
    raise ValueError("Malformed term")


def _seal_dcert(root_id: int, raw_decls: list[bytes]) -> bytes:
    payload = bytearray(DCERT_MAGIC)
    payload.extend(_pack_u32(DCERT_VERSION))
    payload.extend(_pack_u32(root_id))
    payload.extend(_pack_u32(len(raw_decls)))
    for d in raw_decls:
        payload.extend(d)
    digest = hashlib.sha256(payload).digest()
    return bytes(payload) + digest


def _build_def_bytes(
    cid: int,
    name: str,
    ty: Term,
    val: Term,
    *,
    eff_params: int = 0,
    stratum_u8: int = 1,
    offers: list[int] | None = None,
    eff_vars: list[int] | None = None,
    partial: bool = False,
    transparent: bool = False,
) -> bytes:
    out = bytearray([1])
    out.extend(_pack_u32(cid))
    out.extend(_pack_str(name))
    out.extend(_pack_u32(0))  # level_params
    out.extend(_pack_u32(eff_params))
    out.extend(_pack_taint_raw(stratum_u8, offers or [], eff_vars or []))
    out.append(1 if partial else 0)
    out.append(1 if transparent else 0)
    out.extend(_pack_u32(0))  # constraints
    out.extend(_pack_term(ty))
    out.extend(_pack_term(val))
    return bytes(out)


def _wasm_kernel_batch(requests: list[tuple[int, bytes]]) -> list[dict]:
    """Run daoli_kernel_wasm in one Node subprocess for fast differential checks."""
    import base64

    script = r"""
import { readFileSync } from 'node:fs';
const wasmPath = process.argv.at(-1);
const mod = new WebAssembly.Module(readFileSync(wasmPath));
const inst = new WebAssembly.Instance(mod).exports;
const dec = new TextDecoder('utf-8', { fatal: true });
const reqs = JSON.parse(readFileSync(0, 'utf8'));
const out = [];
for (const [op, b64] of reqs) {
  const input = Buffer.from(b64, 'base64');
  inst.daoli_reset();
  const ptr = inst.daoli_alloc(input.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, input.length).set(input);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, input.length));
  const txt = dec.decode(new Uint8Array(inst.memory.buffer, Number(res >> 32n), Number(res & 0xffffffffn)));
  out.push(JSON.parse(txt));
}
process.stdout.write(JSON.stringify(out));
"""
    payload = json.dumps(
        [(op, base64.b64encode(data).decode("ascii")) for op, data in requests]
    )
    proc = subprocess.run(
        [_node_bin(), "--input-type=module", "-e", script, str(KERNEL_WASM)],
        input=payload,
        text=True,
        capture_output=True,
        check=True,
    )
    return json.loads(proc.stdout)


def _op1_frame(cert_bytes: bytes, goal_bytes: bytes) -> bytes:
    return b"".join(
        (
            bytes(16),
            _pack_u32(len(cert_bytes)),
            cert_bytes,
            _pack_u32(len(goal_bytes)),
            goal_bytes,
        )
    )


class RefereeKernelUnitTests(unittest.TestCase):
    """Independent semantic tests covering universe algebra, positivity, subsingleton, and wire checks."""

    def test_symbolic_universe_algebra_and_cycles(self) -> None:
        b = KernelBudget()
        u = Level.param_lvl(0)
        v = Level.param_lvl(1)
        self.assertFalse(level_eq(Level.max(u, Level.one()), Level.one(), b))
        self.assertFalse(level_leq(Level.max(u, Level.one()), Level.one(), b))
        self.assertTrue(
            level_eq(Level.max(Level.succ(u), Level.one()), Level.succ(u), b)
        )
        self.assertTrue(
            level_eq(
                Level.imax(u, Level.succ(v)),
                Level.max(u, Level.succ(v)),
                b,
            )
        )
        self.assertFalse(level_eq(u, Level.succ(u), b))
        self.assertTrue(level_can_be_zero(Level.imax(Level.one(), u), b))
        self.assertFalse(level_can_be_zero(Level.succ(u), b))
        with self.assertRaises(KernelError) as ctx:
            check_constraints_acyclic([(0, Level.succ(u))], b)
        self.assertEqual(ctx.exception.code, "E-KERNEL-LEVEL-CYCLE")

    def test_strict_positivity_and_prop_subsingleton_elim(self) -> None:
        b = KernelBudget()
        env = Env()
        # Transparent alias NegAlias (X : Type 0) : Type 0 := X -> Prop
        env.add_decl(
            DeclDef(
                id=50,
                name="NegAlias",
                level_params=0,
                eff_params=0,
                declared_eff=TaintEffect.clean_s1(),
                totality=Totality.TOTAL,
                ty=Term.pi(
                    RoleSlot.DOMAIN,
                    TaintEffect.clean_s1(),
                    TaintEffect.clean_s1(),
                    Term.type0(),
                    Term.type0(),
                ),
                val=Term.lam(
                    RoleSlot.DOMAIN,
                    TaintEffect.clean_s1(),
                    TaintEffect.clean_s1(),
                    Term.type0(),
                    Term.pi(
                        RoleSlot.DOMAIN,
                        TaintEffect.clean_s1(),
                        TaintEffect.clean_s1(),
                        Term.var(0),
                        Term.prop(),
                    ),
                ),
                transparent=True,
                level_constraints=(),
            ),
            b,
        )
        with self.assertRaises(KernelError) as ctx:
            env.add_decl(
                DeclInductive(
                    InductiveInput(
                        id=51,
                        name="BadAlias",
                        level_params=0,
                        eff_params=0,
                        declared_eff=TaintEffect.clean_s1(),
                        num_params=0,
                        mutual_count=1,
                        ty=Term.type0(),
                        ctors=(
                            CtorInput(
                                id=52,
                                name="mk",
                                ty=Term.pi(
                                    RoleSlot.DOMAIN,
                                    TaintEffect.clean_s1(),
                                    TaintEffect.clean_s1(),
                                    Term.app(Term.const(50), Term.const(51)),
                                    Term.const(51),
                                ),
                            ),
                        ),
                        rec_id=53,
                        rec_name="BadAlias.rec",
                        level_constraints=(),
                    )
                ),
                b,
            )
        self.assertEqual(ctx.exception.code, "E-KERNEL-NON-POSITIVE")

        # Prop inductive with 2 constructors cannot eliminate to Type u (allows_large_elim == False).
        env.add_decl(
            DeclInductive(
                InductiveInput(
                    id=30,
                    name="DOr",
                    level_params=0,
                    eff_params=0,
                    declared_eff=TaintEffect.clean_s1(),
                    num_params=2,
                    mutual_count=1,
                    ty=Term.pi(
                        RoleSlot.DOMAIN,
                        TaintEffect.clean_s1(),
                        TaintEffect.clean_s1(),
                        Term.prop(),
                        Term.pi(
                            RoleSlot.DOMAIN,
                            TaintEffect.clean_s1(),
                            TaintEffect.clean_s1(),
                            Term.prop(),
                            Term.prop(),
                        ),
                    ),
                    ctors=(
                        CtorInput(
                            id=31,
                            name="inl",
                            ty=Term.pi(
                                RoleSlot.DOMAIN,
                                TaintEffect.clean_s1(),
                                TaintEffect.clean_s1(),
                                Term.prop(),
                                Term.pi(
                                    RoleSlot.DOMAIN,
                                    TaintEffect.clean_s1(),
                                    TaintEffect.clean_s1(),
                                    Term.prop(),
                                    Term.pi(
                                        RoleSlot.PROOF,
                                        TaintEffect.clean_s1(),
                                        TaintEffect.clean_s1(),
                                        Term.var(1),
                                        Term.app(
                                            Term.app(
                                                Term.const(30), Term.var(2)
                                            ),
                                            Term.var(1),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        CtorInput(
                            id=32,
                            name="inr",
                            ty=Term.pi(
                                RoleSlot.DOMAIN,
                                TaintEffect.clean_s1(),
                                TaintEffect.clean_s1(),
                                Term.prop(),
                                Term.pi(
                                    RoleSlot.DOMAIN,
                                    TaintEffect.clean_s1(),
                                    TaintEffect.clean_s1(),
                                    Term.prop(),
                                    Term.pi(
                                        RoleSlot.PROOF,
                                        TaintEffect.clean_s1(),
                                        TaintEffect.clean_s1(),
                                        Term.var(0),
                                        Term.app(
                                            Term.app(
                                                Term.const(30), Term.var(2)
                                            ),
                                            Term.var(1),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                    rec_id=33,
                    rec_name="DOr.rec",
                    level_constraints=(),
                )
            ),
            b,
        )
        dor_decl = env.get(30)
        self.assertIsNotNone(dor_decl)
        self.assertFalse(dor_decl.kind.info.allows_large_elim)  # type: ignore[union-attr]

    def test_wire_unsorted_taint_trailing_bytes_and_clean_s1(self) -> None:
        # Unsorted offers [11, 7] and duplicate offers [7, 7] must fail decode.
        for bad_offers in ([11, 7], [7, 7]):
            decl = _build_def_bytes(
                20,
                "bad",
                Term.type0(),
                Term.prop(),
                stratum_u8=2,
                offers=bad_offers,
            )
            pkt = _seal_dcert(20, [decl])
            with self.assertRaises(KernelError) as ctx:
                decode_dcert(pkt, KernelBudget())
            self.assertEqual(ctx.exception.code, "E-CERT-INVALID-TAG")

        # Valid S2 cert passes verify_dcert_against_goal_bundle with S2 goal,
        # but fails verify_dcert_clean_s1!
        s2_decl = _build_def_bytes(
            20, "s2def", Term.type0(), Term.prop(), stratum_u8=2, offers=[7]
        )
        s2_pkt = _seal_dcert(20, [s2_decl])
        v, _ = verify_dcert_against_goal_bundle(s2_pkt, s2_pkt)
        self.assertEqual(v.root_id, 20)
        with self.assertRaises(KernelError) as ctx:
            verify_dcert_clean_s1(s2_pkt, s2_pkt)
        self.assertEqual(ctx.exception.code, "E-FW2-TAINT-DROP")

        # Trailing bytes (both un-rehashed and rehashed).
        good = (FIXTURES_DIR / "add_2_3_eq_5.dcert").read_bytes()
        with self.assertRaises(KernelError) as ctx:
            decode_dcert(good + b"\x2a", KernelBudget())
        self.assertEqual(ctx.exception.code, "E-CERT-TRAILING-BYTES")

        rehashed_trailing = bytearray(good[:-32] + b"\x00")
        rehashed_trailing.extend(hashlib.sha256(rehashed_trailing).digest())
        with self.assertRaises(KernelError) as ctx:
            decode_dcert(bytes(rehashed_trailing), KernelBudget())
        self.assertEqual(ctx.exception.code, "E-CERT-TRAILING-BYTES")

    def test_differential_all_committed_fixtures_and_tamper_controls(self) -> None:
        self.assertTrue(
            KERNEL_WASM.is_file(),
            f"Missing {KERNEL_WASM}; build daoli-kernel-wasm first",
        )
        goal = (FIXTURES_DIR / "goal.dcert").read_bytes()
        cert = (FIXTURES_DIR / "add_2_3_eq_5.dcert").read_bytes()

        tampered = bytearray(cert)
        tampered[12] ^= 1

        unsorted_decl = _build_def_bytes(
            20, "unsorted", Term.type0(), Term.prop(), stratum_u8=2, offers=[11, 7]
        )
        unsorted_pkt = _seal_dcert(20, [unsorted_decl])
        unsorted_goal = _seal_dcert(
            20, [_build_def_bytes(20, "unsorted", Term.type0(), Term.prop())]
        )

        # Op 1 cases (cert, goal)
        op1_cases: list[tuple[str, bytes, bytes]] = [
            ("add_2_3_eq_5", cert, goal),
            ("wrong_goal", cert, (FIXTURES_DIR / "wrong_goal.dcert").read_bytes()),
            (
                "different_vocabulary",
                cert,
                (FIXTURES_DIR / "different_vocabulary.dcert").read_bytes(),
            ),
            ("tampered_byte", bytes(tampered), goal),
            ("trailing_byte", cert + b"\x2a", goal),
            ("partial", (FIXTURES_DIR / "partial.dcert").read_bytes(), goal),
            ("dead_let", (FIXTURES_DIR / "dead_let.dcert").read_bytes(), goal),
            ("u_leak", (FIXTURES_DIR / "u_leak.dcert").read_bytes(), goal),
            ("offer", (FIXTURES_DIR / "offer.dcert").read_bytes(), goal),
            ("unsorted_taint", unsorted_pkt, unsorted_goal),
        ]

        # All step5b fixtures tested both via op 1 (self-goal) and op 2 (bundle).
        step5b_files = sorted(STEP5B_DIR.glob("*.dcert"))
        self.assertEqual(len(step5b_files), 15)
        for p in step5b_files:
            raw = p.read_bytes()
            op1_cases.append((f"step5b/{p.name}", raw, raw))

        # Phase 4B theorem certificates (TaintPreservation, TriSurfaceRoundtrip, FiniteWitnessSoundness)
        with tempfile.TemporaryDirectory(prefix="referee-py-4b-") as tmpdir:
            tmp = Path(tmpdir)
            subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "phase4b_certificates.py"),
                    str(tmp),
                ],
                check=True,
                capture_output=True,
            )
            for stem in (
                "TaintPreservation",
                "TriSurfaceRoundtrip",
                "FiniteWitnessSoundness",
            ):
                p_cert = (tmp / f"{stem}.dcert").read_bytes()
                p_goal = (tmp / f"{stem}.goal.dcert").read_bytes()
                p_wrong = (tmp / f"{stem}.wrong.dcert").read_bytes()
                op1_cases.append((f"phase4b/{stem}.ok", p_cert, p_goal))
                op1_cases.append((f"phase4b/{stem}.wrong", p_cert, p_wrong))

            all_fixture_files = sorted(FIXTURES_DIR.glob("*.dcert")) + step5b_files
            self.assertEqual(len(all_fixture_files), 23)

            wasm_reqs: list[tuple[int, bytes]] = []
            for _, c_bytes, g_bytes in op1_cases:
                wasm_reqs.append((1, _op1_frame(c_bytes, g_bytes)))
            for p in all_fixture_files:
                wasm_reqs.append((2, p.read_bytes()))

            wasm_results = _wasm_kernel_batch(wasm_reqs)
            idx = 0
            for label, c_bytes, g_bytes in op1_cases:
                w = wasm_results[idx]
                idx += 1
                py = verify_kernel_op1_frame(_op1_frame(c_bytes, g_bytes))
                self.assertEqual(
                    py["ok"], w["ok"], f"{label}: py={py} vs wasm={w}"
                )
                if w["ok"]:
                    self.assertEqual(py["root_id"], w["root_id"], label)
                    self.assertEqual(py["sha256"], w["sha256"], label)
                else:
                    self.assertEqual(py["code"], w["code"], label)

            for p in all_fixture_files:
                w = wasm_results[idx]
                idx += 1
                raw = p.read_bytes()
                try:
                    verified, _ = verify_dcert_bundle(
                        raw,
                        KernelBudget(max_alloc_bytes=32 * 1024 * 1024),
                    )
                    py_res = {
                        "ok": True,
                        "root_id": verified.root_id,
                        "sha256": verified.sha256.hex(),
                    }
                except KernelError as exc:
                    py_res = {"ok": False, "code": exc.code}
                self.assertEqual(
                    py_res["ok"],
                    w["ok"],
                    f"op2 {p.name}: py={py_res} vs wasm={w}",
                )
                if w["ok"]:
                    self.assertEqual(py_res["root_id"], w["root_id"], p.name)
                    self.assertEqual(py_res["sha256"], w["sha256"], p.name)
                else:
                    self.assertEqual(py_res["code"], w["code"], p.name)

    def test_wall3_const_id_and_role_retraction_metadata(self) -> None:
        from dcert_referee import (
            ROLE_SLOT_11_TO_8,
            ROLE_SLOT_23_TO_11,
            ROLE_SLOT_8_TO_11,
            WALL3_COMBINATOR_SYMBOLS,
            restore_role_slot_11,
        )

        self.assertEqual(len(WALL3_COMBINATOR_SYMBOLS), 23)
        self.assertEqual(set(WALL3_COMBINATOR_SYMBOLS), set(range(1, 24)))
        self.assertEqual(len(ROLE_SLOT_23_TO_11), 23)
        self.assertEqual(len(ROLE_SLOT_11_TO_8), 11)
        self.assertEqual(len(ROLE_SLOT_8_TO_11), 8)
        for k_role, cgg_role in ROLE_SLOT_8_TO_11.items():
            self.assertEqual(ROLE_SLOT_11_TO_8[cgg_role], k_role)
            self.assertEqual(restore_role_slot_11(k_role, "primary"), cgg_role)
        self.assertEqual(restore_role_slot_11(RoleSlot.DOMAIN, "subjectSub"), "subject")
        self.assertEqual(restore_role_slot_11(RoleSlot.PREMISE, "relSub"), "rel")
        self.assertEqual(restore_role_slot_11(RoleSlot.DOMAIN, "scaleSub"), "scale")

    def test_v1_1_fw2_export_gate_pi_tower_level_probe_and_ops_parity(self) -> None:
        # (a) FW2 S2/S3 rejected by op 2 & op 6, stratum returned in op 1 / op 5
        s2_pkt = _seal_dcert(
            1, [_build_def_bytes(1, "s2d", Term.type0(), Term.prop(), stratum_u8=2, offers=[7])]
        )
        s3_pkt = _seal_dcert(
            1, [_build_def_bytes(1, "s3d", Term.type0(), Term.prop(), stratum_u8=3, offers=[9])]
        )
        ep_pkt = _seal_dcert(
            1, [_build_def_bytes(1, "epd", Term.type0(), Term.prop(), eff_params=1)]
        )
        self.assertEqual(verify_kernel_op2_export_gate(s2_pkt)["code"], "E-FW2-TAINT-DROP")
        self.assertEqual(verify_kernel_op2_export_gate(s3_pkt)["code"], "E-FW2-OFFER-LEAN-ANCHOR")
        self.assertEqual(verify_kernel_op2_export_gate(ep_pkt)["code"], "E-FW2-TAINT-DROP")

        op1_s2 = verify_kernel_op1_frame(_op1_frame(s2_pkt, s2_pkt))
        self.assertTrue(op1_s2["ok"])
        self.assertEqual(op1_s2["stratum"], "S2")

        op5_s2 = verify_kernel_op5_frame(
            b"".join((bytes(20), _pack_u32(len(s2_pkt)), s2_pkt, _pack_u32(len(s2_pkt)), s2_pkt))
        )
        self.assertTrue(op5_s2["ok"])
        self.assertEqual(op5_s2["stratum"], "S2")

        op6_s3 = verify_kernel_op6_frame(b"".join((bytes(20), _pack_u32(len(s3_pkt)), s3_pkt)))
        self.assertEqual(op6_s3["code"], "E-FW2-OFFER-LEAN-ANCHOR")

        # (b) PI-before-App (Or.inl vs Or.inr) + E-LIMIT propagation
        env = Env()
        b = KernelBudget()
        env.add_decl(
            DeclInductive(
                InductiveInput(
                    id=1, name="DTrue", level_params=0, eff_params=0,
                    declared_eff=TaintEffect.clean_s1(), num_params=0, mutual_count=1,
                    ty=Term.prop(),
                    ctors=(CtorInput(id=2, name="intro", ty=Term.const(1)),),
                    rec_id=3, rec_name="DTrue.rec", level_constraints=(),
                )
            ),
            b,
        )
        env.add_decl(
            DeclInductive(
                InductiveInput(
                    id=10, name="DOr", level_params=0, eff_params=0,
                    declared_eff=TaintEffect.clean_s1(), num_params=2, mutual_count=1,
                    ty=Term.pi(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.prop(),
                               Term.pi(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.prop(), Term.prop())),
                    ctors=(
                        CtorInput(
                            id=11, name="inl",
                            ty=Term.pi(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.prop(),
                                       Term.pi(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.prop(),
                                               Term.pi(RoleSlot.PROOF, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.var(1),
                                                       Term.app(Term.app(Term.const(10), Term.var(2)), Term.var(1))))),
                        ),
                        CtorInput(
                            id=12, name="inr",
                            ty=Term.pi(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.prop(),
                                       Term.pi(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.prop(),
                                               Term.pi(RoleSlot.PROOF, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.var(0),
                                                       Term.app(Term.app(Term.const(10), Term.var(2)), Term.var(1))))),
                        ),
                    ),
                    rec_id=13, rec_name="DOr.rec", level_constraints=(),
                )
            ),
            b,
        )
        p_inl = Term.app(Term.app(Term.app(Term.const(11), Term.const(1)), Term.const(1)), Term.const(2))
        p_inr = Term.app(Term.app(Term.app(Term.const(12), Term.const(1)), Term.const(1)), Term.const(2))
        self.assertTrue(is_def_eq_with_ctx(env, [], p_inl, p_inr, b))
        with self.assertRaises(KernelError) as pi_exc:
            is_def_eq_with_ctx(env, [], p_inl, p_inr, KernelBudget.tight(3, 64, 10_000, 512))
        self.assertEqual(pi_exc.exception.code, "E-LIMIT:STEPS")

        # (c) d_n tower equal/unequal
        env.add_decl(
            DeclInductive(
                InductiveInput(
                    id=20, name="DNat", level_params=0, eff_params=0,
                    declared_eff=TaintEffect.clean_s1(), num_params=0, mutual_count=1,
                    ty=Term.type0(),
                    ctors=(
                        CtorInput(id=21, name="zero", ty=Term.const(20)),
                        CtorInput(id=22, name="succ", ty=Term.pi(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.const(20), Term.const(20))),
                    ),
                    rec_id=23, rec_name="DNat.rec", level_constraints=(),
                )
            ),
            b,
        )
        n_ty = Term.const(20)
        n2n = Term.pi(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), n_ty, n_ty)
        env.add_decl(
            DeclDef(
                id=29, name="comb", level_params=0, eff_params=0,
                declared_eff=TaintEffect.clean_s1(), totality=Totality.TOTAL,
                ty=Term.pi(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), n_ty, n2n),
                val=Term.lam(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), n_ty,
                             Term.lam(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), n_ty, Term.var(1))),
                transparent=True, level_constraints=(),
            ),
            b,
        )
        env.add_decl(
            DeclDef(
                id=30, name="d0", level_params=0, eff_params=0,
                declared_eff=TaintEffect.clean_s1(), totality=Totality.TOTAL,
                ty=n2n, val=Term.lam(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), n_ty, Term.var(0)),
                transparent=True, level_constraints=(),
            ),
            b,
        )
        for k in range(1, 21):
            call_prev = Term.app(Term.const(30 + k - 1), Term.var(0))
            env.add_decl(
                DeclDef(
                    id=30 + k, name=f"d{k}", level_params=0, eff_params=0,
                    declared_eff=TaintEffect.clean_s1(), totality=Totality.TOTAL,
                    ty=n2n,
                    val=Term.lam(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), n_ty,
                                 Term.app(Term.app(Term.const(29), call_prev), call_prev)),
                    transparent=True, level_constraints=(),
                ),
                b,
            )
        zero = Term.const(21)
        one = Term.app(Term.const(22), zero)
        beta_zero = Term.app(Term.lam(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), n_ty, Term.var(0)), zero)
        self.assertTrue(
            is_def_eq_with_ctx(env, [], Term.app(Term.const(50), beta_zero), Term.app(Term.const(50), zero), KernelBudget.tight(50, 64, 5_000, 512))
        )
        self.assertFalse(
            is_def_eq_with_ctx(env, [], Term.app(Term.const(50), zero), Term.app(Term.const(50), one), KernelBudget.tight(2_000, 64, 50_000, 512))
        )

        # (d) alloc_probe rejects headroom exhaustion while work meter < cap
        probe_budget = KernelBudget(max_alloc_bytes=16 * 1024 * 1024, alloc_probe=lambda: 16)
        with self.assertRaises(KernelError) as mem_exc:
            probe_budget.charge_alloc(32)
        self.assertEqual(mem_exc.exception.code, "E-LIMIT:MEMORY_BUDGET")
        self.assertEqual(probe_budget.alloc_bytes, 0)

        # (e) Two different-but-equal Levels (fast-path skips branch, diff-but-equal exercises branches)
        lvl1 = Level.param_lvl(0)
        lvl2 = Level.param_lvl(0)
        for i in range(1, 16):
            lvl1 = Level.imax(Level.one(), Level.max(lvl1, Level.param_lvl(i)))
            lvl2 = Level.imax(Level.one(), Level.max(Level.param_lvl(i), lvl2))
        tight_lvl = KernelBudget.tight(100_000, 64, 1_000_000, 512)
        self.assertTrue(level_eq(lvl1, lvl1, tight_lvl))
        self.assertEqual(tight_lvl.level_branches, 0)
        with self.assertRaises(KernelError) as lvl_exc:
            level_eq(lvl1, lvl2, tight_lvl)
        self.assertEqual(lvl_exc.exception.code, "E-LIMIT:LEVEL_BRANCH")

        # Differential parity on WASM ops 2, 5, 6 for S2/S3/S1
        s1_pkt = _seal_dcert(
            1, [_build_def_bytes(1, "s1d", Term.type0(), Term.prop(), stratum_u8=1)]
        )
        frame5 = b"".join((bytes(20), _pack_u32(len(s2_pkt)), s2_pkt, _pack_u32(len(s2_pkt)), s2_pkt))
        frame6 = b"".join((bytes(20), _pack_u32(len(s1_pkt)), s1_pkt))
        wasm_out = _wasm_kernel_batch([(2, s2_pkt), (2, s3_pkt), (5, frame5), (6, frame6)])
        self.assertEqual(wasm_out[0]["code"], "E-FW2-TAINT-DROP")
        self.assertEqual(wasm_out[1]["code"], "E-FW2-OFFER-LEAN-ANCHOR")
        self.assertTrue(wasm_out[2]["ok"])
        self.assertEqual(wasm_out[2]["stratum"], "S2")
        self.assertTrue(wasm_out[3]["ok"])
        self.assertEqual(wasm_out[3]["stratum"], "S1")

        # Transitive-cone FW2 parity: unreferenced S3 passes, S3 in root ty rejects
        unref_s3_pkt = _seal_dcert(
            2,
            [
                _build_def_bytes(1, "unref_s3", Term.type0(), Term.prop(), stratum_u8=3, offers=[9]),
                _build_def_bytes(2, "clean_root", Term.type0(), Term.prop(), stratum_u8=1),
            ],
        )
        ty_ep_pkt = _seal_dcert(
            2,
            [
                _build_def_bytes(1, "used_ep", Term.type0(), Term.prop(), eff_params=1),
                _build_def_bytes(
                    2,
                    "bad_ty",
                    Term.pi(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.const(1, effs=(TaintEffect.clean_s1(),)), Term.type0()),
                    Term.lam(RoleSlot.DOMAIN, TaintEffect.clean_s1(), TaintEffect.clean_s1(), Term.const(1, effs=(TaintEffect.clean_s1(),)), Term.prop()),
                    stratum_u8=1,
                ),
            ],
        )
        self.assertTrue(verify_kernel_op2_export_gate(unref_s3_pkt)["ok"])
        self.assertEqual(
            verify_kernel_op2_export_gate(ty_ep_pkt)["code"],
            "E-FW2-TAINT-DROP",
        )
        wasm_cone = _wasm_kernel_batch([(2, unref_s3_pkt), (2, ty_ep_pkt)])
        self.assertTrue(wasm_cone[0]["ok"])
        self.assertEqual(wasm_cone[1]["code"], "E-FW2-TAINT-DROP")


if __name__ == "__main__":
    unittest.main()
