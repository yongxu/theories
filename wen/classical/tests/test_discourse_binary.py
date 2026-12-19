"""Tests for the Layer-2 Kraft-1 prefix-free binary codec of Wen M0."""
from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import re
import sys
import unittest

from wen.classical.discourse.articulation import (
    LibraryContext,
    M0_SAMPLE_STREAMS,
    Op,
    OpCode,
    UnresolvedOmissionError,
    WallViolationError,
    elaborate,
)
from wen.classical.discourse.codecs.binary_codec import BinaryPrefixCodec
from wen.classical.discourse.codecs.protocol import (
    CodecError,
    WenCodec,
    check_codec_consistency,
)
from wen.classical.discourse.semantics import Sort, StanceAction

_CODEC_PATH = (
    Path(__file__).resolve().parent.parent
    / "discourse"
    / "codecs"
    / "binary_codec.py"
)

_CJK_RE = re.compile(r"[\u4e00-\u9fff]")


def _make_invalid_utf8_exist_stream() -> str:
    """Craft a syntactically framed EXIST_IN_DOMAIN bitstring with invalid UTF-8 bytes."""
    codec = BinaryPrefixCodec()
    opcode = codec.opcode_table()[OpCode.EXIST_IN_DOMAIN.value]
    stop = codec.opcode_table()["STOP"]
    # Elias-gamma(2) = "010", followed by invalid UTF-8 sequence 0xFF 0xFE, presence = "0"
    return opcode + "010" + "11111111" + "11111110" + "0" + stop


class TestBinaryPrefixCodecHygiene(unittest.TestCase):
    def test_zero_cjk_chars(self) -> None:
        source = _CODEC_PATH.read_text(encoding="utf-8")
        match = _CJK_RE.search(source)
        self.assertIsNone(match, f"found CJK char in binary_codec.py: {match!r}")

    def test_zero_floats_zero_bare_asserts_stdlib_only(self) -> None:
        source = _CODEC_PATH.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(_CODEC_PATH))

        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                self.fail(f"found bare assert at line {node.lineno}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(f"found float literal {node.value!r} at line {node.lineno}")
            if isinstance(node, ast.Name) and node.id == "float":
                self.fail(f"found float reference at line {node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    self.assertIn(
                        top,
                        sys.stdlib_module_names,
                        f"non-stdlib import {alias.name!r}",
                    )
                    self.assertNotEqual(top, "history", "must not import history")
            if isinstance(node, ast.ImportFrom):
                if node.level == 0 and node.module is not None:
                    top = node.module.split(".")[0]
                    self.assertIn(
                        top,
                        sys.stdlib_module_names,
                        f"non-stdlib import from {node.module!r}",
                    )
                    self.assertNotEqual(top, "history", "must not import history")
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                self.assertNotIn(
                    "history/",
                    node.value,
                    f"must not reference history/ at line {node.lineno}",
                )


class TestBinaryPrefixCodecMath(unittest.TestCase):
    def setUp(self) -> None:
        self.codec = BinaryPrefixCodec()

    def test_protocol_and_name(self) -> None:
        self.assertIsInstance(self.codec, WenCodec)
        self.assertEqual(self.codec.name, "binary-prefix")

    def test_prefix_free_and_kraft_sum_exact_one(self) -> None:
        self.assertTrue(self.codec.is_prefix_free())
        kraft = self.codec.kraft_sum()
        self.assertIsInstance(kraft, Fraction)
        self.assertLessEqual(kraft, Fraction(1, 1))
        self.assertEqual(kraft, Fraction(1, 1))

    def test_complete_opcode_coverage_and_tree_partition(self) -> None:
        slots = self.codec.describe_slots()
        self.assertEqual(set(slots.keys()), set(OpCode))
        table = self.codec.opcode_table()
        self.assertIn("STOP", table)
        self.assertEqual(len(table), len(OpCode) + 1)

        codewords = set(table.values())
        for prefix_int in range(16):
            four_bits = format(prefix_int, "04b")
            matches = [cw for cw in codewords if four_bits.startswith(cw)]
            self.assertEqual(
                len(matches),
                1,
                f"4-bit prefix {four_bits} matched {matches}, expected exactly 1",
            )

    def test_protocol_consistency_audit(self) -> None:
        audit = check_codec_consistency(
            self.codec, list(M0_SAMPLE_STREAMS.values())
        )
        self.assertTrue(audit.ok, f"audit failed: {audit.errors}")
        self.assertEqual(audit.checked_streams, 15)
        self.assertTrue(all(audit.checks.values()))
        self.assertEqual(audit.errors, ())


class TestBinaryPrefixCodecRoundTrip(unittest.TestCase):
    def setUp(self) -> None:
        self.codec = BinaryPrefixCodec()

    def test_all_15_sample_streams_bits_bytes_and_digest(self) -> None:
        self.assertEqual(len(M0_SAMPLE_STREAMS), 15)
        ctx = LibraryContext(domain_levels={"TRIAL": (1,)})

        for name, stream in M0_SAMPLE_STREAMS.items():
            with self.subTest(stream=name):
                bits = self.codec.encode_bits(stream)
                self.assertEqual(bits, self.codec.encode(stream))
                self.assertTrue(bits)
                self.assertTrue(
                    set(bits).issubset({"0", "1"}),
                    f"non-binary output for {name}: {bits!r}",
                )
                self.assertIsNone(_CJK_RE.search(bits))

                decoded = self.codec.decode_bits(bits)
                self.assertEqual(decoded, stream)
                self.assertEqual(self.codec.decode(bits), stream)

                packed = self.codec.encode_bytes(stream)
                self.assertIsInstance(packed, bytes)
                unpacked = self.codec.decode_bytes(packed)
                self.assertEqual(unpacked, stream)

                if name == "exist_trial_omitted":
                    with self.assertRaises(UnresolvedOmissionError) as orig_err:
                        elaborate(stream)
                    with self.assertRaises(UnresolvedOmissionError) as dec_err:
                        elaborate(decoded)
                    self.assertEqual(orig_err.exception.code, dec_err.exception.code)
                    self.assertEqual(
                        orig_err.exception.domain_id, dec_err.exception.domain_id
                    )
                    self.assertEqual(
                        orig_err.exception.candidates, dec_err.exception.candidates
                    )

                    j_orig = elaborate(stream, library_ctx=ctx)
                    j_dec = elaborate(decoded, library_ctx=ctx)
                    self.assertEqual(j_orig.digest_sha256, j_dec.digest_sha256)
                else:
                    j_orig = elaborate(stream)
                    j_dec = elaborate(decoded)
                    self.assertEqual(j_orig.digest_sha256, j_dec.digest_sha256)
                    self.assertEqual(j_orig.canonical_json, j_dec.canonical_json)

    def test_negative_wall_violation_streams_round_trip(self) -> None:
        negatives: dict[str, tuple[Op, ...]] = {
            "ought_after_obs": (
                Op(OpCode.TAG_EVIDENTIAL_FINITE),
                Op(OpCode.OBS_SAME_ALL_SAFE),
                Op(OpCode.CLAIM_ENTAILED_OUGHT, StanceAction.ACT),
            ),
            "ought_from_li": (
                Op(OpCode.CLAIM_ENTAILED_OUGHT, StanceAction.HOLD),
            ),
            "promote_stance_to_li": (
                Op(OpCode.STANCE_YUAN, StanceAction.HOLD),
                Op(OpCode.PROMOTE_TO_LI),
            ),
            "promote_obs_to_li": (
                Op(OpCode.TAG_EVIDENTIAL_FINITE),
                Op(OpCode.OBS_SAME_ALL_SAFE),
                Op(OpCode.PROMOTE_TO_LI),
            ),
        }

        for name, stream in negatives.items():
            with self.subTest(stream=name):
                bits = self.codec.encode_bits(stream)
                decoded = self.codec.decode_bits(bits)
                self.assertEqual(decoded, stream)
                self.assertEqual(
                    self.codec.decode_bytes(self.codec.encode_bytes(stream)),
                    stream,
                )

                with self.assertRaises(WallViolationError) as orig_err:
                    elaborate(stream)
                with self.assertRaises(WallViolationError) as dec_err:
                    elaborate(decoded)
                self.assertEqual(orig_err.exception.code, dec_err.exception.code)
                self.assertEqual(
                    orig_err.exception.source_wall, dec_err.exception.source_wall
                )
                self.assertEqual(
                    orig_err.exception.target_wall, dec_err.exception.target_wall
                )

    def test_negative_unresolved_omission_ambiguous_ctx(self) -> None:
        stream = M0_SAMPLE_STREAMS["exist_trial_omitted"]
        amb_ctx = LibraryContext(domain_levels={"TRIAL": (1, 2)})
        decoded = self.codec.decode_bits(self.codec.encode_bits(stream))

        with self.assertRaises(UnresolvedOmissionError) as orig_err:
            elaborate(stream, library_ctx=amb_ctx)
        with self.assertRaises(UnresolvedOmissionError) as dec_err:
            elaborate(decoded, library_ctx=amb_ctx)
        self.assertEqual(orig_err.exception.code, dec_err.exception.code)
        self.assertEqual(orig_err.exception.candidates, dec_err.exception.candidates)

    def test_exist_in_domain_signed_large_and_utf8(self) -> None:
        levels: list[int | None] = [
            None,
            0,
            1,
            2,
            -1,
            -2,
            127,
            -128,
            10**18,
            -(10**18),
        ]
        domains = ["TRIAL", "a", "dom-\u03bb\u03b1-\u2200", "cafe\u0301"]
        for domain in domains:
            for level in levels:
                with self.subTest(domain=domain, level=level):
                    stream = (Op(OpCode.EXIST_IN_DOMAIN, (domain, level)),)
                    bits = self.codec.encode_bits(stream)
                    self.assertEqual(self.codec.decode_bits(bits), stream)
                    packed = self.codec.encode_bytes(stream)
                    self.assertEqual(self.codec.decode_bytes(packed), stream)

    def test_byte_packing_all_bit_length_residues(self) -> None:
        seen_residues: set[int] = set()
        for k in range(1, 20):
            domain = "x" * k
            stream = (Op(OpCode.EXIST_IN_DOMAIN, (domain, 0)),)
            bits = self.codec.encode_bits(stream)
            seen_residues.add(len(bits) % 8)
            packed = self.codec.encode_bytes(stream)
            self.assertEqual(self.codec.decode_bytes(packed), stream)
        for prefix_len in range(1, 10):
            stream = (Op(OpCode.GUARD_UNRESOLVED),) * prefix_len + (
                Op(OpCode.STANCE_YUAN, StanceAction.HOLD),
            )
            bits = self.codec.encode_bits(stream)
            seen_residues.add(len(bits) % 8)
            packed = self.codec.encode_bytes(stream)
            self.assertEqual(self.codec.decode_bytes(packed), stream)
        for prefix_len in range(1, 10):
            stream = (Op(OpCode.INTRO_EXISTS, Sort.SIT),) * prefix_len + (
                Op(OpCode.GUARD_UNRESOLVED),
            )
            bits = self.codec.encode_bits(stream)
            seen_residues.add(len(bits) % 8)
            packed = self.codec.encode_bytes(stream)
            self.assertEqual(self.codec.decode_bytes(packed), stream)
        self.assertEqual(seen_residues, set(range(8)))


class TestBinaryPrefixCodecSelfDelimitingAndFailClosed(unittest.TestCase):
    def setUp(self) -> None:
        self.codec = BinaryPrefixCodec()

    def test_self_delimiting_boundary_and_trailing_bits_rejected(self) -> None:
        s1 = M0_SAMPLE_STREAMS["forall_exists"]
        s2 = M0_SAMPLE_STREAMS["obs_split_li"]
        b1 = self.codec.encode_bits(s1)
        b2 = self.codec.encode_bits(s2)

        for garbage in ("0", "1", "000", "10101011", b2):
            with self.subTest(garbage=garbage):
                with self.assertRaises(CodecError):
                    self.codec.decode_bits(b1 + garbage)
                with self.assertRaises(CodecError):
                    self.codec.explain_bits(b1 + garbage)

                ops, end = self.codec.decode_prefix(b1 + garbage, start=0)
                self.assertEqual(ops, s1)
                self.assertEqual(end, len(b1))

        combined = b1 + b2
        ops1, off1 = self.codec.decode_prefix(combined, start=0)
        ops2, off2 = self.codec.decode_prefix(combined, start=off1)
        self.assertEqual(ops1, s1)
        self.assertEqual(ops2, s2)
        self.assertEqual(off2, len(combined))

    def test_truncated_at_every_single_bit_position(self) -> None:
        extra_streams: dict[str, tuple[Op, ...]] = {
            "exist_neg": (Op(OpCode.EXIST_IN_DOMAIN, ("dom-\u03bb", -42)),),
            "all_no_arg": (
                Op(OpCode.OBS_SAME_DIFF_HARM),
                Op(OpCode.OBS_SAME_ALL_SAFE),
                Op(OpCode.TAG_EVIDENTIAL_FINITE),
                Op(OpCode.BRIDGE_NO_SPLIT),
                Op(OpCode.CLAIM_UNIVERSAL_SAFE),
                Op(OpCode.GUARD_UNRESOLVED),
                Op(OpCode.PROMOTE_TO_LI),
                Op(OpCode.CLAIM_ENTAILED_OUGHT, StanceAction.ACT),
            ),
        }
        all_streams = {**M0_SAMPLE_STREAMS, **extra_streams}

        for name, stream in all_streams.items():
            bits = self.codec.encode_bits(stream)
            for k in range(len(bits)):
                with self.subTest(stream=name, cut=k, total=len(bits)):
                    with self.assertRaises(CodecError):
                        self.codec.decode_bits(bits[:k])
                    with self.assertRaises(CodecError):
                        self.codec.explain_bits(bits[:k])

    def test_non_binary_and_malformed_inputs(self) -> None:
        valid = self.codec.encode_bits(M0_SAMPLE_STREAMS["stance_hold"])
        bad_inputs: list[object] = [
            "",
            "2",
            " ",
            "a",
            valid + " ",
            " " + valid,
            valid + "\n",
            valid.replace("0", "2", 1),
            valid + "a",
            "000",  # immediate STOP (empty stream)
            "000000",  # STOP with trailing bits
            "00000000",  # unterminated / empty
            _make_invalid_utf8_exist_stream(),
            b"0101",
            None,
            123,
        ]
        for bad in bad_inputs:
            with self.subTest(bad=bad):
                with self.assertRaises(CodecError):
                    self.codec.decode_bits(bad)  # type: ignore[arg-type]

    def test_invalid_byte_inputs(self) -> None:
        bad_bytes: list[object] = [
            b"",
            b"\x00",
            b"\x00\x00",
            b"\x80",  # empty bitstring before sentinel
            "0000",
            None,
            42,
        ]
        for bad in bad_bytes:
            with self.subTest(bad=bad):
                with self.assertRaises(CodecError):
                    self.codec.decode_bytes(bad)  # type: ignore[arg-type]

    def test_invalid_encode_inputs(self) -> None:
        bad_streams: list[object] = [
            (),
            [],
            "not-a-stream",
            b"bytes",
            (Op(OpCode.INTRO_FORALL, None),),
            (Op(OpCode.INTRO_FORALL, StanceAction.HOLD),),
            (Op(OpCode.INTRO_EXISTS, "SIT"),),
            (Op(OpCode.APPLY_SAFE, Sort.SIT),),
            (Op(OpCode.STANCE_YUAN, Sort.ACT),),
            (Op(OpCode.CLAIM_ENTAILED_OUGHT, None),),
            (Op(OpCode.EXIST_IN_DOMAIN, ("", 1)),),
            (Op(OpCode.EXIST_IN_DOMAIN, ("TRIAL", True)),),
            (Op(OpCode.EXIST_IN_DOMAIN, ("TRIAL", "1")),),
            (Op(OpCode.EXIST_IN_DOMAIN, ("TRIAL",)),),
            (Op(OpCode.EXIST_IN_DOMAIN, ("\ud800", 1)),),
            (Op("UNKNOWN_OP", None),),  # type: ignore[arg-type]
            ("not-an-op",),
        ]
        for bad in bad_streams:
            with self.subTest(bad=bad):
                with self.assertRaises(CodecError):
                    self.codec.encode_bits(bad)  # type: ignore[arg-type]

    def test_explain_bits_structure_and_reconstruction(self) -> None:
        for name in (
            "forall_exists",
            "exists_forall",
            "obs_split_li",
            "stance_hold",
            "exist_trial_omitted",
            "exist_trial_l2",
        ):
            stream = M0_SAMPLE_STREAMS[name]
            bits = self.codec.encode_bits(stream)
            explained = self.codec.explain_bits(bits)
            with self.subTest(stream=name):
                self.assertEqual(len(explained), len(stream) + 1)
                self.assertEqual(explained[-1]["symbol"], "STOP")
                self.assertEqual("".join(str(e["bits"]) for e in explained), bits)
                cursor = 0
                for entry in explained:
                    self.assertEqual(entry["offset"], cursor)
                    self.assertEqual(entry["width"], len(str(entry["bits"])))
                    self.assertEqual(entry["end"], cursor + int(entry["width"]))
                    self.assertEqual(
                        str(entry["opcode_bits"]) + str(entry["payload_bits"]),
                        entry["bits"],
                    )
                    cursor = int(entry["end"])
                self.assertEqual(cursor, len(bits))


if __name__ == "__main__":
    unittest.main()
