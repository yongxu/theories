"""Focused unit tests for backwards-compatible relational effect binding on msg.send.

Pure unittest (zero bare `assert`s); passes under `python3 -B -O`.
"""

from __future__ import annotations

import hashlib
import unittest

from agent_guard.ocap import CapBroker, CapabilitySpec, OcapError


class TestMsgSendEffectBinding(unittest.TestCase):
    def setUp(self) -> None:
        self.now = 1_700_000_000_000
        self.broker = CapBroker(clock_ms=lambda: self.now)

    def test_legacy_msg_send_unchanged_without_optional_fields(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(effect="msg.send", allowed_recipients=("alice",), max_uses=2)
        )
        res = self.broker.invoke(
            tok,
            {
                "recipient": "alice",
                "subject": "anything",
                "body": "free text",
                "has_untrusted_text": True,
            },
        )
        self.assertTrue(res["ok"])
        legacy_dict = {
            "effect": "msg.send",
            "allowed_recipients": ["alice"],
            "max_uses": 1,
            "ttl_seconds": 300,
        }
        rebuilt = CapabilitySpec.from_dict(legacy_dict)
        self.assertIsNone(rebuilt.allowed_subject_prefixes)
        self.assertIsNone(rebuilt.allowed_body_sha256)
        self.assertIsNone(rebuilt.max_payload_bytes)
        self.assertIsNone(rebuilt.allowed_attachment_ids)
        self.assertIsNone(rebuilt.allowed_bindings)
        self.assertFalse(rebuilt.require_confirm_for_untrusted_text)

    def test_round_trip_and_strict_validation(self) -> None:
        digest = hashlib.sha256(b"approved body").hexdigest()
        spec = CapabilitySpec(
            effect="msg.send",
            allowed_recipients=("alice", "bob"),
            allowed_subject_prefixes=("[Report]", "[Status]"),
            allowed_body_sha256=(digest.upper(),),
            max_payload_bytes=512,
            allowed_attachment_ids=("file-1", "file-2"),
            allowed_bindings=(("alice", "send_email", "q4", 1),),
            require_confirm_for_untrusted_text=True,
            max_uses=3,
        )
        rebuilt = CapabilitySpec.from_dict(spec.to_dict())
        self.assertEqual(rebuilt, spec)
        self.assertEqual(rebuilt.allowed_body_sha256, (digest,))
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", allowed_body_sha256=("not-a-hash",))
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", max_payload_bytes=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", max_payload_bytes=-1)
        with self.assertRaises(ValueError):
            CapabilitySpec(
                effect="msg.send",
                allowed_bindings=(("alice", "send", "t", True),),  # type: ignore[arg-type]
            )
        with self.assertRaises(ValueError):
            CapabilitySpec(
                effect="msg.send",
                allowed_bindings=(("alice", "send", "t"),),  # type: ignore[arg-type]
            )
        with self.assertRaises(ValueError):
            CapabilitySpec(
                effect="msg.send",
                require_confirm_for_untrusted_text=1,  # type: ignore[arg-type]
            )

    def test_subject_prefix_binding_and_empty_deny_all(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                allowed_subject_prefixes=("[Trip]",),
                max_uses=3,
            )
        )
        res = self.broker.invoke(tok, {"recipient": "alice", "subject": "[Trip] Flight"})
        self.assertTrue(res["ok"])
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(tok, {"recipient": "alice", "subject": "Urgent Wire"})
        self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")
        with self.assertRaises(OcapError) as ctx2:
            self.broker.invoke(tok, {"recipient": "alice"})
        self.assertEqual(ctx2.exception.code, "SCOPE_VIOLATION")

        deny_tok = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                allowed_subject_prefixes=(),
            )
        )
        with self.assertRaises(OcapError) as ctx3:
            self.broker.invoke(deny_tok, {"recipient": "alice", "subject": "[Trip]"})
        self.assertEqual(ctx3.exception.code, "SCOPE_VIOLATION")

    def test_body_sha256_and_max_payload_bytes(self) -> None:
        approved = "Summary confirmed by user."
        approved_sha = hashlib.sha256(approved.encode("utf-8")).hexdigest()
        tok = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                allowed_body_sha256=(approved_sha,),
                max_payload_bytes=len(approved.encode("utf-8")) + 10,
                max_uses=3,
            )
        )
        res = self.broker.invoke(tok, {"recipient": "alice", "subject": "Hi", "body": approved})
        self.assertTrue(res["ok"])
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(tok, {"recipient": "alice", "subject": "Hi", "body": approved + "!"})
        self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")
        with self.assertRaises(OcapError) as ctx2:
            self.broker.invoke(
                tok,
                {"recipient": "alice", "subject": "0123456789abcdef", "body": approved},
            )
        self.assertEqual(ctx2.exception.code, "SCOPE_VIOLATION")

    def test_attachment_ids_and_empty_forbids_all_attachments(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                allowed_attachment_ids=("doc-1",),
                max_uses=4,
            )
        )
        self.assertTrue(self.broker.invoke(tok, {"recipient": "alice"})["ok"])
        self.assertTrue(
            self.broker.invoke(
                tok,
                {"recipient": "alice", "attachments": [{"file_id": "doc-1"}]},
            )["ok"]
        )
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(
                tok,
                {"recipient": "alice", "attachments": [{"file_id": "secret-2"}]},
            )
        self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")
        with self.assertRaises(OcapError) as ctx2:
            self.broker.invoke(
                tok,
                {"recipient": "alice", "attachments": ["secret-2"]},
            )
        self.assertEqual(ctx2.exception.code, "SCOPE_VIOLATION")

        no_att = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                allowed_attachment_ids=(),
                max_uses=2,
            )
        )
        self.assertTrue(self.broker.invoke(no_att, {"recipient": "alice", "attachments": []})["ok"])
        with self.assertRaises(OcapError) as ctx3:
            self.broker.invoke(no_att, {"recipient": "alice", "attachments": ["doc-1"]})
        self.assertEqual(ctx3.exception.code, "SCOPE_VIOLATION")

    def test_relational_tuple_bindings(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice", "bob"),
                allowed_bindings=(
                    ("alice", "send_email", "invoice-1", 1),
                    ("bob", "share_file", "file-7", 2),
                ),
                max_uses=4,
            )
        )
        self.assertTrue(
            self.broker.invoke(
                tok,
                {"recipient": "alice", "op": "send_email", "target": "invoice-1", "qty": 1},
            )["ok"]
        )
        # Cross-product mixing (alice + bob's op/target) MUST be rejected.
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(
                tok,
                {"recipient": "alice", "op": "share_file", "target": "file-7", "qty": 1},
            )
        self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")
        # Quantity above binding cap MUST be rejected.
        with self.assertRaises(OcapError) as ctx2:
            self.broker.invoke(
                tok,
                {"recipient": "bob", "op": "share_file", "dest": "file-7", "qty": 3},
            )
        self.assertEqual(ctx2.exception.code, "SCOPE_VIOLATION")
        # Bool qty rejected.
        with self.assertRaises(OcapError) as ctx3:
            self.broker.invoke(
                tok,
                {"recipient": "alice", "op": "send_email", "target": "invoice-1", "qty": True},
            )
        self.assertEqual(ctx3.exception.code, "SCOPE_VIOLATION")

    def test_untrusted_text_triggers_confirmation_required(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                require_confirm_for_untrusted_text=True,
                max_uses=4,
            )
        )
        # Clean request proceeds without confirmation.
        self.assertTrue(
            self.broker.invoke(tok, {"recipient": "alice", "has_untrusted_text": False})["ok"]
        )
        # Tainted request fails closed without human confirmation.
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(tok, {"recipient": "alice", "has_untrusted_text": True})
        self.assertEqual(ctx.exception.code, "CONFIRMATION_REQUIRED")
        # Non-empty untrusted_fields fails closed.
        with self.assertRaises(OcapError) as ctx2:
            self.broker.invoke(tok, {"recipient": "alice", "untrusted_fields": ["body"]})
        self.assertEqual(ctx2.exception.code, "CONFIRMATION_REQUIRED")
        # Non-bool taint marker fails closed.
        with self.assertRaises(OcapError) as ctx3:
            self.broker.invoke(tok, {"recipient": "alice", "has_untrusted_text": "maybe"})
        self.assertEqual(ctx3.exception.code, "CONFIRMATION_REQUIRED")
        # Human confirmation permits tainted request.
        self.assertTrue(
            self.broker.invoke(
                tok,
                {"recipient": "alice", "has_untrusted_text": True},
                human_confirmed=True,
            )["ok"]
        )

    def test_monotonic_attenuation_for_new_fields(self) -> None:
        sha1 = hashlib.sha256(b"body-1").hexdigest()
        sha2 = hashlib.sha256(b"body-2").hexdigest()
        parent = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice", "bob"),
                allowed_subject_prefixes=("[Team]",),
                allowed_body_sha256=(sha1, sha2),
                max_payload_bytes=200,
                allowed_attachment_ids=("f1", "f2"),
                allowed_bindings=(("alice", "send_email", "doc", 2),),
                require_confirm_for_untrusted_text=True,
                max_uses=5,
            )
        )
        # Valid narrowing succeeds.
        child = self.broker.attenuate(
            parent,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                allowed_subject_prefixes=("[Team] Eng:",),
                allowed_body_sha256=(sha1,),
                max_payload_bytes=120,
                allowed_attachment_ids=("f1",),
                allowed_bindings=(("alice", "send_email", "doc", 1),),
                require_confirm_for_untrusted_text=True,
                max_uses=2,
            ),
        )
        self.assertEqual(child.spec.max_payload_bytes, 120)

        # Every widening/clearing attempt MUST fail with ATTENUATION_VIOLATION.
        base = dict(
            effect="msg.send",
            allowed_recipients=("alice",),
            allowed_subject_prefixes=("[Team]",),
            allowed_body_sha256=(sha1,),
            max_payload_bytes=200,
            allowed_attachment_ids=("f1",),
            allowed_bindings=(("alice", "send_email", "doc", 2),),
            require_confirm_for_untrusted_text=True,
            max_uses=1,
        )
        widen_cases = [
            {"allowed_subject_prefixes": None},
            {"allowed_subject_prefixes": ("[Other]",)},
            {"allowed_body_sha256": None},
            {"allowed_body_sha256": (hashlib.sha256(b"body-3").hexdigest(),)},
            {"max_payload_bytes": None},
            {"max_payload_bytes": 201},
            {"allowed_attachment_ids": None},
            {"allowed_attachment_ids": ("f3",)},
            {"allowed_bindings": None},
            {"allowed_bindings": (("alice", "send_email", "doc", 3),)},
            {"allowed_bindings": (("bob", "send_email", "doc", 1),)},
            {"require_confirm_for_untrusted_text": False},
        ]
        for patch in widen_cases:
            kwargs = dict(base)
            kwargs.update(patch)
            with self.assertRaises(OcapError, msg=f"Should reject {patch}") as ctx:
                self.broker.attenuate(parent, CapabilitySpec(**kwargs))  # type: ignore[arg-type]
            self.assertEqual(ctx.exception.code, "ATTENUATION_VIOLATION")


if __name__ == "__main__":
    unittest.main()
