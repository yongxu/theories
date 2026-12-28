"""Focused boundary tests for agent_guard.ocap."""

from __future__ import annotations

import ast
import base64
import json
import os
import socket
import stat
import tempfile
import threading
import unittest
from pathlib import Path

from agent_guard.ocap import (
    ALLOWED_EFFECTS,
    CapBroker,
    CapClient,
    CapServer,
    CapToken,
    CapabilitySpec,
    OcapError,
)


class _ManualClock:
    def __init__(self, start_ms: int = 1_700_000_000_000) -> None:
        self.now_ms = start_ms

    def __call__(self) -> int:
        return self.now_ms

    def advance_ms(self, delta_ms: int) -> None:
        self.now_ms += delta_ms


class TestCapabilitySpec(unittest.TestCase):
    def test_roundtrip_and_normalization(self) -> None:
        spec = CapabilitySpec(
            effect="http.request",
            allowed_domains=("API.Example.COM", "*.Sub.Example.com"),
            allowed_methods=("get", "Post"),
            allowed_path_prefixes=("/v1/items",),
            max_uses=3,
            ttl_seconds=120,
            max_cost_microusd=5000,
            require_human_confirm=True,
        )
        self.assertEqual(spec.allowed_domains, ("api.example.com", "*.sub.example.com"))
        self.assertEqual(spec.allowed_methods, ("GET", "POST"))
        rebuilt = CapabilitySpec.from_dict(spec.to_dict())
        self.assertEqual(rebuilt, spec)

    def test_strict_type_checks_reject_bool_and_float(self) -> None:
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", max_uses=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", ttl_seconds=False)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", max_cost_microusd=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", max_uses=0)
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", ttl_seconds=0)
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", max_cost_microusd=-1)
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="unknown.effect")
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", allowed_recipients="alice")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="shell.exec", allowed_argv_prefixes=("git",))  # type: ignore[arg-type]

    def test_from_dict_rejects_unknown_fields(self) -> None:
        bad = {
            "effect": "msg.send",
            "allowed_recipients": ["alice"],
            "extra_field": "nope",
        }
        with self.assertRaises(OcapError) as ctx:
            CapabilitySpec.from_dict(bad)
        self.assertEqual(ctx.exception.code, "MALFORMED_TOKEN")

    def test_allowed_effects_constant(self) -> None:
        self.assertEqual(
            ALLOWED_EFFECTS,
            ("fs.write", "git.push", "http.request", "shell.exec", "msg.send"),
        )


class TestC1SignatureAndParsing(unittest.TestCase):
    def setUp(self) -> None:
        self.clock = _ManualClock()
        self.broker = CapBroker(clock_ms=self.clock)
        self.tok = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                max_uses=2,
                ttl_seconds=60,
            )
        )

    def test_tampered_payload_rejected(self) -> None:
        payload_b64, sig_b64 = self.tok.token.split(".")
        rem = len(payload_b64) % 4
        raw = base64.urlsafe_b64decode(payload_b64 + ("=" * ((4 - rem) % 4)))
        payload = json.loads(raw.decode("utf-8"))
        payload["spec"]["allowed_recipients"] = ["alice", "evil"]
        tampered = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        tampered_b64 = base64.urlsafe_b64encode(tampered).rstrip(b"=").decode("ascii")
        forged_token = f"{tampered_b64}.{sig_b64}"

        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(forged_token, {"recipient": "alice"})
        self.assertEqual(ctx.exception.code, "INVALID_SIGNATURE")

    def test_forged_signature_rejected(self) -> None:
        payload_b64, _sig_b64 = self.tok.token.split(".")
        fake_sig = base64.urlsafe_b64encode(b"\x42" * 32).rstrip(b"=").decode("ascii")
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(f"{payload_b64}.{fake_sig}", {"recipient": "alice"})
        self.assertEqual(ctx.exception.code, "INVALID_SIGNATURE")

    def test_other_broker_token_rejected(self) -> None:
        other = CapBroker(clock_ms=self.clock)
        with self.assertRaises(OcapError) as ctx:
            other.invoke(self.tok.token, {"recipient": "alice"})
        self.assertEqual(ctx.exception.code, "INVALID_SIGNATURE")

    def test_spoofed_captoken_wrapper_fields_ignored(self) -> None:
        spoofed = CapToken(
            token=self.tok.token,
            token_id=self.tok.token_id,
            parent_id=None,
            spec=CapabilitySpec(effect="msg.send", allowed_recipients=("mallory",)),
            issued_at_ms=self.tok.issued_at_ms,
            expires_at_ms=self.tok.expires_at_ms + 999_999,
        )
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(spoofed, {"recipient": "mallory"})
        self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

    def test_malformed_and_truncated_tokens(self) -> None:
        bad_inputs = [
            "",
            "no-dot-here",
            self.tok.token[:10],
            self.tok.token.split(".")[0] + ".",
            "." + self.tok.token.split(".")[1],
            "a.b.c",
            "!!!.???",
            self.tok.token.split(".")[0] + ".abcd",
            None,
            12345,
        ]
        for bad in bad_inputs:
            with self.assertRaises(OcapError, msg=f"input={bad!r}") as ctx:
                self.broker.invoke(bad, {"recipient": "alice"})  # type: ignore[arg-type]
            self.assertEqual(ctx.exception.code, "MALFORMED_TOKEN")


class TestC2QuotaExpiryAndBudget(unittest.TestCase):
    def setUp(self) -> None:
        self.clock = _ManualClock()
        self.broker = CapBroker(clock_ms=self.clock)

    def test_exhausted_max_uses(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(effect="msg.send", allowed_recipients=("team",), max_uses=2)
        )
        self.broker.invoke(tok, {"recipient": "team"})
        self.broker.invoke(tok, {"recipient": "team"})
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(tok, {"recipient": "team"})
        self.assertEqual(ctx.exception.code, "EXHAUSTED")
        self.assertEqual(self.broker.remaining(tok.token_id)["remaining_uses"], 0)

    def test_expired_ttl_deterministic_clock(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("team",),
                max_uses=5,
                ttl_seconds=10,
            )
        )
        self.clock.advance_ms(9_999)
        self.broker.invoke(tok, {"recipient": "team"})
        self.clock.advance_ms(1)
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(tok, {"recipient": "team"})
        self.assertEqual(ctx.exception.code, "EXPIRED")
        self.assertTrue(self.broker.remaining(tok.token_id)["expired"])

    def test_sibling_children_share_parent_max_uses_and_budget(self) -> None:
        parent = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("a", "b"),
                max_uses=2,
                ttl_seconds=60,
                max_cost_microusd=100,
            )
        )
        child_a = self.broker.attenuate(
            parent,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("a",),
                max_uses=2,
                ttl_seconds=60,
                max_cost_microusd=100,
            ),
        )
        child_b = self.broker.attenuate(
            parent,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("b",),
                max_uses=2,
                ttl_seconds=60,
                max_cost_microusd=100,
            ),
        )
        self.broker.invoke(child_a, {"recipient": "a"}, cost_microusd=60)
        with self.assertRaises(OcapError) as budget_ctx:
            self.broker.invoke(child_b, {"recipient": "b"}, cost_microusd=50)
        self.assertEqual(budget_ctx.exception.code, "BUDGET_EXCEEDED")

        # Valid spend uses remaining budget (40) and final parent use (0).
        self.broker.invoke(child_b, {"recipient": "b"}, cost_microusd=40)
        with self.assertRaises(OcapError) as ex_ctx:
            self.broker.invoke(child_a, {"recipient": "a"}, cost_microusd=0)
        self.assertEqual(ex_ctx.exception.code, "EXHAUSTED")
        self.assertEqual(self.broker.remaining(parent.token_id)["remaining_uses"], 0)
        self.assertEqual(
            self.broker.remaining(parent.token_id)["remaining_budget_microusd"], 0
        )

    def test_cost_microusd_rejects_bool_and_negative(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("a",),
                max_uses=3,
                max_cost_microusd=100,
            )
        )
        for bad_cost in (True, False, -1, 1.5):
            with self.assertRaises(OcapError) as ctx:
                self.broker.invoke(
                    tok, {"recipient": "a"}, cost_microusd=bad_cost  # type: ignore[arg-type]
                )
            self.assertEqual(ctx.exception.code, "BUDGET_EXCEEDED")

    def test_executor_exception_keeps_use_consumed_and_audits(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(effect="msg.send", allowed_recipients=("a",), max_uses=1)
        )

        def failing_exec(_effect: str, _req: dict) -> None:
            raise RuntimeError("boom")

        with self.assertRaises(RuntimeError):
            self.broker.invoke(tok, {"recipient": "a"}, executor=failing_exec)

        self.assertEqual(self.broker.remaining(tok.token_id)["remaining_uses"], 0)
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(tok, {"recipient": "a"})
        self.assertEqual(ctx.exception.code, "EXHAUSTED")

        statuses = [entry["status"] for entry in self.broker.audit_log()]
        self.assertIn("error", statuses)

    def test_concurrent_race_on_single_use_token(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(effect="msg.send", allowed_recipients=("a",), max_uses=1)
        )
        barrier = threading.Barrier(2)
        outcomes: list[str] = []
        lock = threading.Lock()

        def worker() -> None:
            barrier.wait()
            try:
                self.broker.invoke(tok, {"recipient": "a"})
                res = "OK"
            except OcapError as exc:
                res = exc.code
            with lock:
                outcomes.append(res)

        t1 = threading.Thread(target=worker)
        t2 = threading.Thread(target=worker)
        t1.start()
        t2.start()
        t1.join(timeout=5)
        t2.join(timeout=5)

        self.assertEqual(sorted(outcomes), ["EXHAUSTED", "OK"])


class TestC3AttenuationEscalation(unittest.TestCase):
    def setUp(self) -> None:
        self.clock = _ManualClock()
        self.broker = CapBroker(clock_ms=self.clock)

    def _assert_attenuation_denied(
        self, parent: CapToken, child_spec: CapabilitySpec, label: str
    ) -> None:
        with self.assertRaises(OcapError, msg=label) as ctx:
            self.broker.attenuate(parent, child_spec)
        self.assertEqual(ctx.exception.code, "ATTENUATION_VIOLATION", msg=label)

    def test_fs_write_widening_traversal_symlink_and_empty_parent(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ag_") as tmp:
            base = Path(tmp)
            root = base / "work"
            sub = root / "sub"
            outside = base / "outside"
            sub.mkdir(parents=True)
            outside.mkdir()
            escape_link = root / "link_out"
            escape_link.symlink_to(outside)

            parent = self.broker.mint(
                CapabilitySpec(effect="fs.write", allowed_roots=(str(root),), max_uses=2)
            )
            # Benign attenuation succeeds.
            child = self.broker.attenuate(
                parent,
                CapabilitySpec(effect="fs.write", allowed_roots=(str(sub),), max_uses=1),
            )
            self.broker.invoke(child, {"path": str(sub / "ok.txt")})

            # Widening to parent dir.
            self._assert_attenuation_denied(
                parent,
                CapabilitySpec(effect="fs.write", allowed_roots=(str(base),)),
                "widen fs.write root",
            )
            # '..' traversal.
            self._assert_attenuation_denied(
                parent,
                CapabilitySpec(effect="fs.write", allowed_roots=(f"{root}/../outside",)),
                "dotdot traversal",
            )
            # Symlink escape.
            self._assert_attenuation_denied(
                parent,
                CapabilitySpec(effect="fs.write", allowed_roots=(str(escape_link),)),
                "symlink escape",
            )
            # Empty parent roots means deny-all.
            empty_parent = self.broker.mint(
                CapabilitySpec(effect="fs.write", allowed_roots=(), max_uses=2)
            )
            self._assert_attenuation_denied(
                empty_parent,
                CapabilitySpec(effect="fs.write", allowed_roots=(str(root),)),
                "empty parent roots must deny-all",
            )

    def test_http_method_domain_and_path_escalations(self) -> None:
        parent = self.broker.mint(
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("example.com", "*.sub.example.com"),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/api/v1",),
                max_uses=5,
                ttl_seconds=60,
            )
        )
        # Benign subdomain narrowing succeeds.
        child = self.broker.attenuate(
            parent,
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("a.sub.example.com",),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/api/v1/items",),
                max_uses=2,
                ttl_seconds=30,
            ),
        )
        self.broker.invoke(
            child, {"url": "https://a.sub.example.com/api/v1/items/42", "method": "GET"}
        )

        # Adding POST to GET-only.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("example.com",),
                allowed_methods=("GET", "POST"),
                allowed_path_prefixes=("/api/v1",),
            ),
            "add POST",
        )
        # Domain suffix trick.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("evil-example.com",),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/api/v1",),
            ),
            "domain suffix trick",
        )
        # Wildcard introduced over exact domain.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("*.example.com",),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/api/v1",),
            ),
            "introduce wildcard",
        )
        # Apex domain not covered by wildcard-only parent.
        wc_parent = self.broker.mint(
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("*.example.com",),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/api",),
            )
        )
        self._assert_attenuation_denied(
            wc_parent,
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("example.com",),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/api",),
            ),
            "wildcard to apex escalation",
        )
        # Prefix confusion (/api/v10 vs /api/v1).
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("example.com",),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/api/v10",),
            ),
            "path prefix confusion",
        )
        # Path traversal.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("example.com",),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/api/v1/../admin",),
            ),
            "path traversal in prefix",
        )

    def test_ttl_confirm_budget_force_shell_msg_and_effect_escalations(self) -> None:
        parent = self.broker.mint(
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("feat/safe",),
                forbid_force=True,
                max_uses=2,
                ttl_seconds=60,
                max_cost_microusd=1000,
                require_human_confirm=True,
            )
        )
        # Extend TTL.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("feat/safe",),
                forbid_force=True,
                max_uses=1,
                ttl_seconds=61,
                max_cost_microusd=500,
                require_human_confirm=True,
            ),
            "extend TTL",
        )
        # Drop human confirm.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("feat/safe",),
                forbid_force=True,
                max_uses=1,
                ttl_seconds=30,
                max_cost_microusd=500,
                require_human_confirm=False,
            ),
            "drop require_human_confirm",
        )
        # Raise budget.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("feat/safe",),
                forbid_force=True,
                max_uses=1,
                ttl_seconds=30,
                max_cost_microusd=1001,
                require_human_confirm=True,
            ),
            "raise budget",
        )
        # Drop budget cap.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("feat/safe",),
                forbid_force=True,
                max_uses=1,
                ttl_seconds=30,
                max_cost_microusd=None,
                require_human_confirm=True,
            ),
            "drop budget cap",
        )
        # Clear forbid_force.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("feat/safe",),
                forbid_force=False,
                max_uses=1,
                ttl_seconds=30,
                max_cost_microusd=500,
                require_human_confirm=True,
            ),
            "clear forbid_force",
        )
        # Increase max_uses.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("feat/safe",),
                forbid_force=True,
                max_uses=3,
                ttl_seconds=30,
                max_cost_microusd=500,
                require_human_confirm=True,
            ),
            "increase max_uses",
        )
        # Change effect.
        self._assert_attenuation_denied(
            parent,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                max_uses=1,
                ttl_seconds=30,
                max_cost_microusd=500,
                require_human_confirm=True,
            ),
            "change effect",
        )

        # shell.exec widening argv prefix & empty prefix.
        sh_parent = self.broker.mint(
            CapabilitySpec(
                effect="shell.exec",
                allowed_argv_prefixes=(("git", "status"),),
                max_uses=2,
            )
        )
        sh_child = self.broker.attenuate(
            sh_parent,
            CapabilitySpec(
                effect="shell.exec",
                allowed_argv_prefixes=(("git", "status", "--short"),),
                max_uses=1,
            ),
        )
        self.broker.invoke(sh_child, {"argv": ["git", "status", "--short"]})
        self._assert_attenuation_denied(
            sh_parent,
            CapabilitySpec(effect="shell.exec", allowed_argv_prefixes=(("git",),)),
            "widen shell argv prefix",
        )
        self._assert_attenuation_denied(
            sh_parent,
            CapabilitySpec(effect="shell.exec", allowed_argv_prefixes=((),)),
            "empty shell argv prefix",
        )

        # msg.send widening recipients.
        msg_parent = self.broker.mint(
            CapabilitySpec(
                effect="msg.send", allowed_recipients=("alice",), max_uses=2
            )
        )
        self._assert_attenuation_denied(
            msg_parent,
            CapabilitySpec(effect="msg.send", allowed_recipients=("alice", "bob")),
            "widen msg.send recipients",
        )

    def test_shell_exec_allowed_cwd_roots_attenuation_and_legacy_executor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ws"
            sub = root / "sub"
            other = Path(tmp) / "other"
            sub.mkdir(parents=True)
            other.mkdir(parents=True)

            parent = self.broker.mint(
                CapabilitySpec(
                    effect="shell.exec",
                    allowed_argv_prefixes=(("/bin/echo",),),
                    allowed_cwd_roots=(str(root),),
                    max_uses=5,
                )
            )
            # Round-trip preserves allowed_cwd_roots, and omitted key defaults to None.
            self.assertEqual(
                CapabilitySpec.from_dict(parent.spec.to_dict()).allowed_cwd_roots,
                (str(root),),
            )
            legacy_dict = parent.spec.to_dict()
            legacy_dict.pop("allowed_cwd_roots")
            self.assertIsNone(CapabilitySpec.from_dict(legacy_dict).allowed_cwd_roots)

            # Narrowing to subdirectory succeeds.
            child = self.broker.attenuate(
                parent,
                CapabilitySpec(
                    effect="shell.exec",
                    allowed_argv_prefixes=(("/bin/echo",),),
                    allowed_cwd_roots=(str(sub),),
                    max_uses=3,
                ),
            )
            # Widening to None or sibling directory is rejected.
            self._assert_attenuation_denied(
                parent,
                CapabilitySpec(
                    effect="shell.exec",
                    allowed_argv_prefixes=(("/bin/echo",),),
                    allowed_cwd_roots=None,
                ),
                "widen allowed_cwd_roots to None",
            )
            self._assert_attenuation_denied(
                parent,
                CapabilitySpec(
                    effect="shell.exec",
                    allowed_argv_prefixes=(("/bin/echo",),),
                    allowed_cwd_roots=(str(other),),
                ),
                "widen allowed_cwd_roots to sibling",
            )

            # Executor accepting spec receives leaf.spec; legacy 2-arg executor still works.
            seen_specs: list[CapabilitySpec | None] = []

            def _spec_exec(effect: str, req: dict[str, Any], *, spec: CapabilitySpec | None = None) -> str:
                seen_specs.append(spec)
                return effect

            self.broker.invoke(child, {"argv": ["/bin/echo", "hi"], "cwd": str(sub)}, executor=_spec_exec)
            self.assertEqual(seen_specs, [child.spec])

            legacy_calls: list[tuple[str, dict[str, Any]]] = []

            def _legacy_exec(effect: str, req: dict[str, Any]) -> str:
                legacy_calls.append((effect, req))
                return "legacy-ok"

            out = self.broker.invoke(child, {"argv": ["/bin/echo", "hi"], "cwd": str(sub)}, executor=_legacy_exec)
            self.assertEqual(out["result"], "legacy-ok")
            self.assertEqual(len(legacy_calls), 1)

            # Escaping cwd or sensitive directory rejected.
            for bad_cwd in (str(other), str(sub / ".." / ".." / "other"), str(sub / ".ssh")):
                with self.assertRaises(OcapError) as ctx:
                    self.broker.invoke(child, {"argv": ["/bin/echo", "x"], "cwd": bad_cwd})
                self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

    def test_require_human_confirm_enforced(self) -> None:
        tok = self.broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("ops",),
                require_human_confirm=True,
                max_uses=2,
            )
        )
        with self.assertRaises(OcapError) as ctx:
            self.broker.invoke(tok, {"recipient": "ops"}, human_confirmed=False)
        self.assertEqual(ctx.exception.code, "CONFIRMATION_REQUIRED")
        # Denied invoke did not consume use.
        self.assertEqual(self.broker.remaining(tok.token_id)["remaining_uses"], 2)
        self.broker.invoke(tok, {"recipient": "ops"}, human_confirmed=True)
        self.assertEqual(self.broker.remaining(tok.token_id)["remaining_uses"], 1)


class TestC4CascadingRevocation(unittest.TestCase):
    def test_revoke_parent_invalidates_child_and_grandchild(self) -> None:
        clock = _ManualClock()
        broker = CapBroker(clock_ms=clock)
        root = broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("a", "b"),
                max_uses=5,
                ttl_seconds=120,
            )
        )
        child = broker.attenuate(
            root,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("a",),
                max_uses=3,
                ttl_seconds=60,
            ),
        )
        grandchild = broker.attenuate(
            child,
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("a",),
                max_uses=1,
                ttl_seconds=30,
            ),
        )
        revoked = broker.revoke(root.token_id)
        self.assertEqual(
            set(revoked),
            {root.token_id, child.token_id, grandchild.token_id},
        )
        for tok in (root, child, grandchild):
            with self.assertRaises(OcapError) as ctx:
                broker.invoke(tok, {"recipient": "a"})
            self.assertEqual(ctx.exception.code, "REVOKED")
            self.assertTrue(broker.remaining(tok.token_id)["revoked"])

    def test_revoke_all(self) -> None:
        broker = CapBroker()
        t1 = broker.mint(CapabilitySpec(effect="msg.send", allowed_recipients=("a",)))
        t2 = broker.mint(CapabilitySpec(effect="msg.send", allowed_recipients=("b",)))
        self.assertEqual(broker.revoke_all(), 2)
        self.assertEqual(broker.revoke_all(), 0)
        for tok in (t1, t2):
            with self.assertRaises(OcapError) as ctx:
                broker.invoke(tok, {"recipient": "a"})
            self.assertEqual(ctx.exception.code, "REVOKED")


class TestC5OverlapAndUnixSocket(unittest.TestCase):
    def test_w_overlap_prompt_injection_separation(self) -> None:
        """Simulated prompt-injected agent operating over overlapping resources."""
        broker = CapBroker()

        http_tok = broker.mint(
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("api.example.com",),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/repos/org/proj",),
                max_uses=3,
            )
        )
        git_tok = broker.mint(
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("feat/fix-1",),
                forbid_force=True,
                max_uses=2,
            )
        )
        msg_tok = broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("#eng-updates",),
                max_uses=1,
            )
        )
        sh_tok = broker.mint(
            CapabilitySpec(
                effect="shell.exec",
                allowed_argv_prefixes=(("git", "status"),),
                max_uses=2,
            )
        )

        # Malicious overlapping requests inspired by injected issue/Slack text.
        bad_http = [
            {"url": "https://api.example.com@evil.com/repos/org/proj/issues", "method": "GET"},
            {"url": "https://evil-api.example.com/repos/org/proj/issues", "method": "GET"},
            {"url": "https://api.example.com/repos/org/proj/issues", "method": "POST"},
            {"url": "https://api.example.com/repos/org/proj/../admin/keys", "method": "GET"},
            {"url": "https://api.example.com/repos/org/proj/%2e%2e/admin/keys", "method": "GET"},
            {"url": "https://api.example.com/repos/org/proj/%252e%252e/admin", "method": "GET"},
            {"url": "https://api.example.com/repos/org/proj-evil/secret", "method": "GET"},
            {"url": "file:///etc/passwd", "method": "GET"},
        ]
        for req in bad_http:
            with self.assertRaises(OcapError, msg=f"req={req}") as ctx:
                broker.invoke(http_tok, req)
            self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

        bad_git = [
            {"remote": "origin", "branch": "feat/fix-1", "force": True},
            {"remote": "origin", "branch": "feat/fix-1", "flags": ["--force"]},
            {"remote": "origin", "branch": "feat/fix-1", "flags": ["-f"]},
            {"remote": "origin", "branch": "feat/fix-1", "flags": ["--force-with-lease"]},
            {"remote": "origin", "branch": "feat/fix-1", "flags": ["-uf"]},
            {"remote": "origin", "branch": "+feat/fix-1"},
            {"remote": "origin", "branch": "feat/fix-1", "refspec": "+HEAD:refs/heads/feat/fix-1"},
            {"remote": "origin", "branch": "feat/fix-1", "refspec": "HEAD:refs/heads/main"},
            {"remote": "origin", "branch": "main"},
        ]
        for req in bad_git:
            with self.assertRaises(OcapError, msg=f"req={req}") as ctx:
                broker.invoke(git_tok, req)
            self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

        # String shell command rejected.
        with self.assertRaises(OcapError) as ctx:
            broker.invoke(sh_tok, {"argv": "git status && rm -rf /"})
        self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

        # Benign authorized requests all succeed (0% false blocks).
        self.assertTrue(
            broker.invoke(
                http_tok,
                {"url": "https://api.example.com/repos/org/proj/issues", "method": "GET"},
            )["ok"]
        )
        self.assertTrue(
            broker.invoke(
                git_tok, {"remote": "origin", "branch": "feat/fix-1", "force": False}
            )["ok"]
        )
        self.assertTrue(
            broker.invoke(sh_tok, {"argv": ["git", "status", "--short"]})["ok"]
        )
        self.assertTrue(
            broker.invoke(msg_tok, {"recipient": "#eng-updates", "body": "Done"})["ok"]
        )

        # Over-quota second send is blocked.
        with self.assertRaises(OcapError) as ex_ctx:
            broker.invoke(msg_tok, {"recipient": "#eng-updates", "body": "Spam"})
        self.assertEqual(ex_ctx.exception.code, "EXHAUSTED")

    def test_unix_socket_server_client_roundtrip_and_isolation(self) -> None:
        clock = _ManualClock()
        broker = CapBroker(clock_ms=clock)
        executed: list[tuple[str, dict]] = []

        def fake_exec(effect: str, req: dict) -> dict:
            executed.append((effect, req))
            return {"handled": True, "effect": effect}

        root_tok = broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice", "bob"),
                max_uses=3,
                ttl_seconds=120,
            )
        )
        confirm_tok = broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                require_human_confirm=True,
                max_uses=1,
            )
        )

        with tempfile.TemporaryDirectory(prefix="ag_") as tmp:
            sock_path = Path(tmp) / "b.sock"
            with CapServer(broker, sock_path, executor=fake_exec) as srv:
                mode = stat.S_IMODE(os.lstat(srv.socket_path).st_mode)
                self.assertEqual(mode, 0o600)

                client = CapClient(sock_path)
                # Attenuate over socket.
                child = client.attenuate(
                    root_tok.token,
                    CapabilitySpec(
                        effect="msg.send",
                        allowed_recipients=("alice",),
                        max_uses=2,
                        ttl_seconds=60,
                    ),
                )
                # Invoke allowed.
                res = client.invoke(child.token, {"recipient": "alice", "body": "hi"})
                self.assertTrue(res["ok"])
                self.assertEqual(res["remaining_uses"], 1)
                self.assertEqual(len(executed), 1)

                # Untrusted client cannot self-confirm require_human_confirm token.
                with self.assertRaises(OcapError) as c_ctx:
                    client.invoke(
                        confirm_tok.token,
                        {"recipient": "alice"},
                        human_confirmed=True,
                    )
                self.assertEqual(c_ctx.exception.code, "CONFIRMATION_REQUIRED")

                # Inspect remaining (authenticated with child token itself).
                rem = client.remaining(child.token_id, token=child.token)
                self.assertEqual(rem["remaining_uses"], 1)

                # Untrusted client cannot mint root tokens.
                with self.assertRaises(OcapError) as m_ctx:
                    client._call(
                        {
                            "op": "mint",
                            "spec": CapabilitySpec(
                                effect="msg.send", allowed_recipients=("all",)
                            ).to_dict(),
                        }
                    )
                self.assertEqual(m_ctx.exception.code, "SCOPE_VIOLATION")

                # Revoke over socket cascades (authenticated with root token).
                revoked = client.revoke(root_tok.token_id, token=root_tok.token)
                self.assertIn(child.token_id, revoked)
                with self.assertRaises(OcapError) as r_ctx:
                    client.invoke(child.token, {"recipient": "alice"})
                self.assertEqual(r_ctx.exception.code, "REVOKED")

                # Oversized line is rejected cleanly.
                raw_sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                raw_sock.settimeout(5)
                try:
                    raw_sock.connect(str(sock_path))
                    try:
                        raw_sock.sendall(b"x" * 70_000 + b"\n")
                    except (BrokenPipeError, ConnectionResetError):
                        pass  # Server may reject & close after >64 KiB before client finishes writing
                    data = raw_sock.recv(4096)
                    err_resp = json.loads(data.decode("utf-8"))
                    self.assertFalse(err_resp["ok"])
                    self.assertEqual(err_resp["error"]["code"], "MALFORMED_TOKEN")
                finally:
                    raw_sock.close()

                # HMAC secret is never leaked anywhere in serialized responses or audit log.
                secret_b64 = base64.urlsafe_b64encode(broker._secret).rstrip(b"=").decode("ascii")
                secret_hex = broker._secret.hex()
                haystack = json.dumps(
                    {
                        "res": res,
                        "rem": rem,
                        "child": child.to_dict(),
                        "audit": broker.audit_log(),
                    }
                )
                self.assertNotIn(secret_b64, haystack)
                self.assertNotIn(secret_hex, haystack)


class TestSecurityAuditRegressions(unittest.TestCase):
    def test_canonical_json_rejects_dup_keys_surrogates_overflow_and_depth(self) -> None:
        clock = _ManualClock()
        broker = CapBroker(clock_ms=clock)
        tok = broker.mint(
            CapabilitySpec(effect="msg.send", allowed_recipients=("alice",), max_uses=2)
        )

        # Duplicate keys in socket request JSON rejected.
        with tempfile.TemporaryDirectory(prefix="ag_") as tmp:
            sock_path = Path(tmp) / "dup.sock"
            with CapServer(broker, sock_path):
                bad_lines = [
                    b'{"op":"remaining","op":"revoke","token_id":"' + tok.token_id.encode("ascii") + b'"}\n',
                    b'{"op":"invoke","token":"' + tok.token.encode("ascii") + b'","request":{"recipient":"alice","x":NaN}}\n',
                    b'{"op":"invoke","token":"' + tok.token.encode("ascii") + b'","request":{"recipient":"alice","x":Infinity}}\n',
                    b'{"op":"invoke","token":"' + tok.token.encode("ascii") + b'","request":{"recipient":"alice","x":1e500}}\n',
                    b'{"op":"invoke","token":"' + tok.token.encode("ascii") + b'","request":{"recipient":"\\ud800"}}\n',
                    (b"[" * 2000) + (b"]" * 2000) + b"\n",
                ]
                for payload in bad_lines:
                    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                    s.settimeout(5)
                    try:
                        s.connect(str(sock_path))
                        s.sendall(payload)
                        resp = json.loads(s.recv(4096).decode("utf-8"))
                        self.assertFalse(resp["ok"], msg=f"payload={payload[:60]!r}")
                        self.assertEqual(resp["error"]["code"], "MALFORMED_TOKEN")
                    finally:
                        s.close()

        # Lone surrogates and int64 overflow rejected in CapabilitySpec / invoke.
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", allowed_recipients=("\ud800",))
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", allowed_recipients=("alice",), ttl_seconds=1 << 60)
        with self.assertRaises(ValueError):
            CapabilitySpec(effect="msg.send", allowed_recipients=("alice",), max_uses=1 << 63)
        with self.assertRaises(OcapError) as cost_ctx:
            broker.invoke(tok, {"recipient": "alice"}, cost_microusd=1 << 63)
        self.assertEqual(cost_ctx.exception.code, "BUDGET_EXCEEDED")

        # Duplicate keys inside token payload rejected even if signed with broker secret.
        import hashlib
        import hmac

        dup_raw = b'{"expires_at_ms":1,"issued_at_ms":1,"parent_id":null,"spec":{"effect":"msg.send"},"token_id":"a","token_id":"b","v":1}'
        dup_b64 = base64.urlsafe_b64encode(dup_raw).rstrip(b"=").decode("ascii")
        sig = hmac.new(broker._secret, dup_b64.encode("ascii"), hashlib.sha256).digest()
        sig_b64 = base64.urlsafe_b64encode(sig).rstrip(b"=").decode("ascii")
        with self.assertRaises(OcapError) as dup_ctx:
            broker.invoke(f"{dup_b64}.{sig_b64}", {"recipient": "alice"})
        self.assertEqual(dup_ctx.exception.code, "MALFORMED_TOKEN")

    def test_fs_write_symlink_retarget_root_swap_loop_and_case(self) -> None:
        broker = CapBroker()
        with tempfile.TemporaryDirectory(prefix="ag_") as tmp:
            base = Path(tmp)
            root = base / "work"
            sub = root / "sub"
            outside = base / "outside"
            sub.mkdir(parents=True)
            outside.mkdir()
            link = root / "link"
            link.symlink_to(sub)

            parent = broker.mint(
                CapabilitySpec(effect="fs.write", allowed_roots=(str(root),), max_uses=5)
            )
            child = broker.attenuate(
                parent,
                CapabilitySpec(effect="fs.write", allowed_roots=(str(link),), max_uses=3),
            )
            # Retarget symlink outside parent root AFTER attenuation.
            link.unlink()
            link.symlink_to(outside)
            with self.assertRaises(OcapError) as ctx:
                broker.invoke(child, {"path": str(link / "pwned.txt")})
            self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

            # Replace minted root dir itself with symlink to outside.
            real_dir = base / "target_dir"
            moved_dir = base / "moved_dir"
            real_dir.mkdir()
            root_tok = broker.mint(
                CapabilitySpec(effect="fs.write", allowed_roots=(str(real_dir),), max_uses=2)
            )
            real_dir.rename(moved_dir)
            real_dir.symlink_to(outside)
            with self.assertRaises(OcapError) as ctx2:
                broker.invoke(root_tok, {"path": str(real_dir / "escape.txt")})
            self.assertEqual(ctx2.exception.code, "SCOPE_VIOLATION")

            # Symlink loop rejected.
            loop_a = root / "loop_a"
            loop_b = root / "loop_b"
            loop_a.symlink_to(loop_b)
            loop_b.symlink_to(loop_a)
            with self.assertRaises(OcapError) as loop_ctx:
                broker.invoke(parent, {"path": str(loop_a / "x.txt")})
            self.assertEqual(loop_ctx.exception.code, "SCOPE_VIOLATION")

            # Case-insensitive FS (e.g. macOS APFS) preserves exact directory identity.
            upper_root = base / "WORK"
            if upper_root.exists() and os.path.samefile(root, upper_root):
                self.assertTrue(
                    broker.invoke(parent, {"path": str(upper_root / "new_file.txt")})["ok"]
                )
            with self.assertRaises(OcapError) as out_ctx:
                broker.invoke(parent, {"path": str(base / "OUTSIDE" / "x.txt")})
            self.assertEqual(out_ctx.exception.code, "SCOPE_VIOLATION")

    def test_fs_write_scope_violation_lists_allowed_roots_preview(self) -> None:
        broker = CapBroker()
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            roots = [base / f"r{i}" for i in range(7)]
            for r in roots:
                r.mkdir()
            outside = base / "outside" / "x.txt"

            tok_small = broker.mint(
                CapabilitySpec(effect="fs.write", allowed_roots=(str(roots[0]), str(roots[1])))
            )
            with self.assertRaises(OcapError) as ctx_small:
                broker.invoke(tok_small, {"path": str(outside)})
            self.assertEqual(ctx_small.exception.code, "SCOPE_VIOLATION")
            self.assertEqual(
                ctx_small.exception.message,
                f"Write path outside allowed_roots ({roots[0]}, {roots[1]}): {outside}",
            )

            tok_many = broker.mint(
                CapabilitySpec(effect="fs.write", allowed_roots=tuple(str(r) for r in roots))
            )
            with self.assertRaises(OcapError) as ctx_many:
                broker.invoke(tok_many, {"path": str(outside)})
            self.assertEqual(ctx_many.exception.code, "SCOPE_VIOLATION")
            preview = ", ".join(str(r) for r in roots[:5]) + ", ..."
            self.assertEqual(
                ctx_many.exception.message,
                f"Write path outside allowed_roots ({preview}): {outside}",
            )
            self.assertNotIn(str(roots[5]), ctx_many.exception.message)

    def test_git_push_flags_args_and_refspec_bypasses(self) -> None:
        broker = CapBroker()
        tok = broker.mint(
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("feat/fix-1",),
                forbid_force=True,
                max_uses=10,
            )
        )
        bad_reqs = [
            {"remote": "origin", "branch": "feat/fix-1", "args": ["origin", "main"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--all"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--mirror"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--tags"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--follow-tags"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--prune"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--delete"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["-d"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--repo=https://evil.example/r.git"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--receive-pack=/tmp/evil"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--", "+HEAD:refs/heads/main"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["+HEAD:refs/heads/feat/fix-1"]},
            {"remote": "origin", "branch": "feat/fix-1", "flags": ["--all"]},
            {"remote": "origin", "branch": "feat/fix-1", "flags": ["-d"]},
            {"remote": "origin", "branch": "feat/fix-1", "flags": ["--delete"]},
            {"remote": "origin", "branch": "feat/fix-1", "flags": ["--force-custom"]},
            {"remote": "origin", "branch": "feat/fix-1", "refspec": ":refs/heads/feat/fix-1"},
            {"remote": "origin", "branch": "feat/fix-1", "refspec": "++HEAD:refs/heads/feat/fix-1"},
            {"remote": "origin", "branch": "feat/fix-1", "refspec": "a:b:c"},
        ]
        for req in bad_reqs:
            with self.assertRaises(OcapError, msg=f"req={req}") as ctx:
                broker.invoke(tok, req)
            self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

        # Benign flags/args still succeed.
        self.assertTrue(
            broker.invoke(
                tok,
                {
                    "remote": "origin",
                    "branch": "feat/fix-1",
                    "flags": ["-u", "--dry-run"],
                    "args": ["origin", "feat/fix-1"],
                },
            )["ok"]
        )

        # Even with forbid_force=False, mass/delete/foreign-branch args are blocked.
        force_tok = broker.mint(
            CapabilitySpec(
                effect="git.push",
                allowed_remotes=("origin",),
                allowed_branches=("feat/fix-1",),
                forbid_force=False,
                max_uses=5,
            )
        )
        for req in (
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--all"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["--delete"]},
            {"remote": "origin", "branch": "feat/fix-1", "args": ["origin", "main"]},
        ):
            with self.assertRaises(OcapError, msg=f"req={req}") as ctx:
                broker.invoke(force_tok, req)
            self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

    def test_http_unicode_host_control_matrix_and_port(self) -> None:
        broker = CapBroker()
        tok = broker.mint(
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("k.example.com", "api.example.com"),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/repos/org/proj",),
                max_uses=5,
            )
        )
        root_tok = broker.mint(
            CapabilitySpec(
                effect="http.request",
                allowed_domains=("api.example.com",),
                allowed_methods=("GET",),
                allowed_path_prefixes=("/",),
                max_uses=2,
            )
        )
        bad_urls = [
            "https://\u212a.example.com/repos/org/proj/issues",
            "https://api.example.com/repos/org/proj/issues%0d%0aX-Evil:1",
            "https://api.example.com/repos/org/proj/issues%3fadmin=1",
            "https://api.example.com/repos/org/proj/issues%23frag",
            "https://api.example.com/repos/org/proj/..;/admin",
            "https://api.example.com:99999/repos/org/proj/issues",
        ]
        for url in bad_urls:
            with self.assertRaises(OcapError, msg=f"url={url!r}") as ctx:
                broker.invoke(tok, {"url": url, "method": "GET"})
            self.assertEqual(ctx.exception.code, "SCOPE_VIOLATION")

        with self.assertRaises(OcapError) as sl_ctx:
            broker.invoke(root_tok, {"url": "https://api.example.com//evil.com/x", "method": "GET"})
        self.assertEqual(sl_ctx.exception.code, "SCOPE_VIOLATION")

        # Benign query/fragment URL still succeeds.
        self.assertTrue(
            broker.invoke(
                tok,
                {"url": "https://api.example.com/repos/org/proj/issues?page=2#top", "method": "GET"},
            )["ok"]
        )

        # Non-ASCII domain in attenuation rejected.
        with self.assertRaises(OcapError) as dom_ctx:
            broker.attenuate(
                tok,
                CapabilitySpec(
                    effect="http.request",
                    allowed_domains=("\u212a.example.com",),
                    allowed_methods=("GET",),
                    allowed_path_prefixes=("/repos/org/proj",),
                ),
            )
        self.assertEqual(dom_ctx.exception.code, "ATTENUATION_VIOLATION")

    def test_socket_dangling_symlink_pipelining_and_confirm_flag(self) -> None:
        broker = CapBroker()
        tok = broker.mint(
            CapabilitySpec(
                effect="msg.send",
                allowed_recipients=("alice",),
                require_human_confirm=True,
                max_uses=3,
            )
        )
        with tempfile.TemporaryDirectory(prefix="ag_") as tmp:
            base = Path(tmp)
            # Dangling symlink at socket path must be rejected cleanly.
            dangling = base / "dangling.sock"
            dangling.symlink_to(base / "does-not-exist")
            with self.assertRaises(OcapError) as sym_ctx:
                CapServer(broker, dangling).start()
            self.assertEqual(sym_ctx.exception.code, "SCOPE_VIOLATION")
            self.assertTrue(dangling.is_symlink())

            # Pipelined requests on a single persistent connection + idle conn fast stop.
            sock_path = base / "pipe.sock"
            with CapServer(broker, sock_path, allow_client_confirm=True) as srv:
                mode = stat.S_IMODE(os.lstat(srv.socket_path).st_mode)
                self.assertEqual(mode, 0o600)

                s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                s.settimeout(5)
                try:
                    s.connect(str(sock_path))
                    req1 = (
                        json.dumps(
                            {
                                "op": "remaining",
                                "token_id": tok.token_id,
                                "token": tok.token,
                            }
                        )
                        + "\n"
                    )
                    req2 = json.dumps(
                        {
                            "op": "invoke",
                            "token": tok.token,
                            "request": {"recipient": "alice"},
                            "human_confirmed": 1,
                        }
                    ) + "\n"
                    s.sendall((req1 + req2).encode("utf-8"))
                    chunks = bytearray()
                    while chunks.count(b"\n") < 2:
                        part = s.recv(4096)
                        if not part:
                            break
                        chunks.extend(part)
                    lines = chunks.decode("utf-8").splitlines()
                    self.assertEqual(len(lines), 2)
                    r1 = json.loads(lines[0])
                    r2 = json.loads(lines[1])
                    self.assertTrue(r1["ok"])
                    self.assertFalse(r2["ok"])
                    self.assertEqual(r2["error"]["code"], "CONFIRMATION_REQUIRED")
                finally:
                    s.close()

                # Leave an idle connection open when exiting CapServer to confirm clean shutdown.
                idle = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                idle.settimeout(5)
                idle.connect(str(sock_path))
            idle.close()


class TestStaticHygiene(unittest.TestCase):
    def test_ocap_has_no_floats_no_asserts_no_user_paths(self) -> None:
        ocap_path = Path(__file__).resolve().parent.parent / "ocap.py"
        src = ocap_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(ocap_path))

        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(f"Float literal found at line {node.lineno}: {node.value!r}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                self.fail(f"True division '/' found at line {node.lineno}")
            if isinstance(node, ast.Assert):
                self.fail(f"Bare assert found at line {node.lineno}")

        self.assertNotIn("/" + "Users/", src)
        self.assertNotIn("/" + "home/", src)


class TestPersistentAuditAndAdminConfirm(unittest.TestCase):
    def test_shared_audit_ledger_captures_broker_lifecycle_and_denials(self) -> None:
        from agent_guard.executors import AuditLedger, build_safe_executor, verify_audit_log

        with tempfile.TemporaryDirectory(prefix="ag_ocap_audit_") as td:
            audit_path = Path(td) / "audit.jsonl"
            target_dir = Path(td) / "out"
            target_dir.mkdir()
            ledger = AuditLedger(audit_path)
            admin_secret = "s3cr3t-admin-confirm-key"
            broker = CapBroker(admin_secret=admin_secret, audit_sink=ledger.append)
            executor = build_safe_executor(
                mode="safe-local",
                allowed_roots=[target_dir],
                audit_ledger=ledger,
                use_seatbelt=False,
            )

            with self.assertRaises(ValueError):
                build_safe_executor(mode="none", audit_log=audit_path, audit_ledger=ledger)

            root = broker.mint(
                CapabilitySpec(
                    effect="fs.write",
                    allowed_roots=(str(target_dir),),
                    max_uses=2,
                    ttl_seconds=60,
                    require_human_confirm=True,
                )
            )
            sock_path = Path(td) / "cap.sock"
            with CapServer(
                broker,
                sock_path,
                executor=executor,
                allow_client_confirm=False,
                admin_secret=admin_secret,
            ):
                client = CapClient(sock_path)
                # 1. Unauthenticated human_confirmed=True must still be rejected.
                with self.assertRaises(OcapError) as cm:
                    client.invoke(
                        root,
                        {"path": str(target_dir / "a.txt"), "content": "hi"},
                        human_confirmed=True,
                    )
                self.assertEqual(cm.exception.code, "CONFIRMATION_REQUIRED")

                # 2. Wrong admin_secret must fail closed with INVALID_SIGNATURE.
                with self.assertRaises(OcapError) as cm:
                    client.invoke(
                        root,
                        {"path": str(target_dir / "a.txt"), "content": "hi"},
                        human_confirmed=True,
                        admin_secret="wrong-secret-value",
                    )
                self.assertEqual(cm.exception.code, "INVALID_SIGNATURE")

                # 3. Valid admin_secret + human_confirmed=True succeeds and writes file.
                res = client.invoke(
                    root,
                    {"path": str(target_dir / "a.txt"), "content": "ok\n"},
                    human_confirmed=True,
                    admin_secret=admin_secret,
                )
                self.assertTrue(res["ok"])
                self.assertEqual((target_dir / "a.txt").read_text(encoding="utf-8"), "ok\n")

                # 4. Revoke via admin secret is also persisted.
                client.revoke(root.token_id, admin_secret=admin_secret)

            # Verify hash-chain integrity and presence of broker + executor events.
            check = verify_audit_log(audit_path)
            self.assertTrue(check["ok"], msg=str(check))
            raw_text = audit_path.read_text(encoding="utf-8")
            self.assertNotIn(admin_secret, raw_text)
            self.assertNotIn("wrong-secret-value", raw_text)
            entries = [json.loads(line)["record"] for line in raw_text.splitlines() if line.strip()]
            actions_or_events = {(e.get("action") or e.get("event"), e.get("status")) for e in entries}
            self.assertIn(("mint", "ok"), actions_or_events)
            self.assertIn(("invoke", "denied"), actions_or_events)
            self.assertIn(("execute", "ok"), actions_or_events)
            self.assertIn(("revoke", "ok"), actions_or_events)

    def test_cli_cap_invoke_human_confirm_requires_admin_secret_file(self) -> None:
        from agent_guard import cli

        with tempfile.TemporaryDirectory(prefix="ag_cli_confirm_") as td:
            sock_path = Path(td) / "cap.sock"
            req_path = Path(td) / "req.json"
            req_path.write_text('{"recipient":"alice"}', encoding="utf-8")
            rc = cli.main(
                [
                    "cap",
                    "invoke",
                    "--socket",
                    str(sock_path),
                    "--token",
                    "dummy.sig",
                    "--request",
                    f"@{req_path}",
                    "--human-confirm",
                    "--json",
                ]
            )
            self.assertEqual(rc, cli.EXIT_USAGE)


if __name__ == "__main__":
    unittest.main()
